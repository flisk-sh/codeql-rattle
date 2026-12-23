"""Token-based checks for Rattle source and Bazel files that write SARIF 2.1.0.

There is no Rattle parser here. A small lexer (comments, strings, chars, lifetimes,
identifiers, punctuation) feeds a few shape rules that come from Rattle's own threat
model. Inside a contract clause (`requires { .. }`, `ensures { .. }` and the like) the
text is AnTT, so `--` starts a comment there and a name may contain `-`. Text the lexer
cannot read is reported as a SARIF notification instead of being skipped silently.
"""

import argparse
import glob
import hashlib
import json
import os
import re
import sys
from urllib.parse import quote

TOOL_NAME = "codeql-rattle"
TOOL_VERSION = "1.1.0"
SARIF_SCHEMA = "https://json.schemastore.org/sarif-2.1.0.json"

DEFAULT_PATTERNS = ["**/*.rt", "**/BUILD.bazel", "**/BUILD"]
BUILD_FILES = {"BUILD", "BUILD.bazel"}

ALL_RULES = {
    "pattern-binds-name": {
        "name": "PatternBindsName",
        "text": "A contract's pattern binds a new variable where a constant or literal was meant, so it matches any value.",
        "level": "warning",
    },
    "safe-pointer-import": {
        "name": "SafePointerImport",
        "text": "A foreign function declared safe takes a raw pointer with no starred clause, so its axiom says it touches nothing there.",
        "level": "warning",
    },
    "foreign-axiom": {
        "name": "ForeignAxiom",
        "text": "A foreign function's contract is an axiom of the verdict, and one false axiom voids every guarantee.",
        "level": "note",
    },
    "unproved-build": {
        "name": "UnprovedBuild",
        "text": "A Rattle build rule skips proofs, so the build makes no guarantee for the code it leaves out.",
        "level": "warning",
    },
    "crate-axiom": {
        "name": "CrateAxiom",
        "text": "A Rattle build rule lists axioms, and the verdict holds only if every one of them does.",
        "level": "note",
    },
    "literal-secret": {
        "name": "LiteralSecret",
        "text": "A secret-looking name is assigned a string literal.",
        "level": "error",
    },
}

CLAUSE_KEYWORDS = {"requires", "ensures", "panics_only_if", "total_if", "limited_to"}
SECRET_NAME = re.compile(r"(password|passwd|secret|token|api[_-]?key)", re.IGNORECASE)
CONSTANT_NAME = re.compile(r"^[A-Z][A-Z0-9_]*$")
SUFFIXED_NUMBER = re.compile(
    r"^(0x[0-9A-Fa-f_]+|0b[01_]+|0o[0-7_]+|\d[\d_]*)(u8|u16|u32|u64|u128|usize|i8|i16|i32|i64|i128|isize)$"
    r"|^\d[\d_]*(\.\d[\d_]*)?(f32|f64)$"
)
OPERATORS = ["::", ":=", "==", "!=", "<=", ">=", "->", "=>", "&&", "||", "<<", ">>", "+=", "-=", "*=", "/="]

IDENT, STRING, CHAR, NUMBER, PUNCT, LIFETIME = "ident", "string", "char", "number", "punct", "lifetime"


class Token:
    __slots__ = ("kind", "text", "line", "col", "in_clause")

    def __init__(self, kind, text, line, col, in_clause=False):
        self.kind, self.text, self.line, self.col, self.in_clause = kind, text, line, col, in_clause


def is_build_file(relpath):
    return os.path.basename(relpath) in BUILD_FILES


def lex(source, build=False):
    """Return (tokens, problems). problems is a list of (line, message).

    build=True reads Starlark: `#` comments and strings in either quote. Otherwise the
    text is Rattle: `//` and nested `/* */` comments, chars, lifetimes, raw strings, and
    AnTT inside contract clauses.
    """
    tokens, problems = [], []
    i, n, line, line_start = 0, len(source), 1, 0
    depth = 0  # brace depth
    clause_depths = []  # brace depth just outside each open clause
    pending_clause = False  # a clause keyword was just read; the next `{` opens its body

    def col(pos):
        return pos - line_start + 1

    def in_clause():
        return bool(clause_depths)

    def add(kind, text, ln, cl):
        nonlocal pending_clause
        tokens.append(Token(kind, text, ln, cl, in_clause()))
        if not (kind == PUNCT and text == "*"):  # `requires* { .. }` is a starred clause
            pending_clause = False

    while i < n:
        c = source[i]
        if c == "\n":
            line += 1
            i += 1
            line_start = i
        elif c in " \t\r":
            i += 1
        elif build and c == "#":
            while i < n and source[i] != "\n":
                i += 1
        elif not build and source.startswith("//", i):
            while i < n and source[i] != "\n":
                i += 1
        elif not build and in_clause() and source.startswith("--", i) and (i == line_start or source[i - 1] in " \n{(["):
            # AnTT line comment. A `--` after a tab starts no comment, so a tab is not accepted here.
            while i < n and source[i] != "\n":
                i += 1
        elif not build and source.startswith("/*", i):
            start_line, nest, j = line, 1, i + 2
            while j < n and nest:
                if source.startswith("/*", j):
                    nest += 1
                    j += 2
                elif source.startswith("*/", j):
                    nest -= 1
                    j += 2
                else:
                    if source[j] == "\n":
                        line += 1
                        line_start = j + 1
                    j += 1
            if nest:
                problems.append((start_line, "unterminated block comment"))
            i = j
        elif build and (source.startswith('"""', i) or source.startswith("'''", i)):
            delim = source[i : i + 3]
            end = source.find(delim, i + 3)
            start_line, start_col = line, col(i)
            if end == -1:
                problems.append((line, "unterminated triple-quoted string"))
                end = n
            body = source[i + 3 : end]
            newlines = body.count("\n")
            if newlines:
                line += newlines
                line_start = i + 3 + body.rfind("\n") + 1
            add(STRING, body, start_line, start_col)
            i = min(end + 3, n)
        elif c == '"' or (build and c == "'"):
            quote_char, start, start_line, start_col = c, i, line, col(i)
            i += 1
            closed = False
            while i < n:
                if source[i] == "\\" and i + 1 < n:
                    if source[i + 1] == "\n":
                        line += 1
                        line_start = i + 2
                    i += 2
                    continue
                if source[i] == quote_char:
                    closed = True
                    i += 1
                    break
                if source[i] == "\n":
                    if build:
                        break
                    # Rattle strings, like Rust's, may span lines.
                    line += 1
                    line_start = i + 1
                i += 1
            if not closed:
                problems.append((start_line, "unterminated string"))
            body = source[start + 1 : i - 1] if closed else source[start + 1 : i]
            add(STRING, body, start_line, start_col)
        elif c == "'":
            start_col = col(i)
            if i + 1 < n and source[i + 1] == "\\":
                end = source.find("'", i + 2)
                if end == -1 or end - i > 12 or "\n" in source[i:end]:
                    problems.append((line, "unterminated char literal"))
                    i += 2
                else:
                    add(CHAR, source[i + 1 : end], line, start_col)
                    i = end + 1
            elif i + 2 < n and source[i + 2] == "'" and source[i + 1] != "\n":
                add(CHAR, source[i + 1], line, start_col)
                i += 3
            else:
                # A lifetime or label, such as 'a or 'static.
                j = i + 1
                while j < n and (source[j].isalnum() or source[j] == "_"):
                    j += 1
                add(LIFETIME, source[i:j], line, start_col)
                i = max(j, i + 1)
        elif c.isalpha() or c == "_":
            start = i
            while i < n and (source[i].isalnum() or source[i] == "_"):
                i += 1
            text = source[start:i]
            # Raw strings: r"..", r#".."#, br"..".
            if not build and text in ("r", "br") and i < n and source[i] in '"#':
                j, hashes = i, 0
                while j < n and source[j] == "#":
                    hashes += 1
                    j += 1
                if j < n and source[j] == '"':
                    closing = '"' + "#" * hashes
                    end = source.find(closing, j + 1)
                    start_line, start_col = line, col(start)
                    if end == -1:
                        problems.append((line, "unterminated raw string"))
                        end = n
                    body = source[j + 1 : end]
                    newlines = body.count("\n")
                    if newlines:
                        line += newlines
                        line_start = j + 1 + body.rfind("\n") + 1
                    add(STRING, body, start_line, start_col)
                    i = min(end + len(closing), n)
                    continue  # the raw string replaces the `r` identifier
            # In AnTT a name may contain `-`, as in `Gpr-number` or `types.window-LIMIT`.
            while not build and in_clause() and i + 1 < n and source[i] == "-" and (source[i + 1].isalnum() or source[i + 1] == "_"):
                i += 1
                while i < n and (source[i].isalnum() or source[i] == "_"):
                    i += 1
            text = source[start:i]
            add(IDENT, text, line, col(start))
            if not build and not in_clause() and text in CLAUSE_KEYWORDS:
                pending_clause = True
        elif c.isdigit():
            start = i
            while i < n and (source[i].isalnum() or source[i] == "_" or (source[i] == "." and i + 1 < n and source[i + 1].isdigit())):
                i += 1
            add(NUMBER, source[start:i], line, col(start))
        else:
            op = next((o for o in OPERATORS if source.startswith(o, i)), c)
            if op == "{":
                if pending_clause:
                    clause_depths.append(depth)
                depth += 1
            elif op == "}":
                depth -= 1
                if clause_depths and depth == clause_depths[-1]:
                    clause_depths.pop()
            add(PUNCT, op, line, col(i))
            i += len(op)
    return tokens, problems


def matching(tokens, open_index):
    """Index of the bracket that closes the one at open_index, or len(tokens)."""
    depth, j = 0, open_index
    while j < len(tokens):
        t = tokens[j]
        if t.kind == PUNCT and t.text in "([{":
            depth += 1
        elif t.kind == PUNCT and t.text in ")]}":
            depth -= 1
            if depth == 0:
                return j
        j += 1
    return len(tokens)


def is_punct(tok, text):
    return tok is not None and tok.kind == PUNCT and tok.text == text


def binds_by_mistake(tok, nxt):
    """Whether tok (with nxt after it) is a pattern that binds a variable though it reads as a value."""
    if tok.kind == IDENT and CONSTANT_NAME.match(tok.text):
        return tok.text, 1
    if tok.kind == NUMBER and SUFFIXED_NUMBER.match(tok.text):
        return tok.text, 1
    if tok.kind == CHAR:
        return f"'{tok.text}'", 1
    if is_punct(tok, "-") and nxt is not None and nxt.kind == NUMBER:
        return f"-{nxt.text}", 2
    return None, 0


def analyze_rattle(tokens):
    findings = []

    def report(rule, tok, message):
        findings.append({"rule": rule, "message": message, "line": tok.line, "column": tok.col})

    i = 0
    while i < len(tokens):
        tok = tokens[i]
        nxt = tokens[i + 1] if i + 1 < len(tokens) else None

        # pattern-binds-name: inside a clause, `Some LIMIT ↦`, `Some 1u8 ↦`, `Some -1 ↦`, `Some 'a' ↦`.
        if tok.in_clause and tok.kind == IDENT and tok.text == "Some" and nxt is not None:
            shown, width = binds_by_mistake(nxt, tokens[i + 2] if i + 2 < len(tokens) else None)
            arrow = tokens[i + 1 + width] if width and i + 1 + width < len(tokens) else None
            if shown and is_punct(arrow, "↦"):
                fix = f"Some k ↦ k ≡ types.{shown}" if CONSTANT_NAME.match(shown) else f"Some k ↦ k ≡ {shown}"
                report(
                    "pattern-binds-name",
                    nxt,
                    f"'Some {shown} ↦' binds a new variable, so it matches any Some. Write '{fix}'.",
                )

        # literal-secret: let/const/static NAME [: type] = "literal"
        if tok.kind == IDENT and tok.text in ("let", "const", "static") and nxt is not None:
            j = i + 1
            if tokens[j].kind == IDENT and tokens[j].text == "mut" and j + 1 < len(tokens):
                j += 1
            name = tokens[j]
            if name.kind == IDENT and SECRET_NAME.search(name.text):
                k = j + 1
                if k < len(tokens) and is_punct(tokens[k], ":"):
                    while k < len(tokens) and not (tokens[k].kind == PUNCT and tokens[k].text in ("=", ";")) and k - j < 10:
                        k += 1
                if k + 1 < len(tokens) and is_punct(tokens[k], "=") and tokens[k + 1].kind == STRING and tokens[k + 1].text != "":
                    report("literal-secret", tokens[k + 1], f"'{name.text}' is assigned a string literal.")

        # foreign-axiom and safe-pointer-import: functions declared in an `extern "ABI" { .. }` block.
        if tok.kind == IDENT and tok.text == "extern" and not tok.in_clause:
            j = i + 1
            abi = "C"
            if j < len(tokens) and tokens[j].kind == STRING:
                abi = tokens[j].text
                j += 1
            if j < len(tokens) and is_punct(tokens[j], "{") and abi != "Rattle":
                end = matching(tokens, j)
                scan_extern_block(tokens, j + 1, end, abi, report)
                i = end + 1
                continue
        i += 1
    return findings


def scan_extern_block(tokens, start, end, abi, report):
    k = start
    while k < end:
        t = tokens[k]
        if t.kind == IDENT and t.text == "fn" and k + 1 < end and tokens[k + 1].kind == IDENT:
            name = tokens[k + 1]
            is_safe = k > start and tokens[k - 1].kind == IDENT and tokens[k - 1].text == "safe"
            # The declaration runs to the `;` at this block's level.
            d, m = 0, k + 2
            while m < end:
                tm = tokens[m]
                if tm.kind == PUNCT and tm.text in "([{":
                    d += 1
                elif tm.kind == PUNCT and tm.text in ")]}":
                    d -= 1
                elif d == 0 and is_punct(tm, ";"):
                    break
                m += 1
            decl = tokens[k + 2 : m]
            report(
                "foreign-axiom",
                name,
                f"'{name.text}' is an extern \"{abi}\" import: its contract is an axiom of the verdict. "
                "Read it in the program's .verdict.axioms file.",
            )
            if is_safe:
                params_end = matching(tokens, k + 2) if k + 2 < end and is_punct(tokens[k + 2], "(") else k + 2
                params = tokens[k + 3 : params_end]
                raw_pointer = any(
                    is_punct(p, "*") and q.kind == IDENT and q.text in ("const", "mut") for p, q in zip(params, params[1:])
                )
                starred = any(
                    a.kind == IDENT and a.text in CLAUSE_KEYWORDS and is_punct(b, "*") for a, b in zip(decl, decl[1:])
                )
                if raw_pointer and not starred:
                    report(
                        "safe-pointer-import",
                        name,
                        f"safe fn '{name.text}' takes a raw pointer with no starred clause, so its axiom says that it "
                        "touches nothing there. Take a &mut, or ask for the bytes by requires*.",
                    )
            k = m + 1
            continue
        k += 1


BUILD_KEYS = {"proved", "unproved", "unproved_tests", "axioms"}


def analyze_build(tokens):
    findings = []

    def report(rule, tok, message):
        findings.append({"rule": rule, "message": message, "line": tok.line, "column": tok.col})

    for i, tok in enumerate(tokens):
        nxt = tokens[i + 1] if i + 1 < len(tokens) else None
        if not (tok.kind == IDENT and tok.text.startswith("rattle_") and is_punct(nxt, "(")):
            continue
        rule_name = tok.text
        end = matching(tokens, i + 1)
        depth, k = 0, i + 2
        while k < end:
            t = tokens[k]
            if t.kind == PUNCT and t.text in "([{":
                depth += 1
            elif t.kind == PUNCT and t.text in ")]}":
                depth -= 1
            elif depth == 0 and t.kind == IDENT and t.text in BUILD_KEYS and k + 2 < end and is_punct(tokens[k + 1], "="):
                value = tokens[k + 2]
                if t.text == "proved" and value.kind == IDENT and value.text == "False":
                    report(
                        "unproved-build",
                        t,
                        f"{rule_name} sets proved = False: Rattle makes no guarantees for this build, even for safe code.",
                    )
                elif is_punct(value, "["):
                    close = matching(tokens, k + 2)
                    items = [x.text for x in tokens[k + 3 : close] if x.kind == STRING]
                    if items and t.text == "axioms":
                        report(
                            "crate-axiom",
                            t,
                            f"{rule_name} lists axioms {', '.join(items)}: the verdict holds only if each one does.",
                        )
                    elif items and t.text in ("unproved", "unproved_tests"):
                        what = "tests" if t.text == "unproved_tests" else "modules"
                        report(
                            "unproved-build",
                            t,
                            f"{rule_name} leaves {what} out of its theorem ({t.text} = {', '.join(items)}).",
                        )
            k += 1
    return findings


def analyze_source(source, relpath):
    """Return (findings, problems). problems is a list of (line, message)."""
    build = is_build_file(relpath)
    tokens, problems = lex(source, build=build)
    findings = analyze_build(tokens) if build else analyze_rattle(tokens)
    return findings, problems


def discover(root, patterns):
    seen = set()
    for pattern in patterns:
        for path in glob.glob(os.path.join(root, pattern), recursive=True):
            if os.path.isfile(path):
                seen.add(os.path.relpath(path, root).replace(os.sep, "/"))
    return sorted(seen)


def fingerprint(rule_id, relpath, message, occurrence=0):
    # Code scanning tracks alerts by their partial fingerprint, so two findings that differ only in
    # their line must not share one. Position is not hashed, so a finding keeps its identity when
    # code above it moves it to a different line; repeats get an occurrence suffix.
    base = f"{rule_id}|{relpath}|{message}"
    return hashlib.sha256(f"{base}|{occurrence}".encode("utf-8") if occurrence else base.encode("utf-8")).hexdigest()


def build_sarif(root, files):
    rules, rule_index = [], {}
    for rule_id, meta in ALL_RULES.items():
        rule_index[rule_id] = len(rules)
        rules.append(
            {
                "id": rule_id,
                "name": meta["name"],
                "shortDescription": {"text": meta["text"]},
                "defaultConfiguration": {"level": meta["level"]},
            }
        )

    results, notifications = [], []
    for relpath in files:
        uri = quote(relpath, safe="/", errors="surrogateescape")
        with open(os.path.join(root, relpath), encoding="utf-8", errors="replace") as handle:
            source = handle.read()
        findings, problems = analyze_source(source, relpath)
        occurrences = {}
        for line, message in problems:
            notifications.append(
                {
                    "level": "note",
                    "message": {"text": f"{relpath}: {message}"},
                    "locations": [
                        {"physicalLocation": {"artifactLocation": {"uri": uri}, "region": {"startLine": line}}}
                    ],
                }
            )
        for item in findings:
            key = (item["rule"], relpath, item["message"])
            occurrence = occurrences.get(key, 0)
            occurrences[key] = occurrence + 1
            results.append(
                {
                    "ruleId": item["rule"],
                    "ruleIndex": rule_index[item["rule"]],
                    "level": ALL_RULES[item["rule"]]["level"],
                    "message": {"text": item["message"]},
                    "locations": [
                        {
                            "physicalLocation": {
                                "artifactLocation": {"uri": uri},
                                "region": {"startLine": item["line"], "startColumn": item["column"]},
                            }
                        }
                    ],
                    "partialFingerprints": {
                        "findingHash/v1": fingerprint(item["rule"], relpath, item["message"], occurrence),
                    },
                }
            )

    return {
        "$schema": SARIF_SCHEMA,
        "version": "2.1.0",
        "runs": [
            {
                "tool": {"driver": {"name": TOOL_NAME, "version": TOOL_VERSION, "rules": rules}},
                "invocations": [{"executionSuccessful": True, "toolExecutionNotifications": notifications}],
                "results": results,
            }
        ],
    }


def main(argv=None):
    parser = argparse.ArgumentParser(description="Check Rattle files and write SARIF.")
    parser.add_argument("--root", default=".", help="project root to scan (default: current directory)")
    parser.add_argument("--pattern", action="append", dest="patterns", help="glob relative to root; repeatable")
    parser.add_argument("--output", default="codeql-rattle.sarif", help="SARIF file to write")
    parser.add_argument("--fail-on-findings", action="store_true", help="exit 1 when any result is reported")
    args = parser.parse_args(argv)

    root = os.path.abspath(args.root)
    if not os.path.isdir(root):
        parser.error(f"--root must be an existing directory: {args.root}")

    files = discover(root, args.patterns or DEFAULT_PATTERNS)
    if not files:
        print(f"Warning: no files matched the scan patterns under {root}.", file=sys.stderr)
    sarif = build_sarif(root, files)
    with open(args.output, "w", encoding="utf-8") as handle:
        json.dump(sarif, handle, indent=2, ensure_ascii=False)
        handle.write("\n")

    results = sarif["runs"][0]["results"]
    print(f"Scanned {len(files)} file(s), {len(results)} finding(s). SARIF written to {args.output}.")
    return 1 if args.fail_on_findings and results else 0


if __name__ == "__main__":
    sys.exit(main())
