"""Check the repository's GitHub Markdown math conventions using only Python and Git."""

import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
FENCE = re.compile(r"(`{3,}|~{3,})(.*)")
# Skip literal code and escaped dollars. Match protected math before ordinary math.
INLINE = re.compile(
    r"(?P<code>`+).*?(?P=code)|\\\$"
    r"|\$`(?P<protected>[^`]+)`\$|\$(?P<plain>[^$`]+)\$"
    r"|\$\$?|\\[()\[\]]"
)


def math_error(tex):
    if not tex.strip():
        return "empty math expression"
    if re.search(r"(?<!\\)\$", tex):
        return "omit dollar delimiters inside math"
    if re.search(r"\\(?:operatorname|rm)(?![a-zA-Z])", tex):
        return r"use \mathrm{...} for upright names on GitHub"
    # Prefer named delimiters in display math too. Skip double backslashes
    # so row separators followed by whitespace do not trigger the check.
    depth = 0
    for token in re.findall(r"\\.|[{}]", tex):
        if token in (r"\{", r"\}"):
            return r"use \lbrace and \rbrace or parentheses for visible braces"
        if token == "\\ ":
            return r"use a named space such as \quad instead of an escaped space"
        if token == "{":
            depth += 1
        elif token == "}":
            depth -= 1
            if depth < 0:
                break
    if depth:
        return "unbalanced braces in math"
    environments = []
    for action, name in re.findall(r"\\(begin|end)\{([a-zA-Z*]+)\}", tex):
        if action == "begin":
            environments.append(name)
        elif not environments or environments.pop() != name:
            return f"unmatched end of {name} in math"
    if environments:
        return f"unclosed {environments[-1]} in math"


def inline_errors(line):
    for match in INLINE.finditer(line):
        token = match[0]
        if match["code"] or token == r"\$":
            continue
        if token == "$$":
            yield "use a fenced math block for display equations"
        elif token == "$":
            yield "unmatched dollar sign or malformed inline math"
        elif token.startswith("\\"):
            yield "use $...$ or a fenced math block for GitHub math"
        else:
            tex = match["plain"] or match["protected"]
            if tex != tex.strip():
                yield "remove spaces just inside the math delimiters"
            elif error := math_error(tex):
                yield error
            elif line.lstrip().startswith("|") and "|" in tex:
                yield r"use \lvert and \rvert or \mid instead of a table separator in math"
            elif match["plain"] and re.search(r"\\[^\w\s]|\*|\W_", tex):
                yield "protect Markdown punctuation with $`...`$ or use named TeX commands"


def errors(text):
    fence = None
    for number, line in enumerate(text.splitlines(), 1):
        if fence:
            end = line.strip()
            if end.startswith(fence) and not end.strip(fence[0]):
                if is_math and (error := math_error("\n".join(block))):
                    yield start, error
                fence = None
            elif is_math:
                block.append(line)
        elif opening := FENCE.fullmatch(line.strip()):
            fence, info = opening.groups()
            start, is_math, block = number, info.strip() == "math", []
        else:
            for error in inline_errors(line):
                yield number, error
    if fence:
        yield start, "unclosed fenced block"


def main():
    names = subprocess.check_output(
        ["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard",
         "--", "*.md", ":!vendor/**", ":!**/upstream/**"],
        cwd=ROOT, text=True,
    )
    checked = failures = 0
    for name in names.split("\0"):
        path = ROOT / name
        if not path.is_file():
            continue
        checked += 1
        for number, error in errors(path.read_text(encoding="utf-8")):
            print(f"{name}:{number}: {error}")
            failures += 1
    print(f"Checked math formatting in {checked} Markdown files ({failures} errors).")
    return int(failures > 0)


if __name__ == "__main__":
    raise SystemExit(main())
