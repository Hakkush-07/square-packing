"""Check local links in the repository's Markdown using only Python and Git."""

import os
import re
import subprocess
from functools import cache
from html import unescape
from pathlib import Path
from urllib.parse import unquote, urlsplit

ROOT = Path(__file__).resolve().parents[1]

# Match whole links before scanning their labels for inline code. A code span
# outside a link, on the other hand, may contain a literal example of a link.
TOKEN = re.compile(
    r"(?P<ticks>`+).*?(?P=ticks)|\\."
    r"|(?P<tag><(?:img|a)\b[^>]*>)"
    r"|(?P<image>!)?\[(?P<label>(?:[^\[\]\\]|\\.|\[[^\]]*\])*)\]"
    r"\(\s*(?:<(?P<angle>[^>]+)>|(?P<url>(?:[^()\s\\]|\\.|\([^()]*\))+))"
    r"""(?:\s+(?:"[^"]*"|'[^']*'))?\s*\)""",
    re.I,
)
ATTRIBUTE = re.compile(r"""\s(id|name|href|src)\s*=\s*(["'])(.*?)\2""", re.I)
REFERENCE = re.compile(r"^ {0,3}\[(?!\^)[^\]]+\]:\s*(?:<([^>]+)>|(\S+))")
FENCE = re.compile(r"^\s*(`{3,}|~{3,})")
HEADING = re.compile(r"^ {0,3}#{1,6}\s+(.+)")


def parse(text):
    """Collect heading fragments, HTML anchors and links outside fenced blocks."""
    anchors, headings, links = set(), set(), []
    fence = None
    for number, line in enumerate(text.splitlines(), 1):
        if fence:
            if line.strip().startswith(fence) and not line.strip().strip(fence[0]):
                fence = None
            continue
        if opening := FENCE.match(line):
            fence = opening[1]
            continue
        if heading := HEADING.match(line):
            title = re.sub(r"\s+#+\s*$", "", heading[1])
            title = re.sub(r"\[([^\]]+)\]\([^)]*\)|<[^>]+>", r"\1", title)
            slug = re.sub(r"[^\w -]", "", unescape(title.strip()).lower()).replace(" ", "-")
            name, suffix = slug, 0
            while name in headings:
                suffix += 1
                name = f"{slug}-{suffix}"
            headings.add(name)

        if reference := REFERENCE.match(line):
            links.append((number, "", reference[1] or reference[2], False))
            continue
        for match in TOKEN.finditer(line):
            if tag := match["tag"]:
                for key, _, value in ATTRIBUTE.findall(tag):
                    if key.lower() in ("id", "name"):
                        anchors.add(unescape(value))
                    else:
                        links.append((number, "", value, key.lower() == "src"))
            elif match["label"] is not None:
                url = re.sub(r"\\([()])", r"\1", match["url"] or match["angle"])
                links.append((number, match["label"], url, bool(match["image"])))
    return anchors | headings, links


DECL = re.compile(
    r"^(?:@\[[^]]+\]\s*|(?:private|public|protected|noncomputable|unsafe|partial)\s+)*"
    r"(theorem|lemma|def|abbrev|structure|class|inductive|axiom|opaque|instance)\s+"
    r"([\w.?!']+)"
)
FIELD = re.compile(r"^  ([\w?!']+)\s*[:({\[]")


def lean_name(lines, index):
    """Identify a declaration, its leading doc comment, or a structure field."""
    if lines[index].lstrip().startswith("/--"):
        while index < len(lines) and "-/" not in lines[index]:
            index += 1
        index += 1
    if index >= len(lines):
        return None
    if decl := DECL.match(lines[index].strip()):
        return decl[2]
    if field := FIELD.match(lines[index]):
        for i in range(index - 1, -1, -1):
            if lines[i] and not lines[i][0].isspace():
                owner = DECL.match(lines[i])
                if owner and owner[1] in ("structure", "class"):
                    return f"{owner[2]}.{field[1]}"
                break
    return None


def named_label(label, path):
    """Prose and module labels say nothing about the expected theorem name."""
    name = label.strip("`")
    module = ".".join(path.with_suffix("").parts)
    if name in (path.name, module) or module.endswith("." + name):
        return None
    if re.fullmatch(r"\.?[^\W\d][\w.?!']*", name) and (
        name != label or "." in name or "_" in name or re.search(r"[a-z][A-Z]", name)
    ):
        return name.lstrip(".")
    return None


def lean_error(path, lines, fragment, label):
    span = re.fullmatch(r"L([1-9]\d*)(?:-L([1-9]\d*))?", fragment)
    if not span:
        return "expected a Lean line number or range such as #L12 or #L12-L15"
    start, end = int(span[1]), int(span[2] or span[1])
    if not start <= end <= len(lines):
        return f"invalid line range in a file of {len(lines)} lines"
    expected = named_label(label, path)
    # Ranges can quote arbitrary portions of a proof.
    if span[2] and not expected:
        return None
    name = lean_name(lines, start - 1)
    if expected:
        if not name or not (expected == name or expected.endswith("." + name)
                            or name.endswith("." + expected)):
            return f"expected {expected}, found {name or 'no declaration'}"
    elif not name and not lines[start - 1].lstrip().startswith(("variable ", "--", "/-")):
        return "expected a declaration, field, hypothesis or comment at this line"


def check(root, files):
    """Use Git's case-sensitive names even on a case-insensitive checkout."""
    directories = {parent for path in files for parent in path.parents}

    @cache
    def page(path):
        return parse((root / path).read_text(encoding="utf-8"))

    @cache
    def lean_lines(path):
        return (root / path).read_text(encoding="utf-8").splitlines()

    def error(source, url, label, image):
        # A leading slash refers to the repository root. Normalize dot segments
        # before looking up the path so ignored local files cannot satisfy CI.
        path = unquote(url.path)
        if path.startswith("/"):
            target = Path(path.lstrip("/"))
        elif path:
            target = source.parent / path
        else:
            target = source
        target = Path(os.path.normpath(target))
        if target in directories and not image:
            if not url.fragment:
                return None
            target /= "README.md"
        if target not in files:
            return f"missing file or directory {target}"
        fragment = unquote(url.fragment)
        if fragment and target.suffix == ".md" and fragment not in page(target)[0]:
            return f"missing section #{fragment} in {target}"
        if fragment and target.suffix == ".lean":
            return lean_error(target, lean_lines(target), fragment, label)

    pages = links = failures = 0
    for source in sorted(files):
        if source.suffix != ".md" or source.parts[0] == "vendor" or "upstream" in source.parts:
            continue
        pages += 1
        for number, label, address, image in page(source)[1]:
            url = urlsplit(unescape(address))
            if url.scheme or url.netloc:
                continue
            links += 1
            if problem := error(source, url, label, image):
                print(f"{source}:{number}: {address}: {problem}")
                failures += 1
    print(f"Checked {links} local links in {pages} Markdown files ({failures} errors).")
    return int(failures > 0)


def main():
    names = subprocess.check_output(
        ["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard"],
        cwd=ROOT, text=True,
    )
    files = {Path(name) for name in names.split("\0") if name and (ROOT / name).is_file()}
    return check(ROOT, files)


if __name__ == "__main__":
    raise SystemExit(main())
