"""Examples of the Markdown and Lean references used by the subject guides."""

import io
import unittest
from contextlib import redirect_stdout
from pathlib import Path
from tempfile import TemporaryDirectory

from markdown_links import check


class MarkdownLinks(unittest.TestCase):
    def setUp(self):
        directory = TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        (self.root / "docs").mkdir()
        (self.root / "docs/guide.md").write_text(
            "# Göbel packings\n## Bounds?\n## Bounds!\n"
            '<a id="old"></a><a name="earlier"></a>\n'
            "```lean\n# Example\n[skip](missing)\n```\n"
        )
        (self.root / "Example.lean").write_text(
            "/-- A result. -/\n@[simp] theorem first_bound : True := by\n  trivial\n"
            "private theorem second : True := trivial\n"
            "variable [Cover]\nstructure Witness where\n  cost : Nat\n"
        )
        (self.root / "plot 1.svg").touch()

    def scan(self, text, expected=0):
        (self.root / "docs/index.md").write_text(text)
        files = {p.relative_to(self.root) for p in self.root.rglob("*") if p.is_file()}
        output = io.StringIO()
        with redirect_stdout(output):
            result = check(self.root, files)
        self.assertEqual(result, expected, output.getvalue())
        return output.getvalue()

    def test_headings_and_assets(self):
        self.scan(
            "# Overview\n[Here](#overview) [Page](../docs/) [Unicode](guide.md#g%C3%B6bel-packings)\n"
            "[Second](guide.md#bounds-1) [Old](guide.md#old) [Earlier](guide.md#earlier)\n"
            '![Plot](../plot%201.svg) <img src="../plot%201.svg" alt="Plot">\n'
        )

    def test_exclusions(self):
        self.scan(
            "`[example](missing)` [external](https://example.org/missing#section)\n"
            "~~~sh\n[command](missing)\n~~~\n"
        )

    def test_reference_definitions(self):
        self.scan('[Read][topic]\n\n[topic]: guide.md#bounds "Guide"\n')
        self.scan("[Read][topic]\n\n[topic]: guide.md#gone\n", 1)

    def test_broken_targets(self):
        for link in ("[page](Guide.md)", "[old](guide.md#gone)", "[code](guide.md#example)",
                     "![plot](../absent.svg)", '<img src="missing.svg">', "[file](../../outside)"):
            with self.subTest(link=link):
                self.assertIn("docs/index.md:2:", self.scan("# Index\n" + link, 1))

    def test_lean_targets(self):
        self.scan(
            "[first_bound](../Example.lean#L1) [`first_bound`](../Example.lean#L2)\n"
            "[Proof](../Example.lean#L3-L4) [`second`](../Example.lean#L4)\n"
            "[Hypotheses](../Example.lean#L5) [Witness.cost](../Example.lean#L7)\n"
        )

    def test_lean_drift(self):
        for ref in ("L0", "L3", "L4-L2", "L4-L8", "bad"):
            with self.subTest(ref=ref):
                self.scan(f"[Proof](../Example.lean#{ref})", 1)
        self.assertIn("expected first_bound, found second",
                      self.scan("[first_bound](../Example.lean#L4)", 1))
        self.scan("[Witness.weight](../Example.lean#L7)", 1)
