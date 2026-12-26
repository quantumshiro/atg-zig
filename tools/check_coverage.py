"""Cross-check the public index with the preprint and refresh the result guide."""
import argparse
import re
import subprocess
from pathlib import Path

root = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("pdf", nargs="?", type=Path, default=root / "paper-1.pdf")
parser.add_argument("--write", action="store_true", help="regenerate docs/results.md")
args = parser.parse_args()
pages = subprocess.check_output(
    ["pdftotext", "-layout", str(args.pdf), "-"], encoding="utf-8"
).split("\f")
labels, statements = {}, {}
for page, contents in enumerate(pages, 1):
    for label in re.findall(r"^\(([0-9AB]+\.\d+)\)", contents, re.M):
        labels.setdefault(label, page)
    for kind, label in re.findall(
        r"^(Theorem|Corollary|Lemma|Definition|Proposition) ([0-9AB]+\.\d+)(?: \(|\. )",
        contents, re.M
    ):
        statements.setdefault(label, (kind, page))


def check(name, expected, rows):
    listed = dict(rows)
    if not expected or len(rows) != len(listed) or expected != listed:
        raise SystemExit(f"Check {name} for duplicates and mismatches {expected.items() ^ listed.items()}")


doc = root / "docs/coverage.md"
rows = re.findall(r"^\| \(([0-9AB]+\.\d+)\) p\.([0-9]+) \|", doc.read_text(), re.M)
check(doc, labels, [(label, int(page)) for label, page in rows])
source = (root / "src/paper.zig").read_text()
entries = re.findall(
    r'^    statement\("([^"]+)", "(\w+)", (\d+), "([^"]+)", "([\w.]+)", '
    r'(null|"[\w.]+"), "([^"]+)"\),$', source, re.M
)
displays = re.findall(r'^    display\("([^"]+)", (\d+), "([\w.]+)"\),$', source, re.M)
check("paper.results", statements, [(r[0], (r[1], int(r[2]))) for r in entries])
check("paper.equations", labels, [(r[0], int(r[1])) for r in displays])

lines = ['''# Theorems, definitions and lemmas

Look up a result by its printed number in *Arithmetic tensor geometry* (December 9, 2026). For parenthesized numbers such as (3.2), see the [equation guide](coverage.md).

Each row gives a starting point in Zig. The Lean column links to a related declaration in the verification project. Some declarations prove a special case, use additional hypotheses or supply one step of the argument. A row in this index does not certify a whole theorem or the Zig implementation. See [verification scope](verification.md).

```zig
const atg = @import("atg");
const std = @import("std");

test "look up two different references" {
    const info = atg.paper.result("5.9").?;
    try std.testing.expectEqualStrings("Corollary", info.kind);
    const sameDistances = atg.paper.api("5.9");
    try std.testing.expect(@TypeOf(sameDistances) == @TypeOf(atg.hilbert.congruent));
    const upper = atg.paper.equationApi("3.2");
    try std.testing.expectEqual(@as(f64, 7), try upper(2, 3, 4));
}
```

The runtime lookups `result` and `equation` return `null` for an unknown reference. The compile-time lookups `api` and `equationApi` return the referenced function or type. Section 15 has two numbered displays and no numbered theorem. See [rail recovery](../src/rails.zig), [the controller](../src/controller.zig) and [the pipeline](../src/pipeline.zig).

<!-- Generated from src/paper.zig by tools/check_coverage.py --write. -->''']
previous = None
for label, kind, page, topic, zig, ref, scope in entries:
    section = label.split(".")[0]
    if section != previous:
        previous = section
        heading = "Section" if section.isdigit() else "Appendix"
        lines.extend(["", f"## {heading} {section}", "",
                      "| Reference | Topic | Zig | Related Lean declaration | Scope |",
                      "|---|---|---|---|---|"])
    module = zig.split(".")[0]
    impl = f"[`{zig}`](../src/{module}.zig)"
    formal = "—"
    if ref != "null":
        module, name = ref.strip('"').split(".", 1)
        file = f"verify/AtgCheck/{module}.lean"
        code = (root / file).read_text()
        if not re.search(
            r"\b(?:theorem|lemma|def|abbrev|structure|inductive) (?:[\w.]+\.)?" + re.escape(name.split(".")[-1]) + r"\b",
            code
        ):
            raise SystemExit(f"Missing {name} in {file}")
        formal = f"[`{name}`](../{file})"
    lines.append(f"| {kind} {label} p.{page} | {topic} | {impl} | {formal} | {scope} |")

guide = root / "docs/results.md"
rendered = "\n".join(lines) + "\n"
if args.write:
    guide.write_text(rendered)
if not guide.exists() or guide.read_text() != rendered:
    raise SystemExit("Run python3 tools/check_coverage.py --write to refresh docs/results.md")
for file in [root / "README.md", root / "verify/README.md", *sorted((root / "docs").rglob("*.md"))]:
    for link in re.findall(r"\]\(([^)]+)\)", file.read_text()):
        if "://" not in link and not (file.parent / link.split("#")[0]).exists():
            raise SystemExit(f"Broken link in {file}: {link}")
print(f"Checked {len(statements)} statements, {len(labels)} displays, page numbers and local links.")
