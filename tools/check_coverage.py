"""Check numbered display references and local links against the working PDF."""
from pathlib import Path
import re
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
pdf = Path(sys.argv[1]) if len(sys.argv) > 1 else root / 'paper-1.pdf'
pages = subprocess.check_output(
    ['pdftotext', '-layout', str(pdf), '-'], encoding='utf-8'
).split('\f')
labels = {}
for page, contents in enumerate(pages, 1):
    for label in re.findall(r'^\(([0-9AB]+\.\d+)\)', contents, re.M):
        labels.setdefault(label, page)
doc = root / 'docs/coverage.md'
rows = re.findall(r'^\| \(([0-9AB]+\.\d+)\) p\.([0-9]+) \|', doc.read_text(), re.M)
listed = {label: int(page) for label, page in rows}
if not labels or len(rows) != len(listed) or labels != listed:
    sys.exit(f'Check duplicate rows and mismatched references: {labels.items() ^ listed.items()}')
for file in (doc, root / 'README.md', root / 'verify/README.md'):
    for link in re.findall(r'\]\(([^)]+)\)', file.read_text()):
        if '://' not in link and not (file.parent / link.split('#')[0]).exists():
            sys.exit(f'Broken link in {file}: {link}')
print(f'Checked {len(labels)} numbered display references, page numbers and local documentation links.')
