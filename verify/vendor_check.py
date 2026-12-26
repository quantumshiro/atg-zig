"""Check the OpenAI source snapshot, undoing only the documented Mathlib renames."""
import hashlib
import json
from pathlib import Path

COMMIT = "25d68c071b4859f800ddbe07a3d51f37830104d2"
ROOT = Path(__file__).resolve().parent
VENDOR = ROOT / "vendor/openai"

# Each edit gives a one-based local line number, the local text and
# the corresponding original text. Apply them from the end, preserving
# offsets. Both sides are checked, including edits that insert comments.
def original(body, edits, name):
    lines = body.splitlines(keepends=True)
    for first, local, upstream in reversed(edits):
        i = first - 1
        j = i + len(local.splitlines(keepends=True))
        if i < 0 or i > len(lines) or "".join(lines[i:j]) != local:
            raise SystemExit(f"Compatibility edit mismatch in {name} at {first}")
        lines[i:j] = upstream.splitlines(keepends=True)
    return "".join(lines)


def check():
    expected = {}
    for line in (ROOT / "upstream.sha256").read_text().splitlines():
        sha, name = line.split()
        expected[name] = sha
    actual = {f.relative_to(VENDOR).as_posix() for f in VENDOR.rglob("*.lean")}
    if actual != expected.keys():
        raise SystemExit(f"Unexpected source inventory: {actual ^ expected.keys()}")
    changes = json.loads((ROOT / "compatibility.json").read_text())
    if changes.keys() - actual:
        raise SystemExit("Compatibility edits refer to missing files")
    errors = []
    for name, sha in expected.items():
        body = original((VENDOR / name).read_text(), changes.get(name, []), name)
        if hashlib.sha256(body.encode()).hexdigest() != sha:
            errors.append(name)
    if errors:
        raise SystemExit("OpenAI source checksum mismatch: " + ", ".join(errors))
    print(f"Matched {len(expected)} original openai/math sources at {COMMIT[:12]}",flush=True)


if __name__ == "__main__":
    check()
