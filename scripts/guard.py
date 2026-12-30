"""Check repository contents, source hygiene and checksum coverage."""
from pathlib import Path
import re
import subprocess
import sys


def git_files(*args):
    raw = subprocess.check_output(["git", "ls-files", "-z", *args])
    return {Path(f.decode()) for f in raw.split(b"\0") if f}


tracked = git_files()
extra = git_files("--others", "--exclude-standard")
if extra:
    sys.exit(f"Untracked files: {sorted(extra)}")
for file in tracked:
    if file.is_symlink() or any(parent.is_symlink() for parent in file.parents) or not file.is_file():
        sys.exit(f"Expected a regular file: {file}")
    text = file.read_text()
    if re.search(r"/(?:Users|home)/", text):
        sys.exit(f"Absolute home path: {file}")
    if file.suffix == ".lean":
        bad = re.search(r"\b(?:sorry|admit|native_decide|axiom|unsafe|implemented_by|extern)\b", text)
        if bad:
            sys.exit(f"Forbidden Lean construct in {file}: {bad.group()}")
if {p for p in tracked if p.suffix == ".lean"} != {Path(m + ".lean") for m in sys.argv[1:]}:
    sys.exit("Lean sources and replay list differ")
manifest = Path("SHA256SUMS")
entries = [Path(row.split("  ", 1)[1]) for row in manifest.read_text().splitlines()]
if set(entries) != tracked - {manifest} or len(entries) != len(set(entries)):
    sys.exit("Expected one checksum per tracked file except SHA256SUMS")
print("Repository checks passed")
