"""Reproduce the two finite computations with falsification and recovery tests."""
from pathlib import Path
import json
import runpy
import subprocess
import sys
import tempfile

spectral = Path("check/spectral/verify.py")
witness = Path("check/witness/verify_rosen_954.py")


def run(script, *args, status=0, marker=None):
    result = subprocess.run([sys.executable, "-I", "-B", script, *args],
                            stdout=subprocess.PIPE, text=True)
    print(result.stdout, end="", flush=True)
    if result.returncode != status or (marker and marker not in result.stdout):
        raise SystemExit(f"Unexpected result for {script} {args} (exit {result.returncode})")


for script, args, reason in [
    (spectral, ["--plant"], "contact at 2"),
    (spectral, ["--plant-threshold"], "peak "),
    (witness, ["--plant", "ctrl_bound"], "ctrl_upper_bound"),
    (witness, ["--plant", "corrupt_term"], "rosen_checkpoint_identity"),
    (witness, ["--plant", "gap_threshold"], "dominik_gap_ratio"),
]:
    run(script, *args, status=10, marker="VIOLATION: " + reason)

for script in [spectral, witness]:
    run(script, "--self-test", marker="CONTROL_OK")
    with tempfile.TemporaryDirectory() as work:
        copy = Path(work) / script.name
        copy.write_bytes(script.read_bytes())
        output = copy.with_name("constants.json")
        if script == spectral:
            run(copy, "--constants")
        else:
            run(copy, "--terms", witness.with_name("rosen_1e8_terms.txt"),
                "--write-constants", output)
        if json.loads(output.read_text()) != json.loads(script.with_name("constants.json").read_text()):
            raise SystemExit(f"Constants mismatch for {script}")

terms = list(map(int, witness.with_name("rosen_1e8_terms.txt").read_text().splitlines()))
if runpy.run_path(str(spectral))["greedy"](100_000_000) != terms:
    raise SystemExit("Full greedy regeneration disagrees with the witness")
print(f"Gate-0 passed. 2 packets, 5 distinct faults, restored controls, {len(terms)} terms regenerated.")
