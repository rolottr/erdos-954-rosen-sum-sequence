"""Reproduce the local statement module from a fixed Formal Conjectures blob."""
from hashlib import sha256
from pathlib import Path
import re
import sys
from urllib.request import urlopen

REVISION = "d3b74b2516d5aff14ed558968a7459b6718af234"
URL = (f"https://raw.githubusercontent.com/google-deepmind/formal-conjectures/{REVISION}/"
       "FormalConjectures/ErdosProblems/954.lean")
DIGEST = "255cdc3284e025c39db7e6772676207fdfba3cbe5ad3167c0deb4ad25c1c9462"


def adapt(blob):
    if sha256(blob).hexdigest() != DIGEST:
        raise SystemExit("Unexpected upstream SHA-256")
    text = blob.decode().replace("public import FormalConjecturesUtil", "public import Mathlib")
    text = re.sub(r"^@\[category.*\n", "", text, flags=re.M)
    text = text.replace("module\n", "module\n\n-- Adapted for Mathlib. The three problem statements are propositions.\n", 1)
    for name in ("erdos_954", "erdos_954.variants.upper", "erdos_954.variants.lower"):
        text = text.replace(f"theorem {name} :", f"def {name} : Prop :=")
    return text.replace(" := by\n  sorry\n", "\n").encode()


if __name__ == "__main__":
    with urlopen(URL, timeout=60) as response:
        expected = adapt(response.read())
    if Path("Upstream.lean").read_bytes() != expected:
        sys.exit("Upstream.lean differs from the adapted source")
    print("Pinned statements matched", REVISION)
