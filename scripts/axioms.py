"""List the named theorems and check every Lean axiom report."""
from collections import Counter
from pathlib import Path
import re
import subprocess
import sys

allowed = {"propext", "Classical.choice", "Quot.sound"}


def declarations(path):
    stack = []
    for line in path.read_text().splitlines():
        if line.startswith("namespace "):
            stack.append(line.split()[1])
        elif line.startswith("end "):
            if stack.pop() != line.split()[1]:
                sys.exit(f"Unmatched namespace in {path}")
        elif match := re.match(r"^(theorem|lemma) +(\S+)", line):
            yield match[1], ".".join([*stack, match[2]])
        elif re.search(r"\b(?:theorem|lemma)\s", line):
            sys.exit(f"Unrecognized declaration in {path}: {line}")
    if stack:
        sys.exit(f"Unclosed namespace in {path}")


def audit(modules):
    source = [f"import {m}" for m in modules]
    names = []
    counts = Counter()
    for module in modules:
        for kind, name in declarations(Path(module + ".lean")):
            names.append(name)
            counts[kind] += 1
            source.append(f"#print axioms {name}")
    report = subprocess.run(["lake", "env", "lean", "--stdin"], text=True,
                            input="\n".join(source) + "\n", stdout=subprocess.PIPE)
    print(report.stdout, end="")
    report.check_returncode()
    seen = set()
    distribution = Counter()
    for line in report.stdout.splitlines():
        match = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", line)
        if not match or match[1] in seen:
            sys.exit(f"Unexpected axiom report: {line}")
        seen.add(match[1])
        deps = frozenset(match[2].split(", ")) if match[2] else frozenset()
        if deps - allowed:
            sys.exit(f"Unapproved axioms for {match[1]}: {deps - allowed}")
        distribution[tuple(sorted(deps))] += 1
    if not seen or seen != set(names) or len(seen) != len(names):
        sys.exit(f"Missing or unexpected reports: {seen ^ set(names)}")
    print(f"Audited {len(seen)} declarations ({counts['theorem']} theorems, {counts['lemma']} lemmas)")
    for deps, count in distribution.items():
        print(count, ", ".join(deps) or "axiom-free")


if __name__ == "__main__":
    audit(sys.argv[1:])
