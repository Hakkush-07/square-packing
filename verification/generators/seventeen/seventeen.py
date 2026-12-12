"""Regenerate the two plain-text resolution traces after building Seventeen.Rules.

Run from the project root with lake env python3 verification/generators/seventeen/seventeen.py.
These are proof search hints. Lean checks the input clauses and every resolution.
"""

from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

QUERY = """import SquarePacking.CubePacking.Seventeen.Rules
open SquarePacking.CubePacking.Seventeen
#eval do
  for b in [false, true] do
    IO.println (String.intercalate " " (((rules b).map Rule.encode).map toString))"""


def literals(bits):
    while bits:
        low = bits & -bits
        position = low.bit_length() - 1
        yield (position // 2 + 1) * (-1 if position % 2 else 1)
        bits ^= low


def generate(line, name, solver, tmp):
    clauses = [set(literals(int(n))) for n in line.split()]
    cnf = tmp / "input.cnf"
    proof = tmp / "proof.lrat"
    with cnf.open("w") as f:
        print("p cnf", max(abs(x) for c in clauses for x in c), len(clauses), file=f)
        for c in clauses:
            print(*sorted(c, key=abs), 0, file=f)
    cmd = [solver, "-q", "--plain", "--lrat", "--no-binary", cnf, proof]
    if run(cmd).returncode != 20:
        raise RuntimeError(f"Expected UNSAT for {name}")

    # Reverse the unit propagation hints. Each step resolves the current
    # clause against the reason for one literal. Ignore redundant reasons.
    database = dict(enumerate(clauses, 1))
    steps = {}
    for line in proof.read_text().splitlines():
        if " d " in line:
            continue
        row = list(map(int, line.split()))
        split = row.index(0)
        number = row[0]
        source, *others = reversed(row[split + 1 : -1])
        current = database[source]
        chain = [(source, 0)]
        for j in others:
            reason = database[j]
            pivots = current.intersection(-x for x in reason)
            if not pivots:
                continue
            pivot, = pivots
            current = (current - {pivot}) | (reason - {-pivot})
            bit = 2 * (abs(pivot) - 1) + int(pivot < 0)
            assert bit < 1024
            chain.append((j, bit))
        assert current.issubset(row[1:split])
        database[number] = current
        steps[number] = chain
    last = max(steps)
    assert not database[last]

    # Retain just the ancestors of the empty clause. References start at zero.
    used = {last}
    for i, chain in reversed(steps.items()):
        if i in used:
            used.update(j for j, _ in chain)
    ids = {i + 1: i for i in range(len(clauses))}
    lines = []
    count = 0
    for i, chain in steps.items():
        if i not in used:
            continue
        items = [ids[chain[0][0]]] + [1024 * ids[j] + p for j, p in chain[1:]]
        lines.append(" ".join(map(str, items)))
        ids[i] = len(ids)
        count += len(items) - 1
    output = Path("SquarePacking/CubePacking/Seventeen") / (name + ".trace")
    output.write_text("\n".join(lines) + "\n")
    print(f"{name}: {len(clauses)} clauses, {len(lines)} chains, {count} resolutions")


def main():
    prefix = run(["lean", "--print-prefix"], capture_output=True, text=True, check=True)
    solver = Path(prefix.stdout.strip()) / "bin" / "cadical"
    result = run(["lean", "--stdin"], input=QUERY, capture_output=True, text=True, check=True)
    five, six = result.stdout.splitlines()
    with TemporaryDirectory() as tmp:
        generate(five, "Five", solver, Path(tmp))
        generate(six, "Six", solver, Path(tmp))


if __name__ == "__main__":
    main()
