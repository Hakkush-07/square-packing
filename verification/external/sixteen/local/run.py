"""Check the reductions from normalized placements to the interval inputs.

Run this in addition to verify.sh. The root traces here inspect the actual
point arrays. Only the standalone searches certify infeasibility.
"""
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))

if not __debug__:
    raise SystemExit("Enable assertions")

import arrows
import boards
import cycles
import four
import inputs
import relays
import sides


def main():
    # Separate solver processes keep each group of implications independent.
    for name in ("bounds","curves","vertex","extensions","six","routing","faces"):
        subprocess.run([sys.executable,"-IBu",HERE/(name+".py")],check=True)
    boards.local()
    boards.repeated()
    boards.five()
    inputs.main()
    arrows.main()
    relays.main()
    four.main()
    cycles.main()
    sides.main()
    print("PASS sixteen-cube geometric reductions")


if __name__ == "__main__":
    main()
