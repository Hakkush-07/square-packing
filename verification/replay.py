"""Replay each project and vendored module in a fresh Lean process."""

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import os
from pathlib import Path
import subprocess
import sys
import time


# The pinned LeanChecker routine accepts exactly one module. A success line
# identifies the module whose declarations actually finished replaying.
CHECK = """\
import LeanChecker
open Lean

#eval show IO Unit from do
  let some mod ← IO.getEnv "SQPACK_REPLAY_MODULE" | throw (IO.userError "missing module name")
  replayFromImports mod.toName
  IO.println s!"Replayed {mod}"
"""


def modules(root):
    """Use the same source trees as the Lake libraries."""
    def fail(error):
        raise error

    names = []
    for directory, library, has_root in (
        (root, "SquarePacking", True),
        (root / "vendor/lin", "CenteredMaximal", False),
        (root / "vendor/evand", "Sqpack", False),
        (root / "vendor/evand/above-int", "AboveInt", True),
    ):
        if has_root:
            source = directory / f"{library}.lean"
            if not source.is_file():
                raise FileNotFoundError(source)
            names.append(library)
        before = len(names)
        for folder, _, files in os.walk(directory / library, onerror=fail):
            for file in files:
                if file.endswith(".lean"):
                    path = (Path(folder) / file).relative_to(directory).with_suffix("")
                    names.append(".".join(path.parts))
        if len(names) == before:
            raise ValueError(f"No Lean sources in {directory / library}")
    if len(names) != len(set(names)):
        raise ValueError("Multiple source paths name the same Lean module")
    return sorted(names)


def check(name):
    start = time.monotonic()
    try:
        result = subprocess.run(
            ["lean", "--stdin"], input=CHECK, encoding="utf-8", errors="replace",
            env={**os.environ, "SQPACK_REPLAY_MODULE": name},
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        )
    except OSError as error:
        return time.monotonic() - start, str(error)
    elapsed = time.monotonic() - start
    if result.returncode:
        return elapsed, f"Lean exited with status {result.returncode}\n{result.stdout}"
    if f"Replayed {name}" not in result.stdout.splitlines():
        return elapsed, f"Missing replay confirmation for {name}\n{result.stdout}"
    return elapsed, None


def report(lines):
    text = "\n".join(lines) + "\n"
    print(text)
    if path := os.environ.get("GITHUB_STEP_SUMMARY"):
        with open(path, "a", encoding="utf-8") as summary:
            summary.write(text)


def replay(names, jobs):
    """Stop scheduling on failure and collect the other in-flight results."""
    start = time.monotonic()
    remaining = iter(names)
    pending = {}
    passed = {}
    failed = []
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while True:
            while not failed and len(pending) < jobs:
                name = next(remaining, None)
                if name is None:
                    break
                print(f"Replaying {name}")
                pending[pool.submit(check, name)] = name
            if not pending:
                break
            done, _ = wait(pending, return_when=FIRST_COMPLETED)
            for future in done:
                name = pending.pop(future)
                seconds, error = future.result()
                if error is None:
                    passed[name] = seconds
                else:
                    failed.append(name)
                    print(f"FAILED {name} ({seconds:.2f}s)\n{error}", file=sys.stderr)
                count = len(passed) + len(failed)
                print(f"[{count}/{len(names)}] {name} ({seconds:.2f}s)")

    elapsed = time.monotonic() - start
    skipped = len(names) - len(passed) - len(failed)
    success = bool(names) and not failed and not skipped and set(passed) == set(names)
    workers = "worker" if jobs == 1 else "workers"
    lines = [
        "## Lean kernel replay",
        "",
        f"**{'Passed' if success else 'Failed'}** in {elapsed:.1f} s with {jobs} {workers}.",
        "",
        "| Discovered | Passed | Failed | Not run |",
        "| ---: | ---: | ---: | ---: |",
        f"| {len(names)} | {len(passed)} | {len(failed)} | {skipped} |",
    ]
    if failed:
        lines.extend(["", "**Failed modules**", ""])
        lines.extend(f"- `{name}`" for name in sorted(failed))
    if passed:
        lines.extend(["", "| Slowest successful modules | Seconds |", "| --- | ---: |"])
        for name in sorted(passed, key=passed.get, reverse=True)[:5]:
            lines.append(f"| `{name}` | {passed[name]:.2f} |")
    report(lines)
    return success


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1, help="maximum concurrent Lean processes")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    try:
        names = modules(Path.cwd())
    except (OSError, ValueError) as error:
        report(["## Lean kernel replay", "", f"**Module discovery failed** — {error}"])
        return 1
    return 0 if replay(names, args.jobs) else 1


if __name__ == "__main__":
    sys.exit(main())
