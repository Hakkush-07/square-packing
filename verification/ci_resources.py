"""Measure runner-wide memory and disk use across Lean job steps on Linux."""

import argparse
import json
import os
from pathlib import Path
import shutil
import time


def memory_used(meminfo=Path("/proc/meminfo")):
    """Exclude reclaimable memory using Linux's estimate of available RAM."""
    if not meminfo.is_file():
        return None
    fields = {}
    for line in meminfo.read_text().splitlines():
        key, _, value = line.partition(":")
        if key in ("MemTotal", "MemAvailable"):
            fields[key] = int(value.split()[0])
    if len(fields) == 2:
        return (fields["MemTotal"] - fields["MemAvailable"]) * 1024
    return None


def snapshot():
    return {"time": time.monotonic(), "free": shutil.disk_usage(".").free,
            "used": memory_used()}


def gib(size):
    return "n/a" if size is None else f"{size / 2**30:.2f}"


def summary(marks, samples):
    lines = [
        "## Lean runner resources",
        "",
        "| Phase | Elapsed | Free disk | Minimum free | RAM used | Peak RAM | Samples |",
        "| --- | ---: | ---: | ---: | ---: | ---: | ---: |",
    ]
    for title, start, end in (
        ("Lean setup and build", "start", "built"),
        ("Proof and input checks", "built", "replay"),
        ("Kernel replay", "replay", "finish"),
    ):
        if start not in marks:
            break
        a, b = marks[start], marks.get(end, marks["finish"])
        rows = [a, b] + [s for s in samples if a["time"] <= s["time"] <= b["time"]]
        peak = max((s["used"] for s in rows if s["used"] is not None), default=None)
        lines.append(
            f"| {title} | {b['time'] - a['time']:.1f} s | {gib(a['free'])} → {gib(b['free'])} "
            f"| {gib(min(s['free'] for s in rows))} | {gib(a['used'])} → {gib(b['used'])} "
            f"| {gib(peak)} | {len(rows)} |"
        )
    lines.extend(["", "Arrows show sizes in GiB at the start and end of each phase. "
                  "RAM covers the whole runner. Samples include both endpoints and "
                  "readings every five seconds, so brief peaks can be missed."])
    if not samples:
        lines.append("Only the phase boundaries were available.")
    if "replay" not in marks:
        lines.extend(["", "Kernel replay did not start."])
    return "\n".join(lines) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", choices=["start", "watch", "built", "replay", "finish"])
    stage = parser.parse_args().stage
    directory = Path(os.environ["RUNNER_TEMP"]) / "square-packing-resources"
    marks = directory / "phases.json"
    samples = directory / "samples.jsonl"
    if stage == "start":
        directory.mkdir()
        samples.touch()
    if stage == "watch":
        # A single sampler spans the composite build action and the replay.
        with samples.open("a", encoding="utf-8") as log:
            while marks.exists() and "finish" not in json.loads(marks.read_text()):
                print(json.dumps(snapshot()), file=log, flush=True)
                time.sleep(5)
        return

    phases = {} if stage == "start" else json.loads(marks.read_text())
    row = phases[stage] = snapshot()
    # The sampler must always see a complete set of phase boundaries.
    temp = marks.with_suffix(".tmp")
    temp.write_text(json.dumps(phases))
    temp.replace(marks)
    print(f"{stage} — {gib(row['free'])} GiB free disk, {gib(row['used'])} GiB RAM used")
    if stage == "finish":
        text = summary(phases, [json.loads(line) for line in samples.read_text().splitlines()])
        print(text)
        with open(os.environ["GITHUB_STEP_SUMMARY"], "a", encoding="utf-8") as output:
            output.write(text)


if __name__ == "__main__":
    main()
