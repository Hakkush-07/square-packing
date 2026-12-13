"""The twenty marks and five centre boxes, in thousandths about the container centre."""
from pathlib import Path


def read_inputs():
    lines = Path(__file__).with_name("inputs.txt").read_text().splitlines()
    marks = [tuple(map(int, line.split())) for line in lines[:20]]
    if len(set(marks)) != 20 or any(len(p) != 3 for p in marks):
        raise ValueError("expected twenty distinct triples")
    boxes = {}
    for line in lines[20:]:
        name, *bounds = line.split()
        if name in boxes or len(bounds) != 6:
            raise ValueError(f"invalid centre box: {line}")
        values = list(map(int, bounds))
        boxes[name] = tuple(zip(values[::2], values[1::2]))
        if any(lo > hi for lo, hi in boxes[name]):
            raise ValueError(f"empty centre box: {line}")
    if set(boxes) != {"A", "B", "C1", "D", "C2"}:
        raise ValueError("expected the five named centre boxes")
    return marks, boxes
