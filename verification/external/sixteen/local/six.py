"""Finite part of the six-miss argument, conditional on the local geometry.

Use one distinct edge and its shifted endpoint per active face-free tile.
Lean proves the full-corner exclusion in Sixteen.Isolated. The cross-edge,
double-edge, incidence and two-arrow rules remain local premises.
"""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import enum3 as e

if not __debug__:
    raise SystemExit("Enable Python assertions")


def directions(free):
    """All partial edge assignments allowed by the counts in SixMiss."""
    touching = sorted(set.union(*(e.star[v] for v in free)))
    choices = [[None] + sorted(free.intersection(e.edges[i])) for i in touching]
    for targets in product(*choices):
        w = {i: v for i, v in zip(touching, targets) if v is not None}
        if len(w) >= (7 if len(free) == 3 else 4):
            yield w


def full_corner(free, w):
    # All three neighbours covered. A triple at v could not share this target.
    return any(all(v ^ a not in free for a in e.axes)
               and all(w.get(i) == v for i in e.star[v]) for v in free)


def cross(free, w, group):
    for j in e.J:
        if group in e.around[j] or not e.around[j] <= w.keys():
            continue
        for v in free & e.face[j]:
            pair = e.star[v] & e.around[j]
            if all(w[i] == v and free.intersection(e.edges[i]) == {v} for i in pair):
                return True
    return False


def views(free, w, group=None):
    for edge, _, vertex in e.G:
        yield ({vertex[v] for v in free}, {edge[i]: vertex[v] for i, v in w.items()},
               None if group is None else edge[group])


def central(free, w, group):
    """Check both pairs of faces in the same coordinates as their shared point."""
    assert len(w) == 7
    for corners, arrows, exceptional in views(free, w, group):
        if corners == {7, 3, 5}:
            assert arrows.keys() == e.star[7] | e.star[3] | e.star[5]
            if exceptional is not None:
                assert e.edges[exceptional] == (6, 7) and arrows[exceptional] == 7
            faces, point = (2, 4), (0, -500, -500)
        elif corners == {7, 3, 4}:
            pair = {e.edges.index((0, 4)), e.edges.index((4, 6))}
            if arrows.keys() != e.star[7] | e.star[3] | pair:
                continue
            assert exceptional is None
            faces, point = (0, 4), (-500, 0, -500)
        else:
            continue
        for j in faces:
            v, = corners & e.face[j]
            incoming = e.around[j] & arrows.keys()
            assert incoming == e.around[j] & e.star[v] and exceptional not in incoming
            assert all(arrows[i] == v for i in incoming)
        # If the negative face owners take both remaining midpoints on
        # their respective faces, they must both own this same point.
        shared, = e.around[faces[0]] & e.around[faces[1]]
        assert shared not in arrows and e.M[shared] == point
        return 'isolated' if 0 in faces else ('grouped' if group is not None else 'path')
    raise AssertionError((free, w, group))


def opposite_pair(indices):
    return any(i in indices and k in indices for (i, _), k in e.opposite.items())


def diagonal(free, w):
    assert len(w) == 4 and sorted(Counter(w.values()).values()) == [2, 2]
    # Local incidence and face test, with one owner per face centre.
    if opposite_pair(w):
        return 'opposite arrows'
    faces = []
    for v in free:
        pair = {i for i in w if w[i] == v}
        j, = [j for j in e.J if pair <= e.around[j]]
        assert e.face[j] & free == {v}
        faces.append(j)
    a, b = faces
    # The two-arrow rule allocates both other midpoints on each face.
    if e.around[a] & e.around[b]:
        return 'shared midpoint'
    assert a ^ b == 1 and set(free) == {min(free), min(free) ^ 7}
    assert any(corners == {1, 6} and arrows.keys() ==
               (e.star[1] & e.around[1]) | (e.star[6] & e.around[0])
               for corners, arrows, _ in views(free, w))
    return 'cycle'


def cycles():
    """Both cyclic directions in the normalized body-diagonal case."""
    spare = e.I - e.around[0] - e.around[1]
    sides = (2, 3, 4, 5)
    found = []
    for choice in product(*(e.around[j] & spare for j in sides)):
        if len(set(choice)) == 4:
            points = dict(zip(sides, (e.M[i] for i in choice)))
            found.append((points[3], points[5]))
    assert sorted(found) == [((0, 500, z), (0, -z, 500)) for z in (-500, 500)]


def adjacent(free, w, counts):
    # Send the common edge to (0++). Its two incident faces are +y and +z.
    _, arrows, _ = next(view for view in views(free, w) if view[0] == {6, 7})
    incident = e.star[6] | e.star[7]
    common, = e.star[6] & e.star[7]
    sides = (3, 5)
    pairs = {j: (incident & e.around[j]) - {common} for j in sides}
    assert len(arrows) in (4, 5)
    if len(arrows) == 5:
        # Among six possible shifts, only the other common shift is spare.
        assert arrows.keys() == incident
        assert [(i, v) for v in (6, 7) for i in e.star[v] if arrows[i] != v] == [
            (common, arrows[common] ^ 1)]
        counts['five'] += 1
        return

    missing, = incident - arrows.keys()
    counts['common missing' if missing == common else 'outer missing'] += 1
    # With all four wings full, the satellite implication applies first
    # across a complete parallel pair, then across the other pair.
    first = next(j for j in sides if pairs[j] <= arrows.keys())
    other, = set(sides) - {first}
    assert pairs[other] <= arrows.keys() | {missing}
    if missing not in e.around[first]:
        assert missing in pairs[other]
    else:
        assert missing == common

    for i, v in arrows.items():
        # A possible double exception owns two midpoints and both shifts at v.
        if missing in e.star[v]:
            third, = e.star[v] - {missing, i}
            # A third arrow from a covered corner excludes the double.
            # At the common edge the other end is free, so keep both signs.
            if third == common:
                assert third == common and {i, missing} == e.star[v] - {common}
                for j in sides:
                    far, = e.around[j] - incident
                    assert not set(e.edges[far]) & {6, 7}
                counts['half rectangles'] += 1
        # A whole triple prevents every other edge from using its target.
        if list(arrows.values()).count(v) == 1:
            assert arrows.keys() - {i} == e.star[v ^ 1] and i != common
            counts['whole triple'] += 1
        # Three marks without a triple require two free endpoints by the far test.
        if i == common:
            assert any(pair <= arrows.keys() - {i} for pair in pairs.values())
            counts['split triple'] += 1


def five_faces():
    # When both common-edge faces are forbidden as singletons, the remaining
    # five nonempty disjoint sets of face centres must have this partition.
    common = {3, 5}
    partitions = {frozenset(frozenset(j for j in e.J if owners[j] == i) for i in range(5))
                  for owners in product(range(6), repeat=6) if set(range(5)) <= set(owners)}
    allowed = [p for p in partitions if not any({j} in p for j in common)]
    assert allowed == [frozenset([frozenset(common)] + [frozenset({j}) for j in e.J - common])]


def main():
    counts = Counter()
    for size in (2, 3):
        for vertices in combinations(sorted(e.V), size):
            free = set(vertices)
            for w in directions(free):
                if full_corner(free, w):
                    counts['full corner'] += 1
                elif size == 3:
                    # At most one triple by the light budget. Its target has
                    # no other incoming edge by disjointness of shifted marks.
                    multiplicity = Counter(w.values())
                    groups = [None] + [i for i, v in w.items() if multiplicity[v] == 1]
                    for group in groups:
                        if cross(free, w, group):
                            counts['cross'] += 1
                        else:
                            counts[central(free, w, group)] += 1
                elif tuple(vertices) in e.edges:
                    adjacent(free, w, counts)
                else:
                    counts[diagonal(free, w)] += 1
    cycles()
    five_faces()
    # Labelled cases before identifying symmetric views. The exception
    # counters refine the four-edge cases and can overlap with each other.
    assert counts == {
        'full corner': 840, 'cross': 48, 'path': 96, 'grouped': 24, 'isolated': 96,
        'opposite arrows': 84, 'shared midpoint': 48, 'cycle': 12,
        'common missing': 12, 'outer missing': 96, 'five': 24,
        'half rectangles': 96, 'whole triple': 48, 'split triple': 96,
    }
    print('Six-miss incidence checks', dict(sorted(counts.items())))


if __name__ == '__main__':
    main()
