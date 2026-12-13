"""Enumerate edge assignments by choosing groups first, then directed edges.

Distances are in thousandths. A row records available vertices, arrows, single
and paired face assignments, groups with their targets, and D's face centre.
The second construction in independent.py uses its own incidence tables.
"""
from collections import Counter
from itertools import combinations, permutations, product

axes = (1, 2, 4)
V = set(range(8))
edges = [(v, v + axis) for v in range(8) for axis in axes if not v & axis]
I = set(range(12))
J = set(range(6))
face = [{v for v in V if v & axis == side} for axis in axes for side in (0, axis)]
around = [{i for i in I if set(edges[i]) <= vertices} for vertices in face]
star = [{i for i in I if v in edges[i]} for v in range(8)]
opposite = {(i, j): next(k for k in around[j] if set(edges[k]).isdisjoint(edges[i]))
            for j in J for i in around[j]}
X = frozenset(star[7] & around[1])  # The two edges of the repeated owner.
single_edges = I - X


def vtx(vertex):
    return tuple(500 if vertex & axis else -500 for axis in axes)


def mean(points):
    return tuple(sum(coordinate) // len(coordinate) for coordinate in zip(*points))


vertices = list(map(vtx, range(8)))
M = [mean([vertices[a], vertices[b]]) for a, b in edges]
F = [mean([vertices[v] for v in side]) for side in face]


def symmetries():
    for order in permutations(range(3)):
        for signs in product((1, -1), repeat=3):
            def transform(point):
                return tuple(point[i] * sign for i, sign in zip(order, signs))
            yield tuple([points.index(transform(p)) for p in points] for points in (M, F, vertices))


G = list(symmetries())
G2 = [(edge, side, vertex) for edge, side, vertex in G if {edge[i] for i in X} == X]


def canon(available, arrows, singles, pairs, groups, centre):
    views = []
    for edge, side, vertex in G2:
        views.append((
            tuple(sorted(vertex[v] for v in available)),
            tuple(sorted(edge[i] for i in arrows)),
            tuple(sorted((edge[i], side[f]) for i, f in singles.items())),
            tuple(sorted((edge[i], *sorted(side[f] for f in faces)) for i, faces in pairs.items())),
            tuple(sorted((edge[i], vertex[v]) for i, v in groups.items())),
            side[centre] if centre >= 0 else centre,
        ))
    return min(views)


def face_assignments(available, arrows, groups, a, b, k, face_count):
    contributors = arrows | groups.keys()
    charges = [len(side - available) + len(around[j] & contributors) + (not b and j == 1)
               for j, side in enumerate(face)]
    if min(charges) < 4 or max(charges) > 5:
        return
    deficient = {j for j in J if charges[j] == 4}
    if len(deficient) != face_count:
        return
    if any(opposite[i, j] in arrows for j in deficient for i in around[j] & arrows):
        return
    for chosen in product(*(around[j] - contributors - X for j in deficient)):
        if len(set(chosen)) != face_count:
            continue
        singles = dict(zip(chosen, deficient))
        remaining = single_edges - contributors - set(chosen)
        for faces in permutations(J - deficient, 2 * k + b):
            pair_faces = list(zip(faces[:2*k:2], faces[1:2*k:2]))
            if any(first > second for first, second in pair_faces):
                continue
            used = deficient | set(faces)
            if a and any(j ^ 1 in used for j in used):
                continue
            pairs = dict(zip(remaining, pair_faces))
            yield canon(available, arrows, singles, pairs, groups, faces[-1] if b else -1)


def cases(a, b, k, h):
    """a central tiles, b centres in D, k other paired owners, h groups."""
    face_count = 6 - 3*a - 2*k - b
    arrow_count = 4 + 3*a + k + b - h
    if face_count < 0 or 2*h + k > 4:
        return
    for corners in combinations(V, 3 + a):
        available = set(corners)
        for targets in combinations(available, h):
            free = available - set(targets)
            if not b and not {3, 5, 7} & free:
                continue
            possible = single_edges & set().union(*(star[v] for v in free))
            if len(possible) < arrow_count:
                continue
            for chosen in product(*(star[v] & single_edges for v in targets)):
                if len(set(chosen)) != h:
                    continue
                groups = dict(zip(chosen, targets))
                for directed in combinations(possible - groups.keys(), arrow_count):
                    arrows = set(directed)
                    if any(star[v] <= arrows and all(v ^ axis not in available for axis in axes)
                           for v in free):
                        continue
                    yield from face_assignments(available, arrows, groups, a, b, k, face_count)


def opts():
    for key in product(range(2), range(2), range(4), range(3)):
        rows = sorted(set(cases(*key)))
        if rows:
            yield key, rows


if __name__ == '__main__':
    print(edges, X, G2)
    for key, rows in opts():
        print(key, len(rows), Counter(row[-1] for row in rows))
