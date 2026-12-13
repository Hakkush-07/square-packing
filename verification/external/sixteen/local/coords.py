"""Point lists and the input protocol for the three local width checks."""
from itertools import product
import subprocess

from enum3 import F, G, M, vtx


def rectangles(midpoint):
    """Six vertices of the two directed rectangles at an edge."""
    return {
        tuple(offset if value == 0 else value * (6 if axis == moved else 5) // 5
              for axis, value in enumerate(midpoint))
        for moved in range(3) for offset in (-200, 200)
    }


def arrow(edge):
    midpoint = M[edge]
    reach = {tuple(value * 68 // 50 if axis == moved else value
                   for axis, value in enumerate(midpoint))
             for moved, value in enumerate(midpoint) if value}
    return rectangles(midpoint) | reach


def patch(vertex):
    corner = vtx(vertex)
    return {tuple(sign * value // 500 for sign, value in zip(corner, point))
            for point in product((500, 600, 775), repeat=3)
            if min(point) == 500 and (max(point) <= 600 or sum(point) == 1775)}


def face_to_positive_x(face):
    """Use the first signed view in the checker's order that sends face to x+."""
    edges, faces, _ = next(view for view in G if view[1][face] == 1)
    basis = [F[faces[f]] for f in (1, 3, 5)]

    def transform(point):
        return tuple(sum(x * direction[axis] // 500 for x, direction in zip(point, basis))
                     for axis in range(3))

    return edges, faces, transform


def check_width(program, depth, prescribed, forbidden):
    """The positive x face centre is implicit. The other two hits are explicit."""
    if len(prescribed) != 2 or len(forbidden) > 64:
        raise ValueError('Width tests need two further hits and at most 64 missed points')
    values = [depth, len(forbidden), *(x for p in [*prescribed, *forbidden] for x in p)]
    reply = subprocess.run([program], input=' '.join(map(str, values)) + '\n',
                           stdout=subprocess.PIPE, text=True, check=True)
    result = list(map(int, reply.stdout.split()))
    if len(result) != 4 or result[0] != 1:
        raise RuntimeError(f'Unresolved width test: {result}')
    return result
