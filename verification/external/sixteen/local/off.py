"""Five possible placements of D away from the common face, up to exchanging y and z."""
import sys

from coords import check_width, patch, rectangles
from enum3 import F, M


def test(program, face, extras):
    def transform(point):
        x, y, z = point
        if face == 0:
            return (-x, y, z)
        if face == 2:
            return (-y, x, z)
        return (y, x, z)

    prescribed = [transform(M[i]) for i in (7, 10)]
    missing = set(M + F) - set(prescribed) - {F[1]}
    forbidden = sorted(missing | {transform(p) for p in extras})
    print(face, *check_width(program, 30, prescribed, forbidden))


def main(program):
    test(program, 0, set())
    test(program, 2, set())
    first, second = rectangles(M[5]), rectangles(M[11])
    test(program, 3, patch(7) | patch(3) | first)
    test(program, 3, patch(7) | patch(3) | second)
    test(program, 3, patch(7) | first | second | rectangles(M[3]) | {(600, 500, -600)})


if __name__ == '__main__':
    main(sys.argv[1] if len(sys.argv) > 1 else './width')
