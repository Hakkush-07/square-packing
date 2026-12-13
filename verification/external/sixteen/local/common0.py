"""Row 5. Test the owner of M0 and face centres 2 and 4."""
import sys

from coords import arrow, check_width, face_to_positive_x, patch
from enum3 import F, M


def main(program):
    edges, faces, transform = face_to_positive_x(2)
    marks = [M[0], F[2], F[4]]
    forbidden = sorted(set(M + F) - set(marks))
    extras = {(-196, -500, -500), (600, -600, -500), (600, -500, -600),
              (-200, 500, -500), (-200, -500, 500), (500, 0, 250), (500, 250, 0)}
    extras |= patch(0) | set.union(*(arrow(i) for i in (1, 2, 3, 4)))

    def score(point):
        return sum((x - y)**2 for p in marks for x, y in zip(point, p))

    forbidden.extend(sorted(extras - set(forbidden), key=lambda p: (score(p), p)))
    result = check_width(program, 32, [M[edges[0]], F[faces[4]]], list(map(transform, forbidden)))
    print('R0', result)


if __name__ == '__main__':
    main(sys.argv[1] if len(sys.argv) > 1 else './width')
