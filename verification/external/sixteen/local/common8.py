"""Eight rows. D meets a five-point set whose every member lies in the owner of edge 8."""
import sys

from coords import arrow, check_width, face_to_positive_x, patch, rectangles
from enum3 import F, M


def main(program):
    probes = [(500, -200, z) for z in (0, 100, 150, 200, 250)]
    marks = [M[7], M[10], F[1]]
    missing = set(M + F) - set(marks)
    extras = arrow(3) | arrow(4) | patch(3) | patch(5) | patch(7)

    def score(point):
        return sum((x - y)**2 for p in marks for x, y in zip(point, p))

    extra_points = sorted(extras - set(probes) - missing, key=lambda p: (score(p), p))
    forbidden = (sorted(missing) + probes + extra_points)[:64]
    print('D', check_width(program, 32, marks[:2], forbidden))

    edges, faces, transform = face_to_positive_x(2)
    prescribed = [M[edges[8]], F[faces[4]]]
    missing = set(M + F) - set(prescribed + [F[1]])
    wings = rectangles(M[0]) | rectangles(M[4])
    for point in probes:
        forbidden = sorted(missing | {transform(p) for p in wings | {point}})
        print(point, check_width(program, 30, prescribed, forbidden))


if __name__ == '__main__':
    main(sys.argv[1] if len(sys.argv) > 1 else './width')
