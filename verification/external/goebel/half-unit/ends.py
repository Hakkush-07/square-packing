"""Choose the tiles at the two ends of a strip by bipartite matching.

The packed rectangles are passed to a separate, exact geometry checker.
"""

from fractions import Fraction as Q
from math import floor


def independent(edges):
    """Index sets of a maximum independent set, given left adjacency lists."""
    mate = {}

    def augment(i):
        if i in left:
            return False
        left.add(i)
        for j in edges[i]:
            if j not in mate or augment(mate[j]):
                mate[j] = i
                return True
        return False

    for i in range(len(edges)):
        left = set()
        augment(i)

    # Reachability along alternating paths from the unmatched left vertices.
    left = set(range(len(edges))) - set(mate.values())
    todo, blocked = list(left), set()
    while todo:
        for j in edges[todo.pop()]:
            blocked.add(j)
            if mate[j] not in left:
                left.add(mate[j])
                todo.append(mate[j])
    assert len(edges) - len(left) + len(blocked) == len(mate)
    return left, blocked


def end(c, s, H, n, Z, depth):
    """Left end. The first full interior stack begins at cx+sy=Z."""
    b = n-1
    z = Z-depth
    low = [min(b, floor((z-c*(i+1))/s)) for i in range(floor(z/c))]
    for i, count in enumerate(low):
        if count:
            yield i, 0, 1, 0, 1, count

    # The upright candidates touch the ceiling in columns. The tilted
    # candidates start on the floor, one unit apart in the rotated coordinate.
    upper = [(i, H-j-1) for i in range(floor((Z-H*s)/c))
             for j in range(b - (low[i] if i < len(low) else 0))]
    tilted = [((z+r)/c-s*j, c*j) for r in range(depth)
              for j in range(min(n, floor((z+r)/(s*c))))]
    edges = []
    # Two unit tiles overlap precisely when all four projection tests fail
    # to separate them. Compare doubled centres to avoid any rounding.
    for x, y in tilted:
        X0, Y0 = 2*x + c-s-1, 2*y + c+s-1
        adjacent = []
        for index, (u, v) in enumerate(upper):
            X, Y = X0-2*u, Y0-2*v
            if max(abs(X), abs(Y)) >= 1+c+s:
                continue
            if max(abs(c*X+s*Y), abs(c*Y-s*X)) < 1+c+s:
                adjacent.append(index)
        edges.append(adjacent)
    chosen, blocked = independent(edges)
    for i, (x, y) in enumerate(tilted):
        if i in chosen:
            yield x, y, c, s, 1, 1
    for i, (x, y) in enumerate(upper):
        if i not in blocked:
            yield x, y, 1, 0, 1, 1


def band(c, s, W, H, n, details):
    count, a, b, cut = details
    Z = Q(cut, 10**13)
    other = c*W+s*H-count-Z
    yield from end(c, s, H, n, Z, a)
    for j in range(count):
        yield (Z+j)/c, 0, c, s, 1, n
    for x, y, u, v, w, d in end(c, s, H, n, other, b):
        yield W-x, H-y, -u, -v, w, d


def packing(recipe):
    k, h0, p, n, left, top = recipe
    t, h = Q(p, 10**12), Q(h0, 10**8)
    c, s = (1-t*t)/(1+t*t), 2*t/(1+t*t)
    b, L = n-1, k+h
    q = k-b
    H = b+h
    assert 0 < h < 1 and c*c+s*s == 1
    if top is None:
        return k, h, [*band(c, s, L, H, n, left), (0, H, 1, 0, k, q)]
    pieces = list(band(c, s, q+h, H, n, left))
    # Quarter-turn the first strip to run up the left edge of the box.
    pieces = [(H-y, x, -v, u, w, d) for x, y, u, v, w, d in pieces]
    pieces.extend((b+1+x, q+y, u, v, w, d)
                  for x, y, u, v, w, d in band(c, s, q-1+h, H, n, top))
    pieces.extend([(H, 0, 1, 0, q, q), (0, q+h, 1, 0, b+1, b)])
    return k, h, pieces
