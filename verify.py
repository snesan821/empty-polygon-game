#!/usr/bin/env python3
"""Small exact tests for the speed paper. Run with Python 3.9 or later."""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from random import Random

if not __debug__:
    raise SystemExit("Please run without -O so the checks are active.")


def orient(a, b, c):
    return (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])


def inside(a, b, c, p):
    return all(orient(x, y, p)*orient(a, b, c) > 0
               for x, y in ((a, b), (b, c), (c, a)))


def general(points):
    assert len(set(points)) == len(points)
    assert all(orient(*t) for t in combinations(points, 3))


def hull(points):
    def chain(seq):
        out = []
        for p in seq:
            while len(out) > 1 and orient(out[-2], out[-1], p) <= 0:
                out.pop()
            out.append(p)
        return out[:-1]
    pts = sorted(points)
    return chain(pts) + chain(reversed(pts))


def contains(poly, p):
    return all(orient(a, b, p) >= 0 for a, b in zip(poly, poly[1:]+poly[:1]))


def mix(p, q, t):
    return tuple(a+(b-a)*t for a, b in zip(p, q))


def check_hole(vertices, board):
    poly = hull(vertices)
    assert len(poly) == len(vertices)
    assert all(p in poly or not contains(poly, p) for p in board)
    return poly


def extend(poly, board):
    # Step outwards across the middle of the first edge.
    a, b = poly[:2]
    x, y = mix(a, b, F(1, 2))
    for i in range(1, 200):
        r = F(1, 2**i)
        p = x+r*(b[1]-a[1]), y-r*(b[0]-a[0])
        new = hull(poly+[p])
        if len(new) > len(poly) and all(t in poly or not contains(new, t) for t in board):
            if not all(orient(u, v, p) for u, v in combinations(board, 2)):
                continue
            check_hole(poly+[p], board+[p])
            return p
    raise AssertionError("no extension")


def inverse(p, sign, theta):
    x, y = p
    assert 1-sign*y > 0
    return ((x-theta*y)/(1-sign*y), y/(1-sign*y))


def strip():
    total = 0
    for sign, side, theta in product([-1, 1], [-1, 1], [F(-3, 2), F(7, 13)]):
        c = F(-2), sign*F(1, 2)
        def point(x, y):
            return c[0]+side*x, c[1]+sign*y
        def original(p):
            return inverse(p, sign, theta)
        for r in [F(1, 1000), F(1, 10)]:
            for s, t in [(F(0), F(1, 10**9)), (F(-1), F(1)), (F(1), F(2))]:
                a, b = point(-r, -r*s), point(-2*r, -2*r*t)
                gap = (t-s)/2
                h = min(F(1, 100), r*gap/8)
                M = 2/r+3
                guards = [original(point(h/(4*M), e*h)) for e in [-1, 1]]
                for X in [r, 10*r, 10**30]:
                    for Y in [F(0), F(-1, 2), F(1, 2)-F(1, 10**8), X*(t+s)/2, X*t]:
                        if Y >= F(1, 2) or Y < F(-1, 2):
                            continue
                        d = point(X, Y)
                        assert any(inside(original(c), original(v), original(d), g)
                                   for v in [a, b] for g in guards)
                        total += 1
    # An empty set of five would have at least one non-extreme with two predecessors.
    for order in permutations(range(5)):
        assert any(0 < k < 4 for k in order[2:])
    print(total, 'exact guard tests and 120 orderings passed')


O = (F(0), F(0))


def ray(s, t):
    return (s*t, t)


def collision():
    count = 0
    for sign, length in product([-1, 1], [F(1, 10**12), F(1, 2), F(1), F(10**12)]):
        t = sign*length
        c = ray(0, F(1))
        A = [(-1, F(-2, 3)), (-2, F(7, 3)), (1, F(4, 5)), (3, F(-2))]
        s = F(1, 10**8)
        q = ray(s, 1+F(1, 10**4))
        inward = ray(0, 1-F(1, 10**35))
        d = ray(s, t)
        r = ray(s**4, 1+F(1, 10**9))
        remote = ray(s**4, sign*F(1, 10**44))
        h = F(1, 10**48)
        pair = [ray(s+h*h, t*(1+i*h)) for i in [-1, 1]]
        board = A+[c, q, inward, d, r, remote]+pair
        assert all(orient(*triple) for triple in combinations(board, 3))
        assert not any(orient(O, x, y) for x, y in [(c, inward), (d, q), (r, remote), pair])
        # Test the old center against this arrival.
        for a, b in combinations(A, 2):
            if a[0]*b[0] > 0 and a[0]*d[0] < 0:
                assert any(inside(c, v, d, g) for v in (a, b) for g in (inward, r)), (t, a, b)
        for a in A+[c]:
            # The ray towards the old axis handles that whole side.
            g = remote if orient(O, d, a)*orient(O, d, remote) > 0 else pair[0]
            assert inside(O, d, a, g)
            for x, y in product([-1, 1], [-1, 1]):
                e = (x*F(1, 10**144), y*F(1, 10**147))
                assert inside(e, d, a, g)
                count += 1
        for a, b in combinations(A+[c], 2):
            if orient(O, d, a)*orient(O, d, b) < 0:
                assert any(inside(d, a, b, g) for g in pair)
    print(count, 'exact tests near the reference point, including opposite rays')


def cut(poly, a, b):
    result = []
    for p, q in zip(poly, poly[1:]+poly[:1]):
        P, R = orient(a, b, p), orient(a, b, q)
        if P >= 0:
            result.append(p)
        if (P < 0 < R) or (P > 0 > R):
            result.append(mix(p, q, P/(P-R)))
    return result


def clip(poly, hull):
    for p, q in zip(hull, hull[1:]+hull[:1]):
        poly = cut(poly, p, q)
    return result_if_area(poly)


def result_if_area(poly):
    if len(poly) > 2 and any(orient(poly[0], p, q) != 0
                           for p, q in zip(poly[1:], poly[2:])):
        return poly
    return []


def generate(n):
    rng = Random(1227)
    eps = F(1, 10**12)
    base = [(F(rng.randrange(10000)), F(rng.randrange(10000))) for _ in range(2*n)]
    sites = [(x+(10**5 if i >= n else -10**5), y) for i, (x, y) in enumerate(base)]
    final = [(x, y+eps) for x, y in sites]
    hulls = []
    points = final.copy()
    for i, j in product(range(n), range(n, 2*n)):
        p, q = sites[i], sites[j]
        a = mix(base[i], base[j], F(1, 2))
        assert a == mix(p, q, F(1, 2))
        b = mix(p, q, F(rng.randrange(60000, 70000), 100000))
        points.extend([a, b])
        hulls.append([final[i], a, b, final[j]])
    assert all(orient(*t) for t in combinations(points, 3))
    for H in hulls:
        assert all(orient(*t) > 0 for t in combinations(H, 3))
        for t in points:
            if t not in H:
                assert any(orient(a, b, t) < 0 for a, b in zip(H, H[1:]+H[:1]))
    for i, j in combinations(range(len(hulls)), 2):
        overlap = clip(hulls[i], hulls[j])
        if not overlap:
            continue
        for k in range(j+1, len(hulls)):
            assert not clip(overlap, hulls[k])
    extend(hulls[0], points)
    print(len(points), 'points,', len(hulls), 'empty quadrilaterals, no common interior of three')


def barrier():
    rng = Random(1227)
    def sample():
        return F(rng.randrange(10**4, 10**5), 10**5)

    # Use the chart (x/y, 1/y) to straighten a pencil through the origin.
    def plane(p):
        x, y = p
        return x/y, 1/y

    c = (F(0), F(2))
    anchor = {(i, j):[(i*sample(), 2+j*sample()) for _ in range(2)]
            for i, j in product([-1, 1], repeat=2)}
    board = [c]+sum(anchor.values(), [])
    old = [(sample()*rng.choice([-1, 1]), 1+2*sample()) for _ in range(40)]
    assert all(orient(*t) for t in combinations(board+old, 3))
    count = 0
    for scale in [9, 30, 100]:
        gap = F(1, 10**scale)
        d = (gap, F(2))
        for fraction in [gap, F(1, 2), 1-gap]:
            mid = gap*fraction
            for i, j in product([-1, 1], repeat=2):
                center = c if i < 0 else d
                e = ((mid+center[0])/2, 2+j*gap*sample())
                assert all(orient(z, w, e) for z, w in combinations(board+old+[d], 2))
                for a in anchor[i, j]:
                    triangle = [center, e, a]
                    assert all(i*(x-mid) > 0 and j*(y-2) >= 0 for x, y in triangle)
                    assert all(not inside(*map(plane, triangle), plane(p)) for p in old)
                count += 1
    print(count, 'separated demands in the strip and radial charts')


def joins():
    # A grid of translation values detects any nonzero quadratic.
    cases = 0
    for a, b, c, d in product(range(-3, 4), repeat=4):
        if a*d == b*c:
            continue

        def det(x, y):
            return (-y)*((x+a-1)*(-x-c)-(y+b)*(x+c)) - x*((-y-b)*(-x-c)-(y+b)*(1-y-d))

        assert all(det(x, y) == 0 for x, y in product(range(3), repeat=2)) == (a == d and b == c == 0)
        cases += 1

    # Exercise the count with actual old witnesses. Some are a homothetic
    # copy prepared before the translation. A new point hits every copied cell.
    rng = Random(184)
    m = 64
    u, v = [[(rng.randrange(10**9), rng.randrange(10**9)) for _ in range(m)] for _ in range(2)]
    grid = [(x+a, y+b) for x, y in u for a, b in v]
    shift = (10**18+31, 10**21+3)
    translated = [(x+shift[0], y+shift[1]) for x, y in grid]
    old = [(2*x, 2*y) for x, y in grid[::41]]
    fresh = [tuple(2*x for x in shift), translated[1]]
    general(old+fresh)
    groups = [[], []]
    excluded = 0
    for i, p in enumerate(translated):
        if p in fresh or not orient(*fresh, p):
            excluded += 1
            continue
        for group, n in zip(groups, fresh):
            if any(not orient(n, o, p) for o in old):
                group.append(i)
                break
    assert groups[0] == list(range(0, m*m, 41))
    H = sum(map(len, groups))
    Q = sum(len(g)**2 for g in groups)
    t = len(fresh)
    assert H*H <= t*Q and Q <= 2*m**3+2*t+2*m*H
    assert excluded <= t*t and excluded+H+t*m < m*m
    print(cases, "determinants,", H, "old-new exclusions on a 64 by 64 board")


def protection():
    # Compare the product formula with an explicit list of stars. Attack
    # high-degree columns, lines off the sites, and whole unprotected rows.
    rng = Random(2505)
    n, h, D, s = 20, 3, 4, 2
    K = s+1
    rounds = 0
    for _ in range(24):
        rows = [[set(rng.sample(range(8*i, 8*i+8), D)) for i in range(h)]
                for j in range(n)]
        left, right, secured = set(), set(), set()

        def weights():
            return {(j, star): K**len(right.intersection(star))
                    for j, row in enumerate(rows) for star in product(*row)}

        def edges():
            return [(j, r) for j, row in enumerate(rows) for block in row for r in block]

        while True:
            unsafe = {r for j, r in edges()} - right
            if not unsafe:
                break
            before = weights()
            W = {r: sum(w for (j, star), w in before.items() if r in star) for r in unsafe}
            r = max(unsafe, key=W.get)
            if W[r] == 0:
                break
            j = next(j for j, star in before if r in star)
            secured.add((j, r))
            left.add(j)
            right.add(r)
            loss, overlap = 0, 0
            for turn in range(s):
                choices = {q for j, q in edges()} - right
                if choices and rng.random() < .7:
                    b = max(choices, key=W.get)
                    for row in rows:
                        if any(r in block for block in row):
                            overlap += K**h * D**(h-2)
                        for block in row:
                            block.discard(b)
                elif rng.randrange(2) and set(range(n))-left:
                    rows[min(set(range(n))-left)] = [set() for i in range(h)]
                    loss += K**h * D**h
                else:
                    for j, b in rng.sample(edges(), min(2, len(edges()))):
                        if (j, b) not in secured:
                            rows[j][b//8].discard(b)
                            loss += K**h * D**(h-1)
            assert secured.issubset(edges())
            after = weights()
            assert sum(before.values()) <= sum(after.values()) + loss + overlap
            assert sum(after.values()) == sum(
                product_size([len(g)+(K-1)*len(g & right) for g in row]) for row in rows)
            rounds += 1
    print(rounds, "weighted selection rounds")


def product_size(values):
    result = 1
    for v in values:
        result *= v
    return result


def fan():
    # Both signs on each side, two apertures. Far vertices come from pairs
    # on secured lines with the same original site, then both ends are lifted.
    rng = Random(621)
    eps, scale = F(1, 10**5), F(1, 10**12)
    p, q = (F(0), F(0)), (scale, F(0))
    rays = {}
    for side, aperture, sign in product((-1, 1), (1, 2), (-1, 1)):
        x = F(rng.randrange(10001, 20000), 1000)
        y = x*(F(aperture**2, 2)+F(rng.randrange(-500, 500), 10**5))
        end = side*x, sign*y
        a, b = [mix((0, -eps), end, t) for t in (F(1, 2), F(7, 10))]
        rays[side, aperture, sign] = [a, b, (end[0], end[1]+eps)]
    base = [p]+sum(rays.values(), [])
    general(base+[q])
    for far in rays.values():
        check_hole([p]+far, base)
        check_hole([p, q]+far, base+[q])
    total = 0
    for reflect, sign, u in product((False, True), (-1, 1),
                                    (F(1, 10**28), F(3, 100), F(13, 37), F(1, 2))):
        left = 1 if reflect else -1

        def point(x, y):
            return scale*(1-x if reflect else x), scale*y

        # Both old blockers hit all four respective extensions at p,q.
        b = point(u, sign*u/67)
        other = point(F(1, 2), -sign*F(1, 151))
        d = point(u/2, -sign*u/2)
        board = base+[q, b, other, d]
        general(board)
        for (side, aperture, direction), far in rays.items():
            assert contains(hull([p, q]+far), b if direction == sign else other)
        saved = []
        for side, center, aperture in ((left, q if reflect else p, 2),
                                       (-left, p if reflect else q, 1)):
            for direction in (-1, 1):
                far = rays[side, aperture, direction]
                poly = check_hole([center, d]+far, base+[q, b, d])
                assert all(direction*orient(center, d, v)*(-side) > 0 for v in far)
                if not contains(poly, other):
                    saved.append(poly)
        assert len(saved) >= 3
        # Put the last two blockers inside different candidates.
        replies = []
        for H in saved[:2]:
            z = tuple(sum(c for c in axis)/5 for axis in zip(*H))
            assert contains(H, z)
            replies.append(z)
        general(board+replies)
        check_hole(saved[-1], board+replies)
        extend(saved[-1], board+replies)
        total += 1
    print(total, "hexagon finishes including both reflections and near-endpoint blockers")


def extra_reply():
    # Use the full collection, including rays to the LEFT for the lower
    # pentagon on the right. Reflect the initial position as needed.
    rng = Random(12271)
    scale, lift = F(1, 10**10), F(1, 10**5)
    p, q = (F(0), F(0)), (scale, F(0))
    rays = {}
    for side, i in product((-1, 1), range(-6, 7)):
        x = F(rng.randrange(10001, 20000), 1000)
        end = side*x, x*(F(i, 2)+F(rng.randrange(-100, 100), 100000))
        a, b = [mix((0, -lift), end, t) for t in (F(1, 2), F(7, 10))]
        rays[side, i] = [a, b, (end[0], end[1]+lift)]
    base = [p, q]+sum(rays.values(), [])
    general(base)
    total = 0
    for t in (F(1, 10**22), F(3, 71), F(1, 11)):
        d = (t*scale, t*scale)
        first = [(2*t*scale, -t*scale/12), (F(3, 4)*scale, scale*t/31)]
        # The two left hulls and one right hull demand new points.
        left = [check_hole([p, d]+rays[-1, i], base+[d]+first) for i in (-4, 4)]
        right = [hull([q, d]+rays[1, i]) for i in (-1, 1)]
        fresh = [H for H in right if all(not contains(H, b) for b in first)]
        assert 2*t <= F(1, 4)
        for side, i in product((-1, 1), (-4, -1, 1, 4)):
            assert contains(check_hole([p, q]+rays[side, i], base), first[int(i > 0)])
        assert len(fresh) == 1

        def local(x, y):
            return t*scale*x, t*scale*(y+x)

        for u in (F(1, 10**19), F(1, 3), F(2, 3), 1-F(1, 10**19)):
            b = local(u, min(u, 1-u)/25)
            spare = local(F(2, 5), -F(1, 91))
            extra = mix(d, tuple(sum(vals)/5 for vals in zip(*fresh[0])), F(1, 10**24))
            assert contains(left[0], spare) and contains(left[1], b)
            assert contains(hull([p, d]+rays[1, 4]), b)
            assert contains(fresh[0], extra)
            near = u <= F(1, 2)
            v = u/2 if near else (1+u)/2
            e = local(v, -min(v, 1-v)*F(10001, 10000))  # Avoid the old horizontal.
            old = base+first+[d, b, extra, e]
            news = first+[d, b, extra, e, spare]
            general(news)
            assert all(orient(a, b, z) for a, b in combinations(base, 2) for z in news)
            assert all(orient(a, b, z) for a, b in combinations(news, 2) for z in base)
            # Translate the vertical components back through the shear.
            cases = [(p, -1, 2 if near else -1), (p, -1, -1 if near else -3),
                     (d, 1, 3 if near else 6), (d, -1, -6)]
            polys = [check_hole([a, e]+rays[side, i], old) for a, side, i in cases]
            assert sum(contains(H, spare) for H in polys) <= 1
            for H, G in combinations(polys, 2):
                assert not clip(H, G)
            saved = [H for H in polys if not contains(H, spare)]
            late = [tuple(sum(vals)/5 for vals in zip(*H)) for H in saved[:2]]
            board = old+[spare]+late
            assert all(orient(a, b, z) for a, b in combinations(old+[spare], 2) for z in late)
            assert all(orient(*late, z) for z in old+[spare])
            check_hole(saved[-1], board)
            extend(saved[-1], board)
            total += 1
    print(total, "finishes with a third reply, including one very close to the split")


def two_splits():
    # The restricted obstruction in Proposition 9. Check both sides for
    # each outer endpoint using finite triangles with actual far vertices.
    rng = Random(912)
    p, q = (F(0), F(0)), (F(1), F(0))
    eps = F(1, 10**12)
    guards = [(eps, eps/19), (1-eps, eps/21), (F(1, 2), -F(1, 70))]
    far = {}
    for end, direction in ((p, -1), (q, 1)):
        for side in (-1, 1):
            length = F(rng.randrange(11001, 16000), 1000)
            far[end, side] = (end[0]+direction*length, side*2*length)
            assert any(inside(p, q, far[end, side], b) for b in guards)
    old = [p, q]+guards+list(far.values())
    general(old)
    count = 0
    for x0 in [F(1, 10**k) for k in range(1, 27)] + [F(1, 2)]:
        for x in {x0, 1-x0}:
            for j in (-14, -8, -1, 1, 8, 14):
                d = x, min(x, 1-x)*F(j, 10)
                if any(not orient(a, b, d) for a, b in combinations(old, 2)):
                    continue
                hits = sum(any(inside(end, d, v, b) for b in guards)
                           for (end, side), v in far.items())
                assert hits >= 2
                count += 1
    assert count > 250
    print(count, "restricted second splits against the same three replies")


if __name__ == "__main__":
    strip()
    collision()
    barrier()
    joins()
    protection()
    generate(5)
    fan()
    extra_reply()
    two_splits()
