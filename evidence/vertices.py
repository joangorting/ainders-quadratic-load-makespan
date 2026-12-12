"""Exact vertex checks for the normalized scheduling inequalities."""
from fractions import Fraction as F
from itertools import combinations
from math import gcd


# Coordinates are homogeneous integers: y_i=v[i]/v[-1], y_m=1.
def clip(vertices, halfspace):
    scores = [(v, halfspace(v)) for v in vertices]
    kept = {v for v, score in scores if score >= 0}
    for v, p in scores:
        if p <= 0:
            continue
        for w, n in scores:
            if n < 0:
                u = tuple(p * a - n * b for a, b in zip(w, v))
                g = gcd(*u)
                kept.add(tuple(a // g for a in u))
    return kept


def check_dimension(m, h, predecessor):
    floor = h / (2 * predecessor)
    num, den = h.numerator, h.denominator
    simplex = {(floor.numerator,) * k + (floor.denominator,) * (m-k) for k in range(m)}
    def narrow(v):
        return 3*v[0]-2*v[1] if m < 6 else v[-1]-3*(v[1]-v[0])

    def peak(v):
        threshold = num * v[-1]
        value = (m-1)*threshold**2 + (den*sum(v)-threshold)**2 - (m-1)*den**2*sum(t*t for t in v)
        return F(value, (den*v[-1])**2)

    def test(v, z):
        scale = v[-1]
        threshold = h * scale
        value = (m-2)*(threshold**2 + z**2) + (sum(v)-threshold-z)**2 - (m-2)*sum(t*t for t in v)
        return value / scale**2

    def signs(v, z, lower):
        first = (m-1)*h*v[-1] + z - sum(v)
        second = (m-1)*z + h*v[-1] - sum(v)
        if first < 0 or (second > 0 if lower else second < 0):
            raise ValueError(f"gradient sign failed for m={m}")

    narrow_rows = clip(simplex, narrow)
    remaining = narrow_rows
    if m == 4:
        remaining = clip(remaining, lambda v: 3*v[-1]-10*(v[1]-v[0]))

    cases = [(lambda v: 3*den*sum(v)-(2*m+1)*num*v[-1],),
             (lambda v: 2*den*v[0]-num*v[-1],)]
    for i, j in [(0,i) for i in range(m)] + list(combinations(range(m), 2)):
        cases.append((lambda v, i=i, j=j: den*(v[i]+v[j])-num*v[-1],
                      lambda v, j=j: den*(sum(v)-(m-1)*v[j])-num*v[-1]))
    values = []
    for case in cases:
        region = remaining
        for condition in case:
            region = clip(region, condition)
        values.extend(peak(v) for v in region)

    separated = clip(simplex, lambda v: -narrow(v))
    result = [min(values)]
    for i in (0, 1):
        for v in separated:
            signs(v, v[i], i == 0)
        result.append(min(test(v, v[i]) for v in separated))
    if m == 4:
        exchange = clip(narrow_rows, lambda v: 10*(v[1]-v[0])-3*v[-1])
        for index, z in enumerate((lambda v: F(73,100)*v[-1], lambda v: F(9,10)*v[-1],
                                   lambda v: v[1]-v[0]+h*v[-1]/2)):
            for v in exchange:
                signs(v, z(v), index == 0)
            pairs = []
            for v in exchange:
                for w in exchange:
                    # Homogeneous integer coordinates for the affine midpoint.
                    mid = tuple(a*w[-1] + b*v[-1] for a,b in zip(v,w))
                    pairs.append(2*test(mid,z(mid)) - (test(v,z(v))+test(w,z(w)))/2)
            result.append(min(pairs))
    return len(cases), tuple(result)


def verify_vertices():
    cases = (
        (4, F(29,25), F(13,12), 12,
         (F(1,1000), F(48,625), F(203,21125), F(91,10000), F(83,22500), F(211,22500))),
        (5, F(99,80), F(29,25), 17, (F(489,107648), F(361,1600), F(127413,10764800))),
        (6, F(129,100), F(99,80), 23, (F(191,27225), F(841,2000), F(2537,242000))),
    )
    for m,h,r,count,expected in cases:
        if check_dimension(m,h,r) != (count,expected):
            raise ValueError(f"vertex certificate mismatch for m={m}")
    for m,h,expected in ((4,F(3,2),(4,1,0)), (5,F(8,5),(F(33,5),F(12,5),F(1,5),0))):
        values = tuple((m-1)*h*h + (k-h)**2 - (m-1)*k for k in range(1,m))
        if values != expected:
            raise ValueError(f"spread certificate mismatch for m={m}")
    print("Vertex replay passed: 12, 17 and 23 peak cases, gradient signs, exchange and spread tests.")
