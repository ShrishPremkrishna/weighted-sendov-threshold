"""Nine-site counterexample. Exact integer Schur test, no floating point."""
from math import gcd

D = 10**10
rows = [
    (0, 0, 54698),
    (2264725535, 6598196582, 58530),
    (8359058994, 9852250963, 54707),
    (14942594253, 8561396824, 54707),
    (19193145028, 3364979312, 54707),
]


def mul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, c in enumerate(a):
        for j, d in enumerate(b):
            out[i+j] += c*d
    return out


def certificate(rows):
    sites = rows + [(x, -y, w) for x, y, w in rows if y]
    assert len(sites) == len({(x, y) for x, y, w in sites}) == 9
    assert sum(w for x, y, w in sites) == 500000
    assert sites[0] == (0, 0, 54698)
    assert all(w > 54698 for _, _, w in sites[1:])
    assert all((x - 9777400000)**2 + y*y < 9999000000**2 for x, y, _ in sites)
    # Increasing powers. Each conjugate pair contributes a single quadratic.
    factors = [[-x, D] if not y else [x*x+y*y, -2*x*D, D*D] for x, y, _ in rows]
    p = [0] * 9
    for i, (_, _, w) in enumerate(rows):
        term = [j*c*w for j, c in enumerate(factors[i]) if j]
        for j, f in enumerate(factors):
            if j != i:
                term = mul(term, f)
        p = [c+d for c, d in zip(p, term, strict=True)]
    assert p[-1] == 500000*D**9
    return p


def verify():
    if not __debug__:
        raise RuntimeError("Run without -O so assertions execute.")
    p = certificate(rows)
    margins = []
    while len(p) > 1:
        a, b = p[0], p[-1]
        assert abs(a) > abs(b)
        margins.append((abs(a)-abs(b))*10**12 // abs(a))
        q = [a*c-b*d for c, d in zip(p, reversed(p))]
        assert q[-1] == 0
        g = gcd(*q)
        p = [c//g for c in q[:-1]]
    assert p[0] != 0
    print("Passed 9 sites, unique minimum at 0, cover < 0.9999, all zeros outside |z| ≤ 1.")
    print("Schur margins in trillionths rounded down:", *margins)


if __name__ == "__main__":
    verify()
