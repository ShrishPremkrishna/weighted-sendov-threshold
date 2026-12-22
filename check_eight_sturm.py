"""Independent arithmetic check for Theorem 1 using SymPy.

Rebuild the signs in a, integrate symbolically, and count real roots.
No code or data imports from check_eight.py.
"""

import sympy as s
from sympy import Rational as Q

a, t, c = s.symbols("a t c")
d = 1 - a
H = a + t * (1 - a**2)
U = a + t * d
lam = a * (1 - a**2) * t / H**2
L = 1 + a**2 - 2 * a * c
annulus = [
    # Minimum a, maximum E, separation radius.
    (".982", ".13", ".715"),
    (".972", ".20", ".694"),
    (".962", ".27", ".676"),
    (".95", ".36", ".656"),
    (".93", ".50", ".627"),
]


def require(test):
    if not test:
        raise ArithmeticError("failed comparison")


def check(expr, lo, hi=1, var=a):
    num, den = s.fraction(s.cancel(expr))
    if den.subs(var, lo) < 0:
        num, den = -num, -den
    for f in [num, den]:
        p = s.Poly(f, var, domain=s.QQ)
        if min(p.eval(lo), p.eval(hi)) <= 0 or p.count_roots(lo, hi):
            raise ArithmeticError((p, lo, hi))


def coefficients(m, lo):
    def I(f):
        return s.integrate(s.cancel(f * H**m), (t, 0, 1))

    J = I(1)
    g = s.cancel((J - 1) / d**2)
    check(-g, 0, lo)
    for y, start in [(Q(1, 2), lo), (Q(1, 3), Q(".9"))]:
        check((1 + (1 - a**2) * y - J**2) / d, start)

    def cap_D(h, start):
        check((1 - I(1 - h * lam + (h * lam)**2 / 2)) / d, start)

    cap_D(Q(1, 2), lo)
    check((1 - I(1 - Q(3, 4) * (1 - U**2))) / d, lo)
    if m == 7:
        start = Q(".9")
        cap_D(Q(".29"), start)
        check((1 - I(U)) / d, start)
        check((1 - I(1 - Q("7.1") * d * (1 - U))) / d**2, start)

    def T(beta):
        return (m * d - beta * (1 / a - a) - 54 * d**m / a) / d

    target = T(Q(".9"))
    M = d**2 + a / m
    if m % 2:
        check(Q(".6")**2 - M, lo)
    A = 1 + (108 / a) * [1, Q(".6")][m % 2] * M**(m // 2)
    check(target, lo)
    check(target * I(lam - lam**2) / d - A * g, lo)
    check(target * (1 - a**2) / (d * (J + 1)) - Q("1.3") * g, lo)
    check(target * I(1 - U**2) / (2 * d) - g, lo, 1 if m < 7 else Q(".69"))
    if m < 7:
        return

    # Construct the position-dependent terms from the squared ratio at |z|=1.
    X = a + (1 / a - a) * t
    ratio2 = (X**2 + 1 - 2 * c * X) / (1 / a**2 + 1 - 2 * c / a)
    linear = I((1 - U + (U**2 - ratio2) / 2) * L)
    squared = I((1 - ratio2) * L / 2)
    for b, l, r in [(squared, ".69", ".9"), (linear, ".9", ".93")]:
        f = s.cancel(target * b / d - c * g * L)
        check(s.diff(f, c, 2), Q(l), Q(r))
        check(-s.discriminant(f, c), Q(l), Q(r))

    f = s.cancel(T(Q(".89")) * linear / d - c * g * L)
    check(s.diff(f, c, 2), Q(".93"))
    hi = Q(1)
    for row in annulus:
        l, u, R = map(Q, row)
        require(Q("7.1") * (1 - l) <= u)
        boundary = (1 + a**2 - R**2) / (2 * a)
        check(f.subs(c, boundary), l, hi)
        check(-s.diff(f, c).subs(c, boundary), l, hi)
        hi = l
    require(hi == Q(".93"))


def separation(u, R):
    # Build the diagonal integral directly and reduce modulo y^2 = 1-x^2.
    x, y, v = s.symbols("x y v")
    diag = s.integrate((1 - t * R * (x + s.I * y))**7, (t, 0, 1))
    base = s.rem(s.expand(diag * diag.subs(y, -y)), y**2 + x**2 - 1, y)
    require(0 < R < Q(3, 4) and 0 < u < 1)

    # In v=1-t, integrate each side of the absolute value separately.
    k = Q(2, 3)
    scale = 10**7
    n, h = int(u.p), int(u.q)
    root, _ = s.integer_nthroot(int(scale**h / k**n), h)
    upper = Q(root + 1, scale)
    require(upper**h * k**n >= 1)
    Z = (1 - R * (1 - v) * x)**2 + R**2 * (1 - v)**2 * (1 - x**2)
    err = 0
    for (j,), poly in s.Poly(s.expand((Z**3 + Z**4) / 2), v).terms():
        # Substitute v=k*y^h, hence (v/k)^u=y^n. Integrate to y=1
        # and from y=1 to y=k^(-1/h), rounding y^n only at the top.
        weight = h * k**(j + 1) * y**(h * (j + 1) - 1)
        left = s.integrate(weight * (1 - y**n), (y, 0, 1))
        right = upper * h / (h * (j + 1) + n) - Q(1, j + 1) + left
        err += poly * (left + right)
    check(base - err**2, -1, 1, x)


if __name__ == "__main__":
    for l, r, bottom in [(Q(".5"), Q(".9"), Q(1, 3)), (Q(".9"), 1, Q(".5"))]:
        for x in (l, r):
            for z in (bottom, 1):
                require((x**2 + z)**2 / (8 * x * z) <= Q(9, 16))
    for degree, start in [(5, ".7"), (6, ".6"), (7, ".5")]:
        coefficients(degree, Q(start))
        print("Coefficient tests passed for", degree + 1, "sites")
    for _, exponent, radius in annulus:
        separation(Q(exponent), Q(radius))
        print("Separation passed at", radius)
