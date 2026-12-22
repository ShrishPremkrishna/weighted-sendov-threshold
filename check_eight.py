"""Exact scalar inequalities for Theorem 1. Standard library only."""

from fractions import Fraction as F
from math import comb


def require(condition):
    if not condition:
        raise ArithmeticError("failed comparison")


class Poly(tuple):
    """Rational coefficients in increasing order."""

    def __new__(cls, *coeffs):
        return super().__new__(cls, map(F, coeffs))

    def __add__(self, other):
        if not isinstance(other, Poly):
            other = Poly(other)
        p = [F(0)] * max(len(self), len(other))
        for q in (self, other):
            for i, a in enumerate(q):
                p[i] += a
        return Poly(*p)

    __radd__ = __add__

    def __neg__(self):
        return Poly(*(-a for a in self))

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        if not isinstance(other, Poly):
            return Poly(*(a * other for a in self))
        p = [F(0)] * (len(self) + len(other) - 1)
        for i, a in enumerate(self):
            for j, b in enumerate(other):
                p[i + j] += a * b
        return Poly(*p)

    __rmul__ = __mul__

    def __pow__(self, n):
        require(type(n) is int and n >= 0)
        p = Poly(1)
        for _ in range(n):
            p *= self
        return p


def positive(p, left, right, depth=16):
    """All Bernstein coefficients strictly positive, bisecting as needed."""
    l, r = F(left), F(right)
    require(l < r)
    n = len(p) - 1
    # Power coefficients of p(l+(r-l)x), divided by binom(n,j).
    q = [
        (r - l) ** j * sum(comb(i, j) * p[i] * l ** (i - j) for i in range(j, n + 1))
        / comb(n, j)
        for j in range(n + 1)
    ]
    if all(sum(comb(i, j) * q[j] for j in range(i + 1)) > 0 for i in range(n + 1)):
        return
    if not depth:
        raise ArithmeticError((l, r, p))
    mid = (l + r) / 2
    positive(p, l, mid, depth - 1)
    positive(p, mid, r, depth - 1)


d = Poly(0, 1)
a = 1 - d
half, tenth = F(1, 2), F(1, 10)
# Right endpoint for d in thousandths, upper bound on E in hundredths,
# strict lower bound on the nearest site distance in thousandths.
ORIGIN = 54  # bound 20 * 3 * beta_*, multiplied by 1/a
ETA = F(3, 5)  # square root of the bound ETA**2 on d^2+a/m for odd m
rows = [(18, 13, 715), (28, 20, 694), (38, 27, 676), (50, 36, 656), (70, 50, 627)]


def integral(m, j):
    # Integral of H^m t^j on [0,1].
    return sum(F(comb(m, i), i + j + 1) * a**(m - i) * (1 - a**2)**i
               for i in range(m + 1))


def separation(u, R):
    k = F(2, 3)
    # Enclose k^(-u) from above by an integer power comparison.
    l, r = 10**10, 2 * 10**10
    while r - l > 1:
        h = (l + r) // 2
        if F(h, 10**10)**u.denominator * k**u.numerator < 1:
            l = h
        else:
            r = h
    upper = F(r, 10**10)
    require(upper**u.denominator * k**u.numerator >= 1)
    require(0 < u <= 1 and 0 < R < F(3, 4))

    # Moments of the error in v=1-t. Only round the one common power.
    V = [(2 * k**(j + 1) - 1) / (j + 1)
         + (upper - 2 * k**(j + 1)) / (j + 1 + u) for j in range(9)]
    M = [sum(comb(j, i) * (-1)**i * V[i] for i in range(j + 1)) for j in range(9)]
    x = Poly(0, 1)

    def moment_power(n):
        # Integral of (1-2Rxt+R^2 t^2)^n times the error bound.
        return sum(comb(n, i) * comb(n - i, j) * (-2 * R * x)**i * R**(2 * j)
                   * M[i + 2 * j] for i in range(n + 1) for j in range(n - i + 1))

    err = half * (moment_power(3) + moment_power(4))
    # |1-(1-q)^8|^2 on q=R exp(i theta), x=cos(theta).
    cosines = [Poly(1), x]
    for i in range(2, 9):
        cosines.append(2 * x * cosines[-1] - cosines[-2])
    real = sum(comb(8, i) * (-R)**i * cosines[i] for i in range(9))
    square = 1 + (1 - 2 * R * x + R**2)**8 - 2 * real
    positive(square - (8 * R * err)**2, -1, 1)


def check(m):
    end = {5: F(".3"), 6: F(".4"), 7: half}[m]
    J, J1, J2 = [integral(m, j) for j in range(3)]
    require(J[:2] == (1, 0))
    g = Poly(*J[2:])
    b1 = J - J1
    b2 = b1 - half * d * (J - 2 * J1 + J2)
    k = J1 - J2
    C = a * (1 + a) * integral(m - 2, 1)
    W = (a * (1 + a))**2 * integral(m - 4, 2)

    positive(-g, end, 1)
    # Y < 1/2, and Y < 1/3 for d <= 1/10.
    for y, r in [(half, end), (F(1, 3), tenth)]:
        positive(y * (1 + a) - d * g * (1 + J), 0, r)
    # D < 1/2 and E < 3/2.
    positive(half * (C - d * W * F(1, 4)) - d * g, 0, end)
    positive(F(3, 2) * b2 - d * g, 0, end)
    if m == 7:
        positive(b1 - d * g, 0, tenth)
        positive(F("7.1") * b1 - g, 0, tenth)
        h = F(".29")
        positive(h * (C - h * d * W * half) - d * g, 0, tenth)

    # a times T and a times the coefficient of D, respectively.
    def target(beta):
        return m * a - beta * (1 + a) - ORIGIN * d**(m - 1)

    T = target(F(".9"))
    L = d**2 + F(1, m) * a
    if m % 2:
        positive(ETA**2 - L, 0, end)
    A = a + 2 * ORIGIN * (ETA if m % 2 else 1) * L**(m // 2)
    positive(T, 0, end)
    positive(T * (C - d * W) - A * g, 0, end)
    positive(T * (1 + a) - F("1.3") * a * g * (1 + J), 0, end)
    positive(T * b2 - a * g, F(".31") if m == 7 else 0, end)
    if m < 7:
        return

    def quadratic(B, target_a):
        # In x=Re z: target_a [B(1+a^2-2ax)+dka(1+x)] - agx(1+a^2-2ax).
        return (target_a * (B * (1 + a**2) + d * k * a),
                target_a * (-2 * a * B + d * k * a) - a * g * (1 + a**2),
                2 * a**2 * g)

    for b, l, r in [(b1, F(".07"), tenth), (b2, tenth, F(".31"))]:
        p, q, h = quadratic(b, T)
        positive(h, l, r)
        positive(4 * p * h - q**2, l, r)

    p, q, h = quadratic(b1, target(F(".89")))
    positive(h, 0, F(".07"))
    left = F(0)
    for i, j, v in rows:
        right, u, R = F(i, 1000), F(j, 100), F(v, 1000)
        require(F("7.1") * right <= u)
        separation(u, R)
        # Decreasing up to x = X/(2a), and positive there.
        X = 1 + a**2 - R**2
        positive(-a * q - h * X, left, right)
        positive(4 * a**2 * p + 2 * a * q * X + h * X**2, left, right)
        if v == 656:
            # At the left endpoint of row four, enclose the ratio in (9).
            def at(poly):
                return sum(coef * left**i for i, coef in enumerate(poly))

            c = at(X) / (2 * at(a))
            lhs = at(target(F(".89"))) * (at(b1) + left * at(k*a) * (1+c) / R**2)
            rhs = at(a*g) * c
            require(rhs > 0 and F("1.0001116") < lhs/rhs < F("1.0001117"))
        left = right
    require(left == F(".07"))


def constants():
    """Scalar facts used in the prose outside the polynomial tests."""
    # E+D <= h and beta <= beta_*, using the bounds on E and D.
    for e, dd, h, beta in [(F("7.1") * tenth, F(".29"), 1, F(".89")),
                           (F(3, 2), half, 2, F(".9"))]:
        require(e + dd <= h)
        require(1 - 1 / (8 + e) <= beta)
        # |N(a)| <= Q/(1-D) < 20, then beta * 20 * 3 <= ORIGIN.
        require((8 + e) / (1 - dd) < 20)
        require(beta * 20 * 3 <= ORIGIN)
    # (a^2+s)^2/(8as) <= 9/16 at the corners, s=r^2, and the factor 1+E.
    for a0, s0 in [(half, F(".9")), (F(1, 3), 1)], [(F(".9"), 1), (half, 1)]:
        for aa in a0:
            for s in map(F, s0):
                require((aa**2 + s)**2 / (8 * aa * s) <= F(9, 16))
    require(F(".9") * F(5, 2) * F(9, 16) < F("1.3"))
    # The case m <= 4.
    lhs = 5 * (1 - integral(4, 0))
    rhs = (1 - a)**3 * (1 + a) * (a**4 + 3 * a * (1 - a**2) + 4)
    require(not any(lhs - rhs))
    # sqrt(2-sqrt(2)) > 3/4.
    require((2 - F(9, 16))**2 > 2)


if __name__ == "__main__":
    constants()
    print("Constants in the prose passed")
    for degree in [5, 6, 7]:
        check(degree)
        print(f"{degree + 1} sites passed" + (" including five separation bounds" if degree == 7 else ""))
