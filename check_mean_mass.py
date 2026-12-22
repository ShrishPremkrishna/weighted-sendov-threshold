"""Exact consequences of Tomov's Theorem 3.2, independent of Theorems 1 and 2."""

from fractions import Fraction as Q
import sympy as s


def comparison(m, r, x):
    """At mean mass L vanishes. G has the sign of 1 minus the sharp distance."""
    d = 1-r
    L = (m+1)*(r-x)*(1-r*x) - x*(1-r**2)
    G = x*(1-r*x)*(x+d)**m - (r-x)*(1+x*d)**m
    return L, G


def mean_mass():
    r, x, z = s.symbols("r x z")
    for m in range(1, 5):
        L, G = comparison(m, r, x)
        R = s.Poly(s.resultant(L, G, x), r, domain=s.ZZ)
        # No common root for 0 < r < 1. The physical branch has G > 0
        # near r = 0 since C tends to 1/(m+1) and ((x+d)/(1+xd))^m to 1.
        assert not R.is_zero
        B = s.Poly(sum(c*z**i*(1+z)**(R.degree()-i)
                       for (i,), c in R.terms()), z, domain=s.ZZ)
        assert not B.is_zero and len({s.sign(c) for c in B.coeffs()}) == 1
        print(m+1, "sites, transformed resultant has", len(B.coeffs()),
              "nonzero coefficients of one sign")

    # Verify the branch and the sign in Q(sqrt(2185)) by integer comparisons.
    r = s.Rational(9, 10)
    x = (221-s.sqrt(2185))/216
    L, G = comparison(5, r, x)
    assert 0 < x < r and s.expand(L) == 0
    a, b = -709363309, 9653489
    assert s.expand(G) == s.expand(
        s.Rational(36916819, 4760622968832000000) * (a + b*s.sqrt(2185)))
    assert a < 0 < b and a*a > 2185*b*b
    print("Six sites, mean mass, sharp distance greater than one")


def eleven():
    r, x = Q(99, 101), Q(31, 33)
    t = (r-x)*(1-r*x)/(x*(1-r**2))
    C = (r-x)/(x*(1-r*x))
    assert 0 < x < r < 1 and t == Q(68, 775) and C == Q(17, 31)
    d, u = 1-r, Q(1, 49)
    assert ((x+d)/(1+x*d))**10 < C < ((x+u)/(1+x*u))**10
    assert 1/t - 1 - 10*(1+u)/(1-u) + 2*(1-r)/(1+r) == Q(1, 2550)
    print("Eleven sites, uniquely lightest mark, sharp distance greater than one")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so assertions execute.")
    mean_mass()
    eleven()
