"""Read the table of Theorem 2 and check its cover, kernel and leading minors."""

from pathlib import Path
import sympy as s


def table():
    tex = Path(__file__).with_name("nine-threshold.tex").read_text(encoding="utf-8")
    block = tex.split(r"\begin{tabular}{rrr}")[1].split(r"\end{tabular}")[0]
    body = block.split(r"\midrule")[1].split(r"\bottomrule")[0]
    for row in body.strip().removesuffix(r"\\").split(r"\\"):
        X, Y, W = map(int, row.split("&"))
        assert Y >= 0
        yield X, Y, W
        if Y:
            yield X, -Y, W


def verify():
    if not __debug__:
        raise RuntimeError("Run without -O so assertions execute.")
    sites = list(table())
    assert len(sites) == len({(x, y) for x, y, _ in sites}) == 9
    assert sum(w for _, _, w in sites) == 500000
    assert sites[0] == (0, 0, 54698) and all(w > 54698 for _, _, w in sites[1:])
    slack = min(9999000000**2 - (x - 9777400000)**2 - y**2 for x, y, _ in sites)
    assert slack > 0
    print("Minimum squared cover slack in integer units:", slack)

    # Expand one summand per atom, keeping both members of every pair.
    x, y = s.symbols("x y")
    D = 10**10
    factors = [D*x - X - s.I*Y for X, Y, _ in sites]
    A = s.Poly(sum(w * s.prod(factors[:i] + factors[i+1:])
                   for i, (_, _, w) in enumerate(sites)), x, domain=s.ZZ)
    assert A.degree() == 8 and A.LC() == 500000 * D**8
    c = A.all_coeffs()[::-1]
    H = s.Matrix(8, 8, lambda i, j: sum(
        c[i-k]*c[j-k] - c[8-i+k]*c[8-j+k] for k in range(min(i, j)+1)))
    kernel = sum(H[i, j]*x**i*y**j for i in range(8) for j in range(8))
    rev = sum(c[8-i]*x**i for i in range(9))
    rhs = A.as_expr()*A.as_expr().subs(x, y) - rev*rev.subs(x, y)
    assert s.expand((1-x*y)*kernel - rhs) == 0
    minors = [H[:k, :k].det(method="bareiss") for k in range(1, 9)]
    assert all(det > 0 for det in minors)
    print("Kernel identity verified. Positive leading minors, digits:",
          *(len(str(det)) for det in minors))


if __name__ == "__main__":
    verify()
