"""CAS checks for the Dirichlet critical GMC normalization and sine coordinates."""
import sys

if hasattr(sys.stdout, "reconfigure"):
    sys.stdout.reconfigure(encoding="utf-8", errors="replace")
if hasattr(sys.stderr, "reconfigure"):
    sys.stderr.reconfigure(encoding="utf-8", errors="replace")

import sympy as sp


def run_all():
    pi = sp.pi
    assert sp.simplify(sp.sqrt(pi / 2) * sp.sqrt(2 / pi) - 1) == 0
    g = 2 / pi
    alpha = 2 / sp.sqrt(g)
    c0, radius = sp.symbols("c0 radius", positive=True)
    wick_conversion = sp.sqrt(pi / 2) * sp.exp(-2 * c0 / g) / radius**2
    lattice_limit = sp.sqrt(g) / 2 * sp.exp(2 * c0 / g)
    circle_conversion = alpha * sp.sqrt(2 / pi) * radius**2
    assert sp.simplify(wick_conversion * lattice_limit * circle_conversion) == 1
    assert sp.simplify(4 / g - 2 * pi) == 0
    assert sp.simplify(wick_conversion * lattice_limit * circle_conversion / alpha - 1) != 0

    c, phi, h, V = sp.symbols("c phi h V", real=True)
    X = sp.sqrt(2 * pi) * phi
    assert sp.simplify(sp.sqrt(8 * pi) * phi - 2 * X) == 0
    assert sp.simplify(4 * pi * c - 2 * (2 * pi * c)) == 0
    derivative = (2 * V - (X + h)) * sp.exp(2 * (X + h) - 2 * V)
    shifted_derivative = sp.exp(2 * h) * (2 * V - X - h) * sp.exp(2 * X - 2 * V)
    assert sp.simplify(derivative - shifted_derivative) == 0

    ell, n, N, L = sp.symbols("ell n N L", positive=True)
    ratio = sp.sqrt(sp.log(N) / sp.log((n + 1) / ell))
    # N=n+1; the fixed side-length correction is asymptotically negligible.
    asymptotic_ratio = sp.limit(ratio.subs(N, n + 1), n, sp.oo)
    assert asymptotic_ratio == 1

    a = L / N
    epsilon = a / sp.sqrt(2)
    # The isoradial radius differs from the nearest-neighbor spacing by sqrt(2).
    assert sp.simplify(1 / epsilon - sp.sqrt(2) * N / L) == 0
    rv_scale_ratio = sp.limit(
        sp.sqrt(sp.log(N) / sp.log(1 / epsilon)), N, sp.oo
    )
    assert rv_scale_ratio == 1

    p, q, ellN = sp.symbols("p q ellN", positive=True)
    a = sp.symbols("a", positive=True)
    lam = 4 * a**-2 * (
        sp.sin(sp.pi * p / (2 * (ellN / a))) ** 2
        + sp.sin(sp.pi * q / (2 * (ellN / a))) ** 2
    )
    graph_lam = 4 * (
        sp.sin(sp.pi * p / (2 * (ellN / a))) ** 2
        + sp.sin(sp.pi * q / (2 * (ellN / a))) ** 2
    )
    assert sp.simplify(a**2 * lam - graph_lam) == 0
    assert sp.simplify(1 / (a**2 * lam) - 1 / graph_lam) == 0
    continuum_lam = sp.pi**2 * (p**2 + q**2) / ellN**2
    limit_lam = sp.limit(lam, a, 0)
    assert sp.simplify(limit_lam - continuum_lam) == 0

    print("[OK] critical field, Wick, and derivative-measure shift identities")
    print("[OK] graph Green/covariance normalization and Dirichlet eigenvalue limit")
    print("[OK] near-maxima to Wick normalization, with omitted-alpha negative control")


if __name__ == "__main__":
    run_all()
