"""CAS checks for fixed-mode covariance shifts in the common torus sampler."""
import sys

if hasattr(sys.stdout, "reconfigure"):
    sys.stdout.reconfigure(encoding="utf-8", errors="replace")
if hasattr(sys.stderr, "reconfigure"):
    sys.stderr.reconfigure(encoding="utf-8", errors="replace")

import sympy as sp


def run_all():
    pi = sp.pi
    L, m, a, N = sp.symbols("L m a N", positive=True)
    k1, k2 = sp.symbols("k1 k2", real=True)
    lambda_n = m**2 + 4 * a**-2 * (
        sp.sin(pi * k1 * a / L) ** 2 + sp.sin(pi * k2 * a / L) ** 2
    )
    lambda_cont = m**2 + (2 * pi / L) ** 2 * (k1**2 + k2**2)
    assert sp.simplify(sp.limit(lambda_n, a, 0) - lambda_cont) == 0

    b_n = 1 / (L**2 * lambda_n)
    b = 1 / (L**2 * lambda_cont)
    assert sp.simplify(sp.limit(b_n, a, 0) - b) == 0

    theta = sp.symbols("theta", real=True)
    pair_variance = (sp.sqrt(4 * pi * b) * sp.cos(theta)) ** 2 + (
        sp.sqrt(4 * pi * b) * sp.sin(theta)
    ) ** 2
    assert sp.simplify(pair_variance - 4 * pi * b) == 0

    # The grid corner is within sqrt(2)*a, so the Lipschitz phase bound is uniform.
    assert sp.simplify(2 * pi / L * sp.sqrt(2) * a) == 2 * pi * sp.sqrt(2) * a / L

    zero_symbol = lambda_n.subs({k1: 0, k2: 0})
    zero_b = 1 / (L**2 * zero_symbol)
    zero_mode_shift_sq = 2 * pi * zero_b
    assert sp.simplify(zero_mode_shift_sq - 2 * pi / (L**2 * m**2)) == 0

    cell_corner_distance_sq = a**2 + a**2
    assert sp.simplify(sp.sqrt(cell_corner_distance_sq) - sp.sqrt(2) * a) == 0

    print("[OK] fixed-mode massive dispersion and covariance coefficient limits")
    print("[OK] real conjugate-pair variance and zero-mode normalization")


if __name__ == "__main__":
    run_all()
