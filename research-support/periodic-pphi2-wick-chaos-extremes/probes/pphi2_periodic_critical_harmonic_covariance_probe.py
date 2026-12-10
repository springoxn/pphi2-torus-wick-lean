"""Targeted algebraic checks for the periodic critical harmonic covariance note."""
import math
import sys

if hasattr(sys.stdout, "reconfigure"):
    sys.stdout.reconfigure(encoding="utf-8", errors="replace")
if hasattr(sys.stderr, "reconfigure"):
    sys.stderr.reconfigure(encoding="utf-8", errors="replace")

import sympy as sp


def run_all():
    s, k, lam, a, d, t = sp.symbols("s k lam a d t", positive=True)

    # The Fourier contour shift is optimized at sinh(lam) = k / (2s).
    stationary = sp.diff(lam * k - 2 * s * (sp.cosh(lam) - 1), lam)
    optimum = sp.asinh(k / (2 * s))
    assert sp.simplify(stationary.subs(lam, optimum)) == 0

    # The continuum-space and lattice-time off-diagonal exponents agree.
    lattice_exponent = (d / a) ** 2 / (t / a**2 + d / a)
    assert sp.simplify(lattice_exponent - d**2 / (t + a * d)) == 0

    # The contour-shift prefactor never exceeds the on-diagonal scale.
    prefactor_identity = sp.cosh(optimum) - 1 - (k / (2 * s)) ** 2 / (sp.sqrt(1 + (k / (2 * s)) ** 2) + 1)
    assert sp.simplify(prefactor_identity) == 0
    assert sp.sqrt(1 + (k / (2 * s)) ** 2) + 1 > 0

    # Numerical stress check of the Legendre rate against a conservative
    # quadratic-over-linear lower bound across short and long time regimes.
    for lattice_time in [10.0 ** (j / 4) for j in range(-16, 17)]:
        for distance in [1, 2, 3, 5, 10, 20, 50, 100, 200]:
            rate = (
                distance * math.asinh(distance / (2 * lattice_time))
                - math.sqrt(distance**2 + 4 * lattice_time**2)
                + 2 * lattice_time
            )
            assert rate >= (1 / 6) * distance**2 / (lattice_time + distance)

    # Exact finite-volume check of the covariance normalization and Markov split.
    side = 4
    mesh = sp.Rational(1, 2)
    mass_sq = sp.Rational(1, 4)
    sites = [(i, j) for i in range(side) for j in range(side)]
    index = {site: pos for pos, site in enumerate(sites)}
    operator = sp.zeros(len(sites))
    for site, row in index.items():
        operator[row, row] = mass_sq + 4 / mesh**2
        i, j = site
        neighbors = (((i + 1) % side, j), ((i - 1) % side, j),
                     (i, (j + 1) % side), (i, (j - 1) % side))
        for neighbor in neighbors:
            operator[row, index[neighbor]] -= mesh**-2

    inside_sites = [(1, 1), (1, 2), (2, 1), (2, 2)]
    inside = [index[site] for site in inside_sites]
    outside = [i for i in range(len(sites)) if i not in inside]
    a_ii = operator.extract(inside, inside)
    a_io = operator.extract(inside, outside)
    a_oo = operator.extract(outside, outside)
    full_covariance = mesh**-2 * operator.inv()
    restricted_full_covariance = full_covariance.extract(inside, inside)
    dirichlet_covariance = mesh**-2 * a_ii.inv()
    harmonic_covariance = restricted_full_covariance - dirichlet_covariance
    schur = a_ii - a_io * a_oo.inv() * a_io.T
    assert (restricted_full_covariance - mesh**-2 * schur.inv()).is_zero_matrix
    assert (harmonic_covariance - mesh**-2 * (schur.inv() - a_ii.inv())).is_zero_matrix
    assert all(entry >= 0 for entry in harmonic_covariance)
    assert all(harmonic_covariance[:k, :k].det() > 0 for k in range(1, 5))

    print("[OK] Fourier contour optimizer and physical-scale exponent identity")
    print("[OK] contour prefactor domination and finite-regime Legendre stress check")
    print("[OK] exact periodic/Dirichlet covariance Schur split and positivity")


if __name__ == "__main__":
    run_all()
