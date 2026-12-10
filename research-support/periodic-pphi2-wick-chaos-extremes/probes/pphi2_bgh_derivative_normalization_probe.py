"""Symbolic checks for the finite-mesh BGH derivative normalization."""

import sys

if hasattr(sys.stdout, "reconfigure"):
    sys.stdout.reconfigure(encoding="utf-8", errors="replace")

import sympy as sp


def run_all():
    log_n, variance, x = sp.symbols("log_n variance x", real=True)
    d = variance - log_n
    area = sp.symbols("area", positive=True)
    wick = sp.exp(2 * x - 2 * variance)
    bgh_site = area * (2 * log_n - x) / sp.sqrt(2 * sp.pi) * sp.exp(
        -2 * log_n + 2 * x
    )
    j_site = area * (2 * variance - x) * wick
    m_site = area * wick
    reduced = sp.exp(2 * d) / sp.sqrt(2 * sp.pi) * (j_site - 2 * d * m_site)
    assert sp.simplify(bgh_site - reduced) == 0

    # The correction after substituting M_N=B_N/sqrt((pi/2) log N).
    b_mass = sp.symbols("b_mass", nonnegative=True)
    correction = -2 * d * sp.exp(2 * d) / sp.sqrt(2 * sp.pi)
    sh_correction = sp.simplify(
        correction * b_mass / sp.sqrt(sp.pi * log_n / 2)
    )
    assert sp.simplify(
        sh_correction
        + 2 * d * sp.exp(2 * d) * b_mass / (sp.pi * sp.sqrt(log_n))
    ) == 0

    # Negative control: omitting the -2 d_N M_N term must fail generically.
    wrong = sp.exp(2 * d) / sp.sqrt(2 * sp.pi) * j_site
    assert sp.simplify(bgh_site - wrong) != 0

    print("[OK] exact BGH-to-Wick derivative identity")
    print("[OK] correction is O(B_N(total)/sqrt(log N)) for bounded d_N")
    print("[OK] negative control detects omission of the finite-part correction")
    return True


if __name__ == "__main__":
    run_all()
