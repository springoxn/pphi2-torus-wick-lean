"""CAS checks for the exact critical Wick factorization and derivative correction."""
import sys

if hasattr(sys.stdout, "reconfigure"):
    sys.stdout.reconfigure(encoding="utf-8", errors="replace")
if hasattr(sys.stderr, "reconfigure"):
    sys.stderr.reconfigure(encoding="utf-8", errors="replace")

import sympy as sp


def run_all():
    A, S, h = sp.symbols("A S h", real=True)
    V0, VS, Vh, C = sp.symbols("V0 VS Vh C", real=True)
    total_variance = V0 + VS + Vh + 2 * C
    direct_wick = sp.exp(2 * (A + S + h) - 2 * total_variance)
    factored_wick = (
        sp.exp(2 * A - 2 * V0)
        * sp.exp(2 * S - 2 * VS - 4 * C)
        * sp.exp(2 * h - 2 * Vh)
    )
    assert sp.simplify(direct_wick / factored_wick - 1) == 0

    D0, M0 = sp.symbols("D0 M0")
    derivative_direct = (2 * total_variance - A - S - h) * direct_wick
    derivative_factored = sp.exp(2 * S - 2 * VS - 4 * C) * sp.exp(
        2 * h - 2 * Vh
    ) * (D0 + (2 * VS + 2 * Vh + 4 * C - S - h) * M0)
    derivative_factored = derivative_factored.subs(
        D0, (2 * V0 - A) * sp.exp(2 * A - 2 * V0)
    ).subs(M0, sp.exp(2 * A - 2 * V0))
    assert sp.simplify(derivative_direct - derivative_factored) == 0

    pi = sp.pi
    assert sp.simplify(sp.sqrt(pi / 2) * sp.sqrt(2 / pi) - 1) == 0

    print("[OK] actual-site Wick factorization with the covariance cross term")
    print("[OK] derivative-measure smooth-correction identity and SH constant")


if __name__ == "__main__":
    run_all()
