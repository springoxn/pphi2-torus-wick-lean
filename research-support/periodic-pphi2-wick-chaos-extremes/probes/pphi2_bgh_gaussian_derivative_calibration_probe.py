"""CAS checks for BGL-to-BGH Gaussian derivative normalization constants."""

import sys

if hasattr(sys.stdout, "reconfigure"):
    sys.stdout.reconfigure(encoding="utf-8", errors="replace")

import sympy as sp


def run_all():
    g = sp.symbols("g", positive=True)
    c0, log_n, x = sp.symbols("c0 log_n x", real=True)
    sqrt_log = sp.symbols("sqrt_log", positive=True)
    alpha = 2 / sp.sqrt(g)
    c_star = sp.exp(2 * c0 / g) / (2 * sp.sqrt(g))

    # BGL weighted-height limit at Psi(t)=t.
    gaussian_integral = sp.sqrt(sp.pi / 2) * g ** sp.Rational(3, 2)
    c_t = sp.simplify(c_star * gaussian_integral)
    assert sp.simplify(
        c_t.subs(g, 2 / sp.pi)
        - sp.exp(2 * c0 / (2 / sp.pi)) / sp.sqrt(2 * sp.pi)
    ) == 0

    # Exact sitewise identity, including the lattice-area and height factors.
    t = sp.symbols("t", real=True)
    loglog = sp.symbols("loglog", real=True)
    m_n = 2 * sp.sqrt(g) * log_n - sp.Rational(3, 4) * sp.sqrt(g) * loglog
    q_n = m_n - t * sqrt_log
    bgh_bracket = (2 * log_n - x) / sp.sqrt(2 * sp.pi)
    area_exponential_factor = sp.simplify(
        log_n * sp.exp(-4 * log_n + alpha * m_n).subs(g, 2 / sp.pi)
    )
    assert sp.simplify(
        area_exponential_factor.subs(loglog, sp.log(log_n))
        - 1 / sp.sqrt(log_n)
    ) == 0
    bgh_to_bgl_ratio = bgh_bracket / sqrt_log
    bgl_weight = t / 2 + sp.Rational(3, 4) * loglog / (sp.sqrt(2 * sp.pi) * sqrt_log)
    assert sp.simplify(
        (bgh_to_bgl_ratio - bgl_weight).subs(x, q_n / sp.sqrt(g))
        .subs(g, 2 / sp.pi).subs(log_n, sqrt_log**2)
    ) == 0

    # Negative control: the tempting sqrt(g)/2 coefficient is not the
    # coefficient of nu^(t), because nu^(t) carries the 1/log N factor.
    wrong_main_coefficient = sp.sqrt(g) / 2
    assert sp.simplify(wrong_main_coefficient.subs(g, 2 / sp.pi) - sp.Rational(1, 2)) != 0

    # The conformal-radius factor converts cLQG normalization exactly to d_D.
    radius = sp.symbols("radius", positive=True)
    d = c0 / g + sp.log(radius)
    z_d_factor = alpha * sp.sqrt(2 / sp.pi) * radius**2
    lhs = sp.Rational(1, 2) * c_t * z_d_factor
    rhs = sp.exp(2 * d) / sp.sqrt(2 * sp.pi)
    assert sp.simplify((lhs - rhs).subs(g, 2 / sp.pi)) == 0

    # Negative controls: catch losing either the BGH factor 1/2 or r_D^2.
    assert sp.simplify((c_t * z_d_factor - rhs).subs(g, 2 / sp.pi)) != 0
    assert sp.simplify((sp.Rational(1, 2) * c_t * alpha * sp.sqrt(2 / sp.pi) - rhs).subs(g, 2 / sp.pi)) != 0

    print("[OK] Psi=t BGL coefficient gives exp(2 c0/g)/sqrt(2 pi)")
    print("[OK] lattice area and exponential factors give the exact BGH/BGL ratio")
    print("[OK] the ratio is 1/2 nu^(t) plus the stated vanishing nu^(1) term")
    print("[OK] negative control rejects sqrt(g)/2 as the nu^(t) coefficient")
    print("[OK] conformal radius and finite part reproduce exp(2 d_D)/sqrt(2 pi)")
    print("[OK] negative controls detect omitted factors 1/2 and r_D^2")
    return True


if __name__ == "__main__":
    run_all()
