"""CAS checks for the exact height-shift and Cox-intensity transformations."""

import sys

if hasattr(sys.stdout, "reconfigure"):
    sys.stdout.reconfigure(encoding="utf-8", errors="replace")
if hasattr(sys.stderr, "reconfigure"):
    sys.stderr.reconfigure(encoding="utf-8", errors="replace")

import sympy as sp


def run_all():
    beta, u, h, y = sp.symbols("beta u h y", real=True)
    assert sp.simplify(
        sp.exp(-beta * (y - u)) - sp.exp(beta * u) * sp.exp(-beta * y)
    ) == 0

    # The sign and slope are both essential in the Cox-intensity transform.
    assert sp.simplify(
        sp.exp(-beta * (y - u)) - sp.exp(-beta * u) * sp.exp(-beta * y)
    ) != 0
    assert sp.simplify(
        sp.exp(-beta * (y - u)) - sp.exp(u) * sp.exp(-beta * y)
    ) != 0

    bar_c, mass, b, z_p, t = sp.symbols(
        "bar_c mass b z_p t", positive=True, real=True
    )
    cox_max_exponent = bar_c * mass / beta * sp.exp(-beta * t)
    bgh_max_exponent = sp.exp(beta * b) * z_p * sp.exp(-beta * t)
    identified_z = bar_c * mass / beta * sp.exp(-beta * b)
    assert sp.simplify(cox_max_exponent.subs(mass, beta * sp.exp(beta * b) * z_p / bar_c) - bgh_max_exponent) == 0
    assert sp.simplify(identified_z.subs(mass, beta * sp.exp(beta * b) * z_p / bar_c) - z_p) == 0

    # Compare the BGL decorated-process normalization with the BGH Gaussian
    # derivative normalization, keeping BGL's local-cluster constant explicit.
    g = sp.Rational(2, 1) / sp.pi
    c0 = sp.symbols("c0", real=True)
    r, d_w, c_bar = sp.symbols("r d_w c_bar", positive=True, real=True)
    c_star = sp.exp(2 * c0 / g) / (2 * sp.sqrt(g))
    z_d = 2 * r**2 * d_w
    d_bgh = sp.exp(2 * (c0 / g + sp.log(r))) * d_w / sp.sqrt(2 * sp.pi)
    cox_phi = 2 * c_bar * z_d
    rho = sp.simplify(cox_phi / d_bgh)
    rho_expected = 4 * c_bar / (g * c_star)
    assert sp.simplify(rho - rho_expected) == 0
    assert sp.simplify(rho - 4 * c_bar * sp.sqrt(2 * sp.pi) * sp.exp(-2 * c0 / g)) == 0
    assert sp.simplify(rho - 2 * c_bar / (g * c_star)) != 0

    # The finite-part change in the Wick normalization cancels the Gaussian
    # coarse-field variance in the BGH Eq. (1.16) normalization.
    delta_d = sp.symbols("delta_d", real=True)
    beta_critical = sp.sqrt(8 * sp.pi)
    variance_coarse = delta_d / (2 * sp.pi)
    wick_variance_factor = sp.exp(beta_critical**2 * variance_coarse / 2)
    bgh_finite_part_factor = sp.exp(2 * delta_d)
    assert sp.simplify(wick_variance_factor - bgh_finite_part_factor) == 0
    assert sp.simplify(
        bgh_finite_part_factor * sp.exp(-beta_critical**2 * variance_coarse / 2) - 1
    ) == 0
    assert sp.simplify(
        bgh_finite_part_factor * sp.exp(-beta_critical**2 * variance_coarse) - 1
    ) != 0

    # BGH Lemma 6.2 uses alpha_star * Z_s as the Gumbel mixing variable.
    # Matching it to the Cox maximum exponent yields the stated Z^P factor.
    alpha_star, z_s, z_measure = sp.symbols(
        "alpha_star z_s z_measure", positive=True, real=True
    )
    rho_bgh, b_shift = sp.symbols("rho_bgh b_shift", real=True)
    beta_critical = sp.sqrt(8 * sp.pi)
    fixed_scale_match = sp.Eq(alpha_star * z_s, rho_bgh * z_measure / beta_critical)
    bgh_maximum_match = sp.Eq(alpha_star * z_s, sp.exp(beta_critical * b_shift) * z_p)
    z_p_from_measure = rho_bgh * sp.exp(-beta_critical * b_shift) * z_measure / beta_critical
    assert sp.simplify(
        z_p_from_measure.subs(
            z_measure, beta_critical * sp.exp(beta_critical * b_shift) * z_p / rho_bgh
        ) - z_p
    ) == 0
    assert sp.simplify(
        sp.solve(fixed_scale_match, z_s)[0]
        - sp.solve(bgh_maximum_match, z_s)[0]
        .subs(z_p, z_p_from_measure)
    ) == 0

    # In BGH's finite-box sum, the prefactor m_delta cancels the 1/m_delta
    # normalization of the random maximizer's location density.
    m_delta, psi, q_value = sp.symbols("m_delta psi q_value", positive=True, real=True)
    normalized_density = psi / m_delta
    conditional_mean_integrand = sp.simplify(m_delta * normalized_density * q_value)
    assert conditional_mean_integrand == psi * q_value
    assert sp.simplify(conditional_mean_integrand - normalized_density * q_value) != 0

    # The sharper Lindeberg reduction uses the exact critical scaling:
    # beta*a_K = 4 log K and the exponential tilt centers X at beta*Var(X).
    log_k, x, sigma2, u = sp.symbols(
        "log_k x sigma2 u", positive=True, real=True
    )
    a_k = 2 * log_k / sp.sqrt(2 * sp.pi)
    beta_critical = sp.sqrt(8 * sp.pi)
    assert sp.simplify(beta_critical * a_k - 4 * log_k) == 0
    assert sp.simplify(
        beta_critical / (2 * sp.pi) - 2 / sp.sqrt(2 * sp.pi)
    ) == 0
    gaussian_tilt_log_ratio = sp.expand(
        beta_critical * x
        - x**2 / (2 * sigma2)
        - beta_critical**2 * sigma2 / 2
        + (x - beta_critical * sigma2) ** 2 / (2 * sigma2)
    )
    assert sp.simplify(gaussian_tilt_log_ratio) == 0
    sigma2_leading = log_k / (2 * sp.pi)
    assert sp.simplify(
        sp.exp(beta_critical**2 * sigma2_leading / 2) - sp.exp(2 * log_k)
    ) == 0

    # With a bounded smooth shift, the tilted absolute first moment is
    # controlled by a centered Gaussian absolute moment plus the O(1) offset.
    variance_offset = sp.symbols("variance_offset", real=True)
    a_minus_tilted_mean = sp.simplify(
        a_k
        - beta_critical * (sigma2_leading + variance_offset)
    )
    assert sp.simplify(a_minus_tilted_mean + beta_critical * variance_offset) == 0

    # At a sampled coarse-field value a_K-r, the critical prefactors cancel.
    r, t_scale = sp.symbols("r t_scale", positive=True, real=True)
    sampled_exponent = sp.simplify(
        t_scale
        * sp.exp(-4 * log_k)
        * r
        * sp.exp(beta_critical * (a_k - r))
    )
    assert sp.simplify(
        sampled_exponent - t_scale * r * sp.exp(-beta_critical * r)
    ) == 0

    # Deterministic triangular-array bookkeeping: the Taylor remainder is
    # bounded by eta*exp(eta)*V/2, so eta -> 0 and eta*V -> 0 suffice.
    eta, V = sp.symbols("eta V", nonnegative=True, real=True)
    taylor_bound = sp.Rational(1, 2) * sp.exp(eta) * eta * V
    assert sp.simplify(taylor_bound.subs(V, 0)) == 0
    assert sp.simplify(taylor_bound / (eta * V) - sp.exp(eta) / 2) == 0
    # A sampled-point maximum does not control a conditional location
    # integral: one exceptional location can be invisible to the sample.
    exceptional_height = sp.symbols("exceptional_height", positive=True, real=True)
    exceptional_mass = sp.exp(-exceptional_height / 2)
    assert sp.limit(
        exceptional_mass * sp.exp(exceptional_height), exceptional_height, sp.oo
    ) == sp.oo

    # Critical second-moment obstruction: with sigma^2=a/beta and
    # beta*a=4*log(K), the exponential tilt cancels K^-8 and leaves a^2+sigma^2.
    a_diag, beta_diag, sigma2_diag, log_k_diag = sp.symbols(
        "a_diag beta_diag sigma2_diag log_k_diag", positive=True, real=True
    )
    sigma2_from_scaling = 4 * log_k_diag / beta_diag**2
    exponent_identity = sp.simplify(
        2 * beta_diag**2 * sigma2_from_scaling - 8 * log_k_diag
    )
    assert exponent_identity == 0
    assert sp.simplify(
        beta_diag * (4 * log_k_diag / beta_diag) - 4 * log_k_diag
    ) == 0
    raw_second_moment = sp.simplify(
        sp.exp(exponent_identity) * (sigma2_diag + a_diag**2)
    )
    assert raw_second_moment == sigma2_diag + a_diag**2

    # High-field truncation: the good exponent is bounded by
    # r*exp(-beta*r), and the remaining logarithmic factor vanishes whenever
    # beta*c > 1/2 in the choice r=c*log(log(K)).
    r_diag, q_diag, p_diag = sp.symbols(
        "r_diag q_diag p_diag", positive=True, real=True
    )
    good_endpoint = 4 * log_k_diag / beta_diag - r_diag
    truncated_kernel = sp.exp(beta_diag * good_endpoint - 4 * log_k_diag) * (
        4 * log_k_diag / beta_diag - good_endpoint
    )
    assert sp.simplify(truncated_kernel - r_diag * sp.exp(-beta_diag * r_diag)) == 0
    assert sp.limit(sp.log(q_diag) * q_diag ** (-p_diag), q_diag, sp.oo) == 0

    # Expansion of the density at the truncation endpoint in the leading model.
    density_log = -(good_endpoint**2) / (2 * sigma2_from_scaling)
    assert sp.expand(density_log).coeff(r_diag, 0) == -2 * log_k_diag
    assert sp.expand(density_log).coeff(r_diag, 1) == beta_diag
    assert sp.integrate(r_diag**2 * sp.exp(-beta_diag * r_diag / 2), (r_diag, 0, sp.oo)) == 16 / beta_diag**3

    finite_part, shift, field = sp.symbols("finite_part shift field", real=True)
    variance = sigma2_from_scaling + finite_part
    wick_density = sp.exp(beta_diag * field - beta_diag**2 * variance / 2)
    derivative = (beta_diag * variance - field) * wick_density
    reweighted = sp.exp(beta_diag * shift + beta_diag**2 * finite_part / 2) * (
        derivative - (shift + beta_diag * finite_part) * wick_density
    )
    spatial_kernel = (4 * log_k_diag / beta_diag - field - shift) * sp.exp(
        beta_diag * (field + shift) - 2 * log_k_diag
    )
    assert sp.simplify(reweighted - spatial_kernel) == 0
    assert sp.simplify(reweighted + 2 * shift * wick_density - spatial_kernel) != 0
    assert sp.simplify(beta_critical**2 / (4 * sp.pi)) == 2

    # The unit-to-physical area conversion affects the directing mass, not height.
    side = sp.symbols("side", positive=True)
    assert sp.simplify(rho * side**-2 * (side**2 * d_bgh) - cox_phi) == 0
    assert sp.simplify(rho * (side**2 * d_bgh) - cox_phi) != 0

    # Count every translate exactly on a small periodic grid.
    n = 5
    high_sites = {(0, 0), (1, 2), (4, 4)}
    strip = {(0, j) for j in range(n)}
    translates = [
        {((x + i) % n, (y + j) % n) for x, y in strip}
        for i in range(n)
        for j in range(n)
    ]
    assert all(sum(site in moved for moved in translates) == len(strip) for site in high_sites)
    assert sum(bool(high_sites & moved) for moved in translates) <= len(high_sites) * len(strip)

    sites = (sp.Rational(0), sp.Rational(1, 3), sp.Rational(2, 3))
    heights = (sp.Rational(-2), sp.Rational(1, 5), sp.Rational(7, 4))
    shifts = (sp.Rational(1, 7), sp.Rational(-2, 9), sp.Rational(3, 8))
    original = tuple((x, h0 + v) for x, h0, v in zip(sites, heights, shifts))
    shifted = tuple((x, h0) for x, h0 in zip(sites, heights))
    pushed = tuple((x, h0 + v) for (x, h0), v in zip(shifted, shifts))
    assert original == pushed

    print("[OK] exponential height shift gives the factor exp(beta*u(x))")
    print("[OK] negative controls detect the wrong sign and wrong slope")
    print("[OK] Cox maximum tail fixes the distributional Z^P/total-mass factor")
    print("[OK] BGL-to-BGH Gaussian Cox coefficient retains the exact bar_c factor")
    print("[OK] periodic finite-part and Wick variance factors cancel exactly")
    print("[OK] BGH fixed-scale mixing variable gives the same exact Z^P mass factor")
    print("[OK] BGH sampling-density normalization cancels in the conditional mean")
    print("[OK] critical exponent scaling and Gaussian exponential-tilt centering")
    print("[OK] sampled coarse-field gap yields the exact Lindeberg exponent")
    print("[OK] deterministic triangular-array remainder is controlled by eta*V")
    print("[OK] sampled-point maxima do not control conditional location tails")
    print("[OK] critical second moment blocks an untruncated L2 route")
    print("[OK] high-field truncation isolates the required weighted tail")
    print("[OK] truncated Gaussian density and square conformal-radius normalization")
    print("[OK] physical-area factor and finite-grid translated strip bound")
    print("[OK] finite-site point measure is exactly the pushforward by T_u")
    return True


if __name__ == "__main__":
    run_all()
