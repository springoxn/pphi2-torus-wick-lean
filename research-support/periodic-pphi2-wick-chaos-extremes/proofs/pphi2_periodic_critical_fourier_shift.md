# Fixed-mode covariance shifts in the common periodic sampler

> owner: PPHI2_PERIODIC_MASSIVE_CRITICAL_GMC_LIMIT; asof: 2026-12-09

## Statement

Use the common Fourier coupling of `proofs/pphi2_torus_gibbs_uv_limit.md`. Let `X_N=sqrt(2 pi) phi_N` be the actual massive periodic site field, viewed as a cell-constant field `X_N(x)=sqrt(2 pi) phi_N(Q_N(x))`, where `Q_N(x)` is the grid corner of the cell containing `x`. Let `X=sqrt(2 pi) Phi` be the continuum massive field on the same real Gaussian Fourier coordinates. For every fixed finite vector `Z` of shared standard real Fourier noises and every `u`,

`g_N,u(x)=Cov(X_N(x),u dot Z)`

converges uniformly on the entire torus to `g_u(x)=Cov(X(x),u dot Z)`. This verifies the covariance-shift hypothesis in the critical Gaussian stable-transfer lemma for the project's actual sampler, including arbitrary even and odd mesh subsequences.

## Real Fourier coordinates and normalization

For a nonzero interior frequency `k`, choose one representative of `{k,-k}` and let `A_k,B_k` be its two independent standard real noises. Define

`lambda_N(k)=m^2+4 a^(-2) sum_(j=1)^2 sin^2(pi k_j/N)`,

`lambda(k)=m^2+(2 pi/L)^2 |k|^2`,

`b_N(k)=L^(-2)/lambda_N(k)`, and `b(k)=L^(-2)/lambda(k)`.

The pair contribution to the real field is `sqrt(2 b_N(k)) (A_k cos(2 pi k dot Q_N(x)/L) + B_k sin(2 pi k dot Q_N(x)/L))`, up to the fixed sign convention for `B_k`; the continuum expression replaces `b_N,Q_N` by `b,x`. Therefore the standardized-field covariance shifts are

`g_N,k,c(x)=sqrt(4 pi b_N(k)) cos(2 pi k dot Q_N(x)/L)`,

`g_N,k,s(x)=sqrt(4 pi b_N(k)) sin(2 pi k dot Q_N(x)/L)`,

with continuum limits obtained by replacing `b_N(k)` by `b(k)` and `Q_N(x)` by `x`. Their squared sum is `4 pi b_N(k)`, exactly the covariance contribution of the conjugate pair to `X_N`. The zero mode is one real coordinate with shift `sqrt(2 pi b_N(0))`, where `b_N(0)=L^(-2)m^(-2)`; it agrees exactly with the continuum zero-mode shift.

## Uniform convergence

For each fixed integer frequency, it is eventually strictly interior to every centered residue box, so no even-grid Nyquist coordinate is involved. The dispersion relation gives `lambda_N(k)->lambda(k)`, hence `b_N(k)->b(k)`. Also

`sup_x |Q_N(x)-x| <= sqrt(2) a`,

so the sine and cosine differences are bounded by `2 pi sqrt(2) |k| a/L`. Since `b(k)>0`, continuity of the square root gives `sqrt(b_N(k))->sqrt(b(k))`. Combining these two estimates proves uniform convergence of each fixed real coordinate shift. Finite linear combinations preserve uniform convergence, as required for every fixed `(Z,u)` in the stable-transfer lemma.

The argument only concerns fixed continuum coordinates; it makes no claim of uniform convergence over frequencies growing with `N`. The extra Nyquist noises are independent of the shared coordinates and do not enter any fixed-coordinate covariance shift.

## Use in the critical argument

Combining this result with a marginal weak limit for the actual critical periodic measures and the smooth derivative-measure shift rule yields joint convergence with every finite continuum Gaussian Fourier vector by `proofs/pphi2_periodic_critical_gmc_stable_transfer.md`. Measurability of the derivative measure with respect to the full Fourier family then yields convergence in probability on this exact common coupling. This note supplies only the covariance-shift hypothesis; it does not prove the missing marginal periodic critical measure limit.

The formulas for pair normalization, the lattice dispersion limit, and the cell-phase error are checked by `verify/pphi2_periodic_critical_fourier_shift_probe.py`.

Reference for the sampler construction: `proofs/pphi2_torus_gibbs_uv_limit.md`, “Joint coupling and cutoff estimates”; the fixed-volume multiplier is also recorded in `proofs/pphi2_fixed_volume_fourier_covariance.md`.
