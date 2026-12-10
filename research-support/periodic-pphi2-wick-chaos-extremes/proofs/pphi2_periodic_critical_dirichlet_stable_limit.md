# Stable critical limit for the square-lattice Dirichlet GMC

> owner: PPHI2_PERIODIC_MASSIVE_CRITICAL_GMC_LIMIT; asof: 2026-12-09

## Statement

Let the periodic mesh be `a_N=L/N`, and let `D=(0,ell)^2` be an axis-aligned square. Its lattice interior `D_N` has `n_N` points per side and `ell_N=(n_N+1)a_N -> ell`; write `R_N=n_N+1`. Let `X_N=sqrt(2 pi) eta_N^0` be the zero-boundary massless lattice field, using the actual lattice covariance convention of `proofs/pphi2_periodic_critical_dirichlet_mass_correction.md`. Couple every mesh by one countable family of independent standard Gaussians `Z_pq`, so the area-normalized sine expansion is

`X_N(x)=sqrt(2 pi) sum_(1<=p,q<=n_N) lambda_pq,N^(-1/2) Z_pq psi_pq,N(x)`.

Define the actual-site critical measure

`M_N^D = sqrt((pi/2) log R_N) a_N^2 sum_(x in D_N) exp(2 X_N(x)-2 Var(X_N(x))) delta_x`.

Let `D_D` be the derivative measure of the continuum zero-boundary field in the same normalization,

`D_D(dx)=(2 Var(X_epsilon(x))-X_epsilon(x)) exp(2 X_epsilon(x)-2 Var(X_epsilon(x))) dx`

in the limit of an admissible regularization. For each nonnegative continuous `w` compactly supported in `D`, `w M_N^D` converges in probability to `w D_D` in the weak topology of finite measures on a fixed compact carrier containing the support. All fields and measures use the common sine-coordinate probability space.

## Proof

### Marginal law on the Dirichlet square

Let `L_graph` be the killed unit-edge graph Laplacian. The physical operator is `-Delta_a=a_N^(-2)L_graph`. The massless quadratic form is half the sum of squared differences on undirected edges touching the interior, with the field zero outside. Thus `Cov(eta_N^0)=L_graph^(-1)` on sites, and `Cov(X_N)=2 pi L_graph^(-1)`. The Green function of the discrete-time simple random walk counts visits and equals `4 L_graph^(-1)` on the square lattice. This distinction fixes the conversion to the walk convention below.

Biskup--Gufler--Louidor, *Near-maxima of the two-dimensional discrete Gaussian free field*, Corollary 2.5 with test in the height variable equal to one, supplies the marginal. For the canonical discretization of the unit square at resolution `J=R_N+2`, the allowed indices are `2,...,J-2` in each coordinate. Translating the indices by one gives exactly `1,...,R_N-1`. Write `h_J` for their DGFF, `g=2/pi`, `alpha=2/sqrt(g)`, and `c0` for their potential-kernel constant. Our standardized site field has the law of `h_J/sqrt(g)`. On every compact interior, Lemma 3.1 gives `Var(h_J)=g log J+c0+g log r+o(1)` uniformly, where `r` is the unit-square conformal radius.

Their centering has `exp(alpha m_J)=J^4 (log J)^(-3/2)`. Thus the normalized Wick measure on the unit square with factor `sqrt((pi/2) log J)` is the measure in their equation (1.9) multiplied by the site function `sqrt(pi/2) exp(-2 c0/g) r^(-2)(1+o(1))`. Their Corollary 2.5 gives the limit of (1.9) as `(sqrt(g)/2) exp(2 c0/g) Z^D`. Their equation (2.6) at circle radius `exp(-t)` gives `Z^D=alpha sqrt(2/pi) r^2 D_D` on this unit square: Junnila--Saksman, Corollary 5.8 and Remark 5.9 (DOI 10.1214/17-EJP28), identify the circle-average and smooth-mollifier Seneta--Heyde limits. Junnila--Saksman--Webb, Theorem 5.4 (DOI 10.1214/19-AAP1492), identifies the smooth-mollifier limit with `sqrt(2/pi) D_D`. The product of all three constants is exactly one. Every deterministic multiplier converges uniformly on compact interiors, where the mass of (1.9) is tight by the marginal convergence. Also `log R_N/log J -> 1`. This yields the same Wick-normalized local marginal directly from the walk convention. See Biskup--Gufler--Louidor, Ann. Inst. Henri Poincare Probab. Stat. 60 (2024), 281--311, DOI 10.1214/23-AIHP1418.

### Common sine coupling

Let `b_N` be the physical lower corner. The affine map `T_N(y)=b_N+a_N(J y-(1,1))` takes the canonical sites exactly to the physical sites. The physical measure is `(J a_N)^2 sqrt(log R_N/log J)` times the pushforward of the unit-square measure with normalization `sqrt((pi/2) log J)` and site area `J^(-2)`. The factor tends to `ell^2` and `T_N` converges uniformly to `T(y)=b+ell y`. For any test supported in the physical interior, the varying pullbacks converge uniformly and are supported in one compact unit-square interior. Tightness there gives vague convergence after pushforward. In dimension two, the Dirichlet Green function is invariant under this dilation. Mollification under `T` replaces the physical radius `epsilon` by `epsilon/ell` and the base area by `ell^2` times unit-square area. Either the derivative formula or the Seneta--Heyde formula thus identifies the physical limit as `D_D`.

It remains to upgrade the marginal law convergence to the specified common coupling. For any fixed mode `(p,q)`, once `n_N>=max(p,q)`,

`Cov(X_N(x),Z_pq)=sqrt(2 pi/lambda_pq,N) psi_pq,N(x)`.

The discrete sine eigenvalue and eigenfunction converge uniformly to their continuum counterparts. Therefore this covariance function converges uniformly on `D` to `g_pq(x)=sqrt(2 pi/lambda_pq) psi_pq(x)`. The same holds for every finite linear combination of coordinates.

For a finite coordinate vector `Z` and `u` in its Euclidean space, let `g_N(x)=Cov(X_N(x),u dot Z)`. Exact Gaussian exponential tilting gives, for `f>=0` continuous,

`E[exp(u dot Z) exp(-<f,w M_N^D>)] = exp(|u|^2/2) E[exp(-<f exp(2g_N),w M_N^D>)]`.

Uniform convergence `g_N->g`, marginal weak convergence, and tightness of the weighted measures pass this identity to the limit. The continuum derivative measure obeys the smooth Cameron--Martin shift rule `D_D(X+h)=exp(2h)D_D(X)` on compact interiors by the positive Seneta--Heyde approximations and the shift argument in the stable-transfer lemma. Hence the limiting tilted Laplace transform is that of `(w D_D,Z)`.

Cylinder functions are dense in `L^1` of the sigma-field generated by all `Z_pq`, so the convergence is stable relative to that full sigma-field. The derivative measure is measurable with respect to it. Joint convergence of `(w M_N^D,w D_D)` is consequently to the diagonal law, which implies convergence in probability in any metric for weak convergence of finite measures.

## Scope and dependency boundary

This is an application of the published square-lattice critical GMC marginal theorem plus an explicit Gaussian-tilt argument. The new conclusion here is the common-coordinate stable and in-probability version needed by the massive Dirichlet correction and Gibbs transfer; it is not a new marginal critical GMC theorem. The finite sine-coordinate convergence is elementary and can be checked mode by mode. The argument does not establish the periodic massive marginal limit, the massive-harmonic factor, or global assembly.

The critical shift identity and normalization conversion are checked by `verify/pphi2_periodic_critical_dirichlet_stable_probe.py`. The stable-convergence argument uses the Gaussian-tilt lemma in `proofs/pphi2_periodic_critical_gmc_stable_transfer.md`. The probe validates the algebraic constants and finite-mode formulas; it does not replace the cited marginal theorem or the stable-convergence argument.

Rhodes--Vargas, *Gaussian multiplicative chaos and applications: A review*, Theorem 5.13 (DOI 10.1214/13-PS218), states the earlier marginal result in the isoradial convention. For square spacing `a_N`, the isoradial radius is `a_N/sqrt(2)` and the dual-face area is `a_N^2`. The normalizer `sqrt(log(sqrt(2)/a_N))` is asymptotic to `sqrt(log R_N)`. Their limiting coefficient `sqrt(2/pi)` agrees with the explicit conversion above.
