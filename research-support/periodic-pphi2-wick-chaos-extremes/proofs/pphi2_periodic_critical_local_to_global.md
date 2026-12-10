# Local Markov transfer and global assembly for critical massive GMC

> owner: PPHI2_PERIODIC_MASSIVE_CRITICAL_GMC_LIMIT; asof: 2026-12-09

## Theorem target

Let `X_N=sqrt(2 pi) phi_N` be the actual massive periodic site field on `T_L^2`, with mesh `a=L/N`, and let

`M_N^crit = a^2 sum_x exp(2 X_N(x)-2 Var(X_N(x))) delta_x`,

`B_N = sqrt((pi/2) log N) M_N^crit`.

For every `L,m>0`, `B_N` converges in probability in the weak topology of finite positive measures on the torus, on the common Fourier coupling and along all integer meshes. Its limit has the derivative normalization

`D(dx) = lim_epsilon (2 Var(X_epsilon(x))-X_epsilon(x)) exp(2X_epsilon(x)-2Var(X_epsilon(x))) dx`.

For each `s>0` and each stable polynomial defining the existing Wick Gibbs construction, `(B_N,I_N phi_N,V_N)` under the actual lattice Gibbs laws converges weakly to `(D,Phi,V)` under the continuum Gibbs law in `M_+(T_L^2) x H^(-s)(T_L^2) x R`.

## Continuum input on the massive torus

Write `G(z)` for the covariance kernel of `X`, so `(m^2-Delta)G=2 pi delta_0`. Choose a smooth cutoff `chi` supported in a coordinate disk about zero and equal to one on a smaller disk. The periodic function `u(z)=chi(z) log(1/|z|)` satisfies `-Delta u=2 pi delta_0+b` with `b` smooth. Fourier coefficients of `u` are therefore `O((1+|k|)^(-2))`, which gives `u in H^sigma(T_L^2)` for all `sigma<1`. The equation `(m^2-Delta)(G-u)=-b-m^2 u` gives `G-u in H^(2+sigma)(T_L^2)` for any `0<sigma<1`, by the strictly positive Fourier multiplier of the resolvent. The kernel `(G-u)(x-y)` has the same Sobolev regularity on the product torus since its only Fourier indices are `(k,-k)`. In a chart of sufficiently small diameter, the logarithmic covariance remainder is exactly this kernel.

The remainder is bounded and continuous by Sobolev embedding on the four-dimensional product. The covariance is positive on each nonzero chart test because all massive Fourier multipliers are strictly positive and the extension of that test by zero is nonzero. Thus Junnila--Saksman--Webb, Theorems 5.3 and 5.4 (Ann. Appl. Probab. 29 (2019), DOI 10.1214/19-AAP1492), apply on the bounded charts with `d=2` and remainder exponent `2+sigma>2`. Use a single periodic convolution `X_epsilon=rho_epsilon*X`, with a nonnegative smooth compactly supported unit-integral mollifier. On compact chart interiors it coincides with Euclidean convolution for sufficiently small epsilon. The two theorems give convergence in probability of both `D_epsilon` and `sqrt((pi/2) log(1/epsilon)) exp(2X_epsilon-2 Var(X_epsilon)) dx` to the same positive measure on compact chart interiors. The local limits agree on overlaps by uniqueness in probability for the same mollified tests. A finite smooth partition of unity gives a finite global limit `D`, measurable with respect to the continuum Fourier noises. The corresponding parameters for `Phi` are `t_c=2 sqrt(2 pi)` and variance subtraction `t_c^2 c_N/2=4 pi c_N`.

## Exact local factorization

Choose a small axis-aligned square `D` embedded in the torus, and a compact `K` strictly inside `D`. To get exactly square grid interiors at every mesh, round the lower corner to a nearby grid vertex and use `R_N=floor(ell/a)` lattice intervals in both directions, with `ell` the side of `D`. Both boundaries move by `O(a)` and `K` stays in the interior. The finite-volume massive Markov property gives, on this grid interior `D_N`,

`X_N = eta_N^m + h_N`,

where `eta_N^m` is zero-boundary massive and independent of the massive-harmonic extension `h_N`. Couple `eta_N^m=eta_N^0+S_N` through the same Dirichlet sine noises, as in `proofs/pphi2_periodic_critical_dirichlet_mass_correction.md`. Set

`V_N^0=Var(eta_N^0)`, `V_N^S=Var(S_N)`, `V_N^h=Var(h_N)`, and `C_N=Cov(eta_N^0,S_N)` pointwise on the lattice.

The pointwise variances add exactly, and the actual Wick exponential factors as

`exp(2X_N-2Var(X_N))`

`= exp(2eta_N^0-2V_N^0) * F_N * J_N`,

`F_N=exp(2S_N-2V_N^S-4C_N)`, `J_N=exp(2h_N-2V_N^h)`.

Fix a nonnegative continuous weight `w` supported in `K`. The massive Dirichlet correction note proves `F_N -> F` in probability in `C(K)`. Write `mu_N^0` for the zero-boundary measure with factor `sqrt((pi/2) log R_N)`. The stable Dirichlet note gives `(w mu_N^0,F_N) -> (w D_D^0,F)` in probability on the shared sine-noise space. The harmonic covariance note uses the covariance of `phi_N`. Here `h_N` is the harmonic part of `X_N`, so its covariance is `2 pi H_N`. The note therefore gives convergence in law of the standardized bilinear interpolants in `C(K)` and uniform convergence of `V_N^h` to `2 pi H(x,x)`. At each mesh, `h_N` is independent of the pair `(eta_N^0,S_N)`, hence `J_N=exp(2h_N-2V_N^h)` is independent of `(w mu_N^0,F_N)`. Independence at every `N`, the probability convergence of the first pair, and the distributional convergence of `J_N` imply

`(w mu_N^0,F_N,J_N) => (w D_D^0,F,J)`,

where `J=exp(2h-2V^h)` is independent of `(w D_D^0,F)`. Multiplication of a finite measure by a continuous function is continuous for weak convergence when the functions converge uniformly. Thus, for every continuous `f` on the torus,

`sqrt((pi/2) log R_N) a^2 sum_(x in D_N) w(x) f(x) exp(2X_N(x)-2Var(X_N(x)))`

converges in law to `integral w f F J dD_D^0`, by convergence in law of the weighted measures themselves. Here `D_D^0` is the zero-boundary derivative measure and `R_N=n_N+1` is the number of lattice intervals across `D`. The periodic target uses `sqrt((pi/2) log N)`. Since `R_N/N -> ell/L` for a fixed chart of side `ell`, `sqrt(log N/log R_N) -> 1`, which yields the local limit of `w B_N`.

## Identification of the continuum derivative measure

On an open neighborhood of `K` compactly contained in `D`, construct a copy `X'=eta^0+S+h` with `h` independent of `(eta^0,S)` and `S` the same-mode massive-minus-massless Dirichlet correction. The limiting covariance `2 pi H` of `h` is the difference of the periodic and killed massive covariances there, by the harmonic covariance note. Adding it to the covariance of `eta^0+S` therefore gives the restriction of the covariance of `X`. Equality of centered Gaussian distribution laws gives `X'=X` in law on this neighborhood. On `K` the common convolution gives `X'_epsilon=eta_epsilon^0+S_epsilon+h_epsilon`. The covariance kernels of `S` and `h` are continuous on a compact enlargement of `K`. The cross kernel `Cov(eta^0(x),S(y))` is continuous there too, since the sine coefficients are bounded by `C(p^2+q^2)^(-2)` and the modes are uniformly bounded. Thus all three diagonal covariance corrections of the mollified fields converge uniformly on `K`. The continuous fields `S_epsilon` and `h_epsilon` converge uniformly there to `S` and `h`.

Apply the exact Wick factorization to the mollified fields. It gives `M_epsilon(X')=F_epsilon J_epsilon M_epsilon(eta^0)`, with `F_epsilon,J_epsilon` the same variance and covariance corrections as in the lattice identity, now evaluated on the mollified fields. They converge uniformly on `K` to `F,J`. The positive Seneta--Heyde approximations for the massless Dirichlet field converge on interior tests to `D_D^0` with factor `sqrt((pi/2) log(1/epsilon))` by Theorems 5.3 and 5.4. The interior logarithmic remainder is smooth because subtracting the free logarithmic kernel cancels the Green equation in each variable. The mass on a compact neighborhood of `K` is tight by testing against a nonnegative cutoff equal to one there. Uniform convergence of the multipliers and weak convergence in probability of the positive measures identify the limit on the copy space as `FJ D_D^0`. The mollified measures for `X'` and `X` have equal laws on this interior for each sufficiently small `epsilon`, so `w FJ D_D^0` has the law of `w D`.

## From charts to the torus and the common coupling

Take a finite smooth partition of unity `chi_i` with each support compactly contained in an embedded square `D_i`. The convergence of the local measures and their multiplier triples above gives `chi_i B_N => chi_i D` as finite measures on the torus. The fixed-mode covariance-shift estimate in `proofs/pphi2_periodic_critical_fourier_shift.md` applies to the actual periodic field on every chart. The weighted version of the Gaussian stable-transfer lemma in `proofs/pphi2_periodic_critical_gmc_stable_transfer.md` therefore gives

`chi_i B_N -> chi_i D`

in probability in the weak topology on the specified common Fourier coupling. A finite sum preserves convergence in probability, and `sum_i chi_i=1`; thus `B_N -> D` globally.

The free-field coupling already gives `I_N phi_N -> Phi` in probability in `H^-s` for every `s>0`, and `V_N -> V` in probability for the Wick energy. Therefore the triple

`Y_N=(B_N,I_N phi_N,V_N) -> Y=(D,Phi,V)`

converges in probability under the Gaussian reference law, with values in the product of finite positive measures on the torus (weak topology), `H^-s`, and `R`. Let `r_N` and `r` be the normalized lattice and continuum Gibbs densities on that same reference space. The established hypothesis is `E|r_N-r| -> 0`, with `E r_N=E r=1`. For every bounded continuous `F` on the product carrier,

`|E[r_N F(Y_N)]-E[r F(Y)]|`
`<= ||F||_infinity E|r_N-r| + E[r |F(Y_N)-F(Y)|] -> 0`.

The first term vanishes by the density `L^1` hypothesis. For the second, `F(Y_N)-F(Y)` is bounded and converges to zero in probability; truncating the fixed integrable density `r` proves convergence of the weighted expectation to zero. This gives the requested joint weak convergence under the actual Gibbs laws, without requiring critical-mass moment bounds. The abstract weight/field transfer is represented by `gibbsTiltLaw_tendsto` and `gibbsEnergyTiltLaw_tendsto` in `formal/lean/s6/ArbitraryDimRawGaussian/AImathPPhi2Clean/GibbsTiltMeasure.lean` and `GibbsEnergyTilt.lean`; the present paragraph identifies the product-valued instantiation and does not claim a separate Lean replay of that instantiation.

## Dependencies and verification boundary

- Biskup--Gufler--Louidor Corollary 2.5 supplies the zero-boundary marginal, with the circle-average identification of Junnila--Saksman. The exact conversion and common-sine-coordinate strengthening are in `proofs/pphi2_periodic_critical_dirichlet_stable_limit.md`.
- Junnila--Saksman--Webb Theorems 5.3 and 5.4 supply the continuum mollification theorems. The resolvent verification above specializes them to the massive torus.
- The massive Dirichlet smooth correction and exact Wick factor are in `proofs/pphi2_periodic_critical_dirichlet_mass_correction.md`.
- The massive-harmonic covariance convergence and local tightness are in `proofs/pphi2_periodic_critical_harmonic_covariance.md`.
- The common periodic Fourier covariance shifts are in `proofs/pphi2_periodic_critical_fourier_shift.md`.
- The algebraic Wick factorization and derivative-measure correction identity are checked by `verify/pphi2_periodic_critical_local_to_global_probe.py`.

The CAS probe checks identities and normalizations. The uniform discrete estimates are in the cited harmonic and mass correction proofs. The common-space `L^1` density convergence and the field and energy limits are established in `proofs/pphi2_torus_gibbs_uv_limit.md`, under Joint coupling and cutoff estimates and Identification and verification boundary.
