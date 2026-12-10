# Fixed-torus lattice Gibbs ultraviolet limit

## Formal endpoint

As of 2026-12-01, the assembled theorem is
`Pphi2Clean.UpstreamLattice.gibbsActualSiteLaw_nyquist_tendsto` in
`formal/lean/s6/pphi2_clean/AImathPPhi2Clean/GibbsActualMeasureLimit.lean`.
Its source law is `gibbsActualSiteLaw`, the normalized exponential Wick
tilt of `gibbsActualSiteGaussian`, defined directly by the finite lattice
covariance. Its image is taken under `gibbsSiteNyquistLift` on
`OptimalRegularityFourierCompletion 2`. The parameters are arbitrary
`L,mass,s>0`, even degree `k>=2`, and a positive leading coefficient.
All lower coefficients are arbitrary real numbers. The index `n+1`
covers every positive lattice size.

The theorem constructs the lattice integrability and positive partitions,
the continuum integrability and positive partition, a measurable version
of the common massive Fourier field, and the continuum energy as the
Gaussian `L2` limit of canonical spectral Wick energies. It then proves
whole-sequence weak convergence of the actual site-law pushforwards.
The identity between shared-noise tilts and these site-law pushforwards
is proved by `gibbsTiltLaw_map` using the exact sampler marginal.
The uniform integrability input is supplied by the unconditional
`gibbsActualSharedWeight_uniformIntegrable` theorem. The component
contracts described below are assembled by this endpoint.

The server build and separate direct replay, their commands, toolchain,
source hashes, full output and successful exit codes are preserved in
`deliverables/20261201_gibbs_actual_site_law_limit_build.txt`.
The endpoint axiom footprint is exactly
`propext`, `Classical.choice`, and `Quot.sound`.
The build records the existing Mathlib manifest-revision warning.
Current graph registration can be checked with
`python tools/run_periodic_gibbs_checks.py`.

## Analytic argument

Fix `L,m>0`, a real polynomial `P` of even degree `r>=2` with positive
leading coefficient, and `s>0`. Constants below may depend on these fixed
parameters, never on the mesh. Write `a=L/N`, `G_N=(Z/NZ)^2`. Use the actual
periodic Gaussian `mu_N` of precision `a^2(m^2-Delta_a)`, and the symmetric
Nyquist lift `I_N` in `proofs/optimal_regularity_lift.md`. The Fourier convention
is `e_k(x)=exp(2 pi i k.x/L)` and normalized Fourier coefficients. Define

`V_N=a^2 sum_j :P(phi_N(j)):_{c_N}`, with `c_N=E phi_N(j)^2`.

Wick ordering here is linear in the monomials of `P`; lower odd powers are
allowed. For each `N` this is a continuous function bounded below: the
one-variable Wick polynomial still has positive leading coefficient and
even degree. Consequently `Z_N=E exp(-V_N)` is finite and strictly positive.
The source of the desired pushforward is the probability
`Z_N^{-1} exp(-V_N) mu_N`, on the *site configuration* space.

## Joint coupling and cutoff estimates

Use the construction of the common Fourier coupling in the free-field
article: on signed interior modes share the conjugate-symmetric standard
Gaussian family with the continuum field `U`; sample the remaining lattice
Gaussian blocks separately with the true lattice covariance. The amplitude
on a residue `k` has variance `b_N(k)=L^{-2}/lambda_N(k)`. In the continuum
`b(k)=L^{-2}/(m^2+(2 pi/L)^2 |k|^2)`. This realizes the actual lattice laws
by inversion and gives `I_N phi_N -> U` in mean square on `H^{-s}`, by the
summable Fourier majorant. Explicitly, choose the integer representative
of each nonzero pair `{k,-k}` whose first nonzero coordinate is positive.
On a single countable product of standard real Gaussians, use a real
normal at zero and `(X_k+iY_k)/sqrt(2)` at each representative, with its
conjugate at the other frequency. The even-grid boundary uses independent
normals indexed by grid size and residue conjugacy block: one real
normal at a self-opposite residue, and a complex pair elsewhere. After
scaling by `sqrt(b_N(k))`, the real and imaginary parts in each two-residue
block have variance `b_N(k)/2` and zero covariance. A self-opposite residue
has real variance `b_N(k)` and vanishing imaginary part. Distinct blocks
are uncorrelated under the actual site Gaussian and therefore independent
by joint Gaussianity. This identifies the entire Fourier law, and inverse
Fourier transformation yields the exact site marginal for each `N`.

Each Nyquist share is the reciprocal of the number of representatives of
its residue in the closed box. The shares add to one at lattice samples
and never increase coefficient variance. By the sine chord bound, every
lifted coefficient has second moment at most `C/(1+|k|^2)`, also valid
outside the box where the coefficient is zero. At each fixed `k`, eventually
it is strictly interior and its mean-square error against the continuum
coefficient is `(sqrt(b_N(k))-sqrt(b(k)))^2`, which tends to zero. By Tonelli
the expected squared Sobolev error is the sum of the weighted coordinate
errors. They are dominated by `C(1+|k|^2)^(-1-s)`, summable for `s>0` in two
dimensions. Dominated convergence gives the full mean-square convergence.

For integer `R>=1`, when `N>4R` retain only residues represented by
`|k|_infty<=R`, with no Nyquist duplicates. Call the site field `phi_{N,R}`.
Define `V_{N,R}` from it with **its own** variance `c_{N,R}`. For `N<=4R`
set `phi_{N,R}=phi_N` and `V_{N,R}=V_N`. Define `V_R` by the physical
integral of the Wick polynomial of the analogous continuum projection `U_R`,
again with its own point variance.

For each homogeneous degree `q>=1`, the two-point Wick identity is
`E[:X^q: :Y^l:]=1_{q=l} q! Cov(X,Y)^q` for jointly centered Gaussian
variables, each Wick ordered with its own variance. It follows by extracting
coefficients from the expectation of the product of the two Wick generating
functions, which is `exp(t u Cov(X,Y))`. For nested cutoffs the cross
covariance is the covariance of the smaller cutoff. With `b_{N,R}` the
restricted multiplier, the variance of the difference of the integrated
degree `q` energies is therefore exactly

`q! L^4 [(b_N^{*q})(0) - (b_{N,R}^{*q})(0)]`.

This is unnormalized counting convolution on `G_N`, so the frequency
constraint is zero *modulo N*, not zero in the integer lattice. The
continuum formula for two finite nested cutoffs is the same with convolution
on `Z^2`. The degree-zero difference vanishes; the degree-one difference
vanishes because the zero mode is retained.

For `q>=2` use `u=q/(q-1)`. By the chord estimate and square-shell counting,
`||b_N||_u <= C` and `||b_N-b_{N,R}||_u <= C R^{-2/q}`, uniformly in `N`.
Indeed, using just one signed representative per residue, the `u`-th power
of the tail norm is bounded by `C sum_{j>R} j^{1-2u}`. The same bounds hold
on `Z^2` for finite continuum cutoffs. Telescoping the convolution powers
and applying counting-measure Young gives the bound `C R^{-2/q}` at zero.
In detail, after convolving `j<q` factors the reciprocal output exponent is
`1-j/q`, and the last factor produces the supremum norm. The argument is
uniform over the groups and includes every alias term. Taking square roots
and summing the monomials yields

`||V_N-V_{N,R}||_2 <= C R^{-1/r}` and `||V_S-V_R||_2 <= C R^{-1/r}` for `S>=R`.

Thus `V_R` has a finite limit `V` in `L^2`. It is a Borel functional of `U`
up to null sets: each `V_R` is a finite-coordinate polynomial, and an
almost-surely convergent subsequence defines a Borel version (assign zero
where it fails). For fixed `R` and `N>rR` with `N>4R`, no nonzero multiple of
`N` can occur in any Fourier coordinate of the sum of at most `r` retained
frequencies. The discrete spatial average of each polynomial term thus
equals the continuous spatial average of the corresponding trigonometric
polynomial. The coefficient amplitudes and the cutoff point variance
converge; finite-dimensional Gaussian moments give `V_{N,R}->V_R` in
`L^2` on the common coupling. The two cutoff estimates prove `V_N->V`
in `L^2`, hence joint convergence in probability with the lifted field.

## Fixed-volume Nelson estimate

The coarse field has point variance `c_{N,R} <= C log(2+R)`, including
the case `N<=4R`, by summing the chord majorant over the corresponding
frequency box. For `c>=0` put `A=sqrt(1+c)` and substitute `x=A y` into
the Wick polynomial. After division by `A^r` the leading coefficient is
fixed, and all other coefficients are uniformly bounded: a monomial Wick
term of degree `q-2j` contains `c^j A^{q-2j-r}`. Positive even leading
degree then gives a uniform polynomial lower bound in `y`. In particular,
`V_{N,R} >= -C [log(2+R)]^{r/2}`. This bound is only used for the coarse
field, never as a mesh-uniform bound on the full pointwise energy.

The distinction is necessary even for `P(x)=x^4`. Its Wick polynomial is
`(x^2-3c_N)^2-6c_N^2`. The exact minimum of `V_N` over site configurations
is therefore `-6 L^2 c_N^2`, attained by the constant configuration
`phi_N(j)=sqrt(3c_N)`. This is also the essential infimum under the
nondegenerate lattice Gaussian, by continuity and full support. On signed
interior frequencies, `sin^2(pi k_i/N) <= (pi k_i/N)^2` bounds the lattice
eigenvalue from above by the continuum one. Summing the resulting lower
bound for `b_N` on square shells `1 <= |k|_infty <= floor(N/4)` gives
`c_N >= C log N` for large `N`. Thus even an almost-sure deterministic
lower bound independent of `N` is impossible in this example.

Use Gaussian hypercontractivity in the form `||F_q||_p <=
(p-1)^{q/2} ||F_q||_2`, `p>=2`, on the homogeneous Gaussian chaos of
degree `q` (the project paper derivation is in
`proofs/pphi2_hypercontractivity.md`). To verify membership for the actual
sharp mask, take the finite vector `g` of independent standard real normals
in the lattice Fourier blocks, including the Nyquist boundary. Write the
actual site variable as `u_j.g`. For `N>4R`, the retained residue set is
invariant under conjugation, so the mask keeps or discards each entire block.
With `M` the corresponding real coordinate projection, the coarse site
variable is `(M u_j).g`; take `M=1` for `N<=4R`. The matching Wick variances
are precisely `||u_j||^2` and `||M u_j||^2`.

Let `H_n=W_n(-;1)` denote the variance-one Wick polynomial. Factoring the
Wick generating function `exp(t v.g-t^2||v||^2/2)` across coordinates gives

`W_q(v.g;||v||^2) = sum_{|alpha|=q} (q!/alpha!) v^alpha prod_i H_{alpha_i}(g_i)`.

The identity includes `v=0` and does not divide by the variance. Subtract
the formula at `u_j` and `M u_j` and sum with site weight `a^2`. Only
multi-indices with a positive exponent on a discarded coordinate survive,
and all terms are still in degree `q`. Thus hypercontractivity applies to
the actual sharp-cutoff difference at each degree in its original Gaussian
law. Inserting the convolution rate and summing over the finitely many
degrees gives `||V_N-V_{N,R}||_p <= C(L,m,P)(p-1)^{r/2} R^{-1/r}` with the
constant independent of `p,N,R`.

The elementary Wick proof in `proofs/pphi2_standard_noise_moment.md` gives
the sufficient bound `||V_N-V_{N,R}||_p <= C p^{r/2}(R+1)^(-1/r)`
without an Ornstein--Uhlenbeck semigroup input. Enlarge `C` to be positive.
Write `u=t^{2/r}` and choose `epsilon>0` with
`A(2 epsilon)^{r/2} <= 1/2`, where `A` is the coarse lower-bound constant.
Set `R=floor exp(epsilon u)`. Since
`log(2+R) <= epsilon u+log 3 <= 2 epsilon u` eventually, the coarse
energy is at least `-t/2`, uniformly in `N`.

Choose `0<theta<2 epsilon/r^2`, put `delta=epsilon/r-r theta/2>0`,
and set `p=floor exp(theta u)`. Eventually `p>=2` and
`p>=exp(theta u)/2`, whereas `R+1>exp(epsilon u)`. Markov gives

`Pr(V_N<=-t) <= [2C p^{r/2}(R+1)^(-1/r)/t]^p`.

The logarithm of the bracket is at most
`log(2C)-log t-delta u <= -delta u/2` eventually. Consequently

`sup_N Pr(V_N<=-t) <= exp[-(delta/4) t^{2/r} exp(theta t^{2/r})]`.

If `N<=4R`, the coarse mask equals the full mask and the error vanishes;
the coarse deterministic bound then makes the event empty. This handles
the cutoff uniformly across all positive lattice sizes. Layer-cake gives
`sup_N E exp(-h V_N)<infty` for every finite `h>0`, at fixed volume.
The parameter choice and all-real-threshold argument are also given in
the detailed article, Proposition `prop:nelson`.

As of 2026-12-02, `GibbsHalfDegreeMoments.lean` proves the actual energy
moment estimate at natural moment orders. `GibbsDoubleExponentialTail.lean`
proves the measure-theoretic Markov implication with the coarse lower
bound, normalized moment bound and exponential moment-order condition as
explicit hypotheses, and verifies the floor factor. The eventual selection
of the lattice cutoff and these hypotheses is the paper argument above.
The replay record is `deliverables/20261202_gibbs_half_degree_and_tail_build.txt`.

## Identification and verification boundary

On the common probability space `exp(-V_N)->exp(-V)` in probability.
The bound for any `h>1` gives uniform integrability and hence `L^1`
convergence of these densities. In particular `Z_N -> Z=E exp(-V)` with
`0<Z<infty`. For any bounded continuous `f` on `H^{-s}`, first replace
`exp(-V_N)` by `exp(-V)` in the tested expectation, using the `L^1` error.
Then use `f(I_N phi_N)->f(U)` in probability and boundedness, truncating
the fixed integrable weight `exp(-V)` if needed. The resulting normalized
expectations converge along the full sequence to the measure with density
`Z^{-1} exp(-V)` relative to the continuum massive Gaussian law. This
identifies the limit via the continuum spectral Wick functional, without
assuming continuity of that functional in `H^{-s}`.

The abstract probability-law step is implemented by `gibbsTiltLaw_tendsto`
in `formal/lean/s6/ArbitraryDimRawGaussian/AImathPPhi2Clean/GibbsTiltMeasure.lean`.
It assumes measurable weights and fields, integrability, positive partition
functions, uniform integrability, and convergence in measure of the fields
and weights. The energy-level contract `gibbsEnergyTiltLaw_tendsto` in
`formal/lean/s6/ArbitraryDimRawGaussian/AImathPPhi2Clean/GibbsEnergyTilt.lean`
derives weight convergence, integrability, and positive partition functions
from energy convergence in measure and the explicit uniform integrability input.
The server replay for the weight-level theorem is in
`deliverables/20261128_pphi2_gibbs_tilt_measure.log`. The clean Lean package now
also has component endpoints for the distinct-variance Wick pairing
(`GibbsCovarianceStein.lean`), the residue/convolution identity and actual
lattice cutoff-error rate (`GibbsFiniteCovarianceEnergy.lean`,
`GibbsLatticeEnergyRate.lean`, `GibbsPolynomialEnergyRate.lean`), and the
fixed-cutoff alias, polynomial, coefficient, variance, and abstract `L²`
continuity steps (`GibbsFixedCutoffAliasing.lean`,
`GibbsFixedCutoffPolynomial.lean`, `GibbsWickCoefficients.lean`,
`GibbsFixedCutoffVariance.lean`, `GibbsFixedCutoffL2.lean`). These are
component results. The actual-energy assembly is now proved in
`formal/lean/s6/pphi2_clean/AImathPPhi2Clean/GibbsActualEnergyL2.lean`:
`gibbsActualSharedEnergy_L2` constructs the full actual lattice energies and
the continuum spectral energies as sequences in the same Gaussian `L²` space,
identifies the lattice energy almost everywhere with the actual oriented site
sample, and proves both sequences converge to one limit. Its hypotheses are
polynomial coefficients, `L,m>0`, degree `k>=2`, and a growing cutoff meeting
the stated mesh constraints; no uniform-moment assumption is added. The server
build and `#print axioms` replay are recorded in
`deliverables/20261130_gibbs_actual_energy_l2_build.txt`; the endpoint depends
only on `propext`, `Classical.choice`, and `Quot.sound`. This closes the Lean
energy-convergence component. Exponential-density uniform integrability
is supplied by `GibbsActualWeightUI.lean`, and the site-law weak-limit
assembly is supplied by `GibbsActualMeasureLimit.lean` as specified above.

The Nelson proof above verifies sharp-mask chaos membership and the uniform
moment bound on paper. The finite-chaos discussion below distinguishes this
argument from the individual Lean contracts for the heat split.
Fixed-volume periodic Gibbs approximation itself is not a priority claim;
compare Barashkov, Gunaratnam and Hofstetter, *Multiscale coupling and the
maximum of P(phi)_2 models on the torus*, DOI `10.1007/s00220-023-04850-2`.

### Finite-chaos bridge for the uniform density bound

The standard-noise hypothesis used by the clean Gibbs modules is
`StandardGaussianPolynomialMoment k B`: it asks for a dimension-independent
`L^p` bound for every `MvPolynomial (Fin d) ℝ` of total degree at most `k`.
This is stronger in its statement than the upstream estimate for powers of a
single Gaussian linear functional, so that estimate alone is not a valid
justification for the hypothesis.

There is, however, a matching finite-chaos interface in the pinned upstream
Lean worktree: `Pphi2.chaosLE_moment_le` in
`Pphi2/NelsonEstimate/ChaosMoment.lean` bounds an element of
`GaussianHilbert.wienerChaosLE n k` on `stdGaussianFin n` by
`((k+1)(p-1)^(k/2))^p` times its `L2` moment to the power `p/2`, uniformly in
`n`. Thus a polynomial proof can proceed by (i) putting its standard-Gaussian
`L2` representative in chaos degree `<= k`, (ii) applying this theorem, and
(iii) using `(k+1)(p-1)^(k/2) <= (k+1)p^k` for `p>=2` to instantiate the clean
moment contract. The existing upstream file
`Pphi2/NelsonEstimate/AsymRoughErrorChaosStd.lean` illustrates the membership
and transfer pattern for a particular rough-error polynomial; it is not a
proof for every `MvPolynomial` and is not imported by the clean Lake package.

The more economical route for this application avoids proving the assertion
for every polynomial. The actual energy difference is already a finite sum
of Wick powers of linear forms, as `GibbsGaussianNoisePolynomial.lean`
constructs. The upstream project has gone further for its canonical
smooth/rough decomposition: `canonicalRoughError_neg_tail_uniform_in_aN`
packages the finite-chaos representation and uniform variance estimate into
a negative-tail bound, while `canonicalFullInteractionJoint_moment_le`
gives the Bonami--Nelson moment estimate for the full interaction. Both
declarations replay with only `propext`, `Classical.choice`, and `Quot.sound`;
the replay is recorded in
`deliverables/20261129_pphi2_finite_chaos_axiom_replay.txt`. This is stronger
than the bare coordinate-Wick-sum bridge, but it is still not a proof of the
clean model: the canonical joint field must be identified measure-preservingly
with the actual/coarse-mask Gaussian coupling used in
`GibbsGaussianNoisePolynomial.lean`, with matching covariance, Wick variances,
and mesh normalization. There is also a substantive cutoff mismatch: the clean
`gibbsCoarseMask` is the sharp radius-`R` projection, whereas the upstream
canonical split uses the heat multiplier `exp(-T * eigenvalue)` and splits
the covariance into heat-smoothed and residual parts. A theorem for that
canonical split cannot be instantiated by changing notation; the sharp-mask
version needs its own Wick expansion and uniform variance/tail estimates.

Also, the upstream `asymNelson_exponential_estimate` still consumes the
separate `polynomial_chaos_exp_moment_bridge` axiom documented in
`PolynomialChaosBridge.lean`; the two axiom-clean tail/moment theorems do not
discharge that bridge by themselves. The direct sharp-mask argument does not
need a transfer from the heat split. Its Lean analogue still needs to compose
the actual Wick-linear-form chaos membership, the dimension-free moment bound,
and the coarse-energy lower bound to discharge the density gate.

There is a more precise clean-project route for the moment step than proving
`StandardGaussianPolynomialMoment` for every polynomial. Write the actual
energy error as `F = sum_{j=0}^k a_j F_j`, where `F_j` is the difference of the
full and sharp-mask Wick energies of order `j`. The clean module
`GibbsGaussianNoisePolynomial.lean` proves this decomposition. Crucially, the
individual homogeneous L2 cutoff estimate is already available as
`gibbsActualLatticeEnergy_uniform_rate`: for each fixed `j >= 2`, its squared
error is bounded uniformly in the mesh by `D_j (R+1)^(-2/j)`. Thus the
component rates do not need to be inferred from a bound on the sum.
`gibbsActualLatticePolynomialEnergy_uniform_rate` separately aggregates these
rates by a finite-sum Cauchy estimate.

The exact missing moment theorem is a dimension-free Gaussian chaos estimate
for each actual `F_j`, pulled back to the finite independent standard-noise
coordinates. `GibbsCovarianceStein.lean` proves
`finiteCovarianceGaussianMeasure_wick_pairing`, and the covariance lemmas
identify the full/coarse Wick variances; these support checking that the
spatial sums of order-j Wick polynomials lie in homogeneous Gaussian chaos j.
They are not themselves a hypercontractivity theorem. If that membership and
the dimension-free Bonami--Nelson bound are proved, then for every `p >= 2`
each component obeys `||F_j||_p <= (p-1)^(j/2) ||F_j||_2`. Combining with its
own L2 rate and finite-sum Minkowski yields an actual-energy-error moment
bound, with explicit degree-dependent constants and cutoff decay. This is a
precise proof target, not a completed Lean result.

Do not transfer the aggregate L2 rate to components using orthogonality:
orthogonality only says `||F_j||_2 <= ||F||_2`, and the latter can be small
without giving the required cutoff decay for every component. Also, high
moments of the full-minus-coarse error alone do not establish uniform
integrability of `exp(-V_N)`. The density gate still needs the full actual
energy's negative-tail estimate, assembled from a coarse-energy stability
lower bound and the error tail at the required scales, uniformly in both mesh
and cutoff, followed by the exact UI argument. The pairing identity,
homogeneous-chaos membership, dimension-free moment estimate, and this
full-energy tail assembly remain open Lean obligations; no conditional moment
premise counts as discharging them.

## Cross-Wick moment: proof and finite-dimensional contract

Let `(X,Y)` be any jointly centered real Gaussian pair, including a
degenerate pair. Write `c=E X^2`, `d=E Y^2`, `h=E XY`. Define `W_n(x;c)`
by the generating function `exp(tx-ct^2/2) = sum_n W_n(x;c)t^n/n!`.
Differentiation in `t` gives `W_0=1`, `W_1=x` and
`W_{n+2}=x W_{n+1}-(n+1)c W_n`. Thus this is the same polynomial as the
finite-dimensional Lean recurrence, even when `c=0`.

Since `tX+uY` is centered Gaussian with variance `ct^2+2htu+du^2`,

`E[exp(tX-ct^2/2) exp(uY-du^2/2)] = exp(htu)`.

For any fixed derivative orders `j,k`, the differentiated integrand on
`|t|,|u|<=1` is dominated by a constant times
`(1+|X|+|Y|)^(j+k) exp(|X|+|Y|)`. This is integrable: absorb the polynomial
in an exponential and bound the latter by a sum of exponentials of the
four signed linear combinations of `X,Y`, whose Gaussian moment generating
functions are finite. Hence the mixed derivative at zero is the expected
product `E[W_j(X;c) W_k(Y;d)]`. On the right only equal orders contribute,
with value `j! h^j`; in degree zero the value is `1`. This proof uses neither
invertibility of the pair covariance nor equality of the two variances.

For application in Lean, the finite-dimensional probability interface must
supply the covariance of each linear form and justify the generating-function
coefficient extraction under expectation (or compute the same coefficients
from finite Gaussian moments). The Wick recurrence alone supplies neither.
In the nested lattice cutoff application the full and coarse point variances
are generally different, while the cross covariance is the coarse kernel.
For a negative control take `X=Y` standard normal and `j=k=2`: ordering both
with their actual variance gives `2`; ordering both with variance zero gives
`3`. Neither the finite Fourier power identity nor the abstract Gibbs tilt
contract tests this variance matching.

## Lean: fixed-cutoff Wick energy bridge

The clean Lean project now composes two existing interfaces. If the variance
parameter of the degree-`k` Wick potential converges, its complex polynomial
coefficients converge. If, in addition, each shared-noise monomial through
degree `k` is in `L²` and the finitely many mode amplitudes converge, the
normalized site average converges in `L²` to the corresponding limiting
zero-mode polynomial. Under `k R < N`, that `L²` representative agrees almost
everywhere with the actual periodic site average; the strict inequality is
the no-alias condition for the bounded frequency support. This is formalized
in `GibbsFixedCutoffWickEnergy.lean` and imports the exact masked potential
identity from `GibbsWickCoefficients.lean`.

The actual finite lattice Gaussian also has a finite-coordinate common-noise
bridge: `GibbsActualCommonNoise.lean` identifies the law of any selected,
independent real Fourier coordinates with the first marginal of the finite
function-space coupling, assuming the coordinate amplitudes have the exact
lattice variances. Its current Server 161 replay is
`deliverables/20261129_gibbs_actual_common_noise_current_replay.txt`; the
printed dependency list for this endpoint is `propext`, `Classical.choice`,
and `Quot.sound`. This supplies an exact finite-dimensional law comparison,
not convergence of the coordinates, convergence on the negative Sobolev
carrier, or the missing moment hypotheses for the fixed-cutoff energy bridge.

This result is deliberately conditional on a fixed finite mode index and fixed
degree. It does not prove the required common-noise monomial moment hypotheses
for the actual Gaussian field, does not send the cutoff to infinity, and does
not provide uniform exponential integrability, partition-function
convergence, or Gibbs weak convergence. Those remain later analytic gates;
the proof-graph node is therefore not promoted by this Lean bridge alone.
The Server 161 build and `#print axioms` transcript is recorded at
`deliverables/20261129_gibbs_fixed_cutoff_wick_energy_build.txt`.
