# Gaussian calibration of the BGH derivative measure

> owner: PPHI2_BGH_DERIVATIVE_MEASURE_IDENTIFICATION; asof: 2026-12-10

## Local square calibration

Use the BGL convention `g=2/pi`, `alpha=2/sqrt(g)`, and let `q_N` be the
zero-boundary DGFF on a square approximation. The field used in the present
paper is `X_N=q_N/sqrt(g)`, and the BGH field is
`Phi_N=X_N/sqrt(2 pi)=q_N/2`. Put

```tex
m_N=2 sqrt(g) log N-(3/4) sqrt(g) log log N,
t_N(x)=(m_N-q_N(x))/sqrt(log N).
```

For a height weight `Psi`, write the BGL measure

```tex
nu_N^Psi = (1/log N) sum_x Psi(t_N(x)) exp(alpha(q_N(x)-m_N)) delta_(x/N).
```

BGL Corollary 2.5 applies to `Psi=1` and `Psi(t)=t`. Its exact hypothesis
is that, for some `0 < kappa < 1/(2g)`, the function
`1_[0,infinity)(t) Psi(t) exp(-kappa t^2)` is Lebesgue integrable. For
`Psi(t)=t` this is immediate. The corollary does not require compact support
or boundedness: its proof first truncates `Psi` to `[-1,R]`, bounds the
probability of a height above `m_N+u` by BGL Lemma 3.7, and controls the
remaining positive-height tail by a constant times
`(1+u) int_R^infinity |Psi(t)| exp(-t^2(1/(2g)-epsilon)) dt` (BGL
equations (6.55)--(6.56)). This tends to zero for `Psi(t)=t`, with
`epsilon` chosen so `0 < epsilon < 1/(2g)-kappa`. Thus the unbounded linear
projection is justified by the stated source theorem, not by weak convergence
alone. With
`c_* = exp(2 c_0/g)/(2 sqrt(g))`, it gives

```tex
nu_N^Psi => c_* integral_0^infty Psi(t) t exp(-t^2/(2g)) dt * Z^D.
```

The BGH Gaussian observable (their Eq. (1.16), on the unit square) obeys the
exact identity

```tex
Z_N^BGH,G = (1/2) nu_N^(t)
 + [3 log log N/(4 sqrt(2 pi log N))] nu_N^1.
```

Indeed, `alpha(q_N-m_N)=2X_N-4 log N+(3/2)log log N`, and
`t_N=sqrt(g)(2 log N-X_N-(3/4)log log N)/sqrt(log N)`. These identities
give the coefficient `1/2` and the displayed vanishing correction exactly.
Since `nu_N^1` is tight by BGL Corollary 2.5, the correction tends to zero
in probability.

The Gaussian integral is

```tex
integral_0^infty t^2 exp(-t^2/(2g)) dt = sqrt(pi/2) g^(3/2),
```

so, at `g=2/pi`, its product with `c_*` is
`exp(2 c_0/g)/sqrt(2 pi)`. BGL Eq. (2.6), together with the
Junnila--Saksman circle-average/mollifier identification and JSW Theorem
5.4, gives

```tex
Z^D(dx) = alpha sqrt(2/pi) r_D(x)^2 D_D(dx) = 2 r_D(x)^2 D_D(dx).
```

Here `D_D` is normalized as in the present paper and `r_D` is conformal
radius. The variance expansion is
`d_D(x)=c_0/g+log r_D(x)`. Consequently

```tex
Z_N^BGH,G => exp(2 d_D(x))/sqrt(2 pi) * D_D(dx).
```

The exact finite-mesh identity from
`proofs/pphi2_bgh_derivative_normalization_reduction.md` then yields
`J_N => D_D` locally: its sitewise multiplier `exp(2d_N(x))` converges
uniformly on compact interiors to `exp(2d_D(x))`, while the unscaled
positive Wick masses vanish there in probability.

## Transfer from the square to the periodic massive Gaussian field

Fix a square chart `D` and a compact `K` in its interior. On the lattice
interior, use the massive Markov decomposition and the shared Dirichlet
sine-mode coupling already established in
`proofs/pphi2_periodic_critical_local_to_global.md`:

```tex
X_N = eta_N^0 + S_N + H_N,
```

where `eta_N^0` is massless zero-boundary, `S_N` is the massive-minus-
massless sine-mode correction, and `H_N` is the massive-harmonic extension
independent of `(eta_N^0,S_N)`. Write
`V_0=Var(eta_N^0)`, `V_S=Var(S_N)`, `C=Cov(eta_N^0,S_N)`, and
`V_H=Var(H_N)`, all pointwise on the mesh. The exact Wick identities are

```tex
M_N^m = F_N M_N^0,
F_N = exp(2 S_N-2 V_S-4 C),
J_N^m = F_N [J_N^0+(2 V_S+4 C-S_N)M_N^0],
J_N^per = exp(2 H_N-2 V_H) [J_N^m+(2 V_H-H_N)M_N^m].
```

To use these identities on one coupling, apply the signed stable-transfer
lemma in `proofs/pphi2_periodic_critical_gmc_stable_transfer.md` first to the
zero-boundary derivative measure `J_N^0` on the shared Dirichlet sine
coordinates. Its marginal limit is the BGL/JSW derivative measure just
calibrated. For each fixed sine coordinate, the covariance shift is its
sampled normalized sine eigenfunction times the convergent modal amplitude,
so it converges uniformly on `K`; the continuum derivative measure is
measurable in the full sine-coordinate sigma-field and has the shift rule
proved in that lemma. The unscaled positive measure `M_N^0` tends to zero in
probability by Seneta--Heyde tightness. Thus `J_N^0` converges in probability
on that coupling. The correction `F_N` also converges in probability in
`C(K)` by the mass-correction estimate, so `(J_N^0,M_N^0,F_N)` converges
jointly in probability.

The existing mode estimates give uniform convergence in probability on `K`
of `S_N`, `V_S`, `C`, and `V_H`; the harmonic interpolants `H_N` converge
in law in `C(K)` by the covariance and tightness estimate, and are independent
of the interior pair at every mesh. The positive critical masses
`sqrt((pi/2)log N) M_N^0` are tight, so `M_N^0` tends to zero locally in
probability. The preceding square calibration and multiplication by the
continuous correction factors therefore identify the local limit of the
actual periodic Gaussian derivative measure with the mollifier derivative
measure of the periodic massive field. A finite smooth partition of unity
assembles the global weak limit on the torus.

For convergence on the prescribed Fourier coupling, let `Z` be any finite
vector of its Gaussian coordinates and set
`g_N(x)=Cov(X_N(x),u dot Z)`. The existing Fourier-shift estimate gives
`g_N -> g` uniformly. The derivative approximants `J_N` are signed measures,
so the positive-measure stable-transfer lemma is not the applicable result.
Instead use the signed extension in
`proofs/pphi2_periodic_critical_gmc_stable_transfer.md`: its auxiliary positive
measure is the unscaled Wick mass `M_N`, which tends to zero since the
Seneta--Heyde normalized masses are tight. The exact shift rule is

```tex
J_N(X_N+g_N)=exp(2g_N)[J_N(X_N)-g_N M_N(X_N)].
```

The square calibration gives the marginal signed-measure limit, and the
uniform Fourier-shift estimate supplies the remaining covariance hypothesis.
The signed lemma therefore identifies the limit on the prescribed Fourier
coupling in probability. The existing `L^1` convergence of the normalized
Gibbs densities then transfers the joint limit to the actual lattice and
continuum Gibbs laws by the bounded-test truncation argument in
`proofs/pphi2_periodic_critical_gmc_stable_transfer.md`.

This argument identifies the BGH derivative measure with
`exp(2d(mu))/sqrt(2 pi) D_X` on the unit torus, where `mu=mL` after rescaling
the physical torus. On `T_L^2`, both measures acquire the common pushforward
area factor `L^2`; the scalar is unchanged.

## Literature and scope

The BGL near-extremal measure limit and its `Psi=t` corollary are imported
results. The massless-square conversion, the finite-part scalar, and the
local massive/harmonic transfer are normalization and coupling adaptations
to the actual periodic massive model. BGH already constructs the interacting
derivative-type measure limit via Theorem 1.1, Corollary 1.2, and Eq. (1.16).
The present identification specifies its exact relation to `D_X` on the
Fourier coupling. It does not identify the total mass with `Z^P` and does
not establish a spatial-height point-process limit.
