# Exact reduction of the BGH derivative observable

> owner: PPHI2_BGH_DERIVATIVE_MEASURE_IDENTIFICATION; asof: 2026-12-10

## Conventions and statement

Work first on the unit square torus with mesh `epsilon=1/N`. Let `Phi_N` be
the lattice field in the BGH normalization and put

```tex
X_N = sqrt(2 pi) Phi_N,
v_N = Var(X_N(x)),
d_N = v_N - log N.
```

The variance is translation invariant. Define finite signed/positive measures

```tex
M_N(dx) = N^(-2) sum_x exp(2 X_N(x)-2 v_N) delta_(x/N)(dx),
J_N(dx) = N^(-2) sum_x (2 v_N-X_N(x)) exp(2 X_N(x)-2 v_N) delta_(x/N)(dx).
```

Let `Z_N^BGH` be the measure in BGH equation (1.16). Then the following
identity is exact at every mesh:

```tex
Z_N^BGH = exp(2 d_N)/sqrt(2 pi) * (J_N - 2 d_N M_N).
```

The physical torus `T_L^2` version is its pushforward multiplied by `L^2`,
because the physical area per site is `(L/N)^2` rather than `N^(-2)`.

## Derivation

BGH equation (1.16) has site weight

```tex
N^(-2) (2 log N/sqrt(2 pi)-Phi_N)
       exp(-2 log N+sqrt(8 pi) Phi_N).
```

Since `sqrt(8 pi) Phi_N=2 X_N` and
`2 log N/sqrt(2 pi)-Phi_N=(2 log N-X_N)/sqrt(2 pi)`, its exponential
factor satisfies

```tex
exp(-2 log N+2 X_N)
 = exp(2 d_N) exp(2 X_N-2 v_N),
```

and its linear factor satisfies `2 log N-X_N=(2v_N-X_N)-2d_N`.
Multiplying gives the claimed identity, including its sign and factor
`1/sqrt(2 pi)`.

## Vanishing finite-part correction

The established periodic critical theorem gives

```tex
B_N = sqrt((pi/2) log N) M_N  -> D_X
```

in probability as finite positive measures on the compact torus. Total mass
is continuous for weak convergence on a compact space, so `B_N(T^2)` is
tight. The variance finite-part theorem gives `d_N -> d(mu)`, hence `d_N` is
bounded. Therefore

```tex
||Z_N^BGH - exp(2 d_N)/sqrt(2 pi) J_N||_TV
 <= 2 |d_N| exp(2 d_N)/sqrt(2 pi) * B_N(T^2)/sqrt((pi/2) log N)
 -> 0
```

in probability. Thus the Seneta--Heyde limit removes the zero-order mass
correction, but it does not by itself identify the limit of `J_N`.

## What this does and does not prove

This file establishes an exact finite-mesh normalization reduction and shows
that the BGH derivative observable and exact-variance Wick derivative
observable differ asymptotically only by the deterministic factor
`exp(2 d(mu))/sqrt(2 pi)`, once the Gaussian derivative limit is identified.
This reduction alone does **not** identify the Gaussian limit of `J_N` with
the continuum mollifier derivative measure `D_X`, nor does it identify the
total mass with `Z^P`.

The companion proof note
`proofs/pphi2_bgh_gaussian_derivative_calibration.md` supplies the proposed
Gaussian calibration and its periodic transfer. That argument uses BGL
Corollary 2.5 with `Psi(t)=t`, the local square normalization above, the
massive harmonic decomposition, and signed stable transfer on the prescribed
Fourier coupling. The derivative-measure identification node remains
`IN_PROGRESS` until those inputs and the claimed common-coupling conclusion
are audited together; a marginal convergence claim alone is insufficient.
Even after this Gaussian/interacting measure identification, a separate
extremal-process theorem is needed before comparing its total mass with `Z^P`.

## Source boundary

- BGH, Theorem 1.1 and Corollary 1.2: lattice/continuum coupling of the
  interacting field with a Gaussian free field plus a regular difference.
- BGH, equation (1.16): derivative-type actual-site observable.
- BGH, Theorem 1.3: centered maximum converges to a randomly shifted Gumbel.
- BGH, Section 1.2 after equation (1.16): construction of the derivative
  measure limit through their coupling; the text says the relation of `Z^P`
  to critical chaos is believed, not established there.
- `proofs/pphi2_periodic_critical_local_to_global.md`: common Fourier-coupled
  Seneta--Heyde limit for the actual massive periodic lattice.
- `proofs/pphi2_periodic_gaussian_variance_finite_part.md`: convergence of
  `d_N` along every integer mesh, including both parity classes.

The BGH measure construction and maximum theorem are imported results. The
finite-mesh identity and the vanishing correction above are the present
normalization reduction. No priority claim is made for measure existence.
