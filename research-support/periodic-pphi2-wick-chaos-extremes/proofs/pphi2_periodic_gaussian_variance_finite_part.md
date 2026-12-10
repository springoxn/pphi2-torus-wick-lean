# Periodic massive variance finite part

- status: proved on paper, conditional only on the named spectral-zeta theorem
- model: unit square torus, nearest-neighbor periodic Laplacian, mass `mu > 0`
- imported source: Chinta--Jorgenson--Karlsson, Theorem 7.3, equations (82)--(83)

## Statement

For `k` in `(Z/NZ)^2`, set

```tex
Lambda_N(k) = 4 (sin^2(pi k_1/N) + sin^2(pi k_2/N)),
\qquad lambda_N(k) = N^2 Lambda_N(k).
```

Then

```tex
d_N(mu) = 2 pi sum_k (mu^2 + lambda_N(k))^{-1} - log N
```

converges along all integer `N` to

```tex
d(mu) = c_square + 2 pi/mu^2
 - mu^2/(2 pi) sum_{k in Z^2\setminus\{0}}
   1/(|k|^2 (mu^2 + 4 pi^2 |k|^2)),
```

where

```tex
h_square = 2 pi int_0^1 exp(-4t) I_0(2t)^2 dt
 + 2 pi int_1^infty (exp(-4t) I_0(2t)^2 - 1/(4 pi t)) dt,

c_square = h_square + 2 beta'(1)/pi - (1/2) log(4 pi^2).
```

The heat integral is convergent because
`exp(-4t) I_0(2t)^2 = 1/(4 pi t) + O(t^{-2})`.

## Proof

Choose centered representatives `Q_N`. Separating the zero mode gives the
exact identity

```tex
d_N(mu) = c_N_square + 2 pi/mu^2
 - 2 pi mu^2 sum_{k in Q_N\setminus\{0}}
   1/(lambda_N(k) (mu^2 + lambda_N(k))),

c_N_square = 2 pi sum_{k in Q_N\setminus\{0}} lambda_N(k)^{-1} - log N.
```

For centered coordinates, `lambda_N(k) >= 16 |k|^2`, while for every fixed
`k`, `lambda_N(k) -> 4 pi^2 |k|^2`. The mass-correction summands are bounded
by `C_mu |k|^{-4}`. Dominated convergence therefore gives the displayed
absolutely convergent mass series, without restricting the parity of `N`.

For the massless term, write

```tex
zeta_N(w) = sum_{k in Q_N\setminus\{0}} Lambda_N(k)^{-w},
\qquad
zeta_A(w) = sum_{k in Z^2\setminus\{0}} (4 pi^2 |k|^2)^{-w}.
```

The specialization `d=2`, `A=I`, `u=N`, `w=1` of Chinta--Jorgenson--
Karlsson, Theorem 7.3, equations (82)--(83), gives

```tex
N^{-2} zeta_N(1) - int_0^{N^2} exp(-4t) I_0(2t)^2 dt
 -> CT_{w=1}(zeta_A(w) - 1/(4 pi (w-1) Gamma(w))).
```

The heat asymptotic turns the left side into `c_N_square` after multiplying
by `2 pi` and subtracting `log N`; its finite part is `h_square`. The square
Epstein identity

```tex
sum_{k != 0} |k|^{-2w} = 4 zeta(w) beta(w)
```

implies

```tex
zeta_A(w) = (4 pi^2)^{-w} 4 zeta(w) beta(w).
```

Expanding at `w=1`, the Euler-constant term in the Laurent constant cancels
the constant term contributed by `1/Gamma(w)` in the pole subtraction. Thus
`c_N_square -> c_square` with the value stated above. Combining this with the
mass-mode decomposition proves the theorem.

The exact finite-mesh decomposition has also been checked numerically for
both parity classes; this check is supplementary and is not used in the proof.

## Scope

This result fixes the finite part of the periodic lattice site variance under
the stated Fourier and Laplacian conventions. It does not identify the BGH
critical derivative measure with the continuum derivative measure, prove a
common-coupling limit, identify `Z^P`, or establish an extremal point-process
limit.
