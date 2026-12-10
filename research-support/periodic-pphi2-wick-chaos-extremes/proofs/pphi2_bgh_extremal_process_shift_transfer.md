# Continuous-shift transfer for spatial extremal processes

> owner: PPHI2_PERIODIC_GIBBS_EXTREMAL_POINT_PROCESS; asof: 2026-12-10

## Theorem: joint shift transfer

Let `S` be a compact metric space and let `E=S x R`. Write `M_p(E)` for the locally finite point measures on `E` with the vague topology. Suppose `eta_N` are point measures on `E`, `u_N` are random continuous functions on `S`, and

```tex
(eta_N,u_N) => (eta,u) in M_p(E) x C(S),
```

where `C(S)` has its uniform norm topology. For `v in C(S)`, define

```tex
T_v(x,h)=(x,h+v(x)).
```

Then

```tex
(T_{u_N})_* eta_N => (T_u)_* eta
```

vaguely in `M_p(E)`.

### Proof

For `f in C_c(E)`, the map

```tex
G_f(eta,v)= integral_E f(x,h+v(x)) eta(dx,dh)
```

is continuous. To check this, let `(eta_n,v_n)->(eta,v)` vaguely times uniformly. The functions `v_n` are uniformly bounded. Hence all functions `f(x,h+v_n(x))` have support in one compact strip `S x [-R,R]`. Uniform continuity of `f` gives uniform convergence of these test functions to `f(x,h+v(x))` on that strip. Vague convergence controls the integral of the limiting test function, and local masses of `eta_n` on the strip are bounded along the convergent sequence (majorize the strip by a compactly supported continuous test function). Thus `G_f(eta_n,v_n)->G_f(eta,v)`. The continuous mapping theorem for a countable convergence-determining family in `C_c(E)` proves the assertion.

At finite mesh, if the lattice fields satisfy `phi_N(x)=G_N(x)+u_N(x)` at all lattice sites and both point measures use the same centering `m_N`, then the identity

```tex
sum_x delta_(x, phi_N(x)-m_N)
= (T_{u_N})_* sum_x delta_(x, G_N(x)-m_N)
```

is exact. No approximation of the heights or change of centering is involved.

## Cox intensity under the shift

Let `F` be a sigma-field containing a random locally finite measure `C` and a random continuous function `u`. Assume the conditional law of the unmarked limiting point process `eta` given `F` is Poisson with intensity

```tex
C(dx) exp(-beta h) dh,
```

where `beta>0`. Then, conditionally on `F` (and hence on `(C,u)`), the shifted process `(T_u)_*eta` is Poisson with intensity

```tex
exp(beta u(x)) C(dx) exp(-beta h) dh.
```

In particular, this hypothesis holds when `eta` is Cox directed by `C` and `u` is measurable with respect to the directing environment. It does not follow merely from the conditional Poisson law given `C` if `u` has additional randomness or is correlated with `eta` beyond `C`.

Indeed, for every nonnegative `f in C_c(E)`, the conditional Laplace functional given `F` is

```tex
exp(- integral_S C(dx) integral_R
       [1-exp(-f(x,h+u(x)))] exp(-beta h) dh).
```

The change of variables `y=h+u(x)` turns the inner density into
`exp(beta u(x)) exp(-beta y) dy`, which is exactly the claimed intensity. This computes the conditional Poisson intensity transformation; it does not establish the premise that a given lattice process has this conditional Poisson limit or that its shift is measurable with respect to the directing environment.

## Conditional identification of the BGH maximum shift

This proposition gives the maximum comparison used in the direct periodic proof below. Assume joint convergence of the centered maximum and the point process, with the limiting maximum given by the supremum of the cluster process.

Assume that a limiting decorated cluster process is, conditionally on its finite random directing measure `D`, Poisson with intensity

```tex
\bar c\,D(dx)\,e^{-\beta h}dh\,\nu(d\varphi),
```

where `beta>0`, `\bar c>0`, and each decoration is centered at its cluster maximum, so its largest relative height is zero. The maximum of the limiting field then has conditional distribution

```tex
P(M\le t\mid D)=\exp\left(-\frac{\bar c}{\beta}D(S)e^{-\beta t}\right).
```

This follows because the number of cluster leaders above height `t` is Poisson with mean
`\bar c D(S) integral_t^infinity exp(-beta h) dh = (\bar c/\beta)D(S)exp(-beta t)`.

On the other hand, the BGH maximum theorem writes its limit as

```tex
b+\frac{X+\log Z^{\mathcal P}}{\beta},
```

with `X` a standard Gumbel variable independent of `Z^P`. Its conditional distribution given `Z^P` is

```tex
P\left(b+\frac{X+\log Z^{\mathcal P}}{\beta}\le t\middle|Z^{\mathcal P}\right)
=\exp\left(-e^{\beta b}Z^{\mathcal P}e^{-\beta t}\right).
```

Therefore, if both limiting descriptions apply to the same centered maximum, uniqueness of the Laplace transform of the nonnegative mixing variable gives the distributional identity

```tex
\frac{\bar c}{\beta}D(S)\ \overset{d}=\ e^{\beta b}Z^{\mathcal P},
\qquad
Z^{\mathcal P}\ \overset{d}=\ \frac{\bar c}{\beta}e^{-\beta b}D(S).
```

The comparison identifies the law of the mixing variable. An almost-sure identification with a pre-existing realization of `Z^P` requires a separate identification on that coupling.

For the physical torus, if `D_L` is defined using physical area and the BGH theorem is written after mapping `x -> x/L` to the unit torus, then `D_L(T_L^2)=L^2 D_1(T_1^2)`. The unit-torus formula above consequently reads
`Z^P = (\bar c/(\beta L^2)) exp(-\beta b) D_L(T_L^2)` in distribution. The deterministic shift `b` and the limiting law depend on the rescaled interaction parameters; the factor `L^2` is solely the change in measure convention.

Write `D_\mu^{P,BGH}` for the actual interacting Eq. (1.16) weak-limit measure on the unit torus, realized on the coupling under discussion. Conditional on identifying the maximum mixing variable with this measure, the exact target formula is

```tex
P(M\le t\mid D_\mu^{P,BGH})
=\exp\!\left(-\frac{\rho_{BGH}}{\beta}D_\mu^{P,BGH}(\mathbb T^2)e^{-\beta t}\right),
\qquad
Z^{\mathcal P}\overset d=
\frac{\rho_{BGH}}{\beta}e^{-\beta b}D_\mu^{P,BGH}(\mathbb T^2).
```

BGH already supplies a sharper fixed-scale interface. Lemma 6.2, Eq. (6.3), assumes the limit law of `\widetilde\Phi_s=(\Phi_0^{GFF}-\Phi_s^{GFF})+\Phi_s^P` has the form

```tex
P(\widetilde M_s\le x)=E\!\left[\exp\{-\alpha^* Z_s e^{-\beta x}\}\right],
\qquad \beta=\sqrt{8\pi}.
```

Section 6.3, Eqs. (6.13)--(6.14), uses the finite-box random variables `Z_{s,K}` built from the coarse field `Z_{s,K}^{c,0}=\widetilde X_{s,K}^c+\Phi_s^P`. The order of limits in the cited maximum approximation is `K\to\infty` followed by `\delta\downarrow0` (with `\delta` entering the sampling density and the factor `m_\delta`). Lemma 6.2 then passes `s\downarrow0` and represents the actual maximum limit by a positive mixing variable. Comparing Laplace exponents with Theorem 1.3 gives `\alpha^* Z_{\rm lim}\overset d=e^{\beta b}Z^{\mathcal P}` under BGH's notation.

There is an exact conditional-averaging identity behind the finite-box sum. Write `\beta=\sqrt{8\pi}`, `a_K=2\log K/\sqrt{2\pi}`, and

```tex
q_K(z)=(a_K-z)\exp(-2\log K+\beta z).
```

In a box indexed by `i`, the rescaled sample `y_i=K u_i-i` has normalized density `\psi_\delta=\psi/m_\delta` on the trimmed unit box, where `m_\delta=\int_{(\delta,1-\delta)^2}\psi(y)\,dy`. Conditional on the coarse field `F_{s,K}(x)=Z_{s,K}^{c,0}(x)`, Eq. (6.14) therefore gives

```tex
E[Z_{s,K} | F_{s,K}]
= K^{-2} \sum_i \int_{(\delta,1-\delta)^2}
    \psi(y) q_K(F_{s,K}((i+y)/K))\,dy.
```

This is an exact identity: the prefactor `m_\delta` in (6.14) cancels the normalization `1/m_\delta` in the sampling density `\psi_\delta`. It identifies the conditional mean as a cellwise spatially sampled derivative-approximant integral weighted by the base profile `\psi`, but says nothing by itself about the sampling fluctuation. In particular, the signed critical derivative kernel need not have a usable second moment, so an ordinary conditional-variance/LLN argument cannot be silently assumed.

The conditional Laplace transform also has an exact product form. For `t>0`, independence of the sampled locations across boxes gives

```tex
E[exp(-t Z_{s,K}) | F_{s,K}]
= \prod_i \int_{(\delta,1-\delta)^2}
    \psi_\delta(y)\exp\!\left[-t m_\delta K^{-2}
       q_K(F_{s,K}((i+y)/K))\right]dy.
```

This is the natural starting point for identifying the limiting Laplace transform: a proof must show that the product is asymptotic to the exponential of the weighted derivative integral, controlling the triangular-array remainder and any negative values of `q_K` rather than presuming a variance bound.

A sufficient, but not yet verified, condition for this step is the following. Set `c_K=t m_\delta K^{-2}` and `q_i(y)=q_K(F_{s,K}((i+y)/K))`. If

```tex
\sum_i c_K^2 \int_{(\delta,1-\delta)^2}
    \psi_\delta(y) q_i(y)^2 e^{c_K|q_i(y)|}\,dy
\longrightarrow 0
```

in probability, then the conditional product is

```tex
\exp\!\left[-t K^{-2}\sum_i\int_{(\delta,1-\delta)^2}
    \psi(y)q_i(y)\,dy+o_P(1)\right].
```

Indeed, `|e^{-x}-1+x| <= x^2 e^{|x|}/2` bounds the sum of the one-box Taylor remainders; the same condition forces the sum of squared first-order terms to vanish, so `log(1+r)=r+O(r^2)` may be summed. This reduces the fixed-scale mass identification to a concrete pair of tasks: prove this truncation/tail condition (or a substitute not using second moments), and prove convergence of the weighted spatial integral to the chosen derivative measure mass with its exact finite-part factor.

The alternative scalar route requires convergence of the weighted coarse-field derivative integrals at fixed `s`, including normalization, followed by the limit `s\downarrow0`. The section on critical truncation below removes the sampling error at fixed trim. The direct periodic proof obtains the mass comparison from the actual lattice point process.

### A sharper triangular-array reduction

The preceding quadratic-exponential condition is valid but unnecessarily asks for a direct second-moment estimate. Define the actual per-box exponent

```tex
x_{i,K}(y)=t m_\delta K^{-4}
  (a_K-F_{s,K}((i+y)/K))e^{\beta F_{s,K}((i+y)/K)},
```

and let `\eta_K=sup_{i,y}|x_{i,K}(y)|` and
`V_K=\sum_i\int |x_{i,K}(y)|\psi_\delta(y)dy`. These are random quantities depending on the coarse field. The elementary pointwise inequality

```tex
\sum_i\int x_{i,K}^2e^{|x_{i,K}|}\psi_\delta
  \le \eta_K e^{\eta_K}V_K
```

shows that the product-to-exponential step follows from the weaker pair
`\eta_K\to0` and `\eta_K V_K\to0` in probability. Indeed, if
`A_{i,K}=\int x_{i,K}\psi_\delta`, then
`|A_{i,K}|\le\eta_K`, `\sum_i|A_{i,K}|\le V_K`, and hence
`\sum_i A_{i,K}^2\le\eta_KV_K`. Taylor's inequality controls each box factor by its `x^2 e^{|x|}` integral; the logarithm expansion then gives

```tex
\prod_i\int e^{-x_{i,K}(y)}\psi_\delta(y)dy
  =\exp\left(-\sum_i A_{i,K}+o_P(1)\right).
```

This is a deterministic triangular-array lemma once the two displayed probabilistic limits are supplied. It avoids requiring the sum of second moments itself to be estimated by an expectation.

#### Deterministic product lemma

The exact statement used here is the following. For each `K`, let `I_K` be finite,
let `mu_{i,K}` be probability measures, and let `x_{i,K}` be real measurable
functions. Put

```tex
A_{i,K}=\int x_{i,K}\,d\mu_{i,K},\qquad
\eta_K=\max_{i\in I_K}\|x_{i,K}\|_\infty,
\qquad V_K=\sum_{i\in I_K}\int |x_{i,K}|\,d\mu_{i,K}.
```

If `eta_K -> 0` and `eta_K V_K -> 0`, then

```tex
\log\prod_{i\in I_K}\int e^{-x_{i,K}}d\mu_{i,K}
  =-\sum_{i\in I_K}A_{i,K}+o(1).
```

For completeness, Taylor's inequality gives
`|e^{-x}-1+x| <= (1/2)e^{|x|}x^2`, hence the sum of the remainders is at
most `(1/2)e^{eta_K} eta_K V_K`. Also `|A_{i,K}| <= eta_K` and
`sum_i |A_{i,K}| <= V_K`; for sufficiently large `K`, the logarithm expansion
around `1` therefore has total quadratic error bounded by a constant times
`eta_K V_K`. This proves the assertion without any independence assumption
inside a box; independence is used only to multiply the box factors.

The lemma also pinpoints the missing estimate. A bound on the realized values
`x_{i,K}(u_i^delta)` at sampled maximizer locations does not imply the required
bound on `eta_K`, because a set of exceptional locations can have small sampling
probability but arbitrarily large conditional integrand. The BGH/BH estimate at
the sampled maximizers is consequently evidence for the realized-sum route, not
for the conditional product route. To close the latter one needs either a
uniform-in-location bound, or a bad-set estimate that directly makes
`sum_i int_{bad_i} exp(|x_{i,K}|)dmu_{i,K}` negligible.

### The critical second-moment obstruction

There is also a precise reason not to replace this missing estimate by an
untruncated conditional variance argument. In the critical normalization, put

```tex
W_K(X)=K^{-4}(a_K-X)e^{\beta X},\qquad
X\sim N(0,\sigma_K^2),
```

and retain the leading relations
`\sigma_K^2=a_K/\beta` and `\beta a_K=4\log K`. The Gaussian tilt
`Y=X-2\beta\sigma_K^2` gives

```tex
E[W_K(X)^2]
 =K^{-8}e^{2\beta^2\sigma_K^2}
   E[(a_K-Y-2\beta\sigma_K^2)^2]
 =a_K^2+\sigma_K^2.
```

Thus the raw second moment is of order `(\log K)^2`, rather than tending to
zero. This does not disprove convergence in probability: the contribution is
dominated by rare values near the exponentially tilted level, so an `L^2`
law-of-large-numbers proof is simply the wrong interface. It does show that
the conditional product cannot be justified by silently invoking a uniform
second-moment estimate. The relevant replacement is a high-field truncation,
followed by a discarded-tail estimate, or a direct Laplace-functional
comparison.

This obstruction is consistent with the route used in the critical Gaussian
analysis: BGH Section 6.3 and the underlying Bauerschmidt--Hofstetter
Bernoulli/product estimates (Eqs. (4.139)--(4.145)) organize the rare high
values before taking the product limit. Those estimates are a methodological
precedent, not yet a proof of the actual periodic `P(phi)_2` derivative-mass
identification. The latter still requires matching the truncation to the
interacting coarse field and its exact finite-part normalization.

### A usable high-field truncation criterion

The missing conditional-product estimate can be isolated without assuming an
`L^2` bound. For a deterministic level `r_K>1/beta`, let

```tex
\mathcal B_{i,K}(r_K)
 :=\{y:F_{s,K}((i+y)/K)>a_K-r_K\}
```

and write `x^g_{i,K}=x_{i,K}1_{\mathcal B_{i,K}(r_K)^c}` for the good-field
part. On the complement of `\mathcal B_{i,K}(r_K)`, the function
`z mapsto (a_K-z)e^{beta z}` is increasing in `z` and hence

```tex
\|x^g_{i,K}\|_\infty
 \le \varepsilon_K:=t m_\delta r_K e^{-\beta r_K}.
```

Define the good absolute mass and the bad exponential mass by

```tex
V_K^g:=\sum_i\int |x^g_{i,K}|\,d\mu_{i,K},
\qquad
B_K:=\sum_i\int_{\mathcal B_{i,K}(r_K)}
          |x_{i,K}|e^{|x_{i,K}|}\,d\mu_{i,K}.
```

Then the following is a sufficient triangular-array criterion:

```tex
r_K\to\infty,\qquad
\varepsilon_K\to0,\qquad
\varepsilon_KV_K^g\to0,\qquad
B_K\to0
```

in probability imply

```tex
\log\prod_i\int e^{-x_{i,K}}d\mu_{i,K}
 =-\sum_i\int x^g_{i,K}d\mu_{i,K}+o_P(1).
```

Indeed, the deterministic product lemma applies to the good parts. Replacing
`e^{-x_{i,K}}` by `e^{-x^g_{i,K}}` changes the `i`-th factor by at most
`\int_{\mathcal B_{i,K}}|x_{i,K}|e^{|x_{i,K}|}d\mu_{i,K}`. Since every good
factor is `1+O(\varepsilon_K)` and the sum of good absolute masses is
`V_K^g`, the logarithmic replacement error is bounded by a constant times
`B_K` on the event where `\varepsilon_K` and `B_K` are small. This proves the
criterion. It also shows exactly what remains to be established: a weighted
high-field tail estimate for the conditional location law, not a raw second
moment.

The bound `B_K\to0` also permits replacement by the full conditional mean,
since `|x| <= |x|e^{|x|}`. The resulting
statement is the desired product-to-exponential reduction, with the rare
high-field set removed before the limit. For `r_K=c\log\log K`, the displayed
bound gives
`\varepsilon_KV_K^g\lesssim (\log\log K)(\log K)^{1/2-\beta c}`
under the earlier `V_K^g=O_P(\sqrt{\log K})` estimate; hence any
`\beta c>1/2` is sufficient for this part. The independent task is precisely
to prove `B_K\to0` with the BGH/BH high-field coupling.

There is a useful quantitative diagnostic for `V_K`. Suppose, conditionally on the smooth coarse component `U_{s,K}`, the remaining field at a sampled point is Gaussian `X_K` with variance
`\sigma_K^2=(2\pi)^{-1}\log K+O(1)`, uniformly over the trimmed boxes; suppose also that `\|U_{s,K}\|_\infty\le R` and the variance remainder is uniform. Exponential tilting gives the exact identity

```tex
E[|a_K-U-X_K|e^{\beta X_K}]
 =e^{\beta^2\sigma_K^2/2}
   E[|a_K-U-\beta\sigma_K^2-Y_K|],
```

where `Y_K` is centered Gaussian with variance `\sigma_K^2`. Since
`a_K=\beta(2\pi)^{-1}\log K` and
`e^{\beta^2\sigma_K^2/2}=O(K^2)`, this yields
`E[V_K\mid U_{s,K}] = O_R(\sqrt{\log K})` under those hypotheses. The derivation controls the total absolute sampled mass, but not `\eta_K`.

For the latter, a sufficient field-level estimate is
`\sup_x F_{s,K}(x)\le a_K-r_K` with probability tending to one, for some `r_K\to\infty`. On this event, once `r_K>1/\beta`, monotonicity of `(a_K-z)e^{\beta z}` for `z\le a_K-r_K` gives
`\eta_K\le t m_\delta r_K e^{-\beta r_K}`, because
`e^{\beta a_K}=K^4`. If, for example, the stronger centered-max estimate
`r_K\ge c\log\log K` holds with `\beta c>1/2`, then this bound combined with `V_K=O_P(\sqrt{\log K})` implies `\eta_KV_K\to0`. The latter stochastic bound follows from the preceding first-moment estimate only if `\|U_{s,K}\|_\infty` is tight uniformly in `K`; that tightness is also an explicit hypothesis, not a conclusion of this calculation.

The uniform tightness of the smooth component `U_{s,K}=\Phi_s^P` is supplied by BGH Lemma 6.3 (their uniform `C^\gamma` moment estimate, Eq. (6.11)); it should not be counted as an open input. BGH also records that `\widetilde X_{s,K}^c` has the same covariance estimates as in Bauerschmidt--Hofstetter, Lemma 4.4; in particular the diagonal is at most `O_{s,m,\delta}(\log K)` and the within-box increment variance is `O((K|x-y|)^2)`. These estimates give continuity and crude concentration, but by themselves do not provide the sharp `-(3/4)/\sqrt{2\pi}\,\log\log K` correction needed to make `\eta_KV_K` vanish by the displayed supremum argument.

There is a sharper estimate at the **sampled maximizer locations** in Bauerschmidt--Hofstetter, Proposition 4.9, Eq. (4.78). If `z_i` maximizes the Dirichlet fine field `X_K^f` in box `i`, their result states, in the ordered limits `\\varepsilon\\downarrow0` then `K\\to\\infty`,

```tex
\\max_i X^c_{s,K}(z_i)
  \\le \\frac{2}{\\sqrt{2\\pi}}\\log K
       -\\gamma\\log\\log K-g(K)
```

with probability tending to one; the proof says `g(K)=a\\log\\log K` for some `a>0` suffices. BGH Eq. (6.14) uses `u_i^\\delta` with the limiting law of exactly these `z_i`, and BGH Lemma 6.3 gives a uniformly tight supremum for the added smooth field `\\Phi_s^P`. Consequently the **realized sampled exponents** obey, on events of probability tending to one,

```tex
\\max_i |x_{i,K}(u_i^\\delta)|
  \\lesssim (\\log\\log K)(\\log K)^{-\\beta(\\gamma+a)}
```

provided the positive gap coefficients in the quoted maximum estimate are retained and the smooth-field supremum is bounded. Thus the sampled-point maximum input is available from the cited argument. It is not the same as the earlier `\\eta_K=\\sup_{i,y}|x_{i,K}(y)|`: Eq. (4.78) controls values at `z_i` (hence at the law of `u_i^\\delta`), not every point `y` in every box. It cannot be inserted into a bound for the conditional location integrals without an additional tail or uniform-integrability argument.

The sampled bound controls realized values. The next argument estimates the full trimmed squares at the critical level and then controls the sampling variance there.

### Sampling at the critical truncation level

Fix `s>0` and a sufficiently small `delta>0`. After the fine-mesh limit,
write the BGH (6.13)--(6.14) continuum coarse field as `F=X+U`, where
`X=tilde X^c_{s,K}` and `U=Phi_s^P` are independent by (6.10). The
independent locations `Y_i` in rescaled box coordinates have law
`mu_delta(dy)=psi_delta(y)dy` and are independent of `(X,U)`. Set

```tex
W_K(z)=K^{-4}(a_K-z)e^{\beta z},\qquad
S_K=m_\delta\sum_i W_K(F((i+Y_i)/K)),\qquad
\bar S_K=m_\delta\sum_i\int W_K(F((i+y)/K))\,d\mu_\delta(y).
```

Then `S_K-bar S_K -> 0` in probability as `K->infinity` for each fixed
`s,delta`. In particular, this settles the sampling-to-integral step for
the BGH surrogate.

**Diagonal variance.** Put `v=(2*pi)^{-1}`, `ell=log K` and
`M=sqrt(m^2+1/s)`. The covariance of `X` within one box is the difference
between the periodic and box Dirichlet Green kernels at mass `M` by BGH
(6.8)--(6.10) and BH (4.21), (4.33), (4.37). Define the diagonal regular
part by subtracting `v log(1/|x-x'|)` from a Green kernel. Scaling a box to
the unit square gives mass `M/K` and subtracts `v log K` from its regular
part in physical coordinates. On the trimmed unit square the massless
regular part is bounded by comparison to interior disks of fixed radius
and an enclosing disk. The mass correction is uniformly `O(M^2/K^2)` by
the resolvent identity and positivity: on the diagonal its absolute value
is at most `(M/K)^2 integral G_0(y,z)^2 dz`, uniformly bounded after division
by `(M/K)^2` by the enclosing disk Green function and local integrability
of the squared logarithm. Thus `Var(X)=v ell+O_{s,delta}(1)` uniformly.

**Crossing probability.** In each box regress `X_y=b_y Z+Q_y`, with the
center value `Z` as anchor. BH Lemma 4.4, (4.35)--(4.36), in rescaled
coordinates gives `|b_y-1|<=C/ell`. Gaussian orthogonal projection gives
independence of `Q` and `Z` and `E[(Q_y-Q_{y'})^2]<=C|y-y'|^2`. Thus
`H=sup_y |Q_y|` has a uniform sub-Gaussian tail. Indeed, join successive
dyadic nets of the trimmed square to their parents, starting at the anchor.
At level `n` there are `O(4^n)` links with standard deviation bounded by
`C 2^{-n}`. Thresholds proportional to `u(n+1)2^{-n}` sum to `O(u)`, and
the union bound gives `P(H>u)<=C' exp(-c u^2)` for `u>=1`, using the
continuous version furnished by the same increment bound.

On `||U||_infinity<=R`, a crossing requires `sup_y X_y>a_K-R`. On
`H<=a_K/4` and for large `K`, all `b_y` are positive. A crossing forces
`Z>(a_K-R-H)/(1+C/ell)`. This threshold is at least `a_K/2` and at least
`a_K-C_R(1+H)`. Since `a_K=beta*v*ell` and `beta^2*v=4`, the Gaussian tail
exponent is at least `2 ell-C_R'(1+H)`. Mills' bound conditional on `H`
keeps the prefactor `O(ell^{-1/2})`. The exponential moments of `H` and
the bound on `P(H>a_K/4)` yield

```tex
P(\text{some trimmed box crosses }a_K,\ \|U\|_\infty\le R)
 \le K^2\bigl(C_R K^{-2}\ell^{-1/2}+C e^{-c\ell^2}\bigr).
```

The bound tends to zero for fixed `R`, and BGH Lemma 6.3 gives tightness of
`||U||_infinity`. The union bound requires no inter-box independence.

**Truncated sampling variance.** Use `W_K^+(z)=W_K(z)1_{z<=a_K}` in both
statistics. Conditionally on `U` with `||U||_infinity<=R`, the density of
`F` at `a_K-w`, `w>=0`, is bounded by
`C_R K^{-2} ell^{-1/2} e^{(3 beta/2)w}` for large `K`. The exponent in the
Gaussian density expanded at `a_K-U` has constant term `-2 ell+O_R(1)`,
linear coefficient `(a_K-U)/Var(X)<=3 beta/2`, and nonpositive quadratic
term. Since `W_K^+(a_K-w)=w e^{-beta w}`, we obtain

```tex
E[(W_K^+(F))^2\mid U]
 \le C_R K^{-2}\ell^{-1/2}\int_0^\infty w^2e^{-\beta w/2}\,dw.
```

Conditionally on `(X,U)`, the location samples are independent. The
conditional variance of `S_K^+` is bounded by the sum of the truncated
second moments with factor `m_delta^2`. Integrating over
`||U||_infinity<=R` gives `E[|S_K^+-bar S_K^+|^2; ||U||_infinity<=R] <=
C_{R,s,delta} ell^{-1/2}`. Let `K` tend to infinity and then `R` to infinity.
The crossing bound gives equality of the original and truncated statistics
with probability tending to one. For fixed `t>=0`, the conditional
Laplace product and `exp(-t bar S_K)` differ by `o_P(1)` as well. On the
no-crossing event this follows by the `t`-Lipschitz bound for the exponential
on nonnegative arguments and conditional Cauchy--Schwarz.

Consequently (6.14) can be replaced by the spatial integral with profile
`psi(y)` in the BGH ordered limits. Here the estimates are for each fixed
`delta` and do not give any simultaneous shrinking-trim claim.

### Exact finite part of the remaining spatial integral

Write `R_M` for the periodic diagonal regular part and `R^square_b(y)` for
the diagonal regular part in the unit square at mass `b`. The same scaling
calculation gives the exact identity

```tex
\sigma_K^2(x)=v\log K+R_M-R^\square_{M/K}(y),\qquad y=Kx-i.
```

For `D_K^W=(\beta\sigma_K^2-X)e^{\beta X-\beta^2\sigma_K^2/2}dx` and
`A_K^W=e^{\beta X-\beta^2\sigma_K^2/2}dx`, the integral is exactly

```tex
\bar S_K=\int_{\mathrm{trim}}\psi(y)e^{\beta U(x)}
 e^{\frac{\beta^2}{2}(R_M-R^\square_{M/K}(y))}
 \left[D_K^W(dx)-\bigl(U(x)+\beta(R_M-R^\square_{M/K}(y))\bigr)A_K^W(dx)\right].
```

The Jacobian is `K^-2`, and the remaining `K^-2` in the original statistic
cancels the exponential of the leading Wick variance. In particular the
limiting microscopic weight on the trimmed square is proportional to
`psi(y)/r_square(y)^2`: the massless identity
`R^square_0(y)=v log r_square(y)` gives the power two since
`beta^2 v/2=2`. The uniform diagonal mass correction gives uniform
convergence of this weight on the trim. Identifying the large-`K` spatial
limit still requires a weighted critical-chaos theorem for this coarse
approximation and the leading tail-profile constant. Ordinary weak measure
convergence tests fixed continuous functions and cannot justify inserting
this `K`-dependent weight.

## Relative decorations

For a decorated cluster whose heights are recorded relative to its leader, a common shift at the cluster location leaves every relative height unchanged. If instead the finite-mesh correction is evaluated separately at each site, the same conclusion follows when the correction interpolants have tight `C^gamma` norms for some `gamma>0` and the cluster diameters tend to zero in probability: the within-cluster shift oscillation is at most `[u_N]_(C^gamma) diam(cluster)^gamma`. This is a sufficient condition, not a consequence of one-point maximum convergence.

## Application to the periodic massive P(phi)_2 problem

For the unit-torus BGH normalization, the height slope is `beta=sqrt(8 pi)` when heights are measured in the `P(phi)_2` field `Phi`. On a physical torus of side `L`, use locations `x/L` and mass parameter `mu=mL`; the candidate centering remains

```tex
m_N=(2 log N-(3/4) log log N)/sqrt(2 pi),
```

subject to the independent covariance normalization check already specified in the frontier card. A continuous correction `u_N` then changes a Gaussian Cox intensity `C(dx)` into `exp(sqrt(8 pi)u(x))C(dx)`, with the same height coordinate and unchanged relative decorations under the preceding cluster-diameter condition.

This reduction does not yet prove the actual periodic Gibbs extremal-process limit. The direct full-scale joint convergence above can be replaced by the following two-stage route, which uses the independence built into BGH's multiscale coupling.

## BGH two-scale reduction

Use BGH's notation at lattice spacing `epsilon` and fixed scale `t`: their multiscale decomposition (Theorem 1.1, in particular the decomposition preceding Eq. (1.12)) is

```tex
\Phi_0^{P,\epsilon}
=\Phi_t^{P,\epsilon}+G_{\epsilon,t}+R_{\epsilon,t},
\qquad
G_{\epsilon,t}:=\Phi_0^{GFF,\epsilon}-\Phi_t^{GFF,\epsilon},
\qquad
R_{\epsilon,t}:=\Phi_0^{\Delta,\epsilon}-\Phi_t^{\Delta,\epsilon}.
```

For each fixed `epsilon,t`, `G_{epsilon,t}` is independent of the coarse interacting field `U_{epsilon,t}:=Phi_t^{P,epsilon}`. BGH Eq. (1.12) states, for `alpha in [0,2)` and the paper's sufficiently large `L`,

```tex
\sup_{\epsilon}\mathbb E\|R_{\epsilon,t}\|_{H^\alpha}^{2/L}\longrightarrow0
\quad(t\downarrow0).
```

Choose `1<alpha<2` and `0<gamma<alpha-1`. Using the discrete Sobolev interpolation in BGH and the two-dimensional embedding gives a mesh-uniform constant `C` such that `||R||_{C^gamma} <= C ||R||_{H^alpha}`. Markov's inequality then gives, for every `delta>0`,

```tex
\lim_{t\downarrow0}\sup_\epsilon
\mathbb P(\|R_{\epsilon,t}\|_{C^gamma}>\delta)=0.
```

Indeed the probability is bounded by `C^{2/L} delta^{-2/L} sup_epsilon E||R_{epsilon,t}||_{H^alpha}^{2/L}`, which tends to zero as `t->0`. This is the needed uniform smallness of the residual height perturbation. It does not require the full correction `Phi_0^Delta,epsilon` to converge jointly with the extremal process.

The proof can therefore be organized as follows. First fix `t>0` and prove joint convergence of the high-frequency Gaussian all-site point measure
`eta_{epsilon,t}:=sum_x delta_(x,G_{epsilon,t}(x)-m_N)` and the coarse field `U_{epsilon,t}` in
`M_p(T^2 x R) x C(T^2)`. Independence at finite mesh then identifies the joint limit from the two marginal limits. Apply the continuous-shift theorem above to obtain the limit of `T_{U_{epsilon,t}} eta_{epsilon,t}`. Next remove `R_{epsilon,t}` by sending `epsilon->0` first and `t->0` second. For each `f in C_c(T^2 x R)`, the error is controlled by its modulus of continuity times the number of Gaussian points in a slightly enlarged compact height strip; tightness of those strip counts is required. This produces the unmarked all-site process if that strip-count estimate holds uniformly in the two-stage limit.

Keep the original-field centering `m_N` throughout. The fixed-scale field `G_{epsilon,t}` has massive Gaussian covariance with effective mass `M_t=sqrt(mu^2+t^{-1})` in BGH's heat-time convention. The finite-part difference changes the limiting intensity coefficient, not the logarithmic and log-log centering. If another theorem centers `G_{epsilon,t}` by `m_N+a_t`, conversion back to `m_N` adds `a_t` to the reported heights and multiplies its intensity by `exp(beta a_t)`.

The periodic variance finite-part identity gives an exact bridge. At mesh `epsilon=1/N`, define `d_N(v)=2 pi Var(Phi_{N,v}(x))-log N` for the unit-torus massive Gaussian field of mass `v`. The independent Gaussian components satisfy

```tex
2\pi\,Var(\Phi_t^{GFF,\epsilon}(x))
=d_N(\mu)-d_N(M_t),
\qquad
Var(\Phi_t^{GFF,\epsilon}(x))\longrightarrow
\frac{d(\mu)-d(M_t)}{2\pi}.
```

Write `D_v^W` for the Wick-normalized Gaussian derivative measure at mass `v`. Its signed shift rule gives

```tex
D_\mu^W=e^{\beta U_t^G-\beta^2V_t/2}D_{M_t}^W,
\qquad V_t=\frac{d(\mu)-d(M_t)}{2\pi}.
```

The Gaussian calibration in `proofs/pphi2_bgh_gaussian_derivative_calibration.md` gives the Gaussian BGH Eq. (1.16) normalization `D_v^{G,BGH}=e^{2d(v)}D_v^W/\sqrt{2\pi}`. Since `\beta^2V_t/2=2[d(\mu)-d(M_t)]`, the finite-part factors cancel:

```tex
D_\mu^{G,BGH}=e^{\beta U_t^G}D_{M_t}^{G,BGH}.
```

Thus the extremal Cox intensity shifts with the Gaussian BGH derivative measure without an additional `t`-dependent factor. Its remaining coefficient is fixed by BGL's Gaussian theorem. BGL Theorem 2.3 has leader intensity `\bar c Z^D(dx)e^{-\alpha h_q}dh_q`, where `\alpha=2/\sqrt g`; under the BGH height `\Phi=q/2` this is `2\bar c Z^D(dx)e^{-\beta h}dh`, with `\beta=2\alpha=\sqrt{8\pi}`. BGL Eq. (2.6) gives `Z^D=2r_D^2D_D`. The Gaussian calibration gives `D^{G,BGH}=e^{2(c_0/g+\log r_D)}D_D/\sqrt{2\pi}`. Hence the Cox coefficient relative to the Gaussian BGH measure is

```tex
\rho_{BGH}=\frac{2\bar c Z^D}{D^{BGH}}
=4\bar c\sqrt{2\pi}\,e^{-2c_0/g}
=\frac{4\bar c}{g c_*},
\qquad c_*:=\frac{e^{2c_0/g}}{2\sqrt g},\quad g=2/\pi.
```

Here `\bar c` is BGL's local-cluster constant. This identifies the normalization relative to BGH Eq. (1.16); it does not establish `\rho_{BGH}=1`. Replacing this coefficient by one is an additional theorem-level claim, not a convention. If a different centering `m_N+a` is used, the coefficient in that height coordinate becomes `e^{-\beta a}\rho_{BGH}`.

The BGH derivative measures must be tracked in the same two-stage limit: at fixed `t`, identify the Gaussian critical measure shifted by the coarse interacting field `U_{epsilon,t}`; then prove convergence of these shifted measures, with their exact deterministic factor, to the actual interacting Eq. (1.16) limit `D_\mu^{P,BGH}` as `t->0`. Only after this directing-measure limit and the conditional Poisson/decoration theorem are proved may the Cox intensity be asserted. Decorations additionally require convergence of the local cluster marks and control of cluster diameters; the `C^gamma` residual estimate alone does not supply either result.

The remaining mathematical inputs are therefore explicit: (i) assemble the fixed-`t` Gaussian torus process from BGL's decorated Dirichlet-box limits using BGH's independent box decomposition, with the exact centering and boundary-strip errors; (ii) control the compact-height strip counts needed to remove `R_{epsilon,t}`; and (iii) pass the shifted directing measures and decorations through `K->infinity` and then `t->0`. BGH already supplies the fixed-`t` independent decomposition, while BGL supplies the local decorated process in each Dirichlet box. This makes a box-to-torus proof a concrete route, but the assembly estimates are not consequences of either theorem alone. Until those inputs are proved, the two-scale argument is a reduction, not a proof of the actual periodic Gibbs extremal-process limit.

### Audit of the two-scale inputs

The BGH estimate needed for the residual is explicit in Theorem 1.1, Eq. (1.12): for `0<=alpha<2` and its polynomial-degree exponent `ell_BGH`,

```tex
sup_{epsilon>0} E[||Phi^{Delta,epsilon}_t-Phi^{Delta,epsilon}_0||_{H^alpha}^{2/ell_BGH}]
  -> 0  (t downarrow 0).
```

Take `1<alpha<2` and `0<gamma<alpha-1`. BGH defines the discrete Sobolev norm in Eq. (2.5) using the continuum Fourier weight `(1+|k|^2)^alpha` on the Nyquist set `Omega_epsilon^*`. The mesh-uniform embedding can be checked directly by Cauchy--Schwarz:

```tex
||f||_infinity <= (sum_{k in Omega_epsilon^*}(1+|k|^2)^{-alpha})^{1/2} ||f||_{H^alpha},
|f(x)-f(y)| <= |x-y|^gamma
   (sum_{k in Omega_epsilon^*}|k|^{2 gamma}(1+|k|^2)^{-alpha})^{1/2} ||f||_{H^alpha}.
```

Each sum is bounded by its full-lattice counterpart, independently of `epsilon` and of the parity class. The first is finite for `alpha>1`, and the second for `alpha-gamma>1`. This proves `||f||_{C^gamma} <= C_{alpha,gamma}||f||_{H^alpha}` uniformly over meshes and parity. In particular, it supplies the required `L^infinity` height bound. Hence, with `R_{epsilon,t}=Phi^{Delta,epsilon}_0-Phi^{Delta,epsilon}_t`,

```tex
sup_{epsilon>0} P(||R_{epsilon,t}||_{C^gamma}>delta)
 <= C_{alpha,gamma}^{2/ell_BGH} delta^{-2/ell_BGH}
    sup_{epsilon>0} E[||R_{epsilon,t}||_{H^alpha}^{2/ell_BGH}]
 -> 0.
```

This verifies that the BGH remainder is a uniformly small realized height perturbation in the iterated limit `epsilon->0` then `t->0`. It does not assert a deterministic bound, a rate in `t`, or a covariance estimate for the remainder. The estimate is enough to compare compactly supported point-process test integrals only after controlling the number of atoms in a slightly enlarged compact height strip. For a test `f` with compact height support, on `||R||_infinity<=delta` the comparison is bounded by `omega_f(delta)` times that strip count. The uniform two-stage tightness of these strip counts must therefore be proved or imported; one-point maximum tightness alone is not enough.

The independence statement in BGH Theorem 1.1 (after Eqs. (1.8)--(1.12)) is exactly the one required at fixed `t`: `G_{epsilon,t}=Phi^{GFF,epsilon}_0-Phi^{GFF,epsilon}_t` is independent of `U_{epsilon,t}=Phi^{P,epsilon}_t`. Its covariance is Eq. (6.8),

```tex
Cov(G_{epsilon,t})=(-Delta_epsilon+mu^2+t^{-1})^{-1},
```

so the effective mass is `M_t=sqrt(mu^2+t^{-1})`. BGH Corollary 1.2 and Lemma 6.3, Eq. (6.11), give the continuum fixed-`t` coarse field and its positive Holder regularity/tightness. Thus the abstract fixed-`t` continuous-shift step is justified once the corresponding periodic Gaussian point-process limit is available: independence gives joint convergence, and the continuous mapping theorem applies. It does not create that Gaussian point-process theorem.

There are two separate endpoints that must not be conflated:

1. BGL Theorem 2.3 and Corollary 2.5 give the near-extremal/cluster inputs for their stated planar Dirichlet DGFF discretizations. BGH Eq. (6.10) independently decomposes the fixed-`t` Gaussian field into Dirichlet DGFFs on `K^2` boxes and an independent coarse correction. Together these results suggest a specific localization proof of the periodic massive Gaussian decorated process: apply BGL in boxes, add the coarse field, and control the box boundaries and the global centering. The height conversion is exact: BGL's height is `h_q=2h_Phi`, so `beta=2alpha=sqrt(8pi)` and `e^{-alpha h_q}dh_q=2e^{-beta h_Phi}dh_Phi`; adding the coarse field `U_{t,K}` multiplies the conditional Cox density by `e^{beta U_{t,K}(x)}`. What remains is substantive: remove all boundary strips in compact height windows, match each box's centering and conformal-radius factor to the torus convention, prove convergence of the summed directing measures as `K->infinity`, and control decorations uniformly. BGH Propositions 6.4--6.5 control the maximum and its location, but do not alone provide these all-site compact-window estimates. Hofstetter's thesis Theorem 1.2.3 supplies a periodic massive local-maxima result, not this decorated all-site assembly.
2. The BGH small-residual estimate is about `Phi^{Delta}_0-Phi^{Delta}_t`, whereas the derivative measure in Eq. (1.16) is a renormalized observable of `Phi^P_0`. Smallness of a realized field difference does not, by itself, control the deterministic Wick variance subtraction or covariance cross-terms in a derivative-measure approximation. Therefore the limit `e^{beta U_t}D_{M_t}^{G,BGH} -> D_mu^{P,BGH}` must be proved from BGH's actual derivative-measure construction or by a separate covariance/Wick comparison; it does not follow from Eq. (1.12).

Consequently the checked chain is: fixed-`t` BGH independence + coarse-field Holder tightness + the point-process shift map; then a uniformly small residual perturbation. The Gaussian bridge is now localized to a concrete BGL-in-boxes/BGH-coarse-field assembly, but its boundary-strip, exact-centering, summed-measure, and decoration estimates remain open, as does convergence of the shifted interacting directing measures as `t->0`. This is a sharper proof map, not yet a theorem for the Gibbs field.

## Fixed partitions and change of measure

For a translation-invariant periodic lattice field, tightness of the total
number of high sites suffices to discard boundary strips of a fixed spatial
partition. Write `A_N` for the set of sites of centered height at least `u`,
and `B_N` for a deterministic set of lattice sites. For an independent
uniform lattice translation `J`, stationarity and the union bound give

```tex
P(A_N \cap B_N\ne\varnothing)
 =P(A_N \cap(B_N+J)\ne\varnothing)
 \le P(|A_N|>M)+M|B_N|/N^2.
```

Indeed, conditional on `A_N`, each site belongs to `B_N+J` with probability
`|B_N|/N^2`. This proof needs tightness of counts and permits infinite
limiting expectations. For a fixed grid of lines and strip width `delta`,
the lattice proportion is `O(delta+1/N)`, including when `N` is not divisible
by the number of cells per side. First take the mesh limit, then shrink the
strip, then send the count threshold `M` to infinity. A finite cover by
compact interiors of overlapping square charts suffices to obtain the input
count tightness from local count tightness. One can use the topology on
`T^2 x (R union {+infinity})` for local convergence and count control above
`u`. Tightness for compact height intervals alone would only give the strip
conclusion on those intervals.

There is a direct Gibbs transfer once the periodic Gaussian all-site process
is known jointly with its Fourier field. Let `(G_N,eta_N)` converge jointly
to `(G,eta)` under the reference Gaussian law, with `G_N,G` on the prescribed
Fourier coupling in an `H^{-s}` carrier. Let `w_N,w(G)` be the normalized
Gibbs densities with `||w_N-w(G)||_1 -> 0` on that coupling. For any bounded
continuous function `F` of the pair, approximate `w(G)` in `L^1` by `f(G)`
with `f` bounded continuous on the carrier. Then

```tex
|E[w_N F(G_N,eta_N)]-E[f(G_N)F(G_N,eta_N)]|
 \le ||F||_infinity (||w_N-w(G)||_1+||w(G)-f(G)||_1
                               +E|f(G)-f(G_N)|).
```

The last term tends to zero by convergence in probability of `G_N` on the
Fourier coupling. Joint weak convergence gives the limit of the expression
weighted by `f(G_N)`, and the `L^1` approximation error can then be sent to
zero. Since `w(G)` is measurable with respect to `G`, the conditional law of
`eta` given `G` is preserved under the change of measure. In particular a
Gaussian cluster Poisson kernel conditional on `G` would carry the same
decoration law and intensity functional into the actual Gibbs limit.

The corresponding Gaussian proof can use a fixed partition into disjoint
squares, rather than a diverging number of boxes. In the interior of each
square, BGL Theorem 2.3 and Remark 2.4 give joint all-site convergence with
the massless Dirichlet field. A compatible joint limit with the sine-mode
mass correction and the independent periodic harmonic correction would
then give simultaneous interior convergence by the shift theorem. To
identify the patched conditional Poisson law, the square Wick derivative
measures and periodic Wick derivative measure must be related on the same
continuum Gaussian decomposition. The strip bound proved above supplies
the boundary-removal step once the local joint convergence and its count
tightness have been verified. This route does not require a limit theorem
for the oscillating profile in the BGH maximum surrogate.

## Direct periodic Gaussian and Gibbs limits

Work first on the unit torus with mass `mu>0`, and use the field convention
`Cov(G_N)=(-Delta_N+mu^2)^{-1}` in lattice-area inner product. Set
`beta=sqrt(8 pi)` and `m_N=(2 log N-(3/4)log log N)/sqrt(2 pi)`.
Write `D_X(G)` for the critical derivative measure of the standardized
field `X=sqrt(2 pi) G`, with Lebesgue base measure and Wick integrand
`(2 Var(X_e)-X_e)exp(2 X_e-2 Var(X_e))`. Let
`d(mu)=lim_N[2 pi Var(G_N(0))-log N]` and
`D^{BGH}(G)=exp(2d(mu))D_X(G)/sqrt(2 pi)` as in the Gaussian calibration.
For lattice fields `F_N`, define

```tex
eta_N(F_N)=sum_x delta_(x,F_N(x)-m_N),
E=T^2 x (-infty,+infty].
```

Here `E` denotes the one-sided height compactification, with compact strips
`T^2 x [a,+infty]`. The topology is vague convergence of point measures.
Let `nu` be the BGL law of the array of nonnegative gaps `varphi_z` from
its cluster leader. Conditionally on the limiting field `F`, the all-site
process limit is

```tex
eta(F)=sum_(x,h,varphi) sum_(z in Z^2) delta_(x,h-varphi_z/2),
(x,h,varphi) ~ PPP(rho_BGH D^{BGH}(F)(dx) e^{-beta h}dh nu(dvarphi)),
rho_BGH=4 bar_c sqrt(2 pi) exp(-2c_0/g),  g=2/pi.
```

This holds jointly with the field in `H^{-s}` for every `s>0`, under both
the Gaussian law and the actual lattice Gibbs law, with their respective
continuum field marginals. It also holds jointly with the critical measure
under the Fourier construction. The spatial coordinate is a single point
for each cluster. The display specifies the decoration as a representation
of the all-site limit.

### Square limits with the field retained

Use a fixed tiling of the torus by `k^2` squares, for instance `k=4`, and
inside each choose an axis-aligned discrete square with zero boundary on
lattice lines. Choose the inner lines by rounding inward and moving inward
by two lattice spacings. Take the smaller available side length in each
coordinate and trim the longer side to that length. These displacements are
`O(1/N)`. The interiors are separated by lattice lines, lie more than one
mesh spacing inside their limiting squares, and eventually contain every
compact subset thereof. Thus BGL Remark 2.4 applies on the interiors even
when `N` is not divisible by `k`.

The Gaussian Markov decomposition gives independent massive killed fields
`G^m_{N,j}` in these squares and a vector of harmonic corrections `H_{N,j}`
independent of all killed fields. In each square use the shared sine modes
to write `G^m_{N,j}=G^0_{N,j}+S_{N,j}`. Interpret the local harmonic term
as the conditional mean given the exterior of the union of squares. Its
diagonal blocks are the single-square periodic-minus-killed covariance.
Its off-diagonal blocks on compact interiors of distinct squares equal the
periodic covariance. The bounds and off-diagonal heat-kernel convergence in
the harmonic covariance proof give convergence of every block uniformly on
these compacts. The same single-square proof gives marginal tightness of
the interpolated corrections in `C(K_j)` and hence joint tightness for the
finite family. The limit is the Gaussian harmonic vector of the continuum
Markov decomposition. Independence from the killed fields persists.

BGL Theorem 2.3, Eqs. (2.11)--(2.12) and Remark 2.4 apply to `q_{N,j}=2G^0_{N,j}`.
They give joint convergence on interior tests of the field and the all-site
process, with conditional decorated Poisson law given the continuum field
`q_j`. The conversion of the random walk normalization is `q=2G^0` since
the simple walk generator is one fourth of the unscaled lattice Laplacian.
The BGL spatial coordinates use mesh `1/N` and the actual square as domain,
so the centering is their `m_N` at mesh `1/N`, in `q` units. Dividing it by
two gives the centering above and doubles the height-density coefficient.

For the joint limit with `S_{N,j}`, use the first finitely many normalized
sine coordinates of `G^0_{N,j}`. To extend the BGL field tests to these
coordinates, approximate the continuous sine functions by interior compact
cutoffs. The variance error is controlled by the Dirichlet inverse spectral
gap times the squared lattice-area `L^2` error, uniformly in `N` by the
sine eigenvalue lower bound. Replacing lattice Riemann pairings by the
cell interpolants in BGL (2.8) has the same estimate. Each finite-mode
mass correction then converges jointly. The local mass-correction proof
gives a uniform `L^2(Omega;C(K_j))` tail tending to zero as the mode cutoff
increases. It follows that the limiting mass correction `S_j` is the
prescribed function of the continuum sine coordinates. Independence across
squares and independence of the harmonic vector yield joint convergence of
all the local processes and Gaussian components on their interior compacts.
Local pushforward by the continuous height shifts `S_j+H_j` follows from
the shift proof above, also on the one-sided compactification since heights
at `+infty` stay there. The same compact-strip proof treats a continuous
spatial test supported strictly within a box and uniformly bounded shifts.

To recover joint convergence with the full periodic Fourier field, first
test against finitely many smooth periodic modes multiplied by smooth
cutoffs supported in the interiors. Their limit pairings are the sums of the
killed, mass-correction and harmonic pairings just obtained. The removed
parts have variances bounded by `mu^-2` times their squared lattice-area
`L^2` norms, uniformly at finite mesh by the inverse spectral bound on the
whole torus. The corresponding continuum bound holds and the strip widths
can tend to zero. The Fourier field marginal is tight in `H^{-s}` by the
Gaussian lift limit. Thus these joint finite-coordinate tests and point
tests identify the joint field limit there. For the local limits, the
conditional decorated Poisson laws are independent given the full vector of
continuum square fields and harmonic corrections, by product convergence
before applying the shifts.

### Directing measure and boundary removal

In a square `D_j`, write `D_j^W` for the derivative measure of
`sqrt(2 pi) G^0_j`. The Gaussian calibration gives BGL's `Z^{D_j}` as
`2 r_j^2 D_j^W`. The height-rescaled leader intensity before adding the
correction therefore has spatial factor `4 bar_c r_j^2 D_j^W`. In the
continuum Markov decomposition put `V_j=Var(S_j+H_j)+2 Cov(G^0_j,S_j)`;
the diagonal covariance terms are continuous on every compact interior.
The Wick identity for the local mollifications and the vanishing unscaled
critical Wick mass give, on the joint Gaussian construction,

```tex
D_X(G)|D_j=e^{beta(S_j+H_j)-beta^2 V_j/2}D_j^W.
```

The local mass and harmonic estimates imply convergence of the finite-mesh
diagonal difference to `V_j` on compact interiors. Subtract the BGL
Dirichlet diagonal expansion `2 pi Var(G^0_{N,j})=log N+c_0/g+log r_j+o(1)`
from the periodic expansion to obtain `2 pi V_j=d(mu)-c_0/g-log r_j`.
As `beta^2/(4 pi)=2`, the shifted spatial factor is precisely

```tex
4 bar_c r_j^2 e^{beta(S_j+H_j)}D_j^W
 =4 bar_c e^{2d(mu)-2c_0/g}D_X(G)|D_j
 =rho_BGH D^{BGH}(G)|D_j.
```

The same calculation works on any embedded square chart. A finite cover
by compact chart interiors therefore gives tightness of the total periodic
Gaussian count of heights at least `u` for every `u`: each chart count is
bounded with high probability by a smooth local test integral equal to one
on that compact chart set at heights at least `u`. The tests are compactly
supported on the one-sided compactification and the shifted local limits
are Radon there. Apply the stationarity strip bound at each fixed `u` to the
tiling lines. On the limit side `D_X(G)` gives no mass to these lines almost
surely. Indeed `E[D_X(G)/(1+D_X(G)(T^2))]` is a finite translation-invariant
measure and hence a multiple of Lebesgue measure. The Cox process therefore
lacks leaders on the lines and its counts above `u` are finite. Passing
through continuous cutoffs that shrink to the tiling lines proves global
point convergence jointly with the periodic field. The summed conditional
Poisson intensity depends on the continuum decomposition only through
`D_X(G)`, which is measurable in `G`. Conditioning on `G` thus gives the
displayed kernel.

### Joint convergence of the critical observables

One can retain the lattice critical observables directly in the box proof.
Under BGL Theorem 2.3 the height-weight measures in Corollary 2.5 for
`Psi=1` and `Psi(t)=t` converge jointly with the field and point process on
interior tests. Indeed, first replace both weights by compactly supported
continuous weights and use the joint theorem. The tight upper maximum and
the positive tails estimated in the proof of Corollary 2.5, Eqs.
(6.55)--(6.56), bound the errors simultaneously for these two weights.
The identities in the Gaussian calibration therefore give joint interior
convergence of the zero-boundary Wick derivative and Seneta--Heyde
measures. Replacing `m_N` by the variance-based height in the derivative
integrand costs a bounded spatial factor times the unscaled critical Wick
mass on each compact interior, which vanishes in probability. Random
continuous multipliers from the mass and harmonic corrections are
permitted by total variation tightness on compact interiors. To see this
for the derivative observables, the relevant sitewise derivative weights
are nonnegative there with probability tending to one: their leading
level exceeds the extremal centering by a positive multiple of
`log log N` plus a bounded remainder. The joint point process supplies
tightness of the maximum on each interior compact.

To patch the critical measures, use a finite smooth partition of unity
subordinate to overlapping square charts. Each chart supplies tightness
of the integrated local mass and identifies its limit jointly with the
local field. For an explicit way to combine this with the disjoint-square
point-process proof, the periodic calibration gives the marginal joint
convergence with the field of the derivative measure on the reference
Fourier coupling, and the periodic Seneta--Heyde construction does the
same for the normalized exponential. In any subsequential joint law,
both marginals with the field are supported on the graphs of their
respective measurable functions of that field. This uniquely determines
the joint law with the point process. For the signed observable on the
torus, work with its positive part throughout this argument. The global
count estimate above also gives upper tightness of the centered maximum
by local one-sided vague convergence and a finite cover. Hence the
signed observable equals its positive part with probability tending to
one. The use of a positive measure space gives a Polish state space for
the joint tightness argument.

### Actual Gibbs law and the BGH maximum

Use the lattice density and Fourier construction of the torus Gibbs limit
and the change-of-measure argument above for the joint law of the field,
point process and both critical observables. The continuum density tilts
the field law. The conditional process kernel and the measurable Wick
critical measures thus transfer to the Gibbs field `F`. Uniform
integrability of the lattice densities also transfers the high-probability
positivity event for the signed observable. In any BGH coupling with the
same lattice marginal, subsequential limits of the field and Eq. (1.16)
have this joint law, by uniqueness of the joint limit. In particular the
limiting Eq. (1.16) measure is the specified measurable multiple of the
critical chaos of the limiting Gibbs field almost surely in that joint law.

Since the vague topology tests compact strips containing the upper height
endpoint, the event of having no atoms in `T^2 x (u,+infty]` is a continuity
event for every deterministic `u`. The Cox leaders have a continuous height
intensity, and the countable decorations also yield no atoms at fixed
`u`. Each decoration contains a zero gap and all gaps are nonnegative.
Thus the conditional distribution of the limiting centered maximum is

```tex
P(M<=u | F)=exp[-(rho_BGH/beta)D^{BGH}(F)(T^2)e^{-beta u}].
```

Under the hypotheses of BGH Theorem 1.3 (even degree with positive leading
coefficient), uniqueness of Laplace transforms on
`[0,infty)` gives

```tex
e^{beta b} Z^P =_d (rho_BGH/beta) D^{BGH}(F)(T^2)
              =_d (4 bar_c/beta) e^{2d(mu)-2c_0/g}D_X(F)(T^2).
```

The invariant BGH mixing variable is the product `e^{beta b}Z^P`. The
representation in that theorem permits absorbing any deterministic scale
of `Z^P` into `b`. The process gives a realization of the mixing variable on
the continuum field space by the displayed multiple of the mass. The
comparison with BGH's particular surrogate uses equality in distribution.

On a physical torus `T_L^2` with mesh `L/N`, rescale locations by `x/L`,
mass by `mu=mL`, and the coefficient of the interaction integral by `L^2`.
The field values and centering are unchanged since dimension two makes the
inverse lattice operator with area normalization scale invariant under this
rescaling and Wick variances agree. The physical-area derivative measures
are `L^2` times the transported unit-area measures. Accordingly use
`rho_BGH L^-2` in the Cox intensity when its spatial measure is the
physical-area version of `D^{BGH}`. Convergence on `T_L^2` follows by the
fixed spatial homeomorphism. This argument is for the entire integer mesh
sequence. It identifies decorations in the resulting all-site process via
the interior Gaussian cluster law.

### Mesoscopic local maxima

Let the neighborhood radii in lattice units obey `r_N -> infinity` and
`r_N/N -> 0`. The local leader process converges jointly to the projection
of the decorated Poisson process onto its position and leader height.
Here is the additional geometric argument. In each compact chart of a
finite overlapping cover, the boundedness in probability of the continuous
correction lets one transfer BL Lemma B.11 to high sites of the periodic
Gaussian field. Use a Lebesgue number of the cover so that sufficiently
near pairs belong to one compact chart. For each fixed height threshold,
the probability of a high pair at lattice distance in `[r,N/r]` then
vanishes in the ordered limits `N -> infinity` and `r -> infinity` (change
the fixed endpoints by constants to accommodate the choice of metric).
The same estimate under the Gibbs law follows by uniform integrability of
the densities. For fixed large `r` and large `N`, `2r<r_N<N/r`; the high
points at distance at most `r` form equivalence classes, since a chain of
two such links has distance at most `2r` and the intermediate distances
are excluded. Each class contributes one local maximum above the threshold.
Absolute continuity of the lattice Gibbs law gives absence of ties.

To identify the limit, restrict above any fixed threshold at which there
are no limiting atoms. There are finitely many atoms and the all-site
convergence allows them to be matched to the limiting atoms (including
multiplicity), along a Skorokhod representation. Distinct cluster centers
are distinct almost surely by diffuseness of critical chaos. For fixed `r`,
two finite-mesh atoms matching the same spatial location eventually have
distance less than `N/r`, and atoms matching distinct locations eventually
have distance greater than `r`. Off the excluded-pair event the partition
therefore agrees with grouping by the limiting spatial location. The class
maximum converges to its limiting leader. Send `r` to infinity and vary the
height threshold to obtain the stated joint vague convergence.

## Literature boundary

The scope boundary is sharper than a comparison with the Gaussian theory alone. Biskup--Gufler--Louidor, Theorem 2.3, proves joint convergence of Gaussian near-extremal and extremal processes with the continuum DGFF on its stated planar-domain discretizations. Its Cox intensity is the critical Gaussian measure. This does not itself give a non-Gaussian periodic Gibbs limit. Junnila--Saksman--Webb, Theorems 5.3 and 5.4, prove existence and mollifier-independent Seneta--Heyde critical chaos, and convergence of the derivative normalization to sqrt(pi/2) times that chaos, under their Sobolev-regular covariance-remainder hypothesis. These theorems supply the Gaussian critical-measure input used by the periodic calibration; they do not assert convergence of lattice Gibbs extremal point processes or identify the P(phi)_2 maximum shift.

Barashkov--Gunaratnam--Hofstetter (BGH), Theorem 1.3, proves the centered maximum limit for the periodic P(phi)_2 lattice field. Their Eq. (1.16) defines the actual-lattice derivative-type measure, and their coupling theorem constructs its limiting measure under the Gaussian coupling. BGH explicitly says that the exact characterization of Z^P does not follow from the maximum proof, while showing that Z^P is a limit of prototypical derivative martingales. In the introduction they call convergence of the local extremal process plausible, with candidate intensity Z(dx) exp(-sqrt(8 pi) h) dh, and say additional work is needed for the full extremal process. Thus neither the local point-process limit nor the identification of its directing mass is an imported BGH theorem.

There is, however, a close non-Gaussian precedent. Bauerschmidt--Hofstetter, *Maximum and coupling of the sine-Gordon field*, Theorem 1.1 and Remark 1.3, gives the random-shift maximum theorem and writes the candidate derivative measure as exp(sqrt(8 pi) Phi^Delta(x)) Z^GFF(dx); Remark 1.3 leaves identification of the maximum shift with this measure's total mass as an expectation. Hofstetter, *Extreme local extrema of the sine-Gordon field*, Theorem 1.1 and Eq. (1.6), proves vague convergence of the local extremal process on the unit torus to a Cox Poisson process directed by Z^SG(dx) with height intensity exp(-sqrt(8 pi) h) dh. The sine-Gordon coupling parameter lies in 0 < beta_SG < 6 pi, and the local-max radii satisfy r_epsilon -> 0 with r_epsilon/epsilon -> infinity. The limit is on T^2 x R with the vague topology. The discussion immediately after Theorem 1.1 computes the avoidance probability and compares it with the maximum theorem, identifying the shift with Z^SG(T^2) in law. The theorem concerns local maxima and explicitly excludes the full extremal process with the shapes around each maximum. This establishes that the proposed mass-identification mechanism is not new in itself; a P(phi)_2 result would have to prove the corresponding statements for that interaction and its actual periodic lattice approximation.

The coefficient comparison is exact. If a limiting leader process has conditional intensity

```tex
D(dx) exp(-beta h) dh,
```

then its maximum has conditional CDF

```tex
P(M <= t | D) = exp(-D(S) beta^{-1} exp(-beta t)).
```

If the same maximum has BGH law b + (X + log Z^P)/beta, then

```tex
D(S)/beta =_d exp(beta b) Z^P,
Z^P =_d exp(-beta b) D(S)/beta.
```

Here beta=sqrt(8 pi) in the BGH field convention. This gives equality in distribution from the two maximum laws. It gives an almost-sure identity only after a theorem places both random variables on a common limiting coupling and identifies them there. If D_L uses physical area while BGH uses unit-torus area, D_L(T_L^2)=L^2 D_1(T_1^2); the mass formula then has the additional factor L^{-2}. The candidate derivative measure's own normalization must be computed before setting D equal to it; the void-probability argument cannot choose that normalization.

In particular, distinguish the scalar Z^P in Theorem 1.3, the measure Z_epsilon^P(dx) in Eq. (1.16), and the candidate directing measure Z(dx) in the local-extrema discussion. BGH constructs the limit D_BGH of Z_epsilon^P(dx), then presents a Cox process directed by Z(dx) as a plausible local-extrema limit. The surrounding text suggests the derivative-type limit as the intended candidate, but proves neither that Cox convergence nor the exact identification of its directing measure with D_BGH. If a future process theorem proves that its directing measure is D=rho D_BGH, then the exact consequence would be

```tex
Z^P =_d rho exp(-beta b) D_BGH(S)/beta.
```

The fixed-partition proof gives `rho=rho_BGH=4 bar_c/(g c_*)` relative to the Eq. (1.16) normalization. The mass comparison is a consequence of the resulting void probability. Identification of the oscillatory integrals in BGH's particular surrogate construction would be a separate route on its own probability space.

The fixed-partition argument uses the all-site BGL theorem with topology including the upper height endpoint. For the unbounded near-maximum projections, each chosen lattice square is an integer translate of the canonical unit-square discretization at index `n=j_N+2`, with `j_N` the side in lattice steps. The BGL centering changes by a bounded amount since `n/N` tends to the positive physical side of the square. The absolute height weights in the proof of Corollary 2.5 therefore bound the needed tails at index `N` as well. The limit carries the BGL decorations at each Cox leader. A marked statement with the full finite-mesh array of microscopic gaps would require its own formulation and proof.

References: Biskup--Gufler--Louidor, *Near-maxima of the two-dimensional discrete Gaussian free field*, Theorem 2.3, Corollary 2.5, Eqs. (2.6), (2.9), and (2.13); Junnila--Saksman--Webb, *Decompositions of log-correlated fields with applications*, Theorems 5.3--5.4, Ann. Appl. Probab. 29 (2019), DOI 10.1214/19-AAP1492; Barashkov--Gunaratnam--Hofstetter, *Multiscale Coupling and the Maximum of P(phi)_2 Models on the Torus*, arXiv:2207.13673, Theorem 1.1, Theorem 1.3, Eqs. (1.12), (1.16), Lemmas 6.2--6.3, Proposition 6.5 Eq. (6.31), and Eqs. (6.3), (6.11), (6.13)--(6.14), and pp. 38--43; Bauerschmidt--Hofstetter, *Maximum and coupling of the sine-Gordon field*, arXiv:2009.09664, Proposition 4.6 (Eq. (4.44)), Theorem 4.15 (Eqs. (4.136)--(4.137)), Lemmas 4.4 and 4.17, Theorem 1.1, and Remark 1.3; Hofstetter, *Extreme local extrema of the sine-Gordon field*, arXiv:2111.04842, Theorem 1.1, Eq. (1.6), and the discussion following it (published in Ann. Inst. H. Poincare Probab. Statist. 61 (2025)).
