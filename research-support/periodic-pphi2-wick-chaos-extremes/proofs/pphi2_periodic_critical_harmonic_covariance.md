# Massive-harmonic covariance on interior patches

> owner: PPHI2_PERIODIC_MASSIVE_CRITICAL_GMC_LIMIT; asof: 2026-12-09

## Claim

Let `T_L^2` be the periodic square lattice of mesh `a=L/N`, let `D` be a fixed axis-aligned embedded square, and let `K` be compactly contained in `D`. Under the covariance normalization in `proofs/pphi2_periodic_gmc_markov_localization.md`, the conditional massive-harmonic field `h_N` on `D_N` has covariance

`H_N(x,y) = G_N^per,m(x,y) - G_N^{D,m}(x,y)`.

The mesh-uniform heat-kernel and exit bounds needed below are derived from the one-dimensional Fourier kernel and exponential martingales. The local regularity needed for tightness is derived by discrete Caccioppoli estimates, not assumed as a mass-uniform Harnack estimate. Under these estimates, the following hold: `H_N` is symmetric, positive semidefinite, and entrywise nonnegative; it converges uniformly on `K x K` to `H=G^per,m-G^{D,m}`; and the piecewise bilinear interpolants of `h_N` are tight in `C(K)` and converge in law to the continuum massive-harmonic conditional field. The variance functions converge uniformly to `H(x,x)`.

This supplies the harmonic-field input to local critical GMC transfer. It does not prove convergence of the zero-boundary critical lattice chaos or global assembly.

## Green-kernel difference

Let `Delta_a` be the physical nearest-neighbor generator `Delta_a f(x)=a^(-2) sum_{|e|=1}(f(x+ae)-f(x))`, and let `p_N^per(t;x,y)` be the continuous-time walk heat kernel relative to lattice area `a^2`; `p_N^D` is its version killed on exiting `D_N`. With this convention, the covariance operator is `a^(-2)(m^2-Delta_a)^(-1)`, and its kernel has the resolvent representation

`G_N^per,m - G_N^{D,m} = integral_0^infinity exp(-m^2 t) (p_N^per(t)-p_N^D(t)) dt`.

Indeed, the counting-measure transition kernel is the transition probability, whereas the area-density kernel is that probability divided by `a^2`; integrating the latter against `exp(-m^2 t)` gives the displayed covariance kernel. The strong Markov property identifies the heat-kernel difference with paths that exited `D_N` before time `t`.

Write `delta=dist(K,partial D)>0`. For `0<t<=1`, the correct mesh-uniform bounds are

`p_N^per(t;z,y) <= C (a^2+t)^(-1) exp(-c d(z,y)^2/(t+a d(z,y)))`,

`P_x(tau_D <= t) <= C exp(-c delta^2/(t+a delta))`, for `x in K`. Here `d` is the flat torus distance and constants may depend on the fixed torus and the interior separation. The graph-distance term `a d` is essential at times shorter than a lattice crossing time.

For `x,y in K`, the strong Markov formula is the expectation of `p_N^per(t-tau_D;X_{tau_D},y)` on `{tau_D<=t}`. On `tau_D<=t/2`, the remaining time is at least `t/2`; combine the exit-probability bound with the heat-kernel maximum bound. For sufficiently small mesh, every exit location is at least `delta/2` from `y`, since `D_N` approximates `D` within `O(a)`. On `t/2<tau_D<=t`, use the off-diagonal estimate at remaining time `r=t-tau_D`; its stronger exponential absorbs the prefactor `(a^2+r)^(-1)` as `r` decreases. Reducing the exponent constant gives, in both portions,

`0 <= p_N^per(t;x,y)-p_N^D(t;x,y) <= C (a^2+t)^(-1) exp(-c_1 delta^2/(t+a delta))`, for `x,y in K` and `0<t<=1`.

For `t>=1`, the periodic heat density is uniformly bounded and the massive factor controls the tail. For the short-time integral, set

`I(a,epsilon)=integral_0^epsilon (a^2+t)^(-1) exp(-c_1 delta^2/(t+a delta)) dt`.

If `a delta<=epsilon`, split at `t=a delta`. On `(0,a delta)`, `t+a delta<=2a delta`, so this part is at most `exp(-c_1 delta/(2a)) log(1+delta/a)`. On `(a delta,epsilon)`, `t+a delta<=2t` and `(a^2+t)^(-1)<=t^(-1)`, so this part is at most

`integral_0^epsilon t^(-1) exp(-c_1 delta^2/(2t)) dt <= (2 epsilon/(c_1 delta^2)) exp(-c_1 delta^2/(2 epsilon))`.

Writing `y=delta/a`, the condition in this case is `y>=delta^2/epsilon`. If `a delta>epsilon`, then `t+a delta<=2a delta` throughout the interval, and

`I(a,epsilon)<= (epsilon/delta^2) y^2 exp(-c_1 y/2)`.

Consequently, for a constant `C(c_1)` independent of `a` and `epsilon`,

`sup_(a>0) I(a,epsilon) <= sup_(y>=delta^2/epsilon) exp(-c_1 y/2) log(1+y) + (2 epsilon/(c_1 delta^2)) exp(-c_1 delta^2/(2 epsilon)) + C(c_1) epsilon/delta^2`.

Every term on the right tends to zero as `epsilon` tends to zero. Thus the short-time contribution is uniformly integrable in the mesh, and `H_N` is uniformly bounded on `K x K`, including the diagonal; the logarithmic singularities cancel quantitatively.

On `[epsilon,T]` the periodic Fourier expansions have tails bounded by `C sum_(|k|>M) exp(-c epsilon |k|^2)`, uniformly in the mesh, using the sine chord bound on centered residues. In the killed square, the area-normalized sine eigenfunctions are uniformly bounded and the eigenvalues are bounded below by `c(p^2+q^2)`. The same summable tail bound holds with positive sine indices. Fixed modes of both expansions converge uniformly on `[epsilon,T] x K x K`, allowing the lattice square's origin and side to differ from the continuum ones by `O(a)`. Thus both positive-time kernel limits are uniform there. Split the resolvent integral into `(0,epsilon)`, `[epsilon,T]`, and `(T,infinity)`. The uniform short-time estimate and its continuum counterpart control the first part. The positive-time periodic bound and `exp(-m^2 t)` control the last, proving

`sup_(x,y in K) |H_N(x,y)-H(x,y)| -> 0`.

The same argument on any compact enlargement inside `D` gives uniform diagonal convergence and bounds there.

## Tightness of the harmonic fields

For fixed `y`, `u_N(x)=H_N(x,y)` solves `(-Delta_a+m^2)u_N=0` in the interior; the same is true in the second variable. The heat-kernel estimate already gives a uniform bound for `H_N` on every compact product strictly inside `D x D`, including its diagonal.

Let `K subset K_1 subset K_2 subset D` be compact sets with positive separation between successive boundaries. Test the discrete equation for `u_N` against `eta^2 u_N`, where `eta` is a cutoff supported in `K_2` and equal to one on `K_1`. Summation by parts and `2ab <= epsilon a^2 + epsilon^(-1)b^2` give

`sum_(K_1) a^2 |nabla_a u_N|^2 <= C sum_(K_2) a^2 |u_N|^2`,

with `C` independent of `a`. Constant coefficients imply that each interior finite difference of `u_N` also solves the same equation. Iterating Caccioppoli on nested compact sets controls all finite differences through order two on `K`. After multiplication by a cutoff equal to one near `K`, extend the resulting grid function by zero to `a Z^2`; the discrete `H^2` norm, defined by the Fourier weight

`Lambda_a(xi)^2`, where `Lambda_a(xi)=1+4a^(-2) sum_j sin^2(a xi_j/2)`, is uniformly bounded.

For this finitely supported grid function `v`, Fourier inversion and Cauchy--Schwarz give

`|v(x)-v(y)|^2 <= C ||v||_(H^2_a)^2 integral_[-pi/a,pi/a]^2 |exp(i xi dot (x-y))-1|^2 Lambda_a(xi)^(-2) dxi`.

On the Brillouin zone, `Lambda_a(xi)>=1+c|xi|^2`. For every `0<alpha<1`, radial splitting at `|xi|=|x-y|^(-1)` yields

`integral |exp(i xi dot (x-y))-1|^2 (1+c|xi|^2)^(-2) dxi <= C_alpha |x-y|^(2 alpha)`.

Thus the grid values have a uniform `C^alpha` modulus. Bilinear interpolation preserves this modulus with a mesh-independent constant: within one cell its slope is bounded by `C a^(alpha-1)`, and for distances at most `a`, `a^(alpha-1)|x-y|<=|x-y|^alpha`; for larger distances, compare to the cell vertices. Applying this in each variable, uniformly in the other variable, gives for some `alpha>0`,

`|H_N(x,y)-H_N(x',y)| + |H_N(y,x)-H_N(y,x')| <= C |x-x'|^alpha`

for grid points in an interior compact set. By symmetry,

`E[(h_N(x)-h_N(x'))^2]`
`= H_N(x,x)-H_N(x',x) + H_N(x',x')-H_N(x,x')`
`<= 2 C |x-x'|^alpha`.

Gaussian moment bounds give `||h_N(x)-h_N(x')||_(L^p) <= C_p |x-x'|^(alpha/2)` at lattice vertices. For the bilinear interpolants, at distances at least `a`, take a convex combination of the vertex differences from the two cells. Every vertex distance is at most a constant times `|x-x'|`. At distances below `a`, integrate the interpolant gradient along the segment. Its `L^p` norm is at most `C_p a^(alpha/2-1)` by the neighboring vertex bound. Both cases give the same increment estimate up to constants. These bounds hold on an interior rectangle containing `K` and slightly enlarged to accommodate the cell vertices. Choose `p` with `alpha p/2>2`. Kolmogorov's criterion and tightness at one point give tightness in `C(K)`. Uniform covariance convergence identifies the finite-dimensional limits as those of the centered Gaussian field with covariance `H` and also gives uniform convergence of the variance functions.

## Dependency boundary

The same probe also checks exactly, on a finite periodic grid, the `a^(-2)` covariance normalization, the periodic/Dirichlet Schur complement identity, and positivity of the conditional-mean covariance. This finite calculation checks the Markov covariance split but does not verify the mesh-uniform analytic estimates.

A finite CAS and numerical stress probe for the contour optimizer and scaling identities is `verify/pphi2_periodic_critical_harmonic_covariance_probe.py`; it does not verify the uniform estimates. The heat-kernel estimate can be derived directly for this constant-coefficient walk. In lattice time `s=t/a^2`, the infinite-volume two-dimensional transition probability factors into two one-dimensional kernels. For one coordinate, Fourier inversion gives `q_s(k)=(2 pi)^(-1) integral exp(2s(cos(theta)-1)-ik theta) dtheta`. Shifting the contour by `-i lambda` bounds this by `C(1+s cosh(lambda))^(-1/2) exp(-lambda |k|+2s(cosh(lambda)-1))`; optimizing in `lambda` yields `q_s(k)<=C(1+s)^(-1/2)exp(-c k^2/(s+|k|))`. For the uniform exponent constant, put `x=|k|/(2s)` and `B(x)=x asinh(x)-sqrt(1+x^2)+1`. Then `B(0)=B'(0)=0` and `B''(x)=1/sqrt(1+x^2)`. On `0<=x<=1`, `B(x)>=x^2/(2 sqrt(2))`; on `x>=1`, convexity gives `B(x)/x>=B(1)>1/6`. These two bounds imply `k asinh(k/(2s))-sqrt(k^2+4s^2)+2s >= (1/6) k^2/(s+k)`. Multiplication of the two coordinate estimates and periodization over `N Z^2` gives the displayed torus bound for `t<=1`, with constants depending on fixed `L`.

For each coordinate, the displacement is a difference of two Poisson processes with rate `a^(-2)`. The exponential martingale and its maximal inequality give `P(sup_{u<=t}|X_u-X_0|>=r)<=C exp(-c r^2/(t+a r))` by the same exponential optimization as for the kernel. A union bound over coordinates proves the exit estimate. For the late-exit prefactor, write `b=a delta`, `T=t+b`, where `r<=t/2`. After extracting half the off-diagonal exponent for the target factor `exp(-c delta^2/T)`, it remains to bound `(1+t/(a^2+r)) exp(-c delta^2/(r+b))`. If `r>=b/2`, then `r+b<=3r` and the exponential controls `1+1/r`. If `r<b/2`, then `r+b<3a delta/2`, so an exponential in `-delta/a` controls `1+a^(-2)`. Thus the late-exit contribution has the stated scale uniformly for small mesh.

Reference for the distinction between Gaussian and long-range bounds for continuous-time walks: M. Folz, “Gaussian upper bounds for heat kernels of continuous time simple random walks,” *Electronic Journal of Probability* 16 (2011), paper no. 62, 1693–1722, DOI 10.1214/EJP.v16-926. The pure Gaussian estimate is only available when graph distance is at most a constant times time; the long-range regime requires a non-Gaussian estimate.

For the periodized bound, choose a shortest representative `v` of the lattice displacement in physical coordinates and write `F(r)=r^2/(t+a r)`. Every image `v+L j` has norm at least `|v|`. Splitting the exponent in two factors extracts `exp(-c F(|v|)/2)`. For `|j|>=2`, the image has norm at least `L |j|/2`, and for `a<=L` and `0<t<=1` this implies `F(|v+L j|)>=c_L |j|`. The remaining image sum is bounded by a constant plus `sum_j exp(-c'_L |j|)`, uniformly in `a,t`. The continuum short-time difference has the corresponding bound `C t^(-1) exp(-c delta^2/t)` by the same two portions of the strong Markov identity, using the periodized Brownian heat kernel and the Brownian maximal inequality.
