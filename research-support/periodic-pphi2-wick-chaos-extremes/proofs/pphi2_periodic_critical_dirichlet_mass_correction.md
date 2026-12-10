# Smooth local correction from massive to massless Dirichlet fields

> owner: PPHI2_PERIODIC_MASSIVE_CRITICAL_GMC_LIMIT; asof: 2026-12-09

## Statement

Let D be a fixed square, and let D_N be its interior lattice sites for mesh a_N, with boundary side length ell_N tending to ell. Use standardized fields X=sqrt(2 pi) phi. Thus the modal variances of the zero-boundary massless and massive fields eta_N^0 and eta_N^m are 2 pi/lambda and 2 pi/(lambda+m^2), respectively. Couple them with the same independent standard Gaussian coefficient in each normalized Dirichlet sine mode. Their difference has a continuous sine interpolant S_N. For each 1<r<2,

S_N converges to S in L^2(Omega; H^r_loc(D)) and in L^2(Omega; C(K)) for every compact K inside D.

The diagonal functions Var(S_N) and Cov(eta_N^0,S_N) converge uniformly on K. At critical parameter gamma=2, the exact sitewise Wick identity is

exp(2 eta_N^m - 2 Var(eta_N^m))

= exp(2 eta_N^0 - 2 Var(eta_N^0))
  * exp(2 S_N - 2 Var(S_N) - 4 Cov(eta_N^0,S_N)).

The second factor converges in probability in C(K) to a positive continuous random function. This transfers a local critical measure limit from the zero-boundary massless field once joint convergence with the correction is established. It does not handle the exterior massive-harmonic field or assemble local limits on the torus.

## Proof

Write n_N for the number of interior sites on each side and ell_N=(n_N+1)a_N. The normalized Dirichlet eigenfunctions and eigenvalues are

psi_pq,N(i,j) = 2 ell_N^(-1) sin(pi p i/(n_N+1)) sin(pi q j/(n_N+1)),

lambda_pq,N = 4 a_N^(-2) (sin^2(pi p/(2(n_N+1))) + sin^2(pi q/(2(n_N+1)))),

for 1<=p,q<=n_N. Interpolate each eigenfunction by its continuum sine function on (0,ell_N)^2. These interpolants are uniformly bounded and converge uniformly on compact subsets for each fixed pair (p,q).

Let Z_pq be independent standard Gaussians and set

S_N(x) = sqrt(2 pi) sum_pq delta_pq,N Z_pq psi_pq,N(x),

where delta_pq,N=(lambda_pq,N+m^2)^(-1/2)-lambda_pq,N^(-1/2). For lambda>0,

|delta(lambda)| = m^2 / (sqrt(lambda) sqrt(lambda+m^2) (sqrt(lambda)+sqrt(lambda+m^2))) <= m^2/(2 lambda^(3/2)).

The chord bound sin(u)>=2u/pi on [0,pi/2] gives lambda_pq,N >= 4(p^2+q^2)/ell_N^2. Since ell_N stays in a compact subset of (0,infinity), lambda_pq,N >= c_D(p^2+q^2) uniformly. The expected squared local spectral H^r norm of the correction is bounded by

C sum_pq (1+p^2+q^2)^r (p^2+q^2)^(-3).

For a fixed cutoff supported in the interior of D, the cutoff times each sine mode has L^2 norm bounded uniformly and H^2 norm at most C(1+p^2+q^2), by differentiating the cutoff and sine factors. Interpolation gives its squared H^r norm at most C(1+p^2+q^2)^r on a fixed ambient space, even when the lattice square moves. Independence of the noises then gives the displayed tail bound in ordinary local H^r. The shell of radius R contributes O(R^(2r-5)), summable for r<2. Fixed cutoff modes converge in H^2 by convergence of the side and origin and by differentiation of their explicit sines. The finite-mode convergence and uniform tails give local L^2(Omega;H^r) convergence. Since r>1, Sobolev embedding gives L^2(Omega;C(K)) convergence.

The eigenfunctions are uniformly bounded. The same eigenvalue estimate gives

Var(S_N(x)) <= C sum_pq (p^2+q^2)^(-3),

|Cov(eta_N^0(x),S_N(x))| <= C sum_pq (p^2+q^2)^(-2).

Both sums converge. Their tails vanish uniformly in N and x; each fixed-mode term converges uniformly on K. Hence both diagonal functions converge uniformly there. Expanding Var(eta_N^0+S_N) gives the asserted exact Wick factorization.

## Scope

The proof gives the local mass correction using deterministic mode bounds and Gaussian second moments. A complete periodic result still needs convergence of the discrete massive-harmonic field on compact interiors, joint convergence of all localized critical measures, and a finite-cover assembly or a separate critical seam estimate.
