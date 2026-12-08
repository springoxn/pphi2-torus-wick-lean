import AImathPPhi2Clean.GibbsActualWickFullCarrierMoment
import AImathPPhi2Clean.GibbsActualWickNyquistTail

noncomputable section
open MeasureTheory

namespace Pphi2Clean.UpstreamLattice
open Pphi2Clean.Continuum

private theorem complex_norm_sq_eq_mul_star_re_full (z : ℂ) :
    ‖z‖ ^ 2 = (z * star z).re := by
  have hz : z * star z = (Complex.normSq z : ℂ) := by
    simpa using Complex.mul_conj z
  rw [Complex.sq_norm, hz]
  simp

theorem gibbsActualNormalizedWickFourierCoefficient_integral_norm_sq
    (N j : ℕ) [NeZero N] (L mass : ℝ) (hL : 0 < L) (hm : 0 < mass)
    (q : FinLatticeSites 2 N) (hj : 0 < j) :
    let T := latticeCovarianceGJ 2 N (L / (N : ℝ)) mass
      (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm
    let μ := finiteCovarianceGaussianMeasure T
    (∫ ω, ‖gibbsActualNormalizedWickFourierCoefficient N j L mass ω q‖ ^ 2 ∂μ) =
      (j.factorial : ℝ) *
        (finiteGroupConvolutionPower (gibbsMassWeightNN N L mass hm)
          (j - 1) q : ℝ) := by
  dsimp only
  let T := latticeCovarianceGJ 2 N (L / (N : ℝ)) mass
    (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm
  let μ := finiteCovarianceGaussianMeasure T
  let Z (ω : WeakDual ℝ (FinLatticeField 2 N)) :=
    gibbsActualNormalizedWickFourierCoefficient N j L mass ω q
  have hZ : Integrable (fun ω => Z ω * star (Z ω)) μ :=
    gibbsActualNormalizedWickFourierCoefficient_mul_star_integrable
      N j L mass hL hm q
  have hNorm : Integrable (fun ω => ‖Z ω‖ ^ 2) μ := by
    have h := hZ.norm
    have heq (ω : WeakDual ℝ (FinLatticeField 2 N)) :
        ‖Z ω * star (Z ω)‖ = ‖Z ω‖ ^ 2 := by
      simp only [norm_mul, norm_star]
      ring
    exact h.congr (Filter.Eventually.of_forall heq)
  have hpoint (ω : WeakDual ℝ (FinLatticeField 2 N)) :
      ‖Z ω‖ ^ 2 = (Z ω * star (Z ω)).re :=
    complex_norm_sq_eq_mul_star_re_full (Z ω)
  have hmoment := gibbsActualNormalizedWickFourierCoefficient_second_moment
    N j L mass hL hm q hj
  have hmoment' :
      (∫ ω, Z ω * star (Z ω) ∂μ) =
        (j.factorial : ℂ) *
          (finiteGroupConvolutionPower (gibbsMassWeightNN N L mass hm)
            (j - 1) q : ℂ) := by
    simpa [Z, T, μ] using hmoment
  calc
    (∫ ω, ‖Z ω‖ ^ 2 ∂μ) =
        ∫ ω, (Z ω * star (Z ω)).re ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall hpoint
    _ = (∫ ω, Z ω * star (Z ω) ∂μ).re := integral_re hZ
    _ = _ := by rw [hmoment']; simp

theorem gibbsActualFullWickCarrier_gaussian_integral_norm_sq_eq_modes_sum
    (N j : ℕ) [NeZero N] (L mass s : ℝ) (hL : 0 < L) (hm : 0 < mass)
    (hj : 0 < j) :
    let T := latticeCovarianceGJ 2 N (L / (N : ℝ)) mass
      (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm
    let μ := finiteCovarianceGaussianMeasure T
    (∫ ω, ‖gibbsActualFullWickCarrier N j L mass s ω‖ ^ 2 ∂μ) =
      (symmetricNyquistModes 2 N).sum (fun q =>
        symmetricNyquistFiberShare 2 N q ^ 2 *
          (optimalRegularityFourierWeight 2 s q *
            ((j.factorial : ℝ) *
              (finiteGroupConvolutionPower (gibbsMassWeightNN N L mass hm)
                (j - 1) (integerLatticeMode 2 N q) : ℝ)))) := by
  dsimp only
  let T := latticeCovarianceGJ 2 N (L / (N : ℝ)) mass
    (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm
  let μ := finiteCovarianceGaussianMeasure T
  have hInt : ∀ q ∈ symmetricNyquistModes 2 N,
      Integrable (fun ω => ‖gibbsActualFullWickCarrier N j L mass s ω q‖ ^ 2) μ := by
    intro q hq
    exact gibbsActualFullWickCarrier_coordinate_sq_integrable
      N j L mass s hL hm q hq
  rw [show (fun ω => ‖gibbsActualFullWickCarrier N j L mass s ω‖ ^ 2) =
      fun ω => (symmetricNyquistModes 2 N).sum (fun q =>
        ‖gibbsActualFullWickCarrier N j L mass s ω q‖ ^ 2) from by
        funext ω
        exact gibbsActualFullWickCarrier_norm_sq_eq_modes_sum N j L mass s ω]
  rw [integral_finsetSum _ hInt]
  apply Finset.sum_congr rfl
  intro q hq
  have hcoord (ω : WeakDual ℝ (FinLatticeField 2 N)) :=
    gibbsActualFullWickCarrier_coordinate_eq_normalized
      N j L mass s ω q hq
  have hCoeff := gibbsActualNormalizedWickFourierCoefficient_integral_norm_sq
    N j L mass hL hm (integerLatticeMode 2 N q) hj
  have hFactor (z : ℂ) :
      ‖(Real.sqrt (optimalRegularityFourierWeight 2 s q) : ℂ) *
        (symmetricNyquistFiberShare 2 N q : ℂ) * z‖ ^ 2 =
      symmetricNyquistFiberShare 2 N q ^ 2 *
        (optimalRegularityFourierWeight 2 s q * ‖z‖ ^ 2) := by
    have hw : 0 ≤ optimalRegularityFourierWeight 2 s q := by
      dsimp [optimalRegularityFourierWeight]
      positivity
    have hs : 0 ≤ symmetricNyquistFiberShare 2 N q := by
      unfold symmetricNyquistFiberShare
      positivity
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hs]
    rw [mul_pow, mul_pow, Real.sq_sqrt hw]
    ring
  have hpoint (ω : WeakDual ℝ (FinLatticeField 2 N)) :
      ‖gibbsActualFullWickCarrier N j L mass s ω q‖ ^ 2 =
        symmetricNyquistFiberShare 2 N q ^ 2 *
          (optimalRegularityFourierWeight 2 s q *
            ‖gibbsActualNormalizedWickFourierCoefficient N j L mass ω
              (integerLatticeMode 2 N q)‖ ^ 2) := by
    rw [hcoord ω]
    exact hFactor _
  calc
    (∫ ω, ‖gibbsActualFullWickCarrier N j L mass s ω q‖ ^ 2 ∂μ) =
        ∫ ω, symmetricNyquistFiberShare 2 N q ^ 2 *
          (optimalRegularityFourierWeight 2 s q *
            ‖gibbsActualNormalizedWickFourierCoefficient N j L mass ω
              (integerLatticeMode 2 N q)‖ ^ 2) ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall hpoint
    _ = _ := by
      rw [integral_const_mul, integral_const_mul]
      exact congrArg
        (fun x : ℝ => symmetricNyquistFiberShare 2 N q ^ 2 *
          (optimalRegularityFourierWeight 2 s q * x)) hCoeff

theorem gibbsActualFullWickCarrier_gaussian_integral_norm_sq_le_lattice_budget
    (N j : ℕ) [NeZero N] (L mass s : ℝ) (hL : 0 < L) (hm : 0 < mass)
    (hs : 0 < s) (hj : 0 < j) :
    let T := latticeCovarianceGJ 2 N (L / (N : ℝ)) mass
      (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm
    let μ := finiteCovarianceGaussianMeasure T
    (∫ ω, ‖gibbsActualFullWickCarrier N j L mass s ω‖ ^ 2 ∂μ) ≤
      ∑ p : FinLatticeSites 2 N,
        (gibbsSobolevWeightNN N s p : ℝ) *
          ((j.factorial : ℝ) *
            (finiteGroupConvolutionPower (gibbsMassWeightNN N L mass hm)
              (j - 1) p : ℝ)) := by
  dsimp only
  rw [gibbsActualFullWickCarrier_gaussian_integral_norm_sq_eq_modes_sum
    N j L mass s hL hm hj]
  let c (p : FinLatticeSites 2 N) : ℝ :=
    (j.factorial : ℝ) *
      (finiteGroupConvolutionPower (gibbsMassWeightNN N L mass hm)
        (j - 1) p : ℝ)
  have hc : ∀ p, 0 ≤ c p := by
    intro p
    dsimp [c]
    positivity
  simpa [c, mul_assoc] using
    (symmetricNyquistSobolev_weighted_budget_le N s hs c hc)

#print axioms gibbsActualNormalizedWickFourierCoefficient_integral_norm_sq
#print axioms gibbsActualFullWickCarrier_gaussian_integral_norm_sq_eq_modes_sum
#print axioms gibbsActualFullWickCarrier_gaussian_integral_norm_sq_le_lattice_budget

end Pphi2Clean.UpstreamLattice
