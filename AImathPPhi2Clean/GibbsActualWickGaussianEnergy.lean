import AImathPPhi2Clean.GibbsActualWickCoordinateIntegrability
import AImathPPhi2Clean.GibbsActualSobolevCutoff

noncomputable section
open MeasureTheory
namespace Pphi2Clean.UpstreamLattice
open Pphi2Clean.Continuum

private theorem complex_norm_sq_eq_mul_star_re (z : ℂ) :
    ‖z‖ ^ 2 = (z * star z).re := by
  have hz : z * star z = (Complex.normSq z : ℂ) := by
    simpa using Complex.mul_conj z
  rw [Complex.sq_norm, hz]
  simp

/-- The real squared norm of an actual normalized Wick coefficient is the
real part of its already established complex second moment. -/
theorem gibbsActualNormalizedWickFourierCutoffErrorCoefficient_integral_norm_sq
    (N j R : ℕ) [NeZero N] (L mass : ℝ) (hL : 0 < L) (hm : 0 < mass)
    (q : FinLatticeSites 2 N) (hj : 0 < j) :
    let T := latticeCovarianceGJ 2 N (L / (N : ℝ)) mass
      (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm
    let μ := finiteCovarianceGaussianMeasure T
    (∫ ω, ‖gibbsActualNormalizedWickFourierCutoffErrorCoefficient
      N j R L mass ω q‖ ^ 2 ∂μ) =
      (j.factorial : ℝ) *
        ((finiteGroupConvolutionPower (gibbsMassWeightNN N L mass hm)
            (j - 1) q : ℝ) -
         (finiteGroupConvolutionPower
            (gibbsMassWeightNNCoarse N R L mass hm) (j - 1) q : ℝ)) := by
  dsimp only
  let T := latticeCovarianceGJ 2 N (L / (N : ℝ)) mass
    (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm
  let μ := finiteCovarianceGaussianMeasure T
  let Z (ω : WeakDual ℝ (FinLatticeField 2 N)) :=
    gibbsActualNormalizedWickFourierCutoffErrorCoefficient N j R L mass ω q
  have hZ : Integrable (fun ω => Z ω * star (Z ω)) μ := by
    exact gibbsActualNormalizedWickFourierCutoffErrorCoefficient_mul_star_integrable
      N j R L mass hL hm q
  have hNorm : Integrable (fun ω => ‖Z ω‖ ^ 2) μ := by
    have h := hZ.norm
    have heq (ω : WeakDual ℝ (FinLatticeField 2 N)) :
        ‖Z ω * star (Z ω)‖ = ‖Z ω‖ ^ 2 := by
      simp only [norm_mul, norm_star]
      ring
    exact h.congr (Filter.Eventually.of_forall heq)
  have hpoint (ω : WeakDual ℝ (FinLatticeField 2 N)) :
      ‖Z ω‖ ^ 2 = (Z ω * star (Z ω)).re :=
    complex_norm_sq_eq_mul_star_re (Z ω)
  have hmoment := gibbsActualNormalizedWickFourier_cutoff_error_second_moment
    N j R L mass hL hm q hj
  have hmoment' :
      (∫ ω, Z ω * star (Z ω) ∂μ) =
        (j.factorial : ℂ) *
          ((finiteGroupConvolutionPower (gibbsMassWeightNN N L mass hm)
              (j - 1) q : ℂ) -
           (finiteGroupConvolutionPower
              (gibbsMassWeightNNCoarse N R L mass hm) (j - 1) q : ℂ)) := by
    simpa [Z, T, μ] using hmoment
  calc
    (∫ ω, ‖Z ω‖ ^ 2 ∂μ) =
        ∫ ω, (Z ω * star (Z ω)).re ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall hpoint
    _ = (∫ ω, Z ω * star (Z ω) ∂μ).re := integral_re hZ
    _ = _ := by
      rw [hmoment']
      simp

/-- Exact expected squared carrier norm as the finite sum of Sobolev-weighted
Nyquist shares of the actual Wick-coefficient variances. -/
theorem gibbsActualWickCutoffErrorCarrier_gaussian_integral_norm_sq_eq_variance_sum
    (N j R : ℕ) [NeZero N] (L mass s : ℝ)
    (hL : 0 < L) (hm : 0 < mass) (hj : 0 < j) :
    let T := latticeCovarianceGJ 2 N (L / (N : ℝ)) mass
      (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm
    let μ := finiteCovarianceGaussianMeasure T
    (∫ ω, ‖gibbsActualWickCutoffErrorCarrier N j R L mass s ω‖ ^ 2 ∂μ) =
      (symmetricNyquistModes 2 N).sum (fun q =>
        ‖(Real.sqrt (optimalRegularityFourierWeight 2 s q) : ℂ) *
          (symmetricNyquistFiberShare 2 N q : ℂ)‖ ^ 2 *
          ((j.factorial : ℝ) *
            ((finiteGroupConvolutionPower (gibbsMassWeightNN N L mass hm)
                (j - 1) (integerLatticeMode 2 N q) : ℝ) -
             (finiteGroupConvolutionPower
                (gibbsMassWeightNNCoarse N R L mass hm) (j - 1)
                (integerLatticeMode 2 N q) : ℝ)))) := by
  dsimp only
  let T := latticeCovarianceGJ 2 N (L / (N : ℝ)) mass
    (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm
  let μ := finiteCovarianceGaussianMeasure T
  rw [gibbsActualWickCutoffErrorCarrier_gaussian_integral_norm_sq_eq_modes_sum
    N j R L mass s hL hm]
  apply Finset.sum_congr rfl
  intro q hq
  let qLat := integerLatticeMode 2 N q
  let a : ℂ := (Real.sqrt (optimalRegularityFourierWeight 2 s q) : ℂ) *
    (symmetricNyquistFiberShare 2 N q : ℂ)
  let Z (ω : WeakDual ℝ (FinLatticeField 2 N)) :=
    gibbsActualNormalizedWickFourierCutoffErrorCoefficient N j R L mass ω qLat
  have hZ : Integrable (fun ω => Z ω * star (Z ω)) μ := by
    exact gibbsActualNormalizedWickFourierCutoffErrorCoefficient_mul_star_integrable
      N j R L mass hL hm qLat
  have hNorm : Integrable (fun ω => ‖Z ω‖ ^ 2) μ := by
    have h := hZ.norm
    have heq (ω : WeakDual ℝ (FinLatticeField 2 N)) :
        ‖Z ω * star (Z ω)‖ = ‖Z ω‖ ^ 2 := by
      simp only [norm_mul, norm_star]
      ring
    exact h.congr (Filter.Eventually.of_forall heq)
  have hcoord (ω : WeakDual ℝ (FinLatticeField 2 N)) :
      gibbsActualWickCutoffErrorCarrier N j R L mass s ω q = a * Z ω := by
    simpa [a, Z, qLat] using
      gibbsActualWickCutoffErrorCarrier_coordinate_eq_normalized
        N j R L mass s ω q hq
  have hpoint (ω : WeakDual ℝ (FinLatticeField 2 N)) :
      ‖gibbsActualWickCutoffErrorCarrier N j R L mass s ω q‖ ^ 2 =
        ‖a‖ ^ 2 * ‖Z ω‖ ^ 2 := by
    rw [hcoord, norm_mul]
    ring
  have hmoment :=
    gibbsActualNormalizedWickFourierCutoffErrorCoefficient_integral_norm_sq
      N j R L mass hL hm qLat hj
  have hmoment' :
      (∫ ω, ‖Z ω‖ ^ 2 ∂μ) =
        (j.factorial : ℝ) *
          ((finiteGroupConvolutionPower (gibbsMassWeightNN N L mass hm)
              (j - 1) qLat : ℝ) -
           (finiteGroupConvolutionPower
              (gibbsMassWeightNNCoarse N R L mass hm) (j - 1) qLat : ℝ)) := by
    simpa [Z, T, μ] using hmoment
  calc
    (∫ ω, ‖gibbsActualWickCutoffErrorCarrier N j R L mass s ω q‖ ^ 2 ∂μ) =
        ∫ ω, ‖a‖ ^ 2 * ‖Z ω‖ ^ 2 ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall hpoint
    _ = ‖a‖ ^ 2 * ∫ ω, ‖Z ω‖ ^ 2 ∂μ := by
      rw [integral_const_mul]
    _ = _ := by rw [hmoment']

/-- The expected Gaussian carrier tail is bounded by the finite-grid
Sobolev-weighted covariance-convolution cutoff error. -/
theorem gibbsActualWickCutoffErrorCarrier_gaussian_integral_norm_sq_le_lattice_budget
    (N j R : ℕ) [NeZero N] (L mass s : ℝ)
    (hL : 0 < L) (hm : 0 < mass) (hs : 0 < s) (hj : 0 < j) :
    let T := latticeCovarianceGJ 2 N (L / (N : ℝ)) mass
      (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm
    let μ := finiteCovarianceGaussianMeasure T
    (∫ ω, ‖gibbsActualWickCutoffErrorCarrier N j R L mass s ω‖ ^ 2 ∂μ) ≤
      ∑ p : FinLatticeSites 2 N,
        (gibbsSobolevWeightNN N s p : ℝ) *
          ((j.factorial : ℝ) *
            ((finiteGroupConvolutionPower (gibbsMassWeightNN N L mass hm)
                (j - 1) p : ℝ) -
             (finiteGroupConvolutionPower
                (gibbsMassWeightNNCoarse N R L mass hm) (j - 1) p : ℝ))) := by
  dsimp only
  let T := latticeCovarianceGJ 2 N (L / (N : ℝ)) mass
    (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm
  let μ := finiteCovarianceGaussianMeasure T
  have hfactor (q : Fin 2 → ℤ) :
      ‖(Real.sqrt (optimalRegularityFourierWeight 2 s q) : ℂ) *
        (symmetricNyquistFiberShare 2 N q : ℂ)‖ ^ 2 =
        symmetricNyquistFiberShare 2 N q ^ 2 *
          optimalRegularityFourierWeight 2 s q := by
    have hw : 0 ≤ optimalRegularityFourierWeight 2 s q := by
      dsimp [optimalRegularityFourierWeight]
      positivity
    have ht : 0 ≤ symmetricNyquistFiberShare 2 N q := by
      unfold symmetricNyquistFiberShare
      positivity
    calc
      _ = Real.sqrt (optimalRegularityFourierWeight 2 s q) ^ 2 *
          symmetricNyquistFiberShare 2 N q ^ 2 := by
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg ht]
        ring
      _ = optimalRegularityFourierWeight 2 s q *
          symmetricNyquistFiberShare 2 N q ^ 2 := by
        rw [Real.sq_sqrt hw]
      _ = _ := by ring
  calc
    (∫ ω, ‖gibbsActualWickCutoffErrorCarrier N j R L mass s ω‖ ^ 2 ∂μ) =
        (symmetricNyquistModes 2 N).sum (fun q =>
          ‖(Real.sqrt (optimalRegularityFourierWeight 2 s q) : ℂ) *
            (symmetricNyquistFiberShare 2 N q : ℂ)‖ ^ 2 *
            ((j.factorial : ℝ) *
              ((finiteGroupConvolutionPower (gibbsMassWeightNN N L mass hm)
                  (j - 1) (integerLatticeMode 2 N q) : ℝ) -
               (finiteGroupConvolutionPower
                  (gibbsMassWeightNNCoarse N R L mass hm) (j - 1)
                  (integerLatticeMode 2 N q) : ℝ)))) :=
      gibbsActualWickCutoffErrorCarrier_gaussian_integral_norm_sq_eq_variance_sum
        N j R L mass s hL hm hj
    _ = (symmetricNyquistModes 2 N).sum (fun q =>
          symmetricNyquistFiberShare 2 N q ^ 2 *
            (optimalRegularityFourierWeight 2 s q *
              ((j.factorial : ℝ) *
                ((finiteGroupConvolutionPower (gibbsMassWeightNN N L mass hm)
                    (j - 1) (integerLatticeMode 2 N q) : ℝ) -
                 (finiteGroupConvolutionPower
                    (gibbsMassWeightNNCoarse N R L mass hm) (j - 1)
                    (integerLatticeMode 2 N q) : ℝ))))) := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [hfactor]
      ring
    _ ≤ _ := gibbsActualWickNyquistVariance_mass_budget_le
      N j R L mass s hm hs hj

/- One Young exponent sequence gives a Gaussian carrier-tail bound that is
uniform in the lattice size and cutoff radius. -/
theorem gibbsActualWickCutoffErrorCarrier_gaussian_uniform_tail_bound
    (j : ℕ) (L mass s : ℝ) (hL : 0 < L) (hm : 0 < mass)
    (hs : 0 < s) (hj : 2 ≤ j) :
    ∃ u p q : ℝ, ∃ exponents : ℕ → ℝ, ∃ hu : 1 < u,
      1 < p ∧ 1 < q ∧ exponents 0 = u ∧
      (∀ k, k < j - 1 →
        1 < exponents k ∧ exponents k < exponents (k + 1) ∧
        u < exponents (k + 1) ∧
        (exponents k)⁻¹ + u⁻¹ = 1 + (exponents (k + 1))⁻¹) ∧
      ∀ (N : ℕ) [NeZero N] (R : ℕ),
        let T := latticeCovarianceGJ 2 N (L / (N : ℝ)) mass
          (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm
        let μ := finiteCovarianceGaussianMeasure T
        (∫ ω, ‖gibbsActualWickCutoffErrorCarrier N j R L mass s ω‖ ^ 2 ∂μ) ≤
          (j.factorial : ℝ) *
            (↑((finiteGroupCutoffErrorCoefficient
              (gibbsActualKernelFullBudget L mass u hL hm hu) u exponents (j - 1) *
              (gibbsActualKernelTailBudget L mass u R hL hm hu) ^
                (exponents (j - 1) / u)) ^ (1 / exponents (j - 1)) *
            (gibbsSobolevWeightShellBudget (s * q)) ^ (1 / q)) : ℝ) := by
  obtain ⟨u, p, q, exponents, hu, hp, hq, he0, hsteps, hcutoff⟩ :=
    gibbsActualSobolevCutoffWeighted_power_bound_uniform j L mass s hL hm hs hj
  refine ⟨u, p, q, exponents, hu, hp, hq, he0, hsteps, ?_⟩
  intro N hN R
  haveI : NeZero N := hN
  dsimp only
  let T := latticeCovarianceGJ 2 N (L / (N : ℝ)) mass
    (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm
  let μ := finiteCovarianceGaussianMeasure T
  calc
    (∫ ω, ‖gibbsActualWickCutoffErrorCarrier N j R L mass s ω‖ ^ 2 ∂μ) ≤
        ∑ x : FinLatticeSites 2 N,
          (gibbsSobolevWeightNN N s x : ℝ) *
            ((j.factorial : ℝ) *
              ((finiteGroupConvolutionPower (gibbsMassWeightNN N L mass hm)
                  (j - 1) x : ℝ) -
               (finiteGroupConvolutionPower
                  (gibbsMassWeightNNCoarse N R L mass hm) (j - 1) x : ℝ))) :=
      gibbsActualWickCutoffErrorCarrier_gaussian_integral_norm_sq_le_lattice_budget
        N j R L mass s hL hm hs (by omega)
    _ = (j.factorial : ℝ) *
        (↑(∑ x : FinLatticeSites 2 N,
          (finiteGroupConvolutionPower (gibbsMassWeightNN N L mass hm) (j - 1) x -
            finiteGroupConvolutionPower (gibbsMassWeightNNCoarse N R L mass hm) (j - 1) x) *
              gibbsSobolevWeightNN N s x) : ℝ) := by
      rw [NNReal.coe_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      have hmono :
          finiteGroupConvolutionPower (gibbsMassWeightNNCoarse N R L mass hm)
              (j - 1) x ≤
            finiteGroupConvolutionPower (gibbsMassWeightNN N L mass hm)
              (j - 1) x :=
        Pphi2Clean.finiteGroupConvolutionPower_mono
          (gibbsMassWeightNNCoarse N R L mass hm)
          (gibbsMassWeightNN N L mass hm)
          (gibbsMassWeightNNCoarse_le N R L mass hm) (j - 1) x
      simp only [NNReal.coe_mul, NNReal.coe_sub hmono]
      ring
    _ ≤ (j.factorial : ℝ) *
        (↑((finiteGroupCutoffErrorCoefficient
            (gibbsActualKernelFullBudget L mass u hL hm hu) u exponents (j - 1) *
            (gibbsActualKernelTailBudget L mass u R hL hm hu) ^
              (exponents (j - 1) / u)) ^ (1 / exponents (j - 1)) *
          (gibbsSobolevWeightShellBudget (s * q)) ^ (1 / q)) : ℝ) := by
      have hcutoffR :
          (↑(∑ x : FinLatticeSites 2 N,
            (finiteGroupConvolutionPower (gibbsMassWeightNN N L mass hm) (j - 1) x -
              finiteGroupConvolutionPower (gibbsMassWeightNNCoarse N R L mass hm)
                (j - 1) x) * gibbsSobolevWeightNN N s x) : ℝ) ≤
          (↑((finiteGroupCutoffErrorCoefficient
                (gibbsActualKernelFullBudget L mass u hL hm hu) u exponents (j - 1) *
              (gibbsActualKernelTailBudget L mass u R hL hm hu) ^
                (exponents (j - 1) / u)) ^ (1 / exponents (j - 1)) *
              (gibbsSobolevWeightShellBudget (s * q)) ^ (1 / q)) : ℝ) :=
        NNReal.coe_le_coe.mpr (hcutoff N R)
      exact mul_le_mul_of_nonneg_left hcutoffR (by positivity)

#print axioms gibbsActualWickCutoffErrorCarrier_gaussian_uniform_tail_bound
#print axioms complex_norm_sq_eq_mul_star_re
#print axioms gibbsActualNormalizedWickFourierCutoffErrorCoefficient_integral_norm_sq
#print axioms gibbsActualWickCutoffErrorCarrier_gaussian_integral_norm_sq_eq_variance_sum
#print axioms gibbsActualWickCutoffErrorCarrier_gaussian_integral_norm_sq_le_lattice_budget

end Pphi2Clean.UpstreamLattice
