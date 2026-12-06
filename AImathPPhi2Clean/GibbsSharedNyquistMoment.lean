import AImathPPhi2Clean.GibbsSharedNyquistCoordinates

noncomputable section
open MeasureTheory
namespace Pphi2Clean.UpstreamLattice
open Pphi2Clean.Continuum Pphi2Clean.GaussianField

def gibbsNyquistMomentMajorant (s L mass : ℝ) (q : Fin 2 → ℤ) : ℝ :=
  optimalRegularityFourierWeight 2 s q /
    (L ^ 2 * (mass ^ 2 + 16 / L ^ 2 * ∑ i, (q i : ℝ) ^ 2))

theorem gibbsNyquistMomentMajorant_summable (s L mass : ℝ)
    (hs : 0 < s) (hL : 0 < L) (hm : 0 < mass) :
    Summable (gibbsNyquistMomentMajorant s L mass) := by
  have h := optimalRegularity_resolvent_weight_summable 2 (by decide) s mass (16 / L^2)
    hm (by positivity) (by norm_num; exact hs)
  have he : (fun q : Fin 2 → ℤ => optimalRegularityFourierWeight 2 s q /
      (mass ^ 2 + 16 / L ^ 2 * ∑ i, (q i : ℝ) ^ 2) / L ^ 2) =
      gibbsNyquistMomentMajorant s L mass := by
    funext q
    unfold gibbsNyquistMomentMajorant
    rw [div_div, mul_comm]
  rw [← he]
  exact h.div_const _

private theorem probe_measurable (N : ℕ) [NeZero N] (p : FinLatticeSites 2 N) (b : Bool) :
    Measurable (fun ω : WeakDual ℝ (FinLatticeField 2 N) =>
      if b then (gibbsSiteMode 2 N ω p).im else (gibbsSiteMode 2 N ω p).re) := by
  simp only [gibbsSiteMode_part_eq_probe]
  exact (measurable_pi_apply _).comp (comap_measurable _)

/-- The second-moment majorant on the shared sample uses the actual site covariance,
including the purely real self-opposite residues. -/
theorem gibbsSharedNyquist_coordinate_second_moment (N R : ℕ) [NeZero N] (hN : 2*R < N)
    (s L mass : ℝ) (hL : 0 < L) (hm : 0 < mass) (q : Fin 2 → ℤ) :
    let f := fun z => ‖gibbsSiteNyquistLift N s (gibbsOrientedSiteSample N R L mass z) q‖^2
    Integrable f (gaussianNoiseMeasure 1) ∧
      (∫ z, f z ∂gaussianNoiseMeasure 1) ≤ gibbsNyquistMomentMajorant s L mass q := by
  classical
  let X := gibbsOrientedSiteSample N R L mass
  let T := latticeCovarianceGJ 2 N (L / (N : ℝ)) mass
    (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm
  let μ := finiteCovarianceGaussianMeasure T
  let p := integerLatticeMode 2 N q
  let w := optimalRegularityFourierWeight 2 s q
  have hw : 0 ≤ w := by dsimp [w, optimalRegularityFourierWeight]; positivity
  by_cases hq : q ∈ symmetricNyquistModes 2 N
  · let t := symmetricNyquistFiberShare 2 N q
    let A (b : Bool) (ω : WeakDual ℝ (FinLatticeField 2 N)) :=
      if b then (gibbsSiteMode 2 N ω p).im else (gibbsSiteMode 2 N ω p).re
    have hA (b : Bool) : Integrable (fun ω => (A b ω)^2) μ := by
      have he : A b = fun ω => ω (gibbsSiteModeProbe 2 N p b) := by
        funext ω; exact gibbsSiteMode_part_eq_probe 2 N ω p b
      rw [he]
      have hg := finiteCovarianceGaussianMeasure_eval_hasGaussianLaw T (gibbsSiteModeProbe 2 N p b)
      simpa only [Polynomial.eval_X] using
        (gibbs_gaussian_polynomial_memLp hg Polynomial.X).integrable_sq
    have he (ω) : ‖gibbsSiteNyquistLift N s ω q‖^2 =
        (w*t^2) * ((A false ω)^2 + (A true ω)^2) := by
      change ‖optimalRegularityWeightedCoefficients 2 s (symmetricNyquistSplitCoefficients 2 N
        (symmetricNyquistLatticeCoefficient 2 N (fun y => (ω (fun z => if z = y then 1 else 0) : ℂ)))) q‖^2 = _
      simp only [optimalRegularityWeightedCoefficients, symmetricNyquistSplitCoefficients, hq, ite_true]
      change ‖(Real.sqrt w : ℂ) * ((t : ℂ) * gibbsSiteMode 2 N ω p)‖^2 = _
      rw [norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, Real.sq_sqrt hw,
        Complex.sq_norm, Complex.normSq_apply]
      simp [A, pow_two, mul_assoc]
    have hM : Measurable (fun ω => (w*t^2) * ((A false ω)^2 + (A true ω)^2)) :=
      (((probe_measurable N p false).pow_const 2).add
        ((probe_measurable N p true).pow_const 2)).const_mul _
    simp_rw [he]
    have hi := ((hA false).add (hA true)).const_mul (w*t^2)
    dsimp only [μ, T] at hi
    rw [← gibbsOrientedSiteSample_map N R hN L mass hL hm] at hi
    refine ⟨hi.comp_aemeasurable (gibbsOrientedSiteSample_measurable N R L mass).aemeasurable, ?_⟩
    rw [← integral_map (gibbsOrientedSiteSample_measurable N R L mass).aemeasurable hM.aestronglyMeasurable,
      gibbsOrientedSiteSample_map N R hN L mass hL hm, integral_const_mul, integral_add (hA false) (hA true)]
    have hvar (b : Bool) : (∫ ω, (A b ω)^2 ∂μ) =
        (if p = -p then if b then 0 else 1 else (1 : ℝ)/2) *
          (L⁻¹ ^ 2 * (fixedVolumeMassSymbolReal 2 N L mass p)⁻¹) := by
      simpa only [A, μ, T, pow_two, ite_true] using
        gibbsActualSiteMode_covariance_same 2 N L mass hL hm p b b
    rw [hvar false, hvar true]
    have hs := fixedVolumeMassSymbolReal_ge_signed_mode 2 N L mass hL q hq
    have hd : 0 < mass^2 + 16/L^2 * ∑ i : Fin 2, (q i : ℝ)^2 := by positivity
    have hp : 0 < fixedVolumeMassSymbolReal 2 N L mass p :=
      fixedVolumeMassSymbolReal_pos 2 N L mass hm p
    have ht := symmetricNyquistFiberShare_sq_le_one 2 N q hq
    have hx : 0 ≤ L⁻¹ ^ 2 * (fixedVolumeMassSymbolReal 2 N L mass p)⁻¹ := by positivity
    have ht' : t^2 ≤ 1 := ht
    have hreduce : (if p = -p then if false then 0 else 1 else (1 : ℝ)/2) *
          (L⁻¹ ^ 2 * (fixedVolumeMassSymbolReal 2 N L mass p)⁻¹) +
        (if p = -p then if true then 0 else 1 else (1 : ℝ)/2) *
          (L⁻¹ ^ 2 * (fixedVolumeMassSymbolReal 2 N L mass p)⁻¹) =
          L⁻¹ ^ 2 * (fixedVolumeMassSymbolReal 2 N L mass p)⁻¹ := by
      by_cases h : p = -p
      · simp only [if_pos h, Bool.false_eq_true, ite_false, ite_true, one_mul, zero_mul, add_zero]
      · rw [if_neg h, if_neg h]
        ring
    rw [hreduce]
    calc
      _ ≤ (w*1) * (L⁻¹ ^ 2 * (fixedVolumeMassSymbolReal 2 N L mass p)⁻¹) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht' hw) hx
      _ = w / (L^2 * fixedVolumeMassSymbolReal 2 N L mass p) := by
        rw [mul_one, div_eq_mul_inv, mul_inv, inv_pow]
      _ ≤ _ := div_le_div_of_nonneg_left hw (mul_pos (by positivity) hd)
        (mul_le_mul_of_nonneg_left hs (by positivity))
  · have he (ω) : gibbsSiteNyquistLift N s ω q = 0 := by
      change optimalRegularityWeightedCoefficients 2 s (symmetricNyquistSplitCoefficients 2 N
        (symmetricNyquistLatticeCoefficient 2 N (fun y => (ω (fun z => if z = y then 1 else 0) : ℂ)))) q = _
      simp [optimalRegularityWeightedCoefficients, symmetricNyquistSplitCoefficients, hq]
    simp only [he, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero]
    unfold gibbsNyquistMomentMajorant
    exact ⟨integrable_zero _ _ _, div_nonneg hw (by positivity)⟩

theorem gibbsSharedNyquist_coordinate_second_moment_le (N R : ℕ) [NeZero N] (hN : 2*R < N)
    (s L mass : ℝ) (hL : 0 < L) (hm : 0 < mass) (q : Fin 2 → ℤ) :
    (∫ z, ‖gibbsSiteNyquistLift N s (gibbsOrientedSiteSample N R L mass z) q‖^2
      ∂gaussianNoiseMeasure 1) ≤ gibbsNyquistMomentMajorant s L mass q :=
  (gibbsSharedNyquist_coordinate_second_moment N R hN s L mass hL hm q).2

#print axioms gibbsNyquistMomentMajorant_summable
#print axioms gibbsSharedNyquist_coordinate_second_moment
#print axioms gibbsSharedNyquist_coordinate_second_moment_le
end Pphi2Clean.UpstreamLattice
