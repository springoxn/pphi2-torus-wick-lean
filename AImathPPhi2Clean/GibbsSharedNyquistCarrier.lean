import AImathPPhi2Clean.GibbsSharedNyquistMoment

noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal
namespace Pphi2Clean.UpstreamLattice
open Pphi2Clean.Continuum Pphi2Clean.GaussianField

theorem gibbsSharedTorusCoefficient_continuous (s L mass : ℝ) (q : Fin 2 → ℤ) :
    Continuous (gibbsSharedTorusCoefficient s L mass q) := by
  let p := gibbsNoiseRepresentative q
  let σ := gibbsResolvedTorusAmplitude 2 L mass p
  let w (z : ℕ → ℝ) : ℂ := ⟨σ false * z (2 * gibbsResolvedNoiseIndex p false),
    σ true * z (2 * gibbsResolvedNoiseIndex p true)⟩
  have hw : Continuous w := by
    have he (z) : w z = (↑(σ false * z (2 * gibbsResolvedNoiseIndex p false)) : ℂ) +
        (↑(σ true * z (2 * gibbsResolvedNoiseIndex p true)) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [w, Complex.mul_re, Complex.mul_im]
    rw [show w = _ from funext he]
    fun_prop
  change Continuous (fun z => (Real.sqrt (optimalRegularityFourierWeight 2 s q) : ℂ) *
    (if decide (p ≠ q) then star (w z) else w z))
  by_cases h : p = q
  · have hd : ¬(decide (p ≠ q) = true) := by simp [h]
    simp only [if_neg hd]
    exact continuous_const.mul hw
  · have hd : decide (p ≠ q) = true := decide_eq_true h
    simp only [hd, if_true]
    exact continuous_const.mul (continuous_star.comp hw)

theorem gibbsSharedTorusCoefficient_lintegral_le (k : ℕ) (s L mass : ℝ)
    (hL : 0 < L) (hm : 0 < mass) (q : Fin 2 → ℤ) :
    (∫⁻ z, ENNReal.ofReal (‖gibbsSharedTorusCoefficient s L mass q z‖ ^ 2)
      ∂gaussianNoiseMeasure 1) ≤ ENNReal.ofReal (gibbsNyquistMomentMajorant s L mass q) := by
  let μ := gaussianNoiseMeasure 1
  let R n := gibbsSharedCutoffRadius k n
  let X (n : ℕ) (z : ℕ → ℝ) := ‖gibbsSiteNyquistLift (n+1) s
    (gibbsOrientedSiteSample (n+1) (R n) L mass z) q‖ ^ 2
  obtain ⟨_, hR, _⟩ := gibbsSharedCutoffRadius_spec k
  have hN (n : ℕ) : 2 * R n < n+1 := by have h := hR n; change 4 * R n < n+1 at h; omega
  have hX (n : ℕ) := gibbsSharedNyquist_coordinate_second_moment (n+1) (R n) (hN n) s L mass hL hm q
  have he : ∀ᵐ z ∂μ, liminf (fun n => ENNReal.ofReal (X n z)) atTop =
      ENNReal.ofReal (‖gibbsSharedTorusCoefficient s L mass q z‖ ^ 2) := by
    filter_upwards [gibbsSharedNyquist_coordinate_tendsto_ae k s L mass hL hm q] with z hz
    exact ((ENNReal.continuous_ofReal.tendsto _).comp (hz.norm.pow 2)).liminf_eq
  rw [← lintegral_congr_ae he]
  refine (lintegral_liminf_le' (fun n => (hX n).1.aemeasurable.ennreal_ofReal)).trans ?_
  apply liminf_le_of_frequently_le'
  exact (Eventually.of_forall fun n => by
    rw [← ofReal_integral_eq_lintegral_ofReal (hX n).1 (Eventually.of_forall fun z => by dsimp [X]; positivity)]
    exact ENNReal.ofReal_le_ofReal (hX n).2).frequently

/-- The continuum coefficients on the Wick-energy coupling have square-summable weights. -/
theorem gibbsSharedTorusCoefficient_memℓp_ae (k : ℕ) (s L mass : ℝ)
    (hs : 0 < s) (hL : 0 < L) (hm : 0 < mass) :
    ∀ᵐ z ∂gaussianNoiseMeasure 1, Memℓp (fun q => gibbsSharedTorusCoefficient s L mass q z) 2 := by
  let Y (q : Fin 2 → ℤ) (z : ℕ → ℝ) := ENNReal.ofReal (‖gibbsSharedTorusCoefficient s L mass q z‖ ^ 2)
  have hY (q : Fin 2 → ℤ) : Measurable (Y q) :=
    ((gibbsSharedTorusCoefficient_continuous s L mass q).norm.pow 2).measurable.ennreal_ofReal
  have hsum : (∫⁻ z, ∑' q, Y q z ∂gaussianNoiseMeasure 1) < ∞ := by
    rw [lintegral_tsum fun q => (hY q).aemeasurable]
    exact (ENNReal.tsum_le_tsum (gibbsSharedTorusCoefficient_lintegral_le k s L mass hL hm)).trans_lt
      (gibbsNyquistMomentMajorant_summable s L mass hs hL hm).tsum_ofReal_lt_top
  filter_upwards [ae_lt_top (Measurable.tsum hY) hsum.ne] with z hz
  apply (memℓp_gen_iff (p := 2) (by norm_num)).mpr
  simpa [Y, Real.rpow_two] using (ENNReal.summable_toReal hz.ne)

#print axioms gibbsSharedTorusCoefficient_lintegral_le
#print axioms gibbsSharedTorusCoefficient_memℓp_ae

/-- Use the zero vector on the exceptional set where the coefficient energy is infinite. -/
def gibbsSharedTorusField (s L mass : ℝ) (z : ℕ → ℝ) : OptimalRegularityFourierCompletion 2 := by
  classical
  exact if h : Memℓp (fun q => gibbsSharedTorusCoefficient s L mass q z) 2 then ⟨_, h⟩ else 0

theorem gibbsSharedTorusField_coordinate_ae (k : ℕ) (s L mass : ℝ)
    (hs : 0 < s) (hL : 0 < L) (hm : 0 < mass) :
    ∀ᵐ z ∂gaussianNoiseMeasure 1, ∀ q,
      gibbsSharedTorusField s L mass z q = gibbsSharedTorusCoefficient s L mass q z := by
  filter_upwards [gibbsSharedTorusCoefficient_memℓp_ae k s L mass hs hL hm] with z hz q
  simp [gibbsSharedTorusField, dif_pos hz]

theorem gibbsSharedTorusField_aemeasurable (k : ℕ) (s L mass : ℝ)
    (hs : 0 < s) (hL : 0 < L) (hm : 0 < mass) :
    AEMeasurable (gibbsSharedTorusField s L mass) (gaussianNoiseMeasure 1) := by
  classical
  let P (K : Finset (Fin 2 → ℤ)) (z : ℕ → ℝ) : OptimalRegularityFourierCompletion 2 :=
    ∑ q ∈ K, lp.single 2 q (gibbsSharedTorusCoefficient s L mass q z)
  have hP (K) : Continuous (P K) := by
    apply continuous_finsetSum
    intro q _
    exact (lp.isometry_single (p := 2) (E := fun _ : Fin 2 → ℤ => ℂ) q).continuous.comp
      (gibbsSharedTorusCoefficient_continuous s L mass q)
  apply aemeasurable_of_tendsto_metrizable_ae (f := P) atTop (fun K => (hP K).measurable.aemeasurable)
  filter_upwards [gibbsSharedTorusField_coordinate_ae k s L mass hs hL hm] with z hz
  have hsum := lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤)
    (gibbsSharedTorusField s L mass z)
  simpa only [HasSum, SummationFilter.unconditional, P, hz] using hsum

#print axioms gibbsSharedTorusField_coordinate_ae
#print axioms gibbsSharedTorusField_aemeasurable
end Pphi2Clean.UpstreamLattice
