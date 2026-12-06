import AImathPPhi2Clean.GibbsGaussianPolynomialMoments
import AImathPPhi2Clean.GibbsActualEnergyL2
import Mathlib.MeasureTheory.Function.UniformIntegrable

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal

namespace Pphi2Clean

/-- A uniform finite L2 bound gives uniform integrability on a probability space. -/
theorem uniformIntegrable_of_uniform_L2
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : ι → Ω → ℝ} (hf : ∀ i, AEStronglyMeasurable (f i) μ)
    {C : ℝ≥0∞} (hC : C < ⊤) (hbound : ∀ i, eLpNorm (f i) 2 μ ≤ C) :
    UniformIntegrable f 1 μ := by
  refine ⟨hf, ?_, ⟨C.toNNReal, fun i => ?_⟩⟩
  · rw [UnifIntegrable]
    have hpow : Tendsto (fun ε : ℝ≥0∞ => ε ^ (1 / 2 : ℝ)) (𝓝 0) (𝓝 0) := by
      simpa using (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0
    have hlim : Tendsto (fun ε : ℝ≥0∞ => C * ε ^ (1 / 2 : ℝ)) (𝓝 0) (𝓝 0) := by
      simpa using ENNReal.Tendsto.mul tendsto_const_nhds (Or.inr (by simp)) hpow
        (Or.inr hC.ne)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => bot_le)
    intro ε
    refine iSup_le fun i => iSup_le fun s => iSup_le fun hs => ?_
    have hcompare := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (μ := μ.restrict s) (f := f i) (p := 1) (q := 2) (by norm_num)
      ((hf i).mono_measure Measure.restrict_le_self)
    have hnorm : eLpNorm (f i) 2 (μ.restrict s) ≤ C :=
      (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hbound i)
    have hmeasure : (μ s) ^ (1 / 2 : ℝ) ≤ ε ^ (1 / 2 : ℝ) :=
      ENNReal.rpow_le_rpow hs (by norm_num)
    norm_num [Measure.restrict_apply_univ] at hcompare
    exact hcompare.trans (mul_le_mul' hnorm hmeasure)
  · rw [ENNReal.coe_toNNReal hC.ne]
    exact (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) (hf i)).trans (hbound i)

/-- Restricting an L2 function to an event gives the Cauchy--Schwarz
L1 estimate with the square root of the event measure. -/
theorem eLpNorm_one_restrict_le_eLpNorm_two_mul_sqrt_measure
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ) (s : Set Ω) :
    eLpNorm f 1 (μ.restrict s) ≤
      eLpNorm f 2 μ * (μ s) ^ (1 / 2 : ℝ) := by
  have hcompare := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (μ := μ.restrict s) (f := f) (p := 1) (q := 2) (by norm_num)
    (hf.mono_measure Measure.restrict_le_self)
  calc
    eLpNorm f 1 (μ.restrict s) ≤
        eLpNorm f 2 (μ.restrict s) * (μ s) ^ (1 / 2 : ℝ) := by
      convert hcompare using 1; norm_num [ENNReal.toReal_ofNat]
    _ ≤ eLpNorm f 2 μ * (μ s) ^ (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right
        (eLpNorm_mono_measure _ Measure.restrict_le_self) (by positivity)

/-- The mass assigned to an event by an unnormalized nonnegative Gibbs
weight is controlled by the ambient L2 norm of the weight. -/
theorem lintegral_ofReal_restrict_le_eLpNorm_two_mul_sqrt_measure
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ)
    (hn : ∀ x, 0 ≤ f x) (s : Set Ω) :
    (∫⁻ x, ENNReal.ofReal (f x) ∂μ.restrict s) ≤
      eLpNorm f 2 μ * (μ s) ^ (1 / 2 : ℝ) := by
  calc
    (∫⁻ x, ENNReal.ofReal (f x) ∂μ.restrict s) =
        eLpNorm f 1 (μ.restrict s) := by
      symm
      rw [eLpNorm_one_eq_lintegral_enorm]
      simp_rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hn _)]
    _ ≤ eLpNorm f 2 μ * (μ s) ^ (1 / 2 : ℝ) :=
      eLpNorm_one_restrict_le_eLpNorm_two_mul_sqrt_measure hf s

/-- Normalize a nonnegative density by its partition function. -/
noncomputable def normalizedDensityMeasure {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → ℝ) (Z : ℝ) : Measure Ω :=
  (ENNReal.ofReal Z)⁻¹ • μ.withDensity (fun x => ENNReal.ofReal (f x))

/-- A positive finite partition function makes the normalized density a
probability measure. -/
theorem normalizedDensityMeasure_univ
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ} {Z : ℝ}
    (hf : Integrable f μ) (_hm : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (hZ : 0 < Z) (hpartition : (∫ x, f x ∂μ) = Z) :
    normalizedDensityMeasure μ f Z Set.univ = 1 := by
  rw [normalizedDensityMeasure, Measure.smul_apply, smul_eq_mul]
  have hweight :
      (μ.withDensity (fun x => ENNReal.ofReal (f x))) Set.univ = ENNReal.ofReal Z := by
    rw [show (μ.withDensity (fun x => ENNReal.ofReal (f x))) Set.univ =
        ∫⁻ x, ENNReal.ofReal (f x) ∂μ by
      simp [withDensity_apply, MeasurableSet.univ]]
    have h := (ofReal_integral_norm_eq_lintegral_enorm hf).symm
    simp_rw [← ofReal_norm, Real.norm_of_nonneg (hn _)] at h
    rw [hpartition] at h
    exact h
  rw [hweight]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hZ).ne'
    ENNReal.ofReal_ne_top

/-- Events under a normalized nonnegative density inherit the L2
Cauchy--Schwarz bound, divided by the partition function. -/
theorem normalizedDensityMeasure_event_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ} {Z : ℝ}
    (hf : Measurable f) (hn : ∀ x, 0 ≤ f x) (_hZ : 0 < Z)
    (s : Set Ω) (hs : MeasurableSet s) :
    normalizedDensityMeasure μ f Z s ≤
      (ENNReal.ofReal Z)⁻¹ *
        (eLpNorm f 2 μ * (μ s) ^ (1 / 2 : ℝ)) := by
  rw [normalizedDensityMeasure, Measure.smul_apply, smul_eq_mul,
    withDensity_apply _ hs]
  change (ENNReal.ofReal Z)⁻¹ *
    (∫⁻ x, ENNReal.ofReal (f x) ∂μ.restrict s) ≤ _
  exact mul_le_mul_of_nonneg_left
    (lintegral_ofReal_restrict_le_eLpNorm_two_mul_sqrt_measure
      hf.aestronglyMeasurable hn s) (by positivity)

#print axioms eLpNorm_one_restrict_le_eLpNorm_two_mul_sqrt_measure
#print axioms lintegral_ofReal_restrict_le_eLpNorm_two_mul_sqrt_measure
#print axioms normalizedDensityMeasure_univ
#print axioms normalizedDensityMeasure_event_le

namespace UpstreamLattice
open Pphi2Clean.Continuum Pphi2Clean.GaussianField

/-- Actual lattice Gibbs weights, evaluated on the common oriented Gaussian sampler. -/
def gibbsActualSharedWeight (k : ℕ) (a : Fin (k + 1) → ℝ) (L mass : ℝ)
    (r : ℕ → ℕ) (n : ℕ) (z : ℕ → ℝ) : ℝ :=
  Real.exp (-gibbsMaskedPolynomialEnergy (n + 1) k (fun i => a i.castSucc)
    (a (Fin.last k)) L mass 1
    (gibbsOrientedSiteSample (n + 1) (r n) L mass z))

theorem gibbsActualSharedWeight_measurable (k : ℕ) (a : Fin (k + 1) → ℝ)
    (L mass : ℝ) (r : ℕ → ℕ) (n : ℕ) :
    Measurable (gibbsActualSharedWeight k a L mass r n) := by
  exact ((gibbsMaskedPolynomialEnergy_measurable ..).comp
    (gibbsOrientedSiteSample_measurable ..)).neg.exp

/-- The exact sampler marginal transfers the unconditional squared weight bound. -/
theorem gibbsActualSharedWeight_sq_bound (k : ℕ) (hk : 2 ≤ k) (he : Even k)
    (a : Fin (k + 1) → ℝ) (ha : 0 < a (Fin.last k))
    (L mass : ℝ) (hL : 0 < L) (hm : 0 < mass)
    (r : ℕ → ℕ) (hr : ∀ n, 2 * r n < n + 1) :
    ∃ K : ℝ≥0∞, K < ⊤ ∧ ∀ n,
      (∫⁻ z, ENNReal.ofReal ((gibbsActualSharedWeight k a L mass r n z) ^ 2)
        ∂gaussianNoiseMeasure 1) ≤ K := by
  obtain ⟨K, hK, hbound⟩ := gibbsActualEnergy_weightSq k hk he a ha L mass hL hm
  refine ⟨K, hK, fun n => ?_⟩
  let V := gibbsMaskedPolynomialEnergy (n + 1) k (fun i => a i.castSucc)
    (a (Fin.last k)) L mass 1
  have hV : Measurable V := gibbsMaskedPolynomialEnergy_measurable ..
  have hmap := gibbsOrientedSiteSample_map (n + 1) (r n) (hr n) L mass hL hm
  have heq := lintegral_map (μ := gaussianNoiseMeasure 1) (hV.neg.exp.pow_const 2).ennreal_ofReal
    (gibbsOrientedSiteSample_measurable (n + 1) (r n) L mass)
  rw [hmap] at heq
  exact heq.symm.le.trans (hbound (n + 1))

/-- Unconditional uniform integrability of the actual periodic lattice Gibbs weights. -/
theorem gibbsActualSharedWeight_uniformIntegrable (k : ℕ) (hk : 2 ≤ k) (he : Even k)
    (a : Fin (k + 1) → ℝ) (ha : 0 < a (Fin.last k))
    (L mass : ℝ) (hL : 0 < L) (hm : 0 < mass)
    (r : ℕ → ℕ) (hr : ∀ n, 2 * r n < n + 1) :
    UniformIntegrable (gibbsActualSharedWeight k a L mass r) 1 (gaussianNoiseMeasure 1) := by
  obtain ⟨K, hK, hbound⟩ := gibbsActualSharedWeight_sq_bound k hk he a ha L mass hL hm r hr
  apply uniformIntegrable_of_uniform_L2
    (fun n => (gibbsActualSharedWeight_measurable k a L mass r n).aestronglyMeasurable)
    (C := K ^ (1 / 2 : ℝ)) (by finiteness)
  intro n
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
  simp only [ENNReal.toReal_ofNat, Real.enorm_eq_ofReal_abs]
  simp_rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  exact ENNReal.rpow_le_rpow (hbound n) (by norm_num)

end UpstreamLattice
end Pphi2Clean

#print axioms Pphi2Clean.uniformIntegrable_of_uniform_L2
#print axioms Pphi2Clean.UpstreamLattice.gibbsActualSharedWeight_sq_bound
#print axioms Pphi2Clean.UpstreamLattice.gibbsActualSharedWeight_uniformIntegrable
