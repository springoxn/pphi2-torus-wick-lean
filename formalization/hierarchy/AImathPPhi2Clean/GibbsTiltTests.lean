import AImathPPhi2Clean.GibbsDensityVitali
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Pphi2Clean

theorem gibbsNormalizedTest_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {w f : ℕ → Ω → ℝ} {v g : Ω → ℝ}
    (hui : UniformIntegrable w 1 μ) (hw : TendstoInMeasure μ w atTop v)
    (hf : TendstoInMeasure μ f atTop g) (hm : ∀ n, AEStronglyMeasurable (f n) μ)
    {C : ℝ} (hb : ∀ n x, ‖f n x‖ ≤ C) (hz : (∫ x, v x ∂μ) ≠ 0) :
    Tendsto (fun n ↦ (∫ x, w n x * f n x ∂μ) / (∫ x, w n x ∂μ)) atTop
      (𝓝 ((∫ x, v x * g x ∂μ) / (∫ x, v x ∂μ))) := by
  refine Tendsto.div ?_ (gibbsPartition_tendsto hui hw) hz
  have hi : Integrable v μ := hui.integrable_of_tendstoInMeasure hw
  have hn (n : ℕ) : Integrable (w n) μ := by
    obtain ⟨B, hB⟩ := hui.2.2
    exact memLp_one_iff_integrable.mp ⟨hui.1 n, lt_of_le_of_lt (hB n) ENNReal.coe_lt_top⟩
  have hdom (u : Ω → ℝ) (n : ℕ) (x : Ω) : ‖u x * f n x‖ ≤ ‖u x‖ * C := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb n x) (norm_nonneg _)
  have hiMul (u : Ω → ℝ) (hu : Integrable u μ) (n : ℕ) :
      Integrable (fun x ↦ u x * f n x) μ :=
    (hu.norm.mul_const C).mono' (hu.aestronglyMeasurable.mul (hm n)) (ae_of_all _ (hdom u n))
  have hnorm : Tendsto (fun n ↦ ∫ x, ‖w n x - v x‖ ∂μ) atTop (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (gibbsDensity_tendsto_L1 hui hw)
    convert h using 1
    · funext n
      change (∫ x, ‖(w n - v) x‖ ∂μ) = (eLpNorm (w n - v) 1 μ).toReal
      rw [eLpNorm_one_eq_lintegral_enorm,
        ← ofReal_integral_norm_eq_lintegral_enorm ((hn n).sub hi),
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
    · simp
  have herr : Tendsto (fun n ↦ ∫ x, ((w n - v) x) * f n x ∂μ) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hnorm.mul_const C)
    · exact fun _ ↦ norm_nonneg _
    · intro n
      change ‖∫ x, (w n - v) x * f n x ∂μ‖ ≤ (∫ x, ‖(w n - v) x‖ ∂μ) * C
      rw [← integral_mul_const]
      exact norm_integral_le_of_norm_le (((hn n).sub hi).norm.mul_const C)
        (ae_of_all _ (hdom (w n - v) n))
  have hfixed : Tendsto (fun n ↦ ∫ x, v x * f n x ∂μ) atTop (𝓝 (∫ x, v x * g x ∂μ)) := by
    refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
    obtain ⟨ms, _, hms⟩ := (hf.comp hns).exists_seq_tendsto_ae
    refine ⟨ms, tendsto_integral_of_dominated_convergence (fun x ↦ ‖v x‖ * C)
      (fun n ↦ hi.aestronglyMeasurable.mul (hm (ns (ms n)))) (hi.norm.mul_const C)
      (fun n ↦ ae_of_all _ (hdom v (ns (ms n)))) ?_⟩
    filter_upwards [hms] with x hx
    exact tendsto_const_nhds.mul hx
  convert herr.add hfixed using 1
  · funext n
    rw [← integral_add (hiMul _ ((hn n).sub hi) n) (hiMul _ hi n)]
    congr 1
    funext x
    simp only [Pi.sub_apply]
    ring
  · simp

#check gibbsNormalizedTest_tendsto
#print axioms gibbsNormalizedTest_tendsto

end Pphi2Clean
