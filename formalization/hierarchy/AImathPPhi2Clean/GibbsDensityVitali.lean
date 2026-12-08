import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Pphi2Clean

/-- Vitali for the unnormalized densities on the common probability space. -/
theorem gibbsDensity_tendsto_L1 {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {w : ℕ → Ω → ℝ} {v : Ω → ℝ}
    (hui : UniformIntegrable w 1 μ) (hw : TendstoInMeasure μ w atTop v) :
    Tendsto (fun n ↦ eLpNorm (w n - v) 1 μ) atTop (𝓝 0) :=
  tendsto_Lp_finite_of_tendstoInMeasure (by norm_num) (by simp)
    hui.1 (hui.memLp_of_tendstoInMeasure hw) hui.2.1 hw

/-- The partition functions converge as a consequence of density convergence. -/
theorem gibbsPartition_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {w : ℕ → Ω → ℝ} {v : Ω → ℝ}
    (hui : UniformIntegrable w 1 μ) (hw : TendstoInMeasure μ w atTop v) :
    Tendsto (fun n ↦ ∫ x, w n x ∂μ) atTop (𝓝 (∫ x, v x ∂μ)) := by
  have hi : Integrable v μ := hui.integrable_of_tendstoInMeasure hw
  have hn (n : ℕ) : Integrable (w n) μ := by
    obtain ⟨C, hC⟩ := hui.2.2
    exact memLp_one_iff_integrable.mp ⟨hui.1 n, lt_of_le_of_lt (hC n) ENNReal.coe_lt_top⟩
  rw [tendsto_iff_dist_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top |>.comp (gibbsDensity_tendsto_L1 hui hw))
  · intro n
    exact dist_nonneg
  · intro n
    simp only [Function.comp_apply, Real.dist_eq]
    rw [← integral_sub (hn n) hi, eLpNorm_one_eq_lintegral_enorm,
      ← ofReal_integral_norm_eq_lintegral_enorm ((hn n).sub hi),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using
      (norm_integral_le_integral_norm (μ := μ) (w n - v))

#check gibbsDensity_tendsto_L1
#check gibbsPartition_tendsto
#print axioms gibbsDensity_tendsto_L1
#print axioms gibbsPartition_tendsto

end Pphi2Clean
