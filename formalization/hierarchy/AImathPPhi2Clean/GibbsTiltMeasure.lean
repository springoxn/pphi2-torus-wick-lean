import AImathPPhi2Clean.GibbsTiltTests
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Pphi2Clean

noncomputable def gibbsTiltLaw {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (μ : Measure Ω) (w : Ω → ℝ) (X : Ω → E) (hX : Measurable X)
    (hw : Integrable w μ) (hn : ∀ x, 0 ≤ w x) (hz : 0 < ∫ x, w x ∂μ) :
    ProbabilityMeasure E := by
  let ν := μ.withDensity (fun x ↦ ENNReal.ofReal (w x))
  have ht : ν Set.univ = ENNReal.ofReal (∫ x, w x ∂μ) := by
    rw [show ν Set.univ = (∫⁻ x, ENNReal.ofReal (w x) ∂μ) by
      simp [ν, withDensity_apply, MeasurableSet.univ]]
    have h := (ofReal_integral_norm_eq_lintegral_enorm hw).symm
    simp_rw [← ofReal_norm, Real.norm_of_nonneg (hn _)] at h
    exact h
  refine ⟨(ENNReal.ofReal (∫ x, w x ∂μ))⁻¹ • ν.map X, ⟨?_⟩⟩
  rw [Measure.smul_apply, Measure.map_apply hX MeasurableSet.univ, Set.preimage_univ, ht,
    smul_eq_mul, ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top]

theorem integral_gibbsTiltLaw {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (μ : Measure Ω) (w : Ω → ℝ) (X : Ω → E) (hX : Measurable X)
    (hw : Integrable w μ) (hm : Measurable w) (hn : ∀ x, 0 ≤ w x)
    (hz : 0 < ∫ x, w x ∂μ) (f : E → ℝ) (hf : StronglyMeasurable f) :
    (∫ x, f x ∂(gibbsTiltLaw μ w X hX hw hn hz : Measure E)) =
      (∫ x, w x * f (X x) ∂μ) / (∫ x, w x ∂μ) := by
  change (∫ x, f x ∂((ENNReal.ofReal (∫ x, w x ∂μ))⁻¹ •
      (μ.withDensity (fun x ↦ ENNReal.ofReal (w x))).map X)) = _
  rw [integral_smul_measure, integral_map hX.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (f := fun x ↦ ENNReal.ofReal (w x)) (ENNReal.measurable_ofReal.comp hm)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofReal hz.le, ENNReal.toReal_ofReal (hn _),
    smul_eq_mul, div_eq_mul_inv, mul_comm]

theorem gibbsTiltLaw_tendsto {Ω E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure Ω} [IsFiniteMeasure μ]
    {w : ℕ → Ω → ℝ} {v : Ω → ℝ} {X : ℕ → Ω → E} {Y : Ω → E}
    (hX : ∀ n, Measurable (X n)) (hY : Measurable Y)
    (hm : ∀ n, Measurable (w n)) (hvm : Measurable v)
    (hn : ∀ n x, 0 ≤ w n x) (hvn : ∀ x, 0 ≤ v x)
    (hz : ∀ n, 0 < ∫ x, w n x ∂μ) (hvz : 0 < ∫ x, v x ∂μ)
    (hui : UniformIntegrable w 1 μ) (hw : TendstoInMeasure μ w atTop v)
    (hXY : TendstoInMeasure μ X atTop Y)
    (hi : ∀ n, Integrable (w n) μ) (hvi : Integrable v μ) :
    Tendsto (fun n ↦ gibbsTiltLaw μ (w n) (X n) (hX n) (hi n) (hn n) (hz n)) atTop
      (𝓝 (gibbsTiltLaw μ v Y hY hvi hvn hvz)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have hf : StronglyMeasurable (f : E → ℝ) := f.continuous.measurable.stronglyMeasurable
  have hfX (n : ℕ) : AEStronglyMeasurable (fun x ↦ f (X n x)) μ :=
    (f.continuous.measurable.comp (hX n)).stronglyMeasurable.aestronglyMeasurable
  have ht : TendstoInMeasure μ (fun n x ↦ f (X n x)) atTop (fun x ↦ f (Y x)) := by
    apply (exists_seq_tendstoInMeasure_atTop_iff hfX).mpr
    intro ns hns
    obtain ⟨ms, hms, h⟩ := (hXY.comp hns.tendsto_atTop).exists_seq_tendsto_ae
    exact ⟨ms, hms, h.mono fun x hx ↦ (f.continuous.tendsto (Y x)).comp hx⟩
  simp_rw [integral_gibbsTiltLaw _ _ _ _ _ (hm _) _ _ _ hf]
  rw [integral_gibbsTiltLaw _ _ _ _ _ hvm _ _ _ hf]
  exact gibbsNormalizedTest_tendsto hui hw ht hfX (fun n x ↦ f.norm_coe_le_norm _) hvz.ne'

#check gibbsTiltLaw_tendsto
#print axioms gibbsTiltLaw_tendsto

end Pphi2Clean
