import AImathPPhi2Clean.GibbsTiltMeasure

open Filter MeasureTheory
open scoped Topology

namespace Pphi2Clean

/-- Gibbs weak convergence from common-space field and energy convergence and density UI. -/
theorem gibbsEnergyTiltLaw_tendsto {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → E} {Y : Ω → E}
    {V : ℕ → Ω → ℝ} {U : Ω → ℝ}
    (hX : ∀ n, Measurable (X n)) (hY : Measurable Y)
    (hV : ∀ n, Measurable (V n)) (hU : Measurable U)
    (hXY : TendstoInMeasure μ X atTop Y) (hVU : TendstoInMeasure μ V atTop U)
    (hui : UniformIntegrable (fun n x ↦ Real.exp (-V n x)) 1 μ) :
    ∃ (hi : ∀ n, Integrable (fun x ↦ Real.exp (-V n x)) μ)
      (hj : Integrable (fun x ↦ Real.exp (-U x)) μ)
      (hz : ∀ n, 0 < ∫ x, Real.exp (-V n x) ∂μ)
      (hw : 0 < ∫ x, Real.exp (-U x) ∂μ),
    Tendsto (fun n ↦ gibbsTiltLaw μ (fun x ↦ Real.exp (-V n x)) (X n)
      (hX n) (hi n) (fun _ ↦ (Real.exp_pos _).le) (hz n)) atTop
      (𝓝 (gibbsTiltLaw μ (fun x ↦ Real.exp (-U x)) Y hY hj
        (fun _ ↦ (Real.exp_pos _).le) hw)) := by
  have hm (n : ℕ) : Measurable (fun x ↦ Real.exp (-V n x)) :=
    Real.continuous_exp.measurable.comp (hV n).neg
  have hlim : TendstoInMeasure μ (fun n x ↦ Real.exp (-V n x)) atTop
      (fun x ↦ Real.exp (-U x)) := by
    apply (exists_seq_tendstoInMeasure_atTop_iff
      (fun n ↦ (hm n).stronglyMeasurable.aestronglyMeasurable)).mpr
    intro ns hns
    obtain ⟨ms, hms, hae⟩ := (hVU.comp hns.tendsto_atTop).exists_seq_tendsto_ae
    exact ⟨ms, hms, hae.mono fun x hx ↦ (Real.continuous_exp.tendsto _).comp hx.neg⟩
  have hi (n : ℕ) : Integrable (fun x ↦ Real.exp (-V n x)) μ := by
    obtain ⟨C, hC⟩ := hui.2.2
    exact memLp_one_iff_integrable.mp ⟨hui.1 n, lt_of_le_of_lt (hC n) ENNReal.coe_lt_top⟩
  have hj := hui.integrable_of_tendstoInMeasure hlim
  have hz (n : ℕ) := integral_exp_pos (hi n)
  have hw := integral_exp_pos hj
  exact ⟨hi, hj, hz, hw, gibbsTiltLaw_tendsto hX hY hm
    (Real.continuous_exp.measurable.comp hU.neg) (fun _ _ ↦ (Real.exp_pos _).le)
    (fun _ ↦ (Real.exp_pos _).le) hz hw hui hlim hXY hi hj⟩

#print axioms gibbsEnergyTiltLaw_tendsto

end Pphi2Clean
