import AImathPPhi2Clean.GibbsSharedResidueIndex

noncomputable section
open MeasureTheory Filter
namespace Pphi2Clean.UpstreamLattice
open Pphi2Clean.Continuum Pphi2Clean.GaussianField

private abbrev Site (N : ℕ) := WeakDual ℝ (FinLatticeField 2 N)

private theorem sample_measurable (N : ℕ) [NeZero N] (L mass : ℝ)
    (idx : GibbsResidueBlocks N × Bool → ℕ) :
    Measurable (gibbsFullResidueSample N L mass idx) := by
  apply measurable_pi_lambda
  intro p
  let i : GibbsResidueBlocks N := ⟨gibbsResidueRep N p, gibbsResidueRep_idem N p⟩
  let w (z : ℕ → ℝ) : ℂ :=
    (gibbsResidueAmplitude N L mass i.val false * z (idx (i, false)) : ℝ) +
      (gibbsResidueAmplitude N L mass i.val true * z (idx (i, true)) : ℝ) * Complex.I
  change Measurable (fun z => if gibbsResidueRep N p = p then w z else star (w z))
  have hw : Measurable w := by dsimp [w]; fun_prop
  clear_value w
  split_ifs
  · exact hw
  · exact continuous_star.measurable.comp hw

private theorem mode_measurable (N : ℕ) [NeZero N] : Measurable (gibbsSiteMode 2 N) := by
  apply measurable_pi_lambda
  intro p
  have hb (b : Bool) : Measurable (fun (ω : Site N) => ω (gibbsSiteModeProbe 2 N p b)) :=
    (measurable_pi_apply _).comp (comap_measurable _)
  have hRe : Measurable (fun (ω : Site N) => (gibbsSiteMode 2 N ω p).re) := by
    simpa only [← gibbsSiteMode_part_eq_probe 2 N _ p false, Bool.false_eq_true, ite_false] using hb false
  have hIm : Measurable (fun (ω : Site N) => (gibbsSiteMode 2 N ω p).im) := by
    simpa only [← gibbsSiteMode_part_eq_probe 2 N _ p true, ite_true] using hb true
  have h (ω : Site N) : (gibbsSiteMode 2 N ω p).re +
      ((gibbsSiteMode 2 N ω p).im : ℂ) * Complex.I = gibbsSiteMode 2 N ω p := by
    apply Complex.ext <;> simp
  rw [← funext h]
  fun_prop

/-- The complete lattice sample recovers its input Fourier vector almost surely. -/
theorem gibbsSharedSiteSample_fourier_ae (N R : ℕ) [NeZero N] (hN : 2 * R < N)
    (L mass : ℝ) (hL : 0 < L) (hm : 0 < mass) :
    ∀ᵐ z ∂gaussianNoiseMeasure 1, gibbsSiteMode 2 N (gibbsSharedSiteSample N R L mass z) =
      gibbsFullResidueSample N L mass (gibbsSharedResidueIndex N R) z := by
  let X := gibbsFullResidueSample N L mass (gibbsSharedResidueIndex N R)
  let A := gibbsSiteMode 2 N
  let B := gibbsResidueToSite N
  let μ := gaussianNoiseMeasure 1
  have hX := sample_measurable N L mass (gibbsSharedResidueIndex N R)
  have hA := mode_measurable N
  have hB := gibbsResidueToSite_measurable N
  have hp : MeasurableSet {x | A (B x) = x} := measurableSet_eq_fun (hA.comp hB) measurable_id
  change ∀ᵐ z ∂μ, A (B (X z)) = X z
  apply (ae_map_iff hX.aemeasurable hp).mp
  rw [← gibbsActualFullResidue_map N L mass hL hm _ (gibbsSharedResidueIndex_injective N R hN)]
  apply (ae_map_iff hA.aemeasurable hp).mpr
  exact ae_of_all _ (fun ω => congrArg A (gibbsResidueToSite_siteMode N ω))

/-- Uniform full-to-coarse error on the very sample used for the field lift. -/
theorem gibbsSharedSiteSample_energy_rate (k : ℕ) (hk : 2 ≤ k)
    (a : Fin (k + 1) → ℝ) (L mass : ℝ) (hL : 0 < L) (hm : 0 < mass) :
    ∃ D : ℝ, 0 < D ∧ ∀ (N R S : ℕ) [NeZero N], 2 * R < N →
      let X := gibbsSharedSiteSample N R L mass
      let V := gibbsMaskedPolynomialEnergy N k (fun i => a i.castSucc) (a (Fin.last k)) L mass 1
      let W := gibbsMaskedPolynomialEnergy N k (fun i => a i.castSucc) (a (Fin.last k)) L mass
        (gibbsCoarseMask 2 N S)
      (∫ z, (V (X z) - W (X z)) ^ 2 ∂gaussianNoiseMeasure 1) ≤
        D * ((S : ℝ) + 1) ^ (-(2 : ℝ) / k) := by
  obtain ⟨D, hD, hRate⟩ := gibbsActualLatticePolynomialEnergy_uniform_rate k hk a L mass hL hm
  refine ⟨D, hD, ?_⟩
  intro N R S _ hN X V W
  have hX : Measurable X := (gibbsResidueToSite_measurable N).comp
    (sample_measurable N L mass (gibbsSharedResidueIndex N R))
  have hV : Measurable V := gibbsMaskedPolynomialEnergy_measurable ..
  have hW : Measurable W := gibbsMaskedPolynomialEnergy_measurable ..
  have hF : Measurable (fun ω => (V ω - W ω) ^ 2) := (hV.sub hW).pow_const _
  rw [← integral_map hX.aemeasurable hF.aestronglyMeasurable]
  change (∫ ω, (V ω - W ω) ^ 2 ∂(gaussianNoiseMeasure 1).map
    (gibbsSharedSiteSample N R L mass)) ≤ _
  rw [gibbsSharedSiteSample_map N R hN L mass hL hm]
  simpa only [V, W, gibbsMaskedPolynomialEnergy_sub_eq_wickError] using hRate N S

#print axioms gibbsSharedSiteSample_fourier_ae
#print axioms gibbsSharedSiteSample_energy_rate
end Pphi2Clean.UpstreamLattice
