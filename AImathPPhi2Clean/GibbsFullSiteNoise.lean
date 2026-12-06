import AImathPPhi2Clean.GibbsFullResidueNoise
import AImathPPhi2Clean.GibbsCoarseEnergyComparison

noncomputable section
open MeasureTheory
namespace Pphi2Clean.UpstreamLattice
open Pphi2Clean.Continuum Pphi2Clean.GaussianField

private abbrev Residue (N : ℕ) := FinLatticeSites 2 N
private abbrev Site (N : ℕ) := WeakDual ℝ (FinLatticeField 2 N)

/-- Inverse Fourier synthesis into the actual site configuration space. -/
def gibbsResidueToSite (N : ℕ) [NeZero N] (c : Residue N → ℂ) : Site N := by
  let v (x : Residue N) := (∑ p, c p * periodicFourierCharacter 2 N p x).re
  let A : FinLatticeField 2 N →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∑ x, v x * f x
      map_add' := by intro f g; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by intro r f; simp [Finset.mul_sum, mul_left_comm] }
  exact StrongDual.toWeakDual { A with cont := A.continuous_of_finiteDimensional }

@[simp] theorem gibbsResidueToSite_apply (N : ℕ) [NeZero N] (c : Residue N → ℂ)
    (f : FinLatticeField 2 N) :
    gibbsResidueToSite N c f =
      ∑ x, (∑ p, c p * periodicFourierCharacter 2 N p x).re * f x := rfl

 theorem gibbsResidueToSite_measurable (N : ℕ) [NeZero N] :
    Measurable (gibbsResidueToSite N) := by
  apply measurable_comap_iff.mpr
  apply measurable_pi_lambda
  intro f
  change Measurable (fun c => gibbsResidueToSite N c f)
  simp only [gibbsResidueToSite_apply]
  fun_prop

@[simp] theorem gibbsResidueToSite_siteMode (N : ℕ) [NeZero N] (ω : Site N) :
    gibbsResidueToSite N (gibbsSiteMode 2 N ω) = ω := by
  classical
  apply (WeakDual.toStrongDual_inj _ _).mp
  apply ContinuousLinearMap.ext
  intro f
  change gibbsResidueToSite N (gibbsSiteMode 2 N ω) f = ω f
  rw [gibbsResidueToSite_apply]
  have h (x : Residue N) :
      (∑ p, gibbsSiteMode 2 N ω p * periodicFourierCharacter 2 N p x).re =
        ω (fun y => if y = x then 1 else 0) := by
    have he := congrArg Complex.re
      (gibbsMaskedSite_eq_mode_sum 2 N ω (fun _ => 1) (fun _ => rfl) x)
    simpa only [gibbsMaskedSiteTest_one, Complex.ofReal_re, Complex.ofReal_one, one_mul] using he.symm
  simp_rw [h]
  let e (x : Residue N) : FinLatticeField 2 N := fun y => if y = x then 1 else 0
  have he : f = ∑ x, f x • e x := by funext y; simp [e]
  conv_rhs => rw [he]
  simp only [map_sum, map_smul, smul_eq_mul, e, mul_comm]

/-- The full residue sampler realizes the actual site Gaussian, so every
field and energy observable can be evaluated from the very same sample. -/
theorem gibbsActualSite_countableNoise_map (N : ℕ) [NeZero N] (L mass : ℝ) (hL : 0 < L)
    (hm : 0 < mass) (idx : GibbsResidueBlocks N × Bool → ℕ) (hi : Function.Injective idx) :
    (gaussianNoiseMeasure 1).map
      (gibbsResidueToSite N ∘ gibbsFullResidueSample N L mass idx) =
    finiteCovarianceGaussianMeasure (latticeCovarianceGJ 2 N (L / (N : ℝ)) mass
      (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm) := by
  have hMode : Measurable (gibbsSiteMode 2 N) := by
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
  have hSample : Measurable (gibbsFullResidueSample N L mass idx) := by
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
  rw [← Measure.map_map (gibbsResidueToSite_measurable N) hSample,
    ← gibbsActualFullResidue_map N L mass hL hm idx hi,
    Measure.map_map (gibbsResidueToSite_measurable N) hMode]
  simp [Function.comp_def]

#print axioms gibbsActualSite_countableNoise_map
end Pphi2Clean.UpstreamLattice
