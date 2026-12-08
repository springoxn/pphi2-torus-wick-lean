import AImathPPhi2Clean.GibbsFixedCutoffVariance

noncomputable section
open Filter
namespace Pphi2Clean.UpstreamLattice
open Pphi2Clean.Continuum

/-- Normalized site Fourier coordinate of a real lattice configuration. -/
def gibbsSiteMode (d N : ℕ) [NeZero N]
    (ω : WeakDual ℝ (FinLatticeField d N)) (p : FinLatticeSites d N) : ℂ :=
  (N : ℂ)⁻¹ ^ d * ∑ y : FinLatticeSites d N,
    (ω (fun z ↦ if z = y then 1 else 0) : ℂ) * periodicFourierCharacter d N (-p) y

theorem gibbsMaskedSite_eq_mode_sum (d N : ℕ) [NeZero N]
    (ω : WeakDual ℝ (FinLatticeField d N)) (w : FinLatticeSites d N → ℝ)
    (hw : ∀ p, w (-p) = w p) (x : FinLatticeSites d N) :
    (ω (gibbsMaskedSiteTest d N w x) : ℂ) =
      ∑ p, (w p : ℂ) * gibbsSiteMode d N ω p * periodicFourierCharacter d N p x := by
  classical
  let e (y : FinLatticeSites d N) : FinLatticeField d N := fun z => if z = y then 1 else 0
  let f := gibbsMaskedSiteTest d N w x
  have he : f = ∑ y, f y • e y := by
    funext z
    simp [e]
  have hω : (ω f : ℂ) = ∑ y, (ω (e y) : ℂ) * (f y : ℂ) := by
    calc
      (ω f : ℂ) = (ω (∑ y, f y • e y) : ℂ) :=
        congrArg (fun g : FinLatticeField d N ↦ (ω g : ℂ)) he
      _ = _ := by
        simp only [map_sum, map_smul, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul]
        exact Finset.sum_congr rfl (fun _ _ ↦ mul_comm _ _)
  have hf (y : FinLatticeSites d N) : (f y : ℂ) =
      (N : ℂ)⁻¹ ^ d * ∑ q, (w q : ℂ) * periodicFourierCharacter d N (-q) x *
        periodicFourierCharacter d N q y := by
    simpa only [f, gibbsMaskedSiteTest_fourier d N w hw] using
      (finiteFourier_inversion d N (fun z ↦ (f z : ℂ)) y).symm
  change (ω f : ℂ) = _
  rw [hω]
  simp_rw [hf, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs => rw [← Equiv.sum_comp (Equiv.neg (FinLatticeSites d N))]
  apply Finset.sum_congr rfl
  intro p _
  simp only [Equiv.neg_apply, hw, neg_neg, gibbsSiteMode, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  change (_ : ℂ) = (w p : ℂ) * ((N : ℂ)⁻¹ ^ d *
    ((ω (e y) : ℂ) * periodicFourierCharacter d N (-p) y)) * periodicFourierCharacter d N p x
  ring

/-- Standard deviations of the normalized lattice Fourier coordinates converge
mode by mode to those of the massive continuum field. -/
theorem gibbsModeAmplitude_tendsto (d : ℕ) (L mass : ℝ) (hm : 0 < mass) (k : Fin d → ℤ) :
    Tendsto (fun n : ℕ ↦ Real.sqrt (L⁻¹ ^ d *
      (fixedVolumeMassSymbolReal d (n+1) L mass (integerLatticeMode d (n+1) k))⁻¹)) atTop
      (nhds (Real.sqrt (L⁻¹ ^ d * (torusMassSymbol d L mass k)⁻¹))) := by
  have hs := fixedVolumeMassSymbol_integerLatticeMode_inv_tendsto d L mass hm k
  simp only [fixedVolumeMassSymbol_eq_real, ← Complex.ofReal_inv] at hs
  have hr := (Complex.continuous_re.tendsto _).comp hs
  have hr' : Tendsto (fun n : ℕ ↦ (fixedVolumeMassSymbolReal d (n+1) L mass
      (integerLatticeMode d (n+1) k))⁻¹) atTop (nhds ((torusMassSymbol d L mass k)⁻¹)) := by
    simpa only [Function.comp_def, Complex.ofReal_re] using hr
  simpa only [Function.comp_def] using (Real.continuous_sqrt.tendsto _).comp
    (hr'.const_mul (L⁻¹ ^ d))

#print axioms gibbsMaskedSite_eq_mode_sum
#print axioms gibbsModeAmplitude_tendsto
end Pphi2Clean.UpstreamLattice
