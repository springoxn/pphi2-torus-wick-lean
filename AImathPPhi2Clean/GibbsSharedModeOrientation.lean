import AImathPPhi2Clean.GibbsSharedSiteError
import AImathPPhi2Clean.GibbsCountableCutoffL2

noncomputable section
open MeasureTheory
namespace Pphi2Clean.UpstreamLattice
open Pphi2Clean.Continuum Pphi2Clean.GaussianField

/-- On a canonical integer mode, the only orientation discrepancy is complex
conjugation when the residue representative is the opposite one. -/
theorem gibbsSharedSiteSample_canonicalMode_ae (N R : ℕ) [NeZero N] (hN : 2 * R < N)
    (L mass : ℝ) (hL : 0 < L) (hm : 0 < mass)
    (p : Fin 2 → ℤ) (hp : ∀ j, |p j| ≤ (R : ℤ)) (hc : gibbsNoiseRepresentative p = p) :
    ∀ᵐ z ∂gaussianNoiseMeasure 1,
      let q := integerLatticeMode 2 N p
      gibbsSiteMode 2 N (gibbsSharedSiteSample N R L mass z) q =
        gibbsResolvedNoiseComplex (gibbsResolvedModeAmplitude 2 N L mass p) p
          (decide (gibbsResidueRep N q ≠ q)) (fun n => z (2 * n)) := by
  let q := integerLatticeMode 2 N p
  let t : GibbsResidueBlocks N := ⟨gibbsResidueRep N q, gibbsResidueRep_idem N q⟩
  have hi (b : Bool) : gibbsSharedResidueIndex N R (t, b) = 2 * gibbsResolvedNoiseIndex p b :=
    gibbsSharedResidueIndex_on_box N R hN p hp hc b
  have hself : q = -q ↔ p = 0 := gibbsFixedCutoff_reduce_selfNeg_iff 2 N R hN p hp
  have hsym : fixedVolumeMassSymbolReal 2 N L mass (-q) = fixedVolumeMassSymbolReal 2 N L mass q := by
    have h := congrArg Complex.re (fixedVolumeMassSymbol_neg 2 N L mass q)
    simpa only [fixedVolumeMassSymbol_eq_real, Complex.ofReal_re] using h
  have ha (b : Bool) : gibbsResidueAmplitude N L mass t.val b = gibbsResolvedModeAmplitude 2 N L mass p b := by
    change gibbsResidueAmplitude N L mass (gibbsResidueRep N q) b = _
    rcases gibbsResidueRep_eq_or N q with h | h
    · simp only [h, gibbsResidueAmplitude, gibbsResolvedModeAmplitude, ← hself, q]
    · rw [h]
      unfold gibbsResidueAmplitude gibbsResolvedModeAmplitude
      simp only [hsym, ← hself, neg_neg, eq_comm (a := -q) (b := q), q]
  filter_upwards [gibbsSharedSiteSample_fourier_ae N R hN L mass hL hm] with z hz
  change gibbsSiteMode 2 N (gibbsSharedSiteSample N R L mass z) q = _
  rw [hz]
  let x (b : Bool) := gibbsResidueAmplitude N L mass t.val b * z (gibbsSharedResidueIndex N R (t,b))
  change (if gibbsResidueRep N q = q then (x false : ℂ) + (x true : ℂ) * Complex.I
    else star ((x false : ℂ) + (x true : ℂ) * Complex.I)) = _
  have hx (b : Bool) : x b = gibbsResolvedModeAmplitude 2 N L mass p b * z (2 * gibbsResolvedNoiseIndex p b) := by
    dsimp only [x]
    rw [ha, hi]
  have hw : (x false : ℂ) + (x true : ℂ) * Complex.I = (⟨x false, x true⟩ : ℂ) := by
    apply Complex.ext <;> simp
  rw [hw]
  unfold gibbsResolvedNoiseComplex
  by_cases h : gibbsResidueRep N q = q <;> simp [q, h, hx] at *

#print axioms gibbsSharedSiteSample_canonicalMode_ae
end Pphi2Clean.UpstreamLattice
