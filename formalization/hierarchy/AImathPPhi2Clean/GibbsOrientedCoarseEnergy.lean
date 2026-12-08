import AImathPPhi2Clean.GibbsOrientedSiteSample
import AImathPPhi2Clean.GibbsTorusEnergyL2

noncomputable section
open MeasureTheory Filter
namespace Pphi2Clean.UpstreamLattice
open Pphi2Clean.Continuum Pphi2Clean.GaussianField

theorem gibbsOrientedSiteSample_signedMode_ae (N R : ℕ) [NeZero N] (hN : 2 * R < N)
    (L mass : ℝ) (hL : 0 < L) (hm : 0 < mass)
    (q : Fin 2 → ℤ) (hq : ∀ j, |q j| ≤ (R : ℤ)) :
    ∀ᵐ z ∂gaussianNoiseMeasure 1,
      gibbsSiteMode 2 N (gibbsOrientedSiteSample N R L mass z) (integerLatticeMode 2 N q) =
        let p := gibbsNoiseRepresentative q
        gibbsResolvedNoiseComplex (gibbsResolvedModeAmplitude 2 N L mass p) p
          (decide (p ≠ q)) (fun n => z (2 * n)) := by
  classical
  let p := gibbsNoiseRepresentative q
  have hp : ∀ j, |p j| ≤ (R : ℤ) := by
    rcases gibbsNoiseRepresentative_eq_or q with h | h <;>
      simpa only [p, h, Pi.neg_apply, abs_neg] using hq
  filter_upwards [gibbsOrientedSiteSample_canonicalMode_ae N R hN L mass hL hm p hp
    (gibbsNoiseRepresentative_idem q)] with z hz
  change _ = gibbsResolvedNoiseComplex (gibbsResolvedModeAmplitude 2 N L mass p) p
    (decide (p ≠ q)) _
  by_cases hpq : p = q
  · simpa only [hpq, ne_self_iff_false, decide_false] using hz
  · have he : q = -p := by
      rcases gibbsNoiseRepresentative_eq_or q with h | h
      · exact (hpq h).elim
      · change p = -q at h
        rw [h, neg_neg]
    have hmode : integerLatticeMode 2 N q = -integerLatticeMode 2 N p := by
      rw [he]
      exact funext fun l => Int.cast_neg (p l)
    rw [hmode, gibbsSiteMode_neg, hz]
    simp [gibbsResolvedNoiseComplex, hpq]

/-- The actual sharp-mask energy and the canonical formula agree on the same noise. -/
theorem gibbsOrientedSiteSample_coarseEnergy_ae (N k R : ℕ) [NeZero N]
    (a : Fin k → ℝ) (lead L mass : ℝ) (hL : 0 < L) (hm : 0 < mass)
    (hb : 4 * R < N) (hd : k * R < N) :
    ∀ᵐ z ∂gaussianNoiseMeasure 1,
      (gibbsMaskedPolynomialEnergy N k a lead L mass (gibbsCoarseMask 2 N R)
        (gibbsOrientedSiteSample N R L mass z) : ℂ) =
      gibbsCanonicalCoarseEnergy N k R a lead L mass (fun n => z (2 * n)) := by
  classical
  let q := torusIntegerFrequencyMode 2 R
  have hbox (i : Fin 2 → Fin (2 * R + 1)) (j : Fin 2) : |q i j| ≤ (R : ℤ) := by
    change |((i j).val : ℤ) - (R : ℤ)| ≤ (R : ℤ)
    have := (i j).isLt
    rw [abs_le]
    constructor <;> omega
  have hN : 2 * R < N := by omega
  have hall := ae_all_iff.mpr (fun i =>
    gibbsOrientedSiteSample_signedMode_ae N R hN L mass hL hm (q i) (hbox i))
  filter_upwards [hall] with z hz
  rw [gibbsCoarsePolynomialEnergy_eq_boxZeroMode N k R L mass hL.ne' hb hd]
  unfold gibbsCanonicalCoarseEnergy
  congr 2
  exact funext hz

#print axioms gibbsOrientedSiteSample_signedMode_ae
#print axioms gibbsOrientedSiteSample_coarseEnergy_ae
end Pphi2Clean.UpstreamLattice
