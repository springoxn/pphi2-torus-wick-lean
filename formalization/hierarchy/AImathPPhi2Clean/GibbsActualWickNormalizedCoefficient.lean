import AImathPPhi2Clean.GibbsActualWickFourierCutoffError

noncomputable section
open MeasureTheory

namespace Pphi2Clean.UpstreamLattice
open Pphi2Clean.Continuum

/-- The normalized Fourier coefficient of the full-minus-coarse site Wick
power, using the same N^{-2} convention as the actual site Fourier modes. -/
def gibbsActualNormalizedWickFourierCutoffErrorCoefficient
    (N j R : ℕ) [NeZero N] (L mass : ℝ)
    (ω : WeakDual ℝ (FinLatticeField 2 N)) (q : FinLatticeSites 2 N) : ℂ :=
  (N : ℂ)⁻¹ ^ 2 *
    ∑ x : FinLatticeSites 2 N,
      periodicFourierCharacter 2 N (-q) x *
        ((wickMonomial j
            (∑ p, gibbsLatticeMultiplier 2 N L mass (fun _ => 1) p).re
            (ω (gibbsMaskedSiteTest 2 N (fun _ => 1) x)) -
          wickMonomial j
            (∑ p, gibbsLatticeMultiplier 2 N L mass (gibbsCoarseMask 2 N R) p).re
            (ω (gibbsMaskedSiteTest 2 N (gibbsCoarseMask 2 N R) x)) : ℝ) : ℂ)

/-- Exact normalized second moment of an actual-lattice Wick coefficient
cutoff error at every residue frequency. -/
theorem gibbsActualNormalizedWickFourier_cutoff_error_second_moment
    (N j R : ℕ) [NeZero N] (L mass : ℝ) (hL : 0 < L) (hm : 0 < mass)
    (q : FinLatticeSites 2 N) (hj : 0 < j) :
    let T := latticeCovarianceGJ 2 N (L / (N : ℝ)) mass
      (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm
    let μ := finiteCovarianceGaussianMeasure T
    (∫ ω, gibbsActualNormalizedWickFourierCutoffErrorCoefficient
      N j R L mass ω q * star (gibbsActualNormalizedWickFourierCutoffErrorCoefficient
        N j R L mass ω q) ∂μ) =
      (j.factorial : ℂ) *
        ((finiteGroupConvolutionPower (gibbsMassWeightNN N L mass hm)
            (j - 1) q : ℂ) -
         (finiteGroupConvolutionPower
            (gibbsMassWeightNNCoarse N R L mass hm) (j - 1) q : ℂ)) := by
  dsimp only
  let A (ω : WeakDual ℝ (FinLatticeField 2 N)) : ℂ :=
    ∑ x : FinLatticeSites 2 N,
      periodicFourierCharacter 2 N (-q) x *
        ((wickMonomial j
            (∑ p, gibbsLatticeMultiplier 2 N L mass (fun _ => 1) p).re
            (ω (gibbsMaskedSiteTest 2 N (fun _ => 1) x)) -
          wickMonomial j
            (∑ p, gibbsLatticeMultiplier 2 N L mass (gibbsCoarseMask 2 N R) p).re
            (ω (gibbsMaskedSiteTest 2 N (gibbsCoarseMask 2 N R) x)) : ℝ) : ℂ)
  let c : ℂ := (N : ℂ)⁻¹ ^ 2
  have hbase := gibbsActualWickFourier_cutoff_error_second_moment_power_form
    N j R L mass hL hm q hj
  have hscale : c * star c * (N : ℂ) ^ 4 = 1 := by
    dsimp [c]
    have hN : (N : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
    have hstar : star ((N : ℂ)⁻¹ ^ 2) = (N : ℂ)⁻¹ ^ 2 := by simp
    rw [show (starRingEnd ℂ) ((N : ℂ)⁻¹ ^ 2) = (N : ℂ)⁻¹ ^ 2 from hstar]
    field_simp [hN]
  have hfactor (ω : WeakDual ℝ (FinLatticeField 2 N)) :
      (c * A ω) * star (c * A ω) =
        (c * star c) * (A ω * star (A ω)) := by
    simp only [star_mul]
    ring
  change (∫ ω, (c * A ω) * star (c * A ω) ∂
      finiteCovarianceGaussianMeasure
        (latticeCovarianceGJ 2 N (L / (N : ℝ)) mass
          (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm)) = _
  calc
    _ = c * star c *
        (∫ ω, A ω * star (A ω) ∂
          finiteCovarianceGaussianMeasure
            (latticeCovarianceGJ 2 N (L / (N : ℝ)) mass
              (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm)) := by
      rw [show (fun ω => (c * A ω) * star (c * A ω)) =
          fun ω => (c * star c) * (A ω * star (A ω)) from funext hfactor]
      rw [integral_const_mul]
    _ = c * star c * ((j.factorial : ℂ) * (N : ℂ) ^ 4 *
        ((finiteGroupConvolutionPower (gibbsMassWeightNN N L mass hm)
            (j - 1) q : ℂ) -
         (finiteGroupConvolutionPower
            (gibbsMassWeightNNCoarse N R L mass hm) (j - 1) q : ℂ))) := by
      rw [hbase]
    _ = _ := by
      calc
        _ = (j.factorial : ℂ) *
            (c * star c * (N : ℂ) ^ 4) *
              ((finiteGroupConvolutionPower (gibbsMassWeightNN N L mass hm)
                  (j - 1) q : ℂ) -
                (finiteGroupConvolutionPower
                  (gibbsMassWeightNNCoarse N R L mass hm) (j - 1) q : ℂ)) := by ring
        _ = _ := by rw [hscale]; ring

#print axioms gibbsActualNormalizedWickFourier_cutoff_error_second_moment

end Pphi2Clean.UpstreamLattice
