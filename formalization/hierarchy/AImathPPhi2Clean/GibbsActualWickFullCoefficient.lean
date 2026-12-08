import AImathPPhi2Clean.GibbsActualNNRealKernelBridge
import AImathPPhi2Clean.GibbsActualWickFourierVariance

noncomputable section
open MeasureTheory

namespace Pphi2Clean.UpstreamLattice
open Pphi2Clean.Continuum

/-- The normalized Fourier coefficient of the full actual-site Wick power. -/
def gibbsActualNormalizedWickFourierCoefficient
    (N j : ℕ) [NeZero N] (L mass : ℝ)
    (ω : WeakDual ℝ (FinLatticeField 2 N)) (q : FinLatticeSites 2 N) : ℂ :=
  (N : ℂ)⁻¹ ^ 2 *
    ∑ x : FinLatticeSites 2 N,
      periodicFourierCharacter 2 N (-q) x *
        (wickMonomial j
          (∑ p, gibbsLatticeMultiplier 2 N L mass (fun _ => 1) p).re
          (ω (gibbsMaskedSiteTest 2 N (fun _ => 1) x)) : ℂ)

/-- Its exact Gaussian-reference second moment is the factorially weighted
finite-group covariance convolution. -/
theorem gibbsActualNormalizedWickFourierCoefficient_second_moment
    (N j : ℕ) [NeZero N] (L mass : ℝ) (hL : 0 < L) (hm : 0 < mass)
    (q : FinLatticeSites 2 N) (hj : 0 < j) :
    let T := latticeCovarianceGJ 2 N (L / (N : ℝ)) mass
      (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm
    let μ := finiteCovarianceGaussianMeasure T
    (∫ ω, gibbsActualNormalizedWickFourierCoefficient N j L mass ω q *
      star (gibbsActualNormalizedWickFourierCoefficient N j L mass ω q) ∂μ) =
      (j.factorial : ℂ) *
        (finiteGroupConvolutionPower (gibbsMassWeightNN N L mass hm)
          (j - 1) q : ℂ) := by
  dsimp only
  let T := latticeCovarianceGJ 2 N (L / (N : ℝ)) mass
    (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm
  let μ := finiteCovarianceGaussianMeasure T
  let A (ω : WeakDual ℝ (FinLatticeField 2 N)) : ℂ :=
    ∑ x : FinLatticeSites 2 N,
      periodicFourierCharacter 2 N (-q) x *
        (wickMonomial j
          (∑ p, gibbsLatticeMultiplier 2 N L mass (fun _ => 1) p).re
          (ω (gibbsMaskedSiteTest 2 N (fun _ => 1) x)) : ℂ)
  let c : ℂ := (N : ℂ)⁻¹ ^ 2
  have hbase := gibbsActualWickFourier_coefficient_second_moment
    2 N j L mass hL hm q
  have htuple := gibbsLatticeMultiplier_tuple_sum_eq_power N j L mass hm q hj
  have hbase' : (∫ ω, A ω * star (A ω) ∂μ) =
      (j.factorial : ℂ) * (N : ℂ) ^ 4 *
        (finiteGroupConvolutionPower (gibbsMassWeightNN N L mass hm)
          (j - 1) q : ℂ) := by
    simpa [A, T, μ, htuple, mul_assoc] using hbase
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  have hstar : star c = c := by simp [c]
  have hscale : c * star c * (N : ℂ) ^ 4 = 1 := by
    rw [hstar]
    dsimp [c]
    field_simp [hN]
  have hfactor (ω : WeakDual ℝ (FinLatticeField 2 N)) :
      (c * A ω) * star (c * A ω) =
        (c * star c) * (A ω * star (A ω)) := by
    simp only [star_mul]
    ring
  change (∫ ω, (c * A ω) * star (c * A ω) ∂μ) = _
  calc
    _ = c * star c * (∫ ω, A ω * star (A ω) ∂μ) := by
      rw [show (fun ω => (c * A ω) * star (c * A ω)) =
          fun ω => (c * star c) * (A ω * star (A ω)) from funext hfactor]
      rw [integral_const_mul]
    _ = _ := by
      rw [hbase']
      calc
        c * star c * ((j.factorial : ℂ) * (N : ℂ) ^ 4 *
            (finiteGroupConvolutionPower (gibbsMassWeightNN N L mass hm)
              (j - 1) q : ℂ))
          = (j.factorial : ℂ) * (c * star c * (N : ℂ) ^ 4) *
              (finiteGroupConvolutionPower (gibbsMassWeightNN N L mass hm)
                (j - 1) q : ℂ) := by ring
        _ = _ := by rw [hscale]; ring

#print axioms gibbsActualNormalizedWickFourierCoefficient_second_moment

end Pphi2Clean.UpstreamLattice
