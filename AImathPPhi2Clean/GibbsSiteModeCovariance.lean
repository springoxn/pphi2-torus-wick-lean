import AImathPPhi2Clean.GibbsSiteModeGaussian

noncomputable section
open MeasureTheory
namespace Pphi2Clean.UpstreamLattice
open Pphi2Clean.Continuum

/-- Coefficient of the negative character in a real or imaginary probe. -/
def gibbsProbeCoeff (b : Bool) : ℂ := if b then -Complex.I / 2 else 1 / 2

theorem gibbsSiteModeProbe_fourier (d N : ℕ) [NeZero N]
    (p q : FinLatticeSites d N) (b : Bool) :
    finiteFourierCoefficient d N (fun x => (gibbsSiteModeProbe d N p b x : ℂ)) q =
      (if q = -p then gibbsProbeCoeff b else 0) +
        (if q = p then star (gibbsProbeCoeff b) else 0) := by
  classical
  have hpart (x : FinLatticeSites d N) :
      (gibbsSiteModeProbe d N p b x : ℂ) = (N : ℂ)⁻¹ ^ d *
        (gibbsProbeCoeff b * periodicFourierCharacter d N (-p) x +
          star (gibbsProbeCoeff b) * periodicFourierCharacter d N p x) := by
    change (((N : ℝ)⁻¹ ^ d * (if b then
      (periodicFourierCharacter d N (-p) x).im else
      (periodicFourierCharacter d N (-p) x).re) : ℝ) : ℂ) = _
    rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_natCast]
    congr 1
    have hc := periodicFourierCharacter_star d N (-p) x
    rw [neg_neg] at hc
    rw [← hc]
    cases b <;> apply Complex.ext <;> simp [gibbsProbeCoeff, Complex.mul_re, Complex.mul_im] <;> ring
  simp only [finiteFourierCoefficient, hpart, mul_assoc, add_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  simp_rw [mul_comm (periodicFourierCharacter d N (-p) _) (periodicFourierCharacter d N (-q) _),
    mul_comm (periodicFourierCharacter d N p _) (periodicFourierCharacter d N (-q) _)]
  rw [periodicFourierCharacter_orthogonality, periodicFourierCharacter_orthogonality]
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hc (z : ℂ) : ((N : ℂ) ^ d)⁻¹ * (z * (N : ℂ) ^ d) = z := by
    rw [mul_comm z, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hn), one_mul]
  split_ifs <;> simp [mul_add, hc]

/-- The two contributions add at a self-opposite residue. -/
def gibbsProbeSpectrum (d N : ℕ) [NeZero N]
    (p : FinLatticeSites d N) (b : Bool) (k : FinLatticeSites d N) : ℂ :=
  (if k = -p then gibbsProbeCoeff b else 0) +
    (if k = p then star (gibbsProbeCoeff b) else 0)

/-- Exact covariance under the same site Gaussian as the lattice Wick energy. -/
theorem gibbsActualSiteMode_covariance (d N : ℕ) [NeZero N]
    (a mass : ℝ) (ha : 0 < a) (hm : 0 < mass)
    (p q : FinLatticeSites d N) (b c : Bool) :
    let T := latticeCovarianceGJ d N a mass ha hm
    (∫ ω : WeakDual ℝ (FinLatticeField d N),
      (if b then (gibbsSiteMode d N ω p).im else (gibbsSiteMode d N ω p).re) *
        (if c then (gibbsSiteMode d N ω q).im else (gibbsSiteMode d N ω q).re)
      ∂finiteCovarianceGaussianMeasure T) =
      (a ^ d : ℝ)⁻¹ * ((N : ℂ)⁻¹ ^ d * ∑ k : FinLatticeSites d N,
        star (gibbsProbeSpectrum d N p b k) *
          (gibbsProbeSpectrum d N q c k / latticeFourierMassSymbol d N a mass k)).re := by
  dsimp only
  simp_rw [gibbsSiteMode_part_eq_probe]
  rw [finiteCovarianceGaussianMeasure_covariance, latticeCovarianceGJ_inner_eq_fourier]
  simp only [gibbsSiteModeProbe_fourier, gibbsProbeSpectrum]

theorem gibbsActualSiteMode_covariance_disjoint (d N : ℕ) [NeZero N]
    (a mass : ℝ) (ha : 0 < a) (hm : 0 < mass)
    (p q : FinLatticeSites d N) (b c : Bool) (hpq : p ≠ q) (hpnq : p ≠ -q) :
    let T := latticeCovarianceGJ d N a mass ha hm
    (∫ ω : WeakDual ℝ (FinLatticeField d N),
      (if b then (gibbsSiteMode d N ω p).im else (gibbsSiteMode d N ω p).re) *
        (if c then (gibbsSiteMode d N ω q).im else (gibbsSiteMode d N ω q).re)
      ∂finiteCovarianceGaussianMeasure T) = 0 := by
  classical
  dsimp only
  rw [gibbsActualSiteMode_covariance]
  have hnpq : -p ≠ q := fun h => hpnq (by simpa using congrArg Neg.neg h)
  have hnn : -p ≠ -q := fun h => hpq (by simpa using congrArg Neg.neg h)
  have hz (k : FinLatticeSites d N) : star (gibbsProbeSpectrum d N p b k) *
      (gibbsProbeSpectrum d N q c k / latticeFourierMassSymbol d N a mass k) = 0 := by
    by_cases h₁ : k = -p
    · subst k
      simp [gibbsProbeSpectrum, hnpq, hnn]
    by_cases h₂ : k = p
    · subst k
      simp [gibbsProbeSpectrum, hpq, hpnq]
    · simp [gibbsProbeSpectrum, h₁, h₂]
  simp only [hz, Finset.sum_const_zero, mul_zero, Complex.zero_re]

#print axioms gibbsSiteModeProbe_fourier
#print axioms gibbsActualSiteMode_covariance
#print axioms gibbsActualSiteMode_covariance_disjoint
end Pphi2Clean.UpstreamLattice
