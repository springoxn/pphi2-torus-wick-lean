import AImathPPhi2Clean.GibbsFixedCutoffSiteBox
import AImathPPhi2Clean.PhysicalLatticeGaussianLaw

noncomputable section
open MeasureTheory ProbabilityTheory
namespace Pphi2Clean.UpstreamLattice
open Pphi2Clean.Continuum

private def modePart (b : Bool) (z : ℂ) : ℝ := if b then z.im else z.re

/-- Normalized real (false) or imaginary (true) Fourier probe on the site space. -/
def gibbsSiteModeProbe (d N : ℕ) [NeZero N] (p : FinLatticeSites d N) (b : Bool) :
    FinLatticeField d N :=
  fun y => (N : ℝ)⁻¹ ^ d * modePart b (periodicFourierCharacter d N (-p) y)

theorem gibbsSiteMode_part_eq_probe (d N : ℕ) [NeZero N]
    (ω : WeakDual ℝ (FinLatticeField d N)) (p : FinLatticeSites d N) (b : Bool) :
    (if b then (gibbsSiteMode d N ω p).im else (gibbsSiteMode d N ω p).re) =
      ω (gibbsSiteModeProbe d N p b) := by
  classical
  let f := gibbsSiteModeProbe d N p b
  let e (y : FinLatticeSites d N) : FinLatticeField d N := fun z => if z = y then 1 else 0
  have he : f = ∑ y, f y • e y := by
    funext z
    simp [e]
  change _ = ω f
  calc
    _ = ∑ y, f y * ω (e y) := by
      cases b <;>
        simp [gibbsSiteMode, f, gibbsSiteModeProbe, modePart, e, ← Complex.ofReal_natCast,
          ← Complex.ofReal_inv, ← Complex.ofReal_pow, Complex.mul_re, Complex.mul_im,
          Complex.re_sum, Complex.im_sum, Finset.mul_sum, mul_assoc, mul_comm]
    _ = ω (∑ y, f y • e y) := by simp [map_sum, map_smul]
    _ = ω f := congrArg (fun g : FinLatticeField d N => ω g) he.symm

/-- Any finite family of actual Fourier components is jointly Gaussian, even
with repeated residues or degenerate (self-opposite) imaginary coordinates. -/
theorem gibbsSiteMode_family_hasGaussianLaw (d N : ℕ) [NeZero N] {m : ℕ}
    (T : FinLatticeField d N →L[ℝ] EuclideanSpace ℝ (FinLatticeSites d N))
    (p : Fin m → FinLatticeSites d N) (b : Fin m → Bool) :
    HasGaussianLaw (fun ω : WeakDual ℝ (FinLatticeField d N) => WithLp.toLp 2
      (fun j => if b j then (gibbsSiteMode d N ω (p j)).im else (gibbsSiteMode d N ω (p j)).re))
      (finiteCovarianceGaussianMeasure T) := by
  simpa only [gibbsSiteMode_part_eq_probe] using
    finiteCovarianceGaussianMeasure_family_hasGaussianLaw T (fun j => gibbsSiteModeProbe d N (p j) (b j))

/-- The finite component family under the exact periodic Gaussian used in
the Wick energy, including at self-opposite residues. -/
theorem gibbsActualSiteMode_family_hasGaussianLaw (d N : ℕ) [NeZero N] {m : ℕ}
    (L mass : ℝ) (hL : 0 < L) (hm : 0 < mass)
    (p : Fin m → FinLatticeSites d N) (b : Fin m → Bool) :
    HasGaussianLaw (fun ω : WeakDual ℝ (FinLatticeField d N) => WithLp.toLp 2
      (fun j => if b j then (gibbsSiteMode d N ω (p j)).im else (gibbsSiteMode d N ω (p j)).re))
      (finiteCovarianceGaussianMeasure (latticeCovarianceGJ d N (L / (N : ℝ)) mass
        (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm)) :=
  gibbsSiteMode_family_hasGaussianLaw d N _ p b

theorem gibbsSiteMode_part_mean_zero (d N : ℕ) [NeZero N]
    (T : FinLatticeField d N →L[ℝ] EuclideanSpace ℝ (FinLatticeSites d N))
    (p : FinLatticeSites d N) (b : Bool) :
    (∫ ω, (if b then (gibbsSiteMode d N ω p).im else (gibbsSiteMode d N ω p).re)
      ∂finiteCovarianceGaussianMeasure T) = 0 := by
  simp_rw [gibbsSiteMode_part_eq_probe]
  exact finiteCovarianceGaussianMeasure_eval_mean_zero T _

theorem gibbsSiteMode_neg (d N : ℕ) [NeZero N]
    (ω : WeakDual ℝ (FinLatticeField d N)) (p : FinLatticeSites d N) :
    gibbsSiteMode d N ω (-p) = star (gibbsSiteMode d N ω p) := by
  simp [gibbsSiteMode, star_mul, star_sum, periodicFourierCharacter_star, mul_comm]

#print axioms gibbsSiteMode_family_hasGaussianLaw
#print axioms gibbsActualSiteMode_family_hasGaussianLaw
#print axioms gibbsSiteMode_part_mean_zero
#print axioms gibbsSiteMode_neg
end Pphi2Clean.UpstreamLattice
