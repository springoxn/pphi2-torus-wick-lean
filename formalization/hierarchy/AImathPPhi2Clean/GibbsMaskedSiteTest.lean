import AImathPPhi2Clean.FourierMassResolvent
import AImathPPhi2Clean.GibbsFiniteCovarianceEnergy

noncomputable section
namespace Pphi2Clean.UpstreamLattice

open scoped BigOperators

/-- The complex site test for a Fourier-masked observation at `x`. -/
private def maskedSiteTestC (d N : ℕ) [NeZero N]
    (w : FinLatticeSites d N → ℝ) (x y : FinLatticeSites d N) : ℂ :=
  (N : ℂ)⁻¹ ^ d * ∑ p : FinLatticeSites d N,
    (w p : ℂ) * periodicFourierCharacter d N (-p) x * periodicFourierCharacter d N p y

/-- The corresponding observation on the real site configuration. -/
def gibbsMaskedSiteTest (d N : ℕ) [NeZero N]
    (w : FinLatticeSites d N → ℝ) (x : FinLatticeSites d N) : FinLatticeField d N :=
  fun y ↦ (maskedSiteTestC d N w x y).re

private theorem maskedSiteTestC_star (d N : ℕ) [NeZero N]
    (w : FinLatticeSites d N → ℝ) (hw : ∀ p, w (-p) = w p)
    (x y : FinLatticeSites d N) :
    star (maskedSiteTestC d N w x y) = maskedSiteTestC d N w x y := by
  unfold maskedSiteTestC
  have hs : star ((N : ℂ)⁻¹ ^ d) = (N : ℂ)⁻¹ ^ d := by simp
  have hr (p : FinLatticeSites d N) : star (w p : ℂ) = (w p : ℂ) := by simp
  rw [star_mul, hs, mul_comm _ ((N : ℂ)⁻¹ ^ d)]
  apply congrArg (((N : ℂ)⁻¹ ^ d) * ·)
  simp only [star_sum, star_mul, hr, periodicFourierCharacter_star, neg_neg]
  simpa only [Equiv.neg_apply, hw, neg_neg, mul_comm, mul_left_comm, mul_assoc] using

    Equiv.sum_comp (Equiv.neg (FinLatticeSites d N))
      (fun p ↦ (w p : ℂ) * periodicFourierCharacter d N (-p) x * periodicFourierCharacter d N p y)

private theorem gibbsMaskedSiteTest_ofReal (d N : ℕ) [NeZero N]
    (w : FinLatticeSites d N → ℝ) (hw : ∀ p, w (-p) = w p)
    (x y : FinLatticeSites d N) :
    (gibbsMaskedSiteTest d N w x y : ℂ) = maskedSiteTestC d N w x y := by
  have h := congrArg Complex.im (maskedSiteTestC_star d N w hw x y)
  rw [Complex.star_def, Complex.conj_im] at h
  apply Complex.ext
  · rfl
  · change 0 = (maskedSiteTestC d N w x y).im
    linarith

/-- Fourier coefficients of the real test for a masked observation. -/
theorem gibbsMaskedSiteTest_fourier (d N : ℕ) [NeZero N]
    (w : FinLatticeSites d N → ℝ) (hw : ∀ p, w (-p) = w p)
    (x q : FinLatticeSites d N) :
    finiteFourierCoefficient d N (fun y ↦ (gibbsMaskedSiteTest d N w x y : ℂ)) q =
      (w q : ℂ) * periodicFourierCharacter d N (-q) x := by
  classical
  simp_rw [gibbsMaskedSiteTest_ofReal d N w hw]
  let f : FinLatticeSites d N → ℂ := fun p ↦ (w p : ℂ) * periodicFourierCharacter d N (-p) x
  have hphase (p y : FinLatticeSites d N) : periodicFourierCharacter d N (-p) y =
      periodicFourierCharacter d N (-y) p := by
    simp only [periodicFourierCharacter, Pi.neg_apply, neg_mul, mul_comm (p _) (y _)]
  have he (y : FinLatticeSites d N) : maskedSiteTestC d N w x y =
      (N : ℂ)⁻¹ ^ d * finiteFourierCoefficient d N f (-y) := by
    simp only [maskedSiteTestC, finiteFourierCoefficient, neg_neg,
      periodicFourierCharacter_swap d N y, f]
  calc
    _ = (N : ℂ)⁻¹ ^ d * (∑ y, finiteFourierCoefficient d N f (-y) *
        periodicFourierCharacter d N (-y) q) := by
      unfold finiteFourierCoefficient at ⊢
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      change maskedSiteTestC d N w x y * _ = _
      rw [he y, hphase q y, mul_assoc]
      rfl
    _ = (N : ℂ)⁻¹ ^ d * (∑ y, finiteFourierCoefficient d N f y *
        periodicFourierCharacter d N y q) := congrArg (_ * ·) <|
      Equiv.sum_comp (Equiv.neg (FinLatticeSites d N)) (fun y ↦
        finiteFourierCoefficient d N f y * periodicFourierCharacter d N y q)
    _ = _ := finiteFourier_inversion d N f q

#print axioms gibbsMaskedSiteTest_fourier

open Pphi2Clean.Continuum in
/-- Covariance of two real observations of the actual periodic Gaussian,
with arbitrary even spectral masks. -/
theorem gibbsMaskedSiteTest_covariance (d N : ℕ) [NeZero N]
    (a mass : ℝ) (ha : 0 < a) (hmass : 0 < mass)
    (u v : FinLatticeSites d N → ℝ) (hu : ∀ p, u (-p) = u p)
    (hv : ∀ p, v (-p) = v p) (x y : FinLatticeSites d N) :
    let T := latticeCovarianceGJ d N a mass ha hmass
    @inner ℝ (EuclideanSpace ℝ (FinLatticeSites d N)) _
      (T (gibbsMaskedSiteTest d N u x)) (T (gibbsMaskedSiteTest d N v y)) =
      (a ^ d : ℝ)⁻¹ * ((N : ℂ)⁻¹ ^ d * ∑ p : FinLatticeSites d N,
        ((u p : ℂ) * (v p : ℂ) / latticeFourierMassSymbol d N a mass p) *
          (periodicFourierCharacter d N p x * periodicFourierCharacter d N (-p) y)).re := by
  dsimp only
  rw [latticeCovarianceGJ_inner_eq_fourier]
  simp_rw [gibbsMaskedSiteTest_fourier d N u hu, gibbsMaskedSiteTest_fourier d N v hv]
  congr 2
  apply congrArg (((N : ℂ)⁻¹ ^ d) * ·)
  apply Finset.sum_congr rfl
  intro p _
  have hreal : star (u p : ℂ) = (u p : ℂ) := by simp
  rw [star_mul, hreal, periodicFourierCharacter_star, neg_neg]
  ring

#print axioms gibbsMaskedSiteTest_covariance

open Pphi2Clean.Continuum in
/-- The two cross covariances with a sharp spectral projection equal the
covariance of the projected field. -/
theorem gibbsMaskedSiteTest_nested (d N : ℕ) [NeZero N]
    (a mass : ℝ) (ha : 0 < a) (hmass : 0 < mass)
    (w : FinLatticeSites d N → ℝ) (hw : ∀ p, w (-p) = w p)
    (hi : ∀ p, w p = 0 ∨ w p = 1) (x y : FinLatticeSites d N) :
    let T := latticeCovarianceGJ d N a mass ha hmass
    let F := fun z ↦ T (gibbsMaskedSiteTest d N (fun _ ↦ 1) z)
    let G := fun z ↦ T (gibbsMaskedSiteTest d N w z)
    @inner ℝ _ _ (F x) (G y) = @inner ℝ _ _ (G x) (G y) ∧
    @inner ℝ _ _ (G x) (F y) = @inner ℝ _ _ (G x) (G y) := by
  dsimp only
  have hsq (p : FinLatticeSites d N) : (w p : ℂ) * (w p : ℂ) = (w p : ℂ) := by
    rcases hi p with h | h <;> simp [h]
  constructor
  · rw [gibbsMaskedSiteTest_covariance d N a mass ha hmass _ w (fun _ ↦ rfl) hw,
      gibbsMaskedSiteTest_covariance d N a mass ha hmass w w hw hw]
    simp only [Complex.ofReal_one, one_mul, hsq]
  · rw [gibbsMaskedSiteTest_covariance d N a mass ha hmass w _ hw (fun _ ↦ rfl),
      gibbsMaskedSiteTest_covariance d N a mass ha hmass w w hw hw]
    simp only [Complex.ofReal_one, mul_one, hsq]

#print axioms gibbsMaskedSiteTest_nested

end Pphi2Clean.UpstreamLattice
