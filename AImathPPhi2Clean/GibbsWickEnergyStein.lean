import AImathPPhi2Clean.GibbsWickEnergyResidue
import AImathPPhi2Clean.GibbsWickPairing

open MeasureTheory Polynomial

namespace Pphi2Clean.UpstreamLattice

/-- A polynomial expectation together with the two integration by parts identities
needed for the Wick pairing. The moment condition includes integrability. -/
structure GibbsPairMoments {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X Y : Ω → ℝ) (a b k : ℝ) where
  form : ℝ[X] →ₗ[ℝ] ℝ[X] →ₗ[ℝ] ℝ
  integrable : ∀ p q : ℝ[X], Integrable (fun ω ↦ p.eval (X ω) * q.eval (Y ω)) μ
  integral_eq : ∀ p q : ℝ[X], (∫ ω, p.eval (X ω) * q.eval (Y ω) ∂μ) = form p q
  normalized : form 1 1 = 1
  left : ∀ p q, form (Polynomial.X * p) q =
    a * form (derivative p) q + k * form p (derivative q)
  right : ∀ q, form 1 (Polynomial.X * q) = b * form 1 (derivative q)

theorem GibbsPairMoments.wick {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X Y : Ω → ℝ} {a b k : ℝ}
    (h : GibbsPairMoments μ X Y a b k) (i j : ℕ) :
    (∫ ω, wickMonomial i a (X ω) * wickMonomial j b (Y ω) ∂μ) =
      if i = j then (i.factorial : ℝ) * k ^ i else 0 := by
  simpa only [eval_wick_eq_wickMonomial] using
    (h.integral_eq (Wick.wick a i) (Wick.wick b j)).trans
      (wick_pairing_of_stein h.form a b k h.normalized h.left h.right i j)

theorem GibbsPairMoments.integrable_wick {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X Y : Ω → ℝ} {a b k : ℝ}
    (h : GibbsPairMoments μ X Y a b k) (i j : ℕ) :
    Integrable (fun ω ↦ wickMonomial i a (X ω) * wickMonomial j b (Y ω)) μ := by
  simpa only [eval_wick_eq_wickMonomial] using
    h.integrable (Wick.wick a i) (Wick.wick b j)

/-- For nested covariances the three coarse pairings use the same kernel.
The squared energy error retains the full residue-group convolution. -/
theorem gibbsWickEnergy_error_eq_residue_of_stein {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (d N j : ℕ) [NeZero N] (L c cK : ℝ)
    (X Y : FinLatticeSites d N → Ω → ℝ) (b bK : FinLatticeSites d N → ℂ)
    (C CK : FinLatticeSites d N → ℝ)
    (hb : ∀ z, (∑ p, b p * periodicFourierCharacter d N p z) = (C z : ℂ))
    (hbK : ∀ z, (∑ p, bK p * periodicFourierCharacter d N p z) = (CK z : ℂ))
    (hXX : ∀ x y, GibbsPairMoments μ (X x) (X y) c c (C (x-y)))
    (hXY : ∀ x y, GibbsPairMoments μ (X x) (Y y) c cK (CK (x-y)))
    (hYX : ∀ x y, GibbsPairMoments μ (Y x) (X y) cK c (CK (x-y)))
    (hYY : ∀ x y, GibbsPairMoments μ (Y x) (Y y) cK cK (CK (x-y))) :
    (∫ ω, ((L / (N : ℝ)) ^ d * ∑ x,
      (wickMonomial j c (X x ω) - wickMonomial j cK (Y x ω))) ^ 2 ∂μ) =
      L ^ (2*d) * (j.factorial : ℝ) *
        ((gibbsResidueSum d N j b).re - (gibbsResidueSum d N j bK).re) := by
  apply gibbsWickEnergy_error_eq_residue μ d N j L c cK X Y b bK
  · intro x y
    simp only [sub_mul, mul_sub]
    exact (((hXX x y).integrable_wick j j).sub ((hYX x y).integrable_wick j j)).sub
      (((hXY x y).integrable_wick j j).sub ((hYY x y).integrable_wick j j))
  · intro x y
    have iXX := (hXX x y).integrable_wick j j
    have iXY := (hXY x y).integrable_wick j j
    have iYX := (hYX x y).integrable_wick j j
    have iYY := (hYY x y).integrable_wick j j
    simp only [sub_mul, mul_sub]
    simp only [← Pi.sub_def]
    rw [integral_sub' (iXX.sub iYX) (iXY.sub iYY), integral_sub' iXX iYX, integral_sub' iXY iYY]
    rw [(hXX x y).wick, (hXY x y).wick, (hYX x y).wick, (hYY x y).wick, hb, hbK]
    simp only [ite_true, ← Complex.ofReal_pow, Complex.ofReal_re]
    ring

#print axioms gibbsWickEnergy_error_eq_residue_of_stein

end Pphi2Clean.UpstreamLattice
