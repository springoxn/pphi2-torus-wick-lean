import AImathPPhi2Clean.GibbsLatticeFourierPower
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory
open scoped BigOperators

namespace Pphi2Clean.UpstreamLattice

/-- Finite expansion of the square of the difference of two site energies. -/
theorem gibbs_integral_site_error {Ω S : Type*} [MeasurableSpace Ω] [Fintype S]
    (μ : Measure Ω) (F G : S → Ω → ℝ) (A B : S → S → ℝ) (a : ℝ)
    (hI : ∀ x y, Integrable (fun ω ↦ (F x ω - G x ω) * (F y ω - G y ω)) μ)
    (hM : ∀ x y, (∫ ω, (F x ω - G x ω) * (F y ω - G y ω) ∂μ) = A x y - B x y) :
    (∫ ω, (a * ∑ x, (F x ω - G x ω)) ^ 2 ∂μ) =
      a ^ 2 * ((∑ x, ∑ y, A x y) - ∑ x, ∑ y, B x y) := by
  simp only [mul_pow]
  rw [integral_const_mul]
  simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
  congr 1
  rw [integral_finsetSum _ (fun x _ ↦ integrable_finsetSum _ (fun y _ ↦ hI y x))]
  simp_rw [integral_finsetSum _ (fun y _ ↦ hI y _), hM, Finset.sum_sub_distrib]
  congr 1
  · exact Finset.sum_comm
  · exact Finset.sum_comm

/-- Translation invariance turns the double site sum into one residue convolution. -/
theorem gibbsFourier_sum_pair_kernel_pow (d N j : ℕ) [NeZero N]
    (b : FinLatticeSites d N → ℂ) :
    (∑ y : FinLatticeSites d N, ∑ x : FinLatticeSites d N,
      (∑ p, b p * periodicFourierCharacter d N p (x - y)) ^ j) =
      (N : ℂ) ^ (2 * d) * ∑ p : Fin j → FinLatticeSites d N,
        if (∑ i, p i) = 0 then ∏ i, b (p i) else 0 := by
  classical
  let K := fun x : FinLatticeSites d N ↦ (∑ p, b p * periodicFourierCharacter d N p x) ^ j
  have h (y : FinLatticeSites d N) : (∑ x, K (x - y)) = ∑ x, K x := by
    exact Fintype.sum_equiv (Equiv.subRight y) _ _ (fun _ ↦ rfl)
  change (∑ y : FinLatticeSites d N, ∑ x, K (x - y)) = _
  simp_rw [h]
  dsimp [K]
  rw [gibbsFourier_sum_kernel_pow]
  simp [FinLatticeSites, Fintype.card_pi, pow_add, two_mul, mul_assoc]

/-- Two physical site weights cancel the site count in the double pairing. -/
theorem gibbsFourier_mesh_pair_factor (d N : ℕ) [NeZero N] (L : ℂ) :
    ((L / (N : ℂ)) ^ d) ^ 2 * (N : ℂ) ^ (2 * d) = L ^ (2 * d) := by
  have hn : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [← pow_mul, mul_comm d 2, ← mul_pow, div_mul_cancel₀ _ hn]

#print axioms gibbsFourier_mesh_pair_factor



#print axioms gibbs_integral_site_error
#print axioms gibbsFourier_sum_pair_kernel_pow

end Pphi2Clean.UpstreamLattice
