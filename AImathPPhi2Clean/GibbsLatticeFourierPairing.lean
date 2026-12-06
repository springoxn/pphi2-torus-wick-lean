import AImathPPhi2Clean.GibbsLatticeFourierPower

namespace Pphi2Clean.UpstreamLattice

open scoped BigOperators

/-- Translation invariance reduces the two-site Fourier pairing of a kernel
power to the one-site Fourier coefficient at the same output frequency. -/
theorem gibbsFourier_sum_pair_kernel_pow_at (d N j : ℕ) [NeZero N]
    (b : FinLatticeSites d N → ℂ) (q : FinLatticeSites d N) :
    (∑ y : FinLatticeSites d N, ∑ x : FinLatticeSites d N,
      periodicFourierCharacter d N (-q) (x-y) *
        (∑ p, b p * periodicFourierCharacter d N p (x-y)) ^ j) =
      (N : ℂ) ^ (2*d) * ∑ p : Fin j → FinLatticeSites d N,
        if (∑ i, p i) = q then ∏ i, b (p i) else 0 := by
  classical
  let F : FinLatticeSites d N → ℂ := fun z =>
    periodicFourierCharacter d N (-q) z *
      (∑ p, b p * periodicFourierCharacter d N p z) ^ j
  have hshift (y : FinLatticeSites d N) :
      (∑ x : FinLatticeSites d N, F (x-y)) = ∑ z, F z := by
    exact Fintype.sum_equiv (Equiv.subRight y) _ _ (fun _ => rfl)
  have hsites : Fintype.card (FinLatticeSites d N) = N ^ d := by
    simp [FinLatticeSites]
  change (∑ y : FinLatticeSites d N, ∑ x : FinLatticeSites d N, F (x-y)) = _
  calc
    _ = ∑ y : FinLatticeSites d N, ∑ z : FinLatticeSites d N, F z := by
      apply Finset.sum_congr rfl
      intro y _
      exact hshift y
    _ = (N : ℂ) ^ d * ∑ z : FinLatticeSites d N, F z := by
      simp [Finset.sum_const, hsites, nsmul_eq_mul]
    _ = (N : ℂ) ^ (2*d) * ∑ p : Fin j → FinLatticeSites d N,
        if (∑ i, p i) = q then ∏ i, b (p i) else 0 := by
      rw [gibbsFourier_sum_kernel_pow_at]
      simp [F, pow_add, two_mul, mul_assoc]

#print axioms gibbsFourier_sum_pair_kernel_pow_at

end Pphi2Clean.UpstreamLattice
