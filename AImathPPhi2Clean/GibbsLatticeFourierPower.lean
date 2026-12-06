import AImathPPhi2Clean.PeriodicFourierLaplacian

namespace Pphi2Clean.UpstreamLattice

open scoped BigOperators

/-- The sum of a product of characters selects total residue zero. -/
theorem gibbsFourier_sum_prod {ι : Type*} (d N : ℕ) [NeZero N]
    (S : Finset ι) (p : ι → FinLatticeSites d N) :
    (∑ x : FinLatticeSites d N, ∏ i ∈ S, periodicFourierCharacter d N (p i) x) =
      if (∑ i ∈ S, p i) = 0 then (N : ℂ) ^ d else 0 := by
  classical
  have h (x : FinLatticeSites d N) :
      (∏ i ∈ S, periodicFourierCharacter d N (p i) x) =
        periodicFourierCharacter d N (∑ i ∈ S, p i) x := by
    induction S using Finset.induction_on with
    | empty => simp [periodicFourierCharacter]
    | insert i S hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, periodicFourierCharacter_mul]
  simp only [h, periodicFourierCharacter_sum_delta]

/-- The site sum of a covariance power is a weighted sum over zero-residue tuples. -/
theorem gibbsFourier_sum_kernel_pow (d N j : ℕ) [NeZero N]
    (b : FinLatticeSites d N → ℂ) :
    (∑ x : FinLatticeSites d N,
        (∑ p, b p * periodicFourierCharacter d N p x) ^ j) =
      (N : ℂ) ^ d * ∑ p : Fin j → FinLatticeSites d N,
        if (∑ i, p i) = 0 then ∏ i, b (p i) else 0 := by
  classical
  simp_rw [Fintype.sum_pow, Finset.prod_mul_distrib]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [← Finset.mul_sum, gibbsFourier_sum_prod]
  split_ifs <;> simp [mul_comm]

/-- The character-weighted product sum selects the prescribed total frequency. -/
theorem gibbsFourier_sum_prod_at {ι : Type*} (d N : ℕ) [NeZero N]
    (S : Finset ι) (p : ι → FinLatticeSites d N) (q : FinLatticeSites d N) :
    (∑ x : FinLatticeSites d N,
      periodicFourierCharacter d N (-q) x *
        ∏ i ∈ S, periodicFourierCharacter d N (p i) x) =
      if (∑ i ∈ S, p i) = q then (N : ℂ) ^ d else 0 := by
  classical
  have h (x : FinLatticeSites d N) :
      (∏ i ∈ S, periodicFourierCharacter d N (p i) x) =
        periodicFourierCharacter d N (∑ i ∈ S, p i) x := by
    induction S using Finset.induction_on with
    | empty => simp [periodicFourierCharacter]
    | insert i S hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, periodicFourierCharacter_mul]
  have hfreq (r : FinLatticeSites d N) : (-q + r = 0) ↔ r = q := by
    rw [neg_add_eq_zero]
    exact eq_comm
  calc
    (∑ x : FinLatticeSites d N,
        periodicFourierCharacter d N (-q) x *
          ∏ i ∈ S, periodicFourierCharacter d N (p i) x) =
      ∑ x : FinLatticeSites d N,
        periodicFourierCharacter d N (-q + ∑ i ∈ S, p i) x := by
          apply Finset.sum_congr rfl
          intro x _
          rw [h x]
          exact periodicFourierCharacter_mul d N (-q) (∑ i ∈ S, p i) x
    _ = if (∑ i ∈ S, p i) = q then (N : ℂ) ^ d else 0 := by
      rw [periodicFourierCharacter_sum_delta]
      simp only [hfreq]

/-- Fourier transform of a power of a finite kernel selects tuples whose
total residue is the prescribed output frequency. -/
theorem gibbsFourier_sum_kernel_pow_at (d N j : ℕ) [NeZero N]
    (b : FinLatticeSites d N → ℂ) (q : FinLatticeSites d N) :
    (∑ x : FinLatticeSites d N,
        periodicFourierCharacter d N (-q) x *
          (∑ p, b p * periodicFourierCharacter d N p x) ^ j) =
      (N : ℂ) ^ d * ∑ p : Fin j → FinLatticeSites d N,
        if (∑ i, p i) = q then ∏ i, b (p i) else 0 := by
  classical
  have hexpand (x : FinLatticeSites d N) :
      (∑ p, b p * periodicFourierCharacter d N p x) ^ j =
        ∑ p : Fin j → FinLatticeSites d N,
          (∏ i, b (p i)) * ∏ i, periodicFourierCharacter d N (p i) x := by
    simp_rw [Fintype.sum_pow, Finset.prod_mul_distrib]
  calc
    _ = ∑ x : FinLatticeSites d N, ∑ p : Fin j → FinLatticeSites d N,
        periodicFourierCharacter d N (-q) x *
          ((∏ i, b (p i)) * ∏ i, periodicFourierCharacter d N (p i) x) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [hexpand x, Finset.mul_sum]
    _ = ∑ p : Fin j → FinLatticeSites d N, ∑ x : FinLatticeSites d N,
        periodicFourierCharacter d N (-q) x *
          ((∏ i, b (p i)) * ∏ i, periodicFourierCharacter d N (p i) x) :=
      Finset.sum_comm
    _ = ∑ p : Fin j → FinLatticeSites d N,
        (∏ i, b (p i)) * ∑ x : FinLatticeSites d N,
          periodicFourierCharacter d N (-q) x *
            ∏ i, periodicFourierCharacter d N (p i) x := by
      apply Finset.sum_congr rfl
      intro p _
      calc
        _ = ∑ x : FinLatticeSites d N,
            (∏ i, b (p i)) *
              (periodicFourierCharacter d N (-q) x *
                ∏ i, periodicFourierCharacter d N (p i) x) := by
          apply Finset.sum_congr rfl
          intro x _
          ring
        _ = _ := by rw [Finset.mul_sum]
    _ = ∑ p : Fin j → FinLatticeSites d N,
        (∏ i, b (p i)) *
          (if (∑ i, p i) = q then (N : ℂ) ^ d else 0) := by
      apply Finset.sum_congr rfl
      intro p _
      rw [gibbsFourier_sum_prod_at]
    _ = (N : ℂ) ^ d * ∑ p : Fin j → FinLatticeSites d N,
        if (∑ i, p i) = q then ∏ i, b (p i) else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      split_ifs <;> simp [mul_comm]

#print axioms gibbsFourier_sum_kernel_pow
#print axioms gibbsFourier_sum_prod_at
#print axioms gibbsFourier_sum_kernel_pow_at

end Pphi2Clean.UpstreamLattice
