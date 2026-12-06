import AImathPPhi2Clean.GibbsLatticeFourierPower
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Pphi2Clean.UpstreamLattice

private def reduceMode (d N : ℕ) : (Fin d → ℤ) →+ (Fin d → ZMod N) where
  toFun p i := p i
  map_zero' := by ext i; simp
  map_add' p q := by ext i; simp

/-- With `j * R < N`, reduction modulo `N` creates no false zero totals. -/
theorem gibbsFixedCutoff_zero_iff (d N j R : ℕ) (hN : j * R < N)
    (p : Fin j → Fin d → ℤ) (hp : ∀ i l, |p i l| ≤ (R : ℤ)) :
    (∑ i, reduceMode d N (p i)) = 0 ↔ (∑ i, p i) = 0 := by
  rw [← map_sum]
  constructor
  · intro h
    ext l
    change (∑ i, p i) l = 0
    have hd : (N : ℤ) ∣ (∑ i, p i) l :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun h l)
    simp only [Finset.sum_apply] at hd ⊢
    have hs : |∑ i, p i l| ≤ (j : ℤ) * R := calc
      _ ≤ ∑ i, |p i l| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin j, (R : ℤ) := Finset.sum_le_sum fun i _ ↦ hp i l
      _ = _ := by simp
    have ht : (j : ℤ) * R < N := by exact_mod_cast hN
    have hlt : (∑ i, p i l).natAbs < (N : ℤ).natAbs := by
      exact_mod_cast (show ((∑ i, p i l).natAbs : ℤ) < ((N : ℤ).natAbs : ℤ) by
        simp only [Int.natCast_natAbs, abs_of_nonneg (Int.natCast_nonneg N)]
        exact hs.trans_lt ht)
    exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hlt
  · intro h
    rw [h, map_zero]

/-- Reduction is injective on the resolved signed frequency box. -/
theorem gibbsFixedCutoff_reduce_eq_iff (d N R : ℕ) (hN : 2 * R < N)
    (p q : Fin d → ℤ) (hp : ∀ l, |p l| ≤ (R : ℤ)) (hq : ∀ l, |q l| ≤ (R : ℤ)) :
    reduceMode d N p = reduceMode d N q ↔ p = q := by
  have hb : ∀ (i : Fin 2) (l : Fin d), |(![p, -q] i) l| ≤ (R : ℤ) := by
    intro i l
    fin_cases i
    · simpa using hp l
    · simpa using hq l
  have h := gibbsFixedCutoff_zero_iff d N 2 R hN ![p, -q] hb
  simpa [Fin.sum_univ_two, ← sub_eq_add_neg, sub_eq_zero] using h

/-- The only self-conjugate mode in a resolved signed frequency box is zero. -/
theorem gibbsFixedCutoff_reduce_selfNeg_iff (d N R : ℕ) (hN : 2 * R < N)
    (p : Fin d → ℤ) (hp : ∀ l, |p l| ≤ (R : ℤ)) :
    reduceMode d N p = -(reduceMode d N p) ↔ p = 0 := by
  rw [← map_neg, gibbsFixedCutoff_reduce_eq_iff d N R hN p (-p) hp (by simpa using hp)]
  constructor
  · intro he
    funext l
    have hl := congrFun he l
    change p l = -(p l) at hl
    change p l = 0
    omega
  · rintro rfl
    simp

#print axioms gibbsFixedCutoff_reduce_eq_iff
#print axioms gibbsFixedCutoff_reduce_selfNeg_iff

/-- Spatial averaging of a fixed-cutoff Fourier monomial selects integer zero total. -/
theorem gibbsFixedCutoff_sum_prod (d N j R : ℕ) [NeZero N] (hN : j * R < N)
    (p : Fin j → Fin d → ℤ) (hp : ∀ i l, |p i l| ≤ (R : ℤ)) :
    (∑ x : FinLatticeSites d N, ∏ i, periodicFourierCharacter d N (reduceMode d N (p i)) x) =
      if (∑ i, p i) = 0 then (N : ℂ)^d else 0 := by
  rw [gibbsFourier_sum_prod]
  simp only [gibbsFixedCutoff_zero_iff d N j R hN p hp]

/-- The coarse Fourier polynomial has exactly the integer zero-mode spatial sum.
The finite index type need not enumerate the modes injectively. -/
theorem gibbsFixedCutoff_sum_pow {ι : Type*} [Fintype ι]
    (d N j R : ℕ) [NeZero N] (hN : j * R < N)
    (p : ι → Fin d → ℤ) (hp : ∀ i l, |p i l| ≤ (R : ℤ)) (b : ι → ℂ) :
    (∑ x : FinLatticeSites d N,
      (∑ i, b i * periodicFourierCharacter d N (reduceMode d N (p i)) x)^j) =
    (N : ℂ)^d * ∑ u : Fin j → ι, if (∑ i, p (u i)) = 0 then ∏ i, b (u i) else 0 := by
  classical
  simp_rw [Fintype.sum_pow, Finset.prod_mul_distrib]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [← Finset.mul_sum]
  have hu := gibbsFixedCutoff_sum_prod d N j R hN (fun i ↦ p (u i)) (fun i ↦ hp (u i))
  rw [hu]
  split_ifs <;> simp [mul_comm]

#print axioms gibbsFixedCutoff_sum_pow



#print axioms gibbsFixedCutoff_sum_prod
end Pphi2Clean.UpstreamLattice
