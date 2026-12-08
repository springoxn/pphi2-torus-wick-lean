import AImathPPhi2Clean.GibbsWickTripleHolder

open Finset
open scoped NNReal

namespace Pphi2Clean

/-- Finite-group Young inequality in powered form for counting measure. -/
theorem finiteGroupYoung_rpow {G : Type*} [AddCommGroup G] [Fintype G]
    (f g : G → ℝ≥0) {a b r : ℝ}
    (ha : 1 < a) (hb : 1 < b) (hr : 1 < r)
    (har : a < r) (hbr : b < r)
    (hrel : a⁻¹ + b⁻¹ = 1 + r⁻¹) :
    (∑ x : G, (∑ y : G, f y * g (x - y)) ^ r) ≤
      (∑ y : G, f y ^ a) ^ (r / a) * (∑ z : G, g z ^ b) ^ (r / b) := by
  let q := (a⁻¹ - r⁻¹)⁻¹
  let t := (b⁻¹ - r⁻¹)⁻¹
  have ha0 : 0 < a := lt_trans (by norm_num) ha
  have hb0 : 0 < b := lt_trans (by norm_num) hb
  have hr0 : 0 < r := lt_trans (by norm_num) hr
  have haq : 0 < a⁻¹ - r⁻¹ := by
    rw [inv_sub_inv ha0.ne' hr0.ne']
    exact div_pos (sub_pos.mpr har) (mul_pos ha0 hr0)
  have hbq : 0 < b⁻¹ - r⁻¹ := by
    rw [inv_sub_inv hb0.ne' hr0.ne']
    exact div_pos (sub_pos.mpr hbr) (mul_pos hb0 hr0)
  have hq : 0 < q := by dsimp [q]; positivity
  have ht : 0 < t := by dsimp [t]; positivity
  let A (x y : G) := f y ^ (a / r) * g (x - y) ^ (b / r)
  let B (y : G) := f y ^ (1 - a / r)
  let C (x y : G) := g (x - y) ^ (1 - b / r)
  have har' : 0 ≤ 1 - a / r := by
    have h : a / r < 1 := (div_lt_iff₀ hr0).2 (by simpa using har)
    linarith
  have hbr' : 0 ≤ 1 - b / r := by
    have h : b / r < 1 := (div_lt_iff₀ hr0).2 (by simpa using hbr)
    linarith
  have har'' : 0 ≤ a / r := le_of_lt (div_pos ha0 hr0)
  have hbr'' : 0 ≤ b / r := le_of_lt (div_pos hb0 hr0)
  have hsum (x : G) :
      (∑ y : G, f y * g (x - y)) ≤
        (∑ y : G, A x y ^ r) ^ (1 / r) *
          (∑ y : G, B y ^ q) ^ (1 / q) *
            (∑ y : G, C x y ^ t) ^ (1 / t) := by
    have hholder := finiteSumHolderTriple_nonneg (s := Finset.univ)
      (p := r) (q := q) (r := t) (fun y => A x y) B (C x) hr hq ht (by
        dsimp [q, t]
        rw [inv_inv, inv_inv]
        linarith [hrel])
    calc
      (∑ y : G, f y * g (x - y)) =
          ∑ y : G, A x y * B y * C x y := by
        apply sum_congr rfl
        intro y hy
        calc
          f y * g (x - y) =
              (f y ^ (a / r) * f y ^ (1 - a / r)) *
                (g (x - y) ^ (b / r) * g (x - y) ^ (1 - b / r)) := by
                  rw [← NNReal.rpow_add_of_nonneg (f y) har'' har',
                    ← NNReal.rpow_add_of_nonneg (g (x - y)) hbr'' hbr']
                  norm_num
          _ = A x y * B y * C x y := by dsimp [A, B, C]; ring
      _ ≤ _ := by simpa using hholder
  have hpoint (x : G) :
      (∑ y : G, f y * g (x - y)) ^ r ≤
        (∑ y : G, A x y ^ r) *
          (∑ y : G, f y ^ a) ^ (r / a - 1) *
            (∑ y : G, g (x - y) ^ b) ^ (r / b - 1) := by
    have hp := NNReal.rpow_le_rpow (hsum x) (le_of_lt hr0)
    rw [NNReal.mul_rpow, NNReal.mul_rpow] at hp
    rw [← NNReal.rpow_mul, ← NNReal.rpow_mul, ← NNReal.rpow_mul] at hp
    have hqinv : q⁻¹ = a⁻¹ - r⁻¹ := by dsimp [q]; rw [inv_inv]
    have htinv : t⁻¹ = b⁻¹ - r⁻¹ := by dsimp [t]; rw [inv_inv]
    have hqexp : (1 / q) * r = r / a - 1 := by
      dsimp [q]
      field_simp [ha0.ne', hr0.ne', haq.ne']
    have htexp : (1 / t) * r = r / b - 1 := by
      dsimp [t]
      field_simp [hb0.ne', hr0.ne', hbq.ne']
    have hrpow : (1 / r) * r = 1 := by field_simp
    have hBexp : (1 - a / r) * q = a := by
      dsimp [q]
      have hdiff : r - a ≠ 0 := ne_of_gt (sub_pos.mpr har)
      field_simp [ha0.ne', hr0.ne', hdiff]
    have hCexp : (1 - b / r) * t = b := by
      dsimp [t]
      have hdiff : r - b ≠ 0 := ne_of_gt (sub_pos.mpr hbr)
      field_simp [hb0.ne', hr0.ne', hdiff]
    rw [hqexp, htexp, hrpow] at hp
    simpa [A, B, C, ← NNReal.rpow_mul, hBexp, hCexp] using hp
  have hdouble : ∀ (F H : G → ℝ≥0),
      (∑ x : G, ∑ y : G, F y * H (x - y)) =
        (∑ y : G, F y) * (∑ z : G, H z) := by
    intro F H
    rw [Finset.sum_comm]
    calc
      (∑ y : G, ∑ x : G, F y * H (x - y)) =
          ∑ y : G, F y * ∑ x : G, H (x - y) := by
        congr 1
        funext y
        rw [Finset.mul_sum]
      _ = ∑ y : G, F y * ∑ z : G, H z := by
        apply Finset.sum_congr rfl
        intro y hy
        congr 1
        exact Fintype.sum_equiv (Equiv.subRight y) (fun x => H (x - y)) H
          (by intro x; rfl)
      _ = _ := by rw [Finset.sum_mul]
  have hshift (x : G) :
      (∑ y : G, g (x - y) ^ b) = ∑ z : G, g z ^ b := by
    exact Fintype.sum_equiv (Equiv.subLeft x) (fun y : G => g (x - y) ^ b)
      (fun z : G => g z ^ b) (by intro y; simp)
  have hpoint' (x : G) :
      (∑ y : G, f y * g (x - y)) ^ r ≤
        (∑ y : G, A x y ^ r) *
          (∑ y : G, f y ^ a) ^ (r / a - 1) *
            (∑ z : G, g z ^ b) ^ (r / b - 1) := by
    rw [← hshift x]
    exact hpoint x
  let C0 := (∑ y : G, f y ^ a) ^ (r / a - 1) *
      (∑ z : G, g z ^ b) ^ (r / b - 1)
  have hsumx :
      (∑ x : G, (∑ y : G, f y * g (x - y)) ^ r) ≤
        ∑ x : G, (∑ y : G, A x y ^ r) * C0 := by
    apply sum_le_sum
    intro x hx
    simpa [C0, mul_assoc] using hpoint' x
  have hpull :
      (∑ x : G, (∑ y : G, A x y ^ r) * C0) =
        (∑ x : G, ∑ y : G, A x y ^ r) * C0 := by
    rw [Finset.sum_mul]
  rw [hpull] at hsumx
  have hA :
      (∑ x : G, ∑ y : G, A x y ^ r) =
        (∑ y : G, f y ^ a) * (∑ z : G, g z ^ b) := by
    calc
      (∑ x : G, ∑ y : G, A x y ^ r) =
          ∑ x : G, ∑ y : G, f y ^ a * g (x - y) ^ b := by
        apply sum_congr rfl
        intro x hx
        apply sum_congr rfl
        intro y hy
        dsimp [A]
        rw [NNReal.mul_rpow, ← NNReal.rpow_mul, ← NNReal.rpow_mul]
        congr 1 <;> field_simp [hr0.ne']
      _ = _ := hdouble (fun y => f y ^ a) (fun z => g z ^ b)
  rw [hA] at hsumx
  have hG :
      (∑ y : G, f y ^ a) * (∑ z : G, g z ^ b) * C0 =
        (∑ y : G, f y ^ a) ^ (r / a) *
          (∑ z : G, g z ^ b) ^ (r / b) := by
    have hra : 0 < r / a - 1 := by
      apply sub_pos.mpr
      exact (lt_div_iff₀ ha0).2 (by simpa using har)
    have hrb : 0 < r / b - 1 := by
      apply sub_pos.mpr
      exact (lt_div_iff₀ hb0).2 (by simpa using hbr)
    dsimp [C0]
    calc
      _ = ((∑ y : G, f y ^ a) * (∑ y : G, f y ^ a) ^ (r / a - 1)) *
          ((∑ z : G, g z ^ b) * (∑ z : G, g z ^ b) ^ (r / b - 1)) := by ring
      _ = (((∑ y : G, f y ^ a) ^ (1 : ℝ) *
            (∑ y : G, f y ^ a) ^ (r / a - 1)) *
          ((∑ z : G, g z ^ b) ^ (1 : ℝ) *
            (∑ z : G, g z ^ b) ^ (r / b - 1))) := by
          rw [NNReal.rpow_one, NNReal.rpow_one]
      _ = _ := by
        rw [← NNReal.rpow_add_of_nonneg (∑ y : G, f y ^ a)
              (by norm_num) (le_of_lt hra),
            ← NNReal.rpow_add_of_nonneg (∑ z : G, g z ^ b)
              (by norm_num) (le_of_lt hrb)]
        congr 1 <;> congr 1 <;> ring
  simpa [C0, hG, mul_assoc] using hsumx

#print axioms finiteGroupYoung_rpow

end Pphi2Clean
