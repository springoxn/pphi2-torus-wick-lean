import AImathPPhi2Clean.GibbsGraphContraction
import Mathlib.Logic.Equiv.Prod

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section
open scoped BigOperators Classical

namespace Pphi2Clean

theorem graph_expect_restrict {E X : Type*} [Fintype E] [DecidableEq E] [Fintype X]
    [Nonempty X] (p : E → Prop) [DecidablePred p]
    (f : ({e // p e} → X) → ℝ) :
    (𝔼 x : E → X, f (fun e => x e)) = 𝔼 a, f a := by
  classical
  let split := Equiv.piEquivPiSubtypeProd p (fun _ => X)
  calc
    _ = 𝔼 z : ({e // p e} → X) × ({e // ¬ p e} → X), f z.1 := by
      exact Fintype.expect_equiv split (fun x => f (fun e => x e))
        (fun z => f z.1) (fun _ => rfl)
    _ = 𝔼 a : {e // p e} → X, 𝔼 _b : {e // ¬ p e} → X, f a := by
      exact Finset.expect_product Finset.univ Finset.univ (fun z => f z.1)
    _ = _ := by simp only [Fintype.expect_const]

theorem loopfreeGraph_local_expect_prod_le {V X : Type*}
    [Fintype V] [Fintype X] [Nonempty X]
    (n : ℕ) (left right : Fin n → V)
    (hloopfree : ∀ e, left e ≠ right e)
    (T : ∀ w : V, ({e : Fin n // left e = w ∨ right e = w} → X) → ℝ) :
    |𝔼 x : Fin n → X, ∏ w, T w (fun e => x e)| ≤
      ∏ w, Real.sqrt (𝔼 a, T w a ^ 2) := by
  classical
  have h := loopfreeGraph_abs_expect_prod_le n left right hloopfree
    (fun w x => T w (fun e => x e)) (by
      intro w x y hxy
      congr 1
      funext e
      exact hxy e e.property)
  calc
    _ ≤ ∏ w, Real.sqrt (𝔼 x : Fin n → X, T w (fun e => x e) ^ 2) := h
    _ = _ := by
      apply Finset.prod_congr rfl
      intro w _
      exact congrArg Real.sqrt (graph_expect_restrict
        (fun e => left e = w ∨ right e = w) (fun a => T w a ^ 2))

theorem loopfreeGraph_incidence_card {V : Type*} [Fintype V]
    (n : ℕ) (left right : Fin n → V)
    (hloopfree : ∀ e, left e ≠ right e) :
    (∑ w, Fintype.card {e : Fin n // left e = w ∨ right e = w}) = 2 * n := by
  classical
  have hsplit (w : V) (e : Fin n) :
      (if left e = w ∨ right e = w then 1 else 0 : ℕ) =
        (if left e = w then 1 else 0) + (if right e = w then 1 else 0) := by
    by_cases hl : left e = w <;> by_cases hr : right e = w <;>
      simp_all
    exact hloopfree e (hl.trans hr.symm)
  simp_rw [Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter, hsplit]
  rw [Finset.sum_comm]
  simp [Finset.sum_add_distrib, eq_comm, Nat.mul_comm]

theorem loopfreeGraph_assignment_card {V X : Type*} [Fintype V] [Fintype X]
    (n : ℕ) (left right : Fin n → V)
    (hloopfree : ∀ e, left e ≠ right e) :
    (∏ w, Fintype.card ({e : Fin n // left e = w ∨ right e = w} → X)) =
      Fintype.card (Fin n → X) ^ 2 := by
  simp_rw [Fintype.card_fun]
  rw [Finset.prod_pow_eq_pow_sum, loopfreeGraph_incidence_card n left right hloopfree]
  simp [pow_mul, Nat.mul_comm]

theorem loopfreeGraph_local_sum_sq_le {V X : Type*}
    [Fintype V] [Fintype X] [Nonempty X]
    (n : ℕ) (left right : Fin n → V)
    (hloopfree : ∀ e, left e ≠ right e)
    (T : ∀ w : V, ({e : Fin n // left e = w ∨ right e = w} → X) → ℝ) :
    (∑ x : Fin n → X, ∏ w, T w (fun e => x e)) ^ 2 ≤
      ∏ w, ∑ a, T w a ^ 2 := by
  classical
  let C : ℝ := Fintype.card (Fin n → X)
  have h := loopfreeGraph_local_expect_prod_le n left right hloopfree T
  have hs := mul_self_le_mul_self (abs_nonneg _) h
  have hsq :
      (𝔼 x : Fin n → X, ∏ w, T w (fun e => x e)) ^ 2 ≤
        ∏ w, 𝔼 a, T w a ^ 2 := by
    simpa only [← sq, sq_abs, ← Finset.prod_pow,
      Real.sq_sqrt (Finset.expect_nonneg fun _ _ => sq_nonneg _)] using hs
  have hscaled := mul_le_mul_of_nonneg_left hsq (sq_nonneg C)
  have hcard : (∏ w, (Fintype.card
      ({e : Fin n // left e = w ∨ right e = w} → X) : ℝ)) = C ^ 2 := by
    dsimp [C]
    exact_mod_cast loopfreeGraph_assignment_card (X := X) n left right hloopfree
  calc
    _ = C ^ 2 * (𝔼 x : Fin n → X, ∏ w, T w (fun e => x e)) ^ 2 := by
      rw [← mul_pow]
      congr 1
      exact (Fintype.card_mul_expect (fun x : Fin n → X => ∏ w, T w (fun e => x e))).symm
    _ ≤ C ^ 2 * ∏ w, 𝔼 a, T w a ^ 2 := hscaled
    _ = _ := by
      rw [← hcard, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro w _
      exact Fintype.card_mul_expect (fun a => T w a ^ 2)

theorem loopfreeGraph_local_sum_le {V X : Type*}
    [Fintype V] [Fintype X] [Nonempty X]
    (n : ℕ) (left right : Fin n → V)
    (hloopfree : ∀ e, left e ≠ right e)
    (T : ∀ w : V, ({e : Fin n // left e = w ∨ right e = w} → X) → ℝ) :
    |∑ x : Fin n → X, ∏ w, T w (fun e => x e)| ≤
      ∏ w, Real.sqrt (∑ a, T w a ^ 2) := by
  have h := loopfreeGraph_local_sum_sq_le n left right hloopfree T
  calc
    _ ≤ Real.sqrt (∏ w, ∑ a, T w a ^ 2) :=
      Real.le_sqrt_of_sq_le (by simpa only [sq_abs] using h)
    _ = _ := Real.sqrt_prod _ (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

end Pphi2Clean
