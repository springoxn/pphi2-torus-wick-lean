import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section
open scoped BigOperators

namespace Pphi2Clean

theorem graph_expect_mul_le {X : Type*} [Fintype X] (f g : X → ℝ) :
    (𝔼 x, f x * g x) ≤
      Real.sqrt (𝔼 x, f x ^ 2) * Real.sqrt (𝔼 x, g x ^ 2) := by
  exact (Real.le_sqrt_of_sq_le
    (Finset.expect_mul_sq_le_sq_mul_sq Finset.univ f g)).trans_eq
      (Real.sqrt_mul (Finset.expect_nonneg fun x _ => sq_nonneg (f x)) _)

theorem graph_expect_fin_cons {X : Type*} [Fintype X] {n : ℕ}
    (f : (Fin (n + 1) → X) → ℝ) :
    (𝔼 x, f x) = 𝔼 y : Fin n → X, 𝔼 t : X, f (Fin.cons t y) := by
  calc
    _ = 𝔼 z : X × (Fin n → X), f (Fin.cons z.1 z.2) := by
      exact (Fintype.expect_equiv (Fin.consEquiv (fun _ => X))
        (fun z => f (Fin.cons z.1 z.2)) f (fun _ => rfl)).symm
    _ = 𝔼 t : X, 𝔼 y : Fin n → X, f (Fin.cons t y) := by
      simpa using Finset.expect_product Finset.univ Finset.univ
        (fun z : X × (Fin n → X) => f (Fin.cons z.1 z.2))
    _ = _ := Finset.expect_comm _ _ _

theorem graph_expect_two_factors {V X : Type*} [Fintype V] [Fintype X]
    [Nonempty X] (u v : V) (huv : u ≠ v) (f : V → X → ℝ)
    (hnonneg : ∀ w t, 0 ≤ f w t)
    (hconst : ∀ w, w ≠ u → w ≠ v → ∀ t t', f w t = f w t') :
    (𝔼 t, ∏ w, f w t) ≤ ∏ w, Real.sqrt (𝔼 t, f w t ^ 2) := by
  classical
  let t₀ : X := Classical.choice inferInstance
  let S := (Finset.univ.erase u).erase v
  have hextract (h : V → ℝ) :
      (∏ w, h w) = h u * h v * ∏ w ∈ S, h w := by
    rw [← Finset.mul_prod_erase Finset.univ h (Finset.mem_univ u)]
    rw [← Finset.mul_prod_erase (Finset.univ.erase u) h
      (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)]
    ring
  have hrest (t : X) : (∏ w ∈ S, f w t) = ∏ w ∈ S, f w t₀ := by
    apply Finset.prod_congr rfl
    intro w hw
    have hw' := Finset.mem_erase.mp hw
    exact hconst w (Finset.mem_erase.mp hw'.2).1 hw'.1 t t₀
  have hsqrt (w : V) (hw : w ∈ S) :
      Real.sqrt (𝔼 t, f w t ^ 2) = f w t₀ := by
    have hw' := Finset.mem_erase.mp hw
    have hc (t : X) := hconst w (Finset.mem_erase.mp hw'.2).1 hw'.1 t t₀
    simp_rw [hc]
    rw [Fintype.expect_const, Real.sqrt_sq (hnonneg w t₀)]
  calc
    _ = (𝔼 t, f u t * f v t) * ∏ w ∈ S, f w t₀ := by
      simp_rw [hextract, hrest]
      exact (Finset.expect_mul Finset.univ (fun t : X => f u t * f v t)
        (∏ w ∈ S, f w t₀)).symm
    _ ≤ (Real.sqrt (𝔼 t, f u t ^ 2) * Real.sqrt (𝔼 t, f v t ^ 2)) *
        ∏ w ∈ S, f w t₀ :=
      mul_le_mul_of_nonneg_right (graph_expect_mul_le _ _)
        (Finset.prod_nonneg fun w _ => hnonneg w t₀)
    _ = _ := by
      rw [hextract]
      congr 1
      exact (Finset.prod_congr rfl hsqrt).symm

theorem loopfreeGraph_expect_prod_le {V X : Type*} [Fintype V] [Fintype X]
    [Nonempty X] (n : ℕ) (left right : Fin n → V)
    (hloopfree : ∀ e, left e ≠ right e) (f : V → (Fin n → X) → ℝ)
    (hnonneg : ∀ w x, 0 ≤ f w x)
    (hdep : ∀ w x y,
      (∀ e, left e = w ∨ right e = w → x e = y e) → f w x = f w y) :
    (𝔼 x, ∏ w, f w x) ≤ ∏ w, Real.sqrt (𝔼 x, f w x ^ 2) := by
  classical
  induction n with
  | zero =>
      have hfun (w : V) : f w = fun _ => f w Fin.elim0 := by
        funext x
        exact congrArg (f w) (Subsingleton.elim _ _)
      have hprod : (fun x => ∏ w, f w x) = fun _ => ∏ w, f w Fin.elim0 := by
        funext x
        exact congrArg (fun x => ∏ w, f w x) (Subsingleton.elim _ _)
      rw [hprod, Fintype.expect_const]
      apply le_of_eq
      apply Finset.prod_congr rfl
      intro w _
      rw [hfun w, Fintype.expect_const, Real.sqrt_sq (hnonneg w Fin.elim0)]
  | succ n ih =>
      let g : V → (Fin n → X) → ℝ := fun w y =>
        Real.sqrt (𝔼 t : X, f w (Fin.cons t y) ^ 2)
      have hgpos (w : V) (y : Fin n → X) : 0 ≤ g w y := Real.sqrt_nonneg _
      have hgdep (w : V) (x y : Fin n → X)
          (hxy : ∀ e, left e.succ = w ∨ right e.succ = w → x e = y e) :
          g w x = g w y := by
        change Real.sqrt _ = Real.sqrt _
        apply congrArg Real.sqrt
        apply Finset.expect_congr rfl
        intro t _
        congr 1
        apply hdep
        intro e he
        refine Fin.cases ?_ (fun i => ?_) e he
        · intro _
          rfl
        · intro hi
          exact hxy i hi
      have hpoint (y : Fin n → X) :
          (𝔼 t : X, ∏ w, f w (Fin.cons t y)) ≤ ∏ w, g w y := by
        apply graph_expect_two_factors (left 0) (right 0) (hloopfree 0)
        · intro w t
          exact hnonneg w _
        · intro w hleft hright t t'
          apply hdep
          intro e he
          refine Fin.cases ?_ (fun i => ?_) e he
          · intro hi
            rcases hi with hi | hi
            · exact (hleft hi.symm).elim
            · exact (hright hi.symm).elim
          · intro _
            rfl
      have hg2 (w : V) : (𝔼 y, g w y ^ 2) = 𝔼 x, f w x ^ 2 := by
        calc
          _ = 𝔼 y : Fin n → X, 𝔼 t : X, f w (Fin.cons t y) ^ 2 := by
            apply Finset.expect_congr rfl
            intro y _
            exact Real.sq_sqrt (Finset.expect_nonneg fun t _ =>
              sq_nonneg (f w (Fin.cons t y)))
          _ = _ := (graph_expect_fin_cons (fun x => f w x ^ 2)).symm
      calc
        _ = 𝔼 y : Fin n → X, 𝔼 t : X, ∏ w, f w (Fin.cons t y) :=
          graph_expect_fin_cons (fun x => ∏ w, f w x)
        _ ≤ 𝔼 y : Fin n → X, ∏ w, g w y :=
          Finset.expect_le_expect fun y _ => hpoint y
        _ ≤ ∏ w, Real.sqrt (𝔼 y, g w y ^ 2) :=
          ih (fun e => left e.succ) (fun e => right e.succ)
            (fun e => hloopfree e.succ) g hgpos hgdep
        _ = _ := by
          apply Finset.prod_congr rfl
          intro w _
          exact congrArg Real.sqrt (hg2 w)

theorem loopfreeGraph_abs_expect_prod_le {V X : Type*} [Fintype V] [Fintype X]
    [Nonempty X] (n : ℕ) (left right : Fin n → V)
    (hloopfree : ∀ e, left e ≠ right e) (f : V → (Fin n → X) → ℝ)
    (hdep : ∀ w x y,
      (∀ e, left e = w ∨ right e = w → x e = y e) → f w x = f w y) :
    |𝔼 x, ∏ w, f w x| ≤ ∏ w, Real.sqrt (𝔼 x, f w x ^ 2) := by
  calc
    _ ≤ 𝔼 x, |∏ w, f w x| := Finset.abs_expect_le _ _
    _ = 𝔼 x, ∏ w, |f w x| := by simp_rw [Finset.abs_prod]
    _ ≤ ∏ w, Real.sqrt (𝔼 x, |f w x| ^ 2) :=
      loopfreeGraph_expect_prod_le n left right hloopfree (fun w x => |f w x|)
        (fun _ _ => abs_nonneg _) (fun w x y h => congrArg abs (hdep w x y h))
    _ = _ := by simp_rw [sq_abs]

end Pphi2Clean
