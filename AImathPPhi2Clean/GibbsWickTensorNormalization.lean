import AImathPPhi2Clean.GibbsWickOrthogonality
import Mathlib.GroupTheory.Perm.DomMulAct
import Mathlib.GroupTheory.GroupAction.Quotient

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace Pphi2Clean

/-- Multiplicities of the coordinates of an ordered tensor index. -/
def wickTupleCounts {d j : ℕ} (a : Fin j → Fin d) (i : Fin d) : ℕ :=
  Fintype.card {r : Fin j // a r = i}

theorem wickTupleCounts_sum {d j : ℕ} (a : Fin j → Fin d) :
    ∑ i, wickTupleCounts a i = j := by
  simpa [wickTupleCounts] using Fintype.card_congr (Equiv.sigmaFiberEquiv a)

theorem wickTupleCounts_comp_perm {d j : ℕ} (a : Fin j → Fin d)
    (e : Equiv.Perm (Fin j)) : wickTupleCounts (a ∘ e) = wickTupleCounts a := by
  funext i
  exact Fintype.card_congr (Equiv.subtypeEquiv e (fun r => Iff.rfl))

theorem wickTupleCounts_eq_iff {d j : ℕ} (a b : Fin j → Fin d) :
    wickTupleCounts a = wickTupleCounts b ↔ ∃ e : Equiv.Perm (Fin j), a ∘ e = b := by
  constructor
  · intro h
    let e := Equiv.ofFiberEquiv (f := b) (g := a)
      (fun i => Fintype.equivOfCardEq (congrFun h i).symm)
    exact ⟨e, funext (Equiv.ofFiberEquiv_map _)⟩
  · rintro ⟨e, rfl⟩
    exact (wickTupleCounts_comp_perm a e).symm

theorem wickTupleCounts_fiber_card {d j : ℕ} (a : Fin j → Fin d) :
    Fintype.card {b : Fin j → Fin d // wickTupleCounts b = wickTupleCounts a} *
      (∏ i, (wickTupleCounts a i).factorial) = j.factorial := by
  classical
  let G := DomMulAct (Equiv.Perm (Fin j))
  let : Fintype G := Fintype.ofEquiv (Equiv.Perm (Fin j)) DomMulAct.mk
  have orbit_eq : MulAction.orbit G a =
      {b | wickTupleCounts b = wickTupleCounts a} := by
    ext b
    rw [MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨g, rfl⟩
      exact wickTupleCounts_comp_perm a (DomMulAct.mk.symm g)
    · intro h
      obtain ⟨e, he⟩ := (wickTupleCounts_eq_iff a b).mp h.symm
      exact ⟨DomMulAct.mk e, he⟩
  have stabilizer_card : Fintype.card (MulAction.stabilizer G a) =
      ∏ i, (wickTupleCounts a i).factorial := by
    calc
      _ = Fintype.card {g : Equiv.Perm (Fin j) // a ∘ g = a} :=
        Fintype.card_congr (Equiv.subtypeEquiv DomMulAct.mk.symm
          (fun _ => DomMulAct.mem_stabilizer_iff))
      _ = _ := DomMulAct.stabilizer_card a
  have h := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G a
  have orbit_card := Fintype.card_congr
    (Equiv.subtypeEquiv (Equiv.refl _) (fun b => Set.ext_iff.mp orbit_eq b))
  have group_card : Fintype.card G = j.factorial := by
    calc
      _ = Fintype.card (Equiv.Perm (Fin j)) := Fintype.card_congr DomMulAct.mk.symm
      _ = _ := by rw [Fintype.card_perm, Fintype.card_fin]
  rw [orbit_card, stabilizer_card, group_card] at h
  exact h

/-- The multiindices attained by tensors of order `j` in dimension `d`. -/
def wickTupleProfiles (d j : ℕ) : Finset (Fin d → ℕ) :=
  Finset.univ.image (wickTupleCounts (d := d) (j := j))

theorem mem_wickTupleProfiles_iff {d j : ℕ} (α : Fin d → ℕ) :
    α ∈ wickTupleProfiles d j ↔ ∑ i, α i = j := by
  classical
  constructor
  · intro h
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h
    exact wickTupleCounts_sum a
  · intro h
    let T := Σ i : Fin d, Fin (α i)
    have hc : Fintype.card (Fin j) = Fintype.card T := by
      simpa [T] using h.symm
    let e : Fin j ≃ T := Fintype.equivOfCardEq hc
    let a : Fin j → Fin d := fun r => (e r).1
    have ha : wickTupleCounts a = α := by
      funext i
      let fiberEquiv : {t : T // t.1 = i} ≃ Fin (α i) :=
        { toFun := fun t => t.property ▸ t.val.2
          invFun := fun r => ⟨⟨i, r⟩, rfl⟩
          left_inv := by rintro ⟨⟨k, r⟩, rfl⟩; rfl
          right_inv := fun _ => rfl }
      calc
        wickTupleCounts a i = Fintype.card {t : T // t.1 = i} :=
          Fintype.card_congr (Equiv.subtypeEquiv e (fun _ => Iff.rfl))
        _ = Fintype.card (Fin (α i)) := Fintype.card_congr fiberEquiv
        _ = α i := Fintype.card_fin _
    exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩

/-- The factorial weight in the Gaussian Wick orthogonality formula. -/
def wickMultiFactorial {d : ℕ} (α : Fin d → ℕ) : ℝ :=
  ∏ i, ((α i).factorial : ℝ)

theorem wickTuple_weighted_sum {d j : ℕ} (F : (Fin d → ℕ) → ℝ) :
    (∑ a : Fin j → Fin d,
      F (wickTupleCounts a) * wickMultiFactorial (wickTupleCounts a) /
        (j.factorial : ℝ)) = ∑ α ∈ wickTupleProfiles d j, F α := by
  classical
  have hj : (j.factorial : ℝ) ≠ 0 := by positivity
  symm
  unfold wickTupleProfiles
  apply Finset.sum_image'
  intro a _
  have hc :
      ((Finset.univ.filter fun b : Fin j → Fin d =>
        wickTupleCounts b = wickTupleCounts a).card : ℝ) *
          wickMultiFactorial (wickTupleCounts a) = (j.factorial : ℝ) := by
    have h := congrArg (fun n : ℕ => (n : ℝ)) (wickTupleCounts_fiber_card a)
    simpa [wickMultiFactorial, Fintype.card_subtype] using h
  calc
    F (wickTupleCounts a) =
        ((Finset.univ.filter fun b : Fin j → Fin d =>
          wickTupleCounts b = wickTupleCounts a).card : ℝ) *
          (F (wickTupleCounts a) * wickMultiFactorial (wickTupleCounts a) /
            (j.factorial : ℝ)) := by
              rw [mul_div_assoc, mul_left_comm, ← mul_div_assoc, hc, div_self hj, mul_one]
    _ = _ := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_congr rfl
      intro b hb
      rw [(Finset.mem_filter.mp hb).2]

/-- Symmetric ordered tensor attached to multiindex Wick coefficients. -/
def wickOrderedTensor {d j : ℕ} (c : (Fin d → ℕ) → ℝ)
    (a : Fin j → Fin d) : ℝ :=
  c (wickTupleCounts a) * wickMultiFactorial (wickTupleCounts a) /
    (j.factorial : ℝ)

theorem wickOrderedTensor_symmetric {d j : ℕ} (c : (Fin d → ℕ) → ℝ)
    (a : Fin j → Fin d) (e : Equiv.Perm (Fin j)) :
    wickOrderedTensor c (a ∘ e) = wickOrderedTensor c a := by
  simp only [wickOrderedTensor, wickTupleCounts_comp_perm]

theorem wickOrderedTensor_reconstruct {d j : ℕ}
    (c : (Fin d → ℕ) → ℝ) (x : Fin d → ℝ) :
    (∑ a : Fin j → Fin d,
      wickOrderedTensor c a * wickMultiEval (wickTupleCounts a) x) =
        ∑ α ∈ wickTupleProfiles d j, c α * wickMultiEval α x := by
  convert wickTuple_weighted_sum (j := j) (fun α => c α * wickMultiEval α x) using 1
  apply Finset.sum_congr rfl
  intro a _
  simp only [wickOrderedTensor]
  ring

theorem wickOrderedTensor_sq_sum {d j : ℕ} (c : (Fin d → ℕ) → ℝ) :
    (j.factorial : ℝ) * (∑ a : Fin j → Fin d, wickOrderedTensor c a ^ 2) =
      ∑ α ∈ wickTupleProfiles d j, c α ^ 2 * wickMultiFactorial α := by
  have hj : (j.factorial : ℝ) ≠ 0 := by positivity
  rw [Finset.mul_sum]
  convert wickTuple_weighted_sum (j := j) (fun α => c α ^ 2 * wickMultiFactorial α) using 1
  apply Finset.sum_congr rfl
  intro a _
  simp only [wickOrderedTensor]
  field_simp

theorem wickOrderedTensor_L2_normalization {d j : ℕ} (c : (Fin d → ℕ) → ℝ) :
    (j.factorial : ℝ) * (∑ a : Fin j → Fin d, wickOrderedTensor c a ^ 2) =
      ‖∑ α ∈ wickTupleProfiles d j, c α • wickL2MultiEval α‖ ^ 2 := by
  rw [wickOrderedTensor_sq_sum, wickL2MultiEval_sum_norm_sq]
  rfl

#print axioms wickTupleCounts_sum
#print axioms wickTupleCounts_comp_perm
#print axioms wickTupleCounts_eq_iff
#print axioms wickTupleCounts_fiber_card
#print axioms mem_wickTupleProfiles_iff
#print axioms wickTuple_weighted_sum
#print axioms wickOrderedTensor_symmetric
#print axioms wickOrderedTensor_reconstruct
#print axioms wickOrderedTensor_sq_sum
#print axioms wickOrderedTensor_L2_normalization

end Pphi2Clean
