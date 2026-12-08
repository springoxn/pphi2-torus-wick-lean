import AImathPPhi2Clean.GibbsWickSlotDiagrams
import AImathPPhi2Clean.GibbsGraphLocalSlots
import Mathlib.Data.Fintype.EquivFin

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section
open scoped BigOperators Classical

namespace Pphi2Clean

def wickDiagramEndpoint {S : Type*} (D : List (S × S))
    (p : Fin D.length × Bool) : S :=
  if p.2 then (D.get p.1).1 else (D.get p.1).2

/-- The endpoints of an actual static Wick diagram enumerate all slots once. -/
theorem wickDiagramEndpoint_bijective {S : Type*} [Fintype S] [DecidableEq S]
    {q : ℕ} (block : S → Fin q) (n : ℕ) (D : List (S × S))
    (hD : D ∈ wickSlotDiagrams block n Finset.univ) :
    Function.Bijective (wickDiagramEndpoint D) := by
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  constructor
  · intro u
    have hu : u ∈ wickSlotDiagramSlots D := by
      rw [← List.mem_toFinset,
        wickSlotDiagrams_slots_toFinset block n Finset.univ D hD]
      exact Finset.mem_univ u
    obtain ⟨e, he, hu⟩ := List.mem_flatMap.mp hu
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp he
    change u ∈ [e.1, e.2] at hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with hu | hu
    · refine ⟨(i, true), ?_⟩
      change (D.get i).1 = u
      rw [hi]
      exact hu.symm
    · refine ⟨(i, false), ?_⟩
      change (D.get i).2 = u
      rw [hi]
      exact hu.symm
  · have hc := wickSlotDiagrams_card block n Finset.univ D hD
    simpa [Fintype.card_prod, Nat.mul_comm] using hc

def wickDiagramSlotEquiv {S : Type*} [Fintype S] [DecidableEq S]
    {q : ℕ} (block : S → Fin q) (n : ℕ) (D : List (S × S))
    (hD : D ∈ wickSlotDiagrams block n Finset.univ) :
    (Fin D.length × Bool) ≃ S :=
  Equiv.ofBijective (wickDiagramEndpoint D)
    (wickDiagramEndpoint_bijective block n D hD)

/-- Incident edges and the original slots at a Wick block have the same labels. -/
def wickDiagramIncidentSlotEquiv {S : Type*} [Fintype S] [DecidableEq S]
    {q : ℕ} (block : S → Fin q) (n : ℕ) (D : List (S × S))
    (hD : D ∈ wickSlotDiagrams block n Finset.univ) (b : Fin q) :
    {i : Fin D.length // block (D.get i).1 = b ∨ block (D.get i).2 = b} ≃
      {u : S // block u = b} := by
  classical
  let pick := fun i : {i : Fin D.length //
      block (D.get i).1 = b ∨ block (D.get i).2 = b} =>
    (i.val, decide (block (D.get i.val).1 = b))
  have hpick (i : {i : Fin D.length //
      block (D.get i).1 = b ∨ block (D.get i).2 = b}) :
      block (wickDiagramEndpoint D (pick i)) = b := by
    by_cases hl : block (D.get i.val).1 = b
    · simp only [pick, wickDiagramEndpoint, decide_eq_true_eq, ite_eq_left hl]
      exact hl
    · have hr := i.property.resolve_left hl
      simp only [pick, wickDiagramEndpoint, decide_eq_true_eq, ite_eq_right hl]
      exact hr
  let f := fun i => (⟨wickDiagramEndpoint D (pick i), hpick i⟩ :
    {u : S // block u = b})
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro i j hij
    have he : pick i = pick j :=
      (wickDiagramEndpoint_bijective block n D hD).injective
        (congrArg Subtype.val hij)
    exact Subtype.ext (congrArg Prod.fst he)
  · intro u
    obtain ⟨⟨i, side⟩, hi⟩ :=
      (wickDiagramEndpoint_bijective block n D hD).surjective u.val
    have hblock : block (wickDiagramEndpoint D (i, side)) = b :=
      (congrArg block hi).trans u.property
    cases side with
    | false =>
      have hr : block (D.get i).2 = b := by
        simpa [wickDiagramEndpoint] using hblock
      have hl : block (D.get i).1 ≠ b := by
        intro hl
        exact wickSlotDiagrams_loopfree block n Finset.univ D hD (D.get i)
          (List.get_mem D i) (hl.trans hr.symm)
      refine ⟨⟨i, Or.inr hr⟩, Subtype.ext ?_⟩
      simpa only [f, pick, wickDiagramEndpoint, decide_eq_true_eq, ite_eq_right hl,
        Bool.false_eq_true, ite_false] using hi
    | true =>
      have hl : block (D.get i).1 = b := by
        simpa [wickDiagramEndpoint] using hblock
      refine ⟨⟨i, Or.inl hl⟩, Subtype.ext ?_⟩
      simpa only [f, pick, wickDiagramEndpoint, decide_eq_true_eq, ite_eq_left hl,
        ite_true] using hi

/-- Each enumerated diagram contracts tensors on their original block slots
with constant one, independently of the coordinate dimension. -/
theorem wickDiagram_tensor_contraction_le {S X : Type*}
    [Fintype S] [DecidableEq S] [Fintype X] [Nonempty X]
    {q : ℕ} (block : S → Fin q) (n : ℕ) (D : List (S × S))
    (hD : D ∈ wickSlotDiagrams block n Finset.univ)
    (T : ∀ b : Fin q, ({u : S // block u = b} → X) → ℝ) :
    |∑ x : Fin D.length → X, ∏ b,
      T b (fun u => x ((wickDiagramIncidentSlotEquiv block n D hD b).symm u).val)| ≤
        ∏ b, Real.sqrt (∑ a, T b a ^ 2) := by
  classical
  let E := wickDiagramIncidentSlotEquiv block n D hD
  have hloop (i : Fin D.length) : block (D.get i).1 ≠ block (D.get i).2 :=
    wickSlotDiagrams_loopfree block n Finset.univ D hD (D.get i) (List.get_mem D i)
  have h := loopfreeGraph_local_sum_le D.length
    (fun i => block (D.get i).1) (fun i => block (D.get i).2) hloop
    (fun b a => T b (fun u => a ((E b).symm u)))
  apply le_trans h
  apply le_of_eq
  apply Finset.prod_congr rfl
  intro b _
  apply congrArg Real.sqrt
  convert Fintype.sum_equiv (Equiv.arrowCongr (E b) (Equiv.refl X))
    (fun a => T b (fun u => a ((E b).symm u)) ^ 2)
    (fun a => T b a ^ 2) (fun _ => rfl) using 1
  apply Finset.sum_congr
  · ext a
    simp
  · intro a _
    rfl

#print axioms wickDiagramEndpoint_bijective
#print axioms wickDiagramIncidentSlotEquiv
#print axioms wickDiagram_tensor_contraction_le

end Pphi2Clean
