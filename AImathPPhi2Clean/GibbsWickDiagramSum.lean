import AImathPPhi2Clean.GibbsWickDiagramContraction
import AImathPPhi2Clean.GibbsWickTensorMoments

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section
open scoped BigOperators Classical
open MeasureTheory ProbabilityTheory

namespace Pphi2Clean

theorem wickSlotDiagramWeight_eq_indicator {S : Type*} {d : ℕ}
    (c : S → Fin d) (D : List (S × S)) :
    wickSlotDiagramWeight c D =
      if (∀ e ∈ D, c e.1 = c e.2) then 1 else 0 := by
  induction D with
  | nil => simp [wickSlotDiagramWeight]
  | cons e D ih =>
    change (if c e.2 = c e.1 then (1 : ℝ) else 0) *
      wickSlotDiagramWeight c D = _
    rw [ih]
    by_cases he : c e.1 = c e.2
    · rw [ite_eq_left he.symm, one_mul]
      simp only [List.forall_mem_cons, he, true_and]
    · rw [ite_eq_right (Ne.symm he), zero_mul]
      simp only [List.forall_mem_cons, he, false_and, ite_false]

/-- An edge coordinate induces the same coordinate on its two endpoint slots. -/
def wickDiagramCoordinate {S : Type*} [Fintype S] [DecidableEq S]
    {q d : ℕ} (block : S → Fin q) (n : ℕ) (D : List (S × S))
    (hD : D ∈ wickSlotDiagrams block n Finset.univ)
    (x : Fin D.length → Fin d) (u : S) : Fin d :=
  x ((wickDiagramSlotEquiv block n D hD).symm u).1

theorem wickDiagramCoordinate_endpoint {S : Type*} [Fintype S] [DecidableEq S]
    {q d : ℕ} (block : S → Fin q) (n : ℕ) (D : List (S × S))
    (hD : D ∈ wickSlotDiagrams block n Finset.univ)
    (x : Fin D.length → Fin d) (p : Fin D.length × Bool) :
    wickDiagramCoordinate block n D hD x (wickDiagramEndpoint D p) = x p.1 := by
  change x ((wickDiagramSlotEquiv block n D hD).symm
    ((wickDiagramSlotEquiv block n D hD) p)).1 = x p.1
  rw [Equiv.symm_apply_apply]

theorem wickDiagramCoordinate_matches {S : Type*} [Fintype S] [DecidableEq S]
    {q d : ℕ} (block : S → Fin q) (n : ℕ) (D : List (S × S))
    (hD : D ∈ wickSlotDiagrams block n Finset.univ)
    (x : Fin D.length → Fin d) :
    ∀ e ∈ D, wickDiagramCoordinate block n D hD x e.1 =
      wickDiagramCoordinate block n D hD x e.2 := by
  intro e he
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp he
  have hl := wickDiagramCoordinate_endpoint block n D hD x (i, true)
  have hr := wickDiagramCoordinate_endpoint block n D hD x (i, false)
  exact hl.trans hr.symm

theorem wickDiagramCoordinate_reconstruct {S : Type*} [Fintype S] [DecidableEq S]
    {q d : ℕ} (block : S → Fin q) (n : ℕ) (D : List (S × S))
    (hD : D ∈ wickSlotDiagrams block n Finset.univ)
    (c : S → Fin d) (hc : ∀ e ∈ D, c e.1 = c e.2) :
    wickDiagramCoordinate block n D hD (fun i => c (D.get i).1) = c := by
  funext u
  obtain ⟨⟨i, side⟩, rfl⟩ := (wickDiagramEndpoint_bijective block n D hD).surjective u
  rw [wickDiagramCoordinate_endpoint]
  cases side with
  | false => exact hc (D.get i) (List.get_mem D i)
  | true => rfl

/-- The coordinate equality indicators remove precisely the redundant endpoint
coordinates, with no dimension-dependent multiplicity. -/
theorem wickSlotDiagram_weighted_sum_eq {S : Type*} [Fintype S] [DecidableEq S]
    {q d : ℕ} (block : S → Fin q) (n : ℕ) (D : List (S × S))
    (hD : D ∈ wickSlotDiagrams block n Finset.univ)
    (F : (S → Fin d) → ℝ) :
    (∑ c, wickSlotDiagramWeight c D * F c) =
      ∑ x : Fin D.length → Fin d, F (wickDiagramCoordinate block n D hD x) := by
  classical
  symm
  apply Finset.sum_bij_ne_zero
    (fun x _ _ => wickDiagramCoordinate block n D hD x)
  · intro x _ _
    exact Finset.mem_univ _
  · intro x _ _ y _ _ hxy
    funext i
    have he := congrFun hxy (wickDiagramEndpoint D (i, true))
    simpa only [wickDiagramCoordinate_endpoint] using he
  · intro c _ hc
    have hmatch : ∀ e ∈ D, c e.1 = c e.2 := by
      by_contra h
      rw [wickSlotDiagramWeight_eq_indicator, ite_eq_right h, zero_mul] at hc
      exact hc rfl
    refine ⟨fun i => c (D.get i).1, Finset.mem_univ _, ?_, ?_⟩
    · simpa only [wickDiagramCoordinate_reconstruct block n D hD c hmatch] using
        (mul_ne_zero_iff.mp hc).2
    · exact wickDiagramCoordinate_reconstruct block n D hD c hmatch
  · intro x _ _
    rw [wickSlotDiagramWeight_eq_indicator,
      ite_eq_left (wickDiagramCoordinate_matches block n D hD x), one_mul]

theorem wickDiagramCoordinate_incident {S : Type*} [Fintype S] [DecidableEq S]
    {q d : ℕ} (block : S → Fin q) (n : ℕ) (D : List (S × S))
    (hD : D ∈ wickSlotDiagrams block n Finset.univ)
    (x : Fin D.length → Fin d) (b : Fin q)
    (i : {i : Fin D.length // block (D.get i).1 = b ∨ block (D.get i).2 = b}) :
    wickDiagramCoordinate block n D hD x
      (wickDiagramIncidentSlotEquiv block n D hD b i).val = x i.val := by
  change wickDiagramCoordinate block n D hD x
    (wickDiagramEndpoint D (i.val, decide (block (D.get i.val).1 = b))) = x i.val
  exact wickDiagramCoordinate_endpoint block n D hD x _

/-- Each actual weighted diagram contracts the original block tensors with
constant one. The only dimension hypothesis is nonempty noise coordinates. -/
theorem wickSlotDiagram_weighted_tensor_sum_le
    {S : Type*} [Fintype S] [DecidableEq S]
    {q d : ℕ} [Nonempty (Fin d)] (block : S → Fin q)
    (n : ℕ) (D : List (S × S))
    (hD : D ∈ wickSlotDiagrams block n Finset.univ)
    (T : ∀ b : Fin q, ({u : S // block u = b} → Fin d) → ℝ) :
    |∑ c : S → Fin d, wickSlotDiagramWeight c D *
        ∏ b, T b (fun u => c u.val)| ≤
      ∏ b, Real.sqrt (∑ a, T b a ^ 2) := by
  classical
  rw [wickSlotDiagram_weighted_sum_eq block n D hD]
  have hlocal (x : Fin D.length → Fin d) (b : Fin q) :
      (fun u : {u : S // block u = b} =>
        wickDiagramCoordinate block n D hD x u.val) =
      (fun u => x ((wickDiagramIncidentSlotEquiv block n D hD b).symm u).val) := by
    funext u
    have h := wickDiagramCoordinate_incident block n D hD x b
      ((wickDiagramIncidentSlotEquiv block n D hD b).symm u)
    simpa only [Equiv.apply_symm_apply] using h
  simp_rw [hlocal]
  exact wickDiagram_tensor_contraction_le block n D hD T

#print axioms wickSlotDiagram_weighted_sum_eq
#print axioms wickSlotDiagram_weighted_tensor_sum_le

/-- The exact Gaussian slot moments inherit the diagram count times the
product of tensor Hilbert--Schmidt norms, uniformly in noise dimension. -/
theorem wickSlotMoment_weighted_tensor_sum_le
    {S : Type*} [Fintype S] [DecidableEq S]
    {q d : ℕ} [Nonempty (Fin d)] (block : S → Fin q)
    (n : ℕ) (hn : Fintype.card S ≤ n)
    (T : ∀ b : Fin q, ({u : S // block u = b} → Fin d) → ℝ) :
    |∑ c : S → Fin d, (∏ b, T b (fun u => c u.val)) *
        wickSlotMoment Finset.univ block c| ≤
      ((Fintype.card S + 1) ^ n : ℕ) *
        ∏ b, Real.sqrt (∑ a, T b a ^ 2) := by
  classical
  let A := ∏ b, Real.sqrt (∑ a, T b a ^ 2)
  have hA : 0 ≤ A := Finset.prod_nonneg (fun _ _ => Real.sqrt_nonneg _)
  let diagrams := wickSlotDiagrams block n Finset.univ
  have hlist (l : List (List (S × S))) (hl : ∀ D ∈ l, D ∈ diagrams) :
      |∑ c : S → Fin d, (∏ b, T b (fun u => c u.val)) *
          (l.map (wickSlotDiagramWeight c)).sum| ≤ (l.length : ℝ) * A := by
    induction l with
    | nil => simp
    | cons D l ih =>
      simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib,
        List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      apply le_trans (abs_add_le _ _)
      have hd : |∑ c : S → Fin d, (∏ b, T b (fun u => c u.val)) *
          wickSlotDiagramWeight c D| ≤ A := by
        simpa only [mul_comm] using
          wickSlotDiagram_weighted_tensor_sum_le block n D (hl D (by simp)) T
      have ht := ih (fun E hE => hl E (List.mem_cons_of_mem D hE))
      simpa only [add_comm] using add_le_add hd ht
  have htotal := hlist diagrams (fun _ h => h)
  have hcount : (diagrams.length : ℝ) ≤ ((Fintype.card S + 1) ^ n : ℕ) := by
    exact_mod_cast wickSlotDiagrams_length_le block n (Finset.univ : Finset S)
  have heq (c : S → Fin d) := wickSlotMoment_eq_diagrams block c n
    Finset.univ (by simpa only [Finset.card_univ] using hn)
  simp_rw [heq]
  exact htotal.trans (mul_le_mul_of_nonneg_right hcount hA)

#print axioms wickSlotMoment_weighted_tensor_sum_le

/-- The weighted slot estimate applies directly to the actual Gaussian integral. -/
theorem wickSlotIntegral_weighted_tensor_sum_le
    {S : Type*} [Fintype S] [DecidableEq S]
    {q d : ℕ} [Nonempty (Fin d)] (block : S → Fin q)
    (n : ℕ) (hn : Fintype.card S ≤ n)
    (T : ∀ b : Fin q, ({u : S // block u = b} → Fin d) → ℝ) :
    |∫ x, ∑ c : S → Fin d, (∏ b, T b (fun u => c u.val)) *
        ∏ b, wickMultiEval (wickSlotCounts Finset.univ block c b) x
        ∂LatticeGaussian.productGaussian d 1| ≤
      ((Fintype.card S + 1) ^ n : ℕ) *
        ∏ b, Real.sqrt (∑ a, T b a ^ 2) := by
  classical
  rw [integral_finsetSum _ (fun c _ =>
    (wickMultiEval_multiblock_integrable
      (wickSlotCounts Finset.univ block c)).const_mul _)]
  simp_rw [integral_const_mul]
  exact wickSlotMoment_weighted_tensor_sum_le block n hn T

#print axioms wickSlotIntegral_weighted_tensor_sum_le

end Pphi2Clean
