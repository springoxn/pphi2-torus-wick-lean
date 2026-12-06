import AImathPPhi2Clean.GibbsWickSlotRecurrence

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical

namespace Pphi2Clean

/-- The enumeration uses only labels and blocks, independently of noise coordinates. -/
def wickSlotDiagrams {S : Type*} [DecidableEq S] {q : ℕ}
    (block : S → Fin q) : ℕ → Finset S → List (List (S × S))
  | 0, s => if s.Nonempty then [] else [[]]
  | n + 1, s => if h : s.Nonempty then
      let p := h.choose
      ((s.filter (fun t => block t ≠ block p)).toList).flatMap fun t =>
        (wickSlotDiagrams block n ((s.erase p).erase t)).map fun D => (p, t) :: D
    else [[]]

def wickSlotDiagramWeight {S : Type*} {d : ℕ} (coordinate : S → Fin d) :
    List (S × S) → ℝ
  | [] => 1
  | (p, t) :: D => (if coordinate t = coordinate p then 1 else 0) *
      wickSlotDiagramWeight coordinate D

theorem wickSlotDiagramWeight_prefix {S : Type*} {d : ℕ}
    (coordinate : S → Fin d) (p t : S) (D : List (List (S × S))) :
    ((D.map fun E => (p, t) :: E).map (wickSlotDiagramWeight coordinate)).sum =
      if coordinate t = coordinate p then
        (D.map (wickSlotDiagramWeight coordinate)).sum else 0 := by
  by_cases h : coordinate t = coordinate p <;>
    simp [List.map_map, Function.comp_def, wickSlotDiagramWeight, h]

private theorem sum_map_flatMap {A B : Type*} (l : List A)
    (f : A → List B) (g : B → ℝ) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

theorem wickSlotDiagrams_empty {S : Type*} [DecidableEq S] {q : ℕ}
    (block : S → Fin q) (n : ℕ) : wickSlotDiagrams block n ∅ = [[]] := by
  cases n <;> simp [wickSlotDiagrams]

theorem wickSlotMoment_eq_diagrams {S : Type*} [DecidableEq S] {q d : ℕ}
    (block : S → Fin q) (coordinate : S → Fin d) (n : ℕ) (s : Finset S)
    (hn : s.card ≤ n) :
    wickSlotMoment s block coordinate =
      ((wickSlotDiagrams block n s).map (wickSlotDiagramWeight coordinate)).sum := by
  induction n generalizing s with
  | zero =>
      have hs : s = ∅ := Finset.card_eq_zero.mp (by omega)
      subst s
      simp [wickSlotDiagrams_empty, wickSlotMoment_empty, wickSlotDiagramWeight]
  | succ n ih =>
      by_cases hs : s.Nonempty
      · let p := hs.choose
        have hp : p ∈ s := hs.choose_spec
        rw [wickSlotMoment_recurrence s block coordinate p hp]
        rw [wickSlotDiagrams, dite_eq_left hs]
        change (∑ t ∈ s, if block t ≠ block p ∧ coordinate t = coordinate p then
            wickSlotMoment ((s.erase p).erase t) block coordinate else 0) =
          (((s.filter (fun t => block t ≠ block p)).toList.flatMap fun t =>
            (wickSlotDiagrams block n ((s.erase p).erase t)).map fun D => (p, t) :: D).map
              (wickSlotDiagramWeight coordinate)).sum
        rw [sum_map_flatMap]
        simp only [wickSlotDiagramWeight_prefix, Finset.sum_map_toList]
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro t ht
        by_cases hb : block t ≠ block p
        · have hcard : ((s.erase p).erase t).card ≤ n := by
            have h₁ := Finset.card_erase_lt_of_mem hp
            have h₂ := Finset.card_erase_le (s := s.erase p) (a := t)
            omega
          rw [ih _ hcard]
          by_cases hc : coordinate t = coordinate p <;> simp [hb, hc]
        · simp [hb]
      · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
        subst s
        simp [wickSlotDiagrams_empty, wickSlotMoment_empty, wickSlotDiagramWeight]

/-- Every generated edge connects different Wick blocks. -/
theorem wickSlotDiagrams_loopfree {S : Type*} [DecidableEq S] {q : ℕ}
    (block : S → Fin q) (n : ℕ) (s : Finset S) (D : List (S × S))
    (hD : D ∈ wickSlotDiagrams block n s) :
    ∀ e ∈ D, block e.1 ≠ block e.2 := by
  induction n generalizing s D with
  | zero =>
      by_cases hs : s.Nonempty
      · simp [wickSlotDiagrams, hs] at hD
      · simp [wickSlotDiagrams, hs] at hD
        subst D
        simp
  | succ n ih =>
      by_cases hs : s.Nonempty
      · rw [wickSlotDiagrams, dite_eq_left hs] at hD
        obtain ⟨t, ht, hm⟩ := List.mem_flatMap.mp hD
        obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hm
        have hb : block t ≠ block hs.choose := (Finset.mem_filter.mp
          (Finset.mem_toList.mp ht)).2
        intro e he
        rcases List.mem_cons.mp he with he | he
        · subst e
          exact Ne.symm hb
        · exact ih _ _ hE e he
      · simp [wickSlotDiagrams, hs] at hD
        subst D
        simp

def wickSlotDiagramSlots {S : Type*} (D : List (S × S)) : List S :=
  D.flatMap fun e => [e.1, e.2]

/-- Every retained slot occurs exactly once in a generated diagram. -/
theorem wickSlotDiagrams_slot_count {S : Type*} [DecidableEq S] {q : ℕ}
    (block : S → Fin q) (n : ℕ) (s : Finset S) (D : List (S × S))
    (hD : D ∈ wickSlotDiagrams block n s) (u : S) :
    (wickSlotDiagramSlots D).count u = if u ∈ s then 1 else 0 := by
  induction n generalizing s D with
  | zero =>
      by_cases hs : s.Nonempty
      · simp [wickSlotDiagrams, hs] at hD
      · have he := Finset.not_nonempty_iff_eq_empty.mp hs
        subst s
        simp [wickSlotDiagrams] at hD
        subst D
        simp [wickSlotDiagramSlots]
  | succ n ih =>
      by_cases hs : s.Nonempty
      · rw [wickSlotDiagrams, dite_eq_left hs] at hD
        obtain ⟨t, ht, hm⟩ := List.mem_flatMap.mp hD
        obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hm
        have ht' := Finset.mem_filter.mp (Finset.mem_toList.mp ht)
        have hp : hs.choose ∈ s := hs.choose_spec
        have htp : t ≠ hs.choose := fun he => ht'.2 (congrArg block he)
        have hcount := ih _ _ hE
        change ([hs.choose, t] ++ wickSlotDiagramSlots E).count u = _
        rw [List.count_append, hcount]
        by_cases hu : u = hs.choose
        · subst u
          simp [hp, htp]
        · by_cases hut : u = t
          · subst u
            simp [ht'.1, hu, Ne.symm htp]
          · simp [Finset.mem_erase, hu, hut, Ne.symm hu, Ne.symm hut]
      · have he := Finset.not_nonempty_iff_eq_empty.mp hs
        subst s
        simp [wickSlotDiagrams] at hD
        subst D
        simp [wickSlotDiagramSlots]

theorem wickSlotDiagrams_slots_nodup {S : Type*} [DecidableEq S] {q : ℕ}
    (block : S → Fin q) (n : ℕ) (s : Finset S) (D : List (S × S))
    (hD : D ∈ wickSlotDiagrams block n s) : (wickSlotDiagramSlots D).Nodup := by
  apply List.nodup_iff_count_le_one.mpr
  intro u
  rw [wickSlotDiagrams_slot_count block n s D hD u]
  split <;> omega

theorem wickSlotDiagrams_slots_toFinset {S : Type*} [DecidableEq S] {q : ℕ}
    (block : S → Fin q) (n : ℕ) (s : Finset S) (D : List (S × S))
    (hD : D ∈ wickSlotDiagrams block n s) :
    (wickSlotDiagramSlots D).toFinset = s := by
  ext u
  rw [List.mem_toFinset, ← List.count_pos_iff,
    wickSlotDiagrams_slot_count block n s D hD u]
  by_cases hu : u ∈ s <;> simp [hu]

theorem wickSlotDiagramSlots_length {S : Type*} (D : List (S × S)) :
    (wickSlotDiagramSlots D).length = 2 * D.length := by
  induction D with
  | nil => simp [wickSlotDiagramSlots]
  | cons e D ih =>
      change ([e.1, e.2] ++ wickSlotDiagramSlots D).length = _
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega

theorem wickSlotDiagrams_card {S : Type*} [DecidableEq S] {q : ℕ}
    (block : S → Fin q) (n : ℕ) (s : Finset S) (D : List (S × S))
    (hD : D ∈ wickSlotDiagrams block n s) : 2 * D.length = s.card := by
  rw [← wickSlotDiagramSlots_length]
  rw [← List.toFinset_card_of_nodup (wickSlotDiagrams_slots_nodup block n s D hD),
    wickSlotDiagrams_slots_toFinset block n s D hD]

private theorem list_length_flatMap_le {A B : Type*} (l : List A)
    (f : A → List B) (bound : ℕ) (hbound : ∀ a ∈ l, (f a).length ≤ bound) :
    (l.flatMap f).length ≤ l.length * bound := by
  induction l with
  | nil => simp
  | cons a l ih =>
      have ha : (f a).length ≤ bound := hbound a (by simp)
      have htail : ∀ x ∈ l, (f x).length ≤ bound := by
        intro x hx
        exact hbound x (by simp [hx])
      have h := ih htail
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, one_mul]
      omega

private theorem list_sum_le_length (l : List ℝ)
    (h : ∀ x ∈ l, x ≤ 1) : l.sum ≤ l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
      have hx : x ≤ 1 := h x (by simp)
      have htail : ∀ y ∈ l, y ≤ 1 := by
        intro y hy
        exact h y (by simp [hy])
      have hs := ih htail
      simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith

theorem wickSlotDiagramWeight_nonneg {S : Type*} {d : ℕ}
    (coordinate : S → Fin d) (D : List (S × S)) :
    0 ≤ wickSlotDiagramWeight coordinate D := by
  induction D with
  | nil => simp [wickSlotDiagramWeight]
  | cons e D ih =>
      by_cases h : coordinate e.2 = coordinate e.1 <;>
        simp [wickSlotDiagramWeight, h, ih]

theorem wickSlotDiagramWeight_le_one {S : Type*} {d : ℕ}
    (coordinate : S → Fin d) (D : List (S × S)) :
    wickSlotDiagramWeight coordinate D ≤ 1 := by
  induction D with
  | nil => simp [wickSlotDiagramWeight]
  | cons e D ih =>
      by_cases h : coordinate e.2 = coordinate e.1 <;>
        simp [wickSlotDiagramWeight, h, ih]

/-- The number of generated diagrams is bounded by the slot count to the recursion depth. -/
theorem wickSlotDiagrams_length_le {S : Type*} [DecidableEq S] {q : ℕ}
    (block : S → Fin q) (n : ℕ) (s : Finset S) :
    (wickSlotDiagrams block n s).length ≤ (s.card + 1) ^ n := by
  induction n generalizing s with
  | zero =>
      by_cases hs : s.Nonempty
      · simp [wickSlotDiagrams, hs]
      · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
        subst s
        simp [wickSlotDiagrams]
  | succ n ih =>
      by_cases hs : s.Nonempty
      · rw [wickSlotDiagrams, dite_eq_left hs]
        let p := hs.choose
        let l := (s.filter (fun t => block t ≠ block p)).toList
        have hchild (t : S) (ht : t ∈ l) :
            ((wickSlotDiagrams block n ((s.erase p).erase t)).map
              (fun D => (p, t) :: D)).length ≤ (s.card + 1) ^ n := by
          have hrec := ih ((s.erase p).erase t)
          have hc1 : (s.erase p).card ≤ s.card := Finset.card_erase_le
          have hc2 : ((s.erase p).erase t).card ≤ (s.erase p).card := Finset.card_erase_le
          have hc : ((s.erase p).erase t).card ≤ s.card := le_trans hc2 hc1
          have hc' : ((s.erase p).erase t).card + 1 ≤ s.card + 1 := Nat.add_le_add_right hc 1
          simpa only [List.length_map] using le_trans hrec (Nat.pow_le_pow_left hc' n)
        have hflat := list_length_flatMap_le l
          (fun t => (wickSlotDiagrams block n ((s.erase p).erase t)).map
            (fun D => (p, t) :: D)) ((s.card + 1) ^ n) hchild
        have hl : l.length ≤ s.card + 1 := by
          dsimp [l]
          exact le_trans (by simpa using
            (Finset.card_filter_le (s := s) (p := fun t => block t ≠ block p))) (Nat.le_succ _)
        change (l.flatMap (fun t => (wickSlotDiagrams block n ((s.erase p).erase t)).map
          (fun D => (p, t) :: D))).length ≤ (s.card + 1) ^ (n + 1)
        calc
          _ ≤ l.length * (s.card + 1) ^ n := hflat
          _ ≤ (s.card + 1) * (s.card + 1) ^ n := Nat.mul_le_mul_right _ hl
          _ = (s.card + 1) ^ (n + 1) := by
            rw [pow_succ]
            exact Nat.mul_comm _ _
      · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
        subst s
        simp [wickSlotDiagrams]

/-- A degree-m slot Wick moment has an explicit finite pairing-count bound. -/
theorem wickSlotMoment_le_card_pow {S : Type*} [DecidableEq S] {q d : ℕ}
    (block : S → Fin q) (coordinate : S → Fin d) (n : ℕ) (s : Finset S)
    (hn : s.card ≤ n) :
    wickSlotMoment s block coordinate ≤ ((s.card + 1 : ℕ) : ℝ) ^ n := by
  rw [wickSlotMoment_eq_diagrams block coordinate n s hn]
  have hsum := list_sum_le_length
    ((wickSlotDiagrams block n s).map (wickSlotDiagramWeight coordinate)) (by
      intro x hx
      obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hx
      exact wickSlotDiagramWeight_le_one coordinate D)
  have hlen := wickSlotDiagrams_length_le block n s
  have hlenNat : ((wickSlotDiagrams block n s).map
      (wickSlotDiagramWeight coordinate)).length ≤ (s.card + 1) ^ n := by
    simpa only [List.length_map] using hlen
  exact le_trans hsum (by exact_mod_cast hlenNat)

#print axioms wickSlotMoment_le_card_pow

end Pphi2Clean
