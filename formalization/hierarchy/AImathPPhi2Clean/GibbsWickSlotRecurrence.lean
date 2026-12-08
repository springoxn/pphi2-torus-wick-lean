import AImathPPhi2Clean.GibbsWickPairingCount

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical

namespace Pphi2Clean

def wickSlotCounts {S : Type*} {q d : ℕ} (s : Finset S)
    (block : S → Fin q) (coordinate : S → Fin d) : Fin q → Fin d → ℕ :=
  fun b r => ∑ t ∈ s, if block t = b ∧ coordinate t = r then 1 else 0

theorem wickSlotCounts_erase {S : Type*} [DecidableEq S] {q d : ℕ}
    (s : Finset S) (block : S → Fin q) (coordinate : S → Fin d)
    (t : S) (ht : t ∈ s) (b : Fin q) (r : Fin d) :
    wickSlotCounts (s.erase t) block coordinate b r =
      wickSlotCounts s block coordinate b r -
        (if block t = b ∧ coordinate t = r then 1 else 0) := by
  have h := Finset.sum_erase_add s
    (fun u => if block u = b ∧ coordinate u = r then 1 else 0 : S → ℕ) ht
  change wickSlotCounts (s.erase t) block coordinate b r + _ =
    wickSlotCounts s block coordinate b r at h
  omega

theorem wickSlotCounts_positive {S : Type*} {q d : ℕ}
    (s : Finset S) (block : S → Fin q) (coordinate : S → Fin d)
    (t : S) (ht : t ∈ s) :
    0 < wickSlotCounts s block coordinate (block t) (coordinate t) := by
  have h := Finset.single_le_sum
    (f := fun u => if block u = block t ∧ coordinate u = coordinate t then 1 else 0)
    (fun _ _ => Nat.zero_le _) ht
  simpa [wickSlotCounts] using h

theorem wickSlotCounts_erase_pair {S : Type*} [DecidableEq S] {q d : ℕ}
    (s : Finset S) (block : S → Fin q) (coordinate : S → Fin d)
    (p t : S) (hp : p ∈ s) (ht : t ∈ s)
    (hb : block t ≠ block p) (hc : coordinate t = coordinate p) :
    wickSlotCounts ((s.erase p).erase t) block coordinate =
      wickLowerPair (wickSlotCounts s block coordinate)
        (block p) (block t) (coordinate p) := by
  have htp : t ≠ p := fun h => hb (congrArg block h)
  funext b r
  rw [wickSlotCounts_erase _ _ _ t (Finset.mem_erase.mpr ⟨htp, ht⟩),
    wickSlotCounts_erase _ _ _ p hp]
  by_cases hbt : b = block t <;> by_cases hbp : b = block p <;>
    by_cases hr : r = coordinate p <;>
    simp_all [wickLowerPair, eq_comm]

def wickSlotMoment {S : Type*} {q d : ℕ} (s : Finset S)
    (block : S → Fin q) (coordinate : S → Fin d) : ℝ :=
  ∫ x, ∏ b, wickMultiEval (wickSlotCounts s block coordinate b) x
    ∂LatticeGaussian.productGaussian d 1

theorem wickSlotMoment_empty {S : Type*} {q d : ℕ}
    (block : S → Fin q) (coordinate : S → Fin d) :
    wickSlotMoment ∅ block coordinate = 1 := by
  simp [wickSlotMoment, wickSlotCounts, wickMultiEval]

/-- A fixed labeled slot may pair with each matching-coordinate slot in another block. -/
theorem wickSlotMoment_recurrence {S : Type*} [DecidableEq S] {q d : ℕ}
    (s : Finset S) (block : S → Fin q) (coordinate : S → Fin d)
    (p : S) (hp : p ∈ s) :
    wickSlotMoment s block coordinate =
      ∑ t ∈ s, if block t ≠ block p ∧ coordinate t = coordinate p then
        wickSlotMoment ((s.erase p).erase t) block coordinate else 0 := by
  let α := wickSlotCounts s block coordinate
  let M := fun i => (∫ x, ∏ b, wickMultiEval
    (wickLowerPair α (block p) i (coordinate p) b) x
      ∂LatticeGaussian.productGaussian d 1)
  have h := wickMultiEval_finite_family_recurrence Finset.univ α (block p)
    (Finset.mem_univ _) (coordinate p) (wickSlotCounts_positive s block coordinate p hp)
  change wickSlotMoment s block coordinate =
    ∑ i ∈ Finset.univ.erase (block p), (α i (coordinate p) : ℝ) * M i at h
  rw [h, show (∑ i ∈ Finset.univ.erase (block p),
      (α i (coordinate p) : ℝ) * M i) =
      ∑ t ∈ s, ∑ i ∈ Finset.univ.erase (block p),
        (if block t = i ∧ coordinate t = coordinate p then 1 else 0 : ℝ) * M i by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [α, wickSlotCounts, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, Finset.sum_mul]]
  apply Finset.sum_congr rfl
  intro t ht
  by_cases hb : block t = block p
  · by_cases hc : coordinate t = coordinate p
    · simp [hb, hc, Finset.sum_ite_eq]
    · simp [hc]
  · by_cases hc : coordinate t = coordinate p
    · have he : block t ∈ Finset.univ.erase (block p) := by simp [hb]
      simp only [hc, and_true, ite_mul, one_mul, zero_mul]
      simp only [Finset.sum_ite_eq, he, ite_true]
      simp only [wickSlotMoment,
        wickSlotCounts_erase_pair s block coordinate p t hp ht hb hc]
      rw [if_pos hb]
    · simp [hc]

end Pphi2Clean
