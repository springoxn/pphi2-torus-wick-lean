import AImathPPhi2Clean.GibbsWickCoordinateRecurrence

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Pphi2Clean

def wickBlockDegree {q d : ℕ} (α : Fin q → Fin d → ℕ) : ℕ :=
  ∑ b, ∑ r, α b r

theorem wickBlockDegree_coordinate_le {q d : ℕ} (α : Fin q → Fin d → ℕ)
    (b : Fin q) (r : Fin d) : α b r ≤ wickBlockDegree α := by
  classical
  exact le_trans
    (Finset.single_le_sum (f := fun c => α b c)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ r))
    (Finset.single_le_sum (f := fun j : Fin q => ∑ c, α j c)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ b))

def wickLowerPair {q d : ℕ} (α : Fin q → Fin d → ℕ)
    (b i : Fin q) (r : Fin d) : Fin q → Fin d → ℕ :=
  Function.update (Function.update α b (Function.update (α b) r (α b r - 1)))
    i (Function.update (α i) r (α i r - 1))

theorem wickLowerPair_degree_lt {q d : ℕ} (α : Fin q → Fin d → ℕ)
    (b i : Fin q) (r : Fin d) (hib : i ≠ b) (ha : 0 < α b r) :
    wickBlockDegree (wickLowerPair α b i r) < wickBlockDegree α := by
  classical
  apply Finset.sum_lt_sum
  · intro j hj
    apply Finset.sum_le_sum
    intro c hc
    by_cases hji : j = i
    · subst j
      by_cases hcr : c = r
      · subst c; simp [wickLowerPair]
      · simp [wickLowerPair, hcr]
    · by_cases hjb : j = b
      · subst j
        by_cases hcr : c = r
        · subst c; simp [wickLowerPair, hji]
        · simp [wickLowerPair, hji, hcr]
      · simp [wickLowerPair, hji, hjb]
  · refine ⟨b, Finset.mem_univ b, ?_⟩
    apply Finset.sum_lt_sum
    · intro c hc
      by_cases hcr : c = r
      · subst c; simp [wickLowerPair, hib.symm]
      · simp [wickLowerPair, hib.symm, hcr]
    · refine ⟨r, Finset.mem_univ r, ?_⟩
      simpa [wickLowerPair, hib.symm] using Nat.sub_lt ha (by decide : 0 < 1)

/-- Successively pair a selected remaining slot with a matching-coordinate slot
of another block. The fuel only bounds recursion and will be removed below. -/
def wickPairingCount {q d : ℕ} : ℕ → (Fin q → Fin d → ℕ) → ℕ
  | 0, α => if ∃ p : Fin q × Fin d, 0 < α p.1 p.2 then 0 else 1
  | n + 1, α =>
      if h : ∃ p : Fin q × Fin d, 0 < α p.1 p.2 then
        let p := h.choose
        ∑ i ∈ Finset.univ.erase p.1,
          α i p.2 * wickPairingCount n (wickLowerPair α p.1 i p.2)
      else 1

theorem wickMultiEval_all_zero {q d : ℕ} (α : Fin q → Fin d → ℕ)
    (h : ¬ ∃ p : Fin q × Fin d, 0 < α p.1 p.2) :
    (∫ x, ∏ b, wickMultiEval (α b) x
      ∂LatticeGaussian.productGaussian d 1) = 1 := by
  have hz (b : Fin q) (r : Fin d) : α b r = 0 := by
    exact Nat.eq_zero_of_not_pos (fun hp => h ⟨(b, r), hp⟩)
  simp [wickMultiEval, hz]

/-- The actual Gaussian moment is the complete finite contraction count.
There is no analytic or moment estimate among the hypotheses. -/
theorem wickMultiEval_eq_pairingCount {q d : ℕ} (n : ℕ)
    (α : Fin q → Fin d → ℕ) (hdegree : wickBlockDegree α ≤ n) :
    (∫ x, ∏ b, wickMultiEval (α b) x
      ∂LatticeGaussian.productGaussian d 1) = (wickPairingCount n α : ℝ) := by
  classical
  induction n generalizing α with
  | zero =>
    have hz : ¬ ∃ p : Fin q × Fin d, 0 < α p.1 p.2 := by
      rintro ⟨⟨b, r⟩, hp⟩
      change 0 < α b r at hp
      have hbr := wickBlockDegree_coordinate_le α b r
      omega
    simp only [wickPairingCount, ite_eq_right hz, Nat.cast_one]
    exact wickMultiEval_all_zero α hz
  | succ n ih =>
    by_cases h : ∃ p : Fin q × Fin d, 0 < α p.1 p.2
    · rw [wickPairingCount, dite_eq_left h]
      have hp := h.choose_spec
      rw [wickMultiEval_finite_family_recurrence Finset.univ α h.choose.1
        (Finset.mem_univ _) h.choose.2 hp]
      simp only [Nat.cast_sum, Nat.cast_mul]
      apply Finset.sum_congr rfl
      intro i hi
      congr 1
      apply ih
      change wickBlockDegree (wickLowerPair α h.choose.1 i h.choose.2) ≤ n
      have hlt := wickLowerPair_degree_lt α h.choose.1 i h.choose.2
        (Finset.ne_of_mem_erase hi) hp
      omega
    · rw [wickPairingCount, dite_eq_right h]
      simpa using wickMultiEval_all_zero α h

/-- Sufficient recursion depth gives an intrinsic, fuel-independent count. -/
theorem wickPairingCount_stable {q d : ℕ} (α : Fin q → Fin d → ℕ)
    (n m : ℕ) (hn : wickBlockDegree α ≤ n) (hm : wickBlockDegree α ≤ m) :
    wickPairingCount n α = wickPairingCount m α := by
  exact_mod_cast (wickMultiEval_eq_pairingCount n α hn).symm.trans
    (wickMultiEval_eq_pairingCount m α hm)

/-- Each remaining labeled partner contributes exactly once. -/
theorem wickPairingCount_labeled {q d : ℕ} (n : ℕ)
    (α : Fin q → Fin d → ℕ)
    (h : ∃ p : Fin q × Fin d, 0 < α p.1 p.2) :
    wickPairingCount (n + 1) α =
      ∑ partner : (i : (Finset.univ.erase h.choose.1 : Finset (Fin q))) ×
        Fin (α i h.choose.2),
        wickPairingCount n (wickLowerPair α h.choose.1 partner.1 h.choose.2) := by
  classical
  rw [wickPairingCount, dite_eq_left h]
  simp only [Fintype.sum_sigma, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  exact (Finset.sum_attach _ _).symm

/-- The intrinsic count can start at any nonempty block and coordinate. -/
theorem wickPairingCount_recurrence_any {q d : ℕ}
    (α : Fin q → Fin d → ℕ) (b : Fin q) (r : Fin d) (ha : 0 < α b r) :
    wickPairingCount (wickBlockDegree α) α =
      ∑ i ∈ Finset.univ.erase b, α i r *
        wickPairingCount (wickBlockDegree (wickLowerPair α b i r))
          (wickLowerPair α b i r) := by
  classical
  have he (β : Fin q → Fin d → ℕ) :=
    wickMultiEval_eq_pairingCount (wickBlockDegree β) β le_rfl
  have h := wickMultiEval_finite_family_recurrence Finset.univ α b
    (Finset.mem_univ b) r ha
  change (∫ x, ∏ j, wickMultiEval (α j) x
      ∂LatticeGaussian.productGaussian d 1) =
    ∑ i ∈ Finset.univ.erase b, (α i r : ℝ) *
      (∫ x, ∏ j, wickMultiEval (wickLowerPair α b i r j) x
        ∂LatticeGaussian.productGaussian d 1) at h
  simp_rw [he] at h
  exact_mod_cast h

theorem wickMultiEval_moment_nonneg {q d : ℕ} (α : Fin q → Fin d → ℕ) :
    0 ≤ (∫ x, ∏ b, wickMultiEval (α b) x
      ∂LatticeGaussian.productGaussian d 1) := by
  rw [wickMultiEval_eq_pairingCount (wickBlockDegree α) α le_rfl]
  positivity

/-- A dimension-independent count bound, including empty block families. -/
theorem wickPairingCount_le_pow {q d : ℕ} (n : ℕ)
    (α : Fin q → Fin d → ℕ) (bound : ℕ) (hdegree : wickBlockDegree α ≤ bound) :
    wickPairingCount n α ≤ (max 1 bound) ^ n := by
  classical
  induction n generalizing α with
  | zero => simp only [wickPairingCount, pow_zero]; split_ifs <;> omega
  | succ n ih =>
    by_cases h : ∃ p : Fin q × Fin d, 0 < α p.1 p.2
    · rw [wickPairingCount, dite_eq_left h]
      have hp := h.choose_spec
      have hs : (∑ i ∈ Finset.univ.erase h.choose.1, α i h.choose.2) ≤
          max 1 bound := by
        have hfull : (∑ i, α i h.choose.2) ≤ wickBlockDegree α := by
          apply Finset.sum_le_sum
          intro i hi
          exact Finset.single_le_sum (f := fun r => α i r)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
        have he := Finset.add_sum_erase Finset.univ
          (fun i => α i h.choose.2) (Finset.mem_univ h.choose.1)
        have hb : bound ≤ max 1 bound := le_max_right _ _
        omega
      calc
        _ ≤ ∑ i ∈ Finset.univ.erase h.choose.1,
            α i h.choose.2 * (max 1 bound) ^ n := by
          apply Finset.sum_le_sum
          intro i hi
          apply Nat.mul_le_mul_left
          apply ih
          exact le_trans (Nat.le_of_lt (wickLowerPair_degree_lt α h.choose.1 i
            h.choose.2 (Finset.ne_of_mem_erase hi) hp)) hdegree
        _ = (∑ i ∈ Finset.univ.erase h.choose.1, α i h.choose.2) *
            (max 1 bound) ^ n := (Finset.sum_mul _ _ _).symm
        _ ≤ max 1 bound * (max 1 bound) ^ n := Nat.mul_le_mul_right _ hs
        _ = (max 1 bound) ^ (n + 1) := by rw [pow_succ, Nat.mul_comm]
    · rw [wickPairingCount, dite_eq_right h]
      exact one_le_pow₀ (le_max_left _ _)

theorem wickMultiEval_moment_le {q d : ℕ} (α : Fin q → Fin d → ℕ) :
    (∫ x, ∏ b, wickMultiEval (α b) x
      ∂LatticeGaussian.productGaussian d 1) ≤
        ((max 1 (wickBlockDegree α)) ^ wickBlockDegree α : ℕ) := by
  rw [wickMultiEval_eq_pairingCount (wickBlockDegree α) α le_rfl]
  exact_mod_cast wickPairingCount_le_pow (wickBlockDegree α) α
    (wickBlockDegree α) le_rfl

#print axioms wickMultiEval_eq_pairingCount
#print axioms wickPairingCount_stable
#print axioms wickPairingCount_labeled
#print axioms wickPairingCount_recurrence_any
#print axioms wickMultiEval_moment_nonneg
#print axioms wickPairingCount_le_pow
#print axioms wickMultiEval_moment_le

end Pphi2Clean
