import AImathPPhi2Clean.GibbsWickDiagramSum

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical

namespace Pphi2Clean

def wickTensorBlockSlots {q : ℕ} (j : Fin q → ℕ) (b : Fin q) :
    {u : (Σ b : Fin q, Fin (j b)) // u.1 = b} ≃ Fin (j b) where
  toFun u := u.property ▸ u.val.2
  invFun r := ⟨⟨b, r⟩, rfl⟩
  left_inv := by rintro ⟨⟨b', r⟩, rfl⟩; rfl
  right_inv _ := rfl

theorem wickSlotCounts_sigma {q d : ℕ} (j : Fin q → ℕ)
    (c : (Σ b : Fin q, Fin (j b)) → Fin d) (b : Fin q) :
    wickSlotCounts Finset.univ Sigma.fst c b =
      wickTupleCounts (fun r => c ⟨b, r⟩) := by
  classical
  funext r
  let e : {u : (Σ b : Fin q, Fin (j b)) // u.1 = b ∧ c u = r} ≃
      {i : Fin (j b) // c ⟨b, i⟩ = r} :=
    { toFun := by
        rintro ⟨⟨b', i⟩, hb, hc⟩
        cases hb
        exact ⟨i, hc⟩
      invFun := fun i => ⟨⟨b, i.val⟩, rfl, i.property⟩
      left_inv := by rintro ⟨⟨b', i⟩, hb, hc⟩; cases hb; rfl
      right_inv := by intro i; rfl }
  simpa [wickSlotCounts, wickTupleCounts, Fintype.card_subtype] using
    Fintype.card_congr e

/-- Blockwise tensor expansions are the actual slot-coordinate expansion. -/
theorem wickTensor_product_eq_slot_sum {q d : ℕ} (j : Fin q → ℕ)
    (T : ∀ b, (Fin (j b) → Fin d) → ℝ) (x : Fin d → ℝ) :
    (∏ b, ∑ a : Fin (j b) → Fin d,
      T b a * wickMultiEval (wickTupleCounts a) x) =
    ∑ c : (Σ b : Fin q, Fin (j b)) → Fin d,
      (∏ b, T b (fun r => c ⟨b, r⟩)) *
      ∏ b, wickMultiEval (wickSlotCounts Finset.univ Sigma.fst c b) x := by
  classical
  simp_rw [wickSlotCounts_sigma, ← Finset.prod_mul_distrib]
  rw [Fintype.prod_sum]
  exact (Equiv.piCurry (fun _ _ => Fin d)).sum_comp _ |>.symm

/-- Mixed-order tensor moments have a degree-only bound in every positive dimension. -/
theorem wickTensor_mixed_moment_le {q d : ℕ} [Nonempty (Fin d)]
    (j : Fin q → ℕ) (T : ∀ b, (Fin (j b) → Fin d) → ℝ) :
    |∫ x, ∏ b, (∑ a : Fin (j b) → Fin d,
      T b a * wickMultiEval (wickTupleCounts a) x)
      ∂LatticeGaussian.productGaussian d 1| ≤
      (((∑ b, j b) + 1) ^ (∑ b, j b) : ℕ) *
        ∏ b, Real.sqrt (∑ a, T b a ^ 2) := by
  classical
  let U := Σ b : Fin q, Fin (j b)
  let R : ∀ b : Fin q, ({u : U // u.1 = b} → Fin d) → ℝ :=
    fun b a => T b (fun r => a ⟨⟨b, r⟩, rfl⟩)
  have hcard : Fintype.card U = ∑ b, j b := by simp [U]
  have hnorm (b : Fin q) :
      (∑ a : {u : U // u.1 = b} → Fin d, R b a ^ 2) =
        ∑ a : Fin (j b) → Fin d, T b a ^ 2 := by
    exact (Equiv.arrowCongr (wickTensorBlockSlots j b) (Equiv.refl (Fin d))).sum_comp
      (fun a => T b a ^ 2)
  have h := wickSlotIntegral_weighted_tensor_sum_le (S := U)
    Sigma.fst (∑ b, j b) hcard.le R
  simp only [hcard, hnorm] at h
  simp_rw [wickTensor_product_eq_slot_sum j T]
  exact h

theorem wickTensor_power_moment_le {d j : ℕ} [Nonempty (Fin d)]
    (T : (Fin j → Fin d) → ℝ) (q : ℕ) :
    |∫ x, (∑ a : Fin j → Fin d,
      T a * wickMultiEval (wickTupleCounts a) x) ^ q
      ∂LatticeGaussian.productGaussian d 1| ≤
      ((q * j + 1) ^ (q * j) : ℕ) *
        (Real.sqrt (∑ a, T a ^ 2)) ^ q := by
  simpa only [Finset.sum_const, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] using
      wickTensor_mixed_moment_le (fun _ : Fin q => j) (fun _ => T)

/-- Actual homogeneous Wick expansions inherit a Gaussian moment bound in terms
of their orthogonal L2 norm, with a constant independent of noise dimension. -/
theorem wickHomogeneous_power_moment_le {d j : ℕ} [Nonempty (Fin d)]
    (c : (Fin d → ℕ) → ℝ) (q : ℕ) :
    |∫ x, (∑ α ∈ wickTupleProfiles d j, c α * wickMultiEval α x) ^ q
      ∂LatticeGaussian.productGaussian d 1| ≤
      ((q * j + 1) ^ (q * j) : ℕ) *
        ‖∑ α ∈ wickTupleProfiles d j, c α • wickL2MultiEval α‖ ^ q := by
  classical
  let T : (Fin j → Fin d) → ℝ := wickOrderedTensor c
  let v := ∑ α ∈ wickTupleProfiles d j, c α • wickL2MultiEval α
  have hnormal : (j.factorial : ℝ) * (∑ a, T a ^ 2) = ‖v‖ ^ 2 :=
    wickOrderedTensor_L2_normalization c
  have hfactorial : (1 : ℝ) ≤ (j.factorial : ℝ) := by
    exact_mod_cast (Nat.succ_le_iff.mpr (Nat.factorial_pos j))
  have hsum : (0 : ℝ) ≤ ∑ a, T a ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hnorm : Real.sqrt (∑ a, T a ^ 2) ≤ ‖v‖ := by
    apply (Real.sqrt_le_iff).2
    exact ⟨norm_nonneg _, by nlinarith⟩
  calc
    _ = |∫ x, (∑ a, T a * wickMultiEval (wickTupleCounts a) x) ^ q
        ∂LatticeGaussian.productGaussian d 1| := by
      simp only [T, wickOrderedTensor_reconstruct]
    _ ≤ ((q * j + 1) ^ (q * j) : ℕ) *
        (Real.sqrt (∑ a, T a ^ 2)) ^ q := wickTensor_power_moment_le T q
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) hnorm q) (Nat.cast_nonneg _)

#print axioms wickTensor_product_eq_slot_sum
#print axioms wickTensor_mixed_moment_le
#print axioms wickTensor_power_moment_le
#print axioms wickHomogeneous_power_moment_le

end Pphi2Clean
