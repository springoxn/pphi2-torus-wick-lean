import AImathPPhi2Clean.GibbsWickMultiblock

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Pphi2Clean

/-- One distinguished Wick block and a finite family factor by noise coordinate. -/
theorem wickMultiEval_multiblock_factorization_left {d : ℕ} {ι : Type*}
    (s : Finset ι) (a : Fin d → ℕ) (α : ι → Fin d → ℕ) :
    (∫ x, wickMultiEval a x * ∏ b ∈ s, wickMultiEval (α b) x
      ∂LatticeGaussian.productGaussian d 1) =
      ∏ r : Fin d, (∫ t, wickMonomial (a r) 1 t *
        ∏ b ∈ s, wickMonomial (α b r) 1 t ∂gaussianReal 0 1) := by
  have h := integral_fintype_prod_eq_prod
    (μ := fun _ : Fin d => gaussianReal 0 1)
    (fun r t => wickMonomial (a r) 1 t * ∏ b ∈ s, wickMonomial (α b r) 1 t)
  calc
    _ = (∫ x, ∏ r : Fin d, (wickMonomial (a r) 1 (x r) *
        ∏ b ∈ s, wickMonomial (α b r) 1 (x r))
        ∂LatticeGaussian.productGaussian d 1) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        simp only [wickMultiEval, Finset.prod_mul_distrib]
        congr 1
        exact Finset.prod_comm
    _ = _ := h

/-- Removing a coordinate from two distinct blocks gives the exact Gaussian
recurrence. The finite sum includes zero-degree partner blocks with weight zero. -/
theorem wickMultiEval_coordinate_recurrence {d : ℕ} {ι : Type*}
    [DecidableEq ι] (s : Finset ι) (a : Fin d → ℕ)
    (α : ι → Fin d → ℕ) (r : Fin d) (ha : 0 < a r) :
    (∫ x, wickMultiEval a x * ∏ b ∈ s, wickMultiEval (α b) x
      ∂LatticeGaussian.productGaussian d 1) =
      ∑ i ∈ s, (α i r : ℝ) * (∫ x,
        wickMultiEval (Function.update a r (a r - 1)) x *
          ∏ b ∈ s, wickMultiEval
            (Function.update α i (Function.update (α i) r (α i r - 1)) b) x
        ∂LatticeGaussian.productGaussian d 1) := by
  classical
  let A (c : Fin d) : ℝ := ∫ t, wickMonomial (a c) 1 t *
    ∏ b ∈ s, wickMonomial (α b c) 1 t ∂gaussianReal 0 1
  let B (i : ι) (c : Fin d) : ℝ := ∫ t,
    wickMonomial (Function.update a r (a r - 1) c) 1 t *
      ∏ b ∈ s, wickMonomial
        (Function.update α i (Function.update (α i) r (α i r - 1)) b c) 1 t
      ∂gaussianReal 0 1
  have hB (i : ι) (c : Fin d) (hc : c ≠ r) : B i c = A c := by
    apply integral_congr_ae
    filter_upwards [] with t
    rw [Function.update_of_ne hc]
    congr 1
    apply Finset.prod_congr rfl
    intro b hb
    by_cases hbi : b = i
    · subst b
      simp [hc]
    · simp [hbi]
  have hr : A r = ∑ i ∈ s, (α i r : ℝ) * B i r := by
    have h := gaussianReal_one_wick_multiblock s (fun i => α i r) (a r - 1)
    rw [Nat.sub_add_cancel ha] at h
    dsimp [A]
    rw [h]
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
    apply integral_congr_ae
    filter_upwards [] with t
    simp only [Function.update_self]
    rw [← Finset.mul_prod_erase s
      (fun b => wickMonomial
        (Function.update α i (Function.update (α i) r (α i r - 1)) b r) 1 t) hi]
    simp only [Function.update_self]
    rw [mul_assoc]
    congr 2
    apply Finset.prod_congr rfl
    intro b hb
    simp only [Function.update_of_ne (Finset.ne_of_mem_erase hb)]
  rw [wickMultiEval_multiblock_factorization_left]
  change (∏ c, A c) = _
  rw [← Finset.mul_prod_erase Finset.univ A (Finset.mem_univ r), hr,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [wickMultiEval_multiblock_factorization_left]
  change ((α i r : ℝ) * B i r) * _ = (α i r : ℝ) * ∏ c, B i c
  rw [← Finset.mul_prod_erase Finset.univ (B i) (Finset.mem_univ r), mul_assoc]
  congr 2
  apply Finset.prod_congr rfl
  intro c hc
  exact (hB i c (Finset.ne_of_mem_erase hc)).symm

/-- Each matching-coordinate slot of every other block is a separate partner.
Every labeled partner has coefficient one, including when block degrees vanish. -/
theorem wickMultiEval_labeled_coordinate_recurrence {d : ℕ} {ι : Type*}
    [DecidableEq ι] (s : Finset ι) (a : Fin d → ℕ)
    (α : ι → Fin d → ℕ) (r : Fin d) (ha : 0 < a r) :
    (∫ x, wickMultiEval a x * ∏ b ∈ s, wickMultiEval (α b) x
      ∂LatticeGaussian.productGaussian d 1) =
      ∑ partner : (i : s) × Fin (α i r), (∫ x,
        wickMultiEval (Function.update a r (a r - 1)) x *
          ∏ b ∈ s, wickMultiEval
            (Function.update α partner.1
              (Function.update (α partner.1) r (α partner.1 r - 1)) b) x
        ∂LatticeGaussian.productGaussian d 1) := by
  classical
  rw [wickMultiEval_coordinate_recurrence s a α r ha]
  simp only [Fintype.sum_sigma, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  exact (Finset.sum_attach s _).symm

/-- An arbitrary block of one finite family can be selected for contraction.
The partner belongs to the erased family, so self-contractions are excluded. -/
theorem wickMultiEval_finite_family_recurrence {d : ℕ} {ι : Type*}
    [DecidableEq ι] (s : Finset ι) (α : ι → Fin d → ℕ)
    (b : ι) (hb : b ∈ s) (r : Fin d) (ha : 0 < α b r) :
    (∫ x, ∏ j ∈ s, wickMultiEval (α j) x
      ∂LatticeGaussian.productGaussian d 1) =
      ∑ i ∈ s.erase b, (α i r : ℝ) * (∫ x,
        ∏ j ∈ s, wickMultiEval
          (Function.update
            (Function.update α b (Function.update (α b) r (α b r - 1)))
            i (Function.update (α i) r (α i r - 1)) j) x
        ∂LatticeGaussian.productGaussian d 1) := by
  classical
  calc
    _ = (∫ x, wickMultiEval (α b) x * ∏ j ∈ s.erase b, wickMultiEval (α j) x
        ∂LatticeGaussian.productGaussian d 1) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x =>
        (Finset.mul_prod_erase s (fun j => wickMultiEval (α j) x) hb).symm
    _ = _ := by
      rw [wickMultiEval_coordinate_recurrence (s.erase b) (α b) α r ha]
      apply Finset.sum_congr rfl
      intro i hi
      congr 1
      apply integral_congr_ae
      filter_upwards [] with x
      rw [← Finset.mul_prod_erase s _ hb]
      have hib : i ≠ b := Finset.ne_of_mem_erase hi
      rw [Function.update_of_ne hib.symm, Function.update_self]
      congr 1
      apply Finset.prod_congr rfl
      intro j hj
      have hjb : j ≠ b := Finset.ne_of_mem_erase hj
      simp [Function.update_apply, hjb]

#print axioms wickMultiEval_multiblock_factorization_left
#print axioms wickMultiEval_coordinate_recurrence
#print axioms wickMultiEval_labeled_coordinate_recurrence
#print axioms wickMultiEval_finite_family_recurrence

end Pphi2Clean
