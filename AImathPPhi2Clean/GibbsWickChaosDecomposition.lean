import AImathPPhi2Clean.GibbsWickLpBound

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical

namespace Pphi2Clean

/-- All Wick multiindices up to the prescribed total degree. -/
def wickDegreeProfiles (d k : ℕ) : Finset (Fin d → ℕ) :=
  (Finset.range (k + 1)).biUnion (wickTupleProfiles d)

theorem mem_wickDegreeProfiles_iff {d k : ℕ} (α : Fin d → ℕ) :
    α ∈ wickDegreeProfiles d k ↔ (∑ i, α i) ≤ k := by
  classical
  simp only [wickDegreeProfiles, Finset.mem_biUnion, Finset.mem_range,
    mem_wickTupleProfiles_iff]
  constructor
  · rintro ⟨j, hj, rfl⟩
    omega
  · intro h
    exact ⟨∑ i, α i, by omega, rfl⟩

/-- Every member of the Wick filtration has a pointwise finite expansion. -/
theorem wickDegreeSpan_exists_coefficients {d k : ℕ}
    {f : (Fin d → ℝ) → ℝ} (hf : f ∈ wickDegreeSpan d k) :
    ∃ c : (Fin d → ℕ) → ℝ, ∀ x,
      f x = ∑ α ∈ wickDegreeProfiles d k, c α * wickMultiEval α x := by
  classical
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨α, hα, rfl⟩ := hf
    refine ⟨fun β => if β = α then 1 else 0, ?_⟩
    intro x
    simp [(mem_wickDegreeProfiles_iff α).mpr hα]
  | zero => exact ⟨0, by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨c, hc⟩ := hf
    obtain ⟨b, hb⟩ := hg
    refine ⟨fun α => c α + b α, ?_⟩
    intro x
    simp only [Pi.add_apply, hc x, hb x, add_mul, Finset.sum_add_distrib]
  | smul a f _ hf =>
    obtain ⟨c, hc⟩ := hf
    refine ⟨fun α => a * c α, ?_⟩
    intro x
    simp only [Pi.smul_apply, smul_eq_mul, hc x, mul_assoc, Finset.mul_sum]

theorem wickDegreeProfiles_sum_by_degree {d k : ℕ} {E : Type*} [AddCommMonoid E]
    (F : (Fin d → ℕ) → E) :
    (∑ α ∈ wickDegreeProfiles d k, F α) =
      ∑ j ∈ Finset.range (k + 1), ∑ α ∈ wickTupleProfiles d j, F α := by
  classical
  apply Finset.sum_biUnion
  intro i hi j hj hij
  apply Finset.disjoint_left.mpr
  intro α hα hβ
  exact hij ((mem_wickTupleProfiles_iff α).mp hα |>.symm.trans
    ((mem_wickTupleProfiles_iff α).mp hβ))

/-- Each homogeneous component is a contraction in the actual Gaussian L2 norm. -/
theorem wickHomogeneous_norm_le_total {d k j : ℕ} (hj : j ≤ k)
    (c : (Fin d → ℕ) → ℝ) :
    ‖∑ α ∈ wickTupleProfiles d j, c α • wickL2MultiEval α‖ ≤
      ‖∑ α ∈ wickDegreeProfiles d k, c α • wickL2MultiEval α‖ := by
  classical
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [wickL2MultiEval_sum_norm_sq, wickL2MultiEval_sum_norm_sq]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro α hα
    apply (mem_wickDegreeProfiles_iff α).mpr
    rw [(mem_wickTupleProfiles_iff α).mp hα]
    exact hj
  · intro α _ _
    positivity

/-- A finite expansion represents the sum of the corresponding L2 classes. -/
theorem wickExpansion_memLp {d : ℕ} (s : Finset (Fin d → ℕ))
    (c : (Fin d → ℕ) → ℝ) :
    MemLp (fun x => ∑ α ∈ s, c α * wickMultiEval α x) 2
      (LatticeGaussian.productGaussian d 1) := by
  classical
  exact memLp_finsetSum s (fun α _ => (wickMultiEval_memLp α).const_smul (c α))

theorem wickExpansion_toLp {d : ℕ} (s : Finset (Fin d → ℕ))
    (c : (Fin d → ℕ) → ℝ) :
    (wickExpansion_memLp s c).toLp (fun x => ∑ α ∈ s, c α * wickMultiEval α x) =
      ∑ α ∈ s, c α • wickL2MultiEval α := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert α s hα ih =>
    have heq : (fun x => ∑ β ∈ insert α s, c β * wickMultiEval β x) =
        c α • wickMultiEval α + (fun x => ∑ β ∈ s, c β * wickMultiEval β x) := by
      funext x
      simp [hα]
    have hsum := ((wickMultiEval_memLp α).const_smul (c α)).add
      (wickExpansion_memLp s c)
    trans hsum.toLp
      (c α • wickMultiEval α + (fun x => ∑ β ∈ s, c β * wickMultiEval β x))
    · exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall (congrFun heq))
    · rw [MemLp.toLp_add ((wickMultiEval_memLp α).const_smul (c α))
        (wickExpansion_memLp s c), MemLp.toLp_const_smul, ih, Finset.sum_insert hα]
      rfl

/-- The expansion and its Gaussian L2 representative use the same coefficients. -/
theorem wickDegreeSpan_exists_L2_coefficients {d k : ℕ}
    {f : (Fin d → ℝ) → ℝ} (hf : f ∈ wickDegreeSpan d k) :
    ∃ c : (Fin d → ℕ) → ℝ,
      (∀ x, f x = ∑ α ∈ wickDegreeProfiles d k, c α * wickMultiEval α x) ∧
      (wickDegreeSpan_memLp hf).toLp f =
        ∑ α ∈ wickDegreeProfiles d k, c α • wickL2MultiEval α := by
  obtain ⟨c, hc⟩ := wickDegreeSpan_exists_coefficients hf
  refine ⟨c, hc, ?_⟩
  have heq := funext hc
  subst f
  exact wickExpansion_toLp _ _

theorem wickDegreeSpan_norm_eq_sqrt_integral {d k : ℕ}
    {f : (Fin d → ℝ) → ℝ} (hf : f ∈ wickDegreeSpan d k) :
    ‖(wickDegreeSpan_memLp hf).toLp f‖ =
      Real.sqrt (∫ x, f x ^ 2 ∂LatticeGaussian.productGaussian d 1) := by
  have heq : ‖(wickDegreeSpan_memLp hf).toLp f‖ ^ 2 =
      ∫ x, f x ^ 2 ∂LatticeGaussian.productGaussian d 1 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(wickDegreeSpan_memLp hf).coeFn_toLp] with x hx
    simp [hx, pow_two]
  rw [← heq, Real.sqrt_sq (norm_nonneg _)]

end Pphi2Clean

#print axioms Pphi2Clean.wickDegreeSpan_exists_coefficients
#print axioms Pphi2Clean.wickDegreeProfiles_sum_by_degree
#print axioms Pphi2Clean.wickHomogeneous_norm_le_total
#print axioms Pphi2Clean.wickExpansion_toLp
#print axioms Pphi2Clean.wickDegreeSpan_exists_L2_coefficients
#print axioms Pphi2Clean.wickDegreeSpan_norm_eq_sqrt_integral
