import AImathPPhi2Clean.GibbsGaussianPolynomialMoments

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal NNReal

namespace Pphi2Clean

private theorem sum_map_flatMap_half {A B : Type*} (l : List A)
    (f : A → List B) (g : B → ℝ) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

/-- One recursion step consumes two distinct slots. -/
theorem wickSlotMoment_eq_diagrams_half {S : Type*} [DecidableEq S] {q d : ℕ}
    (block : S → Fin q) (coordinate : S → Fin d) (n : ℕ) (s : Finset S)
    (hn : s.card ≤ 2 * n) :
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
        rw [sum_map_flatMap_half]
        simp only [wickSlotDiagramWeight_prefix, Finset.sum_map_toList]
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro t ht
        by_cases hb : block t ≠ block p
        · have htp : t ≠ p := fun h => hb (congrArg block h)
          have hcard : ((s.erase p).erase t).card ≤ 2 * n := by
            have h₁ := Finset.card_erase_of_mem hp
            have h₂ := Finset.card_erase_of_mem
              (show t ∈ s.erase p from Finset.mem_erase.mpr ⟨htp, ht⟩)
            omega
          rw [ih _ hcard]
          by_cases hc : coordinate t = coordinate p <;> simp [hb, hc]
        · simp [hb]
      · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
        subst s
        simp [wickSlotDiagrams_empty, wickSlotMoment_empty, wickSlotDiagramWeight]

/-- The Gaussian contraction estimate with half as many recursion steps. -/
theorem wickSlotMoment_weighted_tensor_sum_half_le
    {S : Type*} [Fintype S] [DecidableEq S]
    {q d : ℕ} [Nonempty (Fin d)] (block : S → Fin q)
    (n : ℕ) (hn : Fintype.card S ≤ 2 * n)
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
  have heq (c : S → Fin d) := wickSlotMoment_eq_diagrams_half block c n
    Finset.univ (by simpa only [Finset.card_univ] using hn)
  simp_rw [heq]
  exact htotal.trans (mul_le_mul_of_nonneg_right hcount hA)

theorem wickSlotIntegral_weighted_tensor_sum_half_le
    {S : Type*} [Fintype S] [DecidableEq S]
    {q d : ℕ} [Nonempty (Fin d)] (block : S → Fin q)
    (n : ℕ) (hn : Fintype.card S ≤ 2 * n)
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
  exact wickSlotMoment_weighted_tensor_sum_half_le block n hn T

#print axioms wickSlotMoment_eq_diagrams_half
#print axioms wickSlotIntegral_weighted_tensor_sum_half_le

/-- The even tensor moment counts pairs instead of slots. -/
theorem wickTensor_mixed_half_moment_le {q d : ℕ} [Nonempty (Fin d)]
    (j : Fin q → ℕ) (T : ∀ b, (Fin (j b) → Fin d) → ℝ)
    (n : ℕ) (hn : (∑ b, j b) ≤ 2 * n) :
    |∫ x, ∏ b, (∑ a : Fin (j b) → Fin d,
      T b a * wickMultiEval (wickTupleCounts a) x)
      ∂LatticeGaussian.productGaussian d 1| ≤
      (((∑ b, j b) + 1) ^ n : ℕ) *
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
  have h := wickSlotIntegral_weighted_tensor_sum_half_le (S := U)
    Sigma.fst n (by rw [hcard]; exact hn) R
  simp only [hcard, hnorm] at h
  simp_rw [wickTensor_product_eq_slot_sum j T]
  exact h

theorem wickTensor_even_half_moment_le {d j : ℕ} [Nonempty (Fin d)]
    (T : (Fin j → Fin d) → ℝ) (p : ℕ) :
    |∫ x, (∑ a : Fin j → Fin d,
      T a * wickMultiEval (wickTupleCounts a) x) ^ (2 * p)
      ∂LatticeGaussian.productGaussian d 1| ≤
      ((2 * p * j + 1) ^ (p * j) : ℕ) *
        (Real.sqrt (∑ a, T a ^ 2)) ^ (2 * p) := by
  have hn : (∑ _ : Fin (2 * p), j) ≤ 2 * (p * j) := by simp [Nat.mul_assoc]
  simpa only [Finset.sum_const, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] using
      wickTensor_mixed_half_moment_le (fun _ : Fin (2 * p) => j)
        (fun _ => T) (p * j) hn

theorem wickHomogeneous_even_half_moment_le {d j : ℕ} [Nonempty (Fin d)]
    (c : (Fin d → ℕ) → ℝ) (p : ℕ) :
    |∫ x, (∑ α ∈ wickTupleProfiles d j, c α * wickMultiEval α x) ^ (2 * p)
      ∂LatticeGaussian.productGaussian d 1| ≤
      ((2 * p * j + 1) ^ (p * j) : ℕ) *
        ‖∑ α ∈ wickTupleProfiles d j, c α • wickL2MultiEval α‖ ^ (2 * p) := by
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
    _ = |∫ x, (∑ a, T a * wickMultiEval (wickTupleCounts a) x) ^ (2 * p)
        ∂LatticeGaussian.productGaussian d 1| := by
      simp only [T, wickOrderedTensor_reconstruct]
    _ ≤ _ := wickTensor_even_half_moment_le T p
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) hnorm (2 * p)) (Nat.cast_nonneg _)

/-- A homogeneous chaos has half-degree growth for all positive natural moments. -/
theorem wickHomogeneous_eLpNorm_half_le {d j : ℕ} [Nonempty (Fin d)]
    (c : (Fin d → ℕ) → ℝ) {p : ℕ} (hp : 0 < p) :
    eLpNorm (fun x => ∑ α ∈ wickTupleProfiles d j, c α * wickMultiEval α x)
      (p : ℝ≥0∞) (LatticeGaussian.productGaussian d 1) ≤
    ENNReal.ofReal ((Real.sqrt (2 * (p : ℝ) * j + 1)) ^ j *
      ‖∑ α ∈ wickTupleProfiles d j, c α • wickL2MultiEval α‖) := by
  classical
  let v := ∑ α ∈ wickTupleProfiles d j, c α • wickL2MultiEval α
  let f := fun x => ∑ α ∈ wickTupleProfiles d j, c α * wickMultiEval α x
  have hi := wickHomogeneous_power_integrable (j := j) c 1
  simp only [pow_one] at hi
  have hpq : (p : ℝ≥0∞) ≤ (2 * p : ℕ) := by exact_mod_cast (show p ≤ 2 * p by omega)
  refine (eLpNorm_le_eLpNorm_of_exponent_le hpq hi.aestronglyMeasurable).trans ?_
  apply (ENNReal.rpow_le_rpow_iff (show (0 : ℝ) < (2 * p : ℕ) by positivity)).mp
  have hmoment := wickHomogeneous_even_half_moment_le (j := j) c p
  have hpos : 0 ≤ 2 * (p : ℝ) * j + 1 := by positivity
  have hpow : (Real.sqrt (2 * (p : ℝ) * j + 1) ^ j * ‖v‖) ^ (2 * p) =
      ((2 * p * j + 1) ^ (p * j) : ℕ) * ‖v‖ ^ (2 * p) := by
    rw [mul_pow]
    congr 1
    rw [← pow_mul, show j * (2 * p) = 2 * (p * j) by ring,
      pow_mul, Real.sq_sqrt hpos]
    norm_cast
  have habs : (∫⁻ x, ENNReal.ofReal (|f x| ^ (2 * p))
      ∂LatticeGaussian.productGaussian d 1) ≤
      ENNReal.ofReal ((Real.sqrt (2 * (p : ℝ) * j + 1) ^ j * ‖v‖) ^ (2 * p)) := by
    simp_rw [(even_two_mul p).pow_abs]
    rw [← ofReal_integral_eq_lintegral_ofReal
      (wickHomogeneous_power_integrable c (2 * p))
      (Filter.Eventually.of_forall (fun x => (even_two_mul p).pow_nonneg _))]
    apply ENNReal.ofReal_le_ofReal
    rw [hpow]
    exact (le_abs_self _).trans hmoment
  have heq := eLpNorm_nnreal_pow_eq_lintegral (f := f)
    (μ := LatticeGaussian.productGaussian d 1)
    (show ((2 * p : ℕ) : ℝ≥0) ≠ 0 by exact_mod_cast (show 2 * p ≠ 0 by omega))
  simp only [NNReal.coe_natCast, ENNReal.coe_natCast, ENNReal.rpow_natCast,
    Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _)] at heq
  change eLpNorm f (↑(2 * p)) (LatticeGaussian.productGaussian d 1) ^ (↑(2 * p) : ℝ) ≤ ENNReal.ofReal (Real.sqrt (2 * (p : ℝ) * j + 1) ^ j * ‖v‖) ^ (↑(2 * p) : ℝ)
  rw [ENNReal.rpow_natCast, ENNReal.rpow_natCast, heq, ← ENNReal.ofReal_pow (mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) j) (norm_nonneg v))]
  exact habs

#print axioms wickHomogeneous_even_half_moment_le
#print axioms wickHomogeneous_eLpNorm_half_le


theorem wickHomogeneous_eLpNorm_half_polynomial_le {d j : ℕ} [Nonempty (Fin d)]
    (c : (Fin d → ℕ) → ℝ) {p : ℕ} (hp : 0 < p) :
    eLpNorm (fun x => ∑ α ∈ wickTupleProfiles d j, c α * wickMultiEval α x)
      (p : ℝ≥0∞) (LatticeGaussian.productGaussian d 1) ≤
    ENNReal.ofReal (((2 * j + 1) ^ j : ℕ) * (Real.sqrt p) ^ j *
      ‖∑ α ∈ wickTupleProfiles d j, c α • wickL2MultiEval α‖) := by
  refine (wickHomogeneous_eLpNorm_half_le c hp).trans ?_
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hpone : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hs : Real.sqrt (2 * (p : ℝ) * j + 1) ≤ (2 * j + 1) * Real.sqrt p := by
    apply (Real.sqrt_le_iff).2
    constructor
    · positivity
    · rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ p)]
      have hj : (0 : ℝ) ≤ j := by positivity
      nlinarith [sq_nonneg (2 * (j : ℝ)), mul_nonneg hj (sub_nonneg.mpr hpone)]
  have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs j
  simpa only [mul_pow, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one] using h

private theorem sum_ofReal_constant_half (k : ℕ) (a : ℝ) :
    (∑ _j ∈ Finset.range (k + 1), ENNReal.ofReal a) =
      ENNReal.ofReal ((k + 1 : ℕ) * a) := by
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast (k + 1),
    ← ENNReal.ofReal_mul (Nat.cast_nonneg (k + 1))]

theorem wickDegreeSpan_eLpNorm_half_le {d k : ℕ} [Nonempty (Fin d)]
    {f : (Fin d → ℝ) → ℝ} (hf : f ∈ wickDegreeSpan d k)
    {p : ℕ} (hp : 0 < p) :
    eLpNorm f (p : ℝ≥0∞) (LatticeGaussian.productGaussian d 1) ≤
      ENNReal.ofReal (gaussianPolynomialMomentConstant k * (Real.sqrt p) ^ k *
        ‖(wickDegreeSpan_memLp hf).toLp f‖) := by
  classical
  obtain ⟨c, hc, hLc⟩ := wickDegreeSpan_exists_L2_coefficients hf
  let F (j : ℕ) := fun x => ∑ α ∈ wickTupleProfiles d j, c α * wickMultiEval α x
  have hdecomp : f = ∑ j ∈ Finset.range (k + 1), F j := by
    funext x
    simpa [F] using (hc x).trans (wickDegreeProfiles_sum_by_degree _)
  have hnorm (j : ℕ) (hj : j ∈ Finset.range (k + 1)) :
      eLpNorm (F j) (p : ℝ≥0∞) (LatticeGaussian.productGaussian d 1) ≤
        ENNReal.ofReal (((2 * (k + 1)) ^ k : ℕ) * (Real.sqrt p) ^ k *
          ‖(wickDegreeSpan_memLp hf).toLp f‖) := by
    have hjk : j ≤ k := by simpa using hj
    have hconst : (2 * j + 1) ^ j ≤ (2 * (k + 1)) ^ k := by
      exact (Nat.pow_le_pow_left (by omega) j).trans
        (Nat.pow_le_pow_right (by omega) hjk)
    have hpower : (Real.sqrt p) ^ j ≤ (Real.sqrt p) ^ k := by
      exact pow_le_pow_right₀ (by simpa using (Real.sqrt_le_sqrt (by exact_mod_cast hp : (1 : ℝ) ≤ p))) hjk
    have hLj := wickHomogeneous_norm_le_total hjk c
    rw [← hLc] at hLj
    refine (wickHomogeneous_eLpNorm_half_polynomial_le c hp).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hcreal : (((2 * j + 1) ^ j : ℕ) : ℝ) ≤
        (((2 * (k + 1)) ^ k : ℕ) : ℝ) := by exact_mod_cast hconst
    have hfactor := mul_le_mul hcreal hpower (pow_nonneg (Real.sqrt_nonneg p) j)
      (Nat.cast_nonneg ((2 * (k + 1)) ^ k))
    exact mul_le_mul hfactor hLj (norm_nonneg _) (by positivity)
  have htriangle := eLpNorm_sum_le (s := Finset.range (k + 1)) (f := F)
    (μ := LatticeGaussian.productGaussian d 1) (p := (p : ℝ≥0∞))
    (fun j _ => (wickExpansion_memLp (wickTupleProfiles d j) c).aestronglyMeasurable)
    (by exact_mod_cast hp)
  have hsum := Finset.sum_le_sum hnorm
  have hsame := congrArg (fun g : (Fin d → ℝ) → ℝ =>
    eLpNorm g (p : ℝ≥0∞) (LatticeGaussian.productGaussian d 1)) hdecomp
  have hbound := hsame.le.trans (htriangle.trans hsum)
  rw [sum_ofReal_constant_half] at hbound
  simpa only [gaussianPolynomialMomentConstant, mul_assoc] using hbound


#print axioms wickDegreeSpan_eLpNorm_half_le
theorem wickDegreeSpan_lintegral_half_le {d k : ℕ}
    {f : (Fin d → ℝ) → ℝ} (hf : f ∈ wickDegreeSpan d k)
    {p : ℕ} (hp : 0 < p) :
    (∫⁻ x, ENNReal.ofReal (|f x| ^ p) ∂LatticeGaussian.productGaussian d 1) ≤
      ENNReal.ofReal ((gaussianPolynomialMomentConstant k * ((Real.sqrt p) ^ k *
        Real.sqrt (∫ x, (f x) ^ 2 ∂LatticeGaussian.productGaussian d 1))) ^ p) := by
  cases d with
  | zero =>
    have hconst : f = fun _ => f 0 := by
      funext x
      exact congrArg f (Subsingleton.elim x 0)
    rw [hconst]
    simp only [integral_const, probReal_univ, one_smul,
      lintegral_const, measure_univ, mul_one, Real.sqrt_sq_eq_abs]
    apply ENNReal.ofReal_le_ofReal
    apply pow_le_pow_left₀ (abs_nonneg _)
    have hpone : (1 : ℝ) ≤ p := by exact_mod_cast hp
    have hfactor := mul_le_mul (one_le_gaussianPolynomialMomentConstant k)
      (one_le_pow₀ (show (1 : ℝ) ≤ Real.sqrt p by simpa using Real.sqrt_le_sqrt hpone) : (1 : ℝ) ≤ (Real.sqrt p) ^ k) (by norm_num : (0 : ℝ) ≤ 1)
      (le_trans (by norm_num) (one_le_gaussianPolynomialMomentConstant k))
    simpa only [one_mul, mul_assoc] using
      mul_le_mul_of_nonneg_right hfactor (abs_nonneg (f 0))
  | succ d =>
    have h := ENNReal.pow_le_pow_left (n := p) (wickDegreeSpan_eLpNorm_half_le hf hp)
    have hpzero : (p : ℝ≥0) ≠ 0 := by exact_mod_cast hp.ne'
    have heq := eLpNorm_nnreal_pow_eq_lintegral
      (f := f) (μ := LatticeGaussian.productGaussian (d + 1) 1) hpzero
    simp only [NNReal.coe_natCast, ENNReal.coe_natCast, ENNReal.rpow_natCast,
      Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _)] at heq
    have hB : 0 ≤ gaussianPolynomialMomentConstant k :=
      le_trans (by norm_num) (one_le_gaussianPolynomialMomentConstant k)
    rw [← ENNReal.ofReal_pow (mul_nonneg (mul_nonneg hB
      (pow_nonneg (Real.sqrt_nonneg p) k)) (norm_nonneg _))] at h
    simpa only [heq, wickDegreeSpan_norm_eq_sqrt_integral hf, mul_assoc] using h


#print axioms wickDegreeSpan_lintegral_half_le

namespace UpstreamLattice
open Pphi2Clean.Continuum MvPolynomial
theorem gibbsActualEnergy_half_moments (k : ℕ) (hk : 2 ≤ k)
    (a : Fin (k + 1) → ℝ) (L mass : ℝ) (hL : 0 < L) (hm : 0 < mass)
    :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p R N : ℕ) [NeZero N], 2 ≤ p →
      let V := gibbsMaskedPolynomialEnergy N k (fun i ↦ a i.castSucc) (a (Fin.last k)) L mass 1
      let W := gibbsMaskedPolynomialEnergy N k (fun i ↦ a i.castSucc) (a (Fin.last k)) L mass
        (gibbsCoarseMask 2 N R)
      let μ := finiteCovarianceGaussianMeasure (latticeCovarianceGJ 2 N (L / (N : ℝ)) mass
        (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm)
      (∫⁻ ω, ENNReal.ofReal (|V ω - W ω| ^ p) ∂μ) ≤
        ENNReal.ofReal ((C * ((Real.sqrt p)^k * ((R : ℝ)+1) ^ (-(1 : ℝ)/k))) ^ p) := by
  let B := gaussianPolynomialMomentConstant k
  have hB : 0 ≤ B := le_trans (by norm_num) (one_le_gaussianPolynomialMomentConstant k)
  obtain ⟨D, hD, hRate⟩ := gibbsActualLatticePolynomialEnergy_uniform_rate k hk a L mass hL hm
  refine ⟨B * Real.sqrt D, by positivity, ?_⟩
  intro p R N _ hp V W μ
  let T := latticeCovarianceGJ 2 N (L / (N : ℝ)) mass
    (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm
  let γ := Pphi2Clean.LatticeGaussian.productGaussian (Fintype.card (FinLatticeSites 2 N)) 1
  let E := fun ω ↦ V ω - W ω
  have hmap := covarianceConfiguration_measurable T
  have hE : Measurable E := (gibbsMaskedPolynomialEnergy_measurable ..).sub
    (gibbsMaskedPolynomialEnergy_measurable ..)
  obtain ⟨P, hP, hEq⟩ := gibbsPolynomialEnergyError_noise_polynomial N k R
    (fun i ↦ a i.castSucc) (a (Fin.last k)) L mass T
  change ∀ z, eval z P = E (covarianceConfiguration T z) at hEq
  have hSq : (∫ z, (eval z P)^2 ∂γ) = ∫ ω, (E ω)^2 ∂μ := by
    simp_rw [hEq]
    exact (integral_map hmap.aemeasurable (hE.pow_const 2).aestronglyMeasurable).symm
  have hMom : (∫⁻ ω, ENNReal.ofReal (|E ω| ^ p) ∂μ) =
      ∫⁻ z, ENNReal.ofReal (|eval z P| ^ p) ∂γ := by
    simp_rw [hEq]
    exact lintegral_map (hE.abs.pow_const p).ennreal_ofReal hmap
  have hBase : 0 < (R : ℝ) + 1 := by positivity
  have hBound := hRate N R
  change (∫ ω, (∑ j, a j * gibbsLatticeWickError N j.val R L mass ω)^2 ∂μ) ≤ _ at hBound
  have hRoot : Real.sqrt (∫ z, (eval z P)^2 ∂γ) ≤
      Real.sqrt D * ((R : ℝ)+1) ^ (-(1 : ℝ)/k) := by
    rw [hSq]
    simp_rw [show ∀ ω, E ω = ∑ j, a j * gibbsLatticeWickError N j.val R L mass ω from
      gibbsMaskedPolynomialEnergy_sub_eq_wickError N k R a L mass]
    refine (Real.sqrt_le_sqrt hBound).trans_eq ?_
    rw [Real.sqrt_mul hD.le, Real.sqrt_eq_rpow (((R : ℝ) + 1) ^ (-(2 : ℝ) / k)), ← Real.rpow_mul hBase.le]
    congr 2
    ring
  change (∫⁻ ω, ENNReal.ofReal (|E ω| ^ p) ∂μ) ≤ _
  rw [hMom]
  refine (wickDegreeSpan_lintegral_half_le (mvPolynomial_eval_mem_wickDegreeSpan P hP) (by omega : 0 < p)).trans (ENNReal.ofReal_le_ofReal ?_)
  apply pow_le_pow_left₀ (by positivity)
  calc
    _ ≤ B * ((Real.sqrt p)^k * (Real.sqrt D * ((R : ℝ)+1) ^ (-(1 : ℝ)/k))) := by gcongr
    _ = _ := by ring


#print axioms gibbsActualEnergy_half_moments
end UpstreamLattice
end Pphi2Clean
