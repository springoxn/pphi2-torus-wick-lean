import AImathPPhi2Clean.GibbsWickTensorBound

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal NNReal

namespace Pphi2Clean

/-- Every natural power of a finite Wick expansion is Gaussian-integrable. -/
theorem wickExpansion_power_integrable {d : ℕ} {A : Type*} [Fintype A]
    (c : A → ℝ) (α : A → Fin d → ℕ) (q : ℕ) :
    Integrable (fun x => (∑ a, c a * wickMultiEval (α a) x) ^ q)
      (LatticeGaussian.productGaussian d 1) := by
  classical
  have hi (a : Fin q → A) :
      Integrable (fun x => ∏ b, c (a b) * wickMultiEval (α (a b)) x)
        (LatticeGaussian.productGaussian d 1) := by
    simpa only [Finset.prod_mul_distrib] using
      (wickMultiEval_multiblock_integrable (fun b => α (a b))).const_mul
        (∏ b, c (a b))
  have h := integrable_finsetSum Finset.univ (fun a _ => hi a)
  have heq (x : Fin d → ℝ) :
      (∑ a : Fin q → A, ∏ b, c (a b) * wickMultiEval (α (a b)) x) =
        (∑ a, c a * wickMultiEval (α a) x) ^ q := by
    rw [← Fintype.prod_sum (fun (_ : Fin q) a => c a * wickMultiEval (α a) x)]
    simp
  simpa only [heq] using h

theorem wickHomogeneous_power_integrable {d j : ℕ}
    (c : (Fin d → ℕ) → ℝ) (q : ℕ) :
    Integrable (fun x => (∑ α ∈ wickTupleProfiles d j,
      c α * wickMultiEval α x) ^ q)
      (LatticeGaussian.productGaussian d 1) := by
  classical
  have h := wickExpansion_power_integrable (fun α : wickTupleProfiles d j => c α)
    (fun α => α.val) q
  have heq (x : Fin d → ℝ) :
      (∑ α : wickTupleProfiles d j, c α * wickMultiEval α x) =
        ∑ α ∈ wickTupleProfiles d j, c α * wickMultiEval α x :=
    Finset.sum_coe_sort (wickTupleProfiles d j)
      (fun α => c α * wickMultiEval α x)
  simpa only [heq] using h

/-- The even absolute moment is bounded for the actual Gaussian measure. -/
theorem wickHomogeneous_even_lintegral_le {d j : ℕ} [Nonempty (Fin d)]
    (c : (Fin d → ℕ) → ℝ) {q : ℕ} (hq : Even q) :
    (∫⁻ x, ENNReal.ofReal
      (|∑ α ∈ wickTupleProfiles d j, c α * wickMultiEval α x| ^ q)
      ∂LatticeGaussian.productGaussian d 1) ≤
    ENNReal.ofReal (((q * j + 1) ^ j : ℕ) *
      ‖∑ α ∈ wickTupleProfiles d j, c α • wickL2MultiEval α‖) ^ q := by
  classical
  simp_rw [hq.pow_abs]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (wickHomogeneous_power_integrable c q)
    (Filter.Eventually.of_forall (fun x => hq.pow_nonneg _))]
  rw [← ENNReal.ofReal_pow (mul_nonneg (by positivity) (norm_nonneg _))]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ |∫ x, (∑ α ∈ wickTupleProfiles d j, c α * wickMultiEval α x) ^ q
        ∂LatticeGaussian.productGaussian d 1| := le_abs_self _
    _ ≤ _ := wickHomogeneous_power_moment_le c q
    _ = _ := by
      simp only [mul_pow, Nat.cast_pow, ← pow_mul, Nat.mul_comm j q]

/-- Taking an even root gives a dimension-independent homogeneous Gaussian Lq bound. -/
theorem wickHomogeneous_even_eLpNorm_le {d j : ℕ} [Nonempty (Fin d)]
    (c : (Fin d → ℕ) → ℝ) {q : ℕ} (hq : Even q) (hqpos : 0 < q) :
    eLpNorm (fun x => ∑ α ∈ wickTupleProfiles d j, c α * wickMultiEval α x)
      (q : ℝ≥0∞) (LatticeGaussian.productGaussian d 1) ≤
    ENNReal.ofReal (((q * j + 1) ^ j : ℕ) *
      ‖∑ α ∈ wickTupleProfiles d j, c α • wickL2MultiEval α‖) := by
  classical
  apply (ENNReal.rpow_le_rpow_iff (show (0 : ℝ) < q by exact_mod_cast hqpos)).mp
  have h := wickHomogeneous_even_lintegral_le (j := j) c hq
  have hp : (q : ℝ≥0) ≠ 0 := by exact_mod_cast hqpos.ne'
  have heq := eLpNorm_nnreal_pow_eq_lintegral
    (f := fun x => ∑ α ∈ wickTupleProfiles d j, c α * wickMultiEval α x)
    (μ := LatticeGaussian.productGaussian d 1) hp
  simp only [NNReal.coe_natCast, ENNReal.coe_natCast,
    ENNReal.rpow_natCast, Real.enorm_eq_ofReal_abs,
    ← ENNReal.ofReal_pow (abs_nonneg _)] at heq
  simpa only [ENNReal.rpow_natCast, heq] using h

/-- A larger even exponent controls every positive natural exponent. -/
theorem wickHomogeneous_eLpNorm_le {d j : ℕ} [Nonempty (Fin d)]
    (c : (Fin d → ℕ) → ℝ) {p : ℕ} (hp : 0 < p) :
    eLpNorm (fun x => ∑ α ∈ wickTupleProfiles d j, c α * wickMultiEval α x)
      (p : ℝ≥0∞) (LatticeGaussian.productGaussian d 1) ≤
    ENNReal.ofReal (((2 * p * j + 1) ^ j : ℕ) *
      ‖∑ α ∈ wickTupleProfiles d j, c α • wickL2MultiEval α‖) := by
  classical
  have hi := wickHomogeneous_power_integrable (j := j) c 1
  simp only [pow_one] at hi
  have hpq : (p : ℝ≥0∞) ≤ (2 * p : ℕ) := by
    exact_mod_cast (show p ≤ 2 * p by omega)
  calc
    _ ≤ eLpNorm
        (fun x => ∑ α ∈ wickTupleProfiles d j, c α * wickMultiEval α x)
        ((2 * p : ℕ) : ℝ≥0∞) (LatticeGaussian.productGaussian d 1) :=
      eLpNorm_le_eLpNorm_of_exponent_le hpq hi.aestronglyMeasurable
    _ ≤ _ := wickHomogeneous_even_eLpNorm_le c (even_two_mul p) (by omega)

/-- The dependence on the moment exponent is polynomial of the chaos degree. -/
theorem wickHomogeneous_eLpNorm_polynomial_le {d j : ℕ} [Nonempty (Fin d)]
    (c : (Fin d → ℕ) → ℝ) {p : ℕ} (hp : 0 < p) :
    eLpNorm (fun x => ∑ α ∈ wickTupleProfiles d j, c α * wickMultiEval α x)
      (p : ℝ≥0∞) (LatticeGaussian.productGaussian d 1) ≤
    ENNReal.ofReal ((((2 * j + 1) ^ j : ℕ) : ℝ) * (p : ℝ) ^ j *
      ‖∑ α ∈ wickTupleProfiles d j, c α • wickL2MultiEval α‖) := by
  classical
  have hbase : 2 * p * j + 1 ≤ (2 * j + 1) * p := by nlinarith
  have hpower : (((2 * p * j + 1) ^ j : ℕ) : ℝ) ≤
      (((2 * j + 1) * p) ^ j : ℕ) := by
    exact_mod_cast (Nat.pow_le_pow_left hbase j)
  calc
    _ ≤ _ := wickHomogeneous_eLpNorm_le c hp
    _ ≤ ENNReal.ofReal ((((2 * j + 1) * p) ^ j : ℕ) *
        ‖∑ α ∈ wickTupleProfiles d j, c α • wickL2MultiEval α‖) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hpower (norm_nonneg _))
    _ = _ := by simp only [Nat.cast_pow, Nat.cast_mul, mul_pow, mul_assoc]

/-- The resulting absolute moment bound concerns the actual Gaussian integral. -/
theorem wickHomogeneous_lintegral_le {d j : ℕ} [Nonempty (Fin d)]
    (c : (Fin d → ℕ) → ℝ) {p : ℕ} (hp : 0 < p) :
    (∫⁻ x, ENNReal.ofReal
      (|∑ α ∈ wickTupleProfiles d j, c α * wickMultiEval α x| ^ p)
      ∂LatticeGaussian.productGaussian d 1) ≤
    ENNReal.ofReal ((((2 * j + 1) ^ j : ℕ) : ℝ) * (p : ℝ) ^ j *
      ‖∑ α ∈ wickTupleProfiles d j, c α • wickL2MultiEval α‖) ^ p := by
  classical
  have h := ENNReal.pow_le_pow_left (n := p)
    (wickHomogeneous_eLpNorm_polynomial_le (j := j) c hp)
  have hpzero : (p : ℝ≥0) ≠ 0 := by exact_mod_cast hp.ne'
  have heq := eLpNorm_nnreal_pow_eq_lintegral
    (f := fun x => ∑ α ∈ wickTupleProfiles d j, c α * wickMultiEval α x)
    (μ := LatticeGaussian.productGaussian d 1) hpzero
  simp only [NNReal.coe_natCast, ENNReal.coe_natCast,
    ENNReal.rpow_natCast, Real.enorm_eq_ofReal_abs,
    ← ENNReal.ofReal_pow (abs_nonneg _)] at heq
  simpa only [heq] using h

end Pphi2Clean

#print axioms Pphi2Clean.wickExpansion_power_integrable
#print axioms Pphi2Clean.wickHomogeneous_power_integrable
#print axioms Pphi2Clean.wickHomogeneous_even_lintegral_le
#print axioms Pphi2Clean.wickHomogeneous_even_eLpNorm_le
#print axioms Pphi2Clean.wickHomogeneous_eLpNorm_le
#print axioms Pphi2Clean.wickHomogeneous_eLpNorm_polynomial_le
#print axioms Pphi2Clean.wickHomogeneous_lintegral_le
