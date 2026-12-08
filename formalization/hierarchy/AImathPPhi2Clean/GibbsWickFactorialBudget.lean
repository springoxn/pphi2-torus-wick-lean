import AImathPPhi2Clean.GibbsWickExplicitShellBounds
import Mathlib.Analysis.Complex.Exponential

noncomputable section
namespace Pphi2Clean.UpstreamLattice

/-- Numerical factor in the covariance shell estimate. -/
def gibbsHierarchyShellConstant (c s : ℝ) : ℝ :=
  8 * max 1 ((2 * c) ^ (2 : ℕ)) * (1 + 2 / min 1 s)

/-- The order-dependent covariance shell bound grows at most linearly. -/
theorem gibbsHierarchy_covarianceShell_le (c s : ℝ) (hc : 0 ≤ c) (hs : 0 < s)
    (j : ℕ) (hj : 0 < j) :
    (∑' r : ℕ, gibbsShellMajorant c (1 + min 1 s / (4 * (j : ℝ))) r) ≤
      gibbsHierarchyShellConstant c s * (j : ℝ) := by
  let a : ℝ := min 1 s
  let u : ℝ := 1 + a / (4 * (j : ℝ))
  have ha : 0 < a := lt_min zero_lt_one hs
  have ha1 : a ≤ 1 := min_le_left ..
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hu : 1 < u := by dsimp [u]; linarith [div_pos ha (show 0 < 4 * (j : ℝ) by linarith)]
  have hu2 : u ≤ 2 := by
    dsimp [u]
    have h := (div_le_iff₀ (show 0 < 4 * (j : ℝ) by linarith)).2
      (show a ≤ 1 * (4 * (j : ℝ)) by linarith)
    linarith
  change (∑' r : ℕ, gibbsShellMajorant c u r) ≤ _
  refine (gibbsShellMajorant_explicit_bound c u hc hu hu2).trans ?_
  have hdiv : 1 / (2 * (u - 1)) = 2 / a * (j : ℝ) := by
    dsimp [u]
    field_simp [ha.ne', show (j : ℝ) ≠ 0 by linarith] <;> ring
  rw [hdiv]
  unfold gibbsHierarchyShellConstant
  change 8 * max 1 ((2 * c) ^ (2 : ℕ)) * (1 + 2 / a * (j : ℝ)) ≤
    8 * max 1 ((2 * c) ^ (2 : ℕ)) * (1 + 2 / a) * (j : ℝ)
  rw [mul_assoc (8 * max 1 ((2 * c) ^ (2 : ℕ))) (1 + 2 / a) (j : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith

/-- The numerical loss from a linear shell budget is at most one factorial. -/
theorem gibbsHierarchy_factorial_budget (j : ℕ) (hj : 0 < j)
    (B u q M S : ℝ) (hB : 1 ≤ B) (hu : 1 ≤ u) (hq : 1 ≤ q)
    (hM : 0 ≤ M) (hS : 0 ≤ S) (hMj : M ≤ B * (j : ℝ)) (hS12 : S ≤ 12) :
    (j.factorial : ℝ) * M ^ ((j : ℝ) / u) * S ^ (1 / q) ≤
      (12 * Real.exp 1 * B) ^ j * (j.factorial : ℝ) ^ 2 := by
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hBj : 1 ≤ B * (j : ℝ) := by nlinarith [mul_nonneg (sub_nonneg.mpr hB) (sub_nonneg.mpr hjr)]
  have hMR : M ^ ((j : ℝ) / u) ≤ (B * (j : ℝ)) ^ j := by
    rw [← Real.rpow_natCast]
    exact (Real.rpow_le_rpow hM hMj (by positivity)).trans
      (Real.rpow_le_rpow_of_exponent_le hBj ((div_le_iff₀ (by linarith)).2 (by nlinarith)))
  have hSR : S ^ (1 / q) ≤ 12 := by
    refine (Real.rpow_le_rpow hS hS12 (by positivity)).trans ?_
    conv_rhs => rw [← Real.rpow_one 12]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) ((div_le_iff₀ (by linarith)).2 (by linarith))
  have hfac : 0 < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have hpow : (j : ℝ) ^ j ≤ (Real.exp 1) ^ j * (j.factorial : ℝ) := by
    have h := (div_le_iff₀ hfac).1 (Real.pow_div_factorial_le_exp (j : ℝ) (Nat.cast_nonneg j) j)
    rw [← Real.exp_nat_mul]
    simpa using h
  have hM' : M ^ ((j : ℝ) / u) ≤ (Real.exp 1 * B) ^ j * (j.factorial : ℝ) := by
    refine hMR.trans ?_
    rw [mul_pow, mul_pow]
    calc
      _ ≤ B ^ j * ((Real.exp 1) ^ j * (j.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = _ := by ring
  have h12 : (12 : ℝ) ≤ 12 ^ j := by
    simpa using (pow_le_pow_right₀ (show (1 : ℝ) ≤ 12 by norm_num) (show 1 ≤ j from hj))
  calc
    _ ≤ (j.factorial : ℝ) * ((Real.exp 1 * B) ^ j * (j.factorial : ℝ)) * 12 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hM' hfac.le) hSR (by positivity) (by positivity)
    _ ≤ (j.factorial : ℝ) * ((Real.exp 1 * B) ^ j * (j.factorial : ℝ)) * 12 ^ j :=
      mul_le_mul_of_nonneg_left h12 (by positivity)
    _ = _ := by rw [show 12 * Real.exp 1 * B = 12 * (Real.exp 1 * B) by ring, mul_pow]; ring

#print axioms gibbsHierarchy_covarianceShell_le
#print axioms gibbsHierarchy_factorial_budget
end Pphi2Clean.UpstreamLattice
