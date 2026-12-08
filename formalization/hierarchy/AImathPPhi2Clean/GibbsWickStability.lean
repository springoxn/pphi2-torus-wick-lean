import AImathPPhi2Clean.GibbsCoarseStability

noncomputable section
namespace Pphi2Clean

/-- Uniform stability after normalizing the variance to the unit interval. -/
theorem wickPolynomial_normalized_lower (k : ℕ) (hk : 0 < k) (he : Even k)
    (a : Fin k → ℝ) (b : ℝ) (hb : 0 < b) :
    ∃ K : ℝ, 0 < K ∧ ∀ (c y : ℝ) (t : Fin k → ℝ), 0 ≤ c → c ≤ 1 →
      (∀ i, |t i| ≤ |a i|) →
      -K ≤ b * wickMonomial k c y + ∑ i, t i * wickMonomial i.val c y := by
  obtain ⟨B, hB, hBnd⟩ := wickMonomial_bounds k
  choose C hC hCnd using fun i : Fin k ↦ wickMonomial_bounds i.val
  let H := b * B + ∑ i, |a i| * C i
  have hH : 0 ≤ H := add_nonneg (mul_nonneg hb.le hB)
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (hC i))
  let D := 1 + H / b
  have hD : 1 ≤ D := by dsimp [D]; linarith [div_nonneg hH hb.le]
  have hDb : H ≤ b * D := by
    dsimp [D]
    field_simp <;> nlinarith
  refine ⟨H * D ^ (k - 1) + 1, by positivity, ?_⟩
  intro c y t hc hc1 ht
  let M := max 1 |y|
  have hM : 1 ≤ M := le_max_left _ _
  have hM0 : 0 ≤ M := by linarith
  have hi (i : Fin k) : -(|a i| * C i * M ^ (k-1)) ≤ t i * wickMonomial i.val c y := by
    have hs : |wickMonomial i.val c y| ≤ C i * M ^ (k-1) :=
      ((hCnd i c y hc hc1).1).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hM (by have := i.isLt; omega)) (hC i))
    have hw := mul_le_mul (ht i) hs (abs_nonneg _) (abs_nonneg (a i))
    rw [← abs_mul, ← mul_assoc] at hw
    linarith [neg_abs_le (t i * wickMonomial i.val c y)]
  have hl := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hi i)
  simp only [Finset.sum_neg_distrib, ← Finset.sum_mul] at hl
  have hh : -H * M ^ (k-1) ≤ b * wickMonomial k c y +
      (∑ i, t i * wickMonomial i.val c y) - b * y ^ k := by
    have h := (abs_le.mp (hBnd c y hc hc1).2).1
    have hp := mul_le_mul_of_nonneg_left h hb.le
    dsimp [H]
    linarith only [hl, hp]
  by_cases hy : D ≤ |y|
  · have hMy : M = |y| := max_eq_right (hD.trans hy)
    have hp : |y| ^ k = y ^ k := he.pow_abs _
    have hh' : H * M ^ (k-1) ≤ b * y ^ k := by
      rw [← hp, ← hMy, show k = (k-1)+1 by omega, pow_succ]
      rw [show (k - 1 + 1 - 1) = k - 1 by omega]
      calc
        _ ≤ (b * M) * M ^ (k-1) := mul_le_mul_of_nonneg_right
          (hDb.trans (mul_le_mul_of_nonneg_left (hMy ▸ hy) hb.le)) (by positivity)
        _ = _ := by ring
    linarith [mul_nonneg hH (pow_nonneg (show 0 ≤ D by linarith) (k-1))]
  · have hMD : M ≤ D := max_le hD (le_of_not_ge hy)
    have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM0 hMD (k-1)) hH
    linarith [mul_nonneg hb.le (he.pow_nonneg y)]

/-- Stability of a Wick polynomial with positive even leading term at any variance. -/
theorem wickPolynomial_lower (k : ℕ) (hk : 0 < k) (he : Even k)
    (a : Fin k → ℝ) (b : ℝ) (hb : 0 < b) :
    ∃ K : ℝ, 0 < K ∧ ∀ (c x : ℝ), 0 ≤ c →
      -(K * Real.sqrt (1 + c) ^ k) ≤
        b * wickMonomial k c x + ∑ i, a i * wickMonomial i.val c x := by
  obtain ⟨K, hK, hh⟩ := wickPolynomial_normalized_lower k hk he a b hb
  refine ⟨K, hK, ?_⟩
  intro c x hc
  let A := Real.sqrt (1+c)
  have hA2 : A ^ 2 = 1+c := Real.sq_sqrt (by linarith)
  have hA : 0 < A := Real.sqrt_pos.mpr (by linarith)
  have hA1 : 1 ≤ A := by nlinarith [sq_nonneg (A - 1)]
  let t (i : Fin k) := a i * A ^ i.val / A ^ k
  have ht (i : Fin k) : |t i| ≤ |a i| := by
    rw [show t i = _ from rfl, abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ A ^ i.val),
      abs_of_nonneg (by positivity : 0 ≤ A ^ k)]
    apply (div_le_iff₀ (by positivity)).mpr
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA1 i.isLt.le) (abs_nonneg _)
  have h := hh (c/A^2) (x/A) t (by positivity) (by rw [hA2]; apply (div_le_one (by linarith)).mpr; linarith) ht
  have hs (j : ℕ) : wickMonomial j c x = A ^ j * wickMonomial j (c/A^2) (x/A) := by
    rw [← wickMonomial_scale]
    congr 1
    · field_simp
    · field_simp
  have hmul := mul_le_mul_of_nonneg_right h (pow_nonneg hA.le k)
  rw [add_mul, Finset.sum_mul] at hmul
  simp_rw [hs]
  have hterm (i : Fin k) : t i * wickMonomial i.val (c/A^2) (x/A) * A^k =
      a i * (A ^ i.val * wickMonomial i.val (c/A^2) (x/A)) := by
    dsimp [t]; field_simp
  simp_rw [hterm] at hmul
  have htop : b * wickMonomial k (c/A^2) (x/A) * A^k = b * (A^k * wickMonomial k (c/A^2) (x/A)) := by ring
  rw [htop] at hmul
  simpa only [neg_mul, A] using hmul

#print axioms wickPolynomial_lower
end Pphi2Clean
