import AImathPPhi2Clean.GibbsCoarseVariance

noncomputable section
namespace Pphi2Clean

/-- Wick homogeneity under simultaneous scaling of field and variance. -/
theorem wickMonomial_scale (A c y : ℝ) (n : ℕ) :
    wickMonomial n (A ^ 2 * c) (A * y) = A ^ n * wickMonomial n c y := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n hn hn1 =>
    rw [wickMonomial_succ_succ, wickMonomial_succ_succ, hn, hn1]
    simp only [pow_succ]
    ring

theorem wickMonomial_bounds (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (c y : ℝ), 0 ≤ c → c ≤ 1 →
      let M := max 1 |y|
      |wickMonomial n c y| ≤ B * M ^ n ∧
      |wickMonomial n c y - y ^ n| ≤ B * M ^ (n - 1) := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨1, by norm_num, by simp⟩
  | one =>
    refine ⟨1, by norm_num, ?_⟩
    intro c y hc hc1
    simp [le_max_right]
  | more n hn hn1 =>
    obtain ⟨B, hB, hb⟩ := hn
    obtain ⟨D, hD, hd⟩ := hn1
    let K := D + ((n : ℝ) + 1) * B
    have hK : 0 ≤ K := by dsimp [K]; positivity
    refine ⟨K, hK, ?_⟩
    intro c y hc hc1
    let M := max 1 |y|
    have hm : 1 ≤ M := le_max_left _ _
    have hm0 : 0 ≤ M := by linarith
    have hy : |y| ≤ M := le_max_right _ _
    obtain ⟨hbn, _⟩ := hb c y hc hc1
    obtain ⟨hdn, hde⟩ := hd c y hc hc1
    change _ ≤ D * M ^ (n + 1) at hdn
    change _ ≤ D * M ^ n at hde
    have hc' : ((n : ℝ) + 1) * c ≤ (n : ℝ) + 1 := by
      simpa using mul_le_mul_of_nonneg_left hc1 (by positivity : 0 ≤ (n : ℝ) + 1)
    have hp (j : ℕ) : M ^ n ≤ M ^ (n + j) := pow_le_pow_right₀ hm (by omega)
    have hterm (j : ℕ) :
        |((n : ℝ) + 1) * c * wickMonomial n c y| ≤ ((n : ℝ) + 1) * B * M ^ (n+j) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((n : ℝ) + 1) * c)]
      calc
        _ ≤ ((n : ℝ) + 1) * (B * M ^ n) :=
          mul_le_mul hc' hbn (abs_nonneg _) (by positivity)
        _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hp j) hB) (by positivity)
    dsimp only
    constructor
    · rw [wickMonomial_succ_succ]
      refine (abs_sub _ _).trans ?_
      have hfirst : |y * wickMonomial (n+1) c y| ≤ D * M ^ (n + 2) := by
        rw [abs_mul]
        refine (mul_le_mul hy hdn (abs_nonneg _) hm0).trans_eq ?_
        rw [pow_succ]; ring
      exact (add_le_add hfirst (hterm 2)).trans_eq (by dsimp [K]; ring)
    · rw [wickMonomial_succ_succ, show y ^ (n+2) = y * y ^ (n+1) by rw [pow_succ, mul_comm]]
      rw [show y * wickMonomial (n+1) c y - ((n : ℝ) + 1) * c * wickMonomial n c y -
          y * y ^ (n+1) = y * (wickMonomial (n+1) c y - y ^ (n+1)) -
          ((n : ℝ)+1) * c * wickMonomial n c y by ring]
      refine (abs_sub _ _).trans ?_
      have hfirst : |y * (wickMonomial (n+1) c y - y ^ (n+1))| ≤ D * M ^ (n + 1) := by
        rw [abs_mul]
        change |y| * |wickMonomial (n+1) c y - y ^ (n+1)| ≤ _
        refine (mul_le_mul hy hde (abs_nonneg _) hm0).trans_eq ?_
        rw [pow_succ]; ring
      exact (add_le_add hfirst (hterm 1)).trans_eq (by dsimp [K]; ring)

#print axioms wickMonomial_scale
#print axioms wickMonomial_bounds
end Pphi2Clean
