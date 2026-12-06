import AImathPPhi2Clean.GibbsWickYoungCoarseTail

open scoped NNReal

namespace Pphi2Clean

theorem finitePowerSum_rpow_add_le
    {α : Type*} [Fintype α] (a b : α → ℝ≥0) (p : ℝ) (hp : 1 ≤ p) :
    (∑ x : α, (a x + b x) ^ p) ≤
      (2 : ℝ≥0) ^ p *
        ((∑ x : α, a x ^ p) + (∑ x : α, b x ^ p)) := by
  have hp0 : 0 ≤ p := le_trans (by norm_num) hp
  have hpoint (x : α) :
      (a x + b x) ^ p ≤ (2 : ℝ≥0) ^ p *
        (a x ^ p + b x ^ p) := by
    let m := max (a x) (b x)
    have hab : a x + b x ≤ m + m :=
      add_le_add (le_max_left _ _) (le_max_right _ _)
    have hmono := NNReal.rpow_le_rpow hab hp0
    have htwo : m + m = (2 : ℝ≥0) * m := by rw [two_mul]
    rw [htwo, NNReal.mul_rpow] at hmono
    have hmax : m ^ p ≤ a x ^ p + b x ^ p := by
      dsimp [m]
      by_cases h : a x ≤ b x
      · rw [max_eq_right h]
        exact le_add_of_nonneg_left (by positivity)
      · have h' : b x ≤ a x := le_of_not_ge h
        rw [max_eq_left h']
        exact le_add_of_nonneg_right (by positivity)
    exact hmono.trans (mul_le_mul_of_nonneg_left hmax (by positivity))
  calc
    (∑ x : α, (a x + b x) ^ p) ≤
        ∑ x : α, (2 : ℝ≥0) ^ p * (a x ^ p + b x ^ p) := by
          apply Finset.sum_le_sum
          intro x hx
          exact hpoint x
    _ = (2 : ℝ≥0) ^ p *
          ((∑ x : α, a x ^ p) + (∑ x : α, b x ^ p)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]

#print axioms finitePowerSum_rpow_add_le

end Pphi2Clean
