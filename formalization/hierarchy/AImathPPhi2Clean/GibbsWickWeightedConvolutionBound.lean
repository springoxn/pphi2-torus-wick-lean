import AImathPPhi2Clean.GibbsWickWeightedHolder
import AImathPPhi2Clean.GibbsWickYoungIteration

open scoped NNReal

namespace Pphi2Clean

/-- Pair a finite-group convolution power with a nonnegative weight by
Holder's inequality after iterated Young. The exponent on the input mass is
linear in the number of kernel factors and carries no cutoff-error recurrence.
-/
theorem finiteGroupConvolutionPower_weighted_holder
    {G : Type*} [AddCommGroup G] [Fintype G]
    (f w : G → ℝ≥0) (u q : ℝ) (p : ℕ → ℝ) (n : ℕ)
    (hu : 1 < u) (hp0 : p 0 = u)
    (hstep : ∀ k, k < n →
      1 < p k ∧ p k < p (k + 1) ∧ u < p (k + 1) ∧
        (p k)⁻¹ + u⁻¹ = 1 + (p (k + 1))⁻¹)
    (hq : 1 < q) (hholder : (p n)⁻¹ + q⁻¹ = 1) :
    (∑ x : G, finiteGroupConvolutionPower f n x * w x) ≤
      (∑ x : G, f x ^ u) ^ (((n + 1 : ℕ) : ℝ) / u) *
        (∑ x : G, w x ^ q) ^ (1 / q) := by
  have hu0 : 0 < u := lt_trans zero_lt_one hu
  have hpN : 0 < p n := by
    cases n with
    | zero => rw [hp0]; exact hu0
    | succ k =>
        have hk : k < k + 1 := by omega
        exact (lt_trans zero_lt_one (hstep k hk).1).trans (hstep k hk).2.1
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have hrel : (p n)⁻¹ + q⁻¹ = 1⁻¹ := by simpa using hholder
  have hholderBound := finiteGroupWeightedHolder_nonneg
    (fun x : G => finiteGroupConvolutionPower f n x) w
    (by
      cases n with
      | zero => simpa [hp0] using hu
      | succ k =>
          have hk : k < k + 1 := by omega
          exact (lt_trans (hstep k hk).1 (hstep k hk).2.1))
    (lt_trans zero_lt_one hq) hrel
  have hYoung := finiteGroupYoung_power_iterate f u hu p hp0 n hstep
  have hYoungRoot :
      (∑ x : G, (finiteGroupConvolutionPower f n x) ^ (p n)) ^ (1 / p n) ≤
        (∑ x : G, f x ^ u) ^ (((n + 1 : ℕ) : ℝ) / u) := by
    calc
      _ ≤ ((∑ x : G, f x ^ u) ^ (((n + 1 : ℕ) : ℝ) * p n / u)) ^ (1 / p n) :=
        NNReal.rpow_le_rpow hYoung (by positivity)
      _ = (∑ x : G, f x ^ u) ^ (((n + 1 : ℕ) : ℝ) / u) := by
        rw [← NNReal.rpow_mul]
        congr 1
        field_simp [ne_of_gt hpN, ne_of_gt hu0] <;> ring
  calc
    _ ≤ (∑ x : G, (finiteGroupConvolutionPower f n x) ^ (p n)) ^ (1 / p n) *
        (∑ x : G, w x ^ q) ^ (1 / q) := hholderBound
    _ ≤ (∑ x : G, f x ^ u) ^ (((n + 1 : ℕ) : ℝ) / u) *
        (∑ x : G, w x ^ q) ^ (1 / q) :=
          mul_le_mul' hYoungRoot le_rfl

#print axioms finiteGroupConvolutionPower_weighted_holder

end Pphi2Clean
