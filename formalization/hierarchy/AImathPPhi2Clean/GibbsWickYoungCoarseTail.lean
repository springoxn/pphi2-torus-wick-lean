import AImathPPhi2Clean.GibbsWickYoungMonotone
import AImathPPhi2Clean.GibbsWickYoungTail

open scoped NNReal

namespace Pphi2Clean

theorem finiteGroupYoung_coarse_new_tail_bound
    {G : Type*} [AddCommGroup G] [Fintype G]
    (f c : G → ℝ≥0) (hcf : ∀ x, c x ≤ f x)
    (u : ℝ) (hu : 1 < u) (p : ℕ → ℝ) (_hp0 : p 0 = u) (n : ℕ)
    (hstep : ∀ k, k < n + 1 →
      1 < p k ∧ p k < p (k + 1) ∧ u < p (k + 1) ∧
        (p k)⁻¹ + u⁻¹ = 1 + (p (k + 1))⁻¹) :
    (∑ x : G,
      (finiteGroupConvolution (finiteGroupConvolutionPower c n)
        (fun x => f x - c x) x) ^ (p (n + 1))) ≤
      (∑ x : G, (finiteGroupConvolutionPower f n x) ^ (p n)) ^
          (p (n + 1) / p n) *
        (∑ x : G, (f x - c x) ^ u) ^ (p (n + 1) / u) := by
  have hpower := finiteGroupConvolutionPower_mono c f hcf n
  have hpoint (x : G) :
      finiteGroupConvolution (finiteGroupConvolutionPower c n)
          (fun x => f x - c x) x ≤
        finiteGroupConvolution (finiteGroupConvolutionPower f n)
          (fun x => f x - c x) x :=
    finiteGroupConvolution_mono_left _ _ _ hpower x
  have hsum :
      (∑ x : G,
        (finiteGroupConvolution (finiteGroupConvolutionPower c n)
          (fun x => f x - c x) x) ^ (p (n + 1))) ≤
      ∑ x : G,
        (finiteGroupConvolution (finiteGroupConvolutionPower f n)
          (fun x => f x - c x) x) ^ (p (n + 1)) := by
    apply Finset.sum_le_sum
    intro x hx
    apply NNReal.rpow_le_rpow (hpoint x)
    have hp : 0 < p (n + 1) := by
      have hh := hstep n (Nat.lt_succ_self n)
      linarith [hh.1, hh.2.1]
    exact le_of_lt hp
  have htail := finiteGroupYoung_power_final_tail f (fun x => f x - c x)
    u hu p n
    (hstep n (Nat.lt_succ_self n)).1
    (by
      have hh := hstep n (Nat.lt_succ_self n)
      linarith [hh.1, hh.2.1])
    (hstep n (Nat.lt_succ_self n)).2.1
    (hstep n (Nat.lt_succ_self n)).2.2.1
    (hstep n (Nat.lt_succ_self n)).2.2.2
  exact hsum.trans htail

theorem finiteGroupYoung_coarse_new_tail_iterated_bound
    {G : Type*} [AddCommGroup G] [Fintype G]
    (f c : G → ℝ≥0) (hcf : ∀ x, c x ≤ f x)
    (u : ℝ) (hu : 1 < u) (p : ℕ → ℝ) (hp0 : p 0 = u) (n : ℕ)
    (hstep : ∀ k, k < n + 1 →
      1 < p k ∧ p k < p (k + 1) ∧ u < p (k + 1) ∧
        (p k)⁻¹ + u⁻¹ = 1 + (p (k + 1))⁻¹) :
    (∑ x : G,
      (finiteGroupConvolution (finiteGroupConvolutionPower c n)
        (fun x => f x - c x) x) ^ (p (n + 1))) ≤
      ((∑ x : G, f x ^ u) ^ (((n + 1 : ℕ) : ℝ) * p n / u)) ^
          (p (n + 1) / p n) *
        (∑ x : G, (f x - c x) ^ u) ^ (p (n + 1) / u) := by
  have hbase := finiteGroupYoung_coarse_new_tail_bound f c hcf u hu p hp0 n hstep
  have hiter := finiteGroupYoung_power_iterate f u hu p hp0 n
    (fun k hk => hstep k (Nat.lt_succ_of_lt hk))
  have hp_n : 0 < p n := by
    have hh := hstep n (Nat.lt_succ_self n)
    linarith [hh.1]
  have hp_next : 0 < p (n + 1) := by
    have hh := hstep n (Nat.lt_succ_self n)
    linarith [hh.1, hh.2.1]
  have hexp : 0 ≤ p (n + 1) / p n := le_of_lt (div_pos hp_next hp_n)
  have hmono := NNReal.rpow_le_rpow hiter hexp
  exact hbase.trans (mul_le_mul_of_nonneg_right hmono (by positivity))

#print axioms finiteGroupYoung_coarse_new_tail_bound
#print axioms finiteGroupYoung_coarse_new_tail_iterated_bound

end Pphi2Clean
