import AImathPPhi2Clean.GibbsWickYoungCutoffRecurrence
import AImathPPhi2Clean.GibbsWickYoungPropagatedError

open scoped NNReal

namespace Pphi2Clean

theorem finiteGroupYoung_cutoff_error_quantitative_step
    {G : Type*} [AddCommGroup G] [Fintype G]
    (f c : G → ℝ≥0) (hcf : ∀ x, c x ≤ f x) (n : ℕ)
    (u : ℝ) (hu : 1 < u) (p : ℕ → ℝ) (hp0 : p 0 = u)
    (hstep : ∀ k, k < n + 1 →
      1 < p k ∧ p k < p (k + 1) ∧ u < p (k + 1) ∧
        (p k)⁻¹ + u⁻¹ = 1 + (p (k + 1))⁻¹)
    (D : ℝ≥0)
    (hD : (∑ x : G,
      (finiteGroupConvolutionPower f n x -
        finiteGroupConvolutionPower c n x) ^ (p n)) ≤ D) :
    (∑ x : G,
      (finiteGroupConvolutionPower f (n + 1) x -
        finiteGroupConvolutionPower c (n + 1) x) ^ (p (n + 1))) ≤
      (2 : ℝ≥0) ^ (p (n + 1)) *
        (D ^ (p (n + 1) / p n) *
            (∑ x : G, f x ^ u) ^ (p (n + 1) / u) +
          ((∑ x : G, f x ^ u) ^ (((n + 1 : ℕ) : ℝ) * p n / u)) ^
              (p (n + 1) / p n) *
            (∑ x : G, (f x - c x) ^ u) ^ (p (n + 1) / u)) := by
  have hs := hstep n (Nat.lt_succ_self n)
  have hOld : (∑ x : G,
      (finiteGroupConvolution
        (fun y => finiteGroupConvolutionPower f n y -
          finiteGroupConvolutionPower c n y) f x) ^ (p (n + 1))) ≤
      D ^ (p (n + 1) / p n) *
        (∑ x : G, f x ^ u) ^ (p (n + 1) / u) := by
    have hYoung := finiteGroupYoung_propagated_error_bound
      (fun y => finiteGroupConvolutionPower f n y -
        finiteGroupConvolutionPower c n y) f
      hs.1 hu (by linarith [hs.1, hs.2.1]) hs.2.1 hs.2.2.1 hs.2.2.2
    have hexp : 0 ≤ p (n + 1) / p n := by
      have hpnext : 0 < p (n + 1) := by linarith [hs.1, hs.2.1]
      have hpn : 0 < p n := by linarith [hs.1]
      exact le_of_lt (div_pos hpnext hpn)
    have hDpow := NNReal.rpow_le_rpow hD hexp
    exact hYoung.trans (mul_le_mul_of_nonneg_right hDpow (by positivity))
  have hNew : (∑ x : G,
      (finiteGroupConvolution (finiteGroupConvolutionPower c n)
        (fun y => f y - c y) x) ^ (p (n + 1))) ≤
      ((∑ x : G, f x ^ u) ^ (((n + 1 : ℕ) : ℝ) * p n / u)) ^
          (p (n + 1) / p n) *
        (∑ x : G, (f x - c x) ^ u) ^ (p (n + 1) / u) :=
    finiteGroupYoung_coarse_new_tail_iterated_bound f c hcf u hu p hp0 n hstep
  exact finiteGroupConvolutionPower_cutoff_difference_step_bound
    f c hcf n (p (n + 1)) (by linarith [hs.1, hs.2.1])
    (D ^ (p (n + 1) / p n) *
        (∑ x : G, f x ^ u) ^ (p (n + 1) / u))
    (((∑ x : G, f x ^ u) ^ (((n + 1 : ℕ) : ℝ) * p n / u)) ^
        (p (n + 1) / p n) *
      (∑ x : G, (f x - c x) ^ u) ^ (p (n + 1) / u)) hOld hNew

#print axioms finiteGroupYoung_cutoff_error_quantitative_step

end Pphi2Clean
