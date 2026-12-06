import AImathPPhi2Clean.GibbsWickYoungCutoffQuantitativeStep

noncomputable section
open scoped NNReal

namespace Pphi2Clean

/-- Explicit finite recursion for powered full-minus-coarse convolution errors. -/
def finiteGroupCutoffErrorBound (S T : ℝ≥0) (u : ℝ) (p : ℕ → ℝ) : ℕ → ℝ≥0
  | 0 => T
  | n + 1 =>
      (2 : ℝ≥0) ^ (p (n + 1)) *
        (finiteGroupCutoffErrorBound S T u p n ^ (p (n + 1) / p n) *
            S ^ (p (n + 1) / u) +
          (S ^ (((n + 1 : ℕ) : ℝ) * p n / u)) ^
              (p (n + 1) / p n) *
            T ^ (p (n + 1) / u))

theorem finiteGroupYoung_cutoff_error_iterated_bound
    {G : Type*} [AddCommGroup G] [Fintype G]
    (f c : G → ℝ≥0) (hcf : ∀ x, c x ≤ f x)
    (u : ℝ) (hu : 1 < u) (p : ℕ → ℝ) (hp0 : p 0 = u)
    (n : ℕ) (hstep : ∀ k, k < n →
      1 < p k ∧ p k < p (k + 1) ∧ u < p (k + 1) ∧
        (p k)⁻¹ + u⁻¹ = 1 + (p (k + 1))⁻¹) :
    (∑ x : G,
      (finiteGroupConvolutionPower f n x -
        finiteGroupConvolutionPower c n x) ^ (p n)) ≤
      finiteGroupCutoffErrorBound
        (∑ x : G, f x ^ u)
        (∑ x : G, (f x - c x) ^ u) u p n := by
  revert hstep
  induction n with
  | zero =>
      intro hstep
      change (∑ x : G, (f x - c x) ^ (p 0)) ≤
        ∑ x : G, (f x - c x) ^ u
      rw [hp0]
  | succ n ih =>
      intro hstep
      have hstep' : ∀ k, k < n + 1 →
          1 < p k ∧ p k < p (k + 1) ∧ u < p (k + 1) ∧
            (p k)⁻¹ + u⁻¹ = 1 + (p (k + 1))⁻¹ := by
        intro k hk
        exact hstep k hk
      have ih' := ih (fun k hk => hstep k (by omega))
      have hquant := finiteGroupYoung_cutoff_error_quantitative_step
        f c hcf n u hu p hp0 hstep'
        (finiteGroupCutoffErrorBound
          (∑ x : G, f x ^ u)
          (∑ x : G, (f x - c x) ^ u) u p n) ih'
      simpa only [finiteGroupCutoffErrorBound] using hquant

#print axioms finiteGroupYoung_cutoff_error_iterated_bound

end Pphi2Clean
