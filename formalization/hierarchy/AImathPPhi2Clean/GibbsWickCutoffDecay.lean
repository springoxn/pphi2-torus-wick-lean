import AImathPPhi2Clean.GibbsWickYoungCutoffIteration

open scoped NNReal

namespace Pphi2Clean

/-- Uniform coefficient for the exact power propagation of the cutoff tail. -/
noncomputable def finiteGroupCutoffErrorCoefficient (M : ℝ≥0) (u : ℝ) (p : ℕ → ℝ) : ℕ → ℝ≥0
  | 0 => 1
  | n + 1 =>
      (2 : ℝ≥0) ^ (p (n + 1)) *
        (finiteGroupCutoffErrorCoefficient M u p n ^ (p (n + 1) / p n) *
            M ^ (p (n + 1) / u) +
          M ^ (((n + 1 : ℕ) : ℝ) * p (n + 1) / u))

/-- The two terms in the iterated Young recurrence have the same power of the
omitted-tail sum for the canonical exponent sequence. -/
theorem finiteGroupCutoffErrorBound_power_rate
    (S T M : ℝ≥0) (hSM : S ≤ M)
    (u : ℝ) (hu : 1 < u) (p : ℕ → ℝ) (hp0 : p 0 = u)
    (n : ℕ) (hstep : ∀ k, k < n →
      1 < p k ∧ p k < p (k + 1) ∧ u < p (k + 1) ∧
        (p k)⁻¹ + u⁻¹ = 1 + (p (k + 1))⁻¹) :
    finiteGroupCutoffErrorBound S T u p n ≤
      finiteGroupCutoffErrorCoefficient M u p n * T ^ (p n / u) := by
  have hu0 : 0 < u := by linarith
  revert hstep
  induction n with
  | zero =>
      intro hstep
      simp only [finiteGroupCutoffErrorBound, finiteGroupCutoffErrorCoefficient]
      rw [hp0, div_self hu0.ne', NNReal.rpow_one, one_mul]
  | succ n ih =>
      intro hstep
      have ih' := ih (fun k hk => hstep k (by omega))
      have hs := hstep n (by omega)
      have hpN : 0 < p n := by linarith [hs.1]
      have hpNext : 0 < p (n + 1) := by linarith [hs.1, hs.2.1]
      have ha : 0 ≤ p (n + 1) / p n := le_of_lt (div_pos hpNext hpN)
      have hb : 0 ≤ p (n + 1) / u := le_of_lt (div_pos hpNext hu0)
      have he : 0 ≤ (((n + 1 : ℕ) : ℝ) * p n / u) := by positivity
      have htailExp : (p n / u) * (p (n + 1) / p n) = p (n + 1) / u := by
        field_simp [hpN.ne', hu0.ne']
      have htailExp2 :
          (((n + 1 : ℕ) : ℝ) * p n / u) * (p (n + 1) / p n) =
            ((n + 1 : ℕ) : ℝ) * p (n + 1) / u := by
        field_simp [hpN.ne', hu0.ne']
      have hDpow := NNReal.rpow_le_rpow ih' ha
      rw [NNReal.mul_rpow, ← NNReal.rpow_mul] at hDpow
      rw [htailExp] at hDpow
      have hSpow : S ^ (p (n + 1) / u) ≤ M ^ (p (n + 1) / u) :=
        NNReal.rpow_le_rpow hSM hb
      have hSiter :
          (S ^ (((n + 1 : ℕ) : ℝ) * p n / u)) ^ (p (n + 1) / p n) ≤
            M ^ (((n + 1 : ℕ) : ℝ) * p (n + 1) / u) := by
        calc
          _ ≤ (M ^ (((n + 1 : ℕ) : ℝ) * p n / u)) ^ (p (n + 1) / p n) :=
            NNReal.rpow_le_rpow
              (NNReal.rpow_le_rpow hSM he) ha
          _ = _ := by
            rw [← NNReal.rpow_mul]
            congr 1
      have hterms :
          finiteGroupCutoffErrorBound S T u p (n + 1) ≤
            (2 : ℝ≥0) ^ (p (n + 1)) *
              ((finiteGroupCutoffErrorCoefficient M u p n ^
                  (p (n + 1) / p n) * M ^ (p (n + 1) / u) +
                M ^ (((n + 1 : ℕ) : ℝ) * p (n + 1) / u)) *
                T ^ (p (n + 1) / u)) := by
        simp only [finiteGroupCutoffErrorBound]
        calc
          _ ≤ (2 : ℝ≥0) ^ (p (n + 1)) *
                ((finiteGroupCutoffErrorCoefficient M u p n ^
                    (p (n + 1) / p n) * T ^ (p (n + 1) / u)) *
                    M ^ (p (n + 1) / u) +
                  M ^ (((n + 1 : ℕ) : ℝ) * p (n + 1) / u) *
                    T ^ (p (n + 1) / u)) := by
            gcongr
          _ = _ := by ring
      calc
        _ ≤ (2 : ℝ≥0) ^ (p (n + 1)) *
              ((finiteGroupCutoffErrorCoefficient M u p n ^
                  (p (n + 1) / p n) * M ^ (p (n + 1) / u) +
                M ^ (((n + 1 : ℕ) : ℝ) * p (n + 1) / u)) *
                T ^ (p (n + 1) / u)) := hterms
        _ = finiteGroupCutoffErrorCoefficient M u p (n + 1) *
              T ^ (p (n + 1) / u) := by
          simp only [finiteGroupCutoffErrorCoefficient]
          ring

#print axioms finiteGroupCutoffErrorBound_power_rate

end Pphi2Clean
