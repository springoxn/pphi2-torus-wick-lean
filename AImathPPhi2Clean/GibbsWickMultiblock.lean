import AImathPPhi2Clean.GibbsWickOrthogonality

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Polynomial
open scoped BigOperators

namespace Pphi2Clean

theorem derivative_wick (c : ℝ) (n : ℕ) :
    derivative (Wick.wick c n) = C (n : ℝ) * Wick.wick c (n - 1) := by
  cases n with
  | zero => simp
  | succ n => simpa using derivative_wick_succ c n

/-- Raising one Wick block transfers its derivative entirely to the other factor. -/
theorem wick_stein_of_stein (E : ℝ[X] →ₗ[ℝ] ℝ)
    (hE : ∀ p, E (X * p) = E (derivative p)) (n : ℕ) (p : ℝ[X]) :
    E (Wick.wick 1 (n + 1) * p) = E (Wick.wick 1 n * derivative p) := by
  have h := hE (Wick.wick 1 n * p)
  simp only [derivative_mul, map_add] at h
  rw [wick_raise]
  simp only [map_one, one_mul, sub_mul, map_sub, mul_assoc, h]
  ring

/-- The derivative chooses one of the other blocks, with its exact degree weight. -/
theorem wick_multiblock_of_stein {ι : Type*} [DecidableEq ι]
    (E : ℝ[X] →ₗ[ℝ] ℝ) (hE : ∀ p, E (X * p) = E (derivative p))
    (s : Finset ι) (m : ι → ℕ) (n : ℕ) :
    E (Wick.wick 1 (n + 1) * ∏ i ∈ s, Wick.wick 1 (m i)) =
      ∑ i ∈ s, (m i : ℝ) * E (Wick.wick 1 n * Wick.wick 1 (m i - 1) *
        ∏ b ∈ s.erase i, Wick.wick 1 (m b)) := by
  rw [wick_stein_of_stein E hE, derivative_prod_finset, Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [derivative_wick]
  rw [show Wick.wick 1 n * ((∏ b ∈ s.erase i, Wick.wick 1 (m b)) *
      (C (m i : ℝ) * Wick.wick 1 (m i - 1))) =
      C (m i : ℝ) * (Wick.wick 1 n * Wick.wick 1 (m i - 1) *
        ∏ b ∈ s.erase i, Wick.wick 1 (m b)) by ring]
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

/-- Multiblock recurrence for the actual one-dimensional standard Gaussian. -/
theorem gaussianReal_one_wick_multiblock {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (m : ι → ℕ) (n : ℕ) :
    (∫ x, wickMonomial (n + 1) 1 x * ∏ i ∈ s, wickMonomial (m i) 1 x
      ∂gaussianReal 0 1) =
      ∑ i ∈ s, (m i : ℝ) * (∫ x,
        wickMonomial n 1 x * wickMonomial (m i - 1) 1 x *
          ∏ b ∈ s.erase i, wickMonomial (m b) 1 x ∂gaussianReal 0 1) := by
  have hi (p q : ℝ[X]) :
      Integrable (fun x : ℝ => p.eval x * q.eval x) (gaussianReal 0 1) :=
    Continuum.gibbs_gaussian_polynomial_pair_integrable
      IsGaussian.hasGaussianLaw_id IsGaussian.hasGaussianLaw_id p q
  let E : ℝ[X] →ₗ[ℝ] ℝ := (Continuum.gibbsPolynomialExpectation hi).flip 1
  have hE (p : ℝ[X]) : E (X * p) = E (derivative p) := by
    simpa [E, Continuum.gibbsPolynomialExpectation] using
      Continuum.gaussianReal_one_polynomial_stein p
  simpa [E, Continuum.gibbsPolynomialExpectation, eval_prod,
    eval_wick_eq_wickMonomial] using
    wick_multiblock_of_stein E hE s m n

/-- All finite block moments factor by independent noise coordinates. -/
theorem wickMultiEval_multiblock_factorization {d : ℕ} {ι : Type*}
    (s : Finset ι) (α : ι → Fin d → ℕ) :
    (∫ x, ∏ b ∈ s, wickMultiEval (α b) x
      ∂LatticeGaussian.productGaussian d 1) =
      ∏ r : Fin d, (∫ t, ∏ b ∈ s, wickMonomial (α b r) 1 t
        ∂gaussianReal 0 1) := by
  have h := integral_fintype_prod_eq_prod
    (μ := fun _ : Fin d => gaussianReal 0 1)
    (fun r t => ∏ b ∈ s, wickMonomial (α b r) 1 t)
  calc
    _ = (∫ x, ∏ r : Fin d, ∏ b ∈ s, wickMonomial (α b r) 1 (x r)
        ∂LatticeGaussian.productGaussian d 1) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        simp only [wickMultiEval]
        exact Finset.prod_comm
    _ = _ := h

#print axioms wick_stein_of_stein
#print axioms wick_multiblock_of_stein
#print axioms gaussianReal_one_wick_multiblock
#print axioms wickMultiEval_multiblock_factorization

end Pphi2Clean
