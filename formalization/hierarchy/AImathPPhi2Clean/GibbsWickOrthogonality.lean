import AImathPPhi2Clean.GibbsWickL2Span
import AImathPPhi2Clean.GibbsPolynomialExpectation
import AImathPPhi2Clean.GibbsPolynomialStein
import Mathlib.MeasureTheory.Function.L2Space

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Polynomial
open scoped BigOperators InnerProductSpace

namespace Pphi2Clean

theorem gaussianReal_one_wick_pairing (n m : ℕ) :
    (∫ x, wickMonomial n 1 x * wickMonomial m 1 x ∂gaussianReal 0 1) =
      if n = m then (n.factorial : ℝ) else 0 := by
  have hi (p q : ℝ[X]) :
      Integrable (fun x : ℝ => p.eval x * q.eval x) (gaussianReal 0 1) :=
    Continuum.gibbs_gaussian_polynomial_pair_integrable
      IsGaussian.hasGaussianLaw_id IsGaussian.hasGaussianLaw_id p q
  have hx (p q : ℝ[X]) :
      (∫ x, x * p.eval x * q.eval x ∂gaussianReal 0 1) =
        1 * (∫ x, p.derivative.eval x * q.eval x ∂gaussianReal 0 1) +
        1 * (∫ x, p.eval x * q.derivative.eval x ∂gaussianReal 0 1) := by
    simpa only [derivative_mul, eval_mul, eval_add,
      integral_add (hi p.derivative q) (hi p q.derivative), one_mul, mul_assoc] using
      Continuum.gaussianReal_one_polynomial_stein (p * q)
  have h := (Continuum.gibbsPairMoments_of_integral_stein
    (X := fun x : ℝ => x) (Y := fun x : ℝ => x) 1 1 1 hi hx
    (fun q => by simpa using Continuum.gaussianReal_one_polynomial_stein q)).wick n m
  simpa using h

/-- Exact tensor Wick pairing under the actual product standard Gaussian. -/
theorem wickMultiEval_pairing {d : ℕ} (α β : Fin d → ℕ) :
    (∫ x, wickMultiEval α x * wickMultiEval β x
      ∂LatticeGaussian.productGaussian d 1) =
      if α = β then ∏ i, ((α i).factorial : ℝ) else 0 := by
  classical
  have h := integral_fintype_prod_eq_prod
    (μ := fun _ : Fin d => gaussianReal 0 1)
    (fun i x => wickMonomial (α i) 1 x * wickMonomial (β i) 1 x)
  simp_rw [gaussianReal_one_wick_pairing] at h
  simp only [wickMultiEval, LatticeGaussian.productGaussian, ← Finset.prod_mul_distrib]
  rw [h]
  by_cases he : α = β
  · subst β
    simp
  · rw [ite_eq_right he]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp he
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

theorem wickMultiEval_sq_integral {d : ℕ} (α : Fin d → ℕ) :
    (∫ x, wickMultiEval α x ^ 2 ∂LatticeGaussian.productGaussian d 1) =
      ∏ i, ((α i).factorial : ℝ) := by
  simpa [pow_two] using wickMultiEval_pairing α α

/-- Pairing of the actual equivalence classes in Gaussian L2. -/
theorem wickL2MultiEval_inner {d : ℕ} (α β : Fin d → ℕ) :
    ⟪wickL2MultiEval α, wickL2MultiEval β⟫_ℝ =
      if α = β then ∏ i, ((α i).factorial : ℝ) else 0 := by
  rw [L2.inner_def, ← wickMultiEval_pairing α β]
  apply integral_congr_ae
  filter_upwards [(wickMultiEval_memLp α).coeFn_toLp,
    (wickMultiEval_memLp β).coeFn_toLp] with x hα hβ
  rw [Real.inner_apply]
  rw [show wickL2MultiEval α x = wickMultiEval α x from hα,
    show wickL2MultiEval β x = wickMultiEval β x from hβ]

theorem wickL2MultiEval_norm_sq {d : ℕ} (α : Fin d → ℕ) :
    ‖wickL2MultiEval α‖ ^ 2 = ∏ i, ((α i).factorial : ℝ) := by
  simpa using (wickL2MultiEval_inner α α)

theorem wickL2MultiEval_inner_eq_zero_of_degree_ne {d : ℕ}
    (α β : Fin d → ℕ) (h : (∑ i, α i) ≠ ∑ i, β i) :
    ⟪wickL2MultiEval α, wickL2MultiEval β⟫_ℝ = 0 := by
  rw [wickL2MultiEval_inner, ite_eq_right]
  exact fun he => h (congrArg (fun γ : Fin d → ℕ => ∑ i, γ i) he)

/-- Parseval identity for every finite Wick expansion, with exact factorial weights. -/
theorem wickL2MultiEval_sum_norm_sq {d : ℕ} (s : Finset (Fin d → ℕ))
    (c : (Fin d → ℕ) → ℝ) :
    ‖∑ α ∈ s, c α • wickL2MultiEval α‖ ^ 2 =
      ∑ α ∈ s, c α ^ 2 * ∏ i, ((α i).factorial : ℝ) := by
  classical
  rw [← real_inner_self_eq_norm_sq]
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    wickL2MultiEval_inner]
  apply Finset.sum_congr rfl
  intro α hα
  simp [mul_ite, hα, pow_two, mul_assoc]

#print axioms gaussianReal_one_wick_pairing
#print axioms wickMultiEval_pairing
#print axioms wickMultiEval_sq_integral
#print axioms wickL2MultiEval_inner
#print axioms wickL2MultiEval_norm_sq
#print axioms wickL2MultiEval_inner_eq_zero_of_degree_ne
#print axioms wickL2MultiEval_sum_norm_sq
end Pphi2Clean
