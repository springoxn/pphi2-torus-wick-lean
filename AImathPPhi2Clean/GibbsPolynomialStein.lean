import AImathPPhi2Clean.GibbsGaussianPolynomial
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open MeasureTheory ProbabilityTheory Polynomial
open scoped ENNReal

namespace Pphi2Clean.Continuum

private theorem integrable_stdGaussianPDF_mul (p : ℝ[X]) :
    Integrable (fun x : ℝ ↦ gaussianPDFReal 0 1 x * p.eval x) := by
  have hi := gibbs_gaussian_polynomial_memLp
    (IsGaussian.hasGaussianLaw_id (μ := gaussianReal 0 1)) p
  have hi' := hi.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at hi'
  simpa [gaussianPDF, ENNReal.toReal_ofReal, gaussianPDFReal_nonneg, smul_eq_mul] using hi'

private theorem hasDerivAt_stdGaussianPDF (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
  have h := (((hasDerivAt_id x).pow 2).neg.div_const (2 : ℝ)).exp.const_mul
    (Real.sqrt (2 * Real.pi))⁻¹
  have he : (Real.sqrt (2 * Real.pi))⁻¹ *
      (Real.exp (-(x ^ 2) / 2) * (-(2 * x ^ (2 - 1) * 1) / 2)) =
      -x * gaussianPDFReal 0 1 x := by
    norm_num [gaussianPDFReal, div_eq_mul_inv]
    ring
  rw [← he]
  have hf : gaussianPDFReal 0 1 = fun y : ℝ ↦
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y ^ 2) / 2) := by funext y; simp [gaussianPDFReal]
  rw [hf]; simpa only [Pi.div_apply, Pi.neg_apply, Pi.pow_apply, id_eq, Nat.cast_ofNat] using h

/-- Gaussian integration by parts for arbitrary real polynomials. -/
theorem gaussianReal_one_polynomial_stein (p : ℝ[X]) :
    (∫ x, x * p.eval x ∂gaussianReal 0 1) = ∫ x, p.derivative.eval x ∂gaussianReal 0 1 := by
  have h₁ := integrable_stdGaussianPDF_mul p.derivative
  have h₂ : Integrable (fun x : ℝ ↦ gaussianPDFReal 0 1 x * (x * p.eval x)) := by
    apply (integrable_stdGaussianPDF_mul (Polynomial.X * p)).congr
    exact Filter.Eventually.of_forall fun x ↦ by
      change _ * (Polynomial.X * p).eval x = _; rw [eval_mul, eval_X]
  have hz := integral_eq_zero_of_hasDerivAt_of_integrable
    (f := fun x ↦ gaussianPDFReal 0 1 x * p.eval x)
    (f' := fun x ↦ gaussianPDFReal 0 1 x * p.derivative.eval x -
      gaussianPDFReal 0 1 x * (x * p.eval x))
    (fun x ↦ by
      have h := (hasDerivAt_stdGaussianPDF x).mul (p.hasDerivAt x)
      have he : (-x * gaussianPDFReal 0 1 x) * p.eval x +
          gaussianPDFReal 0 1 x * p.derivative.eval x =
          gaussianPDFReal 0 1 x * p.derivative.eval x -
            gaussianPDFReal 0 1 x * (x * p.eval x) := by ring
      rw [he] at h
      exact h)
    (h₁.sub h₂) (integrable_stdGaussianPDF_mul p)
  rw [integral_sub h₁ h₂] at hz
  simp only [integral_gaussianReal_eq_integral_smul one_ne_zero, smul_eq_mul]
  exact (sub_eq_zero.mp hz).symm

#print axioms gaussianReal_one_polynomial_stein

end Pphi2Clean.Continuum
