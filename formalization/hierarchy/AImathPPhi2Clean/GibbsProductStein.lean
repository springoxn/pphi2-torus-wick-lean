import AImathPPhi2Clean.GibbsPolynomialStein

open MeasureTheory ProbabilityTheory Polynomial

namespace Pphi2Clean.Continuum

/-- Gaussian integration by parts in one coordinate of a finite product.
The other coordinates are held fixed in the slice polynomial. -/
theorem productGaussian_coordinate_stein {n : ℕ} (i : Fin (n+1))
    (F D : (Fin (n+1) → ℝ) → ℝ) (p : (Fin n → ℝ) → ℝ[X])
    (hF : ∀ x z, F (i.insertNth x z) = (p z).eval x)
    (hD : ∀ x z, D (i.insertNth x z) = (p z).derivative.eval x)
    (hiF : Integrable (fun z ↦ z i * F z) (LatticeGaussian.productGaussian (n+1) 1))
    (hiD : Integrable D (LatticeGaussian.productGaussian (n+1) 1)) :
    (∫ z, z i * F z ∂LatticeGaussian.productGaussian (n+1) 1) =
    ∫ z, D z ∂LatticeGaussian.productGaussian (n+1) 1 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ ℝ) i
  have hp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) ↦ gaussianReal 0 1) i).symm
  let A := fun z : Fin (n+1) → ℝ ↦ z i * F z
  change (∫ z, A z ∂LatticeGaussian.productGaussian (n+1) 1) = _
  have hAp := hp.integrable_comp_of_integrable hiF
  have hDp := hp.integrable_comp_of_integrable hiD
  unfold LatticeGaussian.productGaussian
  rw [← hp.integral_comp' A, ← hp.integral_comp' D]
  simp only [Function.comp_def] at hAp hDp; rw [integral_prod_symm _ hAp, integral_prod_symm _ hDp]
  congr 1
  funext z
  change (∫ x : ℝ, (i.insertNth (α := fun _ ↦ ℝ) x z) i * F (i.insertNth x z) ∂gaussianReal 0 1) =
    ∫ x, D (i.insertNth x z) ∂gaussianReal 0 1
  simpa only [Fin.insertNth_apply_same, hF, hD] using
    gaussianReal_one_polynomial_stein (p z)

#print axioms productGaussian_coordinate_stein

end Pphi2Clean.Continuum
