import AImathPPhi2Clean.GibbsGaussianPolynomial

open MeasureTheory Polynomial

namespace Pphi2Clean.Continuum

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → ℝ}

/-- Polynomial expectation as a bilinear form, without an independence assumption. -/
noncomputable def gibbsPolynomialExpectation
    (hi : ∀ p q : ℝ[X], Integrable (fun ω ↦ p.eval (X ω) * q.eval (Y ω)) μ) :
    ℝ[X] →ₗ[ℝ] ℝ[X] →ₗ[ℝ] ℝ where
  toFun p :=
    { toFun := fun q ↦ ∫ ω, p.eval (X ω) * q.eval (Y ω) ∂μ
      map_add' := fun q r ↦ by
        simpa only [eval_add, mul_add] using integral_add (hi p q) (hi p r)
      map_smul' := fun c q ↦ by
        simp only [eval_smul, smul_eq_mul, RingHom.id_apply]
        simp_rw [mul_left_comm (p.eval _) c]
        exact integral_const_mul _ _ }
  map_add' p r := by
    apply LinearMap.ext; intro q
    change (∫ ω, (p+r).eval (X ω) * q.eval (Y ω) ∂μ) =
      (∫ ω, p.eval (X ω) * q.eval (Y ω) ∂μ) + (∫ ω, r.eval (X ω) * q.eval (Y ω) ∂μ)
    simpa only [eval_add, add_mul] using integral_add (hi p q) (hi r q)
  map_smul' c p := by
    apply LinearMap.ext; intro q
    change (∫ ω, (c • p).eval (X ω) * q.eval (Y ω) ∂μ) =
      c * (∫ ω, p.eval (X ω) * q.eval (Y ω) ∂μ)
    simp only [eval_smul, smul_eq_mul]
    simp_rw [mul_assoc]
    exact integral_const_mul c (fun ω ↦ p.eval (X ω) * q.eval (Y ω))

noncomputable def gibbsPairMoments_of_integral_stein [IsProbabilityMeasure μ] (a b k : ℝ)
    (hi : ∀ p q : ℝ[X], Integrable (fun ω ↦ p.eval (X ω) * q.eval (Y ω)) μ)
    (hx : ∀ p q : ℝ[X], (∫ ω, X ω * p.eval (X ω) * q.eval (Y ω) ∂μ) =
      a * (∫ ω, (derivative p).eval (X ω) * q.eval (Y ω) ∂μ) +
      k * (∫ ω, p.eval (X ω) * (derivative q).eval (Y ω) ∂μ))
    (hy : ∀ q : ℝ[X], (∫ ω, Y ω * q.eval (Y ω) ∂μ) =
      b * (∫ ω, (derivative q).eval (Y ω) ∂μ)) :
    UpstreamLattice.GibbsPairMoments μ X Y a b k where
  form := gibbsPolynomialExpectation hi
  integrable := hi
  integral_eq _ _ := rfl
  normalized := by change (∫ ω, (1 : ℝ[X]).eval (X ω) * (1 : ℝ[X]).eval (Y ω) ∂μ) = 1; simp
  left p q := by simpa [gibbsPolynomialExpectation] using hx p q
  right q := by simpa [gibbsPolynomialExpectation] using hy q

/-- For the sampled finite lattice Gaussian, only the Stein identities remain. -/
noncomputable def finiteCovarianceGaussianMeasure_pairMoments_of_stein
    {ι : Type*} [Fintype ι] (T : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι)
    (f g : ι → ℝ) (a b k : ℝ)
    (hx : ∀ p q : ℝ[X], (∫ ω, ω f * p.eval (ω f) * q.eval (ω g)
        ∂finiteCovarianceGaussianMeasure T) =
      a * (∫ ω, (derivative p).eval (ω f) * q.eval (ω g) ∂finiteCovarianceGaussianMeasure T) +
      k * (∫ ω, p.eval (ω f) * (derivative q).eval (ω g) ∂finiteCovarianceGaussianMeasure T))
    (hy : ∀ q : ℝ[X], (∫ ω, ω g * q.eval (ω g) ∂finiteCovarianceGaussianMeasure T) =
      b * (∫ ω, (derivative q).eval (ω g) ∂finiteCovarianceGaussianMeasure T)) :
    UpstreamLattice.GibbsPairMoments (finiteCovarianceGaussianMeasure T)
      (fun ω ↦ ω f) (fun ω ↦ ω g) a b k :=
  gibbsPairMoments_of_integral_stein a b k
    (finiteCovarianceGaussianMeasure_polynomial_pair_integrable T f g) hx hy

#print axioms finiteCovarianceGaussianMeasure_pairMoments_of_stein

end Pphi2Clean.Continuum
