import AImathPPhi2Clean.GibbsLinearStein
import AImathPPhi2Clean.GibbsPolynomialExpectation

open MeasureTheory ProbabilityTheory Polynomial

namespace Pphi2Clean.Continuum

private theorem polynomial_pair_memLp {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A B : Ω → ℝ}
    (ha : HasGaussianLaw A μ) (hb : HasGaussianLaw B μ) (p q : ℝ[X]) :
    MemLp (fun z ↦ p.eval (A z) * q.eval (B z)) 2 μ := by
  have h := gibbs_gaussian_polynomial_pair_integrable ha hb (p ^ 2) (q ^ 2)
  have hp := gibbs_gaussian_polynomial_memLp ha p
  have hq := gibbs_gaussian_polynomial_memLp hb q
  apply (memLp_two_iff_integrable_sq (hp.aestronglyMeasurable.mul hq.aestronglyMeasurable)).2
  apply h.congr
  exact Filter.Eventually.of_forall fun z ↦ by simp [eval_pow, mul_pow]

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

theorem finiteCovarianceGaussianMeasure_polynomial_stein {ι : Type*} [Fintype ι]
    (T : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι) (f g : ι → ℝ) (p q : ℝ[X]) :
    let μ := finiteCovarianceGaussianMeasure T
    (∫ ω, ω f * p.eval (ω f) * q.eval (ω g) ∂μ) =
      ⟪T f, T f⟫ * (∫ ω, p.derivative.eval (ω f) * q.eval (ω g) ∂μ) +
      ⟪T f, T g⟫ * (∫ ω, p.eval (ω f) * q.derivative.eval (ω g) ∂μ) := by
  dsimp only
  have he (v : ι → ℝ) : Measurable (fun ω : WeakDual ℝ (ι → ℝ) ↦ ω v) :=
    (measurable_pi_apply v).comp (comap_measurable _)
  unfold finiteCovarianceGaussianMeasure
  simp only [integral_map (covarianceConfiguration_measurable T).aemeasurable
    (f := fun ω ↦ ω f * p.eval (ω f) * q.eval (ω g))
    (((he f).mul (p.continuous.measurable.comp (he f))).mul
      (q.continuous.measurable.comp (he g))).aestronglyMeasurable,
    integral_map (covarianceConfiguration_measurable T).aemeasurable
    (f := fun ω ↦ p.derivative.eval (ω f) * q.eval (ω g))
    ((p.derivative.continuous.measurable.comp (he f)).mul
      (q.continuous.measurable.comp (he g))).aestronglyMeasurable,
    integral_map (covarianceConfiguration_measurable T).aemeasurable
    (f := fun ω ↦ p.eval (ω f) * q.derivative.eval (ω g)) ((p.continuous.measurable.comp (he f)).mul
      (q.derivative.continuous.measurable.comp (he g))).aestronglyMeasurable]
  have ha := covarianceConfiguration_hasGaussianLaw T f
  have hb := covarianceConfiguration_hasGaussianLaw T g
  let a : Fin (Fintype.card ι) → ℝ := fun k ↦ (T f) ((Fintype.equivFin ι).symm k)
  let b : Fin (Fintype.card ι) → ℝ := fun k ↦ (T g) ((Fintype.equivFin ι).symm k)
  have hc (i : Fin (Fintype.card ι)) : MemLp (fun z : Fin (Fintype.card ι) → ℝ ↦ z i) 2
      (LatticeGaussian.productGaussian (Fintype.card ι) 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin (Fintype.card ι) ↦ gaussianReal 0 1) i)
  have hI (u v : ι → ℝ) : ⟪T u, T v⟫ =
      ∑ i : Fin (Fintype.card ι), (T u) ((Fintype.equivFin ι).symm i) *
        (T v) ((Fintype.equivFin ι).symm i) := by
    rw [PiLp.inner_apply, ← (Fintype.equivFin ι).symm.sum_comp]
    simp [mul_comm]
  rw [hI, hI]
  simp only [covarianceConfiguration_apply, mul_assoc]
  change HasGaussianLaw (fun z : Fin (Fintype.card ι) → ℝ ↦ ∑ i, z i * a i) _ at ha
  change HasGaussianLaw (fun z : Fin (Fintype.card ι) → ℝ ↦ ∑ i, z i * b i) _ at hb
  change (∫ z : Fin (Fintype.card ι) → ℝ,
    (∑ i, z i * a i) * (p.eval (∑ i, z i * a i) * q.eval (∑ i, z i * b i))
    ∂LatticeGaussian.productGaussian (Fintype.card ι) 1) =
    (∑ i, a i * a i) * (∫ z : Fin (Fintype.card ι) → ℝ,
      p.derivative.eval (∑ i, z i * a i) * q.eval (∑ i, z i * b i)
      ∂LatticeGaussian.productGaussian (Fintype.card ι) 1) +
    (∑ i, a i * b i) * (∫ z : Fin (Fintype.card ι) → ℝ,
      p.eval (∑ i, z i * a i) * q.derivative.eval (∑ i, z i * b i)
      ∂LatticeGaussian.productGaussian (Fintype.card ι) 1)
  clear_value a b
  generalize hn : Fintype.card ι = k at a b ha hb hc ⊢
  cases k with
  | zero => simp
  | succ n =>
    exact productGaussian_linear_polynomial_stein a b p q
      (fun i ↦ (hc i).integrable_mul (polynomial_pair_memLp ha hb p q))
      (gibbs_gaussian_polynomial_pair_integrable ha hb p.derivative q)
      (gibbs_gaussian_polynomial_pair_integrable ha hb p q.derivative)

#print axioms finiteCovarianceGaussianMeasure_polynomial_stein

/-- Mixed Wick moment for two observations of a finite covariance Gaussian. -/
theorem finiteCovarianceGaussianMeasure_wick_pairing {ι : Type*} [Fintype ι]
    (T : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι) (f g : ι → ℝ) (i j : ℕ) :
    (∫ ω, wickMonomial i ⟪T f, T f⟫ (ω f) * wickMonomial j ⟪T g, T g⟫ (ω g)
      ∂finiteCovarianceGaussianMeasure T) =
      if i = j then (i.factorial : ℝ) * ⟪T f, T g⟫ ^ i else 0 := by
  refine (finiteCovarianceGaussianMeasure_pairMoments_of_stein T f g
    ⟪T f, T f⟫ ⟪T g, T g⟫ ⟪T f, T g⟫
    (finiteCovarianceGaussianMeasure_polynomial_stein T f g) ?_).wick i j
  intro q
  simpa only [derivative_one, eval_zero, eval_one, mul_one, mul_zero, integral_zero, add_zero] using
    finiteCovarianceGaussianMeasure_polynomial_stein T g g q 1

#print axioms finiteCovarianceGaussianMeasure_wick_pairing
end Pphi2Clean.Continuum
