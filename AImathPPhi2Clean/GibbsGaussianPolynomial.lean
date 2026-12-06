import AImathPPhi2Clean.PhysicalLatticeGaussianLaw
import AImathPPhi2Clean.GibbsWickEnergyStein

open MeasureTheory ProbabilityTheory Polynomial

namespace Pphi2Clean.Continuum

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem gibbs_gaussian_polynomial_memLp {X : Ω → ℝ} (hX : HasGaussianLaw X μ)
    (p : ℝ[X]) : MemLp (fun ω ↦ p.eval (X ω)) 2 μ := by
  have hmap := hX.isGaussian_map.eq_gaussianReal
  have hXlaw : HasLaw X _ μ := ⟨hX.aemeasurable, hmap⟩
  simp_rw [Polynomial.eval_eq_sum_range]
  apply memLp_finsetSum
  intro n hn
  apply MemLp.const_mul
  apply (memLp_two_iff_integrable_sq (hX.aemeasurable.pow_const n).aestronglyMeasurable).2
  have hm := ((hXlaw.memLp (memLp_id_gaussianReal' (↑(n * 2 : ℕ)) (ENNReal.natCast_ne_top _))) :
    MemLp X (↑(n * 2 : ℕ)) μ).integrable_norm_pow'
  have he (ω : Ω) : ‖X ω‖ ^ (n * 2) = (X ω ^ n) ^ 2 := by
    rw [pow_mul, Real.norm_eq_abs, ← abs_pow, sq_abs]
  exact hm.congr (Filter.Eventually.of_forall he)

theorem gibbs_gaussian_polynomial_pair_integrable {X Y : Ω → ℝ}
    (hX : HasGaussianLaw X μ) (hY : HasGaussianLaw Y μ) (p q : ℝ[X]) :
    Integrable (fun ω ↦ p.eval (X ω) * q.eval (Y ω)) μ :=
  (gibbs_gaussian_polynomial_memLp hX p).integrable_mul
    (gibbs_gaussian_polynomial_memLp hY q)

theorem finiteCovarianceGaussianMeasure_polynomial_pair_integrable
    {ι : Type*} [Fintype ι] (T : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι)
    (f g : ι → ℝ) (p q : ℝ[X]) :
    Integrable (fun ω : WeakDual ℝ (ι → ℝ) ↦ p.eval (ω f) * q.eval (ω g))
      (finiteCovarianceGaussianMeasure T) :=
  gibbs_gaussian_polynomial_pair_integrable
    (finiteCovarianceGaussianMeasure_eval_hasGaussianLaw T f)
    (finiteCovarianceGaussianMeasure_eval_hasGaussianLaw T g) p q

#print axioms finiteCovarianceGaussianMeasure_polynomial_pair_integrable

end Pphi2Clean.Continuum
