import AImathPPhi2Clean.GibbsCovarianceStein

open MeasureTheory Polynomial

namespace Pphi2Clean.Continuum

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

private noncomputable def finitePairMoments {ι : Type*} [Fintype ι]
    (T : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι) (f g : ι → ℝ) :
    UpstreamLattice.GibbsPairMoments (finiteCovarianceGaussianMeasure T)
      (fun ω ↦ ω f) (fun ω ↦ ω g) ⟪T f, T f⟫ ⟪T g, T g⟫ ⟪T f, T g⟫ := by
  refine finiteCovarianceGaussianMeasure_pairMoments_of_stein T f g _ _ _
    (finiteCovarianceGaussianMeasure_polynomial_stein T f g) ?_
  intro q
  simpa only [derivative_one, eval_zero, eval_one, mul_one, mul_zero, integral_zero, add_zero] using
    finiteCovarianceGaussianMeasure_polynomial_stein T g g q 1

open UpstreamLattice in
/-- Finite covariance Gaussian version of the residue identity. The inputs now
concern only the nested covariance and its Fourier representation. -/
theorem gibbsWickEnergy_error_eq_residue_of_covariance {ι : Type*} [Fintype ι]
    (T : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι)
    (d N j : ℕ) [NeZero N] (L c cK : ℝ)
    (f g : FinLatticeSites d N → ι → ℝ)
    (b bK : FinLatticeSites d N → ℂ) (C CK : FinLatticeSites d N → ℝ)
    (hb : ∀ z, (∑ p, b p * periodicFourierCharacter d N p z) = (C z : ℂ))
    (hbK : ∀ z, (∑ p, bK p * periodicFourierCharacter d N p z) = (CK z : ℂ))
    (hf : ∀ x, ⟪T (f x), T (f x)⟫ = c)
    (hg : ∀ x, ⟪T (g x), T (g x)⟫ = cK)
    (hff : ∀ x y, ⟪T (f x), T (f y)⟫ = C (x-y))
    (hfg : ∀ x y, ⟪T (f x), T (g y)⟫ = CK (x-y))
    (hgf : ∀ x y, ⟪T (g x), T (f y)⟫ = CK (x-y))
    (hgg : ∀ x y, ⟪T (g x), T (g y)⟫ = CK (x-y)) :
    (∫ ω, ((L / (N : ℝ)) ^ d * ∑ x,
      (wickMonomial j c (ω (f x)) - wickMonomial j cK (ω (g x)))) ^ 2
      ∂finiteCovarianceGaussianMeasure T) =
      L ^ (2*d) * (j.factorial : ℝ) *
        ((gibbsResidueSum d N j b).re - (gibbsResidueSum d N j bK).re) := by
  apply gibbsWickEnergy_error_eq_residue_of_stein _ d N j L c cK _ _ b bK C CK hb hbK
  · intro x y
    simpa only [hf x, hf y, hff x y] using finitePairMoments T (f x) (f y)
  · intro x y
    simpa only [hf x, hg y, hfg x y] using finitePairMoments T (f x) (g y)
  · intro x y
    simpa only [hg x, hf y, hgf x y] using finitePairMoments T (g x) (f y)
  · intro x y
    simpa only [hg x, hg y, hgg x y] using finitePairMoments T (g x) (g y)

#print axioms gibbsWickEnergy_error_eq_residue_of_covariance

end Pphi2Clean.Continuum
