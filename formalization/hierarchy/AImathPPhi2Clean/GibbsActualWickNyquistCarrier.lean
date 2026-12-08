import AImathPPhi2Clean.GibbsActualWickNyquistTail
import AImathPPhi2Clean.GibbsActualWickNormalizedCoefficient

noncomputable section
open MeasureTheory
namespace Pphi2Clean.UpstreamLattice
open Pphi2Clean.Continuum

/-- Symmetric Nyquist lift of the full-minus-coarse actual site Wick power. -/
def gibbsActualWickCutoffErrorCarrier
    (N j R : ℕ) [NeZero N] (L mass s : ℝ)
    (ω : WeakDual ℝ (FinLatticeField 2 N)) :
    OptimalRegularityFourierCompletion 2 :=
  symmetricNyquistLatticeFourierCarrierLift 2 N s (fun x =>
    ((wickMonomial j
        (∑ p, gibbsLatticeMultiplier 2 N L mass (fun _ => 1) p).re
        (ω (gibbsMaskedSiteTest 2 N (fun _ => 1) x)) -
      wickMonomial j
        (∑ p, gibbsLatticeMultiplier 2 N L mass (gibbsCoarseMask 2 N R) p).re
        (ω (gibbsMaskedSiteTest 2 N (gibbsCoarseMask 2 N R) x)) : ℝ) : ℂ))

theorem gibbsActualWickCutoffErrorCarrier_norm_sq_eq_modes_sum
    (N j R : ℕ) [NeZero N] (L mass s : ℝ)
    (ω : WeakDual ℝ (FinLatticeField 2 N)) :
    ‖gibbsActualWickCutoffErrorCarrier N j R L mass s ω‖ ^ 2 =
      (symmetricNyquistModes 2 N).sum (fun q =>
        ‖gibbsActualWickCutoffErrorCarrier N j R L mass s ω q‖ ^ 2) := by
  apply optimalRegularityFourierCompletion_norm_sq_eq_modes_sum
  intro q hq
  simp [gibbsActualWickCutoffErrorCarrier,
    symmetricNyquistLatticeFourierCarrierLift,
    optimalRegularityFourierEmbedding, optimalRegularityWeightedCoefficients,
    symmetricNyquistSplitCoefficients, hq]

/-- A pair of full-minus-coarse Wick site variables is integrable under the
finite massive Gaussian reference measure. -/
theorem gibbsActualWickDifference_site_pair_integrable
    (N j R : ℕ) [NeZero N] (L mass : ℝ) (hL : 0 < L) (hm : 0 < mass)
    (x y : FinLatticeSites 2 N) :
    let T := latticeCovarianceGJ 2 N (L / (N : ℝ)) mass
      (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm
    let w := gibbsCoarseMask 2 N R
    let one : FinLatticeSites 2 N → ℝ := fun _ => 1
    let c := (gibbsLatticeCovarianceKernel 2 N
      (gibbsLatticeMultiplier 2 N L mass (one * one)) 0).re
    let cK := (gibbsLatticeCovarianceKernel 2 N
      (gibbsLatticeMultiplier 2 N L mass (w * w)) 0).re
    let f := gibbsMaskedSiteTest 2 N one
    let g := gibbsMaskedSiteTest 2 N w
    let μ := finiteCovarianceGaussianMeasure T
    Integrable (fun ω =>
      ((wickMonomial j c (ω (f x)) - wickMonomial j cK (ω (g x)) : ℝ) : ℂ) *
        ((wickMonomial j c (ω (f y)) - wickMonomial j cK (ω (g y)) : ℝ) : ℂ)) μ := by
  dsimp only
  let T := latticeCovarianceGJ 2 N (L / (N : ℝ)) mass
    (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm
  let w := gibbsCoarseMask 2 N R
  let one : FinLatticeSites 2 N → ℝ := fun _ => 1
  let c := (gibbsLatticeCovarianceKernel 2 N
    (gibbsLatticeMultiplier 2 N L mass (one * one)) 0).re
  let cK := (gibbsLatticeCovarianceKernel 2 N
    (gibbsLatticeMultiplier 2 N L mass (w * w)) 0).re
  let f := gibbsMaskedSiteTest 2 N one
  let g := gibbsMaskedSiteTest 2 N w
  let μ := finiteCovarianceGaussianMeasure T
  have hFF : Integrable
      (fun ω => (wickMonomial j c (ω (f x)) : ℂ) *
        (wickMonomial j c (ω (f y)) : ℂ)) μ := by
    have h : Integrable
        (fun ω => wickMonomial j c (ω (f x)) *
          wickMonomial j c (ω (f y))) μ := by
      have hp := gibbs_gaussian_polynomial_pair_integrable
        (finiteCovarianceGaussianMeasure_eval_hasGaussianLaw T (f x))
        (finiteCovarianceGaussianMeasure_eval_hasGaussianLaw T (f y))
        (Wick.wick c j) (Wick.wick c j)
      simpa only [eval_wick_eq_wickMonomial] using hp
    have hc : Integrable
        (fun ω => ((wickMonomial j c (ω (f x)) *
          wickMonomial j c (ω (f y)) : ℝ) : ℂ)) μ := h.ofReal
    simpa only [Complex.ofReal_mul] using hc
  have hFC : Integrable
      (fun ω => (wickMonomial j c (ω (f x)) : ℂ) *
        (wickMonomial j cK (ω (g y)) : ℂ)) μ := by
    have h : Integrable
        (fun ω => wickMonomial j c (ω (f x)) *
          wickMonomial j cK (ω (g y))) μ := by
      have hp := gibbs_gaussian_polynomial_pair_integrable
        (finiteCovarianceGaussianMeasure_eval_hasGaussianLaw T (f x))
        (finiteCovarianceGaussianMeasure_eval_hasGaussianLaw T (g y))
        (Wick.wick c j) (Wick.wick cK j)
      simpa only [eval_wick_eq_wickMonomial] using hp
    have hc : Integrable
        (fun ω => ((wickMonomial j c (ω (f x)) *
          wickMonomial j cK (ω (g y)) : ℝ) : ℂ)) μ := h.ofReal
    simpa only [Complex.ofReal_mul] using hc
  have hCF : Integrable
      (fun ω => (wickMonomial j cK (ω (g x)) : ℂ) *
        (wickMonomial j c (ω (f y)) : ℂ)) μ := by
    have h : Integrable
        (fun ω => wickMonomial j cK (ω (g x)) *
          wickMonomial j c (ω (f y))) μ := by
      have hp := gibbs_gaussian_polynomial_pair_integrable
        (finiteCovarianceGaussianMeasure_eval_hasGaussianLaw T (g x))
        (finiteCovarianceGaussianMeasure_eval_hasGaussianLaw T (f y))
        (Wick.wick cK j) (Wick.wick c j)
      simpa only [eval_wick_eq_wickMonomial] using hp
    have hc : Integrable
        (fun ω => ((wickMonomial j cK (ω (g x)) *
          wickMonomial j c (ω (f y)) : ℝ) : ℂ)) μ := h.ofReal
    simpa only [Complex.ofReal_mul] using hc
  have hCC : Integrable
      (fun ω => (wickMonomial j cK (ω (g x)) : ℂ) *
        (wickMonomial j cK (ω (g y)) : ℂ)) μ := by
    have h : Integrable
        (fun ω => wickMonomial j cK (ω (g x)) *
          wickMonomial j cK (ω (g y))) μ := by
      have hp := gibbs_gaussian_polynomial_pair_integrable
        (finiteCovarianceGaussianMeasure_eval_hasGaussianLaw T (g x))
        (finiteCovarianceGaussianMeasure_eval_hasGaussianLaw T (g y))
        (Wick.wick cK j) (Wick.wick cK j)
      simpa only [eval_wick_eq_wickMonomial] using hp
    have hc : Integrable
        (fun ω => ((wickMonomial j cK (ω (g x)) *
          wickMonomial j cK (ω (g y)) : ℝ) : ℂ)) μ := h.ofReal
    simpa only [Complex.ofReal_mul] using hc
  have hsum : Integrable
      (fun (ω : WeakDual ℝ (FinLatticeField 2 N)) =>
        (wickMonomial j c (ω (f x)) : ℂ) * (wickMonomial j c (ω (f y)) : ℂ) -
        (wickMonomial j c (ω (f x)) : ℂ) * (wickMonomial j cK (ω (g y)) : ℂ) -
        (wickMonomial j cK (ω (g x)) : ℂ) * (wickMonomial j c (ω (f y)) : ℂ) +
        (wickMonomial j cK (ω (g x)) : ℂ) * (wickMonomial j cK (ω (g y)) : ℂ)) μ :=
    ((hFF.sub hFC).sub hCF).add hCC
  have heq :
      (fun (ω : WeakDual ℝ (FinLatticeField 2 N)) =>
        ((wickMonomial j c (ω (f x)) - wickMonomial j cK (ω (g x)) : ℝ) : ℂ) *
          ((wickMonomial j c (ω (f y)) - wickMonomial j cK (ω (g y)) : ℝ) : ℂ)) =
      (fun ω =>
        (wickMonomial j c (ω (f x)) : ℂ) * (wickMonomial j c (ω (f y)) : ℂ) -
        (wickMonomial j c (ω (f x)) : ℂ) * (wickMonomial j cK (ω (g y)) : ℂ) -
        (wickMonomial j cK (ω (g x)) : ℂ) * (wickMonomial j c (ω (f y)) : ℂ) +
        (wickMonomial j cK (ω (g x)) : ℂ) * (wickMonomial j cK (ω (g y)) : ℂ)) := by
    funext ω
    simp only [Complex.ofReal_sub]
    ring
  rw [heq]
  simpa [T, w, one, c, cK, f, g, μ] using hsum

/-- Under coordinatewise square integrability, the expected carrier energy is
the finite sum of its expected mode energies. -/
theorem gibbsActualWickCutoffErrorCarrier_integral_norm_sq_eq_modes_sum
    (N j R : ℕ) [NeZero N] (L mass s : ℝ)
    (μ : MeasureTheory.Measure (WeakDual ℝ (FinLatticeField 2 N)))
    (hInt : ∀ q ∈ symmetricNyquistModes 2 N,
      Integrable (fun ω =>
        ‖gibbsActualWickCutoffErrorCarrier N j R L mass s ω q‖ ^ 2) μ) :
    (∫ ω, ‖gibbsActualWickCutoffErrorCarrier N j R L mass s ω‖ ^ 2 ∂μ) =
      (symmetricNyquistModes 2 N).sum (fun q =>
        ∫ ω, ‖gibbsActualWickCutoffErrorCarrier N j R L mass s ω q‖ ^ 2 ∂μ) := by
  have hpoint (ω : WeakDual ℝ (FinLatticeField 2 N)) :=
    gibbsActualWickCutoffErrorCarrier_norm_sq_eq_modes_sum N j R L mass s ω
  calc
    _ = ∫ ω, (symmetricNyquistModes 2 N).sum (fun q =>
        ‖gibbsActualWickCutoffErrorCarrier N j R L mass s ω q‖ ^ 2) ∂μ := by
      apply integral_congr_ae
      filter_upwards with ω
      exact hpoint ω
    _ = _ := by
      rw [integral_finsetSum]
      exact hInt

theorem gibbsActualWickCutoffErrorCarrier_coordinate_eq_normalized
    (N j R : ℕ) [NeZero N] (L mass s : ℝ)
    (ω : WeakDual ℝ (FinLatticeField 2 N))
    (q : Fin 2 → ℤ) (hq : q ∈ symmetricNyquistModes 2 N) :
    gibbsActualWickCutoffErrorCarrier N j R L mass s ω q =
      (Real.sqrt (optimalRegularityFourierWeight 2 s q) : ℂ) *
        (symmetricNyquistFiberShare 2 N q : ℂ) *
          gibbsActualNormalizedWickFourierCutoffErrorCoefficient
            N j R L mass ω (integerLatticeMode 2 N q) := by
  rw [gibbsActualWickCutoffErrorCarrier,
    symmetricNyquistLatticeFourierCarrierLift]
  simp only [optimalRegularityFourierEmbedding,
    optimalRegularityWeightedCoefficients, symmetricNyquistSplitCoefficients,
    hq, ite_true]
  have hcoeff :
      symmetricNyquistLatticeCoefficient 2 N (fun x =>
        ((wickMonomial j
            (∑ p, gibbsLatticeMultiplier 2 N L mass (fun _ => 1) p).re
            (ω (gibbsMaskedSiteTest 2 N (fun _ => 1) x)) -
          wickMonomial j
            (∑ p, gibbsLatticeMultiplier 2 N L mass
              (gibbsCoarseMask 2 N R) p).re
            (ω (gibbsMaskedSiteTest 2 N (gibbsCoarseMask 2 N R) x)) : ℝ) : ℂ)) q =
      gibbsActualNormalizedWickFourierCutoffErrorCoefficient
        N j R L mass ω (integerLatticeMode 2 N q) := by
    simp only [symmetricNyquistLatticeCoefficient,
      gibbsActualNormalizedWickFourierCutoffErrorCoefficient,
      finiteFourierCoefficient]
    congr 1
    apply Finset.sum_congr rfl
    intro x hx
    ring
  rw [hcoeff]
  ring

#print axioms gibbsActualWickCutoffErrorCarrier_norm_sq_eq_modes_sum
#print axioms gibbsActualWickDifference_site_pair_integrable
#print axioms gibbsActualWickCutoffErrorCarrier_integral_norm_sq_eq_modes_sum
#print axioms gibbsActualWickCutoffErrorCarrier_coordinate_eq_normalized

end Pphi2Clean.UpstreamLattice
