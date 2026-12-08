import AImathPPhi2Clean.GibbsActualWickFullL2
import AImathPPhi2Clean.GibbsActualWickFullCoefficient
import AImathPPhi2Clean.GibbsActualWickCoordinateIntegrability
import AImathPPhi2Clean.GibbsActualWickNyquistTail

noncomputable section
open MeasureTheory

namespace Pphi2Clean.UpstreamLattice
open Pphi2Clean.Continuum

theorem gibbsActualFullWickCarrier_norm_sq_eq_modes_sum
    (N j : ℕ) [NeZero N] (L mass s : ℝ)
    (ω : WeakDual ℝ (FinLatticeField 2 N)) :
    ‖gibbsActualFullWickCarrier N j L mass s ω‖ ^ 2 =
      (symmetricNyquistModes 2 N).sum (fun q =>
        ‖gibbsActualFullWickCarrier N j L mass s ω q‖ ^ 2) := by
  apply optimalRegularityFourierCompletion_norm_sq_eq_modes_sum
  intro q hq
  simp [gibbsActualFullWickCarrier, symmetricNyquistLatticeFourierCarrierLift,
    optimalRegularityFourierEmbedding, optimalRegularityWeightedCoefficients,
    symmetricNyquistSplitCoefficients, hq]

theorem gibbsActualFullWickCarrier_coordinate_eq_normalized
    (N j : ℕ) [NeZero N] (L mass s : ℝ)
    (ω : WeakDual ℝ (FinLatticeField 2 N))
    (q : Fin 2 → ℤ) (hq : q ∈ symmetricNyquistModes 2 N) :
    gibbsActualFullWickCarrier N j L mass s ω q =
      (Real.sqrt (optimalRegularityFourierWeight 2 s q) : ℂ) *
        (symmetricNyquistFiberShare 2 N q : ℂ) *
          gibbsActualNormalizedWickFourierCoefficient N j L mass ω
            (integerLatticeMode 2 N q) := by
  rw [gibbsActualFullWickCarrier,
    symmetricNyquistLatticeFourierCarrierLift]
  simp only [optimalRegularityFourierEmbedding,
    optimalRegularityWeightedCoefficients, symmetricNyquistSplitCoefficients,
    hq, ite_true]
  have hcoeff :
      symmetricNyquistLatticeCoefficient 2 N (fun x =>
        (wickMonomial j
          (∑ p, gibbsLatticeMultiplier 2 N L mass (fun _ => 1) p).re
          (ω (gibbsMaskedSiteTest 2 N (fun _ => 1) x)) : ℂ)) q =
      gibbsActualNormalizedWickFourierCoefficient N j L mass ω
        (integerLatticeMode 2 N q) := by
    simp only [symmetricNyquistLatticeCoefficient,
      gibbsActualNormalizedWickFourierCoefficient,
      finiteFourierCoefficient]
    congr 1
    apply Finset.sum_congr rfl
    intro x hx
    ring
  rw [hcoeff]
  ring

theorem gibbsActualNormalizedWickFourierCoefficient_mul_star_integrable
    (N j : ℕ) [NeZero N] (L mass : ℝ) (hL : 0 < L) (hm : 0 < mass)
    (q : FinLatticeSites 2 N) :
    let T := latticeCovarianceGJ 2 N (L / (N : ℝ)) mass
      (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm
    let μ := finiteCovarianceGaussianMeasure T
    Integrable (fun ω =>
      gibbsActualNormalizedWickFourierCoefficient N j L mass ω q *
        star (gibbsActualNormalizedWickFourierCoefficient N j L mass ω q)) μ := by
  dsimp only
  let T := latticeCovarianceGJ 2 N (L / (N : ℝ)) mass
    (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm
  let μ := finiteCovarianceGaussianMeasure T
  let c := (∑ p, gibbsLatticeMultiplier 2 N L mass (fun _ => 1) p).re
  let f := gibbsMaskedSiteTest 2 N (fun _ => 1)
  let X : FinLatticeSites 2 N → WeakDual ℝ (FinLatticeField 2 N) → ℝ :=
    fun x ω => wickMonomial j c (ω (f x))
  let w (x : FinLatticeSites 2 N) := periodicFourierCharacter 2 N (-q) x
  have hI (x y : FinLatticeSites 2 N) :
      Integrable (fun ω => (X x ω : ℂ) * (X y ω : ℂ)) μ := by
    have hr : Integrable
        (fun ω => wickMonomial j c (ω (f x)) * wickMonomial j c (ω (f y))) μ := by
      have h := gibbs_gaussian_polynomial_pair_integrable
        (finiteCovarianceGaussianMeasure_eval_hasGaussianLaw T (f x))
        (finiteCovarianceGaussianMeasure_eval_hasGaussianLaw T (f y))
        (Wick.wick c j) (Wick.wick c j)
      simpa only [eval_wick_eq_wickMonomial] using h
    have hc : Integrable
        (fun ω => ((wickMonomial j c (ω (f x)) *
          wickMonomial j c (ω (f y)) : ℝ) : ℂ)) μ := hr.ofReal
    simpa only [X, Complex.ofReal_mul] using hc
  have hraw := integrable_weighted_sum_mul_conj μ X w hI
  let A (ω : WeakDual ℝ (FinLatticeField 2 N)) : ℂ :=
    ∑ x : FinLatticeSites 2 N, w x * (X x ω : ℂ)
  let cN : ℂ := (N : ℂ)⁻¹ ^ 2
  have hscaled : Integrable (fun ω => (cN * A ω) * star (cN * A ω)) μ := by
    have h := hraw.const_mul (cN * star cN)
    apply h.congr (Filter.Eventually.of_forall ?_)
    intro ω
    simp only [star_mul]
    ring
  simpa [gibbsActualNormalizedWickFourierCoefficient, A, cN, X, w, c, f,
    T, μ, mul_assoc] using hscaled

theorem gibbsActualFullWickCarrier_coordinate_sq_integrable
    (N j : ℕ) [NeZero N] (L mass s : ℝ) (hL : 0 < L) (hm : 0 < mass)
    (q : Fin 2 → ℤ) (hq : q ∈ symmetricNyquistModes 2 N) :
    let T := latticeCovarianceGJ 2 N (L / (N : ℝ)) mass
      (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm
    let μ := finiteCovarianceGaussianMeasure T
    Integrable (fun ω => ‖gibbsActualFullWickCarrier N j L mass s ω q‖ ^ 2) μ := by
  dsimp only
  let T := latticeCovarianceGJ 2 N (L / (N : ℝ)) mass
    (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm
  let μ := finiteCovarianceGaussianMeasure T
  let qLat := integerLatticeMode 2 N q
  have hCoeff : Integrable
      (fun ω => gibbsActualNormalizedWickFourierCoefficient N j L mass ω qLat *
        star (gibbsActualNormalizedWickFourierCoefficient N j L mass ω qLat)) μ :=
    gibbsActualNormalizedWickFourierCoefficient_mul_star_integrable
      N j L mass hL hm qLat
  have hNorm : Integrable
      (fun ω => ‖gibbsActualNormalizedWickFourierCoefficient N j L mass ω qLat‖ ^ 2) μ := by
    have h := hCoeff.norm
    have heq (ω : WeakDual ℝ (FinLatticeField 2 N)) :
        ‖gibbsActualNormalizedWickFourierCoefficient N j L mass ω qLat *
          star (gibbsActualNormalizedWickFourierCoefficient N j L mass ω qLat)‖ =
        ‖gibbsActualNormalizedWickFourierCoefficient N j L mass ω qLat‖ ^ 2 := by
      simp only [norm_mul, norm_star]
      ring
    exact h.congr (Filter.Eventually.of_forall heq)
  let a : ℂ := (Real.sqrt (optimalRegularityFourierWeight 2 s q) : ℂ) *
    (symmetricNyquistFiberShare 2 N q : ℂ)
  have hpoint (ω : WeakDual ℝ (FinLatticeField 2 N)) :
      ‖gibbsActualFullWickCarrier N j L mass s ω q‖ ^ 2 =
        ‖a‖ ^ 2 * ‖gibbsActualNormalizedWickFourierCoefficient N j L mass ω qLat‖ ^ 2 := by
    rw [gibbsActualFullWickCarrier_coordinate_eq_normalized N j L mass s ω q hq]
    dsimp [a]
    simp only [norm_mul]
    ring
  have hscaled := hNorm.const_mul (‖a‖ ^ 2)
  have hresult := hscaled.congr
    (Filter.Eventually.of_forall fun ω => (hpoint ω).symm)
  simpa [T, μ, qLat] using hresult

#print axioms gibbsActualFullWickCarrier_norm_sq_eq_modes_sum
#print axioms gibbsActualFullWickCarrier_coordinate_eq_normalized
#print axioms gibbsActualNormalizedWickFourierCoefficient_mul_star_integrable
#print axioms gibbsActualFullWickCarrier_coordinate_sq_integrable

end Pphi2Clean.UpstreamLattice
