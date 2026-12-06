import AImathPPhi2Clean.GibbsActualWickNyquistCarrier

noncomputable section
open MeasureTheory
namespace Pphi2Clean.UpstreamLattice
open Pphi2Clean.Continuum

theorem integrable_weighted_sum_mul_conj {Ω S : Type*} [MeasurableSpace Ω]
    [Fintype S] (μ : Measure Ω) (X : S → Ω → ℝ) (w : S → ℂ)
    (hI : ∀ x y, Integrable (fun ω => (X x ω : ℂ) * (X y ω : ℂ)) μ) :
    Integrable
      (fun ω => (∑ x, w x * (X x ω : ℂ)) *
        star (∑ y, w y * (X y ω : ℂ))) μ := by
  classical
  have hterm (x y : S) : Integrable
      (fun ω => (w x * star (w y)) *
        ((X x ω : ℂ) * (X y ω : ℂ))) μ :=
    (hI x y).const_mul (w x * star (w y))
  have hinner (x : S) : Integrable
      (fun ω => ∑ y, (w x * star (w y)) *
        ((X x ω : ℂ) * (X y ω : ℂ))) μ :=
    integrable_finsetSum _ (fun y _ => hterm x y)
  have hdouble : Integrable
      (fun ω => ∑ x, ∑ y, (w x * star (w y)) *
        ((X x ω : ℂ) * (X y ω : ℂ))) μ :=
    integrable_finsetSum _ (fun x _ => hinner x)
  have hexpand (ω : Ω) :
      (∑ x, w x * (X x ω : ℂ)) * star (∑ y, w y * (X y ω : ℂ)) =
        ∑ x, ∑ y, (w x * star (w y)) *
          ((X x ω : ℂ) * (X y ω : ℂ)) := by
    simp only [star_sum, star_mul, Complex.star_def, Complex.conj_ofReal]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    ring_nf
  exact hdouble.congr (Filter.Eventually.of_forall fun ω => (hexpand ω).symm)

theorem gibbsActualNormalizedWickFourierCutoffErrorCoefficient_mul_star_integrable
    (N j R : ℕ) [NeZero N] (L mass : ℝ) (hL : 0 < L) (hm : 0 < mass)
    (q : FinLatticeSites 2 N) :
    let T := latticeCovarianceGJ 2 N (L / (N : ℝ)) mass
      (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm
    let μ := finiteCovarianceGaussianMeasure T
    Integrable (fun ω =>
      gibbsActualNormalizedWickFourierCutoffErrorCoefficient N j R L mass ω q *
        star (gibbsActualNormalizedWickFourierCutoffErrorCoefficient
          N j R L mass ω q)) μ := by
  dsimp only
  let T := latticeCovarianceGJ 2 N (L / (N : ℝ)) mass
    (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm
  let μ := finiteCovarianceGaussianMeasure T
  let wMask := gibbsCoarseMask 2 N R
  let oneMask : FinLatticeSites 2 N → ℝ := fun _ => 1
  have hfullMask : oneMask * oneMask = fun _ => 1 := by
    funext p
    simp [oneMask]
  have hcoarseMask : wMask * wMask = wMask := by
    funext p
    simp [wMask, gibbsCoarseMask]
  let cFull := (gibbsLatticeCovarianceKernel 2 N
    (gibbsLatticeMultiplier 2 N L mass (oneMask * oneMask)) 0).re
  let cCoarse := (gibbsLatticeCovarianceKernel 2 N
    (gibbsLatticeMultiplier 2 N L mass (wMask * wMask)) 0).re
  let f := gibbsMaskedSiteTest 2 N oneMask
  let g := gibbsMaskedSiteTest 2 N wMask
  let X : FinLatticeSites 2 N → WeakDual ℝ (FinLatticeField 2 N) → ℝ :=
    fun x ω => wickMonomial j cFull (ω (f x)) - wickMonomial j cCoarse (ω (g x))
  have hI (x y : FinLatticeSites 2 N) :
      Integrable (fun ω => (X x ω : ℂ) * (X y ω : ℂ)) μ := by
    have hp := gibbsActualWickDifference_site_pair_integrable
      N j R L mass hL hm x y
    simpa [X, T, wMask, oneMask, cFull, cCoarse, f, g, μ,
      gibbsLatticeCovarianceKernel, periodicFourierCharacter_zero] using hp
  let weight (x : FinLatticeSites 2 N) := periodicFourierCharacter 2 N (-q) x
  have hsum := integrable_weighted_sum_mul_conj μ X weight hI
  let cNorm : ℂ := (N : ℂ)⁻¹ ^ 2
  let A (ω : WeakDual ℝ (FinLatticeField 2 N)) : ℂ :=
    ∑ x : FinLatticeSites 2 N, weight x * (X x ω : ℂ)
  have hscaled : Integrable
      (fun ω => (cNorm * A ω) * star (cNorm * A ω)) μ := by
    have h := hsum.const_mul (cNorm * star cNorm)
    apply h.congr (Filter.Eventually.of_forall ?_)
    intro ω
    simp only [star_mul]
    ring
  simpa [gibbsActualNormalizedWickFourierCutoffErrorCoefficient,
    T, wMask, oneMask, cFull, cCoarse, f, g, X, weight, cNorm, A,
    gibbsLatticeCovarianceKernel, periodicFourierCharacter_zero,
    Pi.mul_apply, hfullMask, hcoarseMask] using hscaled

theorem gibbsActualWickCutoffErrorCarrier_coordinate_sq_integrable
    (N j R : ℕ) [NeZero N] (L mass s : ℝ) (hL : 0 < L) (hm : 0 < mass)
    (q : Fin 2 → ℤ) (hq : q ∈ symmetricNyquistModes 2 N) :
    let T := latticeCovarianceGJ 2 N (L / (N : ℝ)) mass
      (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm
    let μ := finiteCovarianceGaussianMeasure T
    Integrable (fun ω =>
      ‖gibbsActualWickCutoffErrorCarrier N j R L mass s ω q‖ ^ 2) μ := by
  dsimp only
  let T := latticeCovarianceGJ 2 N (L / (N : ℝ)) mass
    (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm
  let μ := finiteCovarianceGaussianMeasure T
  let qLat := integerLatticeMode 2 N q
  have hCoeff : Integrable
      (fun ω => gibbsActualNormalizedWickFourierCutoffErrorCoefficient
        N j R L mass ω qLat * star
          (gibbsActualNormalizedWickFourierCutoffErrorCoefficient
            N j R L mass ω qLat)) μ := by
    exact gibbsActualNormalizedWickFourierCutoffErrorCoefficient_mul_star_integrable
      N j R L mass hL hm qLat
  have hNorm : Integrable
      (fun ω => ‖gibbsActualNormalizedWickFourierCutoffErrorCoefficient
        N j R L mass ω qLat * star
          (gibbsActualNormalizedWickFourierCutoffErrorCoefficient
            N j R L mass ω qLat)‖) μ := hCoeff.norm
  let a : ℂ := (Real.sqrt (optimalRegularityFourierWeight 2 s q) : ℂ) *
    (symmetricNyquistFiberShare 2 N q : ℂ)
  have hpoint (ω : WeakDual ℝ (FinLatticeField 2 N)) :
      ‖gibbsActualWickCutoffErrorCarrier N j R L mass s ω q‖ ^ 2 =
        ‖a‖ ^ 2 * ‖gibbsActualNormalizedWickFourierCutoffErrorCoefficient
          N j R L mass ω qLat * star
            (gibbsActualNormalizedWickFourierCutoffErrorCoefficient
              N j R L mass ω qLat)‖ := by
    rw [gibbsActualWickCutoffErrorCarrier_coordinate_eq_normalized
      N j R L mass s ω q hq]
    dsimp [a]
    simp only [norm_mul, Complex.norm_conj]
    ring
  have hscaled := hNorm.const_mul (‖a‖ ^ 2)
  have hresult := hscaled.congr
    (Filter.Eventually.of_forall fun ω => (hpoint ω).symm)
  simpa [T, μ, qLat] using hresult

/-- The Gaussian-reference expected carrier energy is the finite sum of the
coordinate energies, with the coordinate-integrability premise discharged for
the actual massive lattice field. -/
theorem gibbsActualWickCutoffErrorCarrier_gaussian_integral_norm_sq_eq_modes_sum
    (N j R : ℕ) [NeZero N] (L mass s : ℝ) (hL : 0 < L) (hm : 0 < mass) :
    let T := latticeCovarianceGJ 2 N (L / (N : ℝ)) mass
      (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm
    let μ := finiteCovarianceGaussianMeasure T
    (∫ ω, ‖gibbsActualWickCutoffErrorCarrier N j R L mass s ω‖ ^ 2 ∂μ) =
      (symmetricNyquistModes 2 N).sum (fun q =>
        ∫ ω, ‖gibbsActualWickCutoffErrorCarrier N j R L mass s ω q‖ ^ 2 ∂μ) := by
  dsimp only
  let T := latticeCovarianceGJ 2 N (L / (N : ℝ)) mass
    (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm
  let μ := finiteCovarianceGaussianMeasure T
  apply gibbsActualWickCutoffErrorCarrier_integral_norm_sq_eq_modes_sum
    N j R L mass s μ
  intro q hq
  exact gibbsActualWickCutoffErrorCarrier_coordinate_sq_integrable
    N j R L mass s hL hm q hq

#print axioms integrable_weighted_sum_mul_conj
#print axioms gibbsActualNormalizedWickFourierCutoffErrorCoefficient_mul_star_integrable
#print axioms gibbsActualWickCutoffErrorCarrier_coordinate_sq_integrable
#print axioms gibbsActualWickCutoffErrorCarrier_gaussian_integral_norm_sq_eq_modes_sum

end Pphi2Clean.UpstreamLattice
