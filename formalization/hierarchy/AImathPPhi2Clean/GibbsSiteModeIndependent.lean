import AImathPPhi2Clean.GibbsSiteModeBlock
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory
namespace Pphi2Clean.UpstreamLattice
open Pphi2Clean.Continuum

/-- Distinct real coordinates of representatives of distinct conjugacy blocks
are independent under the actual lattice Gaussian. -/
theorem gibbsActualSiteMode_iIndepFun (d N : ℕ) [NeZero N] {m : ℕ}
    (L mass : ℝ) (hL : 0 < L) (hm : 0 < mass)
    (p : Fin m → FinLatticeSites d N) (b : Fin m → Bool)
    (hcoord : Function.Injective (fun j => (p j, b j)))
    (hrep : ∀ i j, p i = -p j → p i = p j) :
    let T := latticeCovarianceGJ d N (L / (N : ℝ)) mass
      (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm
    iIndepFun (fun j (ω : WeakDual ℝ (FinLatticeField d N)) =>
      if b j then (gibbsSiteMode d N ω (p j)).im else (gibbsSiteMode d N ω (p j)).re)
      (finiteCovarianceGaussianMeasure T) := by
  classical
  dsimp only
  let T := latticeCovarianceGJ d N (L / (N : ℝ)) mass
    (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm
  let μ := finiteCovarianceGaussianMeasure T
  let X := fun j (ω : WeakDual ℝ (FinLatticeField d N)) =>
    if b j then (gibbsSiteMode d N ω (p j)).im else (gibbsSiteMode d N ω (p j)).re
  change iIndepFun X μ
  let A := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).toContinuousLinearMap
  have hG : HasGaussianLaw (fun ω => (X · ω)) μ :=
    (gibbsActualSiteMode_family_hasGaussianLaw d N L mass hL hm p b).map_of_measurable A A.continuous.measurable
  apply hG.iIndepFun_of_covariance_eq_zero
  intro i j hij
  rw [covariance_eq_sub (hG.eval i).memLp_two (hG.eval j).memLp_two]
  have hz (k : Fin m) : ∫ ω, X k ω ∂μ = 0 :=
    gibbsSiteMode_part_mean_zero d N T (p k) (b k)
  rw [hz, zero_mul, sub_zero]
  by_cases hp : p i = p j
  · have hb : b i ≠ b j := fun h => hij (hcoord (Prod.ext hp h))
    change (∫ ω, X i ω * X j ω ∂μ) = 0
    unfold X
    rw [← hp]
    simpa only [ite_eq_right hb, zero_mul] using
      (gibbsActualSiteMode_covariance_same d N L mass hL hm (p i) (b i) (b j))
  · exact gibbsActualSiteMode_covariance_disjoint d N (L / (N : ℝ)) mass _ hm
      (p i) (p j) (b i) (b j) hp (fun h => hp (hrep i j h))

/-- The selected coordinates have the exact product law, with a degenerate
imaginary factor at a self-opposite frequency. -/
theorem gibbsActualSiteMode_map_eq_pi (d N : ℕ) [NeZero N] {m : ℕ}
    (L mass : ℝ) (hL : 0 < L) (hm : 0 < mass)
    (p : Fin m → FinLatticeSites d N) (b : Fin m → Bool)
    (hcoord : Function.Injective (fun j => (p j, b j)))
    (hrep : ∀ i j, p i = -p j → p i = p j) :
    let T := latticeCovarianceGJ d N (L / (N : ℝ)) mass
      (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm
    (finiteCovarianceGaussianMeasure T).map
      (fun (ω : WeakDual ℝ (FinLatticeField d N)) j =>
        if b j then (gibbsSiteMode d N ω (p j)).im else (gibbsSiteMode d N ω (p j)).re) =
      Measure.pi (fun j => gaussianReal 0
        (((if p j = -p j then if b j then 0 else 1 else (1 : ℝ) / 2) *
          (L⁻¹ ^ d * (fixedVolumeMassSymbolReal d N L mass (p j))⁻¹)).toNNReal)) := by
  classical
  dsimp only
  let T := latticeCovarianceGJ d N (L / (N : ℝ)) mass
    (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm
  let μ := finiteCovarianceGaussianMeasure T
  let X := fun j (ω : WeakDual ℝ (FinLatticeField d N)) =>
    if b j then (gibbsSiteMode d N ω (p j)).im else (gibbsSiteMode d N ω (p j)).re
  change μ.map (fun ω j => X j ω) = _
  have hG (j : Fin m) : HasGaussianLaw (X j) μ := by
    simpa only [X, gibbsSiteMode_part_eq_probe] using
      (finiteCovarianceGaussianMeasure_eval_hasGaussianLaw T (gibbsSiteModeProbe d N (p j) (b j)))
  rw [(gibbsActualSiteMode_iIndepFun d N L mass hL hm p b hcoord hrep).map_fun_eq_pi_map
    (fun j => (hG j).aemeasurable)]
  congr 1
  funext j
  have hz : ∫ ω, X j ω ∂μ = 0 := gibbsSiteMode_part_mean_zero d N T (p j) (b j)
  have h := gibbsActualSiteMode_covariance_same d N L mass hL hm (p j) (b j) (b j)
  simp only [ite_true] at h
  have hsecond : ∫ ω, X j ω * X j ω ∂μ =
      (if p j = -p j then if b j then 0 else 1 else (1 : ℝ) / 2) *
        (L⁻¹ ^ d * (fixedVolumeMassSymbolReal d N L mass (p j))⁻¹) := by
    simpa only [X] using h
  have hvar : ProbabilityTheory.variance (X j) μ =
      (if p j = -p j then if b j then 0 else 1 else (1 : ℝ) / 2) *
        (L⁻¹ ^ d * (fixedVolumeMassSymbolReal d N L mass (p j))⁻¹) := by
    rw [← covariance_self (hG j).aemeasurable,
      covariance_eq_sub (hG j).memLp_two (hG j).memLp_two]
    simpa [hz] using hsecond
  rw [(hG j).map_eq_gaussianReal, hz, hvar]

#print axioms gibbsActualSiteMode_iIndepFun
#print axioms gibbsActualSiteMode_map_eq_pi
end Pphi2Clean.UpstreamLattice
