import AImathPPhi2Clean.GibbsSiteModeIndependent
import AImathPPhi2Clean.GibbsFixedCutoffAmplitude

noncomputable section
open MeasureTheory ProbabilityTheory Filter
namespace Pphi2Clean.UpstreamLattice
open Pphi2Clean.Continuum

/-- Couple two centered Gaussian amplitudes by multiplying one shared standard
Gaussian coordinate by the two amplitudes. -/
def gibbsCommonNoiseCoupling (σ τ : ℝ) : Measure (ℝ × ℝ) :=
  (gaussianReal 0 1).map (fun z => (σ * z, τ * z))

theorem gibbsCommonNoiseCoupling_fst (σ τ : ℝ) :
    (gibbsCommonNoiseCoupling σ τ).map Prod.fst =
      gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ)) := by
  rw [gibbsCommonNoiseCoupling, Measure.map_map (by fun_prop) (by fun_prop)]
  simpa only [Function.comp_def, gaussianReal_map_const_mul, zero_mul, mul_zero, mul_one]

theorem gibbsCommonNoiseCoupling_snd (σ τ : ℝ) :
    (gibbsCommonNoiseCoupling σ τ).map Prod.snd =
      gaussianReal 0 (NNReal.mk (τ ^ 2) (sq_nonneg τ)) := by
  rw [gibbsCommonNoiseCoupling, Measure.map_map (by fun_prop) (by fun_prop)]
  simpa only [Function.comp_def, gaussianReal_map_const_mul, zero_mul, mul_zero, mul_one]

/-- The shared-noise coupling has exact squared cost equal to the squared
amplitude discrepancy. -/
theorem gibbsCommonNoiseCoupling_cost (σ τ : ℝ) :
    ∫ z : ℝ, (σ * z - τ * z) ^ 2 ∂gaussianReal 0 1 = (σ - τ) ^ 2 := by
  have hmean : ∫ z : ℝ, (σ - τ) * z ∂gaussianReal 0 1 = 0 := by
    rw [integral_const_mul, integral_id_gaussianReal]
    ring
  have hvar := variance_of_integral_eq_zero (by fun_prop : AEMeasurable
    (fun z : ℝ => (σ - τ) * z) (gaussianReal 0 1)) hmean
  have hL : (fun z : ℝ => (σ - τ) * z) =
      ( (σ - τ) • ContinuousLinearMap.id ℝ ℝ : ℝ →L[ℝ] ℝ) := by
    funext z
    simp
  rw [show (fun z : ℝ => (σ * z - τ * z) ^ 2) =
      fun z => ((σ - τ) * z) ^ 2 by funext z; ring]
  rw [← hvar, hL, variance_continuousLinearMap_gaussianReal]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
    Real.coe_toNNReal', max_eq_left (sq_nonneg _), NNReal.coe_one]
  ring

theorem gibbsCommonNoiseCoupling_cost_tendsto {σ : ℕ → ℝ} {τ : ℝ}
    (hσ : Tendsto σ atTop (nhds τ)) :
    Tendsto (fun n => ∫ z : ℝ, (σ n * z - τ * z) ^ 2 ∂gaussianReal 0 1)
      atTop (nhds 0) := by
  have hcont : Continuous (fun x : ℝ => (x - τ) ^ 2) := by fun_prop
  have h := hcont.continuousAt.tendsto.comp hσ
  have hcost : (fun n => ∫ z : ℝ, (σ n * z - τ * z) ^ 2 ∂gaussianReal 0 1) =
      fun n => (σ n - τ) ^ 2 := by
    funext n
    exact gibbsCommonNoiseCoupling_cost (σ n) τ
  rw [hcost]
  have h' : Tendsto (fun n => (σ n - τ) ^ 2) atTop
      (nhds ((τ - τ) ^ 2)) := by
    simpa only [Function.comp_def] using h
  convert h' using 1 <;> norm_num

theorem gibbsSiteMode_commonNoiseCost_tendsto (d : ℕ) (L mass : ℝ)
    (hm : 0 < mass) (k : Fin d → ℤ) :
    Tendsto (fun n => ∫ z : ℝ,
      (Real.sqrt (L⁻¹ ^ d *
        (fixedVolumeMassSymbolReal d (n + 1) L mass
          (integerLatticeMode d (n + 1) k))⁻¹) * z -
        Real.sqrt (L⁻¹ ^ d * (torusMassSymbol d L mass k)⁻¹) * z) ^ 2
        ∂gaussianReal 0 1) atTop (nhds 0) := by
  apply gibbsCommonNoiseCoupling_cost_tendsto
  exact gibbsModeAmplitude_tendsto d L mass hm k

end Pphi2Clean.UpstreamLattice

#print axioms Pphi2Clean.UpstreamLattice.gibbsCommonNoiseCoupling_fst
#print axioms Pphi2Clean.UpstreamLattice.gibbsCommonNoiseCoupling_snd
#print axioms Pphi2Clean.UpstreamLattice.gibbsCommonNoiseCoupling_cost
#print axioms Pphi2Clean.UpstreamLattice.gibbsCommonNoiseCoupling_cost_tendsto
#print axioms Pphi2Clean.UpstreamLattice.gibbsSiteMode_commonNoiseCost_tendsto
