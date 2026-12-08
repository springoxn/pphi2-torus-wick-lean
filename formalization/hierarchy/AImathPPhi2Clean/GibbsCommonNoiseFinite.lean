import AImathPPhi2Clean.GibbsCommonNoiseScalar
import Mathlib.MeasureTheory.Constructions.Pi

noncomputable section
namespace Pphi2Clean.UpstreamLattice
open MeasureTheory ProbabilityTheory

/-- A single finite product of standard noises couples two entire families of
independent Gaussian coordinates with different amplitudes. -/
def gibbsFiniteCommonNoiseCoupling {ι : Type*} [Fintype ι]
    (σ τ : ι → ℝ) : Measure ((ι → ℝ) × (ι → ℝ)) :=
  (Measure.pi (fun _ : ι => gaussianReal 0 1)).map
    (fun z => ((fun i => σ i * z i), (fun i => τ i * z i)))

private theorem gibbsFiniteCommonNoise_first_map {ι : Type*} [Fintype ι]
    (σ : ι → ℝ) :
    (Measure.pi (fun _ : ι => gaussianReal 0 1)).map
      (fun z : ι → ℝ => fun i => σ i * z i) =
        Measure.pi (fun i => gaussianReal 0 (NNReal.mk (σ i ^ 2) (sq_nonneg (σ i)))) := by
  rw [Measure.pi_map_pi (fun i => by fun_prop)]
  congr 1
  funext i
  change (gaussianReal 0 1).map (σ i * ·) = _
  rw [gaussianReal_map_const_mul (σ i) (μ := (0 : ℝ)) (v := (1 : NNReal))]
  simp

theorem gibbsFiniteCommonNoiseCoupling_fst {ι : Type*} [Fintype ι]
    (σ τ : ι → ℝ) :
    (gibbsFiniteCommonNoiseCoupling σ τ).map Prod.fst =
      Measure.pi (fun i => gaussianReal 0 (NNReal.mk (σ i ^ 2) (sq_nonneg (σ i)))) := by
  rw [gibbsFiniteCommonNoiseCoupling,
    Measure.map_map (by fun_prop) (by fun_prop)]
  simpa only [Function.comp_def] using gibbsFiniteCommonNoise_first_map σ

theorem gibbsFiniteCommonNoiseCoupling_snd {ι : Type*} [Fintype ι]
    (σ τ : ι → ℝ) :
    (gibbsFiniteCommonNoiseCoupling σ τ).map Prod.snd =
      Measure.pi (fun i => gaussianReal 0 (NNReal.mk (τ i ^ 2) (sq_nonneg (τ i)))) := by
  rw [gibbsFiniteCommonNoiseCoupling,
    Measure.map_map (by fun_prop) (by fun_prop)]
  simpa only [Function.comp_def] using gibbsFiniteCommonNoise_first_map τ

instance gibbsFiniteCommonNoiseCoupling_isProbability {ι : Type*} [Fintype ι]
    (σ τ : ι → ℝ) : IsProbabilityMeasure (gibbsFiniteCommonNoiseCoupling σ τ) := by
  unfold gibbsFiniteCommonNoiseCoupling
  have hm : Measurable (fun z : ι → ℝ =>
      ((fun i => σ i * z i), (fun i => τ i * z i))) := by fun_prop
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance

#print axioms gibbsFiniteCommonNoiseCoupling_fst
#print axioms gibbsFiniteCommonNoiseCoupling_snd
end Pphi2Clean.UpstreamLattice
