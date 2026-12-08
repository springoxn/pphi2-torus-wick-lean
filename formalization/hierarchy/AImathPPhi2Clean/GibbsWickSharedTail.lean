import AImathPPhi2Clean.GibbsActualWickOneTail
import AImathPPhi2Clean.GibbsWickVanishingTail
import AImathPPhi2Clean.GibbsActualEnergyL2
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Pphi2Clean.UpstreamLattice
open Pphi2Clean.Continuum Pphi2Clean.GaussianField

theorem stronglyMeasurable_nyquist_comp {E : Type*} [MeasurableSpace E]
    (N : ℕ) [NeZero N] (s : ℝ) (f : E → FinLatticeSites 2 N → ℂ)
    (hf : ∀ x, Measurable (fun a => f a x)) :
    StronglyMeasurable (fun a => symmetricNyquistLatticeFourierCarrierLift 2 N s (f a)) := by
  classical
  let F := fun a => symmetricNyquistLatticeFourierCarrierLift 2 N s (f a)
  have hcoord (q : Fin 2 → ℤ) : Measurable (fun a => F a q) := by
    by_cases hq : q ∈ symmetricNyquistModes 2 N
    · simp only [F, symmetricNyquistLatticeFourierCarrierLift, optimalRegularityFourierEmbedding,
        optimalRegularityWeightedCoefficients, symmetricNyquistSplitCoefficients, hq, ite_true,
        symmetricNyquistLatticeCoefficient, finiteFourierCoefficient]
      exact measurable_const.mul (measurable_const.mul (measurable_const.mul
        (Finset.measurable_fun_sum _ fun x _ => (hf x).mul measurable_const)))
    · simpa [F, symmetricNyquistLatticeFourierCarrierLift, optimalRegularityFourierEmbedding,
        optimalRegularityWeightedCoefficients, symmetricNyquistSplitCoefficients, hq] using
        (measurable_const : Measurable (fun _ : E => (0 : ℂ)))
  have hrepr : F = fun a => ∑ q ∈ symmetricNyquistModes 2 N, lp.single 2 q (F a q) := by
    funext a
    apply lp.ext
    funext q
    rw [lp.coeFn_sum]
    by_cases hq : q ∈ symmetricNyquistModes 2 N
    · simp [hq]
    · simp [hq, F, symmetricNyquistLatticeFourierCarrierLift, optimalRegularityFourierEmbedding,
        optimalRegularityWeightedCoefficients, symmetricNyquistSplitCoefficients]
  have hc : StronglyMeasurable (fun a => ∑ q ∈ symmetricNyquistModes 2 N, lp.single 2 q (F a q)) :=
    Finset.stronglyMeasurable_fun_sum _ fun q _ =>
      (lp.isometry_single (p := 2) (E := fun _ : Fin 2 → ℤ => ℂ) q).continuous.comp_stronglyMeasurable
        (hcoord q).stronglyMeasurable
  change StronglyMeasurable F
  rwa [hrepr]

theorem gibbsActualWickCutoffErrorCarrier_stronglyMeasurable
    (N j R : ℕ) [NeZero N] (L mass s : ℝ) :
    StronglyMeasurable (gibbsActualWickCutoffErrorCarrier N j R L mass s) := by
  unfold gibbsActualWickCutoffErrorCarrier
  apply stronglyMeasurable_nyquist_comp
  intro x
  apply Complex.continuous_ofReal.measurable.comp
  simp only [← eval_wick_eq_wickMonomial]
  exact ((Wick.wick _ _).continuous.measurable.comp ((measurable_pi_apply _).comp (comap_measurable _))).sub
    ((Wick.wick _ _).continuous.measurable.comp ((measurable_pi_apply _).comp (comap_measurable _)))

/-- The full-minus-coarse Wick lift is square integrable in the finite site law. -/
theorem gibbsActualWickCutoffErrorCarrier_gaussian_memLp
    (N j R : ℕ) [NeZero N] (L mass s : ℝ) (hL : 0 < L) (hm : 0 < mass) :
    let T := latticeCovarianceGJ 2 N (L / (N : ℝ)) mass
      (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm
    MemLp (gibbsActualWickCutoffErrorCarrier N j R L mass s) 2
      (finiteCovarianceGaussianMeasure T) := by
  intro T
  apply (memLp_two_iff_integrable_sq_norm
    (gibbsActualWickCutoffErrorCarrier_stronglyMeasurable N j R L mass s).aestronglyMeasurable).2
  simp_rw [gibbsActualWickCutoffErrorCarrier_norm_sq_eq_modes_sum]
  exact integrable_finsetSum _ fun q hq =>
    gibbsActualWickCutoffErrorCarrier_coordinate_sq_integrable N j R L mass s hL hm q hq

/-- The same squared error bound holds on the oriented common Gaussian noise. -/
theorem gibbsActualWick_shared_gaussian_vanishing_tail (j : ℕ) (L mass s : ℝ)
    (hL : 0 < L) (hm : 0 < mass) (hs : 0 < s) (hj : 0 < j) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
      ∀ (N : ℕ) [NeZero N] (D R : ℕ), 2 * D < N →
        let f := gibbsActualWickCutoffErrorCarrier N j R L mass s ∘
          gibbsOrientedSiteSample N D L mass
        MemLp f 2 (gaussianNoiseMeasure 1) ∧
          (∫ z, ‖f z‖ ^ 2 ∂gaussianNoiseMeasure 1) ≤ err R := by
  have htail : ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
      ∀ (N : ℕ) [NeZero N] (R : ℕ),
        let T := latticeCovarianceGJ 2 N (L / (N : ℝ)) mass
          (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm
        (∫ ω, ‖gibbsActualWickCutoffErrorCarrier N j R L mass s ω‖ ^ 2
          ∂finiteCovarianceGaussianMeasure T) ≤ err R := by
    by_cases hj1 : j = 1
    · subst j
      exact gibbsActualWickOne_gaussian_vanishing_tail L mass s hL hm hs
    · exact gibbsActualWick_gaussian_vanishing_tail j L mass s hL hm hs (by omega)
  obtain ⟨err, hzero, bound⟩ := htail
  refine ⟨err, hzero, ?_⟩
  intro N hN D R hD f
  let sample := gibbsOrientedSiteSample N D L mass
  let g := gibbsActualWickCutoffErrorCarrier N j R L mass s
  have hmSample : Measurable sample := gibbsOrientedSiteSample_measurable N D L mass
  have hmap := gibbsOrientedSiteSample_map N D hD L mass hL hm
  have hg : MemLp g 2 ((gaussianNoiseMeasure 1).map sample) := by
    rw [hmap]
    exact gibbsActualWickCutoffErrorCarrier_gaussian_memLp N j R L mass s hL hm
  refine ⟨hg.comp_of_map hmSample.aemeasurable, ?_⟩
  have hInt := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg
  have h := integral_map hmSample.aemeasurable hInt.aestronglyMeasurable
  rw [hmap] at h
  exact h.symm.trans_le (bound N R)

#print axioms gibbsActualWick_shared_gaussian_vanishing_tail
end Pphi2Clean.UpstreamLattice
