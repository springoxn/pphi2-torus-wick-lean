import AImathPPhi2Clean.GibbsActualWickFactorialMoment

noncomputable section
open MeasureTheory Filter
open scoped Topology RealInnerProductSpace
namespace Pphi2Clean.UpstreamLattice
open Pphi2Clean.Continuum Pphi2Clean.GaussianField

private abbrev Carrier := OptimalRegularityFourierCompletion 2
private abbrev μ := gaussianNoiseMeasure 1
private abbrev WickLp := Lp Carrier 2 μ

theorem gibbsActualFullWickCarrier_stronglyMeasurable
    (N j : ℕ) [NeZero N] (L mass s : ℝ) :
    StronglyMeasurable (gibbsActualFullWickCarrier N j L mass s) := by
  unfold gibbsActualFullWickCarrier
  apply stronglyMeasurable_nyquist_comp
  intro x
  apply Complex.continuous_ofReal.measurable.comp
  simp only [← eval_wick_eq_wickMonomial]
  exact (Wick.wick _ _).continuous.measurable.comp
    ((measurable_pi_apply _).comp (comap_measurable _))

theorem gibbsActualFullWickCarrier_site_memLp
    (N j : ℕ) [NeZero N] (L mass s : ℝ) (hL : 0 < L) (hm : 0 < mass) :
    MemLp (gibbsActualFullWickCarrier N j L mass s) 2 (gibbsActualSiteGaussian N L mass hL hm) := by
  apply (memLp_two_iff_integrable_sq_norm
    (gibbsActualFullWickCarrier_stronglyMeasurable N j L mass s).aestronglyMeasurable).2
  simp_rw [gibbsActualFullWickCarrier_norm_sq_eq_modes_sum]
  exact integrable_finsetSum _ fun q hq =>
    gibbsActualFullWickCarrier_coordinate_sq_integrable N j L mass s hL hm q hq

theorem gibbsActualSharedWickCarrier_memLp
    (N D j : ℕ) [NeZero N] (hD : 2 * D < N) (L mass s : ℝ)
    (hL : 0 < L) (hm : 0 < mass) :
    MemLp (gibbsActualFullWickCarrier N j L mass s ∘ gibbsOrientedSiteSample N D L mass) 2 μ := by
  have hmap : μ.map (gibbsOrientedSiteSample N D L mass) = gibbsActualSiteGaussian N L mass hL hm :=
    gibbsOrientedSiteSample_map N D hD L mass hL hm
  have h : MemLp (gibbsActualFullWickCarrier N j L mass s) 2
      (μ.map (gibbsOrientedSiteSample N D L mass)) := by
    rw [hmap]
    exact gibbsActualFullWickCarrier_site_memLp N j L mass s hL hm
  exact h.comp_of_map (gibbsOrientedSiteSample_measurable ..).aemeasurable

theorem gibbsActualSharedWickCarrier_factorial_norm
    (N D j : ℕ) [NeZero N] (hD : 2 * D < N) (L mass s : ℝ)
    (hL : 0 < L) (hm : 0 < mass) (hs : 0 < s) (hj : 0 < j)
    (F : WickLp) (hF : F =ᵐ[μ] gibbsActualFullWickCarrier N j L mass s ∘
      gibbsOrientedSiteSample N D L mass) :
    ‖F‖ ≤ Real.sqrt (gibbsHierarchyMomentConstant L mass s) ^ j * (j.factorial : ℝ) := by
  let T := gibbsOrientedSiteSample N D L mass
  let f := gibbsActualFullWickCarrier N j L mass s
  have hmap : μ.map (gibbsOrientedSiteSample N D L mass) = gibbsActualSiteGaussian N L mass hL hm :=
    gibbsOrientedSiteSample_map N D hD L mass hL hm
  have hint := (memLp_two_iff_integrable_sq_norm
    (gibbsActualFullWickCarrier_stronglyMeasurable N j L mass s).aestronglyMeasurable).1
    (gibbsActualFullWickCarrier_site_memLp N j L mass s hL hm)
  have hsq : ‖F‖ ^ 2 ≤ gibbsHierarchyMomentConstant L mass s ^ j * (j.factorial : ℝ) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have he : (∫ z, inner ℝ (F z) (F z) ∂μ) = ∫ z, ‖f (T z)‖ ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [hF] with z hz
      rw [hz, real_inner_self_eq_norm_sq]
      rfl
    have ht : Measurable T := gibbsOrientedSiteSample_measurable ..
    have hi : AEStronglyMeasurable (fun x => ‖f x‖ ^ 2) (μ.map T) := by
      change AEStronglyMeasurable (fun x => ‖f x‖ ^ 2) (μ.map (gibbsOrientedSiteSample N D L mass))
      rw [hmap]
      exact hint.aestronglyMeasurable
    rw [he, ← integral_map ht.aemeasurable hi]
    change (∫ x, ‖f x‖ ^ 2 ∂μ.map (gibbsOrientedSiteSample N D L mass)) ≤ _
    rw [hmap]
    exact gibbsActualWickHierarchy_factorial_moment N j L mass s hL hm hs hj
  have hA : 0 ≤ gibbsHierarchyMomentConstant L mass s := by
    have : 0 < min (1 : ℝ) s := lt_min zero_lt_one hs
    unfold gibbsHierarchyMomentConstant gibbsHierarchyShellConstant
    positivity
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, ← pow_mul, Nat.mul_comm j 2, pow_mul, Real.sq_sqrt hA]
  exact hsq

#print axioms gibbsActualSharedWickCarrier_memLp
#print axioms gibbsActualSharedWickCarrier_factorial_norm
end Pphi2Clean.UpstreamLattice
