import AImathPPhi2Clean.GibbsActualWickHierarchyProjection

noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal
namespace Pphi2Clean.UpstreamLattice
open Pphi2Clean.Continuum
private abbrev Carrier := OptimalRegularityFourierCompletion 2
private abbrev Hierarchy := WickSequence Carrier
local instance hierarchyMarginalsSeparable : TopologicalSpace.SeparableSpace Carrier := by
  letI : Pphi2Clean.ArbitraryDim.Parameters := ⟨2, by decide, 3, by norm_num, 1, by norm_num⟩
  exact Pphi2Clean.ArbitraryDimGaussian.targetCompletion_separableSpace
local instance hierarchyMarginalsMeasurable : MeasurableSpace Hierarchy := borel _
local instance hierarchyMarginalsBorel : BorelSpace Hierarchy := ⟨rfl⟩

/-- The finite projections of the hierarchy laws are the original site Wick laws. -/
theorem gibbsActualSiteWickHierarchy_project_map
    (N k K : ℕ) [NeZero N] (a : Fin (k+1) → ℝ) (L mass s lam : ℝ)
    (hL : 0 < L) (hm : 0 < mass) (hlam : 0 < lam)
    (hi : Integrable (gibbsActualSiteWeight N k a L mass) (gibbsActualSiteGaussian N L mass hL hm))
    (hz : 0 < ∫ ω, gibbsActualSiteWeight N k a L mass ω ∂gibbsActualSiteGaussian N L mass hL hm)
    (hcoord : ∀ᵐ ω ∂gibbsActualSiteGaussian N L mass hL hm, ∀ j,
      gibbsActualSiteWickHierarchy N L mass s lam ω j = wickFactorialWeight lam j •
        gibbsActualFullWickCarrier N (j+1) L mass s ω) :
    ((gibbsActualSiteLaw N k a L mass hL hm hi hz).map (gibbsActualSiteWickHierarchy N L mass s lam)).map
      (gibbsWickHierarchyProject K lam) =
    (gibbsActualSiteLaw N k a L mass hL hm hi hz).map (gibbsActualSiteWickVector N K L mass s) := by
  let μ := gibbsActualSiteGaussian N L mass hL hm
  let ν := gibbsActualSiteLaw N k a L mass hL hm hi hz
  let w := gibbsActualSiteWeight N k a L mass
  have hac : (ν : Measure _) ≪ μ := by
    change (ENNReal.ofReal (∫ x, w x ∂μ))⁻¹ •
      (μ.withDensity (fun x => ENNReal.ofReal (w x))).map id ≪ μ
    rw [Measure.map_id]
    exact Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous μ _)
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (gibbsWickHierarchyProject_continuous K lam).measurable
    (gibbsActualSiteWickHierarchy_measurable N L mass s lam)]
  apply Measure.map_congr
  filter_upwards [hac.ae_le hcoord] with ω hω
  exact gibbsWickHierarchyProject_eq hlam K _ _ hω

#print axioms gibbsActualSiteWickHierarchy_project_map
end Pphi2Clean.UpstreamLattice
