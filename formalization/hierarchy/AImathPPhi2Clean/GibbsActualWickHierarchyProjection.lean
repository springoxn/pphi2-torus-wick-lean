import AImathPPhi2Clean.GibbsActualWickHierarchyLimit

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Pphi2Clean.UpstreamLattice
open Pphi2Clean.Continuum
private abbrev Carrier := OptimalRegularityFourierCompletion 2
private abbrev Hierarchy := WickSequence Carrier
local instance hierarchyProjectionSeparable : TopologicalSpace.SeparableSpace Carrier := by
  letI : Pphi2Clean.ArbitraryDim.Parameters := ⟨2, by decide, 3, by norm_num, 1, by norm_num⟩
  exact Pphi2Clean.ArbitraryDimGaussian.targetCompletion_separableSpace
local instance hierarchyProjectionMeasurable : MeasurableSpace Hierarchy := borel _
local instance hierarchyProjectionBorel : BorelSpace Hierarchy := ⟨rfl⟩

/-- Recover the unscaled first `K` coordinates in the weighted representation. -/
def gibbsWickHierarchyProject (K : ℕ) (lam : ℝ) (x : Hierarchy) (i : Fin K) : Carrier :=
  (wickFactorialWeight lam i.val)⁻¹ • x i.val

theorem gibbsWickHierarchyProject_continuous (K : ℕ) (lam : ℝ) :
    Continuous (gibbsWickHierarchyProject K lam) :=
  continuous_pi fun i =>
    (continuous_const_smul (wickFactorialWeight lam i.val)⁻¹ : Continuous (fun y : Carrier => _ • y)).comp
      (lp.evalCLM ℝ (fun _ : ℕ => Carrier) 2 i.val).continuous

theorem gibbsWickHierarchyProject_eq {lam : ℝ} (hlam : 0 < lam) (K : ℕ) (x : Hierarchy)
    (y : ℕ → Carrier) (h : ∀ j, x j = wickFactorialWeight lam j • y j) :
    gibbsWickHierarchyProject K lam x = fun i => y i.val := by
  funext i
  have hw : 0 < wickFactorialWeight lam i.val := by unfold wickFactorialWeight; positivity
  simp [gibbsWickHierarchyProject, h, smul_smul, hw.ne']

/-- Finite Wick vectors are continuous images of a weakly convergent hierarchy. -/
theorem gibbsWickHierarchyProject_tendsto (K : ℕ) (lam : ℝ)
    {P : ℕ → ProbabilityMeasure Hierarchy} {Q : ProbabilityMeasure Hierarchy}
    (h : Tendsto P atTop (𝓝 Q)) :
    Tendsto (fun n => (P n).map (gibbsWickHierarchyProject K lam)) atTop
      (𝓝 (Q.map (gibbsWickHierarchyProject K lam))) :=
  ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous P Q h
    (gibbsWickHierarchyProject_continuous K lam)

#print axioms gibbsWickHierarchyProject_eq
#print axioms gibbsWickHierarchyProject_tendsto
end Pphi2Clean.UpstreamLattice
