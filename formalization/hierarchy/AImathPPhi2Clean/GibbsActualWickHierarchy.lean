import AImathPPhi2Clean.GibbsActualWickVector
import AImathPPhi2Clean.GibbsActualWickHierarchyLp
import AImathPPhi2Clean.GibbsWickHierarchyRealize

noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal

namespace Pphi2Clean.UpstreamLattice
open Pphi2Clean.Continuum Pphi2Clean.GaussianField

private abbrev Carrier := OptimalRegularityFourierCompletion 2
private abbrev Noise := ℕ → ℝ
private abbrev μ := gaussianNoiseMeasure 1
private abbrev Hierarchy := WickSequence Carrier
private abbrev WickLp := Lp Carrier 2 μ
local instance siteHierarchySeparable : TopologicalSpace.SeparableSpace Carrier := by
  letI : Pphi2Clean.ArbitraryDim.Parameters := ⟨2, by decide, 3, by norm_num, 1, by norm_num⟩
  exact Pphi2Clean.ArbitraryDimGaussian.targetCompletion_separableSpace

local instance siteHierarchyMeasurable : MeasurableSpace Hierarchy := borel _
local instance siteHierarchyBorel : BorelSpace Hierarchy := ⟨rfl⟩

/-- The factorially weighted sequence of symmetric site Wick lifts. -/
def gibbsActualSiteWickHierarchy (N : ℕ) [NeZero N] (L mass s lam : ℝ)
    (ω : WeakDual ℝ (FinLatticeField 2 N)) : Hierarchy :=
  wickSequenceRealize (fun ω j => wickFactorialWeight lam j •
    gibbsActualFullWickCarrier N (j+1) L mass s ω) ω

theorem gibbsActualSiteWickHierarchy_measurable (N : ℕ) [NeZero N] (L mass s lam : ℝ) :
    Measurable (gibbsActualSiteWickHierarchy N L mass s lam) := by
  apply wickSequenceRealize_measurable
  intro j
  change StronglyMeasurable (wickFactorialWeight lam j • gibbsActualFullWickCarrier N (j+1) L mass s)
  apply StronglyMeasurable.const_smul _
  unfold gibbsActualFullWickCarrier
  apply stronglyMeasurable_nyquist_comp
  intro x
  apply Complex.continuous_ofReal.measurable.comp
  simp only [← eval_wick_eq_wickMonomial]
  exact (Wick.wick _ _).continuous.measurable.comp
    ((measurable_pi_apply _).comp (comap_measurable _))

private theorem gibbsTiltLaw_congr_observable {E : Type*} [MeasurableSpace E]
    {w : Noise → ℝ} {X Y : Noise → E} (hX : Measurable X) (hY : Measurable Y)
    (hi : Integrable w μ) (hn : ∀ z, 0 ≤ w z) (hz : 0 < ∫ z, w z ∂μ)
    (h : X =ᵐ[μ] Y) : gibbsTiltLaw μ w X hX hi hn hz = gibbsTiltLaw μ w Y hY hi hn hz := by
  apply ProbabilityMeasure.toMeasure_injective
  change (ENNReal.ofReal (∫ z, w z ∂μ))⁻¹ •
    (μ.withDensity (fun z => ENNReal.ofReal (w z))).map X =
    (ENNReal.ofReal (∫ z, w z ∂μ))⁻¹ •
    (μ.withDensity (fun z => ENNReal.ofReal (w z))).map Y
  rw [Measure.map_congr ((withDensity_absolutelyContinuous μ _).ae_eq h)]

set_option maxHeartbeats 1000000 in
/-- The common-space factorial estimate and coordinate limits imply weak
convergence for the pushforward of the actual site law. -/
theorem gibbsActualSiteWickHierarchy_tendsto_of_factorial
    (k : ℕ) (hk : 2 ≤ k) (he : Even k)
    (a : Fin (k+1) → ℝ) (ha : 0 < a (Fin.last k))
    (L mass s lam C : ℝ) (hL : 0 < L) (hm : 0 < mass)
    (hlam : 0 < lam) (hC : 0 ≤ C) (hLC : lam * C < 1)
    (X : ℕ → ℕ → WickLp) (Y : ℕ → WickLp)
    (hXae : ∀ n j, X n j =ᵐ[μ] fun z => gibbsActualFullWickCarrier (n+1) (j+1) L mass s
      (gibbsOrientedSiteSample (n+1) (gibbsSharedCutoffRadius k n) L mass z))
    (hXbound : ∀ n j, ‖X n j‖ ≤ C ^ (j+1) * (j+1).factorial)
    (hXlim : ∀ j, Tendsto (fun n => X n j) atTop (𝓝 (Y j))) :
    ∃ (G : ℕ → Lp ℝ 2 μ) (U : Lp ℝ 2 μ) (W : Lp Hierarchy 2 μ),
      Tendsto G atTop (𝓝 U) ∧
      (∀ R, ⇑(G R) =ᵐ[μ] fun z => gibbsCanonicalTorusEnergy k R
        (fun i => a i.castSucc) (a (Fin.last k)) L mass (fun n => z (2*n))) ∧
      (∀ j, wickSequenceProject j W = wickFactorialWeight lam j • Y j) ∧
      (∀ n, ∀ᵐ ω ∂gibbsActualSiteGaussian (n+1) L mass hL hm, ∀ j,
        gibbsActualSiteWickHierarchy (n+1) L mass s lam ω j = wickFactorialWeight lam j •
          gibbsActualFullWickCarrier (n+1) (j+1) L mass s ω) ∧
      ∃ (hi : ∀ n, Integrable (gibbsActualSiteWeight (n+1) k a L mass)
          (gibbsActualSiteGaussian (n+1) L mass hL hm))
        (hz : ∀ n, 0 < ∫ ω, gibbsActualSiteWeight (n+1) k a L mass ω
          ∂gibbsActualSiteGaussian (n+1) L mass hL hm)
        (hj : Integrable (fun z => Real.exp (-U z)) μ)
        (hw : 0 < ∫ z, Real.exp (-U z) ∂μ),
      Tendsto (fun n => (gibbsActualSiteLaw (n+1) k a L mass hL hm (hi n) (hz n)).map
        (gibbsActualSiteWickHierarchy (n+1) L mass s lam)) atTop
        (𝓝 (gibbsTiltLaw μ (fun z => Real.exp (-U z)) W (Lp.stronglyMeasurable W).measurable
          hj (fun _ => (Real.exp_pos _).le) hw)) := by
  let D := gibbsSharedCutoffRadius k
  let T (n : ℕ) := gibbsOrientedSiteSample (n+1) (D n) L mass
  let F (n : ℕ) := gibbsActualSiteWickHierarchy (n+1) L mass s lam
  let w (n : ℕ) := gibbsActualSiteWeight (n+1) k a L mass
  have hT (n : ℕ) : Measurable (T n) := gibbsOrientedSiteSample_measurable ..
  have hF (n : ℕ) : Measurable (F n) := gibbsActualSiteWickHierarchy_measurable ..
  have hwM (n : ℕ) : Measurable (w n) := gibbsActualSiteWeight_measurable ..
  obtain ⟨hr, hb, hd⟩ := gibbsSharedCutoffRadius_spec k
  have hD (n : ℕ) : 2 * D n < n+1 := by have := hb n; dsimp [D]; omega
  have hmap (n : ℕ) : μ.map (T n) = gibbsActualSiteGaussian (n+1) L mass hL hm :=
    gibbsOrientedSiteSample_map (n+1) (D n) (hD n) L mass hL hm
  obtain ⟨S, W, hSW, hS, hW⟩ := wickSequence_factorial_assembly hlam hC hLC hXbound hXlim
  have hSae (n : ℕ) : F n ∘ T n =ᵐ[μ] S n := by
    apply wickSequenceRealize_ae_eq
    intro j
    exact wickSequenceProject_ae_weight (S n) (X n j) j _ (hS n j) (hXae n j)
  have hsite (n : ℕ) : ∀ᵐ ω ∂gibbsActualSiteGaussian (n+1) L mass hL hm, ∀ j,
      F n ω j = wickFactorialWeight lam j • gibbsActualFullWickCarrier (n+1) (j+1) L mass s ω := by
    apply ae_all_iff.mpr
    intro j
    rw [← hmap n]
    apply (ae_map_iff (hT n).aemeasurable ?_).2
    · filter_upwards [hSae n, wickSequenceProject_ae_weight (S n) (X n j) j _ (hS n j) (hXae n j)] with z hz hc
      simpa only [Function.comp_apply] using (congrArg (fun y : Hierarchy => y j) hz).trans hc
    · have hXj : Measurable (fun ω => F n ω j) :=
        (lp.evalCLM ℝ (fun _ : ℕ => Carrier) 2 j).continuous.measurable.comp (hF n)
      have hYj : Measurable (fun ω => wickFactorialWeight lam j •
          gibbsActualFullWickCarrier (n+1) (j+1) L mass s ω) :=
        (continuous_const_smul (wickFactorialWeight lam j) : Continuous (fun x : Carrier => _ • x)).measurable.comp
          (gibbsActualFullWickCarrier_stronglyMeasurable (n+1) (j+1) L mass s).measurable
      exact hXj.stronglyMeasurable.measurableSet_eq_fun hYj.stronglyMeasurable
  obtain ⟨H, G, U, hH, hG, hHe, hGe⟩ := gibbsActualSharedEnergy_L2 k hk a L mass hL hm D hr hb hd
  let V (n : ℕ) (z : Noise) := gibbsMaskedPolynomialEnergy (n+1) k
    (fun i => a i.castSucc) (a (Fin.last k)) L mass 1 (T n z)
  have hV (n : ℕ) : Measurable (V n) :=
    (gibbsMaskedPolynomialEnergy_measurable ..).comp (hT n)
  have hVU : TendstoInMeasure μ V atTop U :=
    TendstoInMeasure.congr hHe EventuallyEq.rfl (tendstoInMeasure_of_tendsto_Lp hH)
  have hui := gibbsActualSharedWeight_uniformIntegrable k hk he a ha L mass hL hm D hD
  obtain ⟨hi, hj, hz, hw, ht⟩ := wickSequence_gibbsTilt_tendsto hSW hV
    (Lp.stronglyMeasurable U).measurable hVU hui
  have hsi (n : ℕ) : Integrable (w n) (gibbsActualSiteGaussian (n+1) L mass hL hm) := by
    rw [← hmap n]
    exact (integrable_map_measure (hwM n).aestronglyMeasurable (hT n).aemeasurable).mpr (hi n)
  have hsz (n : ℕ) : 0 < ∫ ω, w n ω ∂gibbsActualSiteGaussian (n+1) L mass hL hm := by
    rw [← hmap n, integral_map (hT n).aemeasurable (hwM n).aestronglyMeasurable]
    exact hz n
  refine ⟨G, U, W, hG, hGe, hW, hsite, hsi, hsz, hj, hw, ?_⟩
  have hEq (n : ℕ) :
      (gibbsActualSiteLaw (n+1) k a L mass hL hm (hsi n) (hsz n)).map (F n) =
      gibbsTiltLaw μ (fun z => Real.exp (-V n z)) (S n) (Lp.stronglyMeasurable (S n)).measurable
        (hi n) (fun _ => (Real.exp_pos _).le) (hz n) := by
    trans gibbsTiltLaw (gibbsActualSiteGaussian (n+1) L mass hL hm)
      (w n) (F n) (hF n) (hsi n) (fun _ => (Real.exp_pos _).le) (hsz n)
    · exact gibbsTiltLaw_id_map _ _ _ (hF n) (hsi n) (fun _ => (Real.exp_pos _).le) (hsz n)
    have hnat := gibbsTiltLaw_map μ (T n) (hT n) (w n) (hwM n) (F n) (hF n)
      (hi n) (by rw [hmap n]; exact hsi n) (fun _ => (Real.exp_pos _).le) (hz n)
      (by rw [hmap n]; exact hsz n)
    simp only [hmap n] at hnat
    exact hnat.symm.trans (gibbsTiltLaw_congr_observable ((hF n).comp (hT n))
      (Lp.stronglyMeasurable (S n)).measurable (hi n) (fun _ => (Real.exp_pos _).le) (hz n) (hSae n))
  change Tendsto (fun n => (gibbsActualSiteLaw (n+1) k a L mass hL hm (hsi n) (hsz n)).map (F n)) atTop _
  rw [funext hEq]
  exact ht

#print axioms gibbsActualSiteWickHierarchy_measurable
#print axioms gibbsActualSiteWickHierarchy_tendsto_of_factorial
end Pphi2Clean.UpstreamLattice
