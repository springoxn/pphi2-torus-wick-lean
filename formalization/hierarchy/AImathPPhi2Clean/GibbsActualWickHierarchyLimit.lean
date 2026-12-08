import AImathPPhi2Clean.GibbsActualWickHierarchy
import AImathPPhi2Clean.GibbsActualWickHierarchyLp

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Pphi2Clean.UpstreamLattice
open Pphi2Clean.Continuum Pphi2Clean.GaussianField

private abbrev Carrier := OptimalRegularityFourierCompletion 2
private abbrev Noise := ℕ → ℝ
private abbrev μ := gaussianNoiseMeasure 1
private abbrev Hierarchy := WickSequence Carrier
private abbrev WickLp := Lp Carrier 2 μ

local instance hierarchyLimitMeasurable : MeasurableSpace Hierarchy := borel _
local instance hierarchyLimitBorel : BorelSpace Hierarchy := ⟨rfl⟩

/-- The entire site Wick hierarchy converges in the factorially weighted
Sobolev sequence topology to the continuum Wick hierarchy under the Gibbs law. -/
theorem gibbsActualSiteWickHierarchy_tendsto
    (k : ℕ) (hk : 2 ≤ k) (he : Even k)
    (a : Fin (k+1) → ℝ) (ha : 0 < a (Fin.last k))
    (L mass s lam : ℝ) (hL : 0 < L) (hm : 0 < mass) (hs : 0 < s) (hlam : 0 < lam)
    (hweight : lam * Real.sqrt (gibbsHierarchyMomentConstant L mass s) < 1) :
    ∃ (G : ℕ → Lp ℝ 2 μ) (U : Lp ℝ 2 μ) (W : Lp Hierarchy 2 μ)
      (Y : ℕ → WickLp) (Z : ℕ → ℕ → WickLp),
      Tendsto G atTop (𝓝 U) ∧
      (∀ R, ⇑(G R) =ᵐ[μ] fun z => gibbsCanonicalTorusEnergy k R
        (fun i => a i.castSucc) (a (Fin.last k)) L mass (fun n => z (2*n))) ∧
      (∀ j, Tendsto (Z j) atTop (𝓝 (Y j))) ∧
      (∀ j R, ⇑(Z j R) =ᵐ[μ] gibbsContinuumWickCarrier (j+1) R L mass s) ∧
      (⇑(Y 0) =ᵐ[μ] gibbsSharedTorusField s L mass) ∧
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
  obtain ⟨hr, hb, _⟩ := gibbsSharedCutoffRadius_spec k
  have hD (n : ℕ) : 2 * D n < n+1 := by have := hb n; dsimp [D]; omega
  let f (n j : ℕ) := gibbsActualFullWickCarrier (n+1) (j+1) L mass s ∘
    gibbsOrientedSiteSample (n+1) (D n) L mass
  have hf (n j : ℕ) : MemLp (f n j) 2 μ :=
    gibbsActualSharedWickCarrier_memLp (n+1) (D n) (j+1) (hD n) L mass s hL hm
  let X (n j : ℕ) : WickLp := (hf n j).toLp (f n j)
  have hX (n j : ℕ) : ⇑(X n j) =ᵐ[μ] f n j := (hf n j).coeFn_toLp
  have hcoord (j : ℕ) : ∃ (Y : WickLp) (Z : ℕ → WickLp),
      Tendsto (fun n => X n j) atTop (𝓝 Y) ∧ Tendsto Z atTop (𝓝 Y) ∧
      ∀ R, ⇑(Z R) =ᵐ[μ] gibbsContinuumWickCarrier (j+1) R L mass s := by
    obtain ⟨F, Z, Y, hF, hZ, hFae, hcut⟩ :=
      gibbsActualFullWickCarrier_L2 (j+1) L mass s hL hm hs (by omega) D hD hr
    refine ⟨Y, Z, hF.congr' ?_, hZ, fun R => (hcut R).choose_spec.2.2⟩
    filter_upwards [hFae] with n hn
    exact Lp.ext (hn.trans (hX n j).symm)
  choose Y Z hXY hZY hZ using hcoord
  have hfirst : ⇑(Y 0) =ᵐ[μ] gibbsSharedTorusField s L mass := by
    have hfold (n : ℕ) : f n 0 = gibbsSharedLatticeField k n s L mass := by
      funext z
      simp [f, D, gibbsSharedLatticeField, gibbsActualFullWickCarrier,
        gibbsSiteNyquistLift, gibbsMaskedSiteTest_one]
    have hconv : TendstoInMeasure μ (fun n => f n 0) atTop (Y 0) :=
      TendstoInMeasure.congr (fun n => hX n 0) EventuallyEq.rfl
        (tendstoInMeasure_of_tendsto_Lp (hXY 0))
    simp_rw [hfold] at hconv
    exact tendstoInMeasure_ae_unique hconv (gibbsSharedNyquist_tendstoInMeasure k s L mass hs hL hm)
  have hbound (n j : ℕ) : ‖X n j‖ ≤
      Real.sqrt (gibbsHierarchyMomentConstant L mass s) ^ (j+1) * (j+1).factorial :=
    gibbsActualSharedWickCarrier_factorial_norm (n+1) (D n) (j+1) (hD n)
      L mass s hL hm hs (by omega) (X n j) (hX n j)
  obtain ⟨G, U, W, hGU, hG, hW, hsite, hi, hz, hj, hw, hlim⟩ :=
    gibbsActualSiteWickHierarchy_tendsto_of_factorial k hk he a ha L mass s lam
      (Real.sqrt (gibbsHierarchyMomentConstant L mass s)) hL hm hlam (Real.sqrt_nonneg _) hweight
      X Y (fun n j => hX n j) hbound hXY
  exact ⟨G, U, W, Y, Z, hGU, hG, hZY, hZ, hfirst, hW, hsite, hi, hz, hj, hw, hlim⟩

#print axioms gibbsActualSiteWickHierarchy_tendsto
end Pphi2Clean.UpstreamLattice
