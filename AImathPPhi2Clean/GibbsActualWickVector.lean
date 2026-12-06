import AImathPPhi2Clean.GibbsActualMeasureLimit
import AImathPPhi2Clean.GibbsActualWickFullL2
import AImathPPhi2Clean.GibbsWickFiniteFamily

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Pphi2Clean.UpstreamLattice
open Pphi2Clean.Continuum Pphi2Clean.GaussianField

private abbrev Carrier := OptimalRegularityFourierCompletion 2
private abbrev Noise := ℕ → ℝ
private abbrev μ := gaussianNoiseMeasure 1

/-- The finite family of actual site Wick lifts starts at degree one. -/
def gibbsActualSiteWickVector (N K : ℕ) [NeZero N] (L mass s : ℝ)
    (ω : WeakDual ℝ (FinLatticeField 2 N)) (i : Fin K) : Carrier :=
  gibbsActualFullWickCarrier N (i.val + 1) L mass s ω

theorem gibbsActualSiteWickVector_measurable (N K : ℕ) [NeZero N] (L mass s : ℝ) :
    Measurable (gibbsActualSiteWickVector N K L mass s) := by
  apply measurable_pi_iff.mpr
  intro i
  unfold gibbsActualSiteWickVector gibbsActualFullWickCarrier
  apply StronglyMeasurable.measurable
  apply stronglyMeasurable_nyquist_comp
  intro x
  apply Complex.continuous_ofReal.measurable.comp
  simp only [← eval_wick_eq_wickMonomial]
  exact (Wick.wick _ _).continuous.measurable.comp
    ((measurable_pi_apply _).comp (comap_measurable _))

/-- Spectrally cut off continuum Wick power in the weighted Fourier carrier. -/
def gibbsContinuumWickCarrier (j R : ℕ) (L mass s : ℝ) (z : Noise) : Carrier :=
  let p := torusIntegerFrequencyMode 2 R
  let c := ((L : ℂ)⁻¹ ^ 2 * ∑ i, ((torusMassSymbol 2 L mass (p i) : ℂ))⁻¹).re
  let Q := (Wick.wick c j).map Complex.ofRealHom
  ∑ q ∈ gibbsWickOutputBox j R, gibbsWickInsertMode s q
    (gibbsOutputModePolynomial p q j Q.coeff (fun i =>
      let r := gibbsNoiseRepresentative (p i)
      gibbsResolvedNoiseComplex (gibbsResolvedTorusAmplitude 2 L mass r) r
        (decide (r ≠ p i)) (fun m => z (2*m))))

private theorem fullWick_one (N : ℕ) [NeZero N] (L mass s : ℝ) :
    gibbsActualFullWickCarrier N 1 L mass s = gibbsSiteNyquistLift N s := by
  funext ω
  simp [gibbsActualFullWickCarrier, gibbsSiteNyquistLift, gibbsMaskedSiteTest_one]

/-- The joint Gaussian limit uses the same oriented noise as the lattice Gibbs energy. -/
theorem gibbsActualSharedWickVector_tendstoInMeasure (k K : ℕ) (L mass s : ℝ)
    (hL : 0 < L) (hm : 0 < mass) (hs : 0 < s) :
    ∃ Y : Noise → Fin K → Carrier, Measurable Y ∧
      TendstoInMeasure μ (fun n => gibbsActualSiteWickVector (n+1) K L mass s ∘
        gibbsOrientedSiteSample (n+1) (gibbsSharedCutoffRadius k n) L mass) atTop Y ∧
      ∀ i : Fin K,
        (i.val = 0 → (fun z => Y z i) =ᵐ[μ] gibbsSharedTorusField s L mass) ∧
        (0 < i.val → ∃ (Z : ℕ → Lp Carrier 2 μ) (F : Lp Carrier 2 μ),
          Tendsto Z atTop (𝓝 F) ∧ (⇑F =ᵐ[μ] fun z => Y z i) ∧
          ∀ R, ⇑(Z R) =ᵐ[μ] gibbsContinuumWickCarrier (i.val+1) R L mass s) := by
  classical
  let T (n : ℕ) := gibbsOrientedSiteSample (n+1) (gibbsSharedCutoffRadius k n) L mass
  obtain ⟨hGrow, hb, _⟩ := gibbsSharedCutoffRadius_spec k
  have hD (n : ℕ) : 2 * gibbsSharedCutoffRadius k n < n+1 := by have := hb n; omega
  have hcoord (i : Fin K) : ∃ y : Noise → Carrier, Measurable y ∧
      TendstoInMeasure μ (fun n z => gibbsActualSiteWickVector (n+1) K L mass s (T n z) i)
        atTop y ∧
      (i.val = 0 → y =ᵐ[μ] gibbsSharedTorusField s L mass) ∧
      (0 < i.val → ∃ (Z : ℕ → Lp Carrier 2 μ) (F : Lp Carrier 2 μ),
        Tendsto Z atTop (𝓝 F) ∧ (⇑F =ᵐ[μ] y) ∧
        ∀ R, ⇑(Z R) =ᵐ[μ] gibbsContinuumWickCarrier (i.val+1) R L mass s) := by
    by_cases hi : i.val = 0
    · have hy := gibbsSharedTorusField_aemeasurable k s L mass hs hL hm
      refine ⟨hy.mk _, hy.measurable_mk, ?_, fun _ => hy.ae_eq_mk.symm, fun h => by omega⟩
      simp only [gibbsActualSiteWickVector, hi, Nat.zero_add, fullWick_one]
      change TendstoInMeasure μ (gibbsSharedLatticeField k · s L mass) atTop (hy.mk _)
      exact TendstoInMeasure.congr_right hy.ae_eq_mk
        (gibbsSharedNyquist_tendstoInMeasure k s L mass hs hL hm)
    · obtain ⟨X, Z, F, hX, hZ, hXae, hcut⟩ := gibbsActualFullWickCarrier_L2
        (i.val+1) L mass s hL hm hs (by omega) (gibbsSharedCutoffRadius k) hD hGrow
      refine ⟨F, (Lp.stronglyMeasurable F).measurable, ?_, fun h => (hi h).elim,
        fun _ => ⟨Z, F, hZ, EventuallyEq.rfl, ?_⟩⟩
      · exact TendstoInMeasure.congr' hXae EventuallyEq.rfl (tendstoInMeasure_of_tendsto_Lp hX)
      · intro R
        obtain ⟨_, _, _, h⟩ := hcut R
        exact h
  choose y hy hc hzero hpos using hcoord
  refine ⟨fun z i => y i z, measurable_pi_iff.mpr hy, ?_, fun i => ⟨hzero i, hpos i⟩⟩
  exact tendstoInMeasure_pi_of_forall hc

#print axioms gibbsActualSharedWickVector_tendstoInMeasure
end Pphi2Clean.UpstreamLattice
