import AImathPPhi2Clean.GibbsSharedNyquistConvergence
import AImathPPhi2Clean.GibbsActualWeightUI
import AImathPPhi2Clean.GibbsEnergyTilt

noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal

namespace Pphi2Clean

theorem gibbsWithDensity_map {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (μ : Measure Ω) (T : Ω → S) (hT : Measurable T)
    (w : S → ℝ≥0∞) (hw : Measurable w) :
    (μ.withDensity (w ∘ T)).map T = (μ.map T).withDensity w := by
  ext A hA
  rw [Measure.map_apply hT hA, withDensity_apply _ (hT hA), withDensity_apply _ hA]
  exact (setLIntegral_map hA hw hT).symm

theorem gibbsTiltLaw_map {Ω S E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace E]
    (μ : Measure Ω) (T : Ω → S) (hT : Measurable T)
    (w : S → ℝ) (hw : Measurable w) (X : S → E) (hX : Measurable X)
    (hi : Integrable (w ∘ T) μ) (hj : Integrable w (μ.map T))
    (hn : ∀ x, 0 ≤ w x) (hz : 0 < ∫ z, w (T z) ∂μ)
    (hz' : 0 < ∫ x, w x ∂μ.map T) :
    gibbsTiltLaw μ (w ∘ T) (X ∘ T) (hX.comp hT) hi (fun z => hn (T z)) hz =
      gibbsTiltLaw (μ.map T) w X hX hj hn hz' := by
  apply ProbabilityMeasure.toMeasure_injective
  change (ENNReal.ofReal (∫ z, w (T z) ∂μ))⁻¹ •
      (μ.withDensity (fun z => ENNReal.ofReal (w (T z)))).map (X ∘ T) =
    (ENNReal.ofReal (∫ x, w x ∂μ.map T))⁻¹ •
      ((μ.map T).withDensity (fun x => ENNReal.ofReal (w x))).map X
  rw [integral_map hT.aemeasurable hw.stronglyMeasurable.aestronglyMeasurable]
  rw [← Measure.map_map hX hT]
  exact congrArg
    (fun ν : Measure S => (ENNReal.ofReal (∫ z, w (T z) ∂μ))⁻¹ • ν.map X)
    (gibbsWithDensity_map μ T hT (fun x => ENNReal.ofReal (w x)) hw.ennreal_ofReal)

theorem gibbsTiltLaw_id_map {S E : Type*} [MeasurableSpace S] [MeasurableSpace E]
    (μ : Measure S) (w : S → ℝ) (X : S → E) (hX : Measurable X)
    (hi : Integrable w μ) (hn : ∀ x, 0 ≤ w x) (hz : 0 < ∫ x, w x ∂μ) :
    (gibbsTiltLaw μ w id measurable_id hi hn hz).map X =
      gibbsTiltLaw μ w X hX hi hn hz := by
  apply ProbabilityMeasure.toMeasure_injective
  change (((ENNReal.ofReal (∫ x, w x ∂μ))⁻¹ •
      (μ.withDensity (fun x => ENNReal.ofReal (w x))).map id).map X) = _
  rw [Measure.map_smul (hf := hX.aemeasurable), Measure.map_id]
  rfl

end Pphi2Clean

namespace Pphi2Clean.UpstreamLattice
open Pphi2Clean.Continuum Pphi2Clean.GaussianField

theorem gibbsSiteNyquistLift_stronglyMeasurable (N : ℕ) [NeZero N] (s : ℝ) :
    StronglyMeasurable (gibbsSiteNyquistLift N s) := by
  classical
  let F (ω : WeakDual ℝ (FinLatticeField 2 N)) : OptimalRegularityFourierCompletion 2 :=
    ∑ q ∈ symmetricNyquistModes 2 N, lp.single 2 q (gibbsSiteNyquistLift N s ω q)
  have hF : StronglyMeasurable F :=
    Finset.stronglyMeasurable_fun_sum (symmetricNyquistModes 2 N) (fun q _ =>
      (lp.isometry_single (p := 2) (E := fun _ : Fin 2 → ℤ => ℂ) q).continuous.comp_stronglyMeasurable
        (gibbsSiteNyquistLift_coordinate_measurable N s q).stronglyMeasurable)
  have he : F = gibbsSiteNyquistLift N s := by
    funext ω
    apply lp.ext
    funext q
    dsimp only [F]
    rw [lp.coeFn_sum]
    by_cases hq : q ∈ symmetricNyquistModes 2 N
    · simp [hq]
    · have hz : gibbsSiteNyquistLift N s ω q = 0 := by
        simp [gibbsSiteNyquistLift, symmetricNyquistLatticeFourierCarrierLift,
          optimalRegularityFourierEmbedding, optimalRegularityWeightedCoefficients,
          symmetricNyquistSplitCoefficients, hq]
      simp [hq, hz]
  exact he ▸ hF

theorem gibbsSiteNyquistLift_measurable (N : ℕ) [NeZero N] (s : ℝ) :
    Measurable (gibbsSiteNyquistLift N s) :=
  (gibbsSiteNyquistLift_stronglyMeasurable N s).measurable

theorem gibbsSharedLatticeField_measurable (k n : ℕ) (s L mass : ℝ) :
    Measurable (gibbsSharedLatticeField k n s L mass) :=
  (gibbsSiteNyquistLift_measurable (n+1) s).comp
    (gibbsOrientedSiteSample_measurable (n+1) (gibbsSharedCutoffRadius k n) L mass)

/-- The finite periodic Gaussian measure, defined directly by its covariance. -/
def gibbsActualSiteGaussian (N : ℕ) [NeZero N] (L mass : ℝ)
    (hL : 0 < L) (hm : 0 < mass) : Measure (WeakDual ℝ (FinLatticeField 2 N)) :=
  finiteCovarianceGaussianMeasure (latticeCovarianceGJ 2 N (L / (N : ℝ)) mass
    (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm)

def gibbsActualSiteWeight (N k : ℕ) [NeZero N] (a : Fin (k+1) → ℝ)
    (L mass : ℝ) (ω : WeakDual ℝ (FinLatticeField 2 N)) : ℝ :=
  Real.exp (-gibbsMaskedPolynomialEnergy N k (fun i => a i.castSucc)
    (a (Fin.last k)) L mass 1 ω)

theorem gibbsActualSiteWeight_measurable (N k : ℕ) [NeZero N]
    (a : Fin (k+1) → ℝ) (L mass : ℝ) :
    Measurable (gibbsActualSiteWeight N k a L mass) :=
  (gibbsMaskedPolynomialEnergy_measurable ..).neg.exp

/-- The normalized actual lattice Gibbs measure, before any Fourier lift. -/
def gibbsActualSiteLaw (N k : ℕ) [NeZero N] (a : Fin (k+1) → ℝ)
    (L mass : ℝ) (hL : 0 < L) (hm : 0 < mass)
    (hi : Integrable (gibbsActualSiteWeight N k a L mass)
      (gibbsActualSiteGaussian N L mass hL hm))
    (hz : 0 < ∫ ω, gibbsActualSiteWeight N k a L mass ω
      ∂gibbsActualSiteGaussian N L mass hL hm) :
    ProbabilityMeasure (WeakDual ℝ (FinLatticeField 2 N)) :=
  gibbsTiltLaw (gibbsActualSiteGaussian N L mass hL hm)
    (gibbsActualSiteWeight N k a L mass) id measurable_id hi
    (fun _ => (Real.exp_pos _).le) hz

/-- Actual lattice energies and fields, with the continuum energy identified by
its canonical spectral approximants, yield normalized weak convergence. -/
theorem gibbsActualSharedTilt_tendsto (k : ℕ) (hk : 2 ≤ k) (he : Even k)
    (a : Fin (k+1) → ℝ) (ha : 0 < a (Fin.last k))
    (s L mass : ℝ) (hs : 0 < s) (hL : 0 < L) (hm : 0 < mass) :
    ∃ (G : ℕ → Lp ℝ 2 (gaussianNoiseMeasure 1))
      (U : Lp ℝ 2 (gaussianNoiseMeasure 1))
      (Y : (ℕ → ℝ) → OptimalRegularityFourierCompletion 2)
      (hY : Measurable Y),
      Y =ᵐ[gaussianNoiseMeasure 1] gibbsSharedTorusField s L mass ∧
      Tendsto G atTop (𝓝 U) ∧
      (∀ R, ⇑(G R) =ᵐ[gaussianNoiseMeasure 1] fun z =>
        gibbsCanonicalTorusEnergy k R (fun i => a i.castSucc) (a (Fin.last k)) L mass
          (fun n => z (2*n))) ∧
      ∃ (hi : ∀ n, Integrable
          (gibbsActualSharedWeight k a L mass (gibbsSharedCutoffRadius k) n)
          (gaussianNoiseMeasure 1))
        (hj : Integrable (fun z => Real.exp (-U z)) (gaussianNoiseMeasure 1))
        (hz : ∀ n, 0 < ∫ z, gibbsActualSharedWeight k a L mass
          (gibbsSharedCutoffRadius k) n z ∂gaussianNoiseMeasure 1)
        (hw : 0 < ∫ z, Real.exp (-U z) ∂gaussianNoiseMeasure 1),
      Tendsto (fun n => gibbsTiltLaw (gaussianNoiseMeasure 1)
        (gibbsActualSharedWeight k a L mass (gibbsSharedCutoffRadius k) n)
        (gibbsSharedLatticeField k n s L mass)
        (gibbsSharedLatticeField_measurable k n s L mass) (hi n)
        (fun _ => (Real.exp_pos _).le) (hz n)) atTop
        (𝓝 (gibbsTiltLaw (gaussianNoiseMeasure 1) (fun z => Real.exp (-U z))
          Y hY hj (fun _ => (Real.exp_pos _).le) hw)) := by
  let μ := gaussianNoiseMeasure 1
  let r := gibbsSharedCutoffRadius k
  obtain ⟨hr, hb, hd⟩ := gibbsSharedCutoffRadius_spec k
  obtain ⟨H, G, U, hH, hG, hHe, hGe⟩ :=
    gibbsActualSharedEnergy_L2 k hk a L mass hL hm r hr hb hd
  let V (n : ℕ) (z : ℕ → ℝ) := gibbsMaskedPolynomialEnergy (n+1) k
    (fun i => a i.castSucc) (a (Fin.last k)) L mass 1
    (gibbsOrientedSiteSample (n+1) (r n) L mass z)
  have hV (n : ℕ) : Measurable (V n) :=
    (gibbsMaskedPolynomialEnergy_measurable ..).comp (gibbsOrientedSiteSample_measurable ..)
  have hVU : TendstoInMeasure μ V atTop U :=
    TendstoInMeasure.congr hHe (EventuallyEq.refl _ _) (tendstoInMeasure_of_tendsto_Lp hH)
  have hy := gibbsSharedTorusField_aemeasurable k s L mass hs hL hm
  let Y := hy.mk (gibbsSharedTorusField s L mass)
  have hY : Measurable Y := hy.measurable_mk
  have hYe : Y =ᵐ[μ] gibbsSharedTorusField s L mass := hy.ae_eq_mk.symm
  have hXY : TendstoInMeasure μ (gibbsSharedLatticeField k · s L mass) atTop Y :=
    TendstoInMeasure.congr (fun _ => EventuallyEq.refl _ _) hYe.symm
      (gibbsSharedNyquist_tendstoInMeasure k s L mass hs hL hm)
  have hN (n : ℕ) : 2 * r n < n+1 := by
    have h : 4 * r n < n+1 := hb n
    omega
  have hui := gibbsActualSharedWeight_uniformIntegrable k hk he a ha L mass hL hm r hN
  obtain ⟨hi, hj, hz, hw, ht⟩ := gibbsEnergyTiltLaw_tendsto
    (gibbsSharedLatticeField_measurable k · s L mass) hY hV
    (Lp.stronglyMeasurable U).measurable hXY hVU hui
  exact ⟨G, U, Y, hY, hYe, hG, hGe, hi, hj, hz, hw, ht⟩

/-- The actual normalized site Gibbs measures, pushed through the symmetric
Nyquist lift, converge along every mesh size on the common H^{-s} carrier. -/
theorem gibbsActualSiteLaw_nyquist_tendsto (k : ℕ) (hk : 2 ≤ k) (he : Even k)
    (a : Fin (k+1) → ℝ) (ha : 0 < a (Fin.last k))
    (s L mass : ℝ) (hs : 0 < s) (hL : 0 < L) (hm : 0 < mass) :
    ∃ (G : ℕ → Lp ℝ 2 (gaussianNoiseMeasure 1))
      (U : Lp ℝ 2 (gaussianNoiseMeasure 1))
      (Y : (ℕ → ℝ) → OptimalRegularityFourierCompletion 2)
      (hY : Measurable Y),
      Y =ᵐ[gaussianNoiseMeasure 1] gibbsSharedTorusField s L mass ∧
      Tendsto G atTop (𝓝 U) ∧
      (∀ R, ⇑(G R) =ᵐ[gaussianNoiseMeasure 1] fun z =>
        gibbsCanonicalTorusEnergy k R (fun i => a i.castSucc) (a (Fin.last k)) L mass
          (fun n => z (2*n))) ∧
      ∃ (hi : ∀ n, Integrable (gibbsActualSiteWeight (n+1) k a L mass)
          (gibbsActualSiteGaussian (n+1) L mass hL hm))
        (hz : ∀ n, 0 < ∫ ω, gibbsActualSiteWeight (n+1) k a L mass ω
          ∂gibbsActualSiteGaussian (n+1) L mass hL hm)
        (hj : Integrable (fun z => Real.exp (-U z)) (gaussianNoiseMeasure 1))
        (hw : 0 < ∫ z, Real.exp (-U z) ∂gaussianNoiseMeasure 1),
      Tendsto (fun n =>
        (gibbsActualSiteLaw (n+1) k a L mass hL hm (hi n) (hz n)).map
          (gibbsSiteNyquistLift (n+1) s)) atTop
        (𝓝 (gibbsTiltLaw (gaussianNoiseMeasure 1) (fun z => Real.exp (-U z))
          Y hY hj (fun _ => (Real.exp_pos _).le) hw)) := by
  obtain ⟨G, U, Y, hY, hYe, hG, hGe, hi, hj, hz, hw, ht⟩ :=
    gibbsActualSharedTilt_tendsto k hk he a ha s L mass hs hL hm
  let μ := gaussianNoiseMeasure 1
  let T (n : ℕ) := gibbsOrientedSiteSample (n+1) (gibbsSharedCutoffRadius k n) L mass
  have hT (n : ℕ) : Measurable (T n) := gibbsOrientedSiteSample_measurable ..
  have hmap (n : ℕ) : μ.map (T n) = gibbsActualSiteGaussian (n+1) L mass hL hm := by
    obtain ⟨_, hb, _⟩ := gibbsSharedCutoffRadius_spec k
    exact gibbsOrientedSiteSample_map (n+1) (gibbsSharedCutoffRadius k n)
      (by have h := hb n; omega) L mass hL hm
  have hsi (n : ℕ) : Integrable (gibbsActualSiteWeight (n+1) k a L mass)
      (gibbsActualSiteGaussian (n+1) L mass hL hm) := by
    rw [← hmap n]
    exact (integrable_map_measure
      (gibbsActualSiteWeight_measurable ..).aestronglyMeasurable
      (hT n).aemeasurable).mpr (hi n)
  have hsz (n : ℕ) : 0 < ∫ ω, gibbsActualSiteWeight (n+1) k a L mass ω
      ∂gibbsActualSiteGaussian (n+1) L mass hL hm := by
    rw [← hmap n, integral_map (hT n).aemeasurable
      (gibbsActualSiteWeight_measurable ..).aestronglyMeasurable]
    exact hz n
  refine ⟨G, U, Y, hY, hYe, hG, hGe, hsi, hsz, hj, hw, ?_⟩
  have hEq (n : ℕ) :
      (gibbsActualSiteLaw (n+1) k a L mass hL hm (hsi n) (hsz n)).map
        (gibbsSiteNyquistLift (n+1) s) =
      gibbsTiltLaw μ (gibbsActualSharedWeight k a L mass (gibbsSharedCutoffRadius k) n)
        (gibbsSharedLatticeField k n s L mass)
        (gibbsSharedLatticeField_measurable k n s L mass) (hi n)
        (fun _ => (Real.exp_pos _).le) (hz n) := by
    trans gibbsTiltLaw (gibbsActualSiteGaussian (n+1) L mass hL hm)
      (gibbsActualSiteWeight (n+1) k a L mass) (gibbsSiteNyquistLift (n+1) s)
      (gibbsSiteNyquistLift_measurable ..) (hsi n)
      (fun _ => (Real.exp_pos _).le) (hsz n)
    · exact gibbsTiltLaw_id_map _ _ _ (gibbsSiteNyquistLift_measurable ..)
        (hsi n) (fun _ => (Real.exp_pos _).le) (hsz n)
    have hnat := gibbsTiltLaw_map μ (T n) (hT n)
      (gibbsActualSiteWeight (n+1) k a L mass) (gibbsActualSiteWeight_measurable ..)
      (gibbsSiteNyquistLift (n+1) s) (gibbsSiteNyquistLift_measurable ..)
      (hi n) (by simpa only [hmap n] using hsi n)
      (fun _ => (Real.exp_pos _).le) (hz n)
      (by simpa only [hmap n] using hsz n)
    simp only [hmap n] at hnat
    exact hnat.symm
  simpa only [hEq] using ht

#print axioms Pphi2Clean.gibbsWithDensity_map
#print axioms Pphi2Clean.gibbsTiltLaw_map
#print axioms Pphi2Clean.gibbsTiltLaw_id_map
#print axioms gibbsActualSiteLaw_nyquist_tendsto
#print axioms gibbsSiteNyquistLift_measurable
#print axioms gibbsActualSharedTilt_tendsto
end Pphi2Clean.UpstreamLattice
