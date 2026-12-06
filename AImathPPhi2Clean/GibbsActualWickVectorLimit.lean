import AImathPPhi2Clean.GibbsActualWickVector

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Pphi2Clean.UpstreamLattice
open Pphi2Clean.Continuum Pphi2Clean.GaussianField

private abbrev Carrier := OptimalRegularityFourierCompletion 2
private abbrev Noise := ℕ → ℝ
private abbrev μ := gaussianNoiseMeasure 1

local instance : TopologicalSpace.SeparableSpace Carrier := by
  letI : Pphi2Clean.ArbitraryDim.Parameters :=
    ⟨2, by decide, 3, by norm_num, 1, by norm_num⟩
  exact Pphi2Clean.ArbitraryDimGaussian.targetCompletion_separableSpace

/-- Along all positive mesh sizes, the actual site Gibbs laws lifted by the
first `K` Wick powers converge weakly to the continuous torus Gibbs Wick law. -/
theorem gibbsActualSiteWickVector_tendsto (k K : ℕ) (hk : 2 ≤ k) (he : Even k)
    (a : Fin (k+1) → ℝ) (ha : 0 < a (Fin.last k))
    (L mass s : ℝ) (hL : 0 < L) (hm : 0 < mass) (hs : 0 < s) :
    ∃ (G : ℕ → Lp ℝ 2 μ) (U : Lp ℝ 2 μ) (Y : Noise → Fin K → Carrier)
      (hY : Measurable Y),
      Tendsto G atTop (𝓝 U) ∧
      (∀ R, ⇑(G R) =ᵐ[μ] fun z => gibbsCanonicalTorusEnergy k R
        (fun i => a i.castSucc) (a (Fin.last k)) L mass (fun n => z (2*n))) ∧
      (∀ i : Fin K,
        (i.val = 0 → (fun z => Y z i) =ᵐ[μ] gibbsSharedTorusField s L mass) ∧
        (0 < i.val → ∃ (Z : ℕ → Lp Carrier 2 μ) (F : Lp Carrier 2 μ),
          Tendsto Z atTop (𝓝 F) ∧ (⇑F =ᵐ[μ] fun z => Y z i) ∧
          ∀ R, ⇑(Z R) =ᵐ[μ] gibbsContinuumWickCarrier (i.val+1) R L mass s)) ∧
      ∃ (hi : ∀ n, Integrable (gibbsActualSiteWeight (n+1) k a L mass)
          (gibbsActualSiteGaussian (n+1) L mass hL hm))
        (hz : ∀ n, 0 < ∫ ω, gibbsActualSiteWeight (n+1) k a L mass ω
          ∂gibbsActualSiteGaussian (n+1) L mass hL hm)
        (hj : Integrable (fun z => Real.exp (-U z)) μ)
        (hw : 0 < ∫ z, Real.exp (-U z) ∂μ),
      Tendsto (fun n => (gibbsActualSiteLaw (n+1) k a L mass hL hm (hi n) (hz n)).map
        (gibbsActualSiteWickVector (n+1) K L mass s)) atTop
        (𝓝 (gibbsTiltLaw μ (fun z => Real.exp (-U z)) Y hY hj (fun _ => (Real.exp_pos _).le) hw)) := by
  let D := gibbsSharedCutoffRadius k
  let T (n : ℕ) := gibbsOrientedSiteSample (n+1) (D n) L mass
  let W (n : ℕ) := gibbsActualSiteWickVector (n+1) K L mass s
  let w (n : ℕ) := gibbsActualSiteWeight (n+1) k a L mass
  have hT (n : ℕ) : Measurable (T n) := gibbsOrientedSiteSample_measurable ..
  have hW (n : ℕ) : Measurable (W n) := gibbsActualSiteWickVector_measurable ..
  have hwM (n : ℕ) : Measurable (w n) := gibbsActualSiteWeight_measurable ..
  obtain ⟨hr, hb, hd⟩ := gibbsSharedCutoffRadius_spec k
  have hD (n : ℕ) : 2 * D n < n+1 := by have h := hb n; dsimp [D]; omega
  have hmap (n : ℕ) : μ.map (T n) = gibbsActualSiteGaussian (n+1) L mass hL hm :=
    gibbsOrientedSiteSample_map (n+1) (D n) (hD n) L mass hL hm
  obtain ⟨Y, hY, hXY, hIdentification⟩ := gibbsActualSharedWickVector_tendstoInMeasure k K L mass s hL hm hs
  obtain ⟨H, G, U, hH, hG, hHe, hGe⟩ := gibbsActualSharedEnergy_L2 k hk a L mass hL hm D hr hb hd
  let V (n : ℕ) (z : Noise) := gibbsMaskedPolynomialEnergy (n+1) k
    (fun i => a i.castSucc) (a (Fin.last k)) L mass 1 (T n z)
  have hV (n : ℕ) : Measurable (V n) :=
    (gibbsMaskedPolynomialEnergy_measurable ..).comp (hT n)
  have hVU : TendstoInMeasure μ V atTop U :=
    TendstoInMeasure.congr hHe EventuallyEq.rfl (tendstoInMeasure_of_tendsto_Lp hH)
  have hui := gibbsActualSharedWeight_uniformIntegrable k hk he a ha L mass hL hm D hD
  obtain ⟨hi, hj, hz, hw, ht⟩ := gibbsEnergyTiltLaw_tendsto
    (fun n => (hW n).comp (hT n)) hY hV (Lp.stronglyMeasurable U).measurable hXY hVU hui
  have hsi (n : ℕ) : Integrable (w n) (gibbsActualSiteGaussian (n+1) L mass hL hm) := by
    rw [← hmap n]
    exact (integrable_map_measure (hwM n).aestronglyMeasurable (hT n).aemeasurable).mpr (hi n)
  have hsz (n : ℕ) : 0 < ∫ ω, w n ω ∂gibbsActualSiteGaussian (n+1) L mass hL hm := by
    rw [← hmap n, integral_map (hT n).aemeasurable (hwM n).aestronglyMeasurable]
    exact hz n
  refine ⟨G, U, Y, hY, hG, hGe, hIdentification, hsi, hsz, hj, hw, ?_⟩
  have hEq (n : ℕ) :
      (gibbsActualSiteLaw (n+1) k a L mass hL hm (hsi n) (hsz n)).map (W n) =
      gibbsTiltLaw μ (fun z => Real.exp (-V n z)) (W n ∘ T n) ((hW n).comp (hT n))
        (hi n) (fun _ => (Real.exp_pos _).le) (hz n) := by
    trans gibbsTiltLaw (gibbsActualSiteGaussian (n+1) L mass hL hm)
      (w n) (W n) (hW n) (hsi n) (fun _ => (Real.exp_pos _).le) (hsz n)
    · exact gibbsTiltLaw_id_map _ _ _ (hW n) (hsi n) (fun _ => (Real.exp_pos _).le) (hsz n)
    have hnat := gibbsTiltLaw_map μ (T n) (hT n) (w n) (hwM n) (W n) (hW n)
      (hi n) (by rw [hmap n]; exact hsi n) (fun _ => (Real.exp_pos _).le) (hz n)
      (by rw [hmap n]; exact hsz n)
    simp only [hmap n] at hnat
    exact hnat.symm
  change Tendsto (fun n => (gibbsActualSiteLaw (n+1) k a L mass hL hm (hsi n) (hsz n)).map (W n)) atTop _
  rw [funext hEq]
  exact ht

#print axioms gibbsActualSiteWickVector_tendsto
end Pphi2Clean.UpstreamLattice
