import AImathPPhi2Clean.GibbsActualEnergyL2
import AImathPPhi2Clean.OptimalRegularityNyquistLift

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Pphi2Clean.UpstreamLattice
open Pphi2Clean.Continuum Pphi2Clean.GaussianField

/-- The existing equal-share Nyquist lift applied to the actual site evaluations. -/
def gibbsSiteNyquistLift (N : ℕ) [NeZero N] (s : ℝ)
    (ω : WeakDual ℝ (FinLatticeField 2 N)) : OptimalRegularityFourierCompletion 2 :=
  symmetricNyquistLatticeFourierCarrierLift 2 N s
    (fun y => (ω (fun z => if z = y then 1 else 0) : ℂ))

theorem gibbsSiteNyquistLift_interior (N : ℕ) [NeZero N] (s : ℝ)
    (ω : WeakDual ℝ (FinLatticeField 2 N)) (q : Fin 2 → ℤ)
    (hq : ∀ i, 2 * (q i).natAbs < N) :
    gibbsSiteNyquistLift N s ω q = (Real.sqrt (optimalRegularityFourierWeight 2 s q) : ℂ) *
      gibbsSiteMode 2 N ω (integerLatticeMode 2 N q) := by
  obtain ⟨hb, hs⟩ := symmetricNyquistModes_mem_and_share_eq_one 2 N q hq
  change optimalRegularityWeightedCoefficients 2 s (symmetricNyquistSplitCoefficients 2 N
    (symmetricNyquistLatticeCoefficient 2 N (fun y => (ω (fun z => if z = y then 1 else 0) : ℂ)))) q = _
  simp only [optimalRegularityWeightedCoefficients, symmetricNyquistSplitCoefficients, hb, if_true,
    hs, Complex.ofReal_one, one_mul]
  rfl

def gibbsSharedTorusCoefficient (s L mass : ℝ) (q : Fin 2 → ℤ) (z : ℕ → ℝ) : ℂ :=
  let p := gibbsNoiseRepresentative q
  (Real.sqrt (optimalRegularityFourierWeight 2 s q) : ℂ) *
    gibbsResolvedNoiseComplex (gibbsResolvedTorusAmplitude 2 L mass p) p
      (decide (p ≠ q)) (fun n => z (2*n))

/-- Almost-sure coordinate convergence on the very noise used by the Wick energies. -/
theorem gibbsSharedNyquist_coordinate_tendsto_ae (k : ℕ) (s L mass : ℝ)
    (hL : 0 < L) (hm : 0 < mass) (q : Fin 2 → ℤ) :
    ∀ᵐ z ∂gaussianNoiseMeasure 1,
      Tendsto (fun n : ℕ => gibbsSiteNyquistLift (n+1) s
        (gibbsOrientedSiteSample (n+1) (gibbsSharedCutoffRadius k n) L mass z) q)
        atTop (𝓝 (gibbsSharedTorusCoefficient s L mass q z)) := by
  classical
  let r := gibbsSharedCutoffRadius k
  obtain ⟨hr, hb, _⟩ := gibbsSharedCutoffRadius_spec k
  have hN (n : ℕ) : 2 * r n < n+1 := by have h := hb n; change 4*r n < n+1 at h; omega
  have hevent : ∀ᶠ n in atTop, ∀ j, |q j| ≤ (r n : ℤ) := by
    filter_upwards [hr.eventually (eventually_ge_atTop ((q 0).natAbs + (q 1).natAbs))] with n hn
    change (q 0).natAbs + (q 1).natAbs ≤ r n at hn
    intro j
    have hj : (q j).natAbs ≤ r n := by
      fin_cases j
      · exact (Nat.le_add_right _ _).trans hn
      · exact (Nat.le_add_left _ _).trans hn
    simpa only [Int.natCast_natAbs] using (show ((q j).natAbs : ℤ) ≤ r n by exact_mod_cast hj)
  have hall (n : ℕ) : ∀ᵐ z ∂gaussianNoiseMeasure 1, (∀ j, |q j| ≤ (r n : ℤ)) →
      gibbsSiteNyquistLift (n+1) s (gibbsOrientedSiteSample (n+1) (r n) L mass z) q =
        let p := gibbsNoiseRepresentative q
        (Real.sqrt (optimalRegularityFourierWeight 2 s q) : ℂ) *
          gibbsResolvedNoiseComplex (gibbsResolvedModeAmplitude 2 (n+1) L mass p) p
            (decide (p ≠ q)) (fun l => z (2*l)) := by
    by_cases hq : ∀ j, |q j| ≤ (r n : ℤ)
    · filter_upwards [gibbsOrientedSiteSample_signedMode_ae (n+1) (r n) (hN n) L mass hL hm q hq] with z hz _
      rw [gibbsSiteNyquistLift_interior, hz]
      intro j
      have hj : (((q j).natAbs : ℕ) : ℤ) ≤ r n := by simpa only [Int.natCast_natAbs] using hq j
      have hj' : (q j).natAbs ≤ r n := by exact_mod_cast hj
      exact (Nat.mul_le_mul_left 2 hj').trans_lt (hN n)
    · exact Eventually.of_forall fun _ h => (hq h).elim
  filter_upwards [ae_all_iff.mpr hall] with z hz
  let p := gibbsNoiseRepresentative q
  let w (α β : ℝ) : ℂ := ⟨α * z (2*gibbsResolvedNoiseIndex p false),
    β * z (2*gibbsResolvedNoiseIndex p true)⟩
  have hw : Continuous (fun x : ℝ × ℝ => w x.1 x.2) := by
    have he (x : ℝ × ℝ) : w x.1 x.2 =
        (↑(x.1 * z (2*gibbsResolvedNoiseIndex p false)) : ℂ) +
          (↑(x.2 * z (2*gibbsResolvedNoiseIndex p true)) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [w, Complex.mul_re, Complex.mul_im]
    simp_rw [he]
    fun_prop
  have ht := (hw.tendsto _).comp ((gibbsResolvedModeAmplitude_tendsto 2 L mass hm p false).prodMk_nhds
      (gibbsResolvedModeAmplitude_tendsto 2 L mass hm p true))
  have hlim : Tendsto (fun n : ℕ =>
      (Real.sqrt (optimalRegularityFourierWeight 2 s q) : ℂ) *
        gibbsResolvedNoiseComplex (gibbsResolvedModeAmplitude 2 (n+1) L mass p) p
          (decide (p ≠ q)) (fun j => z (2*j))) atTop (𝓝 (gibbsSharedTorusCoefficient s L mass q z)) := by
    by_cases h : p = q
    · simpa [gibbsSharedTorusCoefficient, gibbsResolvedNoiseComplex, p, w, show gibbsNoiseRepresentative q = q from h, Function.comp_def]
        using (tendsto_const_nhds.mul ht)
    · have hs := (continuous_star.tendsto _).comp ht
      simpa [gibbsSharedTorusCoefficient, gibbsResolvedNoiseComplex, p, w, show gibbsNoiseRepresentative q ≠ q from h, Function.comp_def]
        using (tendsto_const_nhds.mul hs)
  exact hlim.congr' (hevent.mono fun n hn => (hz n hn).symm)

#print axioms gibbsSharedNyquist_coordinate_tendsto_ae
end Pphi2Clean.UpstreamLattice
