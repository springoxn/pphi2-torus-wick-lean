import AImathPPhi2Clean.GibbsSharedNyquistCarrier
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal
namespace Pphi2Clean.UpstreamLattice
open Pphi2Clean.Continuum Pphi2Clean.GaussianField

def gibbsSharedLatticeField (k n : ℕ) (s L mass : ℝ) (z : ℕ → ℝ) :
    OptimalRegularityFourierCompletion 2 :=
  gibbsSiteNyquistLift (n+1) s (gibbsOrientedSiteSample (n+1) (gibbsSharedCutoffRadius k n) L mass z)

theorem gibbsSiteNyquistLift_coordinate_measurable (N : ℕ) [NeZero N] (s : ℝ) (q : Fin 2 → ℤ) :
    Measurable (fun ω : WeakDual ℝ (FinLatticeField 2 N) => gibbsSiteNyquistLift N s ω q) := by
  classical
  let p := integerLatticeMode 2 N q
  have hb (b : Bool) : Measurable (fun ω : WeakDual ℝ (FinLatticeField 2 N) =>
      ω (gibbsSiteModeProbe 2 N p b)) := (measurable_pi_apply _).comp (comap_measurable _)
  have hmode : Measurable (fun ω : WeakDual ℝ (FinLatticeField 2 N) => gibbsSiteMode 2 N ω p) := by
    have he (ω : WeakDual ℝ (FinLatticeField 2 N)) : gibbsSiteMode 2 N ω p =
        (ω (gibbsSiteModeProbe 2 N p false) : ℂ) +
          (ω (gibbsSiteModeProbe 2 N p true) : ℂ) * Complex.I := by
      simp only [← gibbsSiteMode_part_eq_probe, Bool.false_eq_true, ite_false, ite_true]
      apply Complex.ext <;> simp
    simp_rw [he]
    exact (Complex.continuous_ofReal.measurable.comp (hb false)).add
      ((Complex.continuous_ofReal.measurable.comp (hb true)).mul_const Complex.I)
  change Measurable (fun ω : WeakDual ℝ (FinLatticeField 2 N) =>
    optimalRegularityWeightedCoefficients 2 s (symmetricNyquistSplitCoefficients 2 N
      (symmetricNyquistLatticeCoefficient 2 N (fun y => (ω (fun z => if z = y then 1 else 0) : ℂ)))) q)
  by_cases hq : q ∈ symmetricNyquistModes 2 N
  · simp only [optimalRegularityWeightedCoefficients, symmetricNyquistSplitCoefficients, hq, ite_true]
    exact measurable_const.mul (measurable_const.mul hmode)
  · simp [optimalRegularityWeightedCoefficients, symmetricNyquistSplitCoefficients, hq]

theorem gibbsSharedNyquist_capped_sq_sum_tendsto (k : ℕ) (s L mass : ℝ)
    (hs : 0 < s) (hL : 0 < L) (hm : 0 < mass) (c : ℝ≥0∞) (hc : c ≠ ⊤) :
    Tendsto (fun n : ℕ => ∫⁻ z, ∑' q,
      min (ENNReal.ofReal (‖gibbsSharedLatticeField k n s L mass z q -
        gibbsSharedTorusField s L mass z q‖ ^ 2)) c ∂gaussianNoiseMeasure 1) atTop (𝓝 0) := by
  let μ := gaussianNoiseMeasure 1
  let X n := gibbsSharedLatticeField k n s L mass
  let Y := gibbsSharedTorusField s L mass
  let F (n : ℕ) (q : Fin 2 → ℤ) (z : ℕ → ℝ) := min (ENNReal.ofReal (‖X n z q - Y z q‖ ^ 2)) c
  let B q := ENNReal.ofReal (gibbsNyquistMomentMajorant s L mass q)
  have heval (q : Fin 2 → ℤ) : Continuous (fun x : OptimalRegularityFourierCompletion 2 => x q) :=
    (lp.evalCLM ℂ (fun _ : Fin 2 → ℤ => ℂ) 2 q).continuous
  have hF (n : ℕ) (q : Fin 2 → ℤ) : AEMeasurable (F n q) μ := by
    have hx : Measurable (fun z => X n z q) := (gibbsSiteNyquistLift_coordinate_measurable (n+1) s q).comp
      (gibbsOrientedSiteSample_measurable (n+1) (gibbsSharedCutoffRadius k n) L mass)
    have hy := (heval q).measurable.comp_aemeasurable (gibbsSharedTorusField_aemeasurable k s L mass hs hL hm)
    exact ((hx.aemeasurable.sub hy).norm.pow_const 2).ennreal_ofReal.min aemeasurable_const
  have hlim (q : Fin 2 → ℤ) : Tendsto (fun n => ∫⁻ z, F n q z ∂μ) atTop (𝓝 0) := by
    rw [← lintegral_zero (μ := μ)]
    refine tendsto_lintegral_of_dominated_convergence' (fun _ => c) (fun n => hF n q)
      (fun n => ae_of_all _ fun z => min_le_right _ _) (by simp [μ, hc]) ?_
    filter_upwards [gibbsSharedNyquist_coordinate_tendsto_ae k s L mass hL hm q,
      gibbsSharedTorusField_coordinate_ae k s L mass hs hL hm] with z hx hy
    have hh : Tendsto (fun n => X n z q - Y z q) atTop (𝓝 0) := by
      rw [← hy q] at hx
      change Tendsto (fun n => X n z q) atTop (𝓝 (Y z q)) at hx
      simpa only [sub_self] using hx.sub (tendsto_const_nhds (x := Y z q))
    simpa [F] using ((ENNReal.continuous_ofReal.tendsto _).comp (hh.norm.pow 2)).min
      (tendsto_const_nhds (x := c))
  have hbound (n : ℕ) (q : Fin 2 → ℤ) : (∫⁻ z, F n q z ∂μ) ≤ B q + B q + (B q + B q) := by
    obtain ⟨_, hR, _⟩ := gibbsSharedCutoffRadius_spec k
    have hN : 2 * gibbsSharedCutoffRadius k n < n+1 := by have h := hR n; omega
    obtain ⟨hi, hb⟩ := gibbsSharedNyquist_coordinate_second_moment (n+1) (gibbsSharedCutoffRadius k n)
      hN s L mass hL hm q
    let A z := ENNReal.ofReal (‖X n z q‖ ^ 2)
    let D z := ENNReal.ofReal (‖Y z q‖ ^ 2)
    have hA : AEMeasurable A μ := hi.aemeasurable.ennreal_ofReal
    have hD : AEMeasurable D μ := (((heval q).measurable.comp_aemeasurable
      (gibbsSharedTorusField_aemeasurable k s L mass hs hL hm)).norm.pow_const 2).ennreal_ofReal
    have hAI : (∫⁻ z, A z ∂μ) ≤ B q := by
      dsimp only [A, μ, X, gibbsSharedLatticeField, B]
      rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hb
    have hDI : (∫⁻ z, D z ∂μ) ≤ B q := by
      refine (le_of_eq (lintegral_congr_ae ?_)).trans (gibbsSharedTorusCoefficient_lintegral_le k s L mass hL hm q)
      filter_upwards [gibbsSharedTorusField_coordinate_ae k s L mass hs hL hm] with z hz
      simp [D, Y, hz q]
    calc
      _ ≤ ∫⁻ z, (A z + A z) + (D z + D z) ∂μ := by
        apply lintegral_mono
        intro z
        refine (min_le_left _ _).trans ?_
        have ht := norm_sub_le (X n z q) (Y z q)
        have hh : ‖X n z q - Y z q‖^2 ≤
            (‖X n z q‖^2 + ‖X n z q‖^2) + (‖Y z q‖^2 + ‖Y z q‖^2) := by
          nlinarith [sq_nonneg (‖X n z q‖ - ‖Y z q‖), norm_nonneg (X n z q - Y z q),
            norm_nonneg (X n z q), norm_nonneg (Y z q)]
        dsimp only [A, D]
        rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
          ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
          ← ENNReal.ofReal_add (add_nonneg (sq_nonneg _) (sq_nonneg _))
            (add_nonneg (sq_nonneg _) (sq_nonneg _))]
        exact ENNReal.ofReal_le_ofReal hh
      _ ≤ _ := by
        rw [lintegral_add_left' (show AEMeasurable (fun z => A z + A z) μ from hA.add hA),
          lintegral_add_left' hA, lintegral_add_left' hD]
        exact add_le_add (add_le_add hAI hAI) (add_le_add hDI hDI)
  change Tendsto (fun n => ∫⁻ z, ∑' q, F n q z ∂μ) atTop (𝓝 0)
  have he (n : ℕ) := lintegral_tsum (fun q => hF n q)
  simp_rw [he]
  classical
  letI : MeasurableSpace (Fin 2 → ℤ) := ⊤
  letI : MeasurableSingletonClass (Fin 2 → ℤ) := ⟨fun _ => trivial⟩
  have hB := (gibbsNyquistMomentMajorant_summable s L mass hs hL hm).tsum_ofReal_ne_top
  have hh := tendsto_lintegral_of_dominated_convergence (μ := (Measure.count : Measure (Fin 2 → ℤ)))
    (F := fun n q => ∫⁻ z, F n q z ∂μ) (f := fun _ => 0) (fun q => (B q + B q) + (B q + B q))
    (fun _ => measurable_of_countable _) (fun n => ae_of_all _ (hbound n)) (by
      rw [lintegral_count]
      simp only [ENNReal.tsum_add, ENNReal.add_ne_top]
      exact ⟨⟨hB, hB⟩, hB, hB⟩) (ae_of_all _ hlim)
  simpa only [lintegral_count, tsum_zero] using hh

#print axioms gibbsSharedNyquist_capped_sq_sum_tendsto

/-- The actual periodic lattice lift converges on the coupling used for the Wick energy. -/
theorem gibbsSharedNyquist_tendstoInMeasure (k : ℕ) (s L mass : ℝ)
    (hs : 0 < s) (hL : 0 < L) (hm : 0 < mass) :
    TendstoInMeasure (gaussianNoiseMeasure 1) (gibbsSharedLatticeField k · s L mass)
      atTop (gibbsSharedTorusField s L mass) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  let μ := gaussianNoiseMeasure 1
  let c := ENNReal.ofReal (ε^2)
  let X n := gibbsSharedLatticeField k n s L mass
  let Y := gibbsSharedTorusField s L mass
  let F (n : ℕ) (q : Fin 2 → ℤ) (z : ℕ → ℝ) := min (ENNReal.ofReal (‖X n z q - Y z q‖ ^ 2)) c
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity : 0 < ε^2)).ne'
  have ht : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hF (n : ℕ) (q : Fin 2 → ℤ) : AEMeasurable (F n q) μ := by
    have hx : Measurable (fun z => X n z q) := (gibbsSiteNyquistLift_coordinate_measurable (n+1) s q).comp
      (gibbsOrientedSiteSample_measurable (n+1) (gibbsSharedCutoffRadius k n) L mass)
    have hy := (lp.evalCLM ℂ (fun _ : Fin 2 → ℤ => ℂ) 2 q).continuous.measurable.comp_aemeasurable
      (gibbsSharedTorusField_aemeasurable k s L mass hs hL hm)
    exact ((hx.aemeasurable.sub hy).norm.pow_const 2).ennreal_ofReal.min aemeasurable_const
  have hsmall := gibbsSharedNyquist_capped_sq_sum_tendsto k s L mass hs hL hm c ht
  have hdiv : Tendsto (fun n => (∫⁻ z, ∑' q, F n q z ∂μ) / c) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, zero_mul] using
      ENNReal.Tendsto.mul_const (b := c⁻¹) hsmall (Or.inr (by simpa using hc))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiv (fun _ => bot_le)
  intro n
  refine (measure_mono (fun z hz => ?_)).trans (meas_ge_le_lintegral_div (AEMeasurable.tsum (hF n)) hc ht)
  change c ≤ ∑' q, F n q z
  change ε ≤ ‖X n z - Y z‖ at hz
  let x := X n z - Y z
  let a (q : Fin 2 → ℤ) := ENNReal.ofReal (‖x q‖^2)
  by_cases h : ∃ q, c ≤ a q
  · obtain ⟨q, hq⟩ := h
    exact (show c ≤ F n q z from le_min hq le_rfl).trans (ENNReal.le_tsum q)
  · have he : (fun q => F n q z) = a := by
      funext q
      exact min_eq_left (le_of_not_ge fun hq => h ⟨q, hq⟩)
    rw [he]
    have hsx : Summable (fun q => ‖x q‖^2) := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        (memℓp_gen_iff (p := 2) (by norm_num)).mp x.property
    dsimp only [a]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hsx]
    have hn := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) x
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hn
    rw [← hn]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [norm_nonneg x])

#print axioms gibbsSharedNyquist_tendstoInMeasure
end Pphi2Clean.UpstreamLattice
