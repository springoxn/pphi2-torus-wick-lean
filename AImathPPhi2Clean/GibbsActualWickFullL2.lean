import AImathPPhi2Clean.GibbsWickSharedTail
import AImathPPhi2Clean.GibbsWickRemoveCutoff

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Pphi2Clean.UpstreamLattice
open Pphi2Clean.Continuum Pphi2Clean.GaussianField

private abbrev Carrier := OptimalRegularityFourierCompletion 2
private abbrev WickLp := Lp Carrier 2 (gaussianNoiseMeasure 1)

/-- The lift of the full site Wick polynomial, with the full lattice variance. -/
def gibbsActualFullWickCarrier (N j : ℕ) [NeZero N] (L mass s : ℝ)
    (ω : WeakDual ℝ (FinLatticeField 2 N)) : Carrier :=
  symmetricNyquistLatticeFourierCarrierLift 2 N s (fun x =>
    (wickMonomial j ((∑ p, gibbsLatticeMultiplier 2 N L mass (fun _ => 1) p).re)
      (ω (gibbsMaskedSiteTest 2 N (fun _ => 1) x)) : ℂ))

private theorem nyquist_sub (N : ℕ) [NeZero N] (s : ℝ)
    (f g : FinLatticeSites 2 N → ℂ) :
    symmetricNyquistLatticeFourierCarrierLift 2 N s (f - g) =
      symmetricNyquistLatticeFourierCarrierLift 2 N s f -
      symmetricNyquistLatticeFourierCarrierLift 2 N s g := by
  classical
  apply lp.ext
  funext q
  rw [lp.coeFn_sub, Pi.sub_apply]
  by_cases hq : q ∈ symmetricNyquistModes 2 N
  · simp only [symmetricNyquistLatticeFourierCarrierLift, optimalRegularityFourierEmbedding,
      optimalRegularityWeightedCoefficients, symmetricNyquistSplitCoefficients, hq, if_true,
      symmetricNyquistLatticeCoefficient, finiteFourierCoefficient, Pi.sub_apply,
      sub_mul, Finset.sum_sub_distrib, mul_sub]
  · simp [symmetricNyquistLatticeFourierCarrierLift, optimalRegularityFourierEmbedding,
      optimalRegularityWeightedCoefficients, symmetricNyquistSplitCoefficients, hq]

private theorem error_eq_sub (N j R : ℕ) [NeZero N] (L mass s : ℝ)
    (ω : WeakDual ℝ (FinLatticeField 2 N)) :
    gibbsActualWickCutoffErrorCarrier N j R L mass s ω =
      gibbsActualFullWickCarrier N j L mass s ω - coarseWickCarrier N j R L mass s ω := by
  unfold gibbsActualWickCutoffErrorCarrier gibbsActualFullWickCarrier coarseWickCarrier
  simp only [Complex.ofReal_sub, gibbsCoarsePointVariance]
  exact nyquist_sub N s _ _

private theorem dist_sq_eq_integral (f g : WickLp) (e : (ℕ → ℝ) → Carrier)
    (he : ⇑(f - g) =ᵐ[gaussianNoiseMeasure 1] e) :
    dist f g ^ 2 = ∫ z, ‖e z‖ ^ 2 ∂gaussianNoiseMeasure 1 := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [he] with z hz
  rw [hz, real_inner_self_eq_norm_sq]

/-- Full actual site Wick lifts and continuum spectral Wick cutoffs have
one square-mean limit on the oriented Gaussian noise, for each degree at least two. -/
theorem gibbsActualFullWickCarrier_L2 (j : ℕ) (L mass s : ℝ)
    (hL : 0 < L) (hm : 0 < mass) (hs : 0 < s) (hj : 2 ≤ j)
    (D : ℕ → ℕ) (hD : ∀ n, 2 * D n < n + 1) (hGrow : Tendsto D atTop atTop) :
    ∃ (X Z : ℕ → WickLp) (limit : WickLp),
      Tendsto X atTop (𝓝 limit) ∧ Tendsto Z atTop (𝓝 limit) ∧
      (∀ᶠ n in atTop, ⇑(X n) =ᵐ[gaussianNoiseMeasure 1] fun z =>
        gibbsActualFullWickCarrier (n+1) j L mass s
          (gibbsOrientedSiteSample (n+1) (D n) L mass z)) ∧
      ∀ R, ∃ Y : ℕ → WickLp, Tendsto Y atTop (𝓝 (Z R)) ∧
        (∀ᶠ n in atTop, ⇑(Y n) =ᵐ[gaussianNoiseMeasure 1] fun z =>
          coarseWickCarrier (n+1) j R L mass s
            (gibbsOrientedSiteSample (n+1) (D n) L mass z)) ∧
        (⇑(Z R) =ᵐ[gaussianNoiseMeasure 1] fun z =>
          let p := torusIntegerFrequencyMode 2 R
          let c := ((L : ℂ)⁻¹ ^ 2 * ∑ i, ((torusMassSymbol 2 L mass (p i) : ℂ))⁻¹).re
          let Q := (Wick.wick c j).map Complex.ofRealHom
          ∑ q ∈ gibbsWickOutputBox j R, gibbsWickInsertMode s q
            (gibbsOutputModePolynomial p q j Q.coeff (fun i =>
              let r := gibbsNoiseRepresentative (p i)
              gibbsResolvedNoiseComplex (gibbsResolvedTorusAmplitude 2 L mass r) r
                (decide (r ≠ p i)) (fun k => z (2*k))))) := by
  classical
  obtain ⟨err, hzero, htail⟩ := gibbsActualWick_shared_gaussian_vanishing_tail j L mass s hL hm hs hj
  have hfixed (R : ℕ) := gibbsActualCoarseWickCarrier_L2 j R L mass s hL hm D hD
    (hGrow.eventually (eventually_ge_atTop R))
  choose Y Z hY hYae hZae using hfixed
  let E (n R : ℕ) := gibbsActualWickCutoffErrorCarrier (n+1) j R L mass s ∘
    gibbsOrientedSiteSample (n+1) (D n) L mass
  have hE (n R : ℕ) : MemLp (E n R) 2 (gaussianNoiseMeasure 1) :=
    (htail (n+1) (D n) R (hD n)).1
  let X (n : ℕ) : WickLp := (hE n 0).toLp (E n 0) + Y 0 n
  have hXae : ∀ᶠ n in atTop, ⇑(X n) =ᵐ[gaussianNoiseMeasure 1] fun z =>
      gibbsActualFullWickCarrier (n+1) j L mass s
        (gibbsOrientedSiteSample (n+1) (D n) L mass z) := by
    filter_upwards [hYae 0] with n hn
    filter_upwards [Lp.coeFn_add ((hE n 0).toLp (E n 0)) (Y 0 n), (hE n 0).coeFn_toLp, hn]
      with z hadd he hy
    change X n z = _
    rw [hadd, Pi.add_apply, he, hy]
    exact sub_add_cancel _ _ |> fun h => (congrArg (fun t => t + _) (error_eq_sub (n+1) j 0 L mass s _)).trans h
  have herror (R : ℕ) : ∀ᶠ n in atTop, dist (X n) (Y R n) ≤ Real.sqrt (err R) := by
    filter_upwards [hXae, hYae R] with n hx hy
    have hae : ⇑(X n - Y R n) =ᵐ[gaussianNoiseMeasure 1] E n R := by
      filter_upwards [Lp.coeFn_sub (X n) (Y R n), hx, hy] with z hz hzx hzy
      rw [hz, Pi.sub_apply, hzx, hzy]
      exact (error_eq_sub (n+1) j R L mass s _).symm
    have hsq := (dist_sq_eq_integral (X n) (Y R n) (E n R) hae).trans_le
      (htail (n+1) (D n) R (hD n)).2
    exact (Real.le_sqrt (dist_nonneg) (by nlinarith)).2 hsq
  have hsqrt : Tendsto (fun R => Real.sqrt (err R)) atTop (𝓝 0) := by
    change Tendsto (Real.sqrt ∘ err) atTop (𝓝 0)
    simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hzero
  obtain ⟨limit, hZ, hX, _⟩ := gibbsWick_remove_cutoff X Y Z _ hY herror hsqrt
  exact ⟨X, Z, limit, hX, hZ, hXae, fun R => ⟨Y R, hY R, hYae R, hZae R⟩⟩

#print axioms gibbsActualFullWickCarrier_L2
end Pphi2Clean.UpstreamLattice
