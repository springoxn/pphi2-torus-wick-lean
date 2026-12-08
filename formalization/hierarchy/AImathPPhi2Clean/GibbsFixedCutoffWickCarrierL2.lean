import AImathPPhi2Clean.GibbsFixedCutoffWickSupport
import AImathPPhi2Clean.GibbsSharedNyquistCoordinates

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Pphi2Clean.UpstreamLattice
open Pphi2Clean.Continuum Pphi2Clean.GaussianField

private abbrev Mode := Fin 2 → ℤ
private abbrev Box (R : ℕ) := Fin 2 → Fin (2 * R + 1)
private abbrev Carrier := OptimalRegularityFourierCompletion 2

def gibbsWickOutputBox (j R : ℕ) : Finset Mode := symmetricNyquistModes 2 (2 * (j * R) + 1)

private abbrev outputBox := gibbsWickOutputBox
private theorem mem_outputBox (j R : ℕ) (q : Mode) :
    q ∈ outputBox j R ↔ ∀ l, |q l| ≤ ((j * R : ℕ) : ℤ) := by
  constructor
  · intro h l
    have hb := symmetricNyquistModes_subset_band 2 _ q h l
    rw [abs_le]
    omega
  · intro h
    apply (symmetricNyquistModes_mem_and_share_eq_one 2 _ q ?_).1
    intro l
    have hl := h l
    rw [abs_le] at hl
    omega

def gibbsWickInsertMode (s : ℝ) (q : Mode) : ℂ →L[ℂ] Carrier :=
  (Real.sqrt (optimalRegularityFourierWeight 2 s q) : ℂ) •
    lp.singleContinuousLinearMap ℂ (fun _ : Mode => ℂ) 2 q

private abbrev insertMode := gibbsWickInsertMode
def coarseWickCarrier (N j R : ℕ) [NeZero N] (L mass s : ℝ)
    (ω : WeakDual ℝ (FinLatticeField 2 N)) : Carrier :=
  symmetricNyquistLatticeFourierCarrierLift 2 N s (fun x =>
    (wickMonomial j (gibbsCoarsePointVariance 2 N R L mass)
      (ω (gibbsMaskedSiteTest 2 N (gibbsCoarseMask 2 N R) x)) : ℂ))

private theorem coarseWickCarrier_eq_sum (N j R : ℕ) [NeZero N]
    (L mass s : ℝ) (hL : L ≠ 0) (hbox : 4 * R < N) (hdegree : 2 * (j * R) < N)
    (ω : WeakDual ℝ (FinLatticeField 2 N)) :
    let p := torusIntegerFrequencyMode 2 R
    let Q := (Wick.wick (gibbsCoarsePointVariance 2 N R L mass) j).map Complex.ofRealHom
    coarseWickCarrier N j R L mass s ω = ∑ q ∈ outputBox j R,
      insertMode s q (gibbsOutputModePolynomial p q j Q.coeff
        (fun i => gibbsSiteMode 2 N ω (integerLatticeMode 2 N (p i)))) := by
  classical
  intro p Q
  apply lp.ext
  funext q
  rw [lp.coeFn_sum, Finset.sum_apply]
  unfold coarseWickCarrier
  have hsingle (k : Mode) (z : ℂ) : (insertMode s k z) q =
      (if k = q then (Real.sqrt (optimalRegularityFourierWeight 2 s k) : ℂ) * z else 0) := by
    change (((Real.sqrt (optimalRegularityFourierWeight 2 s k) : ℂ) •
      (lp.single (E := fun _ : Mode => ℂ) 2 k z : Carrier)) : Carrier) q = _
    rw [lp.coeFn_smul, Pi.smul_apply]
    by_cases he : k = q <;> simp [lp.single_apply, he, eq_comm (a := q), smul_eq_mul]
  simp_rw [hsingle]
  by_cases hq : q ∈ outputBox j R
  · rw [gibbsCoarseWickNyquistLift_coordinate N j R L mass s hL hbox hdegree ω q
      ((mem_outputBox j R q).mp hq)]
    simp [hq, p, Q]
  · rw [gibbsCoarseWickNyquistLift_coordinate_eq_zero_outside N j R L mass s hL hbox hdegree ω q
      (fun h => hq ((mem_outputBox j R q).mpr h))]
    simp [hq]

private def signedWeight (p : Mode) (flip b : Bool) : ℂ :=
  let w := (Real.sqrt (if p = 0 then if b then 0 else 1 else 1 / 2) : ℂ)
  if b then (if flip then -Complex.I else Complex.I) * w else w

private theorem resolvedNoise_eq (v : ℝ) (p : Mode) (flip : Bool) (z : ℕ → ℝ) :
    gibbsResolvedNoiseComplex
        (fun b => Real.sqrt (if p = 0 then if b then 0 else 1 else 1 / 2) * v) p flip z =
      (v : ℂ) * ∑ b : Bool, signedWeight p flip b * (z (gibbsResolvedNoiseIndex p b) : ℂ) := by
  cases flip <;> apply Complex.ext <;>
    simp [gibbsResolvedNoiseComplex, signedWeight, Complex.mul_re, Complex.mul_im] <;> ring

set_option maxHeartbeats 650000 in
/-- Fixed-box convergence in the weighted Fourier Hilbert carrier on the
same countable Gaussian noise as the actual Gibbs energies. The sampler
radius can grow independently of the fixed observable cutoff. -/
theorem gibbsActualCoarseWickCarrier_L2 (j R : ℕ) (L mass s : ℝ)
    (hL : 0 < L) (hm : 0 < mass) (D : ℕ → ℕ)
    (hD : ∀ n, 2 * D n < n + 1) (hRD : ∀ᶠ n in atTop, R ≤ D n) :
    let μ := gaussianNoiseMeasure 1
    let p := torusIntegerFrequencyMode 2 R
    let c := ((L : ℂ)⁻¹ ^ 2 * ∑ i : Box R, ((torusMassSymbol 2 L mass (p i) : ℂ))⁻¹).re
    let Q := (Wick.wick c j).map Complex.ofRealHom
    ∃ (F : ℕ → Lp Carrier 2 μ) (FL : Lp Carrier 2 μ),
      Tendsto F atTop (𝓝 FL) ∧
      (∀ᶠ n in atTop, ⇑(F n) =ᵐ[μ] fun z =>
        coarseWickCarrier (n+1) j R L mass s (gibbsOrientedSiteSample (n+1) (D n) L mass z)) ∧
      (⇑FL =ᵐ[μ] fun z => ∑ q ∈ outputBox j R, insertMode s q
        (gibbsOutputModePolynomial p q j Q.coeff (fun i =>
          let r := gibbsNoiseRepresentative (p i)
          gibbsResolvedNoiseComplex (gibbsResolvedTorusAmplitude 2 L mass r) r
            (decide (r ≠ p i)) (fun k => z (2*k))))) := by
  classical
  intro μ p c Q
  let r (i : Box R) := gibbsNoiseRepresentative (p i)
  let flip (i : Box R) := decide (r i ≠ p i)
  let w (i : Box R) := signedWeight (r i) (flip i)
  let idx (i : Box R) (b : Bool) := 2 * gibbsResolvedNoiseIndex (r i) b
  let Z (i : Box R) (z : ℕ → ℝ) := ∑ b : Bool, w i b * (z (idx i b) : ℂ)
  let hZ : ∀ l ≤ j, ∀ u : Fin l → Box R, MemLp (fun z => ∏ i, Z (u i) z) 2 μ :=
    fun _ _ u => gibbsGaussianLinear_prod_memLp_two (w ∘ u) (idx ∘ u)
  let A (n : ℕ) := ((Wick.wick (gibbsCoarsePointVariance 2 (n+1) R L mass) j).map Complex.ofRealHom).coeff
  let v (n : ℕ) (i : Box R) := Real.sqrt (L⁻¹ ^ 2 *
    (fixedVolumeMassSymbolReal 2 (n+1) L mass (integerLatticeMode 2 (n+1) (r i)))⁻¹)
  let vL (i : Box R) := Real.sqrt (L⁻¹ ^ 2 * (torusMassSymbol 2 L mass (r i))⁻¹)
  have ha : Tendsto A atTop (𝓝 Q.coeff) := by
    apply tendsto_pi_nhds.mpr
    intro l
    simp only [A, Q, Polynomial.coeff_map]
    change Tendsto (fun n => (↑((Wick.wick (gibbsCoarsePointVariance 2 (n+1) R L mass) j).coeff l) : ℂ)) atTop (𝓝 (↑((Wick.wick c j).coeff l) : ℂ))
    exact
      (Complex.continuous_ofReal.tendsto _).comp (((gibbsWick_coeff_continuous j l).tendsto c).comp
        (gibbsCoarsePointVariance_tendsto 2 R L mass hm))
  have hv : Tendsto (fun n i => (v n i : ℂ)) atTop (𝓝 (fun i => (vL i : ℂ))) := by
    apply tendsto_pi_nhds.mpr
    intro i
    exact (Complex.continuous_ofReal.tendsto _).comp (gibbsModeAmplitude_tendsto 2 L mass hm (r i))
  let S (a : ℕ → ℂ) (b : Box R → ℂ) := ∑ q ∈ outputBox j R,
    (insertMode s q).compLpL 2 μ (gibbsOutputModeLp p q j Z hZ a b)
  have hS (a : ℕ → ℂ) (b : Box R → ℂ) : ⇑(S a b) =ᵐ[μ] fun z =>
      ∑ q ∈ outputBox j R, insertMode s q
        (gibbsOutputModePolynomial p q j a (fun i => b i * Z i z)) := by
    apply (Lp.coeFn_fun_finsetSum _ _).trans
    have he (q : Mode) : ∀ᵐ z ∂μ,
        ((insertMode s q).compLpL 2 μ (gibbsOutputModeLp p q j Z hZ a b)) z =
          insertMode s q (gibbsOutputModePolynomial p q j a (fun i => b i * Z i z)) := by
      filter_upwards [(insertMode s q).coeFn_compLpL (gibbsOutputModeLp p q j Z hZ a b),
        gibbsOutputModeLp_ae_eq p q j Z hZ a b] with z h₁ h₂
      rw [h₁, h₂]
    filter_upwards [ae_all_iff.mpr he] with z hz
    exact Finset.sum_congr rfl fun q _ => hz q
  refine ⟨fun n => S (A n) (fun i => v n i), S Q.coeff (fun i => vL i), ?_, ?_, ?_⟩
  · change Tendsto (fun n => ∑ q ∈ outputBox j R, (insertMode s q).compLpL 2 μ (gibbsOutputModeLp p q j Z hZ (A n) (fun i => v n i))) atTop (𝓝 (∑ q ∈ outputBox j R, (insertMode s q).compLpL 2 μ (gibbsOutputModeLp p q j Z hZ Q.coeff (fun i => vL i))))
    apply tendsto_finsetSum
    intro q _
    have ht : Tendsto (fun n => gibbsOutputModeLp p q j Z hZ (A n) (fun i => (v n i : ℂ))) atTop
        (𝓝 (gibbsOutputModeLp p q j Z hZ Q.coeff (fun i => (vL i : ℂ)))) :=
      gibbsOutputModeLp_tendsto p q j Z hZ (fun n => (Wick.wick (gibbsCoarsePointVariance 2 (n+1) R L mass) j).map Complex.ofRealHom) (fun n i => (v n i : ℂ)) Q.coeff (fun i => (vL i : ℂ)) ha hv
    exact (((insertMode s q).compLpL 2 μ).continuous.tendsto _).comp ht
  · filter_upwards [eventually_ge_atTop (4*R + 2*(j*R)), hRD] with n hn hr
    have he (i : Box R) : ∀ᵐ z ∂μ,
        gibbsSiteMode 2 (n+1) (gibbsOrientedSiteSample (n+1) (D n) L mass z)
          (integerLatticeMode 2 (n+1) (p i)) = (v n i : ℂ) * Z i z := by
      have hw (l : Fin 2) : |p i l| ≤ (D n : ℤ) := by
        change |((i l).val : ℤ) - (R : ℤ)| ≤ (D n : ℤ)
        have hi := (i l).isLt
        rw [abs_le]
        constructor <;> omega
      filter_upwards [gibbsOrientedSiteSample_signedMode_ae (n+1) (D n) (hD n) L mass hL hm (p i) hw]
        with z hz
      rw [hz, ← resolvedNoise_eq (v n i) (r i) (flip i) (fun k => z (2*k))]
      change gibbsResolvedNoiseComplex (gibbsResolvedModeAmplitude 2 (n+1) L mass (r i))
        (r i) (flip i) (fun k => z (2*k)) = _
      congr 1
      funext b
      unfold gibbsResolvedModeAmplitude
      rw [Real.sqrt_mul (by split_ifs <;> norm_num)]
    filter_upwards [hS (A n) (fun i => v n i), ae_all_iff.mpr he] with z hz hmode
    rw [hz, coarseWickCarrier_eq_sum (n+1) j R L mass s hL.ne' (by omega) (by omega)]
    have hb : (fun i : Box R => gibbsSiteMode 2 (n+1) (gibbsOrientedSiteSample (n+1) (D n) L mass z) (integerLatticeMode 2 (n+1) (p i))) = (fun i => (v n i : ℂ) * Z i z) := funext hmode
    change (∑ q ∈ outputBox j R, insertMode s q (gibbsOutputModePolynomial p q j (A n) (fun i => (v n i : ℂ) * Z i z))) = ∑ q ∈ outputBox j R, insertMode s q (gibbsOutputModePolynomial p q j (A n) (fun i => gibbsSiteMode 2 (n+1) (gibbsOrientedSiteSample (n+1) (D n) L mass z) (integerLatticeMode 2 (n+1) (p i))))
    rw [hb]
  · filter_upwards [hS Q.coeff (fun i => vL i)] with z hz
    rw [hz]
    have hb : (fun i : Box R => (vL i : ℂ) * Z i z) =
        (fun i => gibbsResolvedNoiseComplex (gibbsResolvedTorusAmplitude 2 L mass (r i))
          (r i) (flip i) (fun k => z (2*k))) := by
      funext i
      rw [← resolvedNoise_eq (vL i) (r i) (flip i) (fun k => z (2*k))]
      congr 1
      funext b
      unfold gibbsResolvedTorusAmplitude
      rw [Real.sqrt_mul (by split_ifs <;> norm_num)]
    change (∑ q ∈ outputBox j R, insertMode s q (gibbsOutputModePolynomial p q j Q.coeff _)) =
      ∑ q ∈ outputBox j R, insertMode s q (gibbsOutputModePolynomial p q j Q.coeff _)
    rw [hb]

#print axioms gibbsActualCoarseWickCarrier_L2
end Pphi2Clean.UpstreamLattice
