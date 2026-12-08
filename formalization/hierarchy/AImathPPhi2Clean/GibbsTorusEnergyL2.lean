import AImathPPhi2Clean.GibbsNestedCutoff
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.LpSpace.Complete

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Pphi2Clean.UpstreamLattice
open Pphi2Clean.Continuum Pphi2Clean.GaussianField UnitAddTorus

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
private abbrev Box (R : ℕ) := Fin 2 → Fin (2 * R + 1)

/-- Physical-area-normalized continuum Wick energy at a signed Fourier cutoff. -/
def gibbsCanonicalTorusEnergy (k R : ℕ) (a : Fin k → ℝ) (lead L mass : ℝ)
    (z : ℕ → ℝ) : ℝ :=
  let q := torusIntegerFrequencyMode 2 R
  let v := (((L : ℂ)⁻¹ ^ 2 *
    ∑ i : Box R, ((torusMassSymbol 2 L mass (q i) : ℂ))⁻¹).re)
  let Q := (gibbsWickPotential k a lead v).map Complex.ofRealHom
  ((L : ℂ)^2 * ∫ x : UnitAddTorus (Fin 2),
    Q.eval (∑ i, let p := gibbsNoiseRepresentative (q i)
      gibbsResolvedNoiseComplex (gibbsResolvedTorusAmplitude 2 L mass p) p
        (decide (p ≠ q i)) z * mFourier (q i) x)).re

private abbrev EnergyLp := Lp ℝ 2 (gaussianNoiseMeasure 1)

private theorem realFixedBox (k R : ℕ) (a : Fin k → ℝ) (lead L mass : ℝ) (hm : 0 < mass) :
    ∃ (F : ℕ → EnergyLp) (G : EnergyLp),
      Tendsto F atTop (𝓝 G) ∧
      (∀ n, ⇑(F n) =ᵐ[gaussianNoiseMeasure 1]
        fun z => (gibbsCanonicalCoarseEnergy (n+1) k R a lead L mass z).re) ∧
      (⇑G =ᵐ[gaussianNoiseMeasure 1] gibbsCanonicalTorusEnergy k R a lead L mass) := by
  let q := torusIntegerFrequencyMode 2 R
  let p := fun i => gibbsNoiseRepresentative (q i)
  let b := fun i => decide (p i ≠ q i)
  obtain ⟨F, G, hF, hFn, hG⟩ := gibbsResolvedCoarseEnergy_countable_L2 k R L mass hm p b a lead
  let T := Complex.reCLM.compLpL 2 (gaussianNoiseMeasure 1)
  refine ⟨T ∘ F, T G, (T.continuous.tendsto _).comp hF, ?_, ?_⟩
  · intro n
    filter_upwards [Complex.reCLM.coeFn_compLpL (F n), hFn n] with z hz hz'
    exact hz.trans (congrArg Complex.re hz')
  · filter_upwards [Complex.reCLM.coeFn_compLpL G, hG] with z hz hz'
    exact hz.trans (congrArg Complex.re hz')

private theorem sqDist_eq (f g : EnergyLp) {u v : (ℕ → ℝ) → ℝ}
    (hu : ⇑f =ᵐ[gaussianNoiseMeasure 1] u) (hv : ⇑g =ᵐ[gaussianNoiseMeasure 1] v) :
    dist f g ^ 2 = ∫ z, (u z - v z)^2 ∂gaussianNoiseMeasure 1 := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub f g, hu, hv] with z hz hzu hzv
  rw [Pi.sub_apply, hzu, hzv] at hz
  rw [hz, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- The continuum energies inherit the actual lattice two-cutoff bound and
converge in real square mean as the Fourier cutoff is removed. -/
theorem gibbsCanonicalTorusEnergy_L2 (k : ℕ) (hk : 2 ≤ k)
    (a : Fin (k + 1) → ℝ) (L mass : ℝ) (hL : 0 < L) (hm : 0 < mass) :
    ∃ (G : ℕ → EnergyLp) (V : EnergyLp) (D : ℝ), 0 < D ∧
      Tendsto G atTop (𝓝 V) ∧
      (∀ R, ⇑(G R) =ᵐ[gaussianNoiseMeasure 1]
        gibbsCanonicalTorusEnergy k R (fun i => a i.castSucc) (a (Fin.last k)) L mass) ∧
      ∀ R S, dist (G R) (G S) ^ 2 ≤
        D * (((R : ℝ) + 1)^(-(2 : ℝ) / k) + ((S : ℝ) + 1)^(-(2 : ℝ) / k)) := by
  choose F G hF hFn hG using fun R =>
    realFixedBox k R (fun i => a i.castSucc) (a (Fin.last k)) L mass hm
  obtain ⟨D, hD, hbound⟩ := gibbsCanonicalCoarseEnergy_pair_uniform_rate k hk a L mass hL hm
  let b := fun R : ℕ => ((R : ℝ) + 1)^(-(2 : ℝ) / k)
  have hpair (R S : ℕ) : dist (G R) (G S) ^ 2 ≤ D * (b R + b S) := by
    apply le_of_tendsto (((hF R).dist (hF S)).pow 2)
    filter_upwards [eventually_ge_atTop (max (4 * max R S) (k * max R S))] with n hn
    rw [sqDist_eq _ _ (hFn R n) (hFn S n)]
    exact hbound (n+1) R S (by omega) (by omega)
  have hb : Tendsto b atTop (𝓝 0) := by
    have hc : Tendsto (fun R : ℕ => (R : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have hk' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hpow := (tendsto_rpow_neg_atTop (div_pos (by norm_num : (0:ℝ) < 2) hk')).comp hc
    convert hpow using 1
    funext R
    exact congrArg (fun t : ℝ => ((R : ℝ) + 1) ^ t) (neg_div (k : ℝ) (2 : ℝ))
  have hC : CauchySeq G := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    have he := hb.eventually (gt_mem_nhds (show 0 < ε ^ 2 / (2 * D) by positivity))
    obtain ⟨M, hM⟩ := eventually_atTop.mp he
    refine ⟨M, ?_⟩
    intro R hR S hS
    have h := hpair R S
    have hsmall : D * (b R + b S) < ε ^ 2 := by
      calc
        _ < D * (ε ^ 2 / (2 * D) + ε ^ 2 / (2 * D)) :=
          mul_lt_mul_of_pos_left (add_lt_add (hM R hR) (hM S hS)) hD
        _ = _ := by field_simp <;> ring
    nlinarith [dist_nonneg (x := G R) (y := G S)]
  obtain ⟨V, hV⟩ := cauchySeq_tendsto_of_complete hC
  exact ⟨G, V, D, hD, hV, hG, hpair⟩

#print axioms gibbsCanonicalTorusEnergy_L2

/-- Every growing resolved sharp cutoff converges to the same continuum energy. -/
theorem gibbsCanonicalCoarseEnergy_diagonal_L2 (k : ℕ) (hk : 2 ≤ k)
    (a : Fin (k + 1) → ℝ) (L mass : ℝ) (hL : 0 < L) (hm : 0 < mass) :
    ∃ (G : ℕ → EnergyLp) (V : EnergyLp),
      Tendsto G atTop (𝓝 V) ∧
      (∀ R, ⇑(G R) =ᵐ[gaussianNoiseMeasure 1]
        gibbsCanonicalTorusEnergy k R (fun i => a i.castSucc) (a (Fin.last k)) L mass) ∧
      ∀ r : ℕ → ℕ, Tendsto r atTop atTop →
        (∀ᶠ n in atTop, 4 * r n < n + 1 ∧ k * r n < n + 1) →
        ∃ F : ℕ → EnergyLp, Tendsto F atTop (𝓝 V) ∧
          ∀ n, ⇑(F n) =ᵐ[gaussianNoiseMeasure 1] fun z =>
            (gibbsCanonicalCoarseEnergy (n+1) k (r n) (fun i => a i.castSucc)
              (a (Fin.last k)) L mass z).re := by
  obtain ⟨G, V, _, _, hG, hGe, _⟩ := gibbsCanonicalTorusEnergy_L2 k hk a L mass hL hm
  choose F H hF hFe hHe using fun R =>
    realFixedBox k R (fun i => a i.castSucc) (a (Fin.last k)) L mass hm
  have hFH (R : ℕ) : Tendsto (F R) atTop (𝓝 (G R)) := by
    have h : H R = G R := Lp.ext ((hHe R).trans (hGe R).symm)
    simpa only [h] using hF R
  obtain ⟨D, hD, hbound⟩ := gibbsCanonicalCoarseEnergy_pair_uniform_rate k hk a L mass hL hm
  let b := fun R : ℕ => ((R : ℝ) + 1)^(-(2 : ℝ) / k)
  have hb : Tendsto b atTop (𝓝 0) := by
    have hc : Tendsto (fun R : ℕ => (R : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have hk' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hpow := (tendsto_rpow_neg_atTop (div_pos (by norm_num : (0:ℝ) < 2) hk')).comp hc
    convert hpow using 1
    funext R
    exact congrArg (fun t : ℝ => ((R : ℝ) + 1) ^ t) (neg_div (k : ℝ) (2 : ℝ))
  refine ⟨G, V, hG, hGe, fun r hr hmesh => ⟨fun n => F (r n) n, ?_, fun n => hFe (r n) n⟩⟩
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let δ := ε / 3
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let η := δ ^ 2 / (2 * D)
  have hη : 0 < η := by dsimp [η]; positivity
  have hcut : ∀ᶠ R in atTop, b R < η := hb.eventually (gt_mem_nhds hη)
  obtain ⟨R, hR, hRV⟩ := (hcut.and (hG.eventually (Metric.ball_mem_nhds V hδ))).exists
  apply eventually_atTop.mp
  filter_upwards [hmesh, hr.eventually hcut,
    (hFH R).eventually (Metric.ball_mem_nhds (G R) hδ),
    eventually_ge_atTop (max (4 * R) (k * R))] with n hn hnr hnR hN
  have hboth₁ : 4 * max (r n) R < n + 1 := by rcases le_total (r n) R with h | h <;> first | rw [max_eq_right h]; omega | rw [max_eq_left h]; exact hn.1
  have hboth₂ : k * max (r n) R < n + 1 := by rcases le_total (r n) R with h | h <;> first | rw [max_eq_right h]; omega | rw [max_eq_left h]; exact hn.2
  have hsq : dist (F (r n) n) (F R n) ^ 2 ≤ D * (b (r n) + b R) := by
    rw [sqDist_eq _ _ (hFe (r n) n) (hFe R n)]
    exact hbound (n+1) (r n) R hboth₁ hboth₂
  have hsmall : D * (b (r n) + b R) < δ ^ 2 := by
    calc
      _ < D * (η + η) := mul_lt_mul_of_pos_left (add_lt_add hnr hR) hD
      _ = _ := by dsimp [η]; field_simp <;> ring
  have hd : dist (F (r n) n) (F R n) < δ := by
    nlinarith [dist_nonneg (x := F (r n) n) (y := F R n)]
  have ht := dist_triangle (F (r n) n) (F R n) V
  have ht' := dist_triangle (F R n) (G R) V
  change dist (F R n) (G R) < δ at hnR
  change dist (G R) V < δ at hRV
  dsimp [δ] at *
  linarith

#print axioms gibbsCanonicalCoarseEnergy_diagonal_L2
end Pphi2Clean.UpstreamLattice
