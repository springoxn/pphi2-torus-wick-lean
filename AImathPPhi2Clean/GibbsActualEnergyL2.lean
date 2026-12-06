import AImathPPhi2Clean.GibbsOrientedCoarseEnergy

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Pphi2Clean.UpstreamLattice
open Pphi2Clean.Continuum Pphi2Clean.GaussianField

private abbrev EnergyLp := Lp ℝ 2 (gaussianNoiseMeasure 1)

/-- The even coordinates of the common noise themselves form standard product noise. -/
theorem gibbsEvenNoise_preserving :
    MeasurePreserving (fun (z : ℕ → ℝ) n => z (2*n))
      (gaussianNoiseMeasure 1) (gaussianNoiseMeasure 1) := by
  have hi : Function.Injective (fun n : ℕ => 2*n) := by
    intro a b h
    change 2*a = 2*b at h
    omega
  have hm (n : ℕ) : Measurable (fun z : ℕ → ℝ => z (2*n)) := measurable_pi_apply _
  refine ⟨measurable_pi_lambda _ hm, ?_⟩
  rw [((gaussianNoiseMeasure_coordinate_independent 1).precomp hi).map_fun_eq_infinitePi_map hm]
  change Measure.infinitePi (fun n => (gaussianNoiseMeasure 1).map (Function.eval (2*n))) = _
  simp_rw [gaussianNoiseMeasure_coordinate_map]
  rfl


private theorem actualEnergy_memLp (N k : ℕ) [NeZero N]
    (a : Fin k → ℝ) (b L mass : ℝ) (hL : 0 < L) (hm : 0 < mass) :
    let T := latticeCovarianceGJ 2 N (L / (N : ℝ)) mass
      (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm
    MemLp (gibbsMaskedPolynomialEnergy N k a b L mass 1) 2 (finiteCovarianceGaussianMeasure T) := by
  intro T
  unfold gibbsMaskedPolynomialEnergy
  apply MemLp.const_mul
  apply memLp_finsetSum
  intro x _
  have h (j : ℕ) : MemLp (fun ω =>
      wickMonomial j (∑ p, gibbsLatticeMultiplier 2 N L mass 1 p).re
        (ω (gibbsMaskedSiteTest 2 N 1 x))) 2 (finiteCovarianceGaussianMeasure T) := by
    simp only [← eval_wick_eq_wickMonomial]
    exact gibbs_gaussian_polynomial_memLp (finiteCovarianceGaussianMeasure_eval_hasGaussianLaw T _) _
  exact ((h k).const_mul b).add (memLp_finsetSum _ fun j _ => (h j.val).const_mul (a j))

private theorem sqDist (f g : EnergyLp) {u v : (ℕ → ℝ) → ℝ}
    (hu : ⇑f =ᵐ[gaussianNoiseMeasure 1] u) (hv : ⇑g =ᵐ[gaussianNoiseMeasure 1] v) :
    dist f g ^ 2 = ∫ z, (u z - v z)^2 ∂gaussianNoiseMeasure 1 := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub f g, hu, hv] with z hz hzu hzv
  rw [Pi.sub_apply, hzu, hzv] at hz
  rw [hz, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

theorem gibbsOrientedSiteSample_measurable (N R : ℕ) [NeZero N] (L mass : ℝ) :
    Measurable (gibbsOrientedSiteSample N R L mass) := by
  unfold gibbsOrientedSiteSample
  refine ((gibbsResidueToSite_measurable N).comp ?_).comp
    (gibbsNoiseReflect_preserving _).measurable
  apply measurable_pi_lambda
  intro p
  let i : GibbsResidueBlocks N := ⟨gibbsResidueRep N p, gibbsResidueRep_idem N p⟩
  let idx := gibbsSharedResidueIndex N R
  let w (z : ℕ → ℝ) : ℂ :=
    (gibbsResidueAmplitude N L mass i.val false * z (idx (i, false)) : ℝ) +
      (gibbsResidueAmplitude N L mass i.val true * z (idx (i, true)) : ℝ) * Complex.I
  change Measurable (fun z => if gibbsResidueRep N p = p then w z else star (w z))
  have hw : Measurable w := by dsimp [w]; fun_prop
  clear_value w
  split_ifs
  · exact hw
  · exact continuous_star.measurable.comp hw

/-- Full own-variance lattice Wick energies converge on the coupling used for
the continuum spectral energies, without a moment-bound hypothesis. -/
theorem gibbsActualSharedEnergy_L2 (k : ℕ) (hk : 2 ≤ k)
    (a : Fin (k + 1) → ℝ) (L mass : ℝ) (hL : 0 < L) (hm : 0 < mass)
    (r : ℕ → ℕ) (hr : Tendsto r atTop atTop)
    (hb : ∀ n, 4 * r n < n + 1) (hd : ∀ n, k * r n < n + 1) :
    ∃ (H G : ℕ → EnergyLp) (V : EnergyLp),
      Tendsto H atTop (𝓝 V) ∧ Tendsto G atTop (𝓝 V) ∧
      (∀ n, ⇑(H n) =ᵐ[gaussianNoiseMeasure 1] fun z =>
        gibbsMaskedPolynomialEnergy (n+1) k (fun i => a i.castSucc) (a (Fin.last k))
          L mass 1 (gibbsOrientedSiteSample (n+1) (r n) L mass z)) ∧
      (∀ R, ⇑(G R) =ᵐ[gaussianNoiseMeasure 1] fun z =>
        gibbsCanonicalTorusEnergy k R (fun i => a i.castSucc) (a (Fin.last k)) L mass
          (fun n => z (2*n))) := by
  let μ := gaussianNoiseMeasure 1
  let e := fun (z : ℕ → ℝ) n => z (2*n)
  let T : EnergyLp →+ EnergyLp := Lp.compMeasurePreserving e gibbsEvenNoise_preserving
  have hT : Continuous T := (Lp.isometry_compMeasurePreserving gibbsEvenNoise_preserving).continuous
  let X (n : ℕ) := gibbsOrientedSiteSample (n+1) (r n) L mass
  let W (n : ℕ) := gibbsMaskedPolynomialEnergy (n+1) k (fun i => a i.castSucc)
    (a (Fin.last k)) L mass 1
  let C (n : ℕ) := gibbsMaskedPolynomialEnergy (n+1) k (fun i => a i.castSucc)
    (a (Fin.last k)) L mass (gibbsCoarseMask 2 (n+1) (r n))
  have hN (n : ℕ) : 2 * r n < n + 1 := by have := hb n; omega
  have hmem (n : ℕ) : MemLp (W n ∘ X n) 2 μ := by
    have hmap := gibbsOrientedSiteSample_map (n+1) (r n) (hN n) L mass hL hm
    have hW : MemLp (W n) 2 (μ.map (X n)) := by
      rw [hmap]
      exact actualEnergy_memLp (n+1) k _ _ L mass hL hm
    exact hW.comp_of_map (gibbsOrientedSiteSample_measurable ..).aemeasurable
  let H (n : ℕ) : EnergyLp := (hmem n).toLp _
  have hH (n : ℕ) : ⇑(H n) =ᵐ[μ] W n ∘ X n := (hmem n).coeFn_toLp
  obtain ⟨G, V, hG, hGe, hdiag⟩ := gibbsCanonicalCoarseEnergy_diagonal_L2 k hk a L mass hL hm
  obtain ⟨F, hF, hFe⟩ := hdiag r hr (Eventually.of_forall fun n => ⟨hb n, hd n⟩)
  have hC (n : ℕ) : ⇑(T (F n)) =ᵐ[μ] C n ∘ X n := by
    filter_upwards [Lp.coeFn_compMeasurePreserving (F n) gibbsEvenNoise_preserving,
      gibbsEvenNoise_preserving.quasiMeasurePreserving.ae (hFe n),
      gibbsOrientedSiteSample_coarseEnergy_ae (n+1) k (r n) (fun i => a i.castSucc)
        (a (Fin.last k)) L mass hL hm (hb n) (hd n)] with z h₁ h₂ h₃
    exact h₁.trans (h₂.trans (congrArg Complex.re h₃).symm)
  refine ⟨H, T ∘ G, T V, ?_, (hT.tendsto V).comp hG, hH, ?_⟩
  · obtain ⟨D, hD, hRate⟩ := gibbsActualLatticePolynomialEnergy_uniform_rate k hk a L mass hL hm
    have hdist (n : ℕ) : dist (H n) (T (F n)) ^ 2 ≤ D * (((r n : ℝ) + 1) ^ (-(2 : ℝ) / k)) := by
      rw [sqDist _ _ (hH n) (hC n)]
      have hmap := gibbsOrientedSiteSample_map (n+1) (r n) (hN n) L mass hL hm
      have hX : AEMeasurable (X n) μ :=
        (gibbsOrientedSiteSample_measurable ..).aemeasurable
      have hW : Measurable (W n) := gibbsMaskedPolynomialEnergy_measurable ..
      have hB : Measurable (C n) := gibbsMaskedPolynomialEnergy_measurable ..
      change (∫ z, (W n (X n z) - C n (X n z)) ^ 2 ∂μ) ≤ _
      have hI : Measurable (fun ω => (W n ω - C n ω)^2) := (hW.sub hB).pow_const 2
      rw [← integral_map hX hI.aestronglyMeasurable]
      change (∫ ω, (W n ω - C n ω)^2 ∂(gaussianNoiseMeasure 1).map
        (gibbsOrientedSiteSample (n+1) (r n) L mass)) ≤ _
      rw [hmap]
      simpa only [W, C, gibbsMaskedPolynomialEnergy_sub_eq_wickError] using hRate (n+1) (r n)
    have hk' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hc : Tendsto (fun n => (r n : ℝ) + 1) atTop atTop :=
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).comp hr
    have hpow : Tendsto (fun n => ((r n : ℝ) + 1) ^ (-(2 : ℝ) / k)) atTop (𝓝 0) := by
      simp only [neg_div]
      exact (tendsto_rpow_neg_atTop (div_pos (by norm_num : (0:ℝ) < 2) hk')).comp hc
    have hbound := (tendsto_const_nhds (x := D)).mul hpow
    simp only [mul_zero] at hbound
    have hTF := (hT.tendsto V).comp hF
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    apply eventually_atTop.mp
    filter_upwards [hbound.eventually (gt_mem_nhds (show 0 < (ε/2)^2 by positivity)),
      hTF.eventually (Metric.ball_mem_nhds (T V) (show 0 < ε/2 by positivity))] with n hn hf
    have hlt : dist (H n) (T (F n)) < ε/2 := by
      change D * (((r n : ℝ) + 1) ^ (-(2 : ℝ) / k)) < (ε/2)^2 at hn
      nlinarith [hdist n, dist_nonneg (x := H n) (y := T (F n))]
    change dist (T (F n)) (T V) < ε/2 at hf
    linarith [dist_triangle (H n) (T (F n)) (T V)]
  · intro R
    exact (Lp.coeFn_compMeasurePreserving (G R) gibbsEvenNoise_preserving).trans
      (gibbsEvenNoise_preserving.quasiMeasurePreserving.ae (hGe R))

#print axioms gibbsEvenNoise_preserving

/-- A growing radius valid at every mesh, including the smallest grids. -/
def gibbsSharedCutoffRadius (k n : ℕ) : ℕ := n / max 4 k

theorem gibbsSharedCutoffRadius_spec (k : ℕ) :
    Tendsto (gibbsSharedCutoffRadius k) atTop atTop ∧
      (∀ n, 4 * gibbsSharedCutoffRadius k n < n+1) ∧
      (∀ n, k * gibbsSharedCutoffRadius k n < n+1) := by
  have hp : 0 < max 4 k := lt_of_lt_of_le (by decide) (le_max_left _ _)
  refine ⟨tendsto_atTop.mpr ?_, ?_, ?_⟩
  · intro b
    filter_upwards [eventually_ge_atTop (b * max 4 k)] with n hn
    exact (Nat.le_div_iff_mul_le hp).2 hn
  · intro n
    exact Nat.lt_succ_of_le ((Nat.mul_le_mul_right _ (le_max_left 4 k)).trans (by
      rw [Nat.mul_comm]
      exact Nat.div_mul_le_self n _))
  · intro n
    exact Nat.lt_succ_of_le ((Nat.mul_le_mul_right _ (le_max_right 4 k)).trans (by
      rw [Nat.mul_comm]
      exact Nat.div_mul_le_self n _))
#print axioms gibbsActualSharedEnergy_L2
#print axioms gibbsSharedCutoffRadius_spec
end Pphi2Clean.UpstreamLattice
