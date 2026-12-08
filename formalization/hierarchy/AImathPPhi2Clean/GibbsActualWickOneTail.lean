import AImathPPhi2Clean.GibbsWickVanishingTail

noncomputable section
open Filter MeasureTheory
open scoped Topology NNReal
namespace Pphi2Clean.UpstreamLattice
open Pphi2Clean.Continuum

/-- A vanishing uniform Gaussian tail for the degree-one site lift. -/
theorem gibbsActualWickOne_gaussian_vanishing_tail (L mass s : ℝ)
    (hL : 0 < L) (hm : 0 < mass) (hs : 0 < s) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
      ∀ (N : ℕ) [NeZero N] (R : ℕ),
        (∫ ω, ‖gibbsActualWickCutoffErrorCarrier N 1 R L mass s ω‖ ^ 2
          ∂finiteCovarianceGaussianMeasure (latticeCovarianceGJ 2 N (L / (N : ℝ)) mass
            (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm)) ≤ err R := by
  let d : ℝ := min 1 s / 4
  let u : ℝ := 1 + d
  let q : ℝ := u / d
  have hd : 0 < d := div_pos (lt_min zero_lt_one hs) (by norm_num)
  have hds : 4*d ≤ s := by dsimp [d]; linarith [min_le_right (1 : ℝ) s]
  have hu : 1 < u := by dsimp [u]; linarith
  have hu0 : 0 < u := by linarith
  have hq : 1 < q := by dsimp [q]; apply (lt_div_iff₀ hd).2; dsimp [u]; linarith
  have hrel : u⁻¹ + q⁻¹ = (1 : ℝ)⁻¹ := by
    dsimp [q]
    field_simp [hu0.ne', hd.ne']
    dsimp [u]
  have hsq : 2 < s * q := by
    dsimp [q]
    rw [← mul_div_assoc]
    apply (lt_div_iff₀ hd).2
    have hsu : s ≤ s*u := by nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hu.le)]
    linarith
  let T R := gibbsActualKernelTailBudget L mass u R hL hm hu
  let S := gibbsSobolevWeightShellBudget (s*q)
  refine ⟨fun R => (T R : ℝ) ^ (1/u) * (S : ℝ) ^ (1/q), ?_, ?_⟩
  · have hbase : Tendsto (fun R : ℕ => (R : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have hdecay : Tendsto (fun R : ℕ => ((R : ℝ) + 1) ^ (2 - 2*u)) atTop (𝓝 0) := by
      convert (tendsto_rpow_neg_atTop (show 0 < 2*u-2 by linarith)).comp hbase using 1
      ext R
      congr 1
      ring
    have hT : Tendsto (fun R => (T R : ℝ)) atTop (𝓝 0) := by
      change Tendsto (fun R : ℕ => 8 * (2 * (L⁻¹ ^ (2 : ℕ) / min (mass ^ 2) (16 / L ^ 2))) ^ u *
        (((R : ℝ) + 1) ^ (2 - 2*u) / (2*u-2))) atTop (𝓝 0)
      simpa using (hdecay.div_const (2*u-2)).const_mul
        (8 * (2 * (L⁻¹ ^ (2 : ℕ) / min (mass ^ 2) (16 / L ^ 2))) ^ u)
    have hpow : Tendsto (fun R => (T R : ℝ) ^ (1/u)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.zero_rpow (one_div_pos.mpr hu0).ne'] using
        (Real.continuousAt_rpow_const 0 (1/u) (Or.inr (one_div_nonneg.mpr hu0.le))).tendsto.comp hT
    simpa only [zero_mul] using hpow.mul_const ((S : ℝ) ^ (1/q))
  · intro N hN R
    let f := gibbsMassWeightNN N L mass hm
    let g := gibbsMassWeightNNCoarse N R L mass hm
    let w := gibbsSobolevWeightNN N s
    have ht : (∑ x, (f x - g x) ^ u) ≤ T R := by
      apply gibbsMassWeightNN_tail_sum_le N R L mass u hu0 hm (T R)
      refine le_trans (Finset.sum_le_sum (fun p _ => ?_)) (gibbsMassWeight_tail_power_le N R L mass u hL hm hu)
      by_cases hp : R < periodicFrequencyRadius 2 N p
      · rw [ite_eq_left hp]
        split_ifs <;> simp [Real.zero_rpow hu0.ne', Real.rpow_nonneg (show 0 ≤ gibbsMassWeight 2 N L mass p from (f p).coe_nonneg)]
      · rw [ite_eq_right hp, ite_eq_left (Or.inr (Nat.le_of_not_gt hp)), Real.zero_rpow hu0.ne']
    have hw : (∑ x, w x ^ q) ≤ S := gibbsSobolevWeightNN_power_sum_le_shells N s q hsq
    have hh := (finiteGroupWeightedHolder_nonneg (fun x => f x - g x) w hu (by linarith) hrel).trans
      (mul_le_mul' (NNReal.rpow_le_rpow ht (by positivity)) (NNReal.rpow_le_rpow hw (by positivity)))
    have hr := NNReal.coe_le_coe.mpr hh
    push_cast at hr
    refine (gibbsActualWickCutoffErrorCarrier_gaussian_integral_norm_sq_le_lattice_budget
      N 1 R L mass s hL hm hs (by decide)).trans ?_
    simp only [Nat.sub_self, finiteGroupConvolutionPower, Nat.factorial_one, Nat.cast_one]
    change (∑ x : FinLatticeSites 2 N, (w x : ℝ) * ((1 : ℝ) * ((f x : ℝ) - (g x : ℝ)))) ≤ _
    have hco (x : FinLatticeSites 2 N) : ((f x - g x : ℝ≥0) : ℝ) = (f x : ℝ) - (g x : ℝ) :=
      NNReal.coe_sub (gibbsMassWeightNNCoarse_le N R L mass hm x)
    simp_rw [hco] at hr
    simpa only [one_mul, mul_comm] using hr

#print axioms gibbsActualWickOne_gaussian_vanishing_tail
end Pphi2Clean.UpstreamLattice
