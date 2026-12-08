import AImathPPhi2Clean.GibbsNelsonMarkov

noncomputable section
open MeasureTheory Filter
namespace Pphi2Clean.UpstreamLattice
open Pphi2Clean.Continuum

private theorem gibbsNelson_cutoff_cancels_growth (k n : ℕ) (hk : 0 < k) (hn : 0 < n) :
    (n : ℝ)^k * ((n^(k*k) : ℕ) + (1 : ℝ)) ^ (-(1 : ℝ)/k) ≤ 1 := by
  have hx : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hneg : -(1 : ℝ) / k ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hk'.le
  have hcast : ((n^(k*k) : ℕ) : ℝ) = (n : ℝ)^(k*k) := Nat.cast_pow ..
  rw [hcast]
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
    (pow_pos hx _) (le_add_of_nonneg_right zero_le_one) hneg) (pow_nonneg hx.le _)).trans_eq ?_
  rw [← Real.rpow_natCast_mul hx.le, show ((k*k : ℕ) : ℝ) * (-(1 : ℝ)/k) = -(k : ℝ) by
    push_cast; field_simp, Real.rpow_neg hx.le, Real.rpow_natCast,
    mul_inv_cancel₀ (pow_ne_zero _ hx.ne')]

/-- A polynomial-in-order bound with the existing cutoff exponent suffices
for every exponential rate. The actual Gaussian moment estimate is an input. -/
theorem gibbsNelson_exp_tail_of_polynomial_moments (k : ℕ) (hk : 0 < k) (he : Even k)
    (a : Fin k → ℝ) (b : ℝ) (hb : 0 < b) (L mass : ℝ) (hL : 0 < L) (hm : 0 < mass)
    (C : ℝ) (hC : 0 ≤ C)
    (hMom : ∀ (p R N : ℕ) [NeZero N], 2 ≤ p →
      let V := gibbsMaskedPolynomialEnergy N k a b L mass (fun _ ↦ 1)
      let W := gibbsMaskedPolynomialEnergy N k a b L mass (gibbsCoarseMask 2 N R)
      let μ := finiteCovarianceGaussianMeasure (latticeCovarianceGJ 2 N (L / (N : ℝ)) mass
        (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm)
      (∫⁻ ω, ENNReal.ofReal (|V ω - W ω| ^ p) ∂μ) ≤
        ENNReal.ofReal ((C * ((p : ℝ)^k * ((R : ℝ)+1) ^ (-(1 : ℝ)/k))) ^ p))
    (rate : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ (N : ℕ) [NeZero N],
      let V := gibbsMaskedPolynomialEnergy N k a b L mass (fun _ ↦ 1)
      let μ := finiteCovarianceGaussianMeasure (latticeCovarianceGJ 2 N (L / (N : ℝ)) mass
        (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm)
      μ {ω | V ω ≤ -(n : ℝ)} ≤ ENNReal.ofReal (Real.exp (-(n : ℝ) * rate)) := by
  apply gibbsNelson_exp_tail_of_moments k (k*k) hk he a b hb L mass hL hm rate
  have ht : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2 : ℕ), ht.eventually (eventually_ge_atTop
    (2*C / Real.exp (-rate)))] with n hn hnc N _
  refine (hMom n (n^(k*k)) N hn).trans (ENNReal.ofReal_le_ofReal ?_)
  apply pow_le_pow_left₀ (by positivity)
  calc
    _ ≤ C * 1 := mul_le_mul_of_nonneg_left
      (gibbsNelson_cutoff_cancels_growth k n hk (by omega)) hC
    _ ≤ (n : ℝ)/2 * Real.exp (-rate) := by
      have hh := (div_le_iff₀ (Real.exp_pos (-rate))).mp hnc
      linarith

#print axioms gibbsNelson_exp_tail_of_polynomial_moments
end Pphi2Clean.UpstreamLattice
