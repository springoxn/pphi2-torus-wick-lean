import AImathPPhi2Clean.GibbsCoarseEnergyLower
import AImathPPhi2Clean.NelsonBridge

noncomputable section
open MeasureTheory Filter Asymptotics
open scoped Topology

namespace Pphi2Clean.UpstreamLattice
open Pphi2Clean.Continuum

/-- Any fixed polynomial cutoff radius is eventually admissible for the
smooth half of the Nelson split, uniformly in the actual lattice mesh. -/
theorem gibbsCoarseEnergy_polynomial_cutoff (k d : ℕ) (hk : 0 < k) (he : Even k)
    (a : Fin k → ℝ) (b : ℝ) (hb : 0 < b) (L mass : ℝ) (hL : 0 < L)
    (hm : 0 < mass) :
    ∀ᶠ n : ℕ in atTop, ∀ (N : ℕ) [NeZero N]
      (ω : WeakDual ℝ (FinLatticeSites 2 N → ℝ)),
      let g := gibbsMaskedSiteTest 2 N (gibbsCoarseMask 2 N (n^d))
      let c := (∑ p, gibbsLatticeMultiplier 2 N L mass (gibbsCoarseMask 2 N (n^d)) p).re
      (-(n : ℝ)/2 ≤ (L / (N : ℝ)) ^ (2 : ℕ) * ∑ x,
        (b * wickMonomial k c (ω (g x)) + ∑ i, a i * wickMonomial i.val c (ω (g x)))) := by
  obtain ⟨K, hK, hbound⟩ := gibbsCoarseEnergy_lower k hk he a b hb L mass hL hm
  let C : ℝ := L⁻¹ ^ (2 : ℕ) / min (mass ^ 2) (16 / L ^ 2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let D : ℝ := 1 + 16*C*(1 + Real.log 3 + d)
  have hD : 0 < D := by
    have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 3)
    dsimp [D]; positivity
  have hh := (isLittleO_log_rpow_rpow_atTop (k : ℝ) (s := 1) zero_lt_one).def
    (show 0 < (1:ℝ)/(2*(K*D^k)) by positivity)
  have ht : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually hh, eventually_ge_atTop (1 : ℕ),
    ht.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 1)] with n hn hn1 hlog N _ ω
  have hn1r : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hnp : 0 < (n : ℝ)^d := by positivity
  have hlog' : Real.log (↑(2 * n ^ d : ℕ) + 1) ≤ Real.log 3 + d * Real.log n := by
    calc
      _ ≤ Real.log (3 * (n : ℝ)^d) := by
        apply Real.log_le_log (by positivity)
        push_cast
        linarith [one_le_pow₀ hn1r (n := d)]
      _ = _ := by rw [Real.log_mul (by norm_num) hnp.ne', Real.log_pow]
  let J := 1 + 16*C*(1 + Real.log (↑(2 * n ^ d : ℕ) + 1))
  have hJ : 1 ≤ J := by
    have hcast : (0 : ℝ) ≤ ↑(2 * n ^ d : ℕ) := Nat.cast_nonneg _
    have : 0 ≤ Real.log (↑(2 * n ^ d : ℕ) + 1) :=
      Real.log_nonneg (by linarith)
    dsimp [J]; nlinarith
  have hJD : J ≤ D * Real.log n := by
    have h3 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 3)
    have h1 : 0 ≤ 16*C := by positivity
    have h2 : 0 ≤ 1 + Real.log 3 := by linarith
    dsimp [J, D]
    nlinarith only [hlog, mul_le_mul_of_nonneg_left hlog' h1,
      mul_nonneg h1 (mul_nonneg h2 (sub_nonneg.mpr hlog))]
  have hs : Real.sqrt J ≤ J := by
    have hsq := Real.sq_sqrt (show 0 ≤ J by linarith)
    nlinarith [Real.sqrt_nonneg J, sq_nonneg (Real.sqrt J - 1)]
  have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg J) (hs.trans hJD) k
  change ‖Real.log (n : ℝ) ^ (k : ℝ)‖ ≤ _ at hn
  rw [Real.rpow_natCast, Real.norm_of_nonneg (by positivity), Real.rpow_one,
    Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ))] at hn
  have hKpow : K * Real.sqrt J ^ k ≤ (n : ℝ)/2 := by
    refine (mul_le_mul_of_nonneg_left hpow hK.le).trans ?_
    rw [mul_pow, ← mul_assoc]
    have hpos : 0 < K * D^k := by positivity
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    have h := (le_div_iff₀ (by positivity : 0 < 2*(K*D^k))).mp (by simpa [div_eq_inv_mul] using hn)
    linarith only [h, show K * D ^ k * Real.log (n : ℝ) ^ k * 2 =
      Real.log (n : ℝ) ^ k * (2 * (K * D ^ k)) by ring]
  dsimp only
  exact (by linarith : -(n : ℝ)/2 ≤ -(K * Real.sqrt J^k)).trans (hbound N (n^d) ω)

#print axioms gibbsCoarseEnergy_polynomial_cutoff
end Pphi2Clean.UpstreamLattice
