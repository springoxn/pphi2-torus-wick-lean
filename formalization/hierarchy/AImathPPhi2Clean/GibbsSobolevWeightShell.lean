import AImathPPhi2Clean.GibbsFrequencyShell

set_option maxHeartbeats 1000000

noncomputable section
namespace Pphi2Clean.UpstreamLattice

open Pphi2Clean.Continuum

/-- A square-shell majorant for the conjugate Sobolev frequency weight.
The exponent t>2 is a convenient sufficient condition for summability. -/
def gibbsSobolevWeightShellMajorant (t : ℝ) (r : ℕ) : ℝ :=
  (8 * (r : ℝ) + 4) * ((r : ℝ) + 1) ^ (-t)

theorem gibbsSobolevWeightShellMajorant_summable (t : ℝ) (ht : 2 < t) :
    Summable (gibbsSobolevWeightShellMajorant t) := by
  have hpow := Real.summable_nat_rpow.mpr (show 1 - t < -1 by linarith)
  have hshift := (summable_nat_add_iff 1).mpr hpow
  have hshift' : Summable (fun r : ℕ => 8 * ((r : ℝ) + 1) ^ (1 - t)) := by
    have heq : (fun r : ℕ => 8 * ((r : ℝ) + 1) ^ (1 - t)) =
        fun r => 8 * (((r + 1 : ℕ) : ℝ) ^ (1 - t)) := by
      funext r
      simp [Nat.cast_add, Nat.cast_one]
    rw [heq]
    exact hshift.mul_left 8
  have hnonneg (r : ℕ) : 0 ≤ gibbsSobolevWeightShellMajorant t r := by
    unfold gibbsSobolevWeightShellMajorant
    positivity
  have hle (r : ℕ) : gibbsSobolevWeightShellMajorant t r ≤
      8 * ((r : ℝ) + 1) ^ (1 - t) := by
    unfold gibbsSobolevWeightShellMajorant
    have hr : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
    have hx : 0 < (r : ℝ) + 1 := by positivity
    have hcoef : 8 * (r : ℝ) + 4 ≤ 8 * ((r : ℝ) + 1) := by nlinarith
    calc
      _ ≤ (8 * ((r : ℝ) + 1)) * ((r : ℝ) + 1) ^ (-t) :=
        mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hx.le _)
      _ = 8 * (((r : ℝ) + 1) ^ (1 : ℝ) * ((r : ℝ) + 1) ^ (-t)) := by
        rw [Real.rpow_one]
        ring
      _ = 8 * ((r : ℝ) + 1) ^ (1 - t) := by
        rw [← Real.rpow_add hx]
        congr 1
  exact hshift'.of_nonneg_of_le hnonneg hle

/-- Uniform finite-grid summability of the max-radius Sobolev weight. -/
theorem gibbsSobolevWeight_power_sum_le_shells (N : ℕ) [NeZero N]
    (t : ℝ) (ht : 2 < t) :
    (∑ p : FinLatticeSites 2 N,
      (1 + (periodicFrequencyRadius 2 N p : ℝ) ^ 2) ^ (-t)) ≤
      ∑' r : ℕ, gibbsSobolevWeightShellMajorant t r := by
  let rho := periodicFrequencyRadius 2 N
  let shells := Finset.univ.image rho
  let F (p : FinLatticeSites 2 N) := (1 + (rho p : ℝ) ^ 2) ^ (-t)
  let M (r : ℕ) := gibbsSobolevWeightShellMajorant t r
  have hM (r : ℕ) : 0 ≤ M r := by
    dsimp [M, gibbsSobolevWeightShellMajorant]
    positivity
  have hsum : Summable M := gibbsSobolevWeightShellMajorant_summable t ht
  change (∑ p, F p) ≤ ∑' r, M r
  rw [← Finset.sum_fiberwise_of_maps_to (t := shells) (g := rho)
    (fun p hp => Finset.mem_image_of_mem rho hp) F]
  refine le_trans (Finset.sum_le_sum fun r hr => ?_)
    (hsum.sum_le_tsum shells fun r hr => hM r)
  have hfiber : (∑ p ∈ Finset.univ.filter (fun p : FinLatticeSites 2 N => rho p = r),
      F p) ≤ M r := by
    let x : ℝ := (r : ℝ) + 1
    have hx : 0 < x := by dsimp [x]; positivity
    have hbase : x ≤ 1 + (r : ℝ) ^ 2 := by
      by_cases hr0 : r = 0
      · simp [x, hr0]
      · have hr1 : 1 ≤ r := by omega
        dsimp [x]
        have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
        nlinarith [sq_nonneg ((r : ℝ) - 1)]
    have hpoint : (1 + (r : ℝ) ^ 2) ^ (-t) ≤ x ^ (-t) :=
      Real.rpow_le_rpow_of_nonpos hx hbase (by linarith)
    calc
      _ ≤ ∑ p ∈ Finset.univ.filter
          (fun p : FinLatticeSites 2 N => rho p = r), x ^ (-t) := by
            apply Finset.sum_le_sum
            intro p hp
            simp only [F, (Finset.mem_filter.mp hp).2]
            exact hpoint
      _ ≤ (8 * (r : ℝ) + 4) * x ^ (-t) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            have hcard := gibbsFrequencyShell_card N r
            have hcardR : (↑(Finset.univ.filter
                (fun p : FinLatticeSites 2 N => rho p = r)).card : ℝ) ≤
                8 * (r : ℝ) + 4 := by
              exact_mod_cast hcard
            exact mul_le_mul_of_nonneg_right hcardR
              (Real.rpow_nonneg hx.le _)
      _ = M r := by
            dsimp [M, gibbsSobolevWeightShellMajorant, x]
  exact hfiber

#print axioms gibbsSobolevWeightShellMajorant_summable
#print axioms gibbsSobolevWeight_power_sum_le_shells

end Pphi2Clean.UpstreamLattice
