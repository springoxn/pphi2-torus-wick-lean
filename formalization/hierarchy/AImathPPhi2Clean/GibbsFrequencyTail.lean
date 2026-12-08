import AImathPPhi2Clean.GibbsFrequencyShell
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section
namespace Pphi2Clean.UpstreamLattice

open Set MeasureTheory

/-- The scalar shell tail above radius `R`, with the rate needed in the Wick estimate. -/
theorem gibbsShellMajorant_tail_le (C u : ℝ) (hC : 0 ≤ C) (hu : 1 < u) (R : ℕ) :
    (∑' r : ℕ, if R < r then gibbsShellMajorant C u r else 0) ≤
      8 * (2 * C) ^ u * (((R : ℝ) + 1) ^ (2 - 2 * u) / (2 * u - 2)) := by
  let a : ℝ := 1 - 2 * u
  let K : ℝ := 8 * (2 * C) ^ u
  let F (r : ℕ) : ℝ := if R < r then gibbsShellMajorant C u r else 0
  have ha : a < -1 := by dsimp [a]; linarith
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hN : 0 < ((R + 1 : ℕ) : ℝ) := by positivity
  have hs : Summable F := (gibbsShellMajorant_summable C u hu).of_nonneg_of_le
    (fun r ↦ by by_cases hr : R < r <;> simp [F, hr, gibbsShellMajorant] <;> positivity)
    (fun r ↦ by by_cases hr : R < r <;> simp [F, hr, gibbsShellMajorant] <;> positivity)
  have hzero : ∑ r ∈ Finset.range (R + 1), F r = 0 := by
    apply Finset.sum_eq_zero
    intro r hr
    have h := Finset.mem_range.mp hr
    simp [F, show ¬ R < r by omega]
  have hanti : AntitoneOn (fun x : ℝ ↦ x ^ a) (Ici ((R + 1 : ℕ) : ℝ)) := by
    intro x hx y _hxy hxy
    exact Real.rpow_le_rpow_of_nonpos (hN.trans_le hx) hxy (by linarith)
  have hi := hanti.tsum_comp_add_le_integral (R + 1) (integrableOn_Ioi_rpow_of_lt ha hN)
    (fun x hx ↦ Real.rpow_nonneg (hN.trans hx).le _)
  rw [integral_Ioi_rpow_of_lt ha hN] at hi
  change (∑' r, F r) ≤ _
  rw [← hs.sum_add_tsum_nat_add (R + 1), hzero, zero_add]
  calc
    _ = K * (∑' n : ℕ, ((n + (R + 1) + 1 : ℕ) : ℝ) ^ a) := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro n
      simp [F, show R < n + (R + 1) by omega, gibbsShellMajorant, a, K, Nat.cast_add]
    _ ≤ K * (-((R + 1 : ℕ) : ℝ) ^ (a + 1) / (a + 1)) := mul_le_mul_of_nonneg_left hi hK
    _ = _ := by
      simp only [Nat.cast_add, Nat.cast_one, a, K]
      rw [show 1 - 2 * u + 1 = -(2 * u - 2) by ring, ← neg_div_neg_eq]
      rw [show -( -(2 * u - 2)) = 2 * u - 2 by ring, neg_neg]
      rw [show -(2 * u - 2) = 2 - 2 * u by ring]

/-- Uniform quantitative tail of the actual lattice covariance multiplier. -/
theorem gibbsMassWeight_tail_power_le (N R : ℕ) [NeZero N] (L mass u : ℝ)
    (hL : 0 < L) (hm : 0 < mass) (hu : 1 < u) :
    let C := L⁻¹ ^ (2 : ℕ) / min (mass ^ 2) (16 / L ^ 2)
    (∑ p : FinLatticeSites 2 N,
      if R < Pphi2Clean.Continuum.periodicFrequencyRadius 2 N p then
        gibbsMassWeight 2 N L mass p ^ u else 0) ≤
      8 * (2 * C) ^ u * (((R : ℝ) + 1) ^ (2 - 2 * u) / (2 * u - 2)) :=
  (gibbsMassWeight_power_le_shells N L mass u hL hm hu (R < ·)).trans
    (gibbsShellMajorant_tail_le _ u (by positivity) hu R)

#print axioms gibbsMassWeight_tail_power_le
#print axioms gibbsShellMajorant_tail_le
end Pphi2Clean.UpstreamLattice
