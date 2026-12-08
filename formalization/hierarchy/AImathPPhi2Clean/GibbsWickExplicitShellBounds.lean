import AImathPPhi2Clean.GibbsSobolevWeightShell
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SumIntegralComparisons

noncomputable section
open Set MeasureTheory
namespace Pphi2Clean.UpstreamLattice

theorem gibbsShiftedPSeries_bound (a : ℝ) (ha : a < -1) :
    (∑' n : ℕ, ((n : ℝ) + 1) ^ a) ≤ 1 + 1 / (-a - 1) := by
  let f : ℝ → ℝ := fun x => x ^ a
  have hs : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ a) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr ha)
  have hanti : AntitoneOn f (Ici (1 : ℝ)) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (by have hx : 1 ≤ x := hx; linarith) hxy (by linarith)
  have hint : IntegrableOn f (Ioi (1 : ℝ)) := integrableOn_Ioi_rpow_of_lt ha zero_lt_one
  have h := AntitoneOn.tsum_comp_add_le_integral (f := f) 1 (by simpa only [Nat.cast_one] using hanti) (by simpa only [Nat.cast_one] using hint)
    (fun x hx => Real.rpow_nonneg
      ((Nat.cast_nonneg 1).trans (show (↑(1 : ℕ) : ℝ) < x from hx).le) a)
  have hi : (∫ x in Ioi ((1 : ℕ) : ℝ), f x) = -1 / (a + 1) := by
    simp only [Nat.cast_one, f, integral_Ioi_rpow_of_lt ha zero_lt_one, Real.one_rpow, neg_div]
  rw [hi] at h
  rw [hs.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_add, Real.one_rpow]
  apply add_le_add_right
  simpa only [f, Nat.cast_add, Nat.cast_one, Real.one_rpow, div_eq_mul_inv, neg_mul, one_mul, neg_one_mul,
    show -a - 1 = -(a + 1) by ring, inv_neg] using h

theorem gibbsShellMajorant_explicit_bound (C u : ℝ) (hC : 0 ≤ C) (hu : 1 < u)
    (hu2 : u ≤ 2) :
    (∑' r : ℕ, gibbsShellMajorant C u r) ≤
      8 * max 1 ((2 * C) ^ (2 : ℕ)) * (1 + 1 / (2 * (u - 1))) := by
  have hp := gibbsShiftedPSeries_bound (1 - 2 * u) (by linarith)
  have hc : (2 * C) ^ u ≤ max 1 ((2 * C) ^ (2 : ℕ)) := by
    by_cases h : 2 * C ≤ 1
    · exact (Real.rpow_le_one (by positivity) h (by linarith)).trans (le_max_left ..)
    · rw [← Real.rpow_natCast]
      exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by simpa using hu2)).trans (le_max_right ..)
  unfold gibbsShellMajorant
  rw [tsum_mul_left]
  have he : -(1 - 2 * u) - 1 = 2 * (u - 1) := by ring
  rw [he] at hp
  exact mul_le_mul (mul_le_mul_of_nonneg_left hc (by norm_num)) hp
    (tsum_nonneg fun _ => by positivity) (by positivity)

theorem gibbsSobolevWeightShell_explicit_bound (t : ℝ) (ht : 4 ≤ t) :
    (∑' r : ℕ, gibbsSobolevWeightShellMajorant t r) ≤ 12 := by
  have hs := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by norm_num : (-3 : ℝ) < -1))
  have hp := gibbsShiftedPSeries_bound (-3) (by norm_num)
  calc
    _ ≤ ∑' r : ℕ, 8 * ((r : ℝ) + 1) ^ (-3 : ℝ) := by
      refine (gibbsSobolevWeightShellMajorant_summable t (by linarith)).tsum_le_tsum (fun r => ?_) ?_
      · unfold gibbsSobolevWeightShellMajorant
        let x : ℝ := r + 1
        have hx : 1 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) r]
        calc
          _ ≤ (8 * x) * x ^ (-t) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            dsimp [x]
            linarith
          _ = 8 * x ^ (1 - t) := by
            rw [show 1 - t = 1 + (-t) by ring, Real.rpow_add (by linarith : 0 < x), Real.rpow_one]
            ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (by linarith)) (by norm_num)
      · simpa only [Nat.cast_add, Nat.cast_one] using hs.mul_left 8
    _ = 8 * ∑' r : ℕ, ((r : ℝ) + 1) ^ (-3 : ℝ) := tsum_mul_left
    _ ≤ 12 := by
      have h : (1 : ℝ) + 1 / (-(-3) - 1) = 3 / 2 := by norm_num
      rw [h] at hp
      linarith

#print axioms gibbsShiftedPSeries_bound
#print axioms gibbsShellMajorant_explicit_bound
#print axioms gibbsSobolevWeightShell_explicit_bound
end Pphi2Clean.UpstreamLattice
