import AImathPPhi2Clean.GibbsActualSobolevCutoff
import AImathPPhi2Clean.GibbsWickYoungMonotone
import AImathPPhi2Clean.GibbsSharedNyquistCoordinates

noncomputable section
namespace Pphi2Clean.UpstreamLattice
open Pphi2Clean.Continuum

/-- A symmetric Nyquist mode's continuous Sobolev weight is bounded by the
nearest-residue lattice weight. -/
theorem gibbsNyquistSobolevWeight_le_residue (N : ℕ) [NeZero N]
    (s : ℝ) (hs : 0 < s) (q : Fin 2 → ℤ)
    (hq : q ∈ symmetricNyquistModes 2 N) :
    optimalRegularityFourierWeight 2 s q ≤
      (gibbsSobolevWeightNN N s (integerLatticeMode 2 N q) : ℝ) := by
  haveI : Nonempty (Fin 2) := ⟨⟨0, by decide⟩⟩
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup
    (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty
      (fun i : Fin 2 => min (integerLatticeMode 2 N q i).val
        (N - (integerLatticeMode 2 N q i).val))
  have hcoord := symmetricNyquistMode_coordinate_distance_eq 2 N q hq i
  have hcoordR :
      ((min (integerLatticeMode 2 N q i).val
        (N - (integerLatticeMode 2 N q i).val) : ℕ) : ℝ) =
        |(q i : ℝ)| := by
    rw [hcoord]
    have hInt : (Int.natAbs (q i) : ℤ) = |q i| := Int.natCast_natAbs _
    have hReal := congrArg (fun z : ℤ => (z : ℝ)) hInt
    simpa only [Int.cast_natCast, Int.cast_abs] using hReal
  have hradius :
      (periodicFrequencyRadius 2 N (integerLatticeMode 2 N q) : ℝ) ^ 2 ≤
        ∑ i : Fin 2, (q i : ℝ) ^ 2 := by
    unfold periodicFrequencyRadius
    rw [heq, hcoordR]
    have hsingle := Finset.single_le_sum
      (s := Finset.univ) (fun z hz => sq_nonneg (q z : ℝ)) hi
    simpa only [sq_abs] using hsingle
  have hbase :
      1 + (periodicFrequencyRadius 2 N (integerLatticeMode 2 N q) : ℝ) ^ 2 ≤
        1 + ∑ i : Fin 2, (q i : ℝ) ^ 2 := by linarith
  have hweight := Real.rpow_le_rpow_of_nonpos
    (by positivity : 0 < 1 + (periodicFrequencyRadius 2 N
      (integerLatticeMode 2 N q) : ℝ) ^ 2)
    hbase (by linarith : -s ≤ 0)
  change (optimalRegularityFourierWeight 2 s q) ≤
    (1 + (periodicFrequencyRadius 2 N
      (integerLatticeMode 2 N q) : ℝ) ^ 2) ^ (-s)
  simpa [optimalRegularityFourierWeight] using hweight

/-- Squared equal-share coefficients do not increase a residue-uniform,
nonnegative budget after summing over the symmetric Nyquist modes. -/
theorem symmetricNyquistModes_share_sq_budget_le (N : ℕ) [NeZero N]
    (a b : FinLatticeSites 2 N → ℝ)
    (ha : ∀ p, 0 ≤ a p) (hb : ∀ p, 0 ≤ b p)
    (hpoint : ∀ q ∈ symmetricNyquistModes 2 N,
      a (integerLatticeMode 2 N q) ≤ b (integerLatticeMode 2 N q)) :
    (symmetricNyquistModes 2 N).sum (fun q =>
      symmetricNyquistFiberShare 2 N q ^ 2 * a (integerLatticeMode 2 N q)) ≤
        ∑ p : FinLatticeSites 2 N, b p := by
  classical
  have hsumComplex := symmetricNyquistModes_fiberWeighted_sum 2 N
    (fun p => (b p : ℂ))
  have hsumReal : (symmetricNyquistModes 2 N).sum (fun q =>
      symmetricNyquistFiberShare 2 N q * b (integerLatticeMode 2 N q)) =
        ∑ p : FinLatticeSites 2 N, b p := by
    have h := congrArg Complex.re hsumComplex
    simpa [Complex.mul_re] using h
  calc
    _ ≤ (symmetricNyquistModes 2 N).sum (fun q =>
        symmetricNyquistFiberShare 2 N q * b (integerLatticeMode 2 N q)) := by
      apply Finset.sum_le_sum
      intro q hq
      have hmem : q ∈ symmetricNyquistResidueFiber 2 N q := by
        simp [symmetricNyquistResidueFiber, hq]
      have hcard : 1 ≤ (symmetricNyquistResidueFiber 2 N q).card :=
        Finset.one_le_card.mpr ⟨q, hmem⟩
      have hcardR : (1 : ℝ) ≤
          (symmetricNyquistResidueFiber 2 N q).card := by exact_mod_cast hcard
      have hshare0 : 0 ≤ symmetricNyquistFiberShare 2 N q := by
        unfold symmetricNyquistFiberShare
        positivity
      have hshare1 : symmetricNyquistFiberShare 2 N q ≤ 1 := by
        unfold symmetricNyquistFiberShare
        exact inv_le_one_of_one_le₀ hcardR
      have hshareSq : symmetricNyquistFiberShare 2 N q ^ 2 ≤
          symmetricNyquistFiberShare 2 N q := by nlinarith
      calc
        symmetricNyquistFiberShare 2 N q ^ 2 *
            a (integerLatticeMode 2 N q) ≤
          symmetricNyquistFiberShare 2 N q *
            a (integerLatticeMode 2 N q) :=
              mul_le_mul_of_nonneg_right hshareSq (ha _)
        _ ≤ symmetricNyquistFiberShare 2 N q *
            b (integerLatticeMode 2 N q) :=
              mul_le_mul_of_nonneg_left (hpoint q hq) hshare0
    _ = ∑ p : FinLatticeSites 2 N, b p := hsumReal

/-- Passing from residue frequencies to symmetric Nyquist modes preserves a
nonnegative weighted second-moment bound. -/
theorem symmetricNyquistSobolev_weighted_budget_le (N : ℕ) [NeZero N]
    (s : ℝ) (hs : 0 < s) (c : FinLatticeSites 2 N → ℝ)
    (hc : ∀ p, 0 ≤ c p) :
    (symmetricNyquistModes 2 N).sum (fun q =>
      symmetricNyquistFiberShare 2 N q ^ 2 *
        (optimalRegularityFourierWeight 2 s q * c (integerLatticeMode 2 N q))) ≤
      ∑ p : FinLatticeSites 2 N, (gibbsSobolevWeightNN N s p : ℝ) * c p := by
  let b (p : FinLatticeSites 2 N) := (gibbsSobolevWeightNN N s p : ℝ) * c p
  have hb (p : FinLatticeSites 2 N) : 0 ≤ b p :=
    mul_nonneg (NNReal.coe_nonneg _) (hc p)
  calc
    _ ≤ (symmetricNyquistModes 2 N).sum (fun q =>
        symmetricNyquistFiberShare 2 N q ^ 2 * b (integerLatticeMode 2 N q)) := by
      apply Finset.sum_le_sum
      intro q hq
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (gibbsNyquistSobolevWeight_le_residue N s hs q hq)
          (hc _)) (sq_nonneg _)
    _ ≤ _ := symmetricNyquistModes_share_sq_budget_le N b b hb hb (fun _ _ => le_rfl)

/-- The exact Gaussian Wick-coefficient variance mass, after Sobolev weighting
and symmetric Nyquist splitting, is bounded by the lattice residue budget. -/
theorem gibbsActualWickNyquistVariance_mass_budget_le
    (N j R : ℕ) [NeZero N] (L mass s : ℝ)
    (hm : 0 < mass) (hs : 0 < s) (hj : 0 < j) :
    (symmetricNyquistModes 2 N).sum (fun q =>
      symmetricNyquistFiberShare 2 N q ^ 2 *
        (optimalRegularityFourierWeight 2 s q *
          ((j.factorial : ℝ) *
            ((finiteGroupConvolutionPower (gibbsMassWeightNN N L mass hm)
                (j - 1) (integerLatticeMode 2 N q) : ℝ) -
             (finiteGroupConvolutionPower
                (gibbsMassWeightNNCoarse N R L mass hm) (j - 1)
                (integerLatticeMode 2 N q) : ℝ))))) ≤
      ∑ p : FinLatticeSites 2 N,
        (gibbsSobolevWeightNN N s p : ℝ) *
          ((j.factorial : ℝ) *
            ((finiteGroupConvolutionPower (gibbsMassWeightNN N L mass hm)
                (j - 1) p : ℝ) -
             (finiteGroupConvolutionPower
                (gibbsMassWeightNNCoarse N R L mass hm) (j - 1) p : ℝ))) := by
  let full := finiteGroupConvolutionPower (gibbsMassWeightNN N L mass hm) (j - 1)
  let coarse := finiteGroupConvolutionPower
    (gibbsMassWeightNNCoarse N R L mass hm) (j - 1)
  let c (p : FinLatticeSites 2 N) : ℝ :=
    (j.factorial : ℝ) * ((full p : ℝ) - (coarse p : ℝ))
  have hmono : ∀ p : FinLatticeSites 2 N, coarse p ≤ full p := by
    intro p
    exact Pphi2Clean.finiteGroupConvolutionPower_mono
      (gibbsMassWeightNNCoarse N R L mass hm)
      (gibbsMassWeightNN N L mass hm)
      (gibbsMassWeightNNCoarse_le N R L mass hm) (j - 1) p
  have hc : ∀ p : FinLatticeSites 2 N, 0 ≤ c p := by
    intro p
    dsimp [c]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast hmono p))
  simpa [c, full, coarse, mul_assoc, mul_left_comm, mul_comm] using
    (symmetricNyquistSobolev_weighted_budget_le N s hs c hc)

#print axioms symmetricNyquistSobolev_weighted_budget_le
#print axioms gibbsNyquistSobolevWeight_le_residue
#print axioms symmetricNyquistModes_share_sq_budget_le
#print axioms gibbsActualWickNyquistVariance_mass_budget_le
end Pphi2Clean.UpstreamLattice
