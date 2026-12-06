import AImathPPhi2Clean.GibbsLatticeEnergyRate
import Mathlib.Algebra.Order.Chebyshev

noncomputable section
open MeasureTheory
namespace Pphi2Clean.UpstreamLattice
open Pphi2Clean.Continuum

/-- Difference of full and coarse site energies for a single Wick degree. -/
def gibbsLatticeWickError (N j R : ℕ) [NeZero N] (L mass : ℝ)
    (ω : WeakDual ℝ (FinLatticeSites 2 N → ℝ)) : ℝ :=
  let f := gibbsMaskedSiteTest 2 N (fun _ ↦ 1)
  let g := gibbsMaskedSiteTest 2 N (gibbsCoarseMask 2 N R)
  let c := (∑ p, gibbsLatticeMultiplier 2 N L mass (fun _ ↦ 1) p).re
  let cK := (∑ p, gibbsLatticeMultiplier 2 N L mass (gibbsCoarseMask 2 N R) p).re
  (L / (N : ℝ)) ^ (2 : ℕ) * ∑ x,
    (wickMonomial j c (ω (f x)) - wickMonomial j cK (ω (g x)))

private theorem gibbsLatticeWickError_memLp (N j R : ℕ) [NeZero N] (L mass : ℝ)
    (hL : 0 < L) (hm : 0 < mass) :
    let T := latticeCovarianceGJ 2 N (L / (N : ℝ)) mass
      (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm
    MemLp (gibbsLatticeWickError N j R L mass) 2 (finiteCovarianceGaussianMeasure T) := by
  intro T
  unfold gibbsLatticeWickError
  apply MemLp.const_mul
  apply memLp_finsetSum
  intro x _
  apply MemLp.sub <;> simp only [← eval_wick_eq_wickMonomial] <;>
    exact gibbs_gaussian_polynomial_memLp (finiteCovarianceGaussianMeasure_eval_hasGaussianLaw T _) _

private theorem gibbsLatticeWickError_low (N j R : ℕ) [NeZero N] (L mass : ℝ)
    (hL : 0 < L) (hm : 0 < mass) (hj : j < 2) :
    let T := latticeCovarianceGJ 2 N (L / (N : ℝ)) mass
      (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm
    (∫ ω, gibbsLatticeWickError N j R L mass ω ^ 2 ∂finiteCovarianceGaussianMeasure T) = 0 := by
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · simp [gibbsLatticeWickError]
  · have h := gibbsActualLatticeEnergy_error_sums 2 N 1 R L mass hL hm
    change (∫ ω, gibbsLatticeWickError N 1 R L mass ω ^ 2 ∂_) = _ at h
    dsimp only
    rw [h]
    have hmask : gibbsCoarseMask 2 N R 0 = 1 := by
      simp [gibbsCoarseMask, periodicFrequencyRadius]
    have he : gibbsResidueSum 2 N 1 (gibbsLatticeMultiplier 2 N L mass (fun _ ↦ 1)) =
        gibbsResidueSum 2 N 1 (gibbsLatticeMultiplier 2 N L mass (gibbsCoarseMask 2 N R)) := by
      unfold gibbsResidueSum
      apply Finset.sum_congr rfl
      intro p _
      simp only [Fin.sum_univ_one, Fin.prod_univ_one]
      split_ifs with hp
      · simp [hp, gibbsLatticeMultiplier, hmask]
      · rfl
    rw [he, sub_self, mul_zero]

/-- The squared cutoff error for every real Wick polynomial of degree at most `k`.
Stability is not needed for this estimate; it is needed for the coarse lower bound. -/
theorem gibbsActualLatticePolynomialEnergy_uniform_rate (k : ℕ) (hk : 2 ≤ k)
    (a : Fin (k + 1) → ℝ) (L mass : ℝ) (hL : 0 < L) (hm : 0 < mass) :
    ∃ D : ℝ, 0 < D ∧ ∀ (N : ℕ) [NeZero N] (R : ℕ),
    let T := latticeCovarianceGJ 2 N (L / (N : ℝ)) mass
      (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm
    (∫ ω, (∑ j, a j * gibbsLatticeWickError N j.val R L mass ω) ^ 2
      ∂finiteCovarianceGaussianMeasure T) ≤ D * ((R : ℝ) + 1) ^ (-(2 : ℝ) / k) := by
  classical
  have hdeg (j : Fin (k + 1)) : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (R : ℕ),
      let T := latticeCovarianceGJ 2 N (L / (N : ℝ)) mass
        (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm
      (∫ ω, gibbsLatticeWickError N j.val R L mass ω ^ 2
        ∂finiteCovarianceGaussianMeasure T) ≤ C * ((R : ℝ) + 1) ^ (-(2 : ℝ) / k) := by
    by_cases hj : 2 ≤ j.val
    · obtain ⟨C, hC, h⟩ := gibbsActualLatticeEnergy_uniform_rate j.val hj L mass hL hm
      refine ⟨C, hC, ?_⟩
      intro N _ R T
      refine (h N R).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
      have hR : (0 : ℝ) ≤ R := by positivity
      apply Real.rpow_le_rpow_of_exponent_le (by linarith)
      have hj0 : (0 : ℝ) < j.val := by exact_mod_cast (show 0 < j.val by omega)
      have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      have hjk : (j.val : ℝ) ≤ k := by exact_mod_cast (show j.val ≤ k by omega)
      apply (div_le_div_iff₀ hj0 hk0).mpr
      linarith
    · refine ⟨1, by norm_num, ?_⟩
      intro N _ R T
      rw [gibbsLatticeWickError_low N j.val R L mass hL hm (by omega)]
      positivity
  choose C hC hCbound using hdeg
  let D : ℝ := (k + 1 : ℝ) * (∑ j, (a j)^2 * C j) + 1
  have hD : 0 ≤ ∑ j, (a j)^2 * C j := Finset.sum_nonneg fun j _ ↦
    mul_nonneg (sq_nonneg _) (hC j).le
  refine ⟨D, by dsimp [D]; positivity, ?_⟩
  intro N _ R T
  let μ := finiteCovarianceGaussianMeasure T
  let E := fun (j : Fin (k + 1)) ω ↦ a j * gibbsLatticeWickError N j.val R L mass ω
  let t := ((R : ℝ) + 1) ^ (-(2 : ℝ) / k)
  have hE (j : Fin (k + 1)) : MemLp (E j) 2 μ :=
    (gibbsLatticeWickError_memLp N j.val R L mass hL hm).const_mul _
  have hs (j : Fin (k + 1)) : Integrable (fun ω ↦ E j ω ^ 2) μ :=
    (memLp_two_iff_integrable_sq (hE j).aestronglyMeasurable).mp (hE j)
  have hsum : MemLp (fun ω ↦ ∑ j, E j ω) 2 μ := memLp_finsetSum _ (fun j _ ↦ hE j)
  change (∫ ω, (∑ j, E j ω) ^ 2 ∂μ) ≤ D * t
  calc
    _ ≤ ∫ ω, (k + 1 : ℝ) * ∑ j, E j ω ^ 2 ∂μ := by
      apply integral_mono
        ((memLp_two_iff_integrable_sq hsum.aestronglyMeasurable).mp hsum)
        ((integrable_finsetSum _ (fun j _ ↦ hs j)).const_mul _)
      intro ω
      simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j ↦ E j ω))
    _ = (k + 1 : ℝ) * ∑ j, ∫ ω, E j ω ^ 2 ∂μ := by
      rw [integral_const_mul, integral_finsetSum _ (fun j _ ↦ hs j)]
    _ ≤ (k + 1 : ℝ) * ∑ j, ((a j)^2 * C j) * t := by
      gcongr (k + 1 : ℝ) * ?_
      apply Finset.sum_le_sum
      intro j _
      simp only [E, mul_pow, integral_const_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hCbound j N R) (sq_nonneg _)
    _ ≤ D * t := by
      rw [← Finset.sum_mul, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by positivity) _)
      dsimp [D]; linarith

#print axioms gibbsActualLatticePolynomialEnergy_uniform_rate
end Pphi2Clean.UpstreamLattice
