import AImathPPhi2Clean.GibbsWickStability

noncomputable section
namespace Pphi2Clean.UpstreamLattice
open Pphi2Clean.Continuum

/-- Deterministic mesh-uniform lower bound for the actual coarse Wick energy. -/
theorem gibbsCoarseEnergy_lower (k : ℕ) (hk : 0 < k) (he : Even k)
    (a : Fin k → ℝ) (b : ℝ) (hb : 0 < b) (L mass : ℝ) (hL : 0 < L) (hm : 0 < mass) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ) [NeZero N] (R : ℕ)
      (ω : WeakDual ℝ (FinLatticeSites 2 N → ℝ)),
      let C := L⁻¹ ^ (2 : ℕ) / min (mass ^ 2) (16 / L ^ 2)
      let g := gibbsMaskedSiteTest 2 N (gibbsCoarseMask 2 N R)
      let c := (∑ p, gibbsLatticeMultiplier 2 N L mass (gibbsCoarseMask 2 N R) p).re
      (-(K * Real.sqrt (1 + 16 * C * (1 + Real.log ((2 * R : ℕ) + 1))) ^ k) ≤
        (L / (N : ℝ)) ^ (2 : ℕ) * ∑ x,
          (b * wickMonomial k c (ω (g x)) + ∑ i, a i * wickMonomial i.val c (ω (g x)))) := by
  obtain ⟨B, hB, hP⟩ := wickPolynomial_lower k hk he a b hb
  refine ⟨L^2 * B, by positivity, ?_⟩
  intro N _ R ω C g c
  obtain ⟨hc, hc'⟩ := gibbsCoarseVariance_le_log N R L mass hL hm
  let S := Real.sqrt (1 + 16 * C * (1 + Real.log ((2 * R : ℕ) + 1))) ^ k
  have hS : Real.sqrt (1+c)^k ≤ S := by
    dsimp only [S]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg (1+c))
      (Real.sqrt_le_sqrt (add_le_add_right hc' 1)) k
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  have hcard : Fintype.card (FinLatticeSites 2 N) = N^2 := by
    simp [FinLatticeSites, Fintype.card_pi]
  calc
    _ = (L / (N : ℝ)) ^ (2 : ℕ) * ∑ _x : FinLatticeSites 2 N, -(B * S) := by
      rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, Nat.cast_pow]
      field_simp
      <;> ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply Finset.sum_le_sum
      intro x _
      exact (neg_le_neg (mul_le_mul_of_nonneg_left hS hB.le)).trans (hP c (ω (g x)) hc)

#print axioms gibbsCoarseEnergy_lower
end Pphi2Clean.UpstreamLattice
