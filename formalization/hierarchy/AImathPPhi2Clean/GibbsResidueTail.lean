import AImathPPhi2Clean.GibbsActualLatticeEnergy

noncomputable section
namespace Pphi2Clean.UpstreamLattice

open scoped BigOperators

/-- Removing tuples with at least one excluded index costs at most the sum of
single-index exclusions. The zero-sum constraint is in the original group. -/
theorem gibbsResidueTail_le {G : Type*} [Fintype G] [DecidableEq G]
    [AddCommGroup G] (j : ℕ) (b : G → ℝ) (hb : ∀ p, 0 ≤ b p)
    (keep : G → Prop) [DecidablePred keep] :
    (∑ p : Fin j → G, if ∑ i, p i = 0 then ∏ i, b (p i) else 0) -
      (∑ p : Fin j → G, if ∑ i, p i = 0 then
        ∏ i, (if keep (p i) then b (p i) else 0) else 0) ≤
      ∑ i : Fin j, ∑ p : Fin j → G,
        if (∑ k, p k) = 0 ∧ ¬ keep (p i) then ∏ k, b (p k) else 0 := by
  classical
  rw [← Finset.sum_sub_distrib, Finset.sum_comm]
  apply Finset.sum_le_sum
  intro p _
  by_cases hz : (∑ i, p i) = 0
  · simp only [hz, if_true, true_and]
    by_cases hk : ∀ i, keep (p i)
    · simp [hk]
    · obtain ⟨i, hi⟩ := not_forall.mp hk
      have hprod : (∏ k, (if keep (p k) then b (p k) else 0)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
      rw [hprod, sub_zero]
      have hnon : 0 ≤ ∏ k, b (p k) := Finset.prod_nonneg (fun k _ ↦ hb (p k))
      calc
        _ = (if ¬ keep (p i) then ∏ k, b (p k) else 0) := (if_pos hi).symm
        _ ≤ _ := by
          apply Finset.single_le_sum (f := fun k : Fin j ↦ if ¬ keep (p k) then ∏ l, b (p l) else 0) _ (Finset.mem_univ i)
          intro k _
          split <;> simp [hnon]
  · simp [hz]

#print axioms gibbsResidueTail_le

open Pphi2Clean.Continuum

/-- The cutoff error for the physical multiplier reduces to real positive
single-frequency exclusions with the original residue constraint. -/
theorem gibbsLatticeResidueTail_le (d N j R : ℕ) [NeZero N]
    (L mass : ℝ) (hL : 0 < L) (hm : 0 < mass) :
    let b := fun p ↦ L⁻¹ ^ d / fixedVolumeMassSymbolReal d N L mass p
    let keep := fun (p : FinLatticeSites d N) ↦ N ≤ 4 * R ∨ periodicFrequencyRadius d N p ≤ R
    (gibbsResidueSum d N j (gibbsLatticeMultiplier d N L mass (fun _ ↦ 1))).re -
      (gibbsResidueSum d N j (gibbsLatticeMultiplier d N L mass (gibbsCoarseMask d N R))).re ≤
      ∑ i : Fin j, ∑ p : Fin j → FinLatticeSites d N,
        if (∑ k, p k) = 0 ∧ ¬ keep (p i) then ∏ k, b (p k) else 0 := by
  dsimp only
  let b := fun p ↦ L⁻¹ ^ d / fixedVolumeMassSymbolReal d N L mass p
  let keep := fun (p : FinLatticeSites d N) ↦ N ≤ 4 * R ∨ periodicFrequencyRadius d N p ≤ R
  have hb (p) : 0 ≤ b p := div_nonneg (by positivity)
    (fixedVolumeMassSymbolReal_pos d N L mass hm p).le
  have hfull (p) : gibbsLatticeMultiplier d N L mass (fun _ ↦ 1) p = (b p : ℂ) := by
    simp [gibbsLatticeMultiplier, fixedVolumeMassSymbol_eq_real, b, div_eq_mul_inv]
  have hcoarse (p) : gibbsLatticeMultiplier d N L mass (gibbsCoarseMask d N R) p =
      ((if keep p then b p else 0 : ℝ) : ℂ) := by
    have hmask : gibbsCoarseMask d N R p = (if keep p then 1 else 0) := rfl
    by_cases hp : keep p
    · rw [ite_eq_left hp, gibbsLatticeMultiplier, hmask, ite_eq_left hp]
      exact hfull p
    · rw [ite_eq_right hp, gibbsLatticeMultiplier, hmask, ite_eq_right hp]
      simp

  simp only [gibbsResidueSum, hfull, hcoarse, ← Complex.ofReal_prod,
    ← Complex.ofReal_zero, ← apply_ite Complex.ofReal, ← Complex.ofReal_sum, Complex.ofReal_re]
  exact gibbsResidueTail_le j b hb keep

#print axioms gibbsLatticeResidueTail_le
end Pphi2Clean.UpstreamLattice
