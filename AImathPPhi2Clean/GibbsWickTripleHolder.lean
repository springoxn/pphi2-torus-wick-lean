import Mathlib.Analysis.MeanInequalities

open Finset
open scoped NNReal

namespace Pphi2Clean

/-- Finite three-factor Holder for nonnegative functions, obtained by two
applications of Mathlib's pairwise Holder inequalities. -/
theorem finiteSumHolderTriple_nonneg {ι : Type*} (s : Finset ι)
    (f g h : ι → ℝ≥0) {p q r : ℝ}
    (hp : 1 < p) (hq : 0 < q) (hr : 0 < r)
    (hsum : p⁻¹ + q⁻¹ + r⁻¹ = 1) :
    (∑ i ∈ s, f i * g i * h i) ≤
      (∑ i ∈ s, f i ^ p) ^ (1 / p) *
        (∑ i ∈ s, g i ^ q) ^ (1 / q) *
        (∑ i ∈ s, h i ^ r) ^ (1 / r) := by
  let p' := p.conjExponent
  have hp' : p.HolderConjugate p' := Real.HolderConjugate.conjExponent hp
  have hqr : q.HolderTriple r p' := by
    refine ⟨?_, hq, hr⟩
    have hbase : q⁻¹ + r⁻¹ = 1 - p⁻¹ := by linarith
    have hconj := hp'.inv_add_inv_eq_one
    dsimp [p']
    linarith
  calc
    (∑ i ∈ s, f i * g i * h i) = ∑ i ∈ s, f i * (g i * h i) := by
      apply sum_congr rfl
      intro i hi
      ring
    _ ≤ (∑ i ∈ s, f i ^ p) ^ (1 / p) *
        (∑ i ∈ s, (g i * h i) ^ p') ^ (1 / p') :=
      NNReal.inner_le_Lp_mul_Lq s f (fun i => g i * h i) hp'
    _ ≤ (∑ i ∈ s, f i ^ p) ^ (1 / p) *
        ((∑ i ∈ s, g i ^ q) ^ (1 / q) * (∑ i ∈ s, h i ^ r) ^ (1 / r)) := by
      exact mul_le_mul_of_nonneg_left (NNReal.Lr_le_Lp_mul_Lq s g h hqr)
        (by positivity)
    _ = (∑ i ∈ s, f i ^ p) ^ (1 / p) *
        (∑ i ∈ s, g i ^ q) ^ (1 / q) *
        (∑ i ∈ s, h i ^ r) ^ (1 / r) := by ring

#print axioms finiteSumHolderTriple_nonneg

end Pphi2Clean
