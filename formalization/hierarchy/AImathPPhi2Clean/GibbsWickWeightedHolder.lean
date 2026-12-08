import AImathPPhi2Clean.GibbsWickTripleHolder
import AImathPPhi2Clean.GibbsWickConvolutionBounds

open Finset
open scoped NNReal

namespace Pphi2Clean

/-- Weighted finite-frequency sums are controlled by the conjugate power sums.
This is the Holder bridge between an l^p convolution tail and Sobolev weights. -/
theorem finiteGroupWeightedHolder_nonneg {G : Type*} [Fintype G]
    (f g : G → ℝ≥0) {p q : ℝ} (hp : 1 < p) (hq : 0 < q)
    (hrel : p⁻¹ + q⁻¹ = 1⁻¹) :
    (∑ x : G, f x * g x) ≤
      (∑ x : G, f x ^ p) ^ (1 / p) *
        (∑ x : G, g x ^ q) ^ (1 / q) := by
  have hpq : p.HolderConjugate q := ⟨hrel, lt_trans zero_lt_one hp, hq⟩
  exact NNReal.inner_le_Lp_mul_Lq Finset.univ f g hpq

/-- For every positive Sobolev order, choose Young and Holder exponents for
the degree-j convolution so the conjugate Sobolev weight is summable. -/
theorem exists_wick_sobolev_holder_exponents (j : ℕ) (hj : 2 ≤ j)
    (s : ℝ) (hs : 0 < s) :
    ∃ u p q : ℝ, 1 < u ∧ 1 < p ∧ 1 < q ∧
      p⁻¹ = (j : ℝ) / u - ((j : ℝ) - 1) ∧
      p⁻¹ + q⁻¹ = 1⁻¹ ∧ 1 < s * q := by
  obtain ⟨u, hu, hβ, hβlt, hsob⟩ :=
    exists_wick_convolution_exponents j hj s hs
  let β : ℝ := (j : ℝ) / u - ((j : ℝ) - 1)
  let p : ℝ := β⁻¹
  let q : ℝ := (1 - β)⁻¹
  have hu0 : 0 < u := by linarith
  have hp1 : 1 < p := by
    dsimp [p]
    exact (one_lt_inv₀ hβ).2 hβlt
  have hq1 : 1 < q := by
    dsimp [q]
    have h : 0 < 1 - β := by linarith
    exact (one_lt_inv₀ h).2 (by linarith)
  have hp_inv : p⁻¹ = β := by simp [p]
  have hq_inv : q⁻¹ = 1 - β := by simp [q]
  have hβcomp : 1 - β = (j : ℝ) * (u - 1) / u := by
    dsimp [β]
    field_simp [ne_of_gt hu0]
    ring
  have hq_lt_s : q⁻¹ < s := by
    rw [hq_inv, hβcomp]
    exact (div_lt_iff₀ hu0).2 hsob
  have hsq : 1 < s * q := by
    calc
      1 = q⁻¹ * q := by field_simp [ne_of_gt (lt_trans zero_lt_one hq1)]
      _ < s * q := mul_lt_mul_of_pos_right hq_lt_s (by linarith)
  refine ⟨u, p, q, hu, hp1, hq1, ?_, ?_, hsq⟩
  · exact hp_inv.trans (by rfl)
  · rw [hp_inv, hq_inv]
    simp [β]

#print axioms finiteGroupWeightedHolder_nonneg
#print axioms exists_wick_sobolev_holder_exponents

end Pphi2Clean
