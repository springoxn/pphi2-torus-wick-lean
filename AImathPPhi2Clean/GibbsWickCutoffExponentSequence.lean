import AImathPPhi2Clean.GibbsWickWeightedHolder
import AImathPPhi2Clean.GibbsWickYoungCutoffIteration

set_option maxHeartbeats 1000000

namespace Pphi2Clean

theorem wickCutoff_intermediate_exponent_bounds {j l : ℕ} {u : ℝ}
    (hu : 1 < u)
    (hterminal : 0 < (j : ℝ) / u - ((j : ℝ) - 1))
    (hl : 1 ≤ l) (hlj : l ≤ j) :
    0 < (l : ℝ) / u - ((l : ℝ) - 1) ∧
      (l : ℝ) / u - ((l : ℝ) - 1) < 1 := by
  have hu0 : 0 < u := lt_trans (by norm_num) hu
  have hu_ne : u ≠ 0 := ne_of_gt hu0
  have hl0 : 0 < (l : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hl)
  have hdiff :
      ((l : ℝ) / u - ((l : ℝ) - 1)) -
          ((j : ℝ) / u - ((j : ℝ) - 1)) =
        (((j : ℝ) - (l : ℝ)) * (u - 1)) / u := by
    field_simp [hu_ne]
    ring
  have hdiff_nonneg :
      0 ≤ (((j : ℝ) - (l : ℝ)) * (u - 1)) / u :=
    div_nonneg
      (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hlj))
        (le_of_lt (sub_pos.mpr hu)))
      (le_of_lt hu0)
  have hupper :
      1 - ((l : ℝ) / u - ((l : ℝ) - 1)) = ((l : ℝ) * (u - 1)) / u := by
    field_simp [hu_ne]
    ring
  have hupper_pos : 0 < 1 - ((l : ℝ) / u - ((l : ℝ) - 1)) := by
    rw [hupper]
    exact div_pos (mul_pos hl0 (sub_pos.mpr hu)) hu0
  constructor <;> linarith

/-- The terminal Sobolev-Holder exponent extends to a valid sequence for
all intermediate powered Young steps. -/
theorem exists_wick_cutoff_exponent_sequence (j : ℕ) (hj : 2 ≤ j)
    (s : ℝ) (hs : 0 < s) :
    ∃ u : ℝ, ∃ pEnd q : ℝ, ∃ p : ℕ → ℝ,
      1 < u ∧ 1 < pEnd ∧ 1 < q ∧ p 0 = u ∧ p (j - 1) = pEnd ∧
      pEnd⁻¹ + q⁻¹ = 1 ∧ 1 < s * q ∧
      (∀ k, k + 1 < j →
        1 < p k ∧ p k < p (k + 1) ∧ u < p (k + 1) ∧
          (p k)⁻¹ + u⁻¹ = 1 + (p (k + 1))⁻¹) := by
  obtain ⟨u, pEnd, q, hu, hpEnd, hq, hrecip, hholder, hsob⟩ :=
    exists_wick_sobolev_holder_exponents j hj s hs
  let beta (n : ℕ) : ℝ := ((n : ℝ) + 1) / u - (n : ℝ)
  let p (n : ℕ) : ℝ := (beta n)⁻¹
  have hu0 : 0 < u := by linarith
  have hjcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ j)]
    norm_num
  have hterminal : 0 < (j : ℝ) / u - ((j : ℝ) - 1) := by
    rw [← hrecip]
    exact inv_pos.mpr (lt_trans zero_lt_one hpEnd)
  have hfinalBeta : beta (j - 1) = pEnd⁻¹ := by
    dsimp [beta]
    rw [hjcast]
    norm_num
    exact hrecip.symm
  have hp0 : p 0 = u := by
    dsimp [p, beta]
    norm_num
  have hdiv : 1 / u < 1 := (div_lt_iff₀ hu0).2 (by linarith)
  refine ⟨u, pEnd, q, p, hu, hpEnd, hq, hp0, ?_, ?_, hsob, ?_⟩
  · dsimp [p]
    rw [hfinalBeta]
    simp
  · simpa using hholder
  · intro k hk
    have hk1 : k + 1 ≤ j := by omega
    have hk2 : k + 2 ≤ j := by omega
    have hb1 := wickCutoff_intermediate_exponent_bounds hu hterminal
      (by omega : 1 ≤ k + 1) hk1
    have hb2 := wickCutoff_intermediate_exponent_bounds hu hterminal
      (by omega : 1 ≤ k + 2) hk2
    have hrewrite1 : beta k = ((k + 1 : ℕ) : ℝ) / u - (((k + 1 : ℕ) : ℝ) - 1) := by
      dsimp [beta]
      push_cast
      ring
    have hrewrite2 : beta (k + 1) = ((k + 2 : ℕ) : ℝ) / u - (((k + 2 : ℕ) : ℝ) - 1) := by
      dsimp [beta]
      push_cast
      ring
    have hb1pos : 0 < beta k := by rw [hrewrite1]; exact hb1.1
    have hb1lt : beta k < 1 := by rw [hrewrite1]; exact hb1.2
    have hb2pos : 0 < beta (k + 1) := by rw [hrewrite2]; exact hb2.1
    have hdecEq : beta k - beta (k + 1) = 1 - 1 / u := by
      dsimp [beta]
      push_cast
      ring
    have hbdec : beta (k + 1) < beta k := by linarith [hdecEq, hdiv]
    have hdiff : beta (k + 1) - 1 / u = ((k + 1 : ℕ) : ℝ) * (1 / u - 1) := by
      dsimp [beta]
      push_cast
      ring
    have hkpos : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
    have hb2ltdiv : beta (k + 1) < 1 / u := by
      have hneg : beta (k + 1) - 1 / u < 0 := by
        rw [hdiff]
        exact mul_neg_of_pos_of_neg hkpos (by linarith)
      linarith
    have hp1 : 1 < p k := by dsimp [p]; exact (one_lt_inv₀ hb1pos).2 hb1lt
    have hpp : p k < p (k + 1) := by
      dsimp [p]
      exact (inv_lt_inv₀ hb1pos hb2pos).2 hbdec
    have hup : u < p (k + 1) := by
      dsimp [p]
      have hinv : (1 / u)⁻¹ < (beta (k + 1))⁻¹ :=
        (inv_lt_inv₀ (div_pos zero_lt_one hu0) hb2pos).2 hb2ltdiv
      have huinv : (1 / u)⁻¹ = u := by field_simp
      rw [huinv] at hinv
      exact hinv
    have hstep : beta k + 1 / u = 1 + beta (k + 1) := by
      dsimp [beta]
      push_cast
      ring
    refine ⟨hp1, hpp, hup, ?_⟩
    dsimp [p]
    simp only [inv_inv]
    simpa [one_div] using hstep

#print axioms exists_wick_cutoff_exponent_sequence

end Pphi2Clean
