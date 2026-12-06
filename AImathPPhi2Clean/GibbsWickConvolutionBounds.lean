import Mathlib.Analysis.MeanInequalities
import AImathPPhi2Clean.ArbitraryDimParameters

set_option maxHeartbeats 1000000

namespace Pphi2Clean

/-- The admissible exponent for the j-fold covariance convolution can be
chosen for every positive Sobolev order in dimension two. -/
theorem exists_wick_convolution_exponents (j : ℕ) (hj : 2 ≤ j)
    (s : ℝ) (hs : 0 < s) :
    ∃ u : ℝ, 1 < u ∧
      0 < (j : ℝ) / u - ((j : ℝ) - 1) ∧
      (j : ℝ) / u - ((j : ℝ) - 1) < 1 ∧
      (j : ℝ) * (u - 1) < s * u := by
  let δ : ℝ := min (1 / (2 * ((j : ℝ) - 1))) (s / (2 * (j : ℝ)))
  let u : ℝ := 1 + δ
  have hjm : 0 < (j : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hj
  have hjm1 : 0 < (j : ℝ) - 1 := by
    have hjR : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    linarith
  have hδ1 : 0 < 1 / (2 * ((j : ℝ) - 1)) := by positivity
  have hδ2 : 0 < s / (2 * (j : ℝ)) := by positivity
  have hδ : 0 < δ := by dsimp [δ]; exact lt_min hδ1 hδ2
  have hδle1 : δ ≤ 1 / (2 * ((j : ℝ) - 1)) := min_le_left _ _
  have hδle2 : δ ≤ s / (2 * (j : ℝ)) := min_le_right _ _
  have hu : 1 < u := by dsimp [u]; linarith
  have hu_pos : 0 < u := by linarith
  have hprod : ((j : ℝ) - 1) * δ ≤ 1 / 2 := by
    calc
      ((j : ℝ) - 1) * δ ≤ ((j : ℝ) - 1) * (1 / (2 * ((j : ℝ) - 1))) :=
        mul_le_mul_of_nonneg_left hδle1 (le_of_lt hjm1)
      _ = 1 / 2 := by field_simp
  have hbeta_num : 0 < (j : ℝ) - ((j : ℝ) - 1) * u := by dsimp [u]; nlinarith
  have hu_ne : u ≠ 0 := ne_of_gt hu_pos
  have hbeta_eq : (j : ℝ) / u - ((j : ℝ) - 1) =
      ((j : ℝ) - ((j : ℝ) - 1) * u) / u := by field_simp [hu_ne]
  have hbeta_pos : 0 < (j : ℝ) / u - ((j : ℝ) - 1) := by
    rw [hbeta_eq]; exact div_pos hbeta_num hu_pos
  have hbeta_lt_one : (j : ℝ) / u - ((j : ℝ) - 1) < 1 := by
    have hjmul : (j : ℝ) < (j : ℝ) * u := by nlinarith [mul_pos hjm (sub_pos.mpr hu)]
    have hnum : (j : ℝ) - ((j : ℝ) - 1) * u < u := by nlinarith [hjm, hu, hjmul]
    rw [hbeta_eq]; exact (div_lt_iff₀ hu_pos).2 (by simpa using hnum)
  have hsob : (j : ℝ) * (u - 1) < s * u := by
    have hmain : (j : ℝ) * δ ≤ s / 2 := by
      calc
        (j : ℝ) * δ ≤ (j : ℝ) * (s / (2 * (j : ℝ))) :=
          mul_le_mul_of_nonneg_left hδle2 (le_of_lt hjm)
        _ = s / 2 := by field_simp
    dsimp [u]; nlinarith [hmain, hδ]
  exact ⟨u, hu, hbeta_pos, hbeta_lt_one, hsob⟩

/-- Consecutive reciprocal exponents satisfy the Young relation. -/
theorem wickYoung_reciprocal_step (l : ℕ) (u : ℝ) :
    ((l : ℝ) / u - ((l : ℝ) - 1)) + 1 / u =
      1 + (((l : ℝ) + 1) / u - (((l : ℝ) + 1) - 1)) := by ring

/-- Summing a counting convolution over all output frequencies factors into
the product of its input sums. -/
theorem finiteGroupConvolution_sum_mul {G : Type*} [AddCommGroup G] [Fintype G]
    (f g : G → ℝ) :
    (∑ x : G, ∑ y : G, f y * g (x - y)) =
      (∑ y : G, f y) * (∑ z : G, g z) := by
  rw [Finset.sum_comm]
  calc
    (∑ y : G, ∑ x : G, f y * g (x - y)) =
        ∑ y : G, f y * ∑ x : G, g (x - y) := by
      congr 1
      funext y
      rw [Finset.mul_sum]
    _ = ∑ y : G, f y * ∑ z : G, g z := by
      apply Finset.sum_congr rfl
      intro y hy
      congr 1
      exact Fintype.sum_equiv (Equiv.subRight y) (fun x => g (x - y)) g
        (by intro x; rfl)
    _ = (∑ y : G, f y) * (∑ z : G, g z) := by rw [Finset.sum_mul]

/-- The three-factor Young decomposition reconstructs each convolution summand. -/
theorem young_summand_factorization {G : Type*} [AddGroup G] (f g : G → NNReal)
    {a b r : ℝ} (ha : 0 ≤ a / r) (hb : 0 ≤ b / r)
    (hacompl : 0 ≤ 1 - a / r) (hbcompl : 0 ≤ 1 - b / r) (x y : G) :
    (f y ^ (a / r) * g (x - y) ^ (b / r)) *
      f y ^ (1 - a / r) * g (x - y) ^ (1 - b / r) =
        f y * g (x - y) := by
  calc
    _ = (f y ^ (a / r) * f y ^ (1 - a / r)) *
        (g (x - y) ^ (b / r) * g (x - y) ^ (1 - b / r)) := by ring
    _ = (f y ^ ((a / r) + (1 - a / r))) *
        (g (x - y) ^ ((b / r) + (1 - b / r))) := by
      rw [NNReal.rpow_add_of_nonneg (f y) ha hacompl,
        NNReal.rpow_add_of_nonneg (g (x - y)) hb hbcompl]
    _ = f y * g (x - y) := by norm_num

#print axioms exists_wick_convolution_exponents
#print axioms wickYoung_reciprocal_step
#print axioms finiteGroupConvolution_sum_mul
#print axioms young_summand_factorization

end Pphi2Clean
