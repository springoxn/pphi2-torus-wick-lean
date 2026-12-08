import AImathPPhi2Clean.GibbsResidueTail

noncomputable section
namespace Pphi2Clean.UpstreamLattice

open scoped BigOperators

variable {I G : Type*} [Fintype I] [DecidableEq I] [AddCommGroup G]

/-- On the zero-sum slice, every coordinate is determined by the others. -/
def gibbsZeroSumErase (i : I) :
    {p : I → G // (∑ k, p k) = 0} ≃ ({k : I // k ≠ i} → G) where
  toFun p k := p.1 k.1
  invFun q := by
    let v : I → G := fun k ↦ if h : k = i then 0 else q ⟨k, h⟩
    refine ⟨Function.update v i (-(∑ k, v k)), ?_⟩
    have hv : v i = 0 := by simp [v]
    have hadd (f : I → G) := Finset.sum_erase_add (Finset.univ : Finset I) f (Finset.mem_univ i)
    rw [← hadd v, ← hadd (Function.update v i _), Function.update_self, hv, add_zero]
    have he : (∑ k ∈ Finset.univ.erase i, Function.update v i (-(∑ l ∈ Finset.univ.erase i, v l)) k) =
        ∑ k ∈ Finset.univ.erase i, v k := by
      apply Finset.sum_congr rfl
      intro k hk
      exact Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _
    rw [he, add_neg_cancel]
  left_inv p := by
    apply Subtype.ext
    funext k
    by_cases hk : k = i
    · subst k
      simp only [Function.update_self]
      have hz := p.property
      rw [← Finset.sum_erase_add (Finset.univ : Finset I) p.val (Finset.mem_univ i)] at hz
      have he : (∑ l : I, if h : l = i then (0 : G) else p.val l) =
          ∑ l ∈ Finset.univ.erase i, p.val l := by
        rw [← Finset.sum_erase_add (Finset.univ : Finset I)
          (fun l ↦ if h : l = i then (0 : G) else p.val l) (Finset.mem_univ i)]
        simp only [dite_true, add_zero]
        apply Finset.sum_congr rfl
        intro l hl
        exact dif_neg (Finset.ne_of_mem_erase hl)
      rw [he, neg_eq_iff_add_eq_zero]
      exact hz
    · simp [hk]
  right_inv q := by
    funext k
    simp [k.property]

variable [Fintype G] [DecidableEq G]

/-- A product omitting one coordinate factors exactly on the zero-sum slice. -/
theorem gibbsZeroSum_sum_prod_erase (i : I) (f : I → G → ℝ) :
    (∑ p : {p : I → G // (∑ k, p k) = 0}, ∏ k : {k : I // k ≠ i}, f k (p.1 k)) =
      ∏ k : {k : I // k ≠ i}, ∑ g : G, f k g := by
  calc
    _ = ∑ q : {k : I // k ≠ i} → G, ∏ k : {k : I // k ≠ i}, f k (q k) :=
      Equiv.sum_comp (gibbsZeroSumErase i) (fun q ↦ ∏ k : {k : I // k ≠ i}, f k (q k))
    _ = _ := (Fintype.prod_sum (fun (k : {k : I // k ≠ i}) (g : G) ↦ f k g)).symm

#print axioms gibbsZeroSum_sum_prod_erase

/-- Each factor occurs in every deleted-coordinate product except its own. -/
theorem gibbs_prod_erase_prod (a : I → ℝ) :
    (∏ i : I, ∏ k : {k : I // k ≠ i}, a k) = (∏ k : I, a k) ^ (Fintype.card I - 1) := by
  classical
  have h (i : I) : (∏ k : {k : I // k ≠ i}, a k) =
      ∏ k : I, if k ≠ i then a k else 1 := by
    rw [← Finset.prod_filter]
    exact (Finset.prod_subtype (Finset.univ.filter (fun k : I ↦ k ≠ i))
      (fun k ↦ by simp) a).symm
  simp_rw [h]
  rw [Finset.prod_comm]
  have he (k : I) : (∏ i : I, if k ≠ i then a k else 1) =
      a k ^ (Fintype.card I - 1) := by
    rw [← Finset.prod_filter]
    have hf : Finset.univ.filter (fun i : I ↦ k ≠ i) = Finset.univ.erase k := by
      ext i; simp [ne_comm]
    rw [hf, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ]
  simp_rw [he, Finset.prod_pow]

#print axioms gibbs_prod_erase_prod

/-- Counting-measure Holder on the zero-sum slice, for unit power sums. -/
theorem gibbsZeroSum_holder_unit (j : ℕ) (hj : 2 ≤ j)
    (f : Fin j → G → ℝ) (hf : ∀ i g, 0 ≤ f i g)
    (hs : ∀ i, (∑ g, f i g ^ ((j : ℝ) / (j - 1 : ℕ))) ≤ 1) :
    (∑ p : {p : Fin j → G // (∑ k, p k) = 0}, ∏ i, f i (p.1 i)) ≤ 1 := by
  let a : ℝ := (j : ℝ) / (j - 1 : ℕ)
  let w : ℝ := (j : ℝ)⁻¹
  let S := {p : Fin j → G // (∑ k, p k) = 0}
  let B (p : S) (i : Fin j) := ∏ k : {k : Fin j // k ≠ i}, f k (p.1 k) ^ a
  have hj0 : (j : ℝ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
  have hk0 : ((j - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show j - 1 ≠ 0 by omega)
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hw1 : (∑ _ : Fin j, w) = 1 := by simp [w, hj0]
  have hB (p : S) (i : Fin j) : 0 ≤ B p i :=
    Finset.prod_nonneg (fun k _ ↦ Real.rpow_nonneg (hf k (p.1 k)) _)
  have hpoint (p : S) : (∏ i, f i (p.1 i)) ≤ ∑ i, w * B p i := by
    have h := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ : Fin j ↦ w)
      (B p) (fun _ _ ↦ hw) hw1 (fun i _ ↦ hB p i)
    have he : (∏ i, B p i ^ w) = ∏ i, f i (p.1 i) := by
      rw [Real.finsetProd_rpow _ _ (fun i _ ↦ hB p i)]
      unfold B
      rw [gibbs_prod_erase_prod (fun k : Fin j ↦ f k (p.1 k) ^ a)]
      simp only [Fintype.card_fin]
      have hnon : 0 ≤ ∏ i : Fin j, f i (p.1 i) := Finset.prod_nonneg fun i _ ↦ hf i (p.1 i)
      rw [Real.finsetProd_rpow _ _ (fun i _ ↦ hf i (p.1 i))]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.rpow_nonneg hnon _), ← Real.rpow_mul hnon]
      have hpow : a * (((j - 1 : ℕ) : ℝ) * w) = 1 := by dsimp [a, w]; field_simp
      rw [hpow, Real.rpow_one]
    simpa only [he] using h
  change (∑ p : S, ∏ i, f i (p.1 i)) ≤ 1
  calc
    _ ≤ ∑ p : S, ∑ i, w * B p i := Finset.sum_le_sum fun p _ ↦ hpoint p
    _ = ∑ i, w * ∑ p : S, B p i := by rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
    _ ≤ ∑ _ : Fin j, w := by
      apply Finset.sum_le_sum
      intro i _
      conv_rhs => rw [← mul_one w]
      apply mul_le_mul_of_nonneg_left _ hw
      unfold B S
      rw [gibbsZeroSum_sum_prod_erase i (fun k g ↦ f k g ^ a)]
      exact Finset.prod_le_one (fun k _ ↦ Finset.sum_nonneg fun g _ ↦ Real.rpow_nonneg (hf k g) _)
        (fun k _ ↦ hs k)
    _ = 1 := hw1

#print axioms gibbsZeroSum_holder_unit

/-- Counting-measure Holder with positive norm majorants, independent of the
cardinality of the underlying group. -/
theorem gibbsZeroSum_holder (j : ℕ) (hj : 2 ≤ j)
    (f : Fin j → G → ℝ) (hf : ∀ i g, 0 ≤ f i g)
    (M : Fin j → ℝ) (hM : ∀ i, 0 < M i)
    (hs : ∀ i, (∑ g, f i g ^ ((j : ℝ) / (j - 1 : ℕ))) ≤
      M i ^ ((j : ℝ) / (j - 1 : ℕ))) :
    (∑ p : {p : Fin j → G // (∑ k, p k) = 0}, ∏ i, f i (p.1 i)) ≤ ∏ i, M i := by
  let a : ℝ := (j : ℝ) / (j - 1 : ℕ)
  let u (i : Fin j) (g : G) := f i g / M i
  have hu (i g) : 0 ≤ u i g := div_nonneg (hf i g) (hM i).le
  have hsu (i) : (∑ g, u i g ^ a) ≤ 1 := by
    unfold u
    simp_rw [fun g ↦ Real.div_rpow (hf i g) (hM i).le]
    rw [← Finset.sum_div]
    exact (div_le_one (Real.rpow_pos_of_pos (hM i) _)).mpr (hs i)
  have h := gibbsZeroSum_holder_unit j hj u hu hsu
  have hp (i : Fin j) (g : G) : f i g = u i g * M i := by
    dsimp [u]
    exact (div_mul_cancel₀ _ (hM i).ne').symm
  calc
    _ = (∑ p : {p : Fin j → G // (∑ k, p k) = 0}, ∏ i, u i (p.1 i)) * ∏ i, M i := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p _
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ hp i (p.1 i)
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right h (Finset.prod_nonneg fun i _ ↦ (hM i).le)

#print axioms gibbsZeroSum_holder

/-- Bound a single-frequency exclusion by the product of the counting norms. -/
theorem gibbsResidue_single_tail_le (j : ℕ) (hj : 2 ≤ j) (i : Fin j)
    (b : G → ℝ) (hb : ∀ p, 0 ≤ b p) (keep : G → Prop) [DecidablePred keep]
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hfull : (∑ g, b g ^ ((j : ℝ) / (j - 1 : ℕ))) ≤ A ^ ((j : ℝ) / (j - 1 : ℕ)))
    (htail : (∑ g, (if keep g then 0 else b g) ^ ((j : ℝ) / (j - 1 : ℕ))) ≤
      B ^ ((j : ℝ) / (j - 1 : ℕ))) :
    (∑ p : Fin j → G, if (∑ k, p k) = 0 ∧ ¬ keep (p i) then ∏ k, b (p k) else 0) ≤
      B * A ^ (j - 1) := by
  let f (k : Fin j) (g : G) := if k = i ∧ keep g then 0 else b g
  let M (k : Fin j) := if k = i then B else A
  have hn (k g) : 0 ≤ f k g := by dsimp [f]; split <;> simp [hb]
  have hm (k) : 0 < M k := by dsimp [M]; split <;> assumption
  have hs (k) : (∑ g, f k g ^ ((j : ℝ) / (j - 1 : ℕ))) ≤
      M k ^ ((j : ℝ) / (j - 1 : ℕ)) := by
    by_cases hk : k = i
    · simpa [f, M, hk] using htail
    · simpa [f, M, hk] using hfull
  have h := gibbsZeroSum_holder j hj f hn M hm hs
  have hsum : (∑ p : {p : Fin j → G // (∑ k, p k) = 0}, ∏ k, f k (p.1 k)) =
      ∑ p : Fin j → G, if (∑ k, p k) = 0 ∧ ¬ keep (p i) then ∏ k, b (p k) else 0 := by
    rw [← Finset.sum_subtype (Finset.univ.filter (fun p : Fin j → G ↦ (∑ k, p k) = 0))
      (fun p ↦ by simp) (fun p ↦ ∏ k, f k (p k)), Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hz : (∑ k, p k) = 0
    · by_cases hk : keep (p i)
      · have hf : f i (p i) = 0 := by simp [f, hk]
        simp only [hz, hk, not_true_eq_false, and_false, ite_true, ite_false]
        exact Finset.prod_eq_zero (f := fun k ↦ f k (p k)) (Finset.mem_univ i) hf
      · have hf (k) : f k (p k) = b (p k) := by by_cases he : k = i <;> simp_all [f]
        simp [hz, hk, hf]
    · simp [hz]
  rw [hsum] at h
  have hprod : (∏ k, M k) = B * A ^ (j - 1) := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    have he : (∏ k ∈ Finset.univ.erase i, M k) = ∏ _k ∈ Finset.univ.erase i, A := by
      exact Finset.prod_congr rfl fun k hk ↦ by simp [M, Finset.ne_of_mem_erase hk]
    rw [he, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
    simp [M, mul_comm]
  exact h.trans_eq hprod

#print axioms gibbsResidue_single_tail_le
end Pphi2Clean.UpstreamLattice
