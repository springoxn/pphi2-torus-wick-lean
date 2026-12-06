import AImathPPhi2Clean.GibbsWickYoung

open scoped NNReal

namespace Pphi2Clean

def finiteGroupConvolution {G : Type*} [AddCommGroup G] [Fintype G]
    (f g : G → ℝ≥0) : G → ℝ≥0 :=
  fun x => ∑ y : G, f y * g (x - y)

def finiteGroupConvolutionPower {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℝ≥0) : ℕ → G → ℝ≥0
  | 0 => f
  | n + 1 => finiteGroupConvolution (finiteGroupConvolutionPower f n) f

/-- The residue-constrained sum of products of n + 1 copies of a kernel. -/
noncomputable def finiteGroupConvolutionTupleSum {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℝ≥0) (n : ℕ) (x : G) : ℝ≥0 := by
  classical
  exact ∑ p : Fin (n + 1) → G,
    if (∑ i, p i) = x then ∏ i, f (p i) else 0

theorem finiteGroupConvolutionTupleSum_coe {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (f : G → ℝ≥0) (n : ℕ) (x : G) :
    (∑ p : Fin (n + 1) → G,
      if (∑ i, p i) = x then ∏ i, (f (p i) : ℂ) else 0) =
      (finiteGroupConvolutionTupleSum f n x : ℂ) := by
  classical
  unfold finiteGroupConvolutionTupleSum
  simp only [← Complex.ofReal_prod, ← Complex.ofReal_zero,
    ← apply_ite Complex.ofReal, ← Complex.ofReal_sum]
  rw [NNReal.coe_sum]
  apply congrArg Complex.ofReal
  apply Finset.sum_congr rfl
  intro p hp
  by_cases h : (∑ i, p i) = x
  · simp [h, NNReal.coe_prod]
  · simp [h]

/-- The tuple expansion of a convolution power; n counts convolution steps
after the first kernel factor. -/
theorem finiteGroupConvolutionTupleSum_succ {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℝ≥0) (n : ℕ) (x : G) :
    finiteGroupConvolutionTupleSum f (n + 1) x =
      finiteGroupConvolution (finiteGroupConvolutionTupleSum f n) f x := by
  classical
  let e := Fin.snocEquiv (fun _ : Fin (n + 2) => G)
  have hleft : finiteGroupConvolutionTupleSum f (n + 1) x =
      ∑ p : Fin (n + 1) → G,
        (∏ i, f (p i)) * f (x - ∑ i, p i) := by
    unfold finiteGroupConvolutionTupleSum
    have hdecomp :
        (∑ p : Fin (n + 2) → G,
          if (∑ i, p i) = x then ∏ i, f (p i) else 0) =
        ∑ z : G × (Fin (n + 1) → G),
          if (∑ i, (e z) i) = x then ∏ i, f ((e z) i) else 0 := by
      symm
      exact Fintype.sum_equiv e _ _ (fun z => rfl)
    rw [hdecomp, Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p hp
    have hpref : (∑ i : Fin (n + 1), p i) =
        (∑ i : Fin n, p i.castSucc) + p (Fin.last n) :=
      Fin.sum_univ_castSucc p
    simp only [e, Fin.snocEquiv_apply, Fin.sum_univ_castSucc, Fin.prod_univ_castSucc,
      Fin.snoc_castSucc, Fin.snoc_last]
    rw [Fintype.sum_eq_single (x - ∑ i, p i)]
    · have hcond : (∑ i : Fin n, p i.castSucc) + p (Fin.last n) +
          (x - ∑ i : Fin (n + 1), p i) = x := by
        rw [← hpref]
        abel
      rw [if_pos hcond, ← hpref]
    · intro a ha
      have hne : (∑ i, p i) + a ≠ x := by
        intro heq
        apply ha
        exact (eq_sub_iff_add_eq').2 (by simpa [add_comm] using heq)
      have hne' : (∑ i : Fin n, p i.castSucc) + p (Fin.last n) + a ≠ x := by
        simpa [hpref] using hne
      simp [hne']
  have hright : finiteGroupConvolution (finiteGroupConvolutionTupleSum f n) f x =
      ∑ p : Fin (n + 1) → G,
        (∏ i, f (p i)) * f (x - ∑ i, p i) := by
    unfold finiteGroupConvolution finiteGroupConvolutionTupleSum
    have hdist (y : G) :
        (∑ p : Fin (n + 1) → G,
          if (∑ i, p i) = y then ∏ i, f (p i) else 0) * f (x-y) =
        ∑ p : Fin (n + 1) → G,
          (if (∑ i, p i) = y then ∏ i, f (p i) else 0) * f (x-y) := by
      exact Finset.sum_mul Finset.univ _ _
    simp_rw [hdist]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p hp
    rw [Fintype.sum_eq_single (∑ i, p i)]
    · simp
    · intro y hy
      have hne : (∑ i, p i) ≠ y := Ne.symm hy
      simp [hne]
  exact hleft.trans hright.symm

/-- A constrained n + 1 tuple sum is exactly the n-th recursive convolution
power. -/
theorem finiteGroupConvolutionTupleSum_eq_power {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℝ≥0) (n : ℕ) (x : G) :
    finiteGroupConvolutionTupleSum f n x = finiteGroupConvolutionPower f n x := by
  classical
  induction n generalizing x with
  | zero =>
      let e := Fin.consEquiv (fun _ : Fin 1 => G)
      have hdecomp : finiteGroupConvolutionTupleSum f 0 x =
          ∑ z : G × ((i : Fin 0) → G),
            if (∑ i : Fin 1, (e z) i) = x then ∏ i : Fin 1, f ((e z) i) else 0 := by
        unfold finiteGroupConvolutionTupleSum
        symm
        exact Fintype.sum_equiv e _ _ (fun z => rfl)
      rw [hdecomp, Fintype.sum_prod_type]
      simp [e, Fin.consEquiv, finiteGroupConvolutionPower]
  | succ n ih =>
      rw [finiteGroupConvolutionTupleSum_succ]
      unfold finiteGroupConvolution
      apply Finset.sum_congr rfl
      intro y hy
      rw [ih]

theorem finiteGroupYoung_power_iterate {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℝ≥0) (u : ℝ) (hu : 1 < u) (p : ℕ → ℝ) (hp0 : p 0 = u)
    (n : ℕ)
    (hstep : ∀ k, k < n →
      1 < p k ∧ p k < p (k + 1) ∧ u < p (k + 1) ∧
        (p k)⁻¹ + u⁻¹ = 1 + (p (k + 1))⁻¹) :
    (∑ x : G, (finiteGroupConvolutionPower f n x) ^ (p n)) ≤
      (∑ x : G, f x ^ u) ^ (((n + 1 : ℕ) : ℝ) * p n / u) := by
  induction n with
  | zero =>
      change (∑ x : G, f x ^ (p 0)) ≤
        (∑ x : G, f x ^ u) ^ (((1 : ℕ) : ℝ) * p 0 / u)
      rw [hp0]
      have hu0 : u ≠ 0 := ne_of_gt (lt_trans zero_lt_one hu)
      have hexp : ((1 : ℕ) : ℝ) * u / u = 1 := by
        calc
          ((1 : ℕ) : ℝ) * u / u = u / u := by norm_num
          _ = 1 := div_self hu0
      rw [hexp, NNReal.rpow_one]
  | succ n ih =>
      have hnrec : ∀ k, k < n →
          1 < p k ∧ p k < p (k + 1) ∧ u < p (k + 1) ∧
            (p k)⁻¹ + u⁻¹ = 1 + (p (k + 1))⁻¹ := by
        intro k hk
        exact hstep k (Nat.lt_succ_of_lt hk)
      have hprev := ih hnrec
      have hlast := hstep n (Nat.lt_succ_self n)
      have hpn1 : 1 < p n := by
        by_cases hn0 : n = 0
        · simpa [hn0, hp0] using hu
        · have hpos := hstep (n - 1) (by omega)
          have hidx : n - 1 + 1 = n := by omega
          rw [hidx] at hpos
          exact lt_trans hpos.1 hpos.2.1
      have hp0n : 0 < p n := lt_trans zero_lt_one hpn1
      have hnext1 : 1 < p (n + 1) := lt_trans hpn1 hlast.2.1
      have hnext0 : 0 < p (n + 1) := lt_trans zero_lt_one hnext1
      have hyoung := finiteGroupYoung_rpow
        (finiteGroupConvolutionPower f n) f
        hpn1 hu hnext1 hlast.2.1 hlast.2.2.1 hlast.2.2.2
      let A : ℝ≥0 := ∑ x : G, f x ^ u
      let B : ℝ≥0 := ∑ x : G, (finiteGroupConvolutionPower f n x) ^ (p n)
      have hmono : B ^ (p (n + 1) / p n) ≤
          (A ^ (((n + 1 : ℕ) : ℝ) * p n / u)) ^ (p (n + 1) / p n) := by
        apply NNReal.rpow_le_rpow hprev
        exact le_of_lt (div_pos hnext0 hp0n)
      have hsum : (∑ x : G,
          (finiteGroupConvolutionPower f (n + 1) x) ^ (p (n + 1))) ≤
          (A ^ (((n + 1 : ℕ) : ℝ) * p n / u)) ^ (p (n + 1) / p n) *
            A ^ (p (n + 1) / u) := by
        calc
          _ ≤ B ^ (p (n + 1) / p n) * A ^ (p (n + 1) / u) := by
            simpa [A, B, finiteGroupConvolutionPower, finiteGroupConvolution] using hyoung
          _ ≤ _ := mul_le_mul hmono le_rfl (by positivity) (by positivity)
      have hrA : 0 ≤ p (n + 1) / p n := le_of_lt (div_pos hnext0 hp0n)
      have hrU : 0 ≤ p (n + 1) / u := le_of_lt
        (div_pos hnext0 (lt_trans zero_lt_one hu))
      have he1 : 0 ≤ (((n + 1 : ℕ) : ℝ) * p n / u) * (p (n + 1) / p n) :=
        mul_nonneg (by positivity) hrA
      have hcombine :
          (A ^ (((n + 1 : ℕ) : ℝ) * p n / u)) ^ (p (n + 1) / p n) *
            A ^ (p (n + 1) / u) =
          A ^ (((n + 2 : ℕ) : ℝ) * p (n + 1) / u) := by
        rw [← NNReal.rpow_mul, ← NNReal.rpow_add_of_nonneg A he1 hrU]
        congr 1
        have hpne : p n ≠ 0 := ne_of_gt hp0n
        have hu_ne : u ≠ 0 := ne_of_gt (lt_trans zero_lt_one hu)
        field_simp [hpne, hu_ne]
        push_cast
        ring
      have hcast : (((n + 2 : ℕ) : ℝ)) = (((n + 1 + 1 : ℕ) : ℝ)) := by
        push_cast
        ring
      rw [hcast] at hcombine
      exact hsum.trans_eq hcombine

#print axioms finiteGroupConvolutionTupleSum_succ
#print axioms finiteGroupConvolutionTupleSum_eq_power
#print axioms finiteGroupConvolutionTupleSum_coe
#print axioms finiteGroupYoung_power_iterate

end Pphi2Clean
