import AImathPPhi2Clean.GibbsFixedCutoffWickLift

noncomputable section
namespace Pphi2Clean.UpstreamLattice
open Pphi2Clean.Continuum

private theorem cutoffPower_sum_eq_zero_outside {ι : Type*} [Fintype ι]
    (d N j R B : ℕ) [NeZero N] (hB : j * R ≤ B) (hN : 2 * B < N)
    (p : ι → Fin d → ℤ) (q : Fin d → ℤ) (hp : ∀ i l, |p i l| ≤ (R : ℤ))
    (hb : inSymmetricNyquistBand d N q) (l : Fin d) (hl : (B : ℤ) < |q l|)
    (b : ι → ℂ) :
    (∑ x : FinLatticeSites d N, periodicFourierCharacter d N
      (-integerLatticeMode d N q) x * (∑ i, b i * periodicFourierCharacter d N
        (integerLatticeMode d N (p i)) x)^j) = 0 := by
  classical
  simp_rw [Fintype.sum_pow, Finset.prod_mul_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro u _
  simp_rw [← mul_assoc, mul_comm (periodicFourierCharacter d N (-integerLatticeMode d N q) _),
    mul_assoc, ← Finset.mul_sum]
  have ht : |∑ i : Fin j, p (u i) l| ≤ (B : ℤ) := calc
    _ ≤ ∑ i : Fin j, |p (u i) l| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin j, (R : ℤ) := Finset.sum_le_sum fun i _ ↦ hp (u i) l
    _ = ((j * R : ℕ) : ℤ) := by simp [Nat.cast_mul]
    _ ≤ (B : ℤ) := by exact_mod_cast hB
  have hne : (∑ i : Fin j, integerLatticeMode d N (p (u i))) ≠ integerLatticeMode d N q := by
    intro he
    have hc := congrFun he l
    simp only [Finset.sum_apply, integerLatticeMode, ← Int.cast_sum] at hc
    have hdiv := (ZMod.intCast_eq_intCast_iff_dvd_sub
      (∑ i : Fin j, p (u i) l) (q l) N).1 hc
    have hdiff : q l - (∑ i : Fin j, p (u i) l) ≠ 0 := by
      intro hz
      exact (not_lt_of_ge ht) (by simpa [sub_eq_zero.mp hz] using hl)
    have hsmall : (q l - (∑ i : Fin j, p (u i) l)).natAbs < N := by
      have hbound := hb l
      rw [abs_le] at ht
      omega
    exact (not_le_of_gt hsmall) (Int.natAbs_le_of_dvd_ne_zero hdiv hdiff)
  rw [gibbsFourier_sum_prod_at, ite_eq_right_iff.mpr (fun he => (hne he).elim), mul_zero]

/-- Off the degree-`j` output box, even the signed Nyquist endpoints have
zero coefficient in the actual coarse Wick lift. -/
theorem gibbsCoarseWickNyquistLift_coordinate_eq_zero_outside (N j R : ℕ) [NeZero N]
    (L mass s : ℝ) (hL : L ≠ 0) (hbox : 4 * R < N) (hdegree : 2 * (j * R) < N)
    (ω : WeakDual ℝ (FinLatticeField 2 N)) (q : Fin 2 → ℤ)
    (hq : ¬ ∀ l, |q l| ≤ ((j * R : ℕ) : ℤ)) :
    symmetricNyquistLatticeFourierCarrierLift 2 N s (fun x =>
      (wickMonomial j (gibbsCoarsePointVariance 2 N R L mass)
        (ω (gibbsMaskedSiteTest 2 N (gibbsCoarseMask 2 N R) x)) : ℂ)) q = 0 := by
  classical
  let c := gibbsCoarsePointVariance 2 N R L mass
  let Q := (Wick.wick c j).map Complex.ofRealHom
  let p := torusIntegerFrequencyMode 2 R
  let f : FinLatticeSites 2 N → ℂ := fun x =>
    (wickMonomial j c (ω (gibbsMaskedSiteTest 2 N (gibbsCoarseMask 2 N R) x)) : ℂ)
  change optimalRegularityWeightedCoefficients 2 s (symmetricNyquistSplitCoefficients 2 N
    (symmetricNyquistLatticeCoefficient 2 N f)) q = 0
  by_cases hmem : q ∈ symmetricNyquistModes 2 N
  · obtain ⟨l, hl⟩ := not_forall.mp hq
    have hp (i : Fin 2 → Fin (2 * R + 1)) (a : Fin 2) : |p i a| ≤ (R : ℤ) := by
      change |((i a).val : ℤ) - (R : ℤ)| ≤ (R : ℤ)
      have hi := (i a).isLt
      rw [abs_le]
      constructor <;> omega
    have hQ : Q.natDegree ≤ j := Polynomial.natDegree_map_le.trans (gibbsWick_natDegree_le c j)
    have he (x : ℝ) : Q.eval (x : ℂ) = (wickMonomial j c x : ℂ) := by
      rw [← eval_wick_eq_wickMonomial]
      exact Polynomial.eval_map_apply Complex.ofRealHom x
    have hx (x : FinLatticeSites 2 N) := gibbsCoarseSite_eq_torus_box 2 N R L hL hbox ω x
    simp only [← periodicFourierCharacter_eq_torusFourierPhase 2 N L hL] at hx
    have hz : finiteFourierCoefficient 2 N f (integerLatticeMode 2 N q) = 0 := by
      unfold finiteFourierCoefficient
      simp only [f, ← he, hx, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hQ),
        Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro k hk
      simp_rw [mul_assoc, mul_comm (_ ^ k), ← Finset.mul_sum]
      have hkj : k ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      rw [cutoffPower_sum_eq_zero_outside 2 N k R (j * R) (Nat.mul_le_mul_right R hkj)
        hdegree p q hp (symmetricNyquistModes_subset_band 2 N q hmem) l (lt_of_not_ge hl)]
      exact mul_zero _
    simp [optimalRegularityWeightedCoefficients, symmetricNyquistSplitCoefficients, hmem,
      symmetricNyquistLatticeCoefficient, hz]
  · simp [optimalRegularityWeightedCoefficients, symmetricNyquistSplitCoefficients, hmem]

#print axioms gibbsCoarseWickNyquistLift_coordinate_eq_zero_outside
end Pphi2Clean.UpstreamLattice
