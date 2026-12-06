import AImathPPhi2Clean.GibbsFrequencyTail

noncomputable section
open MeasureTheory
namespace Pphi2Clean.UpstreamLattice
open Pphi2Clean.Continuum

/-- Quantitative cutoff error for an actual homogeneous site Wick energy.
The constant is independent of both mesh and cutoff. -/
theorem gibbsActualLatticeEnergy_uniform_rate (j : ℕ) (hj : 2 ≤ j)
    (L mass : ℝ) (hL : 0 < L) (hm : 0 < mass) :
    ∃ D : ℝ, 0 < D ∧ ∀ (N : ℕ) [NeZero N] (R : ℕ),
    let T := latticeCovarianceGJ 2 N (L / (N : ℝ)) mass
      (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm
    let f := gibbsMaskedSiteTest 2 N (fun _ ↦ 1)
    let g := gibbsMaskedSiteTest 2 N (gibbsCoarseMask 2 N R)
    let c := (∑ p, gibbsLatticeMultiplier 2 N L mass (fun _ ↦ 1) p).re
    let cK := (∑ p, gibbsLatticeMultiplier 2 N L mass (gibbsCoarseMask 2 N R) p).re
    (∫ ω, ((L / (N : ℝ)) ^ (2 : ℕ) * ∑ x,
      (wickMonomial j c (ω (f x)) - wickMonomial j cK (ω (g x)))) ^ 2
      ∂finiteCovarianceGaussianMeasure T) ≤ D * ((R : ℝ) + 1) ^ (-(2 : ℝ) / j) := by
  let u : ℝ := (j : ℝ) / ((j - 1 : ℕ) : ℝ)
  have hjr : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hsub : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < j - 1 by omega)
  have heq : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ j by omega), Nat.cast_one]
  have hu : 1 < u := by
    dsimp [u]
    apply (lt_div_iff₀ hsub).mpr
    rw [heq]; linarith
  have hu0 : 0 < u := by linarith
  have hrate : (-(2 : ℝ) / j) * u = 2 - 2 * u := by
    dsimp [u]
    rw [heq]
    field_simp [hjr.ne', show (j : ℝ) - 1 ≠ 0 by rw [← heq]; exact hsub.ne']
    <;> ring
  let C : ℝ := L⁻¹ ^ (2 : ℕ) / min (mass ^ 2) (16 / L ^ 2)
  have hC : 0 < C := by dsimp [C]; positivity
  let S : ℝ := ∑' r, gibbsShellMajorant C u r
  have hS : 0 ≤ S := by
    apply tsum_nonneg
    intro r
    unfold gibbsShellMajorant
    positivity
  let K : ℝ := 8 * (2 * C) ^ u / (2 * u - 2)
  have hK : 0 < K := by
    have : 0 < 2 * u - 2 := by linarith
    dsimp [K]; positivity
  let A : ℝ := (S + 1) ^ u⁻¹
  let Q : ℝ := K ^ u⁻¹
  have hA : 0 < A := by dsimp [A]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hroot (v : ℝ) (hv : 0 ≤ v) : (v ^ u⁻¹) ^ u = v := by
    rw [← Real.rpow_mul hv, inv_mul_cancel₀ hu0.ne', Real.rpow_one]
  let D : ℝ := L ^ (4 : ℕ) * (j.factorial : ℝ) * ((j : ℝ) * (Q * A ^ (j - 1)))
  refine ⟨D, by dsimp [D]; positivity, ?_⟩
  intro N _ R
  let x : ℝ := (R : ℝ) + 1
  let t : ℝ := x ^ (-(2 : ℝ) / j)
  have ht : 0 < t := by dsimp [t, x]; positivity
  have hfull : (∑ p, gibbsMassWeight 2 N L mass p ^ u) ≤ A ^ u := by
    have h := gibbsMassWeight_power_le_shells N L mass u hL hm hu (fun _ ↦ True)
    have h' : (∑ p, gibbsMassWeight 2 N L mass p ^ u) ≤ S := by
      simpa only [if_true] using h
    rw [show A ^ u = S + 1 from hroot _ (by positivity)]
    linarith
  have htail : (∑ p : FinLatticeSites 2 N,
      (if N ≤ 4 * R ∨ periodicFrequencyRadius 2 N p ≤ R then 0 else
        gibbsMassWeight 2 N L mass p) ^ u) ≤ (Q * t) ^ u := by
    calc
      _ ≤ ∑ p : FinLatticeSites 2 N, if R < periodicFrequencyRadius 2 N p then
            gibbsMassWeight 2 N L mass p ^ u else 0 := by
        apply Finset.sum_le_sum
        intro p _
        by_cases hr : R < periodicFrequencyRadius 2 N p
        · by_cases hN : N ≤ 4 * R
          · simp only [hr, ite_true, hN, true_or, Real.zero_rpow hu0.ne']
            exact Real.rpow_nonneg (div_nonneg (by positivity)
              (fixedVolumeMassSymbolReal_pos 2 N L mass hm p).le) _

          · simp [hr, hN, not_le.mpr hr]
        · simp [hr, le_of_not_gt hr, Real.zero_rpow hu0.ne']
      _ ≤ K * x ^ (2 - 2 * u) := by
        convert gibbsMassWeight_tail_power_le N R L mass u hL hm hu using 1
        dsimp [K, x, C]
        ring
      _ = _ := by
        rw [Real.mul_rpow hQ.le ht.le, show Q ^ u = K from hroot _ hK.le]
        dsimp only [t]
        rw [← Real.rpow_mul (show 0 ≤ x by dsimp [x]; positivity), hrate]
  have h := gibbsActualLatticeEnergy_le_norms 2 N j R hj L mass hL hm A (Q * t)
    hA (mul_pos hQ ht) hfull htail
  dsimp only at h ⊢
  refine h.trans_eq ?_
  change L ^ (4 : ℕ) * (j.factorial : ℝ) * ((j : ℝ) * (Q * t * A ^ (j - 1))) = D * t
  dsimp [D]
  ring

#print axioms gibbsActualLatticeEnergy_uniform_rate
end Pphi2Clean.UpstreamLattice
