import AImathPPhi2Clean.GibbsFixedCutoffSiteBox
import AImathPPhi2Clean.OptimalRegularityNyquistLift

noncomputable section
namespace Pphi2Clean.UpstreamLattice
open Pphi2Clean.Continuum

/-- The actual coarse site Wick power at a resolved output frequency, in the
coordinates of the weighted symmetric Nyquist carrier. -/
theorem gibbsCoarseWickNyquistLift_coordinate (N j R : ℕ) [NeZero N]
    (L mass s : ℝ) (hL : L ≠ 0) (hbox : 4 * R < N) (hdegree : 2 * (j * R) < N)
    (ω : WeakDual ℝ (FinLatticeField 2 N)) (q : Fin 2 → ℤ)
    (hq : ∀ l, |q l| ≤ ((j * R : ℕ) : ℤ)) :
    let c := gibbsCoarsePointVariance 2 N R L mass
    let Q := (Wick.wick c j).map Complex.ofRealHom
    let p := torusIntegerFrequencyMode 2 R
    symmetricNyquistLatticeFourierCarrierLift 2 N s (fun x =>
      (wickMonomial j c (ω (gibbsMaskedSiteTest 2 N (gibbsCoarseMask 2 N R) x)) : ℂ)) q =
      (Real.sqrt (optimalRegularityFourierWeight 2 s q) : ℂ) *
        gibbsOutputModePolynomial p q j Q.coeff
          (fun i => gibbsSiteMode 2 N ω (integerLatticeMode 2 N (p i))) := by
  intro c Q p
  have hp (i : Fin 2 → Fin (2 * R + 1)) (l : Fin 2) : |p i l| ≤ (R : ℤ) := by
    change |((i l).val : ℤ) - (R : ℤ)| ≤ (R : ℤ)
    have hi := (i l).isLt
    rw [abs_le]
    constructor <;> omega
  have hInterior (l : Fin 2) : 2 * (q l).natAbs < N := by
    have h : (((q l).natAbs : ℕ) : ℤ) ≤ ((j * R : ℕ) : ℤ) := by
      simpa only [Int.natCast_natAbs] using hq l
    have h' : (q l).natAbs ≤ j * R := by exact_mod_cast h
    exact (Nat.mul_le_mul_left 2 h').trans_lt hdegree
  obtain ⟨hb, hshare⟩ := symmetricNyquistModes_mem_and_share_eq_one 2 N q hInterior
  have hQ : Q.natDegree ≤ j := Polynomial.natDegree_map_le.trans (gibbsWick_natDegree_le c j)
  have he (x : ℝ) : Q.eval (x : ℂ) = (wickMonomial j c x : ℂ) := by
    rw [← eval_wick_eq_wickMonomial]
    exact Polynomial.eval_map_apply Complex.ofRealHom x
  have hx (x : FinLatticeSites 2 N) := gibbsCoarseSite_eq_torus_box 2 N R L hL hbox ω x
  simp only [← periodicFourierCharacter_eq_torusFourierPhase 2 N L hL] at hx
  let f : FinLatticeSites 2 N → ℂ := fun x =>
    (wickMonomial j c (ω (gibbsMaskedSiteTest 2 N (gibbsCoarseMask 2 N R) x)) : ℂ)
  change optimalRegularityWeightedCoefficients 2 s (symmetricNyquistSplitCoefficients 2 N
    (symmetricNyquistLatticeCoefficient 2 N f)) q = _
  simp only [optimalRegularityWeightedCoefficients, symmetricNyquistSplitCoefficients, hb, ite_true,
    hshare, Complex.ofReal_one, one_mul]
  congr 1
  unfold symmetricNyquistLatticeCoefficient finiteFourierCoefficient
  have hneg : -integerLatticeMode 2 N q = fun l => (-(q l) : ZMod N) := by
    ext l
    simp [integerLatticeMode]
  rw [hneg]
  simp only [f, ← he, hx]
  simp_rw [mul_comm (Q.eval _)]
  have hs := gibbsFixedCutoff_sum_eval_fourier_at 2 N j R hdegree p q hp hq
    (fun i => gibbsSiteMode 2 N ω (integerLatticeMode 2 N (p i))) Q hQ
  change (∑ x : FinLatticeSites 2 N, periodicFourierCharacter 2 N
    (fun l => (-(q l) : ZMod N)) x * Q.eval (∑ i, gibbsSiteMode 2 N ω
      (integerLatticeMode 2 N (p i)) * periodicFourierCharacter 2 N
        (integerLatticeMode 2 N (p i)) x)) = _ at hs
  change (N : ℂ)⁻¹ ^ 2 * (∑ x : FinLatticeSites 2 N, periodicFourierCharacter 2 N
    (fun l => (-(q l) : ZMod N)) x * Q.eval (∑ i, gibbsSiteMode 2 N ω
      (integerLatticeMode 2 N (p i)) * periodicFourierCharacter 2 N
        (integerLatticeMode 2 N (p i)) x)) = _
  rw [hs]
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  field_simp

#print axioms gibbsCoarseWickNyquistLift_coordinate
end Pphi2Clean.UpstreamLattice
