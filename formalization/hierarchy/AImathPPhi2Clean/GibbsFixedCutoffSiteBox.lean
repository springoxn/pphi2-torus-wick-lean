import AImathPPhi2Clean.GibbsFixedCutoffAmplitude
import AImathPPhi2Clean.GibbsWickCoefficients

noncomputable section
namespace Pphi2Clean.UpstreamLattice
open Pphi2Clean.Continuum

/-- On a resolved box the actual coarse observation is the sample of a
Fourier polynomial on the physical torus, with the actual site modes. -/
theorem gibbsCoarseSite_eq_torus_box (d N R : ℕ) [NeZero N]
    (L : ℝ) (hL : L ≠ 0) (hN : 4 * R < N)
    (ω : WeakDual ℝ (FinLatticeField d N)) (x : FinLatticeSites d N) :
    (ω (gibbsMaskedSiteTest d N (gibbsCoarseMask d N R) x) : ℂ) =
      ∑ q : Fin d → Fin (2 * R + 1),
        gibbsSiteMode d N ω (integerLatticeMode d N (torusIntegerFrequencyMode d R q)) *
          torusFourierPhase d L (torusIntegerFrequencyMode d R q)
            (latticePhysicalPoint d N (L / (N : ℝ)) x) := by
  rw [gibbsMaskedSite_eq_mode_sum d N ω _ (gibbsCoarseMask_neg d N R)]
  simp only [gibbsCoarseMask, not_le.mpr hN, false_or, periodicFrequencyRadius_le_iff]
  simp_rw [apply_ite (fun r : ℝ ↦ (r : ℂ)), Complex.ofReal_zero, Complex.ofReal_one,
    ite_mul, zero_mul, one_mul]
  rw [periodicFrequencyBox_sum d N R (by omega)]
  simp only [← periodicFourierCharacter_eq_torusFourierPhase d N L hL]
  rfl
#print axioms gibbsCoarseSite_eq_torus_box

/-- The actual coarse site energy is the integer zero mode of its Wick
polynomial, multiplied by the physical torus area. -/
theorem gibbsCoarsePolynomialEnergy_eq_boxZeroMode (N k R : ℕ) [NeZero N]
    (L mass : ℝ) (hL : L ≠ 0) (hbox : 4 * R < N) (hdegree : k * R < N)
    (a : Fin k → ℝ) (lead : ℝ) (ω : WeakDual ℝ (FinLatticeField 2 N)) :
    let Q := (gibbsWickPotential k a lead (gibbsCoarsePointVariance 2 N R L mass)).map
      Complex.ofRealHom
    let p := torusIntegerFrequencyMode 2 R
    (gibbsMaskedPolynomialEnergy N k a lead L mass (gibbsCoarseMask 2 N R) ω : ℂ) =
      (L : ℂ)^2 * gibbsZeroModePolynomial p k Q.coeff
        (fun q => gibbsSiteMode 2 N ω (integerLatticeMode 2 N (p q))) := by
  intro Q p
  have hp (q : Fin 2 → Fin (2 * R + 1)) (l : Fin 2) : |p q l| ≤ (R : ℤ) := by
    change |((q l).val : ℤ) - (R : ℤ)| ≤ (R : ℤ)
    have hq := (q l).isLt
    rw [abs_le]
    constructor <;> omega
  have hQ : Q.natDegree ≤ k := Polynomial.natDegree_map_le.trans
    (gibbsWickPotential_natDegree_le k a lead _)
  have hx (x : FinLatticeSites 2 N) := gibbsCoarseSite_eq_torus_box 2 N R L hL hbox ω x
  simp only [← periodicFourierCharacter_eq_torusFourierPhase 2 N L hL] at hx
  rw [gibbsMaskedPolynomialEnergy_eq_eval_potential]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_natCast,
    Complex.ofReal_sum]
  have he (x : ℝ) : Q.eval (x : ℂ) =
      Complex.ofReal ((gibbsWickPotential k a lead (gibbsCoarsePointVariance 2 N R L mass)).eval x) :=
    Polynomial.eval_map_apply Complex.ofRealHom x
  unfold gibbsCoarsePointVariance at he
  simp_rw [← he]
  simp_rw [hx]
  have hs := gibbsFixedCutoff_sum_eval 2 N k R hdegree p hp
    (fun q => gibbsSiteMode 2 N ω (integerLatticeMode 2 N (p q))) Q hQ
  change (∑ x : FinLatticeSites 2 N, Q.eval (∑ q, gibbsSiteMode 2 N ω (integerLatticeMode 2 N (p q)) * periodicFourierCharacter 2 N (integerLatticeMode 2 N (p q)) x)) = _ at hs
  rw [hs]
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  field_simp

#print axioms gibbsCoarsePolynomialEnergy_eq_boxZeroMode
end Pphi2Clean.UpstreamLattice
