import AImathPPhi2Clean.GibbsActualLatticeEnergy

noncomputable section
open Filter
namespace Pphi2Clean.UpstreamLattice
open Pphi2Clean.Continuum

/-- Actual coarse covariance on the diagonal, with the lattice normalization. -/
def gibbsCoarsePointVariance (d N R : ℕ) [NeZero N] (L mass : ℝ) : ℝ :=
  (∑ p, gibbsLatticeMultiplier d N L mass (gibbsCoarseMask d N R) p).re

/-- Each retained mode is counted once, including the zero mode. -/
theorem gibbsCoarsePointVariance_eq_box (d N R : ℕ) [NeZero N] (L mass : ℝ)
    (hN : 4 * R < N) :
    gibbsCoarsePointVariance d N R L mass =
      ((L : ℂ)⁻¹ ^ d * ∑ q : Fin d → Fin (2 * R + 1),
        (fixedVolumeMassSymbol d N L mass
          (integerLatticeMode d N (torusIntegerFrequencyMode d R q)))⁻¹).re := by
  unfold gibbsCoarsePointVariance gibbsLatticeMultiplier gibbsCoarseMask
  congr 1
  rw [← Finset.mul_sum]
  congr 1
  simp only [not_le.mpr hN, false_or, periodicFrequencyRadius_le_iff]
  simp_rw [apply_ite (fun r : ℝ ↦ (r : ℂ)), Complex.ofReal_zero, Complex.ofReal_one]
  simp_rw [ite_div, zero_div, one_div]
  exact periodicFrequencyBox_sum d N R (by omega) (fun p ↦ (fixedVolumeMassSymbol d N L mass p)⁻¹)

/-- The actual grid cutoff Wick variance tends to the continuum Fourier box variance. -/
theorem gibbsCoarsePointVariance_tendsto (d R : ℕ) (L mass : ℝ) (hm : 0 < mass) :
    Tendsto (fun n : ℕ ↦ gibbsCoarsePointVariance d (n+1) R L mass) atTop
      (nhds ((L : ℂ)⁻¹ ^ d * ∑ q : Fin d → Fin (2 * R + 1),
        ((torusMassSymbol d L mass (torusIntegerFrequencyMode d R q) : ℂ))⁻¹).re) := by
  have hs := tendsto_finsetSum Finset.univ (fun (q : Fin d → Fin (2 * R + 1)) _ ↦
    fixedVolumeMassSymbol_integerLatticeMode_inv_tendsto d L mass hm (torusIntegerFrequencyMode d R q))
  have h := (Complex.continuous_re.tendsto _).comp (hs.const_mul ((L : ℂ)⁻¹ ^ d))
  apply h.congr'
  filter_upwards [eventually_ge_atTop (4 * R)] with n hn
  exact (gibbsCoarsePointVariance_eq_box d (n+1) R L mass (by omega)).symm

#print axioms gibbsCoarsePointVariance_eq_box
#print axioms gibbsCoarsePointVariance_tendsto
end Pphi2Clean.UpstreamLattice
