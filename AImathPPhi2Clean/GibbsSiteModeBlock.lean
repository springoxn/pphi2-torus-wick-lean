import AImathPPhi2Clean.GibbsSiteModeCovariance

noncomputable section
open MeasureTheory
namespace Pphi2Clean.UpstreamLattice
open Pphi2Clean.Continuum

private theorem probeBlockSum (d N : ℕ) [NeZero N] (L mass : ℝ)
    (p : FinLatticeSites d N) (b c : Bool) :
    (∑ k, star (gibbsProbeSpectrum d N p b k) *
      (gibbsProbeSpectrum d N p c k / fixedVolumeMassSymbol d N L mass k)) =
    (if b = c then if p = -p then if b then 0 else 1 else (1 : ℂ) / 2 else 0) /
      fixedVolumeMassSymbol d N L mass p := by
  classical
  let F := fun k => star (gibbsProbeSpectrum d N p b k) *
    (gibbsProbeSpectrum d N p c k / fixedVolumeMassSymbol d N L mass k)
  have hsum : ∑ k, F k = ∑ k ∈ ({p, -p} : Finset _), F k := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [F, gibbsProbeSpectrum, hk.1, hk.2]
  change ∑ k, F k = _
  rw [hsum]
  by_cases h : p = -p
  · have hset : ({p, -p} : Finset _) = {p} := by rw [← h]; simp
    rw [hset, Finset.sum_singleton]
    simp only [F, gibbsProbeSpectrum, ite_eq_left h, star_add]
    cases b <;> cases c <;>
      simp [gibbsProbeCoeff, div_eq_mul_inv] <;> ring
  · rw [Finset.sum_pair h]
    have hn : -p ≠ p := Ne.symm h
    cases b <;> cases c <;>
      simp [F, gibbsProbeSpectrum, gibbsProbeCoeff, h, hn, fixedVolumeMassSymbol_neg,
        div_eq_mul_inv, map_ofNat] <;> ring_nf <;> rw [Complex.I_sq] <;> ring

/-- The actual conjugacy block has variance one half of the spectral variance
per component, except at self-opposite residues where it is purely real. -/
theorem gibbsActualSiteMode_covariance_same (d N : ℕ) [NeZero N]
    (L mass : ℝ) (hL : 0 < L) (hm : 0 < mass)
    (p : FinLatticeSites d N) (b c : Bool) :
    let T := latticeCovarianceGJ d N (L / (N : ℝ)) mass
      (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm
    (∫ ω : WeakDual ℝ (FinLatticeField d N),
      (if b then (gibbsSiteMode d N ω p).im else (gibbsSiteMode d N ω p).re) *
        (if c then (gibbsSiteMode d N ω p).im else (gibbsSiteMode d N ω p).re)
      ∂finiteCovarianceGaussianMeasure T) =
      (if b = c then if p = -p then if b then 0 else 1 else (1 : ℝ) / 2 else 0) *
        ((L : ℝ)⁻¹ ^ d * (fixedVolumeMassSymbolReal d N L mass p)⁻¹) := by
  classical
  dsimp only
  rw [gibbsActualSiteMode_covariance]
  change _ * (((N : ℂ)⁻¹ ^ d) * (∑ k,
    star (gibbsProbeSpectrum d N p b k) *
      (gibbsProbeSpectrum d N p c k / fixedVolumeMassSymbol d N L mass k))).re = _
  rw [probeBlockSum, fixedVolumeMassSymbol_eq_real]
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hs : ((L / (N : ℝ)) ^ d)⁻¹ * (N : ℝ)⁻¹ ^ d = L⁻¹ ^ d := by
    rw [← inv_pow, ← mul_pow, ← mul_inv, div_mul_cancel₀ _ hn]
  have hpref (t : ℝ) :
      ((L / (N : ℝ)) ^ d)⁻¹ * ((N : ℂ)⁻¹ ^ d *
        ((t : ℂ) / (fixedVolumeMassSymbolReal d N L mass p : ℂ))).re =
      t * (L⁻¹ ^ d * (fixedVolumeMassSymbolReal d N L mass p)⁻¹) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_pow,
      ← Complex.ofReal_div, ← Complex.ofReal_mul, Complex.ofReal_re, ← mul_assoc, hs]
    ring
  split_ifs <;> first
  | exact hpref 0
  | exact hpref 1
  | simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using hpref (1 / 2)

#print axioms gibbsActualSiteMode_covariance_same
end Pphi2Clean.UpstreamLattice
