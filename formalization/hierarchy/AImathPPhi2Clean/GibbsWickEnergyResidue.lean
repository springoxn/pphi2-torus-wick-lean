import AImathPPhi2Clean.GibbsLatticeEnergyPairing
import AImathPPhi2Clean.PPhi2Wick

open MeasureTheory
namespace Pphi2Clean.UpstreamLattice

noncomputable def gibbsResidueSum (d N j : ℕ) [NeZero N]
    (b : FinLatticeSites d N → ℂ) : ℂ := by
  classical
  exact ∑ p : Fin j → FinLatticeSites d N, if (∑ i, p i) = 0 then ∏ i, b (p i) else 0

/-- Exact finite-grid squared error once the local Wick moments are supplied. -/
theorem gibbsWickEnergy_error_eq_residue {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (d N j : ℕ) [NeZero N] (L c cK : ℝ)
    (X Y : FinLatticeSites d N → Ω → ℝ) (b bK : FinLatticeSites d N → ℂ) :
    let D := fun x ω ↦ wickMonomial j c (X x ω) - wickMonomial j cK (Y x ω)
    let K := fun (b : FinLatticeSites d N → ℂ) z ↦
      ((∑ p, b p * periodicFourierCharacter d N p z) ^ j).re
    (∀ x y, Integrable (fun ω ↦ D x ω * D y ω) μ) →
    (∀ x y, (∫ ω, D x ω * D y ω ∂μ) =
      (j.factorial : ℝ) * (K b (x-y) - K bK (x-y))) →
    (∫ ω, ((L / (N : ℝ)) ^ d * ∑ x, D x ω) ^ 2 ∂μ) =
      L ^ (2*d) * (j.factorial : ℝ) *
        ((gibbsResidueSum d N j b).re - (gibbsResidueSum d N j bK).re) := by
  classical
  dsimp only
  intro hi hm
  let A := fun (b : FinLatticeSites d N → ℂ) x y ↦
    (j.factorial : ℝ) * ((∑ p, b p * periodicFourierCharacter d N p (x-y)) ^ j).re
  have h := gibbs_integral_site_error μ
    (fun x ω ↦ wickMonomial j c (X x ω)) (fun x ω ↦ wickMonomial j cK (Y x ω))
    (A b) (A bK) ((L / (N : ℝ)) ^ d) hi (fun x y ↦ by
      simpa only [A, mul_sub] using hm x y)
  have hs (b : FinLatticeSites d N → ℂ) :
      (∑ x, ∑ y, A b x y) =
        (j.factorial : ℝ) * ((N : ℂ) ^ (2*d) * gibbsResidueSum d N j b).re := by
    unfold A gibbsResidueSum
    simp only [← Finset.mul_sum, ← Complex.re_sum]
    rw [Finset.sum_comm, gibbsFourier_sum_pair_kernel_pow]
  rw [h, hs, hs]
  have hf : ((L / (N : ℝ)) ^ d) ^ 2 * (N : ℝ) ^ (2*d) = L ^ (2*d) := by
    exact_mod_cast gibbsFourier_mesh_pair_factor d N (L : ℂ)
  simp only [← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  linear_combination ((j.factorial : ℝ) * ((gibbsResidueSum d N j b).re -
    (gibbsResidueSum d N j bK).re)) * hf

#print axioms gibbsWickEnergy_error_eq_residue
end Pphi2Clean.UpstreamLattice
