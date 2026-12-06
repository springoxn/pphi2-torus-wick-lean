import AImathPPhi2Clean.GibbsResidueHolder

noncomputable section
open MeasureTheory
namespace Pphi2Clean.UpstreamLattice
open Pphi2Clean.Continuum

/-- Positive real multiplier used in the counting norm estimates. -/
def gibbsMassWeight (d N : ℕ) [NeZero N] (L mass : ℝ) (p : FinLatticeSites d N) : ℝ :=
  L⁻¹ ^ d / fixedVolumeMassSymbolReal d N L mass p

/-- Pointwise massive majorant with a constant independent of mesh and frequency. -/
theorem gibbsMassWeight_le_radius (d N : ℕ) [NeZero N] (L mass : ℝ)
    (hL : 0 < L) (hm : 0 < mass) (p : FinLatticeSites d N) :
    gibbsMassWeight d N L mass p ≤
      (L⁻¹ ^ d / min (mass ^ 2) (16 / L ^ 2)) /
        (1 + (periodicFrequencyRadius d N p : ℝ) ^ 2) := by
  let M : ℝ := min (mass ^ 2) (16 / L ^ 2)
  let r : ℝ := periodicFrequencyRadius d N p
  have hM : 0 < M := lt_min (by positivity) (by positivity)
  have h₁ : M ≤ mass ^ 2 := min_le_left _ _
  have h₂ : M ≤ 16 / L ^ 2 := min_le_right _ _
  have h₃ := mul_le_mul_of_nonneg_right h₂ (sq_nonneg r)
  have hlow : M * (1 + r ^ 2) ≤ fixedVolumeMassSymbolReal d N L mass p := by
    apply le_trans _ (fixedVolumeMassSymbolReal_ge_radius d N L mass hL p)
    change M * (1 + r ^ 2) ≤ mass ^ 2 + 16 * r ^ 2 / L ^ 2
    linarith only [h₁, h₃, show 16 * r ^ 2 / L ^ 2 = 16 / L ^ 2 * r ^ 2 by ring]
  unfold gibbsMassWeight
  rw [div_div]
  exact div_le_div_of_nonneg_left (by positivity) (mul_pos hM (by positivity)) hlow

/-- The physical residue tail has no grid-cardinality factor. The inputs are
counting norm bounds for the full and excluded multipliers respectively. -/
theorem gibbsLatticeResidueTail_le_norms (d N j R : ℕ) [NeZero N] (hj : 2 ≤ j)
    (L mass : ℝ) (hL : 0 < L) (hm : 0 < mass) (A B : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hfull : (∑ p, gibbsMassWeight d N L mass p ^ ((j : ℝ) / (j - 1 : ℕ))) ≤
      A ^ ((j : ℝ) / (j - 1 : ℕ)))
    (htail : (∑ p : FinLatticeSites d N,
      (if N ≤ 4 * R ∨ periodicFrequencyRadius d N p ≤ R then 0 else
        gibbsMassWeight d N L mass p) ^ ((j : ℝ) / (j - 1 : ℕ))) ≤ B ^ ((j : ℝ) / (j - 1 : ℕ))) :
    (gibbsResidueSum d N j (gibbsLatticeMultiplier d N L mass (fun _ ↦ 1))).re -
      (gibbsResidueSum d N j (gibbsLatticeMultiplier d N L mass (gibbsCoarseMask d N R))).re ≤
      (j : ℝ) * (B * A ^ (j - 1)) := by
  let keep := fun (p : FinLatticeSites d N) ↦ N ≤ 4 * R ∨ periodicFrequencyRadius d N p ≤ R
  have hb (p : FinLatticeSites d N) : 0 ≤ gibbsMassWeight d N L mass p :=
    div_nonneg (by positivity) (fixedVolumeMassSymbolReal_pos d N L mass hm p).le
  refine (gibbsLatticeResidueTail_le d N j R L mass hL hm).trans ?_
  calc
    _ ≤ ∑ _i : Fin j, B * A ^ (j - 1) := Finset.sum_le_sum fun i _ ↦
      gibbsResidue_single_tail_le j hj i _ hb keep A B hA hB hfull htail
    _ = _ := by simp

/-- Squared error of the actual site Wick energy. No covariance or moment
hypotheses remain; only bounds for the two scalar frequency sums are inputs. -/
theorem gibbsActualLatticeEnergy_le_norms (d N j R : ℕ) [NeZero N] (hj : 2 ≤ j)
    (L mass : ℝ) (hL : 0 < L) (hm : 0 < mass) (A B : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hfull : (∑ p, gibbsMassWeight d N L mass p ^ ((j : ℝ) / (j - 1 : ℕ))) ≤
      A ^ ((j : ℝ) / (j - 1 : ℕ)))
    (htail : (∑ p : FinLatticeSites d N,
      (if N ≤ 4 * R ∨ periodicFrequencyRadius d N p ≤ R then 0 else
        gibbsMassWeight d N L mass p) ^ ((j : ℝ) / (j - 1 : ℕ))) ≤ B ^ ((j : ℝ) / (j - 1 : ℕ))) :
    let T := latticeCovarianceGJ d N (L / (N : ℝ)) mass
      (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm
    let f := gibbsMaskedSiteTest d N (fun _ ↦ 1)
    let g := gibbsMaskedSiteTest d N (gibbsCoarseMask d N R)
    let c := (∑ p, gibbsLatticeMultiplier d N L mass (fun _ ↦ 1) p).re
    let cK := (∑ p, gibbsLatticeMultiplier d N L mass (gibbsCoarseMask d N R) p).re
    (∫ ω, ((L / (N : ℝ)) ^ d * ∑ x,
      (wickMonomial j c (ω (f x)) - wickMonomial j cK (ω (g x)))) ^ 2
      ∂finiteCovarianceGaussianMeasure T) ≤
      L ^ (2*d) * (j.factorial : ℝ) * ((j : ℝ) * (B * A ^ (j - 1))) := by
  have h := gibbsActualLatticeEnergy_error_sums d N j R L mass hL hm
  dsimp only at h ⊢
  rw [h]
  exact mul_le_mul_of_nonneg_left (gibbsLatticeResidueTail_le_norms d N j R hj L mass hL hm
    A B hA hB hfull htail) (by positivity)

#print axioms gibbsMassWeight_le_radius
#print axioms gibbsLatticeResidueTail_le_norms
#print axioms gibbsActualLatticeEnergy_le_norms
end Pphi2Clean.UpstreamLattice
