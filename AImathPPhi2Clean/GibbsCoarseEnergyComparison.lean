import AImathPPhi2Clean.GibbsGaussianNoisePolynomial

noncomputable section
open MeasureTheory
namespace Pphi2Clean.UpstreamLattice
open Pphi2Clean.Continuum

private theorem maskedEnergy_memLp (N k : ℕ) [NeZero N]
    (a : Fin k → ℝ) (b L mass : ℝ) (hL : 0 < L) (hm : 0 < mass)
    (w : FinLatticeSites 2 N → ℝ) :
    let T := latticeCovarianceGJ 2 N (L / (N : ℝ)) mass
      (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm
    MemLp (gibbsMaskedPolynomialEnergy N k a b L mass w) 2 (finiteCovarianceGaussianMeasure T) := by
  intro T
  unfold gibbsMaskedPolynomialEnergy
  apply MemLp.const_mul
  apply memLp_finsetSum
  intro x _
  have h (j : ℕ) : MemLp (fun ω =>
      wickMonomial j (∑ p, gibbsLatticeMultiplier 2 N L mass w p).re
        (ω (gibbsMaskedSiteTest 2 N w x))) 2 (finiteCovarianceGaussianMeasure T) := by
    simp only [← eval_wick_eq_wickMonomial]
    exact gibbs_gaussian_polynomial_memLp (finiteCovarianceGaussianMeasure_eval_hasGaussianLaw T _) _
  exact ((h k).const_mul b).add (memLp_finsetSum _ fun j _ => (h j.val).const_mul (a j))

/-- Two coarse energies evaluated on the same actual site configuration obey
the sum of the individual squared cutoff rates, uniformly in the mesh. -/
theorem gibbsActualCoarseEnergy_pair_uniform_rate (k : ℕ) (hk : 2 ≤ k)
    (a : Fin (k + 1) → ℝ) (L mass : ℝ) (hL : 0 < L) (hm : 0 < mass) :
    ∃ D : ℝ, 0 < D ∧ ∀ (N : ℕ) [NeZero N] (R S : ℕ),
    let μ := finiteCovarianceGaussianMeasure (latticeCovarianceGJ 2 N (L / (N : ℝ)) mass
      (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm)
    let V := fun r => gibbsMaskedPolynomialEnergy N k (fun i => a i.castSucc) (a (Fin.last k))
      L mass (gibbsCoarseMask 2 N r)
    (∫ ω, (V R ω - V S ω)^2 ∂μ) ≤
      D * (((R : ℝ) + 1) ^ (-(2 : ℝ) / k) + ((S : ℝ) + 1) ^ (-(2 : ℝ) / k)) := by
  obtain ⟨D, hD, hRate⟩ := gibbsActualLatticePolynomialEnergy_uniform_rate k hk a L mass hL hm
  refine ⟨2 * D, by positivity, ?_⟩
  intro N _ R S μ V
  let W := gibbsMaskedPolynomialEnergy N k (fun i => a i.castSucc) (a (Fin.last k)) L mass 1
  have hW : MemLp W 2 μ := maskedEnergy_memLp N k _ _ L mass hL hm _
  have hV (r : ℕ) : MemLp (V r) 2 μ := maskedEnergy_memLp N k _ _ L mass hL hm _
  have hI (r : ℕ) : Integrable (fun ω => (W ω - V r ω)^2) μ :=
    (hW.sub (hV r)).integrable_sq
  have hRS : Integrable (fun ω => (V R ω - V S ω)^2) μ :=
    ((hV R).sub (hV S)).integrable_sq
  have hRate' (r : ℕ) : (∫ ω, (W ω - V r ω)^2 ∂μ) ≤
      D * ((r : ℝ) + 1) ^ (-(2 : ℝ) / k) := by
    simpa only [W, V, gibbsMaskedPolynomialEnergy_sub_eq_wickError] using hRate N r
  calc
    _ ≤ ∫ ω, 2 * (W ω - V R ω)^2 + 2 * (W ω - V S ω)^2 ∂μ := by
      apply integral_mono hRS (((hI R).const_mul 2).add ((hI S).const_mul 2))
      intro ω
      change (V R ω - V S ω)^2 ≤ 2 * (W ω - V R ω)^2 + 2 * (W ω - V S ω)^2
      nlinarith [sq_nonneg (2 * W ω - V R ω - V S ω)]
    _ = 2 * (∫ ω, (W ω - V R ω)^2 ∂μ) + 2 * (∫ ω, (W ω - V S ω)^2 ∂μ) := by
      rw [integral_add ((hI R).const_mul 2) ((hI S).const_mul 2)]
      simp only [integral_const_mul]
    _ ≤ _ := by linarith [hRate' R, hRate' S]

#print axioms gibbsActualCoarseEnergy_pair_uniform_rate
end Pphi2Clean.UpstreamLattice
