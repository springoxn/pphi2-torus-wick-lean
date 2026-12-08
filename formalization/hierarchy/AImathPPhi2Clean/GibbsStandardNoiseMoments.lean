import AImathPPhi2Clean.GibbsGaussianNoisePolynomial

noncomputable section
open MeasureTheory Filter MvPolynomial
namespace Pphi2Clean.UpstreamLattice
open Pphi2Clean.Continuum

/-- Dimension-independent polynomial moment input on independent standard noise. -/
def StandardGaussianPolynomialMoment (k : ℕ) (B : ℝ) : Prop :=
  ∀ (d p : ℕ), 2 ≤ p → ∀ P : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ k →
    let γ := Pphi2Clean.LatticeGaussian.productGaussian d 1
    (∫⁻ z, ENNReal.ofReal (|eval z P| ^ p) ∂γ) ≤
      ENNReal.ofReal ((B * ((p : ℝ)^k * Real.sqrt (∫ z, (eval z P)^2 ∂γ))) ^ p)

/-- The standard-noise estimate, if supplied, gives the moment bound on the
actual covariance Gaussian, with no cutoff- or dimension-dependent loss. -/
theorem gibbsActualEnergy_moments_of_standard (k : ℕ) (hk : 2 ≤ k)
    (a : Fin (k + 1) → ℝ) (L mass : ℝ) (hL : 0 < L) (hm : 0 < mass)
    (B : ℝ) (hB : 0 ≤ B) (hStd : StandardGaussianPolynomialMoment k B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p R N : ℕ) [NeZero N], 2 ≤ p →
      let V := gibbsMaskedPolynomialEnergy N k (fun i ↦ a i.castSucc) (a (Fin.last k)) L mass 1
      let W := gibbsMaskedPolynomialEnergy N k (fun i ↦ a i.castSucc) (a (Fin.last k)) L mass
        (gibbsCoarseMask 2 N R)
      let μ := finiteCovarianceGaussianMeasure (latticeCovarianceGJ 2 N (L / (N : ℝ)) mass
        (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm)
      (∫⁻ ω, ENNReal.ofReal (|V ω - W ω| ^ p) ∂μ) ≤
        ENNReal.ofReal ((C * ((p : ℝ)^k * ((R : ℝ)+1) ^ (-(1 : ℝ)/k))) ^ p) := by
  obtain ⟨D, hD, hRate⟩ := gibbsActualLatticePolynomialEnergy_uniform_rate k hk a L mass hL hm
  refine ⟨B * Real.sqrt D, by positivity, ?_⟩
  intro p R N _ hp V W μ
  let T := latticeCovarianceGJ 2 N (L / (N : ℝ)) mass
    (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm
  let γ := Pphi2Clean.LatticeGaussian.productGaussian (Fintype.card (FinLatticeSites 2 N)) 1
  let E := fun ω ↦ V ω - W ω
  have hmap := covarianceConfiguration_measurable T
  have hE : Measurable E := (gibbsMaskedPolynomialEnergy_measurable ..).sub
    (gibbsMaskedPolynomialEnergy_measurable ..)
  obtain ⟨P, hP, hEq⟩ := gibbsPolynomialEnergyError_noise_polynomial N k R
    (fun i ↦ a i.castSucc) (a (Fin.last k)) L mass T
  change ∀ z, eval z P = E (covarianceConfiguration T z) at hEq
  have hSq : (∫ z, (eval z P)^2 ∂γ) = ∫ ω, (E ω)^2 ∂μ := by
    simp_rw [hEq]
    exact (integral_map hmap.aemeasurable (hE.pow_const 2).aestronglyMeasurable).symm
  have hMom : (∫⁻ ω, ENNReal.ofReal (|E ω| ^ p) ∂μ) =
      ∫⁻ z, ENNReal.ofReal (|eval z P| ^ p) ∂γ := by
    simp_rw [hEq]
    exact lintegral_map (hE.abs.pow_const p).ennreal_ofReal hmap
  have hBase : 0 < (R : ℝ) + 1 := by positivity
  have hBound := hRate N R
  change (∫ ω, (∑ j, a j * gibbsLatticeWickError N j.val R L mass ω)^2 ∂μ) ≤ _ at hBound
  have hRoot : Real.sqrt (∫ z, (eval z P)^2 ∂γ) ≤
      Real.sqrt D * ((R : ℝ)+1) ^ (-(1 : ℝ)/k) := by
    rw [hSq]
    simp_rw [show ∀ ω, E ω = ∑ j, a j * gibbsLatticeWickError N j.val R L mass ω from
      gibbsMaskedPolynomialEnergy_sub_eq_wickError N k R a L mass]
    refine (Real.sqrt_le_sqrt hBound).trans_eq ?_
    rw [Real.sqrt_mul hD.le, Real.sqrt_eq_rpow (((R : ℝ) + 1) ^ (-(2 : ℝ) / k)), ← Real.rpow_mul hBase.le]
    congr 2
    ring
  change (∫⁻ ω, ENNReal.ofReal (|E ω| ^ p) ∂μ) ≤ _
  rw [hMom]
  refine (hStd _ p hp P hP).trans (ENNReal.ofReal_le_ofReal ?_)
  apply pow_le_pow_left₀ (by positivity)
  calc
    _ ≤ B * ((p : ℝ)^k * (Real.sqrt D * ((R : ℝ)+1) ^ (-(1 : ℝ)/k))) := by gcongr
    _ = _ := by ring

#print axioms gibbsActualEnergy_moments_of_standard
theorem gibbsActualEnergy_exp_tail_of_standard (k : ℕ) (hk : 2 ≤ k) (he : Even k)
    (a : Fin (k + 1) → ℝ) (ha : 0 < a (Fin.last k))
    (L mass : ℝ) (hL : 0 < L) (hm : 0 < mass)
    (B : ℝ) (hB : 0 ≤ B) (hStd : StandardGaussianPolynomialMoment k B) (rate : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ (N : ℕ) [NeZero N],
      let V := gibbsMaskedPolynomialEnergy N k (fun i ↦ a i.castSucc) (a (Fin.last k)) L mass 1
      let μ := finiteCovarianceGaussianMeasure (latticeCovarianceGJ 2 N (L / (N : ℝ)) mass
        (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm)
      μ {ω | V ω ≤ -(n : ℝ)} ≤ ENNReal.ofReal (Real.exp (-(n : ℝ) * rate)) := by
  obtain ⟨C, hC, hMom⟩ := gibbsActualEnergy_moments_of_standard k hk a L mass hL hm B hB hStd
  exact gibbsNelson_exp_tail_of_polynomial_moments k (by omega) he
    (fun i ↦ a i.castSucc) (a (Fin.last k)) ha L mass hL hm C hC
    (fun p R N _ hp ↦ hMom p R N hp) rate

#print axioms gibbsActualEnergy_exp_tail_of_standard

-- The premise above is a theorem argument, not an axiom.

end Pphi2Clean.UpstreamLattice
