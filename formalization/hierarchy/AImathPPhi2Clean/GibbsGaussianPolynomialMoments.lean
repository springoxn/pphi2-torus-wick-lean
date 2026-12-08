import AImathPPhi2Clean.GibbsWickChaosDecomposition
import AImathPPhi2Clean.GibbsStandardNoiseWeights

set_option autoImplicit false
set_option maxHeartbeats 200000

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal NNReal

namespace Pphi2Clean

/-- A dimension-independent constant for the finite Gaussian polynomial filtration. -/
def gaussianPolynomialMomentConstant (k : ℕ) : ℝ :=
  (k + 1 : ℕ) * ((2 * (k + 1)) ^ k : ℕ)

private theorem sum_ofReal_constant (k : ℕ) (a : ℝ) :
    (∑ _j ∈ Finset.range (k + 1), ENNReal.ofReal a) =
      ENNReal.ofReal ((k + 1 : ℕ) * a) := by
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast (k + 1),
    ← ENNReal.ofReal_mul (Nat.cast_nonneg (k + 1))]

theorem wickDegreeSpan_eLpNorm_le {d k : ℕ} [Nonempty (Fin d)]
    {f : (Fin d → ℝ) → ℝ} (hf : f ∈ wickDegreeSpan d k)
    {p : ℕ} (hp : 0 < p) :
    eLpNorm f (p : ℝ≥0∞) (LatticeGaussian.productGaussian d 1) ≤
      ENNReal.ofReal (gaussianPolynomialMomentConstant k * (p : ℝ) ^ k *
        ‖(wickDegreeSpan_memLp hf).toLp f‖) := by
  classical
  obtain ⟨c, hc, hLc⟩ := wickDegreeSpan_exists_L2_coefficients hf
  let F (j : ℕ) := fun x => ∑ α ∈ wickTupleProfiles d j, c α * wickMultiEval α x
  have hdecomp : f = ∑ j ∈ Finset.range (k + 1), F j := by
    funext x
    simpa [F] using (hc x).trans (wickDegreeProfiles_sum_by_degree _)
  have hnorm (j : ℕ) (hj : j ∈ Finset.range (k + 1)) :
      eLpNorm (F j) (p : ℝ≥0∞) (LatticeGaussian.productGaussian d 1) ≤
        ENNReal.ofReal (((2 * (k + 1)) ^ k : ℕ) * (p : ℝ) ^ k *
          ‖(wickDegreeSpan_memLp hf).toLp f‖) := by
    have hjk : j ≤ k := by simpa using hj
    have hconst : (2 * j + 1) ^ j ≤ (2 * (k + 1)) ^ k := by
      exact (Nat.pow_le_pow_left (by omega) j).trans
        (Nat.pow_le_pow_right (by omega) hjk)
    have hpower : (p : ℝ) ^ j ≤ (p : ℝ) ^ k := by
      exact pow_le_pow_right₀ (by exact_mod_cast hp) hjk
    have hLj := wickHomogeneous_norm_le_total hjk c
    rw [← hLc] at hLj
    refine (wickHomogeneous_eLpNorm_polynomial_le c hp).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hcreal : (((2 * j + 1) ^ j : ℕ) : ℝ) ≤
        (((2 * (k + 1)) ^ k : ℕ) : ℝ) := by exact_mod_cast hconst
    have hfactor := mul_le_mul hcreal hpower (pow_nonneg (Nat.cast_nonneg p) j)
      (Nat.cast_nonneg ((2 * (k + 1)) ^ k))
    exact mul_le_mul hfactor hLj (norm_nonneg _) (by positivity)
  have htriangle := eLpNorm_sum_le (s := Finset.range (k + 1)) (f := F)
    (μ := LatticeGaussian.productGaussian d 1) (p := (p : ℝ≥0∞))
    (fun j _ => (wickExpansion_memLp (wickTupleProfiles d j) c).aestronglyMeasurable)
    (by exact_mod_cast hp)
  have hsum := Finset.sum_le_sum hnorm
  have hsame := congrArg (fun g : (Fin d → ℝ) → ℝ =>
    eLpNorm g (p : ℝ≥0∞) (LatticeGaussian.productGaussian d 1)) hdecomp
  have hbound := hsame.le.trans (htriangle.trans hsum)
  rw [sum_ofReal_constant] at hbound
  simpa only [gaussianPolynomialMomentConstant, mul_assoc] using hbound

theorem one_le_gaussianPolynomialMomentConstant (k : ℕ) :
    1 ≤ gaussianPolynomialMomentConstant k := by
  have h : 0 < (k + 1) * (2 * (k + 1)) ^ k := by positivity
  unfold gaussianPolynomialMomentConstant
  exact_mod_cast h

/-- Absolute moments of the full finite chaos filtration, including zero noise dimension. -/
theorem wickDegreeSpan_lintegral_le {d k : ℕ}
    {f : (Fin d → ℝ) → ℝ} (hf : f ∈ wickDegreeSpan d k)
    {p : ℕ} (hp : 0 < p) :
    (∫⁻ x, ENNReal.ofReal (|f x| ^ p) ∂LatticeGaussian.productGaussian d 1) ≤
      ENNReal.ofReal ((gaussianPolynomialMomentConstant k * ((p : ℝ) ^ k *
        Real.sqrt (∫ x, (f x) ^ 2 ∂LatticeGaussian.productGaussian d 1))) ^ p) := by
  cases d with
  | zero =>
    have hconst : f = fun _ => f 0 := by
      funext x
      exact congrArg f (Subsingleton.elim x 0)
    rw [hconst]
    simp only [integral_const, probReal_univ, one_smul,
      lintegral_const, measure_univ, mul_one, Real.sqrt_sq_eq_abs]
    apply ENNReal.ofReal_le_ofReal
    apply pow_le_pow_left₀ (abs_nonneg _)
    have hpone : (1 : ℝ) ≤ p := by exact_mod_cast hp
    have hfactor := mul_le_mul (one_le_gaussianPolynomialMomentConstant k)
      (one_le_pow₀ hpone : (1 : ℝ) ≤ (p : ℝ) ^ k) (by norm_num : (0 : ℝ) ≤ 1)
      (le_trans (by norm_num) (one_le_gaussianPolynomialMomentConstant k))
    simpa only [one_mul, mul_assoc] using
      mul_le_mul_of_nonneg_right hfactor (abs_nonneg (f 0))
  | succ d =>
    have h := ENNReal.pow_le_pow_left (n := p) (wickDegreeSpan_eLpNorm_le hf hp)
    have hpzero : (p : ℝ≥0) ≠ 0 := by exact_mod_cast hp.ne'
    have heq := eLpNorm_nnreal_pow_eq_lintegral
      (f := f) (μ := LatticeGaussian.productGaussian (d + 1) 1) hpzero
    simp only [NNReal.coe_natCast, ENNReal.coe_natCast, ENNReal.rpow_natCast,
      Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _)] at heq
    have hB : 0 ≤ gaussianPolynomialMomentConstant k :=
      le_trans (by norm_num) (one_le_gaussianPolynomialMomentConstant k)
    rw [← ENNReal.ofReal_pow (mul_nonneg (mul_nonneg hB
      (pow_nonneg (Nat.cast_nonneg p) k)) (norm_nonneg _))] at h
    simpa only [heq, wickDegreeSpan_norm_eq_sqrt_integral hf, mul_assoc] using h

namespace UpstreamLattice
open Pphi2Clean.Continuum

/-- The independent-noise moment input is discharged by an explicit uniform constant. -/
theorem standardGaussianPolynomialMoment (k : ℕ) :
    StandardGaussianPolynomialMoment k (gaussianPolynomialMomentConstant k) := by
  intro d p hp P hP
  exact wickDegreeSpan_lintegral_le (mvPolynomial_eval_mem_wickDegreeSpan P hP)
    (by omega)

/-- Uniform moments of the actual full-minus-coarse periodic lattice energy. -/
theorem gibbsActualEnergy_moments (k : ℕ) (hk : 2 ≤ k)
    (a : Fin (k + 1) → ℝ) (L mass : ℝ) (hL : 0 < L) (hm : 0 < mass) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p R N : ℕ) [NeZero N], 2 ≤ p →
      let V := gibbsMaskedPolynomialEnergy N k (fun i ↦ a i.castSucc) (a (Fin.last k)) L mass 1
      let W := gibbsMaskedPolynomialEnergy N k (fun i ↦ a i.castSucc) (a (Fin.last k)) L mass
        (gibbsCoarseMask 2 N R)
      let μ := finiteCovarianceGaussianMeasure (latticeCovarianceGJ 2 N (L / (N : ℝ)) mass
        (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm)
      (∫⁻ ω, ENNReal.ofReal (|V ω - W ω| ^ p) ∂μ) ≤
        ENNReal.ofReal ((C * ((p : ℝ)^k * ((R : ℝ)+1) ^ (-(1 : ℝ)/k))) ^ p) :=
  gibbsActualEnergy_moments_of_standard k hk a L mass hL hm
    (gaussianPolynomialMomentConstant k)
    (le_trans (by norm_num) (one_le_gaussianPolynomialMomentConstant k))
    (standardGaussianPolynomialMoment k)

/-- Every exponential lower-tail rate holds uniformly in the lattice cutoff. -/
theorem gibbsActualEnergy_exp_tail (k : ℕ) (hk : 2 ≤ k) (he : Even k)
    (a : Fin (k + 1) → ℝ) (ha : 0 < a (Fin.last k))
    (L mass : ℝ) (hL : 0 < L) (hm : 0 < mass) (rate : ℝ) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ (N : ℕ) [NeZero N],
      let V := gibbsMaskedPolynomialEnergy N k (fun i ↦ a i.castSucc) (a (Fin.last k)) L mass 1
      let μ := finiteCovarianceGaussianMeasure (latticeCovarianceGJ 2 N (L / (N : ℝ)) mass
        (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm)
      μ {ω | V ω ≤ -(n : ℝ)} ≤ ENNReal.ofReal (Real.exp (-(n : ℝ) * rate)) :=
  gibbsActualEnergy_exp_tail_of_standard k hk he a ha L mass hL hm
    (gaussianPolynomialMomentConstant k)
    (le_trans (by norm_num) (one_le_gaussianPolynomialMomentConstant k))
    (standardGaussianPolynomialMoment k) rate

/-- Actual Gibbs weights have a cutoff-uniform finite squared integral. -/
theorem gibbsActualEnergy_weightSq (k : ℕ) (hk : 2 ≤ k) (he : Even k)
    (a : Fin (k + 1) → ℝ) (ha : 0 < a (Fin.last k))
    (L mass : ℝ) (hL : 0 < L) (hm : 0 < mass) :
    ∃ K : ENNReal, K < ⊤ ∧ ∀ (N : ℕ) [NeZero N],
      let V := gibbsMaskedPolynomialEnergy N k (fun i ↦ a i.castSucc) (a (Fin.last k)) L mass 1
      let μ := finiteCovarianceGaussianMeasure (latticeCovarianceGJ 2 N (L / (N : ℝ)) mass
        (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm)
      (∫⁻ ω, ENNReal.ofReal (Real.exp (-V ω) ^ 2) ∂μ) ≤ K :=
  gibbsActualEnergy_weightSq_of_standard k hk he a ha L mass hL hm
    (gaussianPolynomialMomentConstant k)
    (le_trans (by norm_num) (one_le_gaussianPolynomialMomentConstant k))
    (standardGaussianPolynomialMoment k)

end UpstreamLattice

end Pphi2Clean

#print axioms Pphi2Clean.wickDegreeSpan_eLpNorm_le
#print axioms Pphi2Clean.wickDegreeSpan_lintegral_le
#print axioms Pphi2Clean.UpstreamLattice.standardGaussianPolynomialMoment
#print axioms Pphi2Clean.UpstreamLattice.gibbsActualEnergy_moments
#print axioms Pphi2Clean.UpstreamLattice.gibbsActualEnergy_exp_tail
#print axioms Pphi2Clean.UpstreamLattice.gibbsActualEnergy_weightSq
