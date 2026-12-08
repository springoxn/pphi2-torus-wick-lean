import AImathPPhi2Clean.GibbsWickDegreeSpan
import AImathPPhi2Clean.GibbsGaussianPolynomial
import Mathlib.MeasureTheory.Integral.Pi

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Pphi2Clean

theorem wickMultiEval_continuous {d : ℕ} (α : Fin d → ℕ) :
    Continuous (wickMultiEval α) := by
  unfold wickMultiEval
  simp_rw [← eval_wick_eq_wickMonomial]
  exact continuous_finsetProd _ fun i _ =>
    (Wick.wick 1 (α i)).continuous.comp (continuous_apply i)

theorem wickMultiEval_memLp {d : ℕ} (α : Fin d → ℕ) :
    MemLp (wickMultiEval α) 2 (LatticeGaussian.productGaussian d 1) := by
  classical
  apply (memLp_two_iff_integrable_sq (wickMultiEval_continuous α).aestronglyMeasurable).2
  have hi (i : Fin d) :
      Integrable (fun x : ℝ => wickMonomial (α i) 1 x ^ 2) (gaussianReal 0 1) := by
    simp_rw [← eval_wick_eq_wickMonomial]
    exact (Continuum.gibbs_gaussian_polynomial_memLp
      (X := fun x : ℝ => x) IsGaussian.hasGaussianLaw_id (Wick.wick 1 (α i))).integrable_sq
  simpa [wickMultiEval, Finset.prod_pow, LatticeGaussian.productGaussian] using
    Integrable.fintype_prod hi

/-- The pointwise finite Wick filtration consists of square-integrable functions. -/
theorem wickDegreeSpan_memLp {d k : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : f ∈ wickDegreeSpan d k) :
    MemLp f 2 (LatticeGaussian.productGaussian d 1) := by
  classical
  induction hf using Submodule.span_induction with
  | mem f hf => obtain ⟨α, _, rfl⟩ := hf; exact wickMultiEval_memLp α
  | zero => simp
  | add f g _ _ hf hg => exact hf.add hg
  | smul a f _ hf => exact hf.const_smul a

def wickL2MultiEval {d : ℕ} (α : Fin d → ℕ) :
    Lp ℝ 2 (LatticeGaussian.productGaussian d 1) :=
  (wickMultiEval_memLp α).toLp (wickMultiEval α)

/-- The algebraic finite-chaos filtration inside the actual Gaussian Hilbert space. -/
def wickL2DegreeSpan (d k : ℕ) :
    Submodule ℝ (Lp ℝ 2 (LatticeGaussian.productGaussian d 1)) :=
  Submodule.span ℝ {F | ∃ α : Fin d → ℕ, (∑ i, α i) ≤ k ∧ F = wickL2MultiEval α}

theorem wickDegreeSpan_toLp_mem {d k : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : f ∈ wickDegreeSpan d k) :
    (wickDegreeSpan_memLp hf).toLp f ∈ wickL2DegreeSpan d k := by
  classical
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨α, hα, rfl⟩ := hf
    exact Submodule.subset_span ⟨α, hα, rfl⟩
  | zero => simp
  | add f g hf hg ihf ihg =>
    rw [MemLp.toLp_add (wickDegreeSpan_memLp hf) (wickDegreeSpan_memLp hg)]
    exact Submodule.add_mem _ ihf ihg
  | smul a f hf ih =>
    rw [MemLp.toLp_const_smul a (wickDegreeSpan_memLp hf)]
    exact Submodule.smul_mem _ a ih

theorem mvPolynomial_eval_toLp_mem_wickL2DegreeSpan {d k : ℕ}
    (P : MvPolynomial (Fin d) ℝ) (hP : P.totalDegree ≤ k) :
    (wickDegreeSpan_memLp (mvPolynomial_eval_mem_wickDegreeSpan P hP)).toLp
      (fun x => MvPolynomial.eval x P) ∈ wickL2DegreeSpan d k :=
  wickDegreeSpan_toLp_mem (mvPolynomial_eval_mem_wickDegreeSpan P hP)

namespace UpstreamLattice
open Continuum

/-- Actual full-minus-coarse energy in the Gaussian L2 filtration, without a moment premise. -/
theorem gibbsPolynomialEnergyError_toLp_mem_wickL2DegreeSpan
    (N k R : ℕ) [NeZero N] (a : Fin k → ℝ) (b L mass : ℝ)
    (T : (FinLatticeSites 2 N → ℝ) →L[ℝ] EuclideanSpace ℝ (FinLatticeSites 2 N)) :
    let E := fun z =>
      gibbsMaskedPolynomialEnergy N k a b L mass 1 (covarianceConfiguration T z) -
      gibbsMaskedPolynomialEnergy N k a b L mass (gibbsCoarseMask 2 N R)
        (covarianceConfiguration T z)
    (wickDegreeSpan_memLp
      (gibbsPolynomialEnergyError_mem_wickDegreeSpan N k R a b L mass T)).toLp E ∈
      wickL2DegreeSpan (Fintype.card (FinLatticeSites 2 N)) k :=
  wickDegreeSpan_toLp_mem
    (gibbsPolynomialEnergyError_mem_wickDegreeSpan N k R a b L mass T)

#print axioms gibbsPolynomialEnergyError_toLp_mem_wickL2DegreeSpan
end UpstreamLattice
#print axioms wickMultiEval_memLp
#print axioms wickDegreeSpan_toLp_mem
#print axioms mvPolynomial_eval_toLp_mem_wickL2DegreeSpan
end Pphi2Clean
