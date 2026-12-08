import AImathPPhi2Clean.GibbsWickPairingCount
import AImathPPhi2Clean.GibbsWickTensorNormalization

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Pphi2Clean

theorem wickMultiEval_multiblock_integrable {q d : ℕ}
    (α : Fin q → Fin d → ℕ) :
    Integrable (fun x => ∏ b, wickMultiEval (α b) x)
      (LatticeGaussian.productGaussian d 1) := by
  classical
  have hi (r : Fin d) :
      Integrable (fun t : ℝ => ∏ b, wickMonomial (α b r) 1 t)
        (gaussianReal 0 1) := by
    have h := Continuum.gibbs_gaussian_polynomial_pair_integrable
      (μ := gaussianReal 0 1) (X := fun x : ℝ => x) (Y := fun x : ℝ => x)
      IsGaussian.hasGaussianLaw_id IsGaussian.hasGaussianLaw_id
      (∏ b, Wick.wick 1 (α b r)) (1 : Polynomial ℝ)
    simpa only [Polynomial.eval_prod, Polynomial.eval_one, mul_one,
      eval_wick_eq_wickMonomial] using h
  have h := Integrable.fintype_prod hi
  have heq (x : Fin d → ℝ) :
      (∏ b, wickMultiEval (α b) x) =
        ∏ r, ∏ b, wickMonomial (α b r) 1 (x r) := by
    simp only [wickMultiEval]
    exact Finset.prod_comm
  simpa only [LatticeGaussian.productGaussian, heq] using h

/-- Actual weighted Wick expansions, allowing a different finite index type in each block. -/
theorem wickExpansion_moment_eq_pairingCount {q d : ℕ}
    {A : Fin q → Type*} [∀ b, Fintype (A b)]
    (c : ∀ b, A b → ℝ) (α : ∀ b, A b → Fin d → ℕ) :
    (∫ x, ∏ b, (∑ a, c b a * wickMultiEval (α b a) x)
      ∂LatticeGaussian.productGaussian d 1) =
      ∑ a : ∀ b, A b, (∏ b, c b (a b)) *
        (wickPairingCount (wickBlockDegree (fun b => α b (a b)))
          (fun b => α b (a b)) : ℝ) := by
  classical
  have hi (a : ∀ b, A b) :
      Integrable (fun x => ∏ b, c b (a b) * wickMultiEval (α b (a b)) x)
        (LatticeGaussian.productGaussian d 1) := by
    simpa only [Finset.prod_mul_distrib] using
      (wickMultiEval_multiblock_integrable (fun b => α b (a b))).const_mul
        (∏ b, c b (a b))
  simp_rw [Fintype.prod_sum]
  rw [integral_finsetSum _ (fun a _ => hi a)]
  apply Finset.sum_congr rfl
  intro a _
  simp_rw [Finset.prod_mul_distrib]
  rw [integral_const_mul, wickMultiEval_eq_pairingCount _ _ le_rfl]

/-- Mixed-order ordered tensor blocks inherit the exact Gaussian pairing expansion. -/
theorem wickTensor_mixed_moment {q d : ℕ} (j : Fin q → ℕ)
    (T : ∀ b, (Fin (j b) → Fin d) → ℝ) :
    (∫ x, ∏ b, (∑ a : Fin (j b) → Fin d,
      T b a * wickMultiEval (wickTupleCounts a) x)
      ∂LatticeGaussian.productGaussian d 1) =
      ∑ a : ∀ b, Fin (j b) → Fin d, (∏ b, T b (a b)) *
        (wickPairingCount (wickBlockDegree (fun b => wickTupleCounts (a b)))
          (fun b => wickTupleCounts (a b)) : ℝ) :=
  wickExpansion_moment_eq_pairingCount T (fun _ a => wickTupleCounts a)

theorem wickTensor_power_moment {d j : ℕ}
    (T : (Fin j → Fin d) → ℝ) (q : ℕ) :
    (∫ x, (∑ a : Fin j → Fin d,
      T a * wickMultiEval (wickTupleCounts a) x) ^ q
      ∂LatticeGaussian.productGaussian d 1) =
      ∑ a : Fin q → (Fin j → Fin d), (∏ b, T (a b)) *
        (wickPairingCount (wickBlockDegree (fun b => wickTupleCounts (a b)))
          (fun b => wickTupleCounts (a b)) : ℝ) := by
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    wickTensor_mixed_moment (d := d) (fun _ : Fin q => j) (fun _ => T)

end Pphi2Clean

#print axioms Pphi2Clean.wickMultiEval_multiblock_integrable
#print axioms Pphi2Clean.wickExpansion_moment_eq_pairingCount
#print axioms Pphi2Clean.wickTensor_mixed_moment
#print axioms Pphi2Clean.wickTensor_power_moment
