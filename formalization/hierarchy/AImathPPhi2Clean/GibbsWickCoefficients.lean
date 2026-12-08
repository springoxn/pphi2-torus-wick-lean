import AImathPPhi2Clean.GibbsFixedCutoffL2
import AImathPPhi2Clean.GibbsNelsonEvent

noncomputable section
open Polynomial Filter
namespace Pphi2Clean.UpstreamLattice
open Pphi2Clean.Continuum

theorem gibbsWick_coeff_continuous (j l : ℕ) :
    Continuous (fun c : ℝ ↦ (Wick.wick c j).coeff l) := by
  induction j using Nat.twoStepInduction generalizing l with
  | zero => simpa only [Wick.wick_zero] using (continuous_const : Continuous fun _ : ℝ ↦ (1 : Polynomial ℝ).coeff l)
  | one => simpa only [Wick.wick_one] using (continuous_const : Continuous fun _ : ℝ ↦ (X : Polynomial ℝ).coeff l)
  | more j hj hj' =>
    simp only [Wick.wick_add_two, coeff_sub, coeff_C_mul]
    apply Continuous.sub _ ((continuous_const.mul continuous_id).mul (hj l))
    cases l with
    | zero => simpa using (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ))
    | succ l => simpa using hj' l

theorem gibbsWick_natDegree_le (c : ℝ) (j : ℕ) : (Wick.wick c j).natDegree ≤ j := by
  induction j using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more j hj hj' =>
    rw [Wick.wick_add_two]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine natDegree_mul_le.trans ?_
      rw [natDegree_X]
      omega
    · exact (natDegree_C_mul_le _ _).trans (hj.trans (by omega))

/-- The real polynomial used at a site by the actual masked Gibbs energy. -/
def gibbsWickPotential (k : ℕ) (a : Fin k → ℝ) (b c : ℝ) : Polynomial ℝ :=
  C b * Wick.wick c k + ∑ i : Fin k, C (a i) * Wick.wick c i.val

theorem gibbsWickPotential_coeff_continuous (k : ℕ) (a : Fin k → ℝ) (b : ℝ) (l : ℕ) :
    Continuous (fun c ↦ (gibbsWickPotential k a b c).coeff l) := by
  simp only [gibbsWickPotential, coeff_add, finsetSum_coeff, coeff_C_mul]
  exact (continuous_const.mul (gibbsWick_coeff_continuous k l)).add
    (continuous_finsetSum _ fun (i : Fin k) _ ↦ continuous_const.mul (gibbsWick_coeff_continuous i.val l))

theorem gibbsWickPotential_natDegree_le (k : ℕ) (a : Fin k → ℝ) (b c : ℝ) :
    (gibbsWickPotential k a b c).natDegree ≤ k := by
  unfold gibbsWickPotential
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact (natDegree_C_mul_le _ _).trans (gibbsWick_natDegree_le c k)
  · exact natDegree_sum_le_of_forall_le _ _ (fun i _ ↦
      (natDegree_C_mul_le _ _).trans ((gibbsWick_natDegree_le c i.val).trans i.isLt.le))

theorem gibbsWickPotential_complex_coeff_tendsto (k : ℕ) (a : Fin k → ℝ) (b : ℝ)
    (c : ℕ → ℝ) (cLim : ℝ) (hc : Tendsto c atTop (nhds cLim)) :
    Tendsto (fun n ↦ ((gibbsWickPotential k a b (c n)).map Complex.ofRealHom).coeff)
      atTop (nhds (((gibbsWickPotential k a b cLim).map Complex.ofRealHom).coeff)) := by
  apply tendsto_pi_nhds.mpr
  intro l
  simp only [coeff_map]
  change Tendsto (fun n ↦ ((gibbsWickPotential k a b (c n)).coeff l : ℂ)) atTop
    (nhds (((gibbsWickPotential k a b cLim).coeff l) : ℂ))
  have h := (Complex.continuous_ofReal.comp (gibbsWickPotential_coeff_continuous k a b l)).tendsto cLim
  simpa only [Function.comp_def] using h.comp hc

/-- Pointwise connection with the energy for the actual masked site field. -/
theorem gibbsMaskedPolynomialEnergy_eq_eval_potential (N k : ℕ) [NeZero N]
    (a : Fin k → ℝ) (b L mass : ℝ) (w : FinLatticeSites 2 N → ℝ)
    (ω : WeakDual ℝ (FinLatticeSites 2 N → ℝ)) :
    gibbsMaskedPolynomialEnergy N k a b L mass w ω =
      (L / (N : ℝ))^2 * ∑ x,
        (gibbsWickPotential k a b (∑ p, gibbsLatticeMultiplier 2 N L mass w p).re).eval
          (ω (gibbsMaskedSiteTest 2 N w x)) := by
  simp only [gibbsMaskedPolynomialEnergy, gibbsWickPotential, eval_add, eval_finsetSum,
    eval_mul, eval_C, eval_wick_eq_wickMonomial]

#print axioms gibbsWickPotential_complex_coeff_tendsto
#print axioms gibbsWickPotential_natDegree_le
#print axioms gibbsMaskedPolynomialEnergy_eq_eval_potential
end Pphi2Clean.UpstreamLattice
