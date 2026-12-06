import AImathPPhi2Clean.PPhi2Wick
import AImathPPhi2Clean.GibbsGaussianNoisePolynomial

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace Pphi2Clean

def wickMultiEval {d : ℕ} (α : Fin d → ℕ) (x : Fin d → ℝ) : ℝ :=
  ∏ i, wickMonomial (α i) 1 (x i)

/-- The total-degree filtration, including the constant chaos. -/
def wickDegreeSpan (d k : ℕ) : Submodule ℝ ((Fin d → ℝ) → ℝ) :=
  Submodule.span ℝ {f | ∃ α : Fin d → ℕ, (∑ i, α i) ≤ k ∧ f = wickMultiEval α}

theorem wickMultiEval_mem_degreeSpan {d k : ℕ} (α : Fin d → ℕ)
    (hα : (∑ i, α i) ≤ k) : wickMultiEval α ∈ wickDegreeSpan d k :=
  Submodule.subset_span ⟨α, hα, rfl⟩

theorem wickDegreeSpan_mono {d k l : ℕ} (hkl : k ≤ l) :
    wickDegreeSpan d k ≤ wickDegreeSpan d l := by
  apply Submodule.span_le.mpr
  rintro f ⟨α, hα, rfl⟩
  exact wickMultiEval_mem_degreeSpan α (hα.trans hkl)

private theorem coord_mul_wick (k : ℕ) (x : ℝ) :
    x * wickMonomial k 1 x = wickMonomial (k + 1) 1 x +
      (k : ℝ) * wickMonomial (k - 1) 1 x := by
  cases k with
  | zero => simp
  | succ k => rw [wickMonomial_succ_succ]; push_cast; ring

private theorem coord_mul_multi {d : ℕ} (j : Fin d) (α : Fin d → ℕ)
    (x : Fin d → ℝ) :
    x j * wickMultiEval α x =
      wickMultiEval (Function.update α j (α j + 1)) x +
      (α j : ℝ) * wickMultiEval (Function.update α j (α j - 1)) x := by
  classical
  have split (β : Fin d → ℕ) : wickMultiEval β x =
      wickMonomial (β j) 1 (x j) *
        ∏ i ∈ Finset.univ.erase j, wickMonomial (β i) 1 (x i) :=
    (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)).symm
  rw [split α, split (Function.update α j (α j + 1)),
    split (Function.update α j (α j - 1))]
  simp only [Function.update_self]
  have hup (v : ℕ) :
      (∏ i ∈ Finset.univ.erase j, wickMonomial (Function.update α j v i) 1 (x i)) =
        ∏ i ∈ Finset.univ.erase j, wickMonomial (α i) 1 (x i) := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  rw [hup, hup, ← mul_assoc, coord_mul_wick]
  ring

theorem coord_mul_mem_wickDegreeSpan {d k : ℕ} (j : Fin d)
    {f : (Fin d → ℝ) → ℝ} (hf : f ∈ wickDegreeSpan d k) :
    (fun x => x j * f x) ∈ wickDegreeSpan d (k + 1) := by
  classical
  let M : ((Fin d → ℝ) → ℝ) →ₗ[ℝ] ((Fin d → ℝ) → ℝ) :=
    { toFun := fun g x => x j * g x
      map_add' := by intros; funext x; simp [mul_add]
      map_smul' := by intros; funext x; simp; ring }
  have hm : Submodule.map M (wickDegreeSpan d k) ≤ wickDegreeSpan d (k + 1) := by
    rw [wickDegreeSpan, Submodule.map_span_le]
    rintro g ⟨α, hα, rfl⟩
    have hu : (∑ i, Function.update α j (α j + 1) i) ≤ k + 1 := by
      rw [Finset.sum_update_of_mem (Finset.mem_univ j)]
      simp only [Finset.sdiff_singleton_eq_erase]
      have he := Finset.add_sum_erase Finset.univ α (Finset.mem_univ j)
      omega
    have hl : (∑ i, Function.update α j (α j - 1) i) ≤ k + 1 := by
      calc
        _ ≤ ∑ i, α i := Finset.sum_le_sum fun i _ => by
          by_cases hij : i = j
          · subst i; simp
          · simp [Function.update_of_ne hij]
        _ ≤ k + 1 := hα.trans (Nat.le_succ k)
    have heq : M (wickMultiEval α) =
        wickMultiEval (Function.update α j (α j + 1)) +
          (α j : ℝ) • wickMultiEval (Function.update α j (α j - 1)) := by
      funext x
      exact coord_mul_multi j α x
    rw [heq]
    exact Submodule.add_mem _ (wickMultiEval_mem_degreeSpan _ hu)
      (Submodule.smul_mem _ _ (wickMultiEval_mem_degreeSpan _ hl))
  exact hm ⟨f, hf, rfl⟩

private theorem coord_pow_mul_mem {d k : ℕ} (j : Fin d) (e : ℕ)
    {f : (Fin d → ℝ) → ℝ} (hf : f ∈ wickDegreeSpan d k) :
    (fun x => x j ^ e * f x) ∈ wickDegreeSpan d (k + e) := by
  induction e with
  | zero => simpa using hf
  | succ e ih =>
    convert coord_mul_mem_wickDegreeSpan j ih using 1 <;>
      simp [pow_succ, mul_left_comm, mul_assoc, Nat.add_assoc]

private theorem monomial_eval_mem {d : ℕ} (s : Fin d →₀ ℕ) (a : ℝ) :
    (fun x => MvPolynomial.eval x (MvPolynomial.monomial s a)) ∈
      wickDegreeSpan d (∑ i, s i) := by
  classical
  induction s using Finsupp.induction with
  | zero =>
    have hc : (fun _ : Fin d → ℝ => a) = a • wickMultiEval (fun _ => 0) := by
      funext x; simp [wickMultiEval]
    simpa [hc] using Submodule.smul_mem (wickDegreeSpan d 0) a
      (wickMultiEval_mem_degreeSpan (fun _ => 0) (by simp : (∑ _ : Fin d, 0) ≤ 0))
  | @single_add j e s hjs he ih =>
    have ht := coord_pow_mul_mem j e ih
    simpa [MvPolynomial.monomial_add_single, MvPolynomial.eval_mul,
      MvPolynomial.eval_pow, Finset.sum_add_distrib, mul_comm, add_comm] using ht

/-- Polynomial degree alone gives a degree-preserving finite Wick span. -/
theorem mvPolynomial_eval_mem_wickDegreeSpan {d k : ℕ}
    (P : MvPolynomial (Fin d) ℝ) (hP : P.totalDegree ≤ k) :
    (fun x => MvPolynomial.eval x P) ∈ wickDegreeSpan d k := by
  classical
  have heval : (fun x => MvPolynomial.eval x P) =
      ∑ s ∈ P.support, fun x => MvPolynomial.eval x
        (MvPolynomial.monomial s (MvPolynomial.coeff s P)) := by
    funext x
    simp only [Finset.sum_apply, ← map_sum]
    exact congrArg (MvPolynomial.eval x) (MvPolynomial.as_sum P)
  rw [heval]
  apply Submodule.sum_mem
  intro s hs
  apply wickDegreeSpan_mono (k := ∑ i, s i) (l := k) _ (monomial_eval_mem s _)
  have h := (MvPolynomial.le_totalDegree hs).trans hP
  rw [Finsupp.sum_fintype] at h
  · exact h
  · intro; rfl

#print axioms mvPolynomial_eval_mem_wickDegreeSpan

namespace UpstreamLattice
open Pphi2Clean.Continuum

/-- The actual full-minus-coarse energy belongs to the same degree filtration. -/
theorem gibbsPolynomialEnergyError_mem_wickDegreeSpan (N k R : ℕ) [NeZero N]
    (a : Fin k → ℝ) (b L mass : ℝ)
    (T : (FinLatticeSites 2 N → ℝ) →L[ℝ] EuclideanSpace ℝ (FinLatticeSites 2 N)) :
    (fun z =>
      gibbsMaskedPolynomialEnergy N k a b L mass 1 (covarianceConfiguration T z) -
      gibbsMaskedPolynomialEnergy N k a b L mass (gibbsCoarseMask 2 N R)
        (covarianceConfiguration T z)) ∈
      wickDegreeSpan (Fintype.card (FinLatticeSites 2 N)) k := by
  obtain ⟨P, hP, heval⟩ :=
    gibbsPolynomialEnergyError_noise_polynomial N k R a b L mass T
  have heq : (fun z => MvPolynomial.eval z P) = _ := funext heval
  rw [← heq]
  exact mvPolynomial_eval_mem_wickDegreeSpan P hP

#print axioms gibbsPolynomialEnergyError_mem_wickDegreeSpan
end UpstreamLattice
end Pphi2Clean
