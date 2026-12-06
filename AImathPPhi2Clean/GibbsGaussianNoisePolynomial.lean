import AImathPPhi2Clean.GibbsNelsonMomentGrowth
import Mathlib.Algebra.MvPolynomial.Degrees

noncomputable section
open MeasureTheory MvPolynomial
namespace Pphi2Clean.UpstreamLattice
open Pphi2Clean.Continuum

private def wickOn {ι : Type*} (c : ℝ) (P : MvPolynomial ι ℝ) : ℕ → MvPolynomial ι ℝ
  | 0 => 1
  | 1 => P
  | n+2 => P * wickOn c P (n+1) - C ((n+1 : ℝ) * c) * wickOn c P n

private theorem eval_wickOn {ι : Type*} (z : ι → ℝ) (c : ℝ) (P : MvPolynomial ι ℝ)
    (n : ℕ) : eval z (wickOn c P n) = wickMonomial n c (eval z P) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [wickOn]
  | one => simp [wickOn]
  | more n h₀ h₁ => simp [wickOn, wickMonomial_succ_succ, h₀, h₁]

private theorem degree_const_mul {ι : Type*} (c : ℝ) (P : MvPolynomial ι ℝ) :
    (C c * P).totalDegree ≤ P.totalDegree := by
  simpa using totalDegree_mul (C c) P

private theorem degree_sub_le {ι : Type*} (P Q : MvPolynomial ι ℝ) :
    (P - Q).totalDegree ≤ max P.totalDegree Q.totalDegree := by
  exact totalDegree_sub P Q

private theorem degree_wickOn {ι : Type*} (c : ℝ) (P : MvPolynomial ι ℝ)
    (hP : P.totalDegree ≤ 1) (n : ℕ) : (wickOn c P n).totalDegree ≤ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [wickOn]
  | one => exact hP
  | more n h₀ h₁ =>
    simp only [wickOn]
    apply (degree_sub_le _ _).trans
    apply max_le
    · have h := totalDegree_mul P (wickOn c P (n+1))
      omega
    · have h := degree_const_mul ((n+1 : ℝ) * c) (wickOn c P n)
      omega

private def noiseLinear {ι : Type*} [Fintype ι]
    (T : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι) (f : ι → ℝ) :
    MvPolynomial (Fin (Fintype.card ι)) ℝ :=
  ∑ i, C ((T f) ((Fintype.equivFin ι).symm i)) * X i

private theorem degree_noiseLinear {ι : Type*} [Fintype ι]
    (T : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι) (f : ι → ℝ) :
    (noiseLinear T f).totalDegree ≤ 1 := by
  unfold noiseLinear
  apply totalDegree_finsetSum_le
  intro i _
  exact (degree_const_mul _ _).trans (by simp)

private theorem eval_noiseLinear {ι : Type*} [Fintype ι]
    (T : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι) (f : ι → ℝ)
    (z : Fin (Fintype.card ι) → ℝ) :
    eval z (noiseLinear T f) = covarianceConfiguration T z f := by
  simp [noiseLinear, covarianceConfiguration_apply, mul_comm]

/-- Pullback of a masked lattice energy to the independent standard Gaussian noise. -/
theorem gibbsMaskedPolynomialEnergy_noise_polynomial (N k : ℕ) [NeZero N]
    (a : Fin k → ℝ) (b L mass : ℝ) (w : FinLatticeSites 2 N → ℝ)
    (T : (FinLatticeSites 2 N → ℝ) →L[ℝ] EuclideanSpace ℝ (FinLatticeSites 2 N)) :
    ∃ P : MvPolynomial (Fin (Fintype.card (FinLatticeSites 2 N))) ℝ,
      P.totalDegree ≤ k ∧ ∀ z, eval z P =
        gibbsMaskedPolynomialEnergy N k a b L mass w (covarianceConfiguration T z) := by
  let g := gibbsMaskedSiteTest 2 N w
  let c := (∑ p, gibbsLatticeMultiplier 2 N L mass w p).re
  let F := fun x j ↦ wickOn c (noiseLinear T (g x)) j
  refine ⟨C ((L / (N : ℝ)) ^ (2 : ℕ)) * ∑ x, (C b * F x k + ∑ i, C (a i) * F x i.val), ?_, ?_⟩
  · apply (degree_const_mul _ _).trans
    apply totalDegree_finsetSum_le
    intro x _
    apply (totalDegree_add _ _).trans
    apply max_le
    · exact (degree_const_mul _ _).trans (degree_wickOn _ _ (degree_noiseLinear _ _) _)
    · apply totalDegree_finsetSum_le
      intro i _
      exact (degree_const_mul _ _).trans ((degree_wickOn _ _ (degree_noiseLinear _ _) _).trans i.isLt.le)
  · intro z
    simp [F, eval_wickOn, eval_noiseLinear, gibbsMaskedPolynomialEnergy, c, g]

/-- The full minus coarse energy uses the same standard noise for both masks. -/
theorem gibbsPolynomialEnergyError_noise_polynomial (N k R : ℕ) [NeZero N]
    (a : Fin k → ℝ) (b L mass : ℝ)
    (T : (FinLatticeSites 2 N → ℝ) →L[ℝ] EuclideanSpace ℝ (FinLatticeSites 2 N)) :
    ∃ P : MvPolynomial (Fin (Fintype.card (FinLatticeSites 2 N))) ℝ,
      P.totalDegree ≤ k ∧ ∀ z, eval z P =
        gibbsMaskedPolynomialEnergy N k a b L mass 1 (covarianceConfiguration T z) -
        gibbsMaskedPolynomialEnergy N k a b L mass (gibbsCoarseMask 2 N R)
          (covarianceConfiguration T z) := by
  obtain ⟨P, hP, hPe⟩ := gibbsMaskedPolynomialEnergy_noise_polynomial N k a b L mass 1 T
  obtain ⟨Q, hQ, hQe⟩ := gibbsMaskedPolynomialEnergy_noise_polynomial N k a b L mass (gibbsCoarseMask 2 N R) T
  exact ⟨P - Q, (degree_sub_le _ _).trans (max_le hP hQ), fun z ↦ by simp [hPe, hQe]⟩

/-- The energy difference used in the tail estimate is the one in the squared rate. -/
theorem gibbsMaskedPolynomialEnergy_sub_eq_wickError (N k R : ℕ) [NeZero N]
    (a : Fin (k + 1) → ℝ) (L mass : ℝ)
    (ω : WeakDual ℝ (FinLatticeSites 2 N → ℝ)) :
    gibbsMaskedPolynomialEnergy N k (fun i ↦ a i.castSucc) (a (Fin.last k)) L mass 1 ω -
      gibbsMaskedPolynomialEnergy N k (fun i ↦ a i.castSucc) (a (Fin.last k)) L mass
        (gibbsCoarseMask 2 N R) ω =
      ∑ j, a j * gibbsLatticeWickError N j.val R L mass ω := by
  let F (j : ℕ) (x : FinLatticeSites 2 N) : ℝ :=
    wickMonomial j (∑ p, gibbsLatticeMultiplier 2 N L mass 1 p).re
      (ω (gibbsMaskedSiteTest 2 N 1 x))
  let G (j : ℕ) (x : FinLatticeSites 2 N) : ℝ :=
    wickMonomial j (∑ p, gibbsLatticeMultiplier 2 N L mass (gibbsCoarseMask 2 N R) p).re
      (ω (gibbsMaskedSiteTest 2 N (gibbsCoarseMask 2 N R) x))
  let v := (L / (N : ℝ)) ^ (2 : ℕ)
  change v * (∑ x, (a (Fin.last k) * F k x + ∑ i : Fin k, a i.castSucc * F i.val x)) -
    v * (∑ x, (a (Fin.last k) * G k x + ∑ i : Fin k, a i.castSucc * G i.val x)) =
    ∑ j : Fin (k + 1), a j * (v * ∑ x, (F j.val x - G j.val x))
  simp_rw [mul_left_comm (a _) v, ← Finset.mul_sum, ← mul_sub]
  congr 1
  simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, Finset.sum_add_distrib, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun x (i : Fin k) ↦ a i.castSucc * F i.val x), Finset.sum_comm (f := fun x (i : Fin k) ↦ a i.castSucc * G i.val x)]; ring

#print axioms gibbsPolynomialEnergyError_noise_polynomial
#print axioms gibbsMaskedPolynomialEnergy_sub_eq_wickError
end Pphi2Clean.UpstreamLattice
