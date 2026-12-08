import AImathPPhi2Clean.GibbsFixedCutoffAliasing
import Mathlib.Algebra.Polynomial.Eval.Degree

noncomputable section
namespace Pphi2Clean.UpstreamLattice

/-- Integer zero-mode coefficient of a power of a finite Fourier sum. -/
def gibbsZeroModePower {ι : Type*} [Fintype ι] {d : ℕ}
    (p : ι → Fin d → ℤ) (j : ℕ) (b : ι → ℂ) : ℂ :=
  ∑ u : Fin j → ι, if (∑ i, p (u i)) = 0 then ∏ i, b (u i) else 0

/-- Integer zero-mode coefficient after applying a polynomial in the field. -/
def gibbsZeroModePolynomial {ι : Type*} [Fintype ι] {d : ℕ}
    (p : ι → Fin d → ℤ) (k : ℕ) (a : ℕ → ℂ) (b : ι → ℂ) : ℂ :=
  ∑ j ∈ Finset.range (k + 1), a j * gibbsZeroModePower p j b

/-- A fixed Fourier cutoff makes the lattice sum of any polynomial of degree
at most `k` exactly its integer zero mode times the number of sites. -/
theorem gibbsFixedCutoff_sum_eval {ι : Type*} [Fintype ι]
    (d N k R : ℕ) [NeZero N] (hN : k * R < N)
    (p : ι → Fin d → ℤ) (hp : ∀ i l, |p i l| ≤ (R : ℤ)) (b : ι → ℂ)
    (Q : Polynomial ℂ) (hQ : Q.natDegree ≤ k) :
    (∑ x : FinLatticeSites d N,
      Q.eval (∑ i, b i * periodicFourierCharacter d N (fun l ↦ (p i l : ZMod N)) x)) =
    (N : ℂ)^d * gibbsZeroModePolynomial p k Q.coeff b := by
  classical
  simp_rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hQ)]
  rw [Finset.sum_comm]
  unfold gibbsZeroModePolynomial
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← Finset.mul_sum]
  have hjN := (Nat.mul_le_mul_right R (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).trans_lt hN
  have hs : (∑ x : FinLatticeSites d N,
      (∑ i, b i * periodicFourierCharacter d N (fun l ↦ (p i l : ZMod N)) x)^j) =
      (N : ℂ)^d * gibbsZeroModePower p j b := gibbsFixedCutoff_sum_pow d N j R hjN p hp b
  rw [hs]
  ring

/-- The shared finite formula is continuous jointly in the polynomial and
Fourier coefficients; in particular, the Wick variance may vary with the mesh. -/
theorem gibbsZeroModePolynomial_continuous {ι : Type*} [Fintype ι] {d : ℕ}
    (p : ι → Fin d → ℤ) (k : ℕ) :
    Continuous (fun ab : (ℕ → ℂ) × (ι → ℂ) ↦ gibbsZeroModePolynomial p k ab.1 ab.2) := by
  unfold gibbsZeroModePolynomial gibbsZeroModePower
  apply continuous_finsetSum
  intro j _
  apply ((continuous_apply j).comp continuous_fst).mul
  apply continuous_finsetSum
  intro u _
  split_ifs
  · exact continuous_finsetProd _ fun i _ ↦ (continuous_apply (u i)).comp continuous_snd
  · exact continuous_const

#print axioms gibbsFixedCutoff_sum_eval
#print axioms gibbsZeroModePolynomial_continuous
end Pphi2Clean.UpstreamLattice
