import AImathPPhi2Clean.GibbsFixedCutoffPolynomial
import Mathlib.Analysis.Fourier.AddCircleMulti

noncomputable section
open MeasureTheory UnitAddTorus
namespace Pphi2Clean.UpstreamLattice

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)



private theorem integral_torusCharacter {d : ℕ} (p : Fin d → ℤ) :
    (∫ x : UnitAddTorus (Fin d), mFourier p x) = if p = 0 then 1 else 0 := by
  have h := (orthonormal_iff_ite.mp (orthonormal_mFourier (d := Fin d))) 0 p
  rw [ContinuousMap.inner_toLp] at h
  simpa [mFourier_zero, eq_comm] using h.symm

private theorem prod_torusCharacter {ι : Type*} {d : ℕ} (s : Finset ι)
    (p : ι → Fin d → ℤ) (x : UnitAddTorus (Fin d)) :
    (∏ i ∈ s, mFourier (p i) x) = mFourier (∑ i ∈ s, p i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mFourier_zero]
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, mFourier_add]

private theorem integral_torusPower {ι : Type*} [Fintype ι] {d : ℕ}
    (p : ι → Fin d → ℤ) (b : ι → ℂ) (j : ℕ) :
    (∫ x : UnitAddTorus (Fin d), (∑ i, b i * mFourier (p i) x)^j) =
      gibbsZeroModePower p j b := by
  classical
  simp_rw [Fintype.sum_pow, Finset.prod_mul_distrib, prod_torusCharacter]
  rw [integral_finsetSum]
  · unfold gibbsZeroModePower
    apply Finset.sum_congr rfl
    intro u _
    rw [integral_const_mul, integral_torusCharacter]
    split_ifs <;> simp
  · intro u _
    apply Continuous.integrable_of_hasCompactSupport
    · exact continuous_const.mul (mFourier _).continuous
    · exact HasCompactSupport.of_compactSpace _

/-- On the unit torus, Haar averaging of a polynomial of the finite Fourier
field extracts its integer zero mode. -/
theorem gibbsTorus_integral_eval {ι : Type*} [Fintype ι] {d : ℕ}
    (p : ι → Fin d → ℤ) (b : ι → ℂ) (k : ℕ) (Q : Polynomial ℂ)
    (hQ : Q.natDegree ≤ k) :
    (∫ x : UnitAddTorus (Fin d), Q.eval (∑ i, b i * mFourier (p i) x)) =
      gibbsZeroModePolynomial p k Q.coeff b := by
  simp_rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hQ)]
  rw [integral_finsetSum]
  · unfold gibbsZeroModePolynomial
    simp_rw [integral_const_mul, integral_torusPower]
  · intro j _
    apply Continuous.integrable_of_hasCompactSupport
    · fun_prop
    · exact HasCompactSupport.of_compactSpace _

/-- In physical area units a two-dimensional lattice cell sum equals the
continuum integral in rescaled unit-torus coordinates, when no alias occurs. -/
theorem gibbsFixedCutoff_physicalIntegral {ι : Type*} [Fintype ι]
    (N k R : ℕ) [NeZero N] (hN : k * R < N) (L : ℝ)
    (p : ι → Fin 2 → ℤ) (hp : ∀ i l, |p i l| ≤ (R : ℤ)) (b : ι → ℂ)
    (Q : Polynomial ℂ) (hQ : Q.natDegree ≤ k) :
    ((L : ℂ) / (N : ℂ))^2 * (∑ x : FinLatticeSites 2 N,
      Q.eval (∑ i, b i * periodicFourierCharacter 2 N (fun l ↦ (p i l : ZMod N)) x)) =
    (L : ℂ)^2 * ∫ x : UnitAddTorus (Fin 2), Q.eval (∑ i, b i * mFourier (p i) x) := by
  rw [gibbsFixedCutoff_sum_eval 2 N k R hN p hp b Q hQ, gibbsTorus_integral_eval p b k Q hQ]
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  field_simp

#print axioms gibbsTorus_integral_eval
#print axioms gibbsFixedCutoff_physicalIntegral
end Pphi2Clean.UpstreamLattice
