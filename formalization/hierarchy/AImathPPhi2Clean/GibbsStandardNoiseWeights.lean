import AImathPPhi2Clean.GibbsStandardNoiseMoments
import AImathPPhi2Clean.NelsonLayerCake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section
open MeasureTheory Filter Set
namespace Pphi2Clean.UpstreamLattice
open Pphi2Clean.Continuum

private theorem realTail_of_integerTail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (V : Ω → ℝ) (n₀ : ℕ)
    (h : ∀ n : ℕ, n₀ ≤ n →
      μ {ω | V ω ≤ -(n : ℝ)} ≤ ENNReal.ofReal (Real.exp (-(n : ℝ) * 3)))
    (t : ℝ) (ht : 0 < t) :
    μ {ω | V ω ≤ -t} ≤ ENNReal.ofReal (Real.exp (3 * ((n₀ : ℝ) + 1) - 3 * t)) := by
  by_cases hn : n₀ ≤ ⌊t⌋₊
  · refine (measure_mono (show {ω | V ω ≤ -t} ⊆ {ω | V ω ≤ -(⌊t⌋₊ : ℝ)} from ?_)).trans
      ((h _ hn).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)))
    · intro ω hω
      exact le_trans hω (neg_le_neg (Nat.floor_le ht.le))
    · have := Nat.lt_floor_add_one t
      have hn₀ : 0 ≤ (n₀ : ℝ) := by positivity
      linarith
  · have hlt : (⌊t⌋₊ : ℝ) < n₀ := by exact_mod_cast (Nat.lt_of_not_ge hn)
    have hlt' := Nat.lt_floor_add_one t
    calc
      _ ≤ μ univ := measure_mono (subset_univ _)
      _ = ENNReal.ofReal (Real.exp 0) := by simp
      _ ≤ _ := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))

private theorem weightSq_of_integerTail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (V : Ω → ℝ) (hV : Measurable V) (n₀ : ℕ)
    (h : ∀ n : ℕ, n₀ ≤ n →
      μ {ω | V ω ≤ -(n : ℝ)} ≤ ENNReal.ofReal (Real.exp (-(n : ℝ) * 3))) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (-V ω) ^ 2) ∂μ) ≤
      1 + ENNReal.ofReal (2 * Real.exp (3 * ((n₀ : ℝ) + 1))) := by
  let c : ℝ := 3 * ((n₀ : ℝ) + 1)
  have hI : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (c - 3 * t)) *
      ENNReal.ofReal (2 * Real.exp (2 * t))) = ENNReal.ofReal (2 * Real.exp c) := by
    have hprod (t : ℝ) : Real.exp (c - 3 * t) * (2 * Real.exp (2 * t)) =
        (2 * Real.exp c) * Real.exp (-t) := by
      calc
        _ = 2 * Real.exp ((c - 3 * t) + 2 * t) := by rw [Real.exp_add]; ring
        _ = _ := by rw [show c - 3 * t + 2 * t = c + -t by ring, Real.exp_add]; ring
    simp_rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, hprod]
    rw [← ofReal_integral_eq_lintegral_ofReal ((integrableOn_exp_neg_Ioi 0).const_mul _)
      (Eventually.of_forall fun t ↦ by positivity), integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]
  calc
    _ ≤ μ univ + (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (c - 3 * t)) *
        ENNReal.ofReal (2 * Real.exp (2 * t))) :=
      Nelson.LayerCake.lintegral_expSq_neg_le_of_tail μ V hV _ (realTail_of_integerTail μ V n₀ h)
    _ = _ := by rw [hI, measure_univ]

/-- Conditional uniform squared-weight bound for the actual periodic Gibbs energy. -/
theorem gibbsActualEnergy_weightSq_of_standard (k : ℕ) (hk : 2 ≤ k) (he : Even k)
    (a : Fin (k + 1) → ℝ) (ha : 0 < a (Fin.last k))
    (L mass : ℝ) (hL : 0 < L) (hm : 0 < mass)
    (B : ℝ) (hB : 0 ≤ B) (hStd : StandardGaussianPolynomialMoment k B) :
    ∃ K : ENNReal, K < ⊤ ∧ ∀ (N : ℕ) [NeZero N],
      let V := gibbsMaskedPolynomialEnergy N k (fun i ↦ a i.castSucc) (a (Fin.last k)) L mass 1
      let μ := finiteCovarianceGaussianMeasure (latticeCovarianceGJ 2 N (L / (N : ℝ)) mass
        (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm)
      (∫⁻ ω, ENNReal.ofReal (Real.exp (-V ω) ^ 2) ∂μ) ≤ K := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp
    (gibbsActualEnergy_exp_tail_of_standard k hk he a ha L mass hL hm B hB hStd 3)
  refine ⟨1 + ENNReal.ofReal (2 * Real.exp (3 * ((n₀ : ℝ) + 1))), by finiteness, ?_⟩
  intro N _ V μ
  exact weightSq_of_integerTail μ V (gibbsMaskedPolynomialEnergy_measurable ..) n₀
    (fun n hn ↦ hn₀ n hn N)

#print axioms gibbsActualEnergy_weightSq_of_standard
end Pphi2Clean.UpstreamLattice
