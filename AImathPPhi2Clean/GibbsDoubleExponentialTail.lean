import AImathPPhi2Clean.GibbsHalfDegreeMoments

set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace Pphi2Clean

/-- A coarse lower bound, a normalized moment estimate, and an exponentially
large moment order imply the quantitative double-exponential negative tail. -/
theorem negative_tail_double_exponential {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (V W : Ω → ℝ) (hE : Measurable (fun ω => V ω - W ω))
    (t u δ θ : ℝ) (ht : 0 < t) (hu : 0 ≤ u) (hδ : 0 ≤ δ) (p : ℕ)
    (hW : ∀ ω, -(t / 2) ≤ W ω)
    (hMom : (∫⁻ ω, ENNReal.ofReal ((|V ω - W ω| / (t / 2)) ^ p) ∂μ) ≤
      ENNReal.ofReal ((Real.exp (-δ * u / 2)) ^ p))
    (hp : Real.exp (θ * u) / 2 ≤ (p : ℝ)) :
    μ {ω | V ω ≤ -t} ≤
      ENNReal.ofReal (Real.exp (-(δ / 4) * u * Real.exp (θ * u))) := by
  have hsub : {ω | V ω ≤ -t} ⊆ {ω | V ω - W ω ≤ -(t / 2)} := by
    intro ω hω
    have hw := hW ω
    simp only [Set.mem_setOf_eq] at *
    linarith
  refine (measure_mono hsub).trans ((UpstreamLattice.gibbs_negative_error_markov
    μ (fun ω => V ω - W ω) hE (t / 2) (by linarith) p).trans (hMom.trans ?_))
  apply ENNReal.ofReal_le_ofReal
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left hp (mul_nonneg hδ hu)
  nlinarith

/-- The floored exponential schedule has the factor one-half used above. -/
theorem floor_exp_half_le (x : ℝ) (hx : 2 ≤ Real.exp x) :
    Real.exp x / 2 ≤ (⌊Real.exp x⌋₊ : ℝ) := by
  have h := Nat.lt_floor_add_one (Real.exp x)
  linarith

#print axioms negative_tail_double_exponential
#print axioms floor_exp_half_le
end Pphi2Clean
