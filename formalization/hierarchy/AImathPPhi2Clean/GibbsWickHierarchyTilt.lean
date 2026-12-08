import AImathPPhi2Clean.GibbsWickHierarchyAssembly
import AImathPPhi2Clean.GibbsEnergyTilt

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace Pphi2Clean

variable {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

/-- Coordinate zero represents Wick degree one. -/
def wickFactorialWeight (lam : ℝ) (j : ℕ) : ℝ := lam ^ (j + 1) / (j + 1).factorial

theorem wickSequence_factorial_assembly {X : ℕ → ℕ → Lp H 2 μ} {Y : ℕ → Lp H 2 μ}
    {lam C : ℝ} (hlam : 0 < lam) (hC : 0 ≤ C) (hLC : lam * C < 1)
    (hX : ∀ n j, ‖X n j‖ ≤ C ^ (j + 1) * (j + 1).factorial)
    (hlim : ∀ j, Tendsto (fun n => X n j) atTop (𝓝 (Y j))) :
    ∃ (U : ℕ → Lp (WickSequence H) 2 μ) (V : Lp (WickSequence H) 2 μ),
      Tendsto U atTop (𝓝 V) ∧
      (∀ n j, wickSequenceProject j (U n) = wickFactorialWeight lam j • X n j) ∧
      (∀ j, wickSequenceProject j V = wickFactorialWeight lam j • Y j) := by
  have hY j : ‖Y j‖ ≤ C ^ (j + 1) * (j + 1).factorial :=
    le_of_tendsto ((hlim j).norm) (Eventually.of_forall fun n => hX n j)
  have hw j : 0 ≤ wickFactorialWeight lam j := by
    unfold wickFactorialWeight
    positivity
  have hbound (x : Lp H 2 μ) (j : ℕ)
      (hx : ‖x‖ ≤ C ^ (j + 1) * (j + 1).factorial) :
      ‖wickFactorialWeight lam j • x‖ ≤ (lam * C) ^ (j + 1) := by
    rw [norm_smul, Real.norm_of_nonneg (hw j)]
    refine (mul_le_mul_of_nonneg_left hx (hw j)).trans_eq ?_
    have hn : (0 : ℝ) < (j + 1).factorial := by exact_mod_cast Nat.factorial_pos (j + 1)
    unfold wickFactorialWeight
    rw [mul_pow]
    field_simp
  have hsum : Summable (fun j : ℕ => (lam * C) ^ (j + 1)) :=
    (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (mul_nonneg hlam.le hC) hLC)
  exact wickSequence_assembly hsum (fun n j => hbound _ _ (hX n j))
    (fun j => hbound _ _ (hY j)) hlim

local instance : MeasurableSpace (WickSequence H) := borel _
local instance : BorelSpace (WickSequence H) := ⟨rfl⟩

/-- A common-space mean-square hierarchy limit passes to the normalized Gibbs laws. -/
theorem wickSequence_gibbsTilt_tendsto [IsProbabilityMeasure μ]
    {X : ℕ → Lp (WickSequence H) 2 μ} {Y : Lp (WickSequence H) 2 μ}
    {V : ℕ → Ω → ℝ} {U : Ω → ℝ}
    (hX : Tendsto X atTop (𝓝 Y)) (hV : ∀ n, Measurable (V n)) (hU : Measurable U)
    (hVU : TendstoInMeasure μ V atTop U)
    (hui : UniformIntegrable (fun n x ↦ Real.exp (-V n x)) 1 μ) :
    ∃ (hi : ∀ n, Integrable (fun x ↦ Real.exp (-V n x)) μ)
      (hj : Integrable (fun x ↦ Real.exp (-U x)) μ)
      (hz : ∀ n, 0 < ∫ x, Real.exp (-V n x) ∂μ)
      (hw : 0 < ∫ x, Real.exp (-U x) ∂μ),
    Tendsto (fun n ↦ gibbsTiltLaw μ (fun x ↦ Real.exp (-V n x)) (X n)
      (Lp.stronglyMeasurable (X n)).measurable (hi n) (fun _ ↦ (Real.exp_pos _).le) (hz n)) atTop
      (𝓝 (gibbsTiltLaw μ (fun x ↦ Real.exp (-U x)) Y
        (Lp.stronglyMeasurable Y).measurable hj (fun _ ↦ (Real.exp_pos _).le) hw)) :=
  gibbsEnergyTiltLaw_tendsto (fun n => (Lp.stronglyMeasurable (X n)).measurable)
    (Lp.stronglyMeasurable Y).measurable hV hU (tendstoInMeasure_of_tendsto_Lp hX) hVU hui

#print axioms wickSequence_factorial_assembly
#print axioms wickSequence_gibbsTilt_tendsto
end Pphi2Clean
