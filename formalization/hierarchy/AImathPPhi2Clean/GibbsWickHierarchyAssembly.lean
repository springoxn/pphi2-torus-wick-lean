import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace Pphi2Clean

abbrev WickSequence (H : Type*) [NormedAddCommGroup H] := lp (fun _ : ℕ => H) 2

variable {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

def wickSequenceInsert (j : ℕ) : Lp H 2 μ →L[ℝ] Lp (WickSequence H) 2 μ :=
  (lp.singleContinuousLinearMap ℝ (fun _ : ℕ => H) 2 j).compLpL 2 μ

def wickSequenceProject (j : ℕ) : Lp (WickSequence H) 2 μ →L[ℝ] Lp H 2 μ :=
  (lp.evalCLM ℝ (fun _ : ℕ => H) 2 j).compLpL 2 μ

omit [CompleteSpace H] in theorem wickSequenceInsert_norm_le (j : ℕ) (x : Lp H 2 μ) :
    ‖wickSequenceInsert j x‖ ≤ ‖x‖ := by
  have h : ‖lp.singleContinuousLinearMap ℝ (fun _ : ℕ => H) 2 j‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    simp [lp.norm_single (by norm_num : (0 : ENNReal) < 2)]
  exact (ContinuousLinearMap.norm_compLp_le _ _).trans
    (by simpa using mul_le_mul_of_nonneg_right h (norm_nonneg x))

omit [CompleteSpace H] in theorem wickSequenceProject_insert (i j : ℕ) (x : Lp H 2 μ) :
    wickSequenceProject i (wickSequenceInsert j x) = if i = j then x else 0 := by
  apply Lp.ext
  filter_upwards [ContinuousLinearMap.coeFn_compLpL
    (lp.evalCLM ℝ (fun _ : ℕ => H) 2 i) (wickSequenceInsert j x),
    ContinuousLinearMap.coeFn_compLpL (lp.singleContinuousLinearMap ℝ (fun _ : ℕ => H) 2 j) x,
    Lp.coeFn_zero H 2 μ] with z hz hi h0
  change wickSequenceProject i (wickSequenceInsert j x) z = _ at hz
  change wickSequenceInsert j x z = _ at hi
  rw [hz, hi]
  change lp.single (E := fun _ : ℕ => H) 2 j (x z) i = _
  by_cases h : i = j
  · subst i; simp
  · rw [ite_eq_right h, lp.single_apply_ne _ _ _ h, h0]
    rfl

/-- Assemble weighted coordinates in the Hilbert sequence carrier in mean square. -/
theorem wickSequence_assembly {X : ℕ → ℕ → Lp H 2 μ} {Y : ℕ → Lp H 2 μ}
    {w b : ℕ → ℝ} (hb : Summable b)
    (hX : ∀ n j, ‖w j • X n j‖ ≤ b j) (hY : ∀ j, ‖w j • Y j‖ ≤ b j)
    (hlim : ∀ j, Tendsto (fun n => X n j) atTop (𝓝 (Y j))) :
    ∃ (U : ℕ → Lp (WickSequence H) 2 μ) (V : Lp (WickSequence H) 2 μ),
      Tendsto U atTop (𝓝 V) ∧
      (∀ n j, wickSequenceProject j (U n) = w j • X n j) ∧
      (∀ j, wickSequenceProject j V = w j • Y j) := by
  let f n j := wickSequenceInsert j (w j • X n j)
  let g j := wickSequenceInsert j (w j • Y j)
  have hf n j : ‖f n j‖ ≤ b j := (wickSequenceInsert_norm_le ..).trans (hX n j)
  have hg j : ‖g j‖ ≤ b j := (wickSequenceInsert_norm_le ..).trans (hY j)
  have sf n : Summable (f n) := (hb.of_nonneg_of_le (fun _ => norm_nonneg _) (hf n)).of_norm
  have sg : Summable g := (hb.of_nonneg_of_le (fun _ => norm_nonneg _) hg).of_norm
  refine ⟨fun n => ∑' j, f n j, ∑' j, g j, ?_, ?_, ?_⟩
  · exact tendsto_tsum_of_dominated_convergence hb
      (fun j => ((wickSequenceInsert j).continuous.tendsto _).comp (tendsto_const_nhds.smul (hlim j)))
      (Eventually.of_forall hf)
  · intro n j
    rw [ContinuousLinearMap.map_tsum _ (sf n), tsum_eq_single j]
    · simp [f, wickSequenceProject_insert]
    · intro i hi
      simp [f, wickSequenceProject_insert, Ne.symm hi]
  · intro j
    rw [ContinuousLinearMap.map_tsum _ sg, tsum_eq_single j]
    · simp [g, wickSequenceProject_insert]
    · intro i hi
      simp [g, wickSequenceProject_insert, Ne.symm hi]

#print axioms wickSequence_assembly

end Pphi2Clean
