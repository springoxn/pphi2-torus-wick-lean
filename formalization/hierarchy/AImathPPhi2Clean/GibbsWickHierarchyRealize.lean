import AImathPPhi2Clean.GibbsWickHierarchyTilt
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

noncomputable section
open Filter MeasureTheory
open scoped Topology ENNReal

namespace Pphi2Clean

variable {S H : Type*} [MeasurableSpace S] {nu : Measure S}
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

local instance : MeasurableSpace (WickSequence H) := borel _
local instance : BorelSpace (WickSequence H) := ⟨rfl⟩

/-- Realize an arbitrary coordinate family by limits of its finite sections. -/
def wickSequenceRealize (x : S → ℕ → H) (z : S) : WickSequence H :=
  limUnder atTop (fun n : ℕ =>
    ∑ j ∈ Finset.range n, lp.single (E := fun _ : ℕ => H) 2 j (x z j))

theorem wickSequenceRealize_measurable {x : S → ℕ → H}
    (hx : ∀ j, StronglyMeasurable (fun z => x z j)) :
    Measurable (wickSequenceRealize x) := by
  apply StronglyMeasurable.measurable
  exact StronglyMeasurable.limUnder (fun n => Finset.stronglyMeasurable_fun_sum _ (fun j _ =>
    (lp.isometry_single (p := 2) (E := fun _ : ℕ => H) j).continuous.comp_stronglyMeasurable (hx j)))

theorem wickSequenceRealize_eq {x : S → ℕ → H} {z : S} {y : WickSequence H}
    (hy : ∀ j, y j = x z j) : wickSequenceRealize x z = y := by
  have h := (lp.hasSum_single (p := 2) (by norm_num) y).tendsto_sum_nat
  simpa only [wickSequenceRealize, hy] using h.limUnder_eq

theorem wickSequenceProject_ae_apply (j : ℕ) (U : Lp (WickSequence H) 2 nu) :
    wickSequenceProject j U =ᵐ[nu] fun z => U z j :=
  (lp.evalCLM ℝ (fun _ : ℕ => H) 2 j).coeFn_compLpL U

theorem wickSequenceRealize_ae_eq {x : S → ℕ → H} (U : Lp (WickSequence H) 2 nu)
    (hU : ∀ j, (fun z => U z j) =ᵐ[nu] fun z => x z j) :
    wickSequenceRealize x =ᵐ[nu] U :=
  (ae_all_iff.mpr hU).mono (fun _ hz => wickSequenceRealize_eq hz)

theorem wickSequenceProject_ae_weight (U : Lp (WickSequence H) 2 nu) (F : Lp H 2 nu)
    (j : ℕ) (c : ℝ) (h : wickSequenceProject j U = c • F) {f : S → H}
    (hf : F =ᵐ[nu] f) : (fun z => U z j) =ᵐ[nu] fun z => c • f z := by
  filter_upwards [wickSequenceProject_ae_apply j U, Lp.coeFn_smul c F, hf] with z hU hs hF
  rw [← hU, h, hs, Pi.smul_apply, hF]

#print axioms wickSequenceRealize_measurable
#print axioms wickSequenceRealize_ae_eq
#print axioms wickSequenceProject_ae_weight
end Pphi2Clean
