import AImathPPhi2Clean.GibbsSharedModeOrientation

noncomputable section
open MeasureTheory ProbabilityTheory Filter
namespace Pphi2Clean.UpstreamLattice
open Pphi2Clean.Continuum Pphi2Clean.GaussianField

private abbrev Mode := Fin 2 → ℤ

/-- Coordinate reflections preserve the standard countable Gaussian law. -/
theorem gibbsNoiseReflect_preserving (s : ℕ → Bool) :
    MeasurePreserving (fun (z : ℕ → ℝ) n => if s n then -z n else z n)
      (gaussianNoiseMeasure 1) (gaussianNoiseMeasure 1) := by
  let F (n : ℕ) (x : ℝ) := if s n then -x else x
  have hF (n : ℕ) : Measurable (F n) := by
    cases h : s n <;> simp [F, h, measurable_neg, measurable_id']
  refine ⟨measurable_pi_lambda _ (fun n => (hF n).comp (measurable_pi_apply n)), ?_⟩
  change (gaussianNoiseMeasure 1).map (fun z n => F n (z n)) = _
  unfold gaussianNoiseMeasure
  rw [Measure.infinitePi_map_pi _ hF]
  congr 1
  funext n
  cases h : s n <;> simp [F, h, gaussianReal_map_neg]

private def flipped (N : ℕ) [NeZero N] (n : ℕ) : Bool := by
  classical
  exact decide (∃ p : Mode, 2 * gibbsResolvedNoiseIndex p true = n ∧
    gibbsResidueRep N (integerLatticeMode 2 N p) ≠ integerLatticeMode 2 N p)

private theorem flipped_even (N : ℕ) [NeZero N] (p : Mode) (b : Bool) :
    flipped N (2 * gibbsResolvedNoiseIndex p b) =
      (b && decide (gibbsResidueRep N (integerLatticeMode 2 N p) ≠ integerLatticeMode 2 N p)) := by
  classical
  have he (q : Mode) (h : 2 * gibbsResolvedNoiseIndex q true = 2 * gibbsResolvedNoiseIndex p b) :
      (q, true) = (p, b) := by
    apply gibbsResolvedNoiseIndex_injective
    change gibbsResolvedNoiseIndex q true = gibbsResolvedNoiseIndex p b
    omega
  cases b
  · simp only [flipped, Bool.false_and, decide_eq_false_iff_not]
    rintro ⟨q, h, _⟩
    have hb := congrArg (fun x : Mode × Bool => x.2) (he q h)
    contradiction
  · simp only [flipped, Bool.true_and]
    congr 1
    apply propext
    constructor
    · rintro ⟨q, h, hq⟩
      have hqp : q = p := congrArg Prod.fst (he q h)
      subst q
      exact hq
    · exact fun h => ⟨p, rfl, h⟩

private def reflect (N : ℕ) [NeZero N] (z : ℕ → ℝ) (n : ℕ) : ℝ :=
  if flipped N n then -z n else z n

/-- Full lattice sample oriented to agree with the integer-frequency convention. -/
def gibbsOrientedSiteSample (N R : ℕ) [NeZero N] (L mass : ℝ) :
    (ℕ → ℝ) → WeakDual ℝ (FinLatticeField 2 N) :=
  gibbsSharedSiteSample N R L mass ∘ reflect N

 theorem gibbsOrientedSiteSample_map (N R : ℕ) [NeZero N] (hN : 2 * R < N)
    (L mass : ℝ) (hL : 0 < L) (hm : 0 < mass) :
    (gaussianNoiseMeasure 1).map (gibbsOrientedSiteSample N R L mass) =
      finiteCovarianceGaussianMeasure (latticeCovarianceGJ 2 N (L / (N : ℝ)) mass
        (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm) := by
  have hρ : MeasurePreserving (reflect N) (gaussianNoiseMeasure 1) (gaussianNoiseMeasure 1) :=
    gibbsNoiseReflect_preserving (flipped N)
  unfold gibbsOrientedSiteSample
  have hsample : Measurable (gibbsSharedSiteSample N R L mass) := by
    apply (gibbsResidueToSite_measurable N).comp
    apply measurable_pi_lambda
    intro p
    let i : GibbsResidueBlocks N := ⟨gibbsResidueRep N p, gibbsResidueRep_idem N p⟩
    let idx := gibbsSharedResidueIndex N R
    let w (z : ℕ → ℝ) : ℂ :=
      (gibbsResidueAmplitude N L mass i.val false * z (idx (i, false)) : ℝ) +
        (gibbsResidueAmplitude N L mass i.val true * z (idx (i, true)) : ℝ) * Complex.I
    change Measurable (fun z => if gibbsResidueRep N p = p then w z else star (w z))
    have hw : Measurable w := by dsimp [w]; fun_prop
    clear_value w
    split_ifs
    · exact hw
    · exact continuous_star.measurable.comp hw
  rw [← Measure.map_map hsample hρ.measurable, hρ.map_eq,
    gibbsSharedSiteSample_map N R hN L mass hL hm]

/-- On the common noise, the oriented sampler agrees almost surely with
both real coordinates of the canonical resolved mode. -/
theorem gibbsOrientedSiteSample_canonicalMode_ae (N R : ℕ) [NeZero N] (hN : 2 * R < N)
    (L mass : ℝ) (hL : 0 < L) (hm : 0 < mass)
    (p : Mode) (hp : ∀ j, |p j| ≤ (R : ℤ)) (hc : gibbsNoiseRepresentative p = p) :
    ∀ᵐ z ∂gaussianNoiseMeasure 1,
      gibbsSiteMode 2 N (gibbsOrientedSiteSample N R L mass z) (integerLatticeMode 2 N p) =
        gibbsResolvedNoiseComplex (gibbsResolvedModeAmplitude 2 N L mass p) p false
          (fun n => z (2 * n)) := by
  have hρ : MeasurePreserving (reflect N) (gaussianNoiseMeasure 1) (gaussianNoiseMeasure 1) :=
    gibbsNoiseReflect_preserving (flipped N)
  filter_upwards [hρ.quasiMeasurePreserving.ae
    (gibbsSharedSiteSample_canonicalMode_ae N R hN L mass hL hm p hp hc)] with z hz
  change gibbsSiteMode 2 N (gibbsSharedSiteSample N R L mass (reflect N z)) _ = _
  rw [hz]
  by_cases h : gibbsResidueRep N (integerLatticeMode 2 N p) = integerLatticeMode 2 N p
  · simp [gibbsResolvedNoiseComplex, reflect, flipped_even, h]
  · apply Complex.ext <;> simp [gibbsResolvedNoiseComplex, reflect, flipped_even, h, mul_neg]

#print axioms gibbsOrientedSiteSample_map
#print axioms gibbsOrientedSiteSample_canonicalMode_ae
end Pphi2Clean.UpstreamLattice
