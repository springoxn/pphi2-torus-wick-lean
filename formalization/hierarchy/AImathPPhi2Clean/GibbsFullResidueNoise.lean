import AImathPPhi2Clean.GibbsCountableNoise

noncomputable section
open MeasureTheory ProbabilityTheory
namespace Pphi2Clean.UpstreamLattice
open Pphi2Clean.Continuum Pphi2Clean.GaussianField

private abbrev Residue (N : ℕ) := FinLatticeSites 2 N

/-- One representative of each conjugacy block, including singleton blocks. -/
def gibbsResidueRep (N : ℕ) [NeZero N] (p : Residue N) : Residue N :=
  let e := Fintype.equivFin (Residue N)
  if e p ≤ e (-p) then p else -p

 theorem gibbsResidueRep_neg (N : ℕ) [NeZero N] (p : Residue N) :
    gibbsResidueRep N (-p) = gibbsResidueRep N p := by
  unfold gibbsResidueRep
  simp only [neg_neg]
  split_ifs with h₁ h₂
  · exact (Fintype.equivFin (Residue N)).injective (le_antisymm h₁ h₂)
  · rfl
  · rfl
  · exact (h₁ (le_of_lt (lt_of_not_ge (by assumption)))).elim

 theorem gibbsResidueRep_eq_or (N : ℕ) [NeZero N] (p : Residue N) :
    gibbsResidueRep N p = p ∨ gibbsResidueRep N p = -p := by
  dsimp only [gibbsResidueRep]
  split_ifs <;> simp

 theorem gibbsResidueRep_idem (N : ℕ) [NeZero N] (p : Residue N) :
    gibbsResidueRep N (gibbsResidueRep N p) = gibbsResidueRep N p := by
  rcases gibbsResidueRep_eq_or N p with h | h
  · conv_lhs => rw [h]
  · conv_lhs => rw [h, gibbsResidueRep_neg]

abbrev GibbsResidueBlocks (N : ℕ) [NeZero N] := {p : Residue N // gibbsResidueRep N p = p}

private def block (N : ℕ) [NeZero N] (p : Residue N) : GibbsResidueBlocks N :=
  ⟨gibbsResidueRep N p, gibbsResidueRep_idem N p⟩

/-- Actual lattice amplitudes, with no imaginary variance at self-opposite residues. -/
def gibbsResidueAmplitude (N : ℕ) [NeZero N] (L mass : ℝ) (p : Residue N) (b : Bool) : ℝ :=
  Real.sqrt ((if p = -p then if b then 0 else 1 else (1 : ℝ) / 2) *
    (L⁻¹ ^ 2 * (fixedVolumeMassSymbolReal 2 N L mass p)⁻¹))

private def unpack (N : ℕ) [NeZero N] (y : GibbsResidueBlocks N × Bool → ℝ)
    (p : Residue N) : ℂ :=
  let w : ℂ := (y (block N p, false) : ℂ) + (y (block N p, true) : ℂ) * Complex.I
  if gibbsResidueRep N p = p then w else star w

private theorem unpack_measurable (N : ℕ) [NeZero N] : Measurable (unpack N) := by
  apply measurable_pi_lambda
  intro p
  unfold unpack
  split_ifs
  · fun_prop
  · exact continuous_star.measurable.comp (by fun_prop)

/-- Sampling every residue on countable noise, with the given injective block numbering. -/
def gibbsFullResidueSample (N : ℕ) [NeZero N] (L mass : ℝ)
    (idx : GibbsResidueBlocks N × Bool → ℕ) (z : ℕ → ℝ) : Residue N → ℂ :=
  unpack N (fun i => gibbsResidueAmplitude N L mass i.1.val i.2 * z (idx i))

/-- The entire actual lattice Fourier vector has the law of the conjugate-block
sampler, not just its restriction to an interior box. -/
theorem gibbsActualFullResidue_map (N : ℕ) [NeZero N] (L mass : ℝ) (hL : 0 < L)
    (hm : 0 < mass) (idx : GibbsResidueBlocks N × Bool → ℕ) (hi : Function.Injective idx) :
    (finiteCovarianceGaussianMeasure (latticeCovarianceGJ 2 N (L / (N : ℝ)) mass
      (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm)).map (gibbsSiteMode 2 N) =
      (gaussianNoiseMeasure 1).map (gibbsFullResidueSample N L mass idx) := by
  classical
  let μ := finiteCovarianceGaussianMeasure (latticeCovarianceGJ 2 N (L / (N : ℝ)) mass
    (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm)
  let e := (Fintype.equivFin (GibbsResidueBlocks N × Bool)).symm
  let p := fun j => (e j).1.val
  let b := fun j => (e j).2
  let A := fun (ω : WeakDual ℝ (FinLatticeField 2 N)) j =>
    if b j then (gibbsSiteMode 2 N ω (p j)).im else (gibbsSiteMode 2 N ω (p j)).re
  let σ := fun j => gibbsResidueAmplitude N L mass (p j) (b j)
  have hA : Measurable A := by
    apply measurable_pi_lambda
    intro j
    simp only [A, gibbsSiteMode_part_eq_probe]
    exact (measurable_pi_apply _).comp (comap_measurable _)
  have hp : Function.Injective (fun j => (p j, b j)) := by
    intro i j h
    exact e.injective (Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun x : Residue N × Bool => x.2) h))
  have hf i j (h : p i = -p j) : p i = p j := by
    calc
      p i = gibbsResidueRep N (p i) := (e i).1.property.symm
      _ = gibbsResidueRep N (p j) := by rw [h, gibbsResidueRep_neg]
      _ = p j := (e j).1.property
  have hσ j : σ j ^ 2 = (if p j = -p j then if b j then 0 else 1 else (1 : ℝ) / 2) *
      (L⁻¹ ^ 2 * (fixedVolumeMassSymbolReal 2 N L mass (p j))⁻¹) := by
    have hs := fixedVolumeMassSymbolReal_pos 2 N L mass hm (p j)
    apply Real.sq_sqrt
    split_ifs <;> positivity
  have hFin := gibbsActualSiteMode_commonNoise_firstMarginal L mass hL hm p b hp hf σ σ hσ
  let J := idx ∘ e
  let M := fun (y : Fin (Fintype.card (GibbsResidueBlocks N × Bool)) → ℝ) j => σ j * y j
  have hM : Measurable M := by dsimp [M]; fun_prop
  have hJ : Measurable (fun (z : ℕ → ℝ) j => z (J j)) :=
    measurable_pi_lambda _ fun j => measurable_pi_apply (J j)
  rw [gibbsFiniteCommonNoiseCoupling, Measure.map_map (by fun_prop) (by fun_prop)] at hFin
  change μ.map A = (Measure.pi (fun _ => gaussianReal 0 1)).map M at hFin
  have hmap : μ.map A = (gaussianNoiseMeasure 1).map (M ∘ fun z j => z (J j)) :=
    hFin.trans ((congrArg (Measure.map M) (gibbsCanonicalNoiseIndex_map J (hi.comp e.injective))).symm.trans
      (Measure.map_map hM hJ))
  let K := fun y => unpack N (y ∘ e.symm)
  have hK : Measurable K := (unpack_measurable N).comp
    (measurable_pi_lambda _ fun i => measurable_pi_apply (e.symm i))
  have h₁ : gibbsSiteMode 2 N = K ∘ A := by
    funext ω q
    simp only [Function.comp_apply, K, unpack, A, p, b, Equiv.apply_symm_apply]
    have hw (w : ℂ) : (w.re : ℂ) + (w.im : ℂ) * Complex.I = w := by
      apply Complex.ext <;> simp
    simp only [block, Bool.false_eq_true, if_false, if_true, hw]
    split_ifs with h
    · rw [h]
    · rcases gibbsResidueRep_eq_or N q with h' | h'
      · exact (h h').elim
      · rw [h', gibbsSiteMode_neg, star_star]
  have h₂ : K ∘ (M ∘ fun z j => z (J j)) = gibbsFullResidueSample N L mass idx := by
    funext z
    apply congrArg (unpack N)
    funext i
    simp [M, J, σ, p, b]
  rw [h₁, ← Measure.map_map hK hA, hmap, Measure.map_map hK (hM.comp hJ), h₂]

#print axioms gibbsActualFullResidue_map
end Pphi2Clean.UpstreamLattice
