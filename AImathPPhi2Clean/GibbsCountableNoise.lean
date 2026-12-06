import AImathPPhi2Clean.GibbsResolvedJointEnergy
import AImathPPhi2Clean.InfiniteGaussianNoise
import Mathlib.Logic.Encodable.Pi

noncomputable section
open MeasureTheory ProbabilityTheory
namespace Pphi2Clean.UpstreamLattice
open Pphi2Clean.GaussianField

/-- Choose the same signed-frequency representative at every cutoff. -/
def gibbsNoiseRepresentative (p : Fin 2 → ℤ) : Fin 2 → ℤ :=
  if Encodable.encode p ≤ Encodable.encode (-p) then p else -p

theorem gibbsNoiseRepresentative_neg (p : Fin 2 → ℤ) :
    gibbsNoiseRepresentative (-p) = gibbsNoiseRepresentative p := by
  unfold gibbsNoiseRepresentative
  rw [neg_neg]
  split_ifs with h h' h' <;> try rfl
  · exact Encodable.encode_injective (Nat.le_antisymm h h')
  · omega

theorem gibbsNoiseRepresentative_eq_or (p : Fin 2 → ℤ) :
    gibbsNoiseRepresentative p = p ∨ gibbsNoiseRepresentative p = -p := by
  unfold gibbsNoiseRepresentative
  split_ifs <;> simp

theorem gibbsNoiseRepresentative_idem (p : Fin 2 → ℤ) :
    gibbsNoiseRepresentative (gibbsNoiseRepresentative p) = gibbsNoiseRepresentative p := by
  rcases gibbsNoiseRepresentative_eq_or p with h | h
  · exact congrArg gibbsNoiseRepresentative h
  · rw [h, gibbsNoiseRepresentative_neg, h]

/-- Real and imaginary parts of canonical modes get distinct noise coordinates. -/
def gibbsResolvedNoiseIndex (p : Fin 2 → ℤ) (b : Bool) : ℕ :=
  Encodable.encode (p, b)

theorem gibbsResolvedNoiseIndex_injective :
    Function.Injective (fun t : (Fin 2 → ℤ) × Bool => gibbsResolvedNoiseIndex t.1 t.2) :=
  Encodable.encode_injective

open Pphi2Clean.Continuum in
/-- The finite resolved coordinates are the image of the signed box under
the global representative map, with both real and imaginary labels. -/
def gibbsCanonicalBoxParts (R : ℕ) : Finset ((Fin 2 → ℤ) × Bool) :=
  (Finset.univ.image (fun q : Fin 2 → Fin (2 * R + 1) =>
    gibbsNoiseRepresentative (torusIntegerFrequencyMode 2 R q))).product Finset.univ

open Pphi2Clean.Continuum in
theorem gibbsCanonicalBoxParts_spec (R : ℕ) :
    ∃ m, ∃ (p : Fin m → Fin 2 → ℤ) (b : Fin m → Bool),
      (∀ j l, |p j l| ≤ (R : ℤ)) ∧
      Function.Injective (fun j => (p j, b j)) ∧
      (∀ i j, p i = -p j → p i = p j) ∧
      ∃ (re im : (Fin 2 → Fin (2 * R + 1)) → Fin m)
        (s : (Fin 2 → Fin (2 * R + 1)) → Bool),
        (∀ q, b (re q) = false) ∧ (∀ q, b (im q) = true) ∧
        (∀ q, p (im q) = p (re q)) ∧
        (∀ q, torusIntegerFrequencyMode 2 R q = if s q then -p (re q) else p (re q)) := by
  classical
  let S := gibbsCanonicalBoxParts R
  let e := Fintype.equivFin {t // t ∈ S}
  let p := fun j => (e.symm j).val.1
  let b := fun j => (e.symm j).val.2
  have hmem (j : Fin (Fintype.card {t // t ∈ S})) :
      ∃ q : Fin 2 → Fin (2 * R + 1),
        gibbsNoiseRepresentative (torusIntegerFrequencyMode 2 R q) = p j := by
    exact Finset.mem_image.mp (Finset.mem_product.mp (e.symm j).property).1 |>.imp
      (fun _ h => h.2)
  have hfix (j : Fin (Fintype.card {t // t ∈ S})) : gibbsNoiseRepresentative (p j) = p j := by
    obtain ⟨q, h⟩ := hmem j
    rw [← h, gibbsNoiseRepresentative_idem]
  refine ⟨_, p, b, ?_, ?_, ?_, ?_⟩
  · intro j l
    obtain ⟨q, h⟩ := hmem j
    rw [← h]
    have hq : |torusIntegerFrequencyMode 2 R q l| ≤ (R : ℤ) := by
      change |((q l).val : ℤ) - (R : ℤ)| ≤ (R : ℤ)
      have := (q l).isLt
      rw [abs_le]
      constructor <;> omega
    rcases gibbsNoiseRepresentative_eq_or (torusIntegerFrequencyMode 2 R q) with h' | h' <;>
      simpa only [h', Pi.neg_apply, abs_neg]
  · intro i j h
    exact e.symm.injective (Subtype.ext h)
  · intro i j h
    rw [← hfix i, h, gibbsNoiseRepresentative_neg, hfix]
  · let part (q : Fin 2 → Fin (2 * R + 1)) (c : Bool) : {t // t ∈ S} :=
      ⟨(gibbsNoiseRepresentative (torusIntegerFrequencyMode 2 R q), c),
        Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩,
          Finset.mem_univ _⟩⟩
    let s (q : Fin 2 → Fin (2 * R + 1)) := decide
      (gibbsNoiseRepresentative (torusIntegerFrequencyMode 2 R q) ≠ torusIntegerFrequencyMode 2 R q)
    refine ⟨fun q => e (part q false), fun q => e (part q true), s, ?_, ?_, ?_, ?_⟩
    · intro q; simp [b, part]
    · intro q; simp [b, part]
    · intro q; simp [p, part]
    · intro q
      simp only [p, Equiv.symm_apply_apply, part, s, decide_eq_true_eq]
      split_ifs with h
      · rcases gibbsNoiseRepresentative_eq_or (torusIntegerFrequencyMode 2 R q) with h' | h'
        · exact (h h').elim
        · rw [h', neg_neg]
      · exact (not_not.mp h).symm

theorem gibbsCanonicalNoiseIndex_map {ι : Type*} [Fintype ι]
    (idx : ι → ℕ) (hi : Function.Injective idx) :
    (gaussianNoiseMeasure 1).map (fun (z : ℕ → ℝ) i => z (idx i)) =
      Measure.pi (fun _ : ι => gaussianReal 0 1) := by
  have h := (gaussianNoiseMeasure_coordinate_independent 1).precomp hi
  rw [h.map_fun_eq_pi_map (fun i => (measurable_pi_apply (idx i)).aemeasurable)]
  congr 1
  funext i
  exact gaussianNoiseMeasure_coordinate_map 1 (idx i)

/-- Replace the finite noise in a joint pushforward by restrictions of one
countable product without changing its law. -/
theorem gibbsCountableNoise_joint_map {ι α β : Type*} [Fintype ι]
    [MeasurableSpace α] [MeasurableSpace β]
    (idx : ι → ℕ) (hi : Function.Injective idx)
    (F : (ι → ℝ) → α) (G : (ι → ℝ) → β)
    (hF : Measurable F) (hG : Measurable G) :
    (Measure.pi (fun _ : ι => gaussianReal 0 1)).map (fun x => (F x, G x)) =
      (gaussianNoiseMeasure 1).map (fun z =>
        (F (fun i => z (idx i)), G (fun i => z (idx i)))) := by
  rw [← gibbsCanonicalNoiseIndex_map idx hi,
    Measure.map_map (hF.prodMk hG) (measurable_pi_lambda _ fun i => measurable_pi_apply (idx i))]
  rfl

#print axioms gibbsNoiseRepresentative_neg
#print axioms gibbsNoiseRepresentative_idem
#print axioms gibbsResolvedNoiseIndex_injective
#print axioms gibbsCanonicalBoxParts_spec
#print axioms gibbsCanonicalNoiseIndex_map
#print axioms gibbsCountableNoise_joint_map

open Pphi2Clean.Continuum in
/-- Exact lattice block and coarse energy law on the common countable source. -/
theorem gibbsActualCoarseEnergy_countableNoise_joint_map {N m k R : ℕ} [NeZero N]
    (L mass : ℝ) (hL : 0 < L) (hm : 0 < mass) (hbox : 4 * R < N)
    (hdegree : k * R < N) (a : Fin k → ℝ) (lead : ℝ)
    (p : Fin m → Fin 2 → ℤ) (b : Fin m → Bool)
    (hp : ∀ j l, |p j l| ≤ (R : ℤ))
    (hinj : Function.Injective (fun j => (p j, b j)))
    (hrep : ∀ i j, p i = -p j → p i = p j)
    (re im : (Fin 2 → Fin (2 * R + 1)) → Fin m)
    (s : (Fin 2 → Fin (2 * R + 1)) → Bool)
    (hre : ∀ q, b (re q) = false) (him : ∀ q, b (im q) = true)
    (hparts : ∀ q, p (im q) = p (re q))
    (hr : ∀ q, torusIntegerFrequencyMode 2 R q = if s q then -p (re q) else p (re q)) :
    let Q := (gibbsWickPotential k a lead (gibbsCoarsePointVariance 2 N R L mass)).map
      Complex.ofRealHom
    let A := fun (ω : WeakDual ℝ (FinLatticeField 2 N)) j =>
      if b j then (gibbsSiteMode 2 N ω (integerLatticeMode 2 N (p j))).im
      else (gibbsSiteMode 2 N ω (integerLatticeMode 2 N (p j))).re
    let G := fun (z : Fin m → ℝ) => (L : ℂ)^2 *
      gibbsZeroModePolynomial (torusIntegerFrequencyMode 2 R) k Q.coeff (fun q =>
        let w : ℂ := ⟨z (re q), z (im q)⟩
        if s q then star w else w)
    let E := fun ω => (gibbsMaskedPolynomialEnergy N k a lead L mass (gibbsCoarseMask 2 N R) ω : ℂ)
    let μ := finiteCovarianceGaussianMeasure (latticeCovarianceGJ 2 N (L / (N : ℝ)) mass
      (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm)
    let σ := fun j => gibbsResolvedModeAmplitude 2 N L mass (p j) (b j)
    μ.map (fun ω => (A ω, E ω)) = (gaussianNoiseMeasure 1).map (fun z =>
      let y := fun j => σ j * z (gibbsResolvedNoiseIndex (p j) (b j))
      (y, G y)) := by
  intro Q A G E μ σ
  classical
  have hG : Measurable G := by
    apply Continuous.measurable
    let W := fun (z : Fin m → ℝ) q =>
      let w : ℂ := ⟨z (re q), z (im q)⟩
      if s q then star w else w
    have hW : Continuous W := by
      apply continuous_pi
      intro q
      dsimp only [W]
      have hw : Continuous (fun z : Fin m → ℝ => (⟨z (re q), z (im q)⟩ : ℂ)) := by
        have he (z : Fin m → ℝ) : (⟨z (re q), z (im q)⟩ : ℂ) =
            (z (re q) : ℂ) + (z (im q) : ℂ) * Complex.I := by
          apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
        simp_rw [he]
        fun_prop
      split_ifs <;> fun_prop
    exact continuous_const.mul ((gibbsZeroModePolynomial_continuous
      (torusIntegerFrequencyMode 2 R) k).comp (continuous_const.prodMk hW))
  let F := fun (z : Fin m → ℝ) j => σ j * z j
  have hF : Measurable F := by fun_prop
  exact (gibbsResolvedSiteMode_coarseEnergy_joint_map L mass hL hm hbox hdegree
    a lead p b hp hinj hrep re im s hre him hparts hr).trans
      (gibbsCountableNoise_joint_map _ (gibbsResolvedNoiseIndex_injective.comp hinj)
        F (G ∘ F) hF (hG.comp hF))

#print axioms gibbsActualCoarseEnergy_countableNoise_joint_map
end Pphi2Clean.UpstreamLattice
