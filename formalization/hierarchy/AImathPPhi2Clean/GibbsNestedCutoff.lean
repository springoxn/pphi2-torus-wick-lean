import AImathPPhi2Clean.GibbsCountableCutoffL2
import AImathPPhi2Clean.GibbsCoarseEnergyComparison

noncomputable section
open MeasureTheory
namespace Pphi2Clean.UpstreamLattice
open Pphi2Clean.Continuum Pphi2Clean.GaussianField

private abbrev FreqBox (R : ℕ) := Fin 2 → Fin (2 * R + 1)

private def intoBox {r t : ℕ} (h : r ≤ t) (q : FreqBox r) : FreqBox t :=
  fun l => ⟨(q l).val + (t-r), by have := (q l).isLt; omega⟩

private theorem intoBox_mode {r t : ℕ} (h : r ≤ t) (q : FreqBox r) :
    torusIntegerFrequencyMode 2 t (intoBox h q) = torusIntegerFrequencyMode 2 r q := by
  funext l
  change ((q l).val + (t-r) : ℕ) - (t : ℤ) = ((q l).val : ℤ) - (r : ℤ)
  omega

private theorem canonicalParts (R : ℕ) :
    ∃ m, ∃ (p : Fin m → Fin 2 → ℤ) (b : Fin m → Bool),
      (∀ j l, |p j l| ≤ (R : ℤ)) ∧
      Function.Injective (fun j => (p j, b j)) ∧
      (∀ i j, p i = -p j → p i = p j) ∧
      ∃ re im : FreqBox R → Fin m,
        (∀ i, b (re i) = false) ∧ (∀ i, b (im i) = true) ∧
        (∀ i, p (im i) = p (re i)) ∧
        (∀ i, p (re i) = gibbsNoiseRepresentative (torusIntegerFrequencyMode 2 R i)) := by
  classical
  let S := gibbsCanonicalBoxParts R
  let e := Fintype.equivFin {t // t ∈ S}
  let p := fun j => (e.symm j).val.1
  let b := fun j => (e.symm j).val.2
  have hmem (j : Fin (Fintype.card {t // t ∈ S})) :
      ∃ q : FreqBox R, gibbsNoiseRepresentative (torusIntegerFrequencyMode 2 R q) = p j :=
    Finset.mem_image.mp (Finset.mem_product.mp (e.symm j).property).1 |>.imp (fun _ h => h.2)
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
  · let part (q : FreqBox R) (c : Bool) : {t // t ∈ S} :=
      ⟨(gibbsNoiseRepresentative (torusIntegerFrequencyMode 2 R q), c),
        Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩,
          Finset.mem_univ _⟩⟩
    refine ⟨fun q => e (part q false), fun q => e (part q true), ?_, ?_, ?_, ?_⟩ <;>
      intro q <;> simp [p, b, part]

/-- The sharp coarse energy formula on the globally numbered noise coordinates. -/
def gibbsCanonicalCoarseEnergy (N k R : ℕ) [NeZero N]
    (a : Fin k → ℝ) (lead L mass : ℝ) (z : ℕ → ℝ) : ℂ :=
  let q := torusIntegerFrequencyMode 2 R
  let Q := (gibbsWickPotential k a lead (gibbsCoarsePointVariance 2 N R L mass)).map Complex.ofRealHom
  (L : ℂ)^2 * gibbsZeroModePolynomial q k Q.coeff (fun i =>
    let p := gibbsNoiseRepresentative (q i)
    gibbsResolvedNoiseComplex (gibbsResolvedModeAmplitude 2 N L mass p) p (decide (p ≠ q i)) z)

/-- Two resolved cutoffs are realized jointly, not merely marginally, by
restrictions of the same countable product. -/
theorem gibbsCanonicalCoarseEnergy_pair_map (N k R S : ℕ) [NeZero N]
    (a : Fin k → ℝ) (lead L mass : ℝ) (hL : 0 < L) (hm : 0 < mass)
    (hb : 4 * max R S < N) (hd : k * max R S < N) :
    let μ := finiteCovarianceGaussianMeasure (latticeCovarianceGJ 2 N (L / (N : ℝ)) mass
      (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm)
    let E := fun r ω => (gibbsMaskedPolynomialEnergy N k a lead L mass (gibbsCoarseMask 2 N r) ω : ℂ)
    μ.map (fun ω => (E R ω, E S ω)) = (gaussianNoiseMeasure 1).map
      (fun z => (gibbsCanonicalCoarseEnergy N k R a lead L mass z,
        gibbsCanonicalCoarseEnergy N k S a lead L mass z)) := by
  intro μ E
  classical
  let t := max R S
  obtain ⟨m, p, b, hp, hi, hn, re, im, hre, him, hparts, hcanonical⟩ := canonicalParts t
  let s (i : FreqBox t) : Bool := decide (p (re i) ≠ torusIntegerFrequencyMode 2 t i)
  have hs (i : FreqBox t) : torusIntegerFrequencyMode 2 t i = if s i then -p (re i) else p (re i) := by
    simp only [s, hcanonical, decide_eq_true_eq]
    split_ifs with h
    · rcases gibbsNoiseRepresentative_eq_or (torusIntegerFrequencyMode 2 t i) with h' | h'
      · exact (h h').elim
      · rw [h', neg_neg]
    · exact (not_not.mp h).symm
  let A := fun (ω : WeakDual ℝ (FinLatticeField 2 N)) j =>
    if b j then (gibbsSiteMode 2 N ω (integerLatticeMode 2 N (p j))).im
    else (gibbsSiteMode 2 N ω (integerLatticeMode 2 N (p j))).re
  let Y := fun (z : ℕ → ℝ) j => gibbsResolvedModeAmplitude 2 N L mass (p j) (b j) *
    z (gibbsResolvedNoiseIndex (p j) (b j))
  have hA : Measurable A := by
    apply measurable_pi_lambda
    intro j
    simp only [A, gibbsSiteMode_part_eq_probe]
    exact (measurable_pi_apply _).comp (comap_measurable _)
  have hY : Measurable Y := by dsimp [Y]; fun_prop
  have hmarg : μ.map A = (gaussianNoiseMeasure 1).map Y := by
    -- The first marginal of the countable construction also follows directly
    -- from the finite block law; no measurability of its energy is required.
    let σ := fun j => gibbsResolvedModeAmplitude 2 N L mass (p j) (b j)
    have hFin := gibbsResolvedSiteMode_commonNoise_firstMarginal (by dsimp [t]; omega : 2*t < N)
      L mass hL hm p b hp hi hn σ
    let J := fun j => gibbsResolvedNoiseIndex (p j) (b j)
    let M := fun (z : Fin m → ℝ) j => σ j * z j
    have hM : Measurable M := by dsimp [M]; fun_prop
    have hJ : Measurable (fun (z : ℕ → ℝ) j => z (J j)) :=
      measurable_pi_lambda _ fun j => measurable_pi_apply (J j)
    rw [gibbsFiniteCommonNoiseCoupling, Measure.map_map (by fun_prop) (by fun_prop)] at hFin
    change μ.map A = (Measure.pi (fun _ : Fin m => ProbabilityTheory.gaussianReal 0 1)).map M at hFin
    have hj : Function.Injective J := by
      intro i j hij
      change gibbsResolvedNoiseIndex (p i) (b i) = gibbsResolvedNoiseIndex (p j) (b j) at hij
      exact hi (gibbsResolvedNoiseIndex_injective (a₁ := (p i, b i)) (a₂ := (p j, b j)) hij)
    have hpi := gibbsCanonicalNoiseIndex_map J hj
    have hc := congrArg (Measure.map M) hpi
    exact hFin.trans (hc.symm.trans (Measure.map_map hM hJ))
  let G (r : ℕ) (hrt : r ≤ t) (y : Fin m → ℝ) :=
    let Q := (gibbsWickPotential k a lead (gibbsCoarsePointVariance 2 N r L mass)).map Complex.ofRealHom
    (L : ℂ)^2 * gibbsZeroModePolynomial (torusIntegerFrequencyMode 2 r) k Q.coeff (fun i =>
      let j := intoBox hrt i
      let w : ℂ := ⟨y (re j), y (im j)⟩
      if s j then star w else w)
  have hG (r : ℕ) (hrt : r ≤ t) : Measurable (G r hrt) := by
    apply Continuous.measurable
    let W (y : Fin m → ℝ) (i : FreqBox r) :=
      let j := intoBox hrt i
      let w : ℂ := (y (re j) : ℂ) + (y (im j) : ℂ) * Complex.I
      if s j then star w else w
    have hW : Continuous W := by
      apply continuous_pi
      intro i
      dsimp only [W]
      split_ifs <;> fun_prop
    convert continuous_const.mul ((gibbsZeroModePolynomial_continuous
      (torusIntegerFrequencyMode 2 r) k).comp (continuous_const.prodMk hW)) using 1
    funext y
    apply congrArg (fun w => (L : ℂ)^2 * gibbsZeroModePolynomial (torusIntegerFrequencyMode 2 r) k _ w)
    funext i
    have he : (⟨y (re (intoBox hrt i)), y (im (intoBox hrt i))⟩ : ℂ) =
        (y (re (intoBox hrt i)) : ℂ) + (y (im (intoBox hrt i)) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
    simp only [W, he]
  have hsite (r : ℕ) (hrt : r ≤ t) (ω : WeakDual ℝ (FinLatticeField 2 N)) : E r ω = G r hrt (A ω) := by
    dsimp only [E, G]
    rw [gibbsCoarsePolynomialEnergy_eq_boxZeroMode N k r L mass hL.ne'
      (lt_of_le_of_lt (Nat.mul_le_mul_left _ hrt) hb) (lt_of_le_of_lt (Nat.mul_le_mul_left _ hrt) hd)]
    congr 2
    funext i
    let j := intoBox hrt i
    rw [← intoBox_mode hrt i, hs j]
    have hw : (⟨A ω (re j), A ω (im j)⟩ : ℂ) =
        gibbsSiteMode 2 N ω (integerLatticeMode 2 N (p (re j))) := by
      apply Complex.ext <;> simp [A, hre, him, hparts]
    change _ = if s j then star (⟨A ω (re j), A ω (im j)⟩ : ℂ) else _
    rw [hw]
    cases s j <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    rw [show integerLatticeMode 2 N (-p (re j)) = -integerLatticeMode 2 N (p (re j)) from
      funext fun l => Int.cast_neg (p (re j) l), gibbsSiteMode_neg]
  have hnoise (r : ℕ) (hrt : r ≤ t) (z : ℕ → ℝ) :
      G r hrt (Y z) = gibbsCanonicalCoarseEnergy N k r a lead L mass z := by
    dsimp only [G, gibbsCanonicalCoarseEnergy]
    congr 2
    funext i
    let j := intoBox hrt i
    have hpj : p (re j) = gibbsNoiseRepresentative (torusIntegerFrequencyMode 2 r i) :=
      (hcanonical j).trans (congrArg gibbsNoiseRepresentative (intoBox_mode hrt i))
    have hsj : s j = decide (gibbsNoiseRepresentative (torusIntegerFrequencyMode 2 r i) ≠
        torusIntegerFrequencyMode 2 r i) := by
      dsimp only [s]
      rw [hpj, show torusIntegerFrequencyMode 2 t j = _ from intoBox_mode hrt i]
    change (if s j then star (⟨Y z (re j), Y z (im j)⟩ : ℂ) else _) = _
    simp only [Y, gibbsResolvedNoiseComplex, hre, him, hparts, hpj, hsj]
    rw [show p (re (intoBox hrt i)) = _ from hpj]
  let K := fun y => (G R (le_max_left R S) y, G S (le_max_right R S) y)
  have hK : Measurable K := (hG ..).prodMk (hG ..)
  rw [show (fun ω => (E R ω, E S ω)) = K ∘ A from funext fun ω =>
    Prod.ext (hsite R _ ω) (hsite S _ ω)]
  rw [← Measure.map_map hK hA, hmarg, Measure.map_map hK hY]
  exact congrArg (fun f => (gaussianNoiseMeasure 1).map f)
    (funext fun z => Prod.ext (hnoise R _ z) (hnoise S _ z))

#print axioms gibbsCanonicalCoarseEnergy_pair_map

/-- The actual two-cutoff rate holds for the canonical common-noise energies. -/
theorem gibbsCanonicalCoarseEnergy_pair_uniform_rate (k : ℕ) (hk : 2 ≤ k)
    (a : Fin (k + 1) → ℝ) (L mass : ℝ) (hL : 0 < L) (hm : 0 < mass) :
    ∃ D : ℝ, 0 < D ∧ ∀ (N : ℕ) [NeZero N] (R S : ℕ),
      4 * max R S < N → k * max R S < N →
      let W := fun r => gibbsCanonicalCoarseEnergy N k r (fun i => a i.castSucc)
        (a (Fin.last k)) L mass
      (∫ z, ((W R z).re - (W S z).re)^2 ∂gaussianNoiseMeasure 1) ≤
        D * (((R : ℝ) + 1)^(-(2 : ℝ) / k) + ((S : ℝ) + 1)^(-(2 : ℝ) / k)) := by
  obtain ⟨D, hD, h⟩ := gibbsActualCoarseEnergy_pair_uniform_rate k hk a L mass hL hm
  refine ⟨D, hD, ?_⟩
  intro N _ R S hb hd W
  let μ := finiteCovarianceGaussianMeasure (latticeCovarianceGJ 2 N (L / (N : ℝ)) mass
    (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm)
  let V := fun r => gibbsMaskedPolynomialEnergy N k (fun i => a i.castSucc) (a (Fin.last k))
    L mass (gibbsCoarseMask 2 N r)
  let U := fun ω => ((V R ω : ℂ), (V S ω : ℂ))
  let Z := fun z => (W R z, W S z)
  let f := fun x : ℂ × ℂ => (x.1.re - x.2.re)^2
  have hU : Measurable U :=
    (Complex.continuous_ofReal.measurable.comp (gibbsMaskedPolynomialEnergy_measurable ..)).prodMk
      (Complex.continuous_ofReal.measurable.comp (gibbsMaskedPolynomialEnergy_measurable ..))
  have hZ : Measurable Z := by
    have hW (r : ℕ) : Continuous (W r) := by
      let q := torusIntegerFrequencyMode 2 r
      let Q := (gibbsWickPotential k (fun i => a i.castSucc) (a (Fin.last k))
        (gibbsCoarsePointVariance 2 N r L mass)).map Complex.ofRealHom
      let B := fun (z : ℕ → ℝ) i =>
        let p := gibbsNoiseRepresentative (q i)
        gibbsResolvedNoiseComplex (gibbsResolvedModeAmplitude 2 N L mass p) p (decide (p ≠ q i)) z
      have hB : Continuous B := by
        apply continuous_pi
        intro i
        dsimp only [B, gibbsResolvedNoiseComplex]
        generalize gibbsNoiseRepresentative (q i) = p
        let x := fun (z : ℕ → ℝ) b => gibbsResolvedModeAmplitude 2 N L mass p b * z (gibbsResolvedNoiseIndex p b)
        have he (z) : (⟨x z false, x z true⟩ : ℂ) = (x z false : ℂ) + (x z true : ℂ) * Complex.I := by
          apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
        change Continuous (fun z => if decide (p ≠ q i) then star (⟨x z false, x z true⟩ : ℂ) else _)
        let w := fun z => (x z false : ℂ) + (x z true : ℂ) * Complex.I
        have hw : Continuous w := by dsimp [w, x]; fun_prop
        have hEq : (fun z => (⟨x z false, x z true⟩ : ℂ)) = w := funext he
        split_ifs
        · change Continuous (star ∘ fun z => (⟨x z false, x z true⟩ : ℂ))
          rw [hEq]
          exact continuous_star.comp hw
        · rw [hEq]
          exact hw
      exact continuous_const.mul ((gibbsZeroModePolynomial_continuous q k).comp
        ((continuous_const (y := Q.coeff)).prodMk hB))
    exact (hW R).measurable.prodMk (hW S).measurable
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hmapped : μ.map U = (gaussianNoiseMeasure 1).map Z :=
    gibbsCanonicalCoarseEnergy_pair_map N k R S _ _ L mass hL hm hb hd
  have hEq : (∫ z, f (Z z) ∂gaussianNoiseMeasure 1) = ∫ ω, f (U ω) ∂μ := by
    rw [← integral_map hZ.aemeasurable hf.aestronglyMeasurable, ← hmapped,
      integral_map hU.aemeasurable hf.aestronglyMeasurable]
  change (∫ z, f (Z z) ∂gaussianNoiseMeasure 1) ≤ _
  rw [hEq]
  simpa only [f, U, Complex.ofReal_re] using h N R S

#print axioms gibbsCanonicalCoarseEnergy_pair_uniform_rate
end Pphi2Clean.UpstreamLattice
