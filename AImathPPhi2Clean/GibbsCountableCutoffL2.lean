import AImathPPhi2Clean.GibbsCountableNoise
import AImathPPhi2Clean.GibbsFixedCutoffWickEnergy

noncomputable section
open MeasureTheory Filter
namespace Pphi2Clean.UpstreamLattice
open Pphi2Clean.Continuum Pphi2Clean.GaussianField UnitAddTorus

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

private def noisePartWeight (p : Fin 2 → ℤ) (b : Bool) : ℝ :=
  Real.sqrt (if p = 0 then if b then 0 else 1 else 1 / 2)

private theorem resolved_lattice_factor (N : ℕ) [NeZero N] (L mass : ℝ)
    (p : Fin 2 → ℤ) (b : Bool) :
    gibbsResolvedModeAmplitude 2 N L mass p b = noisePartWeight p b *
      Real.sqrt (L⁻¹ ^ 2 * (fixedVolumeMassSymbolReal 2 N L mass (integerLatticeMode 2 N p))⁻¹) := by
  unfold gibbsResolvedModeAmplitude noisePartWeight
  rw [Real.sqrt_mul (by split_ifs <;> norm_num)]

private theorem resolved_torus_factor (L mass : ℝ) (p : Fin 2 → ℤ) (b : Bool) :
    gibbsResolvedTorusAmplitude 2 L mass p b = noisePartWeight p b *
      Real.sqrt (L⁻¹ ^ 2 * (torusMassSymbol 2 L mass p)⁻¹) := by
  unfold gibbsResolvedTorusAmplitude noisePartWeight
  rw [Real.sqrt_mul (by split_ifs <;> norm_num)]

private abbrev Box (R : ℕ) := Fin 2 → Fin (2 * R + 1)

private def wave (p : Fin 2 → ℤ) (flip : Bool) (b : Bool) : ℂ :=
  if b then (if flip then -Complex.I else Complex.I) * (noisePartWeight p true : ℂ)
  else (noisePartWeight p false : ℂ)

def gibbsResolvedNoiseComplex (σ : Bool → ℝ) (p : Fin 2 → ℤ) (flip : Bool)
    (z : ℕ → ℝ) : ℂ :=
  let w : ℂ := ⟨σ false * z (gibbsResolvedNoiseIndex p false),
    σ true * z (gibbsResolvedNoiseIndex p true)⟩
  if flip then star w else w

private theorem resolvedComplex_eq (v : ℝ) (p : Fin 2 → ℤ) (flip : Bool) (z : ℕ → ℝ) :
    gibbsResolvedNoiseComplex (fun b => noisePartWeight p b * v) p flip z =
      (v : ℂ) * ∑ b : Bool, wave p flip b * (z (gibbsResolvedNoiseIndex p b) : ℂ) := by
  cases flip <;> apply Complex.ext <;>
    simp [gibbsResolvedNoiseComplex, wave, Complex.mul_re, Complex.mul_im] <;> ring

/-- Fixed-box `L²` convergence of the Wick energy formula on countable noise.
When the input is the representative and conjugation flag of each mode, the
amplitude uses that representative but the zero-mode constraint uses the
original signed frequency. The output integral includes physical area. -/
theorem gibbsResolvedCoarseEnergy_countable_L2 (k R : ℕ) (L mass : ℝ) (hm : 0 < mass)
    (p : Box R → Fin 2 → ℤ) (flip : Box R → Bool) (a : Fin k → ℝ) (lead : ℝ) :
    let μ := gaussianNoiseMeasure 1
    let q := torusIntegerFrequencyMode 2 R
    let Q := fun n : ℕ => (gibbsWickPotential k a lead
      (gibbsCoarsePointVariance 2 (n+1) R L mass)).map Complex.ofRealHom
    let QL := (gibbsWickPotential k a lead (((L : ℂ)⁻¹ ^ 2 *
      ∑ i : Box R, ((torusMassSymbol 2 L mass (q i) : ℂ))⁻¹).re)).map Complex.ofRealHom
    ∃ (F : ℕ → Lp ℂ 2 μ) (FL : Lp ℂ 2 μ),
      Tendsto F atTop (nhds FL) ∧
      (∀ n, ⇑(F n) =ᵐ[μ] fun z => (L : ℂ)^2 * gibbsZeroModePolynomial q k (Q n).coeff
        (fun i => gibbsResolvedNoiseComplex (gibbsResolvedModeAmplitude 2 (n+1) L mass (p i)) (p i) (flip i) z)) ∧
      (⇑FL =ᵐ[μ] fun z => (L : ℂ)^2 * ∫ x : UnitAddTorus (Fin 2),
        QL.eval (∑ i, gibbsResolvedNoiseComplex (gibbsResolvedTorusAmplitude 2 L mass (p i)) (p i) (flip i) z *
          mFourier (q i) x)) := by
  intro μ q Q QL
  let c := fun i => wave (p i) (flip i)
  let idx := fun i => gibbsResolvedNoiseIndex (p i)
  let Z := fun i (z : ℕ → ℝ) => ∑ b : Bool, c i b * (z (idx i b) : ℂ)
  let hZ : ∀ j ≤ k, ∀ u : Fin j → Box R, MemLp (fun z => ∏ i, Z (u i) z) 2 μ :=
    fun _ _ u => gibbsGaussianLinear_prod_memLp_two (c ∘ u) (idx ∘ u)
  let B := fun n : ℕ => fun i => (Real.sqrt (L⁻¹ ^ 2 *
    (fixedVolumeMassSymbolReal 2 (n+1) L mass (integerLatticeMode 2 (n+1) (p i)))⁻¹) : ℂ)
  let BL := fun i => (Real.sqrt (L⁻¹ ^ 2 * (torusMassSymbol 2 L mass (p i))⁻¹) : ℂ)
  have hB : Tendsto B atTop (nhds BL) := by
    apply tendsto_pi_nhds.mpr
    intro i
    exact (Complex.continuous_ofReal.tendsto _).comp (gibbsModeAmplitude_tendsto 2 L mass hm (p i))
  have hQ : Tendsto (fun n => (Q n).coeff) atTop (nhds QL.coeff) :=
    gibbsWickPotential_complex_coeff_tendsto k a lead _ _ (gibbsCoarsePointVariance_tendsto 2 R L mass hm)
  refine ⟨fun n => (L : ℂ)^2 • gibbsZeroModeLp q k Z hZ (Q n).coeff (B n),
    (L : ℂ)^2 • gibbsZeroModeLp q k Z hZ QL.coeff BL, ?_, ?_, ?_⟩
  · exact (((gibbsZeroModeLp_continuous q k Z hZ).tendsto _).comp (hQ.prodMk_nhds hB)).const_smul _
  · intro n
    filter_upwards [Lp.coeFn_smul ((L : ℂ)^2) (gibbsZeroModeLp q k Z hZ (Q n).coeff (B n)),
      gibbsZeroModeLp_ae_eq q k Z hZ (Q n).coeff (B n)] with z hz hz'
    simp only [hz, Pi.smul_apply, hz', smul_eq_mul]
    congr 1
    apply congrArg (gibbsZeroModePolynomial q k (Q n).coeff)
    funext i
    change B n i * Z i z = gibbsResolvedNoiseComplex
      (fun b => gibbsResolvedModeAmplitude 2 (n+1) L mass (p i) b) (p i) (flip i) z
    simp only [resolved_lattice_factor]
    exact (resolvedComplex_eq _ _ _ _).symm
  · have hd : QL.natDegree ≤ k := Polynomial.natDegree_map_le.trans
      (gibbsWickPotential_natDegree_le k a lead _)
    filter_upwards [Lp.coeFn_smul ((L : ℂ)^2) (gibbsZeroModeLp q k Z hZ QL.coeff BL),
      gibbsZeroModeLp_ae_eq q k Z hZ QL.coeff BL] with z hz hz'
    simp only [hz, Pi.smul_apply, hz', smul_eq_mul]
    congr 1
    let D := fun i => gibbsResolvedNoiseComplex (gibbsResolvedTorusAmplitude 2 L mass (p i))
      (p i) (flip i) z
    refine Eq.trans ?_ (gibbsTorus_integral_eval q D k QL hd).symm
    apply congrArg (gibbsZeroModePolynomial q k QL.coeff)
    funext i
    change BL i * Z i z = gibbsResolvedNoiseComplex
      (fun b => gibbsResolvedTorusAmplitude 2 L mass (p i) b) (p i) (flip i) z
    simp only [resolved_torus_factor]
    exact (resolvedComplex_eq _ _ _ _).symm

#print axioms gibbsResolvedCoarseEnergy_countable_L2
end Pphi2Clean.UpstreamLattice
