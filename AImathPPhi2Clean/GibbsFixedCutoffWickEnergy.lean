import AImathPPhi2Clean.GibbsWickCoefficients
import AImathPPhi2Clean.InfiniteGaussianNoise
import AImathPPhi2Clean.GibbsFixedCutoffAmplitude
import AImathPPhi2Clean.GibbsFixedCutoffTorus
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

noncomputable section
open MeasureTheory Filter Polynomial
namespace Pphi2Clean.UpstreamLattice

/-- At fixed polynomial degree and fixed Fourier support, convergence of the
Wick variance and amplitudes gives convergence of the normalized lattice
energy in `L²` on the common-noise probability space. This is a fixed-cutoff
statement; it does not assert convergence of Gibbs measures or uniformity as
the cutoff grows. -/
theorem gibbsWickFixedCutoff_average_L2 {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ}
    (p : ι → Fin d → ℤ) (k R : ℕ)
    (hp : ∀ i l, |p i l| ≤ (R : ℤ))
    (Z : ι → Ω → ℂ)
    (hZ : ∀ j ≤ k, ∀ u : Fin j → ι,
      MemLp (fun ω ↦ ∏ i, Z (u i) ω) 2 μ)
    (a : Fin k → ℝ) (lead : ℝ)
    (variance : ℕ → ℝ) (varianceLim : ℝ)
    (hvariance : Tendsto variance atTop (nhds varianceLim))
    (amplitude : ℕ → ι → ℂ) (amplitudeLim : ι → ℂ)
    (hamplitude : Tendsto amplitude atTop (nhds amplitudeLim)) :
    let Q : ℕ → Polynomial ℂ := fun n ↦
      (gibbsWickPotential k a lead (variance n)).map Complex.ofRealHom
    let QLim : Polynomial ℂ :=
      (gibbsWickPotential k a lead varianceLim).map Complex.ofRealHom
    let F : ℕ → Lp ℂ 2 μ := fun n ↦
      gibbsZeroModeLp p k Z hZ (Q n).coeff (amplitude n)
    Tendsto F atTop
        (nhds (gibbsZeroModeLp p k Z hZ QLim.coeff amplitudeLim)) ∧
      ∀ (n : ℕ) [NeZero n], k * R < n → ⇑(F n) =ᵐ[μ]
        fun ω ↦ ((n : ℂ) ^ d)⁻¹ * ∑ x : FinLatticeSites d n,
          (Q n).eval (∑ i, (amplitude n i * Z i ω) *
            periodicFourierCharacter d n (fun l ↦ (p i l : ZMod n)) x) := by
  let Q : ℕ → Polynomial ℂ := fun n ↦
    (gibbsWickPotential k a lead (variance n)).map Complex.ofRealHom
  let QLim : Polynomial ℂ :=
    (gibbsWickPotential k a lead varianceLim).map Complex.ofRealHom
  let F : ℕ → Lp ℂ 2 μ := fun n ↦
    gibbsZeroModeLp p k Z hZ (Q n).coeff (amplitude n)
  have hQ (n : ℕ) : (Q n).natDegree ≤ k := by
    exact (Polynomial.natDegree_map_le).trans
      (gibbsWickPotential_natDegree_le k a lead (variance n))
  have hcoeff : Tendsto (fun n ↦ (Q n).coeff) atTop (nhds QLim.coeff) := by
    simpa [Q, QLim] using
      (gibbsWickPotential_complex_coeff_tendsto k a lead variance varianceLim hvariance)
  simpa only [F, Q, QLim] using
    (gibbsFixedCutoff_average_L2 p k R hp Z hZ Q hQ amplitude
      QLim.coeff amplitudeLim hcoeff hamplitude)

#print axioms gibbsWickFixedCutoff_average_L2

/-- A complex linear combination of finitely many shared standard Gaussian
coordinates has every finite moment. No independence of the chosen indices is
required. -/
theorem gibbsGaussianLinear_memLp {ι : Type*} [Fintype ι]
    (a : ι → ℂ) (idx : ι → ℕ) (p : NNReal) :
    MemLp (fun z : ℕ → ℝ => ∑ i, a i * (z (idx i) : ℂ)) p
      (Pphi2Clean.GaussianField.gaussianNoiseMeasure 1) := by
  apply memLp_finsetSum
  intro i _
  have h := Pphi2Clean.GaussianField.gaussianNoiseMeasure_coordinate_memLp 1 p (idx i)
  have hm : Measurable (fun z : ℕ → ℝ => (z (idx i) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (measurable_pi_apply (idx i))
  apply h.of_le_mul (c := ‖a i‖) ((measurable_const.mul hm).aestronglyMeasurable)
  exact Filter.Eventually.of_forall (fun z => by simp)

/-- Every monomial in finite complex linear forms of the shared Gaussian
noise is square integrable, including repeated and conjugate coordinates. -/
theorem gibbsGaussianLinear_prod_memLp_two {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : κ → ι → ℂ) (idx : κ → ι → ℕ) :
    MemLp (fun z : ℕ → ℝ => ∏ j, ∑ i, a j i * (z (idx j i) : ℂ)) 2
      (Pphi2Clean.GaussianField.gaussianNoiseMeasure 1) := by
  by_cases h : Fintype.card κ = 0
  · let := Fintype.card_eq_zero_iff.mp h
    simpa using (memLp_const (μ := Pphi2Clean.GaussianField.gaussianNoiseMeasure 1)
      (p := 2) (1 : ℂ))
  · have hp := MemLp.prod' (s := (Finset.univ : Finset κ))
      (p := fun _ => ((2 * Fintype.card κ : NNReal) : ENNReal))
      (fun j _ => gibbsGaussianLinear_memLp (a j) (idx j) (2 * Fintype.card κ))
    convert hp using 1
    have hn : (Fintype.card κ : ENNReal) ≠ 0 := by exact_mod_cast h
    have ht : (Fintype.card κ : ENNReal) ≠ ⊤ := by simp
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.coe_mul,
      ENNReal.coe_ofNat, ENNReal.coe_natCast]
    rw [ENNReal.mul_inv (by simp [h]) (Or.inl ht),
      inv_inv, mul_left_comm, mul_comm ((Fintype.card κ : ENNReal)⁻¹),
      ENNReal.mul_inv_cancel hn ht, mul_one]

#print axioms gibbsGaussianLinear_memLp
#print axioms gibbsGaussianLinear_prod_memLp_two

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

open Pphi2Clean.Continuum UnitAddTorus in
/-- Fixed-cutoff Wick averages converge in square mean with the actual lattice
symbol and diagonal Wick variance, on explicit shared Gaussian linear forms. -/
theorem gibbsWickSharedNoise_fixedCutoff_L2 {ι κ : Type*} [Fintype ι] [Fintype κ]
    (k R : ℕ) (L mass : ℝ) (hm : 0 < mass)
    (p : ι → Fin 2 → ℤ) (hp : ∀ i l, |p i l| ≤ (R : ℤ))
    (c : ι → κ → ℂ) (idx : ι → κ → ℕ) (a : Fin k → ℝ) (lead : ℝ) :
    let μ := Pphi2Clean.GaussianField.gaussianNoiseMeasure 1
    let Z := fun i (z : ℕ → ℝ) => ∑ j, c i j * (z (idx i j) : ℂ)
    let hZ : ∀ j ≤ k, ∀ u : Fin j → ι, MemLp (fun z => ∏ i, Z (u i) z) 2 μ :=
      fun _ _ u => gibbsGaussianLinear_prod_memLp_two (c ∘ u) (idx ∘ u)
    let Q := fun n : ℕ => (gibbsWickPotential k a lead
      (gibbsCoarsePointVariance 2 (n+1) R L mass)).map Complex.ofRealHom
    let QL := (gibbsWickPotential k a lead (((L : ℂ)⁻¹ ^ 2 *
      ∑ q : Fin 2 → Fin (2 * R + 1),
        ((torusMassSymbol 2 L mass (torusIntegerFrequencyMode 2 R q) : ℂ))⁻¹).re)).map
      Complex.ofRealHom
    let B := fun n : ℕ => fun i => (Real.sqrt (L⁻¹ ^ 2 *
      (fixedVolumeMassSymbolReal 2 (n+1) L mass (integerLatticeMode 2 (n+1) (p i)))⁻¹) : ℂ)
    let BL := fun i => (Real.sqrt (L⁻¹ ^ 2 * (torusMassSymbol 2 L mass (p i))⁻¹) : ℂ)
    let F := fun n => gibbsZeroModeLp p k Z hZ (Q n).coeff (B n)
    let FL := gibbsZeroModeLp p k Z hZ QL.coeff BL
    Tendsto F atTop (nhds FL) ∧
      (∀ n, k * R < n+1 → ⇑(F n) =ᵐ[μ] fun z =>
        ((n+1 : ℂ)^2)⁻¹ * ∑ x : FinLatticeSites 2 (n+1),
          (Q n).eval (∑ i, B n i * Z i z * periodicFourierCharacter 2 (n+1)
            (fun l => (p i l : ZMod (n+1))) x)) ∧
      (⇑FL =ᵐ[μ] fun z => ∫ x : UnitAddTorus (Fin 2),
        QL.eval (∑ i, BL i * Z i z * mFourier (p i) x)) := by
  intro μ Z hZ Q QL B BL F FL
  have hvariance := gibbsCoarsePointVariance_tendsto 2 R L mass hm
  have hB : Tendsto B atTop (nhds BL) := by
    apply tendsto_pi_nhds.mpr
    intro i
    exact (Complex.continuous_ofReal.tendsto _).comp (gibbsModeAmplitude_tendsto 2 L mass hm (p i))
  have hcoeff : Tendsto (fun n => (Q n).coeff) atTop (nhds QL.coeff) :=
    gibbsWickPotential_complex_coeff_tendsto k a lead _ _ hvariance
  have hQ (n : ℕ) : (Q n).natDegree ≤ k :=
    Polynomial.natDegree_map_le.trans (gibbsWickPotential_natDegree_le k a lead _)
  have hQL : QL.natDegree ≤ k :=
    Polynomial.natDegree_map_le.trans (gibbsWickPotential_natDegree_le k a lead _)
  have hT := gibbsFixedCutoff_average_L2 p k R hp Z hZ
    (fun n => Q (n-1)) (fun n => hQ (n-1)) (fun n => B (n-1)) QL.coeff BL
    (hcoeff.comp (tendsto_atTop_atTop_of_monotone (f := fun n : ℕ => n-1)
      (fun _ _ h => Nat.sub_le_sub_right h 1) (fun n => ⟨n+1, by simp⟩)))
    (hB.comp (tendsto_atTop_atTop_of_monotone (f := fun n : ℕ => n-1)
      (fun _ _ h => Nat.sub_le_sub_right h 1) (fun n => ⟨n+1, by simp⟩)))
  refine ⟨?_, ?_, ?_⟩
  · simpa [F, FL, Function.comp_def] using hT.1.comp (tendsto_add_atTop_nat 1)
  · intro n hn
    simpa [F] using hT.2 (n+1) hn
  · exact (gibbsZeroModeLp_ae_eq p k Z hZ QL.coeff BL).trans
      (Eventually.of_forall fun z => (gibbsTorus_integral_eval p _ k QL hQL).symm)

#print axioms gibbsWickSharedNoise_fixedCutoff_L2
end Pphi2Clean.UpstreamLattice
