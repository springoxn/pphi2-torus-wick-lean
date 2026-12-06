import AImathPPhi2Clean.GibbsCommonNoiseFinite
import AImathPPhi2Clean.GibbsSiteModeIndependent
import AImathPPhi2Clean.GibbsFixedCutoffAliasing

noncomputable section
open MeasureTheory ProbabilityTheory
namespace Pphi2Clean.UpstreamLattice
open Pphi2Clean.Continuum

/-- A common-noise coupling whose first marginal is the selected actual-site
Fourier block law, whenever its coordinate variances are matched. -/
theorem gibbsActualSiteMode_commonNoise_firstMarginal
    {d N m : ℕ} [NeZero N]
    (L mass : ℝ) (hL : 0 < L) (hm : 0 < mass)
    (p : Fin m → FinLatticeSites d N) (b : Fin m → Bool)
    (hcoord : Function.Injective (fun j => (p j, b j)))
    (hrep : ∀ i j, p i = -p j → p i = p j)
    (σ : Fin m → ℝ) (τ : Fin m → ℝ)
    (hσ : ∀ j, σ j ^ 2 =
      (if p j = -p j then if b j then 0 else 1 else (1 : ℝ) / 2) *
        (L⁻¹ ^ d * (fixedVolumeMassSymbolReal d N L mass (p j))⁻¹)) :
    (finiteCovarianceGaussianMeasure (latticeCovarianceGJ d N (L / (N : ℝ)) mass
      (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm)).map
        (fun (ω : WeakDual ℝ (FinLatticeField d N)) j =>
          if b j then (gibbsSiteMode d N ω (p j)).im else (gibbsSiteMode d N ω (p j)).re) =
      (gibbsFiniteCommonNoiseCoupling σ τ).map Prod.fst := by
  rw [gibbsActualSiteMode_map_eq_pi d N L mass hL hm p b hcoord hrep]
  rw [gibbsFiniteCommonNoiseCoupling_fst]
  congr 1
  funext j
  congr 1
  have hs := fixedVolumeMassSymbolReal_pos d N L mass hm (p j)
  have hv : 0 ≤
      (if p j = -p j then if b j then 0 else 1 else (1 : ℝ) / 2) *
        (L⁻¹ ^ d * (fixedVolumeMassSymbolReal d N L mass (p j))⁻¹) := by
    positivity
  have hv' : 0 ≤
      (if p j = -p j then if b j then 0 else (L ^ d)⁻¹ *
        (fixedVolumeMassSymbolReal d N L mass (p j))⁻¹ else
        (2 : ℝ)⁻¹ * ((L ^ d)⁻¹ *
          (fixedVolumeMassSymbolReal d N L mass (p j))⁻¹)) := by
    positivity
  apply Subtype.ext
  simp [Real.toNNReal_of_nonneg hv', hσ j, inv_pow]

#print axioms gibbsActualSiteMode_commonNoise_firstMarginal
/-- The nonnegative amplitude of a real coordinate of a resolved Fourier mode. -/
def gibbsResolvedModeAmplitude (d N : ℕ) [NeZero N]
    (L mass : ℝ) (k : Fin d → ℤ) (b : Bool) : ℝ :=
  Real.sqrt ((if k = 0 then if b then 0 else 1 else (1 : ℝ) / 2) *
    (L⁻¹ ^ d * (fixedVolumeMassSymbolReal d N L mass (integerLatticeMode d N k))⁻¹))

/-- On a resolved signed box the actual first marginal uses the canonical
lattice amplitude, including the distinct real zero-mode normalization. -/
theorem gibbsResolvedSiteMode_commonNoise_firstMarginal
    {d N m R : ℕ} [NeZero N] (hN : 2 * R < N)
    (L mass : ℝ) (hL : 0 < L) (hm : 0 < mass)
    (k : Fin m → Fin d → ℤ) (b : Fin m → Bool)
    (hk : ∀ j l, |k j l| ≤ (R : ℤ))
    (hcoord : Function.Injective (fun j => (k j, b j)))
    (hrep : ∀ i j, k i = -k j → k i = k j) (τ : Fin m → ℝ) :
    (finiteCovarianceGaussianMeasure (latticeCovarianceGJ d N (L / (N : ℝ)) mass
      (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm)).map
        (fun (ω : WeakDual ℝ (FinLatticeField d N)) j =>
          if b j then (gibbsSiteMode d N ω (integerLatticeMode d N (k j))).im
          else (gibbsSiteMode d N ω (integerLatticeMode d N (k j))).re) =
      (gibbsFiniteCommonNoiseCoupling
        (fun j => gibbsResolvedModeAmplitude d N L mass (k j) (b j)) τ).map Prod.fst := by
  classical
  have heq (p q : Fin d → ℤ) (hp : ∀ l, |p l| ≤ (R : ℤ))
      (hq : ∀ l, |q l| ≤ (R : ℤ)) :
      integerLatticeMode d N p = integerLatticeMode d N q ↔ p = q :=
    gibbsFixedCutoff_reduce_eq_iff d N R hN p q hp hq
  have hneg (p : Fin d → ℤ) :
      integerLatticeMode d N (-p) = -integerLatticeMode d N p := by
    funext l
    exact Int.cast_neg (p l)
  apply gibbsActualSiteMode_commonNoise_firstMarginal L mass hL hm
  · intro i j h
    exact hcoord (Prod.ext ((heq _ _ (hk i) (hk j)).mp (congrArg Prod.fst h))
      (congrArg (fun z : FinLatticeSites d N × Bool => z.2) h))
  · intro i j h
    rw [← hneg] at h
    exact congrArg (integerLatticeMode d N) (hrep i j
      ((heq _ _ (hk i) (by simpa using hk j)).mp h))
  · intro j
    have hz : integerLatticeMode d N (k j) = -integerLatticeMode d N (k j) ↔ k j = 0 :=
      gibbsFixedCutoff_reduce_selfNeg_iff d N R hN (k j) (hk j)
    rw [if_congr hz rfl rfl]
    unfold gibbsResolvedModeAmplitude
    apply Real.sq_sqrt
    have hs := fixedVolumeMassSymbolReal_pos d N L mass hm (integerLatticeMode d N (k j))
    split_ifs <;> positivity

#print axioms gibbsResolvedSiteMode_commonNoise_firstMarginal

open Filter in
/-- The matching real coordinate amplitude on the continuum torus. -/
def gibbsResolvedTorusAmplitude (d : ℕ) (L mass : ℝ)
    (k : Fin d → ℤ) (b : Bool) : ℝ :=
  Real.sqrt ((if k = 0 then if b then 0 else 1 else (1 : ℝ) / 2) *
    (L⁻¹ ^ d * (torusMassSymbol d L mass k)⁻¹))

open Filter in
theorem gibbsResolvedModeAmplitude_tendsto (d : ℕ) (L mass : ℝ) (hm : 0 < mass)
    (k : Fin d → ℤ) (b : Bool) :
    Tendsto (fun n : ℕ => gibbsResolvedModeAmplitude d (n+1) L mass k b) atTop
      (nhds (gibbsResolvedTorusAmplitude d L mass k b)) := by
  classical
  let c : ℝ := if k = 0 then if b then 0 else 1 else 1 / 2
  have hc : 0 ≤ c := by dsimp [c]; split_ifs <;> norm_num
  have scale := (gibbsModeAmplitude_tendsto d L mass hm k).const_mul (Real.sqrt c)
  simpa only [gibbsResolvedModeAmplitude, gibbsResolvedTorusAmplitude, ← Real.sqrt_mul hc, c] using scale

open Filter in
/-- The resolved lattice and continuum coordinate vectors converge on the
same finite standard noise, for every realization of that noise. -/
theorem gibbsResolvedCommonNoise_pointwise {d m : ℕ} (L mass : ℝ) (hm : 0 < mass)
    (k : Fin m → Fin d → ℤ) (b : Fin m → Bool) (z : Fin m → ℝ) :
    Tendsto (fun n : ℕ => fun j => gibbsResolvedModeAmplitude d (n+1) L mass (k j) (b j) * z j)
      atTop (nhds (fun j => gibbsResolvedTorusAmplitude d L mass (k j) (b j) * z j)) := by
  apply tendsto_pi_nhds.mpr
  intro j
  exact (gibbsResolvedModeAmplitude_tendsto d L mass hm (k j) (b j)).mul_const (z j)

#print axioms gibbsResolvedModeAmplitude_tendsto
#print axioms gibbsResolvedCommonNoise_pointwise

/-- The continuum marginal is the product Fourier law, with variance zero
for the imaginary zero mode and half the complex variance off zero. -/
theorem gibbsResolvedCommonNoise_continuum_marginal {d m : ℕ}
    (L mass : ℝ) (hL : 0 < L) (hm : 0 < mass)
    (k : Fin m → Fin d → ℤ) (b : Fin m → Bool) (σ : Fin m → ℝ) :
    (gibbsFiniteCommonNoiseCoupling σ
      (fun j => gibbsResolvedTorusAmplitude d L mass (k j) (b j))).map Prod.snd =
      Measure.pi (fun j => gaussianReal 0 (Real.toNNReal
        ((if k j = 0 then if b j then 0 else 1 else (1 : ℝ) / 2) *
          (L⁻¹ ^ d * (torusMassSymbol d L mass (k j))⁻¹)))) := by
  classical
  rw [gibbsFiniteCommonNoiseCoupling_snd]
  congr 1
  funext j
  congr 1
  apply Subtype.ext
  change Real.sqrt _ ^ 2 = (Real.toNNReal _ : ℝ)
  have hs := torusMassSymbol_pos d L mass hm (k j)
  have hv : 0 ≤ (if k j = 0 then if b j then 0 else 1 else (1 : ℝ) / 2) *
      (L⁻¹ ^ d * (torusMassSymbol d L mass (k j))⁻¹) := by
    split_ifs <;> positivity
  rw [Real.sq_sqrt hv, Real.toNNReal_of_nonneg hv]
  rfl

#print axioms gibbsResolvedCommonNoise_continuum_marginal
end Pphi2Clean.UpstreamLattice
