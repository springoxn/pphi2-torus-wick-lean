import AImathPPhi2Clean.GibbsActualWickFourierVariance
import AImathPPhi2Clean.GibbsActualNNRealKernelBridge

noncomputable section
open MeasureTheory
local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

namespace Pphi2Clean.UpstreamLattice
open Pphi2Clean.Continuum

theorem gibbsWickFourier_coefficient_covariance
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (d N j : ℕ) [NeZero N]
    (X : FinLatticeSites d N → Ω → ℝ) (q : FinLatticeSites d N)
    (C : FinLatticeSites d N → ℂ)
    (hI : ∀ x y, Integrable (fun ω ↦ (X x ω : ℂ) * (X y ω : ℂ)) μ)
    (hW : ∀ x y,
      (∫ ω, (X x ω : ℂ) * (X y ω : ℂ) ∂μ) = C (x-y)) :
    (∫ ω, (∑ x : FinLatticeSites d N,
      periodicFourierCharacter d N (-q) x * (X x ω : ℂ)) *
      star (∑ y : FinLatticeSites d N,
        periodicFourierCharacter d N (-q) y * (X y ω : ℂ)) ∂μ) =
      (N : ℂ) ^ d *
        (∑ z : FinLatticeSites d N,
          periodicFourierCharacter d N (-q) z * C z) := by
  classical
  rw [integral_weighted_sum_mul_conj μ X
    (fun x ↦ periodicFourierCharacter d N (-q) x) hI]
  simp_rw [hW]
  have hchar (x y : FinLatticeSites d N) :
      periodicFourierCharacter d N (-q) x *
        star (periodicFourierCharacter d N (-q) y) =
          periodicFourierCharacter d N (-q) (x-y) := by
    rw [periodicFourierCharacter_star, neg_neg,
      periodicFourierCharacter_swap d N (-q) x,
      periodicFourierCharacter_swap d N q y]
    have hneg : periodicFourierCharacter d N q y =
        periodicFourierCharacter d N (-y) (-q) := by
      simp [periodicFourierCharacter, Pi.neg_apply, mul_comm]
    rw [← periodicFourierCharacter_swap d N q y, hneg,
      periodicFourierCharacter_mul d N x (-y) (-q),
      periodicFourierCharacter_swap d N (-q) (x-y)]
    congr 1
    ext i
    exact (sub_eq_add_neg (x i) (y i)).symm
  simp_rw [hchar]
  rw [Finset.sum_comm]
  let F : FinLatticeSites d N → ℂ := fun z ↦
    periodicFourierCharacter d N (-q) z * C z
  have hshift (y : FinLatticeSites d N) :
      (∑ x : FinLatticeSites d N, F (x-y)) = ∑ z, F z := by
    exact Fintype.sum_equiv (Equiv.subRight y) _ _ (fun _ ↦ rfl)
  have hsites : Fintype.card (FinLatticeSites d N) = N ^ d := by
    simp [FinLatticeSites]
  change (∑ y : FinLatticeSites d N, ∑ x : FinLatticeSites d N, F (x-y)) = _
  calc
    _ = ∑ y : FinLatticeSites d N, ∑ z : FinLatticeSites d N, F z := by
      apply Finset.sum_congr rfl
      intro y _
      exact hshift y
    _ = (N : ℂ) ^ d * ∑ z : FinLatticeSites d N, F z := by
      simp [Finset.sum_const, hsites, nsmul_eq_mul]

theorem gibbsActualWickFourier_cutoff_error_second_moment
    (d N j R : ℕ) [NeZero N] (L mass : ℝ) (hL : 0 < L) (hm : 0 < mass)
    (q : FinLatticeSites d N) :
    let T := latticeCovarianceGJ d N (L / (N : ℝ)) mass
      (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm
    let w := gibbsCoarseMask d N R
    let f := gibbsMaskedSiteTest d N (fun _ ↦ 1)
    let g := gibbsMaskedSiteTest d N w
    let b := gibbsLatticeMultiplier d N L mass (fun _ ↦ 1)
    let bK := gibbsLatticeMultiplier d N L mass w
    let μ := finiteCovarianceGaussianMeasure T
    (∫ ω, (∑ x : FinLatticeSites d N,
      periodicFourierCharacter d N (-q) x *
        ((wickMonomial j (∑ p, b p).re (ω (f x)) -
          wickMonomial j (∑ p, bK p).re (ω (g x)) : ℝ) : ℂ)) *
      star (∑ y : FinLatticeSites d N,
        periodicFourierCharacter d N (-q) y *
          ((wickMonomial j (∑ p, b p).re (ω (f y)) -
            wickMonomial j (∑ p, bK p).re (ω (g y)) : ℝ) : ℂ)) ∂μ) =
      (j.factorial : ℂ) * (N : ℂ) ^ (2*d) *
        ((∑ p : Fin j → FinLatticeSites d N,
          if (∑ i, p i) = q then ∏ i, b (p i) else 0) -
         (∑ p : Fin j → FinLatticeSites d N,
          if (∑ i, p i) = q then ∏ i, bK (p i) else 0)) := by
  dsimp only
  let T := latticeCovarianceGJ d N (L / (N : ℝ)) mass
    (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm
  let w := gibbsCoarseMask d N R
  let f : FinLatticeSites d N → FinLatticeField d N :=
    fun x ↦ gibbsMaskedSiteTest d N 1 x
  let g : FinLatticeSites d N → FinLatticeField d N :=
    fun x ↦ gibbsMaskedSiteTest d N w x
  let b : FinLatticeSites d N → ℂ := gibbsLatticeMultiplier d N L mass 1
  let bK : FinLatticeSites d N → ℂ := gibbsLatticeMultiplier d N L mass w
  let cF : ℝ := (∑ p, b p).re
  let cK : ℝ := (∑ p, bK p).re
  let μ := finiteCovarianceGaussianMeasure T
  let X (x : FinLatticeSites d N) (ω : WeakDual ℝ (FinLatticeSites d N → ℝ)) : ℝ :=
    wickMonomial j cF (ω (f x)) - wickMonomial j cK (ω (g x))
  let C (z : FinLatticeSites d N) : ℂ :=
    (j.factorial : ℂ) *
      ((gibbsLatticeCovarianceKernel d N b z) ^ j -
        (gibbsLatticeCovarianceKernel d N bK z) ^ j)
  have hw := gibbsCoarseMask_neg d N R
  have hrealF (z : FinLatticeSites d N) :
      gibbsLatticeCovarianceKernel d N b z =
        ((gibbsLatticeCovarianceKernel d N b z).re : ℂ) := by
    simpa [b] using gibbsLatticeCovarianceKernel_real d N L mass 1 (fun _ ↦ rfl) z
  have hrealK (z : FinLatticeSites d N) :
      gibbsLatticeCovarianceKernel d N bK z =
        ((gibbsLatticeCovarianceKernel d N bK z).re : ℂ) := by
    simpa [bK] using gibbsLatticeCovarianceKernel_real d N L mass w hw z
  have hcovFF (x y : FinLatticeSites d N) :
      ⟪T (f x), T (f y)⟫ =
        (gibbsLatticeCovarianceKernel d N b (x-y)).re := by
    simpa [f, b] using gibbsMaskedSiteTest_covariance_kernel d N L mass hL hm
      1 1 (fun _ ↦ rfl) (fun _ ↦ rfl) x y
  have hcovFK (x y : FinLatticeSites d N) :
      ⟪T (f x), T (g y)⟫ =
        (gibbsLatticeCovarianceKernel d N bK (x-y)).re := by
    simpa [f, g, b, bK] using gibbsMaskedSiteTest_covariance_kernel d N L mass hL hm
      1 w (fun _ ↦ rfl) hw x y
  have hcovKF (x y : FinLatticeSites d N) :
      ⟪T (g x), T (f y)⟫ =
        (gibbsLatticeCovarianceKernel d N bK (x-y)).re := by
    simpa [f, g, b, bK, mul_comm] using gibbsMaskedSiteTest_covariance_kernel d N L mass hL hm
      w 1 hw (fun _ ↦ rfl) x y
  have hsq : w * w = w := by
    funext p
    have h := gibbsCoarseMask_binary d N R p
    rcases h with h | h <;> simp [show w p = _ from h]
  have hcovKK (x y : FinLatticeSites d N) :
      ⟪T (g x), T (g y)⟫ =
        (gibbsLatticeCovarianceKernel d N bK (x-y)).re := by
    simpa only [hsq] using
      (gibbsMaskedSiteTest_covariance_kernel d N L mass hL hm w w hw hw x y)
  have hdiagF (x : FinLatticeSites d N) : ⟪T (f x), T (f x)⟫ = cF := by
    rw [hcovFF]
    simp [cF, gibbsLatticeCovarianceKernel, periodicFourierCharacter_zero]
  have hdiagK (x : FinLatticeSites d N) : ⟪T (g x), T (g x)⟫ = cK := by
    rw [hcovKK]
    simp [cK, gibbsLatticeCovarianceKernel, periodicFourierCharacter_zero]
  have hFFInt (x y : FinLatticeSites d N) : Integrable
      (fun ω ↦ wickMonomial j cF (ω (f x)) * wickMonomial j cF (ω (f y))) μ := by
    have h := gibbs_gaussian_polynomial_pair_integrable
      (finiteCovarianceGaussianMeasure_eval_hasGaussianLaw T (f x))
      (finiteCovarianceGaussianMeasure_eval_hasGaussianLaw T (f y))
      (Wick.wick cF j) (Wick.wick cF j)
    simpa only [eval_wick_eq_wickMonomial] using h
  have hFKInt (x y : FinLatticeSites d N) : Integrable
      (fun ω ↦ wickMonomial j cF (ω (f x)) * wickMonomial j cK (ω (g y))) μ := by
    have h := gibbs_gaussian_polynomial_pair_integrable
      (finiteCovarianceGaussianMeasure_eval_hasGaussianLaw T (f x))
      (finiteCovarianceGaussianMeasure_eval_hasGaussianLaw T (g y))
      (Wick.wick cF j) (Wick.wick cK j)
    simpa only [eval_wick_eq_wickMonomial] using h
  have hKFInt (x y : FinLatticeSites d N) : Integrable
      (fun ω ↦ wickMonomial j cK (ω (g x)) * wickMonomial j cF (ω (f y))) μ := by
    have h := gibbs_gaussian_polynomial_pair_integrable
      (finiteCovarianceGaussianMeasure_eval_hasGaussianLaw T (g x))
      (finiteCovarianceGaussianMeasure_eval_hasGaussianLaw T (f y))
      (Wick.wick cK j) (Wick.wick cF j)
    simpa only [eval_wick_eq_wickMonomial] using h
  have hKKInt (x y : FinLatticeSites d N) : Integrable
      (fun ω ↦ wickMonomial j cK (ω (g x)) * wickMonomial j cK (ω (g y))) μ := by
    have h := gibbs_gaussian_polynomial_pair_integrable
      (finiteCovarianceGaussianMeasure_eval_hasGaussianLaw T (g x))
      (finiteCovarianceGaussianMeasure_eval_hasGaussianLaw T (g y))
      (Wick.wick cK j) (Wick.wick cK j)
    simpa only [eval_wick_eq_wickMonomial] using h
  have hI (x y : FinLatticeSites d N) : Integrable
      (fun ω ↦ (X x ω : ℂ) * (X y ω : ℂ)) μ := by
    have hABInt := (hFFInt x y).sub (hFKInt x y)
    have hABCInt := hABInt.sub (hKFInt x y)
    have hsumInt := hABCInt.add (hKKInt x y)
    have hrealInt : Integrable (fun ω ↦ X x ω * X y ω) μ := by
      apply hsumInt.congr
      filter_upwards with ω
      simp only [X, sub_mul, mul_sub, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul]
      ring
    have hcast : Integrable (fun ω ↦ ((X x ω * X y ω : ℝ) : ℂ)) μ := hrealInt.ofReal
    simpa only [Complex.ofReal_mul] using hcast
  have hWReal (x y : FinLatticeSites d N) :
      (∫ ω, X x ω * X y ω ∂μ) =
        (j.factorial : ℝ) *
          ((gibbsLatticeCovarianceKernel d N b (x-y)).re ^ j -
            (gibbsLatticeCovarianceKernel d N bK (x-y)).re ^ j) := by
    have hpFF := finiteCovarianceGaussianMeasure_wick_pairing T (f x) (f y) j j
    have hpFK := finiteCovarianceGaussianMeasure_wick_pairing T (f x) (g y) j j
    have hpKF := finiteCovarianceGaussianMeasure_wick_pairing T (g x) (f y) j j
    have hpKK := finiteCovarianceGaussianMeasure_wick_pairing T (g x) (g y) j j
    rw [hdiagF x, hdiagF y, if_pos rfl] at hpFF
    rw [hdiagF x, hdiagK y, if_pos rfl] at hpFK
    rw [hdiagK x, hdiagF y, if_pos rfl] at hpKF
    rw [hdiagK x, hdiagK y, if_pos rfl] at hpKK
    have hABInt := (hFFInt x y).sub (hFKInt x y)
    have hABCInt := hABInt.sub (hKFInt x y)
    calc
      (∫ ω, X x ω * X y ω ∂μ) =
          ∫ ω, ((wickMonomial j cF (ω (f x)) * wickMonomial j cF (ω (f y)) -
            wickMonomial j cF (ω (f x)) * wickMonomial j cK (ω (g y))) -
            wickMonomial j cK (ω (g x)) * wickMonomial j cF (ω (f y)) +
            wickMonomial j cK (ω (g x)) * wickMonomial j cK (ω (g y))) ∂μ := by
        congr 1
        funext ω
        simp only [X]
        ring_nf
      _ = (∫ ω, ((wickMonomial j cF (ω (f x)) * wickMonomial j cF (ω (f y)) -
              wickMonomial j cF (ω (f x)) * wickMonomial j cK (ω (g y))) -
              wickMonomial j cK (ω (g x)) * wickMonomial j cF (ω (f y))) ∂μ) +
            (∫ ω, wickMonomial j cK (ω (g x)) * wickMonomial j cK (ω (g y)) ∂μ) := by
          exact integral_add hABCInt (hKKInt x y)
      _ = (∫ ω, wickMonomial j cF (ω (f x)) * wickMonomial j cF (ω (f y)) ∂μ) -
            (∫ ω, wickMonomial j cF (ω (f x)) * wickMonomial j cK (ω (g y)) ∂μ) -
            (∫ ω, wickMonomial j cK (ω (g x)) * wickMonomial j cF (ω (f y)) ∂μ) +
            (∫ ω, wickMonomial j cK (ω (g x)) * wickMonomial j cK (ω (g y)) ∂μ) := by
          have hAB := integral_sub (hFFInt x y) (hFKInt x y)
          have hABC := integral_sub hABInt (hKFInt x y)
          simp only [Pi.sub_apply] at hABC
          rw [hABC, hAB]
      _ = _ := by rw [hpFF, hpFK, hpKF, hpKK, hcovFF, hcovFK, hcovKF, hcovKK]; ring
  have hW (x y : FinLatticeSites d N) :
      (∫ ω, (X x ω : ℂ) * (X y ω : ℂ) ∂μ) = C (x-y) := by
    have hpair : (∫ ω, (X x ω : ℂ) * (X y ω : ℂ) ∂μ) =
        ((∫ ω, X x ω * X y ω ∂μ : ℝ) : ℂ) := by
      symm
      rw [← integral_complex_ofReal]
      apply integral_congr_ae
      filter_upwards with ω
      simp only [Complex.ofReal_mul]
    rw [hpair, hWReal]
    dsimp only [C]
    simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_pow]
    rw [← hrealF, ← hrealK]
    rfl
  have hfourierF :
      (∑ z : FinLatticeSites d N,
        periodicFourierCharacter d N (-q) z *
          (gibbsLatticeCovarianceKernel d N b z) ^ j) =
        (N : ℂ) ^ d *
          (∑ p : Fin j → FinLatticeSites d N,
            if (∑ i, p i) = q then ∏ i, b (p i) else 0) := by
    simpa only [gibbsLatticeCovarianceKernel] using
      gibbsFourier_sum_kernel_pow_at d N j b q
  have hfourierK :
      (∑ z : FinLatticeSites d N,
        periodicFourierCharacter d N (-q) z *
          (gibbsLatticeCovarianceKernel d N bK z) ^ j) =
        (N : ℂ) ^ d *
          (∑ p : Fin j → FinLatticeSites d N,
            if (∑ i, p i) = q then ∏ i, bK (p i) else 0) := by
    simpa only [gibbsLatticeCovarianceKernel] using
      gibbsFourier_sum_kernel_pow_at d N j bK q
  have hsumC :
      (∑ z : FinLatticeSites d N,
        periodicFourierCharacter d N (-q) z * C z) =
        (j.factorial : ℂ) * (N : ℂ) ^ d *
          ((∑ p : Fin j → FinLatticeSites d N,
            if (∑ i, p i) = q then ∏ i, b (p i) else 0) -
           (∑ p : Fin j → FinLatticeSites d N,
            if (∑ i, p i) = q then ∏ i, bK (p i) else 0)) := by
    simp only [C]
    have hsumDiff :
        (∑ z : FinLatticeSites d N,
          periodicFourierCharacter d N (-q) z *
            ((gibbsLatticeCovarianceKernel d N b z) ^ j -
              (gibbsLatticeCovarianceKernel d N bK z) ^ j)) =
          (∑ z, periodicFourierCharacter d N (-q) z *
            (gibbsLatticeCovarianceKernel d N b z) ^ j) -
          (∑ z, periodicFourierCharacter d N (-q) z *
            (gibbsLatticeCovarianceKernel d N bK z) ^ j) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro z hz
      ring
    calc
      _ = (j.factorial : ℂ) *
          (∑ z : FinLatticeSites d N,
            periodicFourierCharacter d N (-q) z *
              ((gibbsLatticeCovarianceKernel d N b z) ^ j -
                (gibbsLatticeCovarianceKernel d N bK z) ^ j)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z hz
        ring
      _ = (j.factorial : ℂ) *
          ((∑ z, periodicFourierCharacter d N (-q) z *
              (gibbsLatticeCovarianceKernel d N b z) ^ j) -
           (∑ z, periodicFourierCharacter d N (-q) z *
              (gibbsLatticeCovarianceKernel d N bK z) ^ j)) := by rw [hsumDiff]
      _ = _ := by rw [hfourierF, hfourierK]; ring
  change (∫ ω, (∑ x : FinLatticeSites d N,
      periodicFourierCharacter d N (-q) x * (X x ω : ℂ)) *
      star (∑ y : FinLatticeSites d N,
        periodicFourierCharacter d N (-q) y * (X y ω : ℂ)) ∂μ) =
    (j.factorial : ℂ) * (N : ℂ) ^ (2*d) *
      ((∑ p : Fin j → FinLatticeSites d N,
        if (∑ i, p i) = q then ∏ i, b (p i) else 0) -
       (∑ p : Fin j → FinLatticeSites d N,
        if (∑ i, p i) = q then ∏ i, bK (p i) else 0))
  rw [gibbsWickFourier_coefficient_covariance μ d N j X q C hI hW, hsumC]
  have hexp : 2*d = d+d := by omega
  rw [hexp, pow_add]
  ring

#print axioms gibbsActualWickFourier_cutoff_error_second_moment

theorem gibbsActualWickFourier_cutoff_error_second_moment_power_form
    (N j R : ℕ) [NeZero N] (L mass : ℝ) (hL : 0 < L) (hm : 0 < mass)
    (q : FinLatticeSites 2 N) (hj : 0 < j) :
    let T := latticeCovarianceGJ 2 N (L / (N : ℝ)) mass
      (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm
    let w := gibbsCoarseMask 2 N R
    let f := gibbsMaskedSiteTest 2 N (fun _ ↦ 1)
    let g := gibbsMaskedSiteTest 2 N w
    let b := gibbsLatticeMultiplier 2 N L mass (fun _ ↦ 1)
    let bK := gibbsLatticeMultiplier 2 N L mass w
    let μ := finiteCovarianceGaussianMeasure T
    (∫ ω, (∑ x : FinLatticeSites 2 N,
      periodicFourierCharacter 2 N (-q) x *
        ((wickMonomial j (∑ p, b p).re (ω (f x)) -
          wickMonomial j (∑ p, bK p).re (ω (g x)) : ℝ) : ℂ)) *
      star (∑ y : FinLatticeSites 2 N,
        periodicFourierCharacter 2 N (-q) y *
          ((wickMonomial j (∑ p, b p).re (ω (f y)) -
            wickMonomial j (∑ p, bK p).re (ω (g y)) : ℝ) : ℂ)) ∂μ) =
      (j.factorial : ℂ) * (N : ℂ) ^ 4 *
        ((finiteGroupConvolutionPower (gibbsMassWeightNN N L mass hm)
            (j - 1) q : ℂ) -
         (finiteGroupConvolutionPower
            (gibbsMassWeightNNCoarse N R L mass hm) (j - 1) q : ℂ)) := by
  dsimp only
  rw [gibbsActualWickFourier_cutoff_error_second_moment 2 N j R L mass hL hm q]
  rw [gibbsLatticeMultiplier_cutoff_tuple_difference_eq_power_difference
    N R j L mass hm q hj]

#print axioms gibbsActualWickFourier_cutoff_error_second_moment_power_form
end Pphi2Clean.UpstreamLattice
