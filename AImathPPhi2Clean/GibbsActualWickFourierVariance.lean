import AImathPPhi2Clean.GibbsActualLatticeEnergy
import AImathPPhi2Clean.GibbsWickFourierVariance
import AImathPPhi2Clean.GibbsCovarianceStein
import AImathPPhi2Clean.GibbsPolynomialExpectation

noncomputable section
open MeasureTheory
local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

namespace Pphi2Clean.UpstreamLattice
open Pphi2Clean.Continuum

theorem gibbsActualWickPair_local_covariance
    (d N j : ℕ) [NeZero N] (L mass : ℝ) (hL : 0 < L) (hm : 0 < mass)
    (u v : FinLatticeSites d N → ℝ)
    (hu : ∀ p, u (-p) = u p) (hv : ∀ p, v (-p) = v p)
    (x y : FinLatticeSites d N) :
    let T := latticeCovarianceGJ d N (L / (N : ℝ)) mass
      (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm
    let f := gibbsMaskedSiteTest d N u x
    let g := gibbsMaskedSiteTest d N v y
    let cu := (gibbsLatticeCovarianceKernel d N
      (gibbsLatticeMultiplier d N L mass (u * u)) 0).re
    let cv := (gibbsLatticeCovarianceKernel d N
      (gibbsLatticeMultiplier d N L mass (v * v)) 0).re
    let μ := finiteCovarianceGaussianMeasure T
    (∫ ω, (wickMonomial j cu (ω f) : ℂ) *
      (wickMonomial j cv (ω g) : ℂ) ∂μ) =
      (j.factorial : ℂ) *
        ((gibbsLatticeCovarianceKernel d N
          (gibbsLatticeMultiplier d N L mass (u * v)) (x-y)).re : ℂ) ^ j := by
  dsimp only
  let T := latticeCovarianceGJ d N (L / (N : ℝ)) mass
    (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm
  let f : FinLatticeSites d N → FinLatticeField d N :=
    fun z ↦ gibbsMaskedSiteTest d N u x
  let g : FinLatticeSites d N → FinLatticeField d N :=
    fun z ↦ gibbsMaskedSiteTest d N v y
  let cu : ℝ := (gibbsLatticeCovarianceKernel d N
    (gibbsLatticeMultiplier d N L mass (u * u)) 0).re
  let cv : ℝ := (gibbsLatticeCovarianceKernel d N
    (gibbsLatticeMultiplier d N L mass (v * v)) 0).re
  let μ := finiteCovarianceGaussianMeasure T
  have hcross : ⟪T (f 0), T (g 0)⟫ =
      (gibbsLatticeCovarianceKernel d N
        (gibbsLatticeMultiplier d N L mass (u * v)) (x-y)).re := by
    simpa [f, g] using gibbsMaskedSiteTest_covariance_kernel d N L mass hL hm
      u v hu hv x y
  have hdiagU (z : FinLatticeSites d N) : ⟪T (gibbsMaskedSiteTest d N u z),
      T (gibbsMaskedSiteTest d N u z)⟫ = cu := by
    have h := gibbsMaskedSiteTest_covariance_kernel d N L mass hL hm
      u u hu hu z z
    simpa [cu, gibbsLatticeCovarianceKernel, periodicFourierCharacter_zero] using h
  have hdiagV (z : FinLatticeSites d N) : ⟪T (gibbsMaskedSiteTest d N v z),
      T (gibbsMaskedSiteTest d N v z)⟫ = cv := by
    have h := gibbsMaskedSiteTest_covariance_kernel d N L mass hL hm
      v v hv hv z z
    simpa [cv, gibbsLatticeCovarianceKernel, periodicFourierCharacter_zero] using h
  have hp := finiteCovarianceGaussianMeasure_wick_pairing T (f 0) (g 0) j j
  rw [show f 0 = gibbsMaskedSiteTest d N u x from rfl,
    show g 0 = gibbsMaskedSiteTest d N v y from rfl,
    hdiagU x, hdiagV y, if_pos rfl] at hp
  have hpairInt : Integrable
      (fun ω ↦ wickMonomial j cu (ω (f 0)) * wickMonomial j cv (ω (g 0))) μ := by
    have h := gibbs_gaussian_polynomial_pair_integrable
      (finiteCovarianceGaussianMeasure_eval_hasGaussianLaw T (f 0))
      (finiteCovarianceGaussianMeasure_eval_hasGaussianLaw T (g 0))
      (Wick.wick cu j) (Wick.wick cv j)
    simpa only [eval_wick_eq_wickMonomial] using h
  have hpair : (∫ ω, (wickMonomial j cu (ω (f 0)) : ℂ) *
      (wickMonomial j cv (ω (g 0)) : ℂ) ∂μ) =
      ((∫ ω, wickMonomial j cu (ω (f 0)) *
        wickMonomial j cv (ω (g 0)) ∂μ : ℝ) : ℂ) := by
    symm
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards with ω
    simp only [Complex.ofReal_mul]
  rw [hpair, hp, hcross]
  push_cast
  ring

#print axioms gibbsActualWickPair_local_covariance

set_option maxHeartbeats 600000 in
private theorem gibbsActualWickPair_integrable
    (d N j : ℕ) [NeZero N] (L mass : ℝ) (hL : 0 < L) (hm : 0 < mass)
    (u v : FinLatticeSites d N → ℝ)
    (x y : FinLatticeSites d N) :
    let T := latticeCovarianceGJ d N (L / (N : ℝ)) mass
      (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm
    let f := gibbsMaskedSiteTest d N u x
    let g := gibbsMaskedSiteTest d N v y
    let cu := (gibbsLatticeCovarianceKernel d N
      (gibbsLatticeMultiplier d N L mass (u * u)) 0).re
    let cv := (gibbsLatticeCovarianceKernel d N
      (gibbsLatticeMultiplier d N L mass (v * v)) 0).re
    let μ := finiteCovarianceGaussianMeasure T
    Integrable (fun ω ↦ (wickMonomial j cu (ω f) : ℂ) *
      (wickMonomial j cv (ω g) : ℂ)) μ := by
  dsimp only
  let T := latticeCovarianceGJ d N (L / (N : ℝ)) mass
    (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm
  let f := gibbsMaskedSiteTest d N u x
  let g := gibbsMaskedSiteTest d N v y
  let cu := (gibbsLatticeCovarianceKernel d N
    (gibbsLatticeMultiplier d N L mass (u * u)) 0).re
  let cv := (gibbsLatticeCovarianceKernel d N
    (gibbsLatticeMultiplier d N L mass (v * v)) 0).re
  let μ := finiteCovarianceGaussianMeasure T
  have hpairInt : Integrable
      (fun ω ↦ wickMonomial j cu (ω f) * wickMonomial j cv (ω g)) μ := by
    have h := gibbs_gaussian_polynomial_pair_integrable
      (finiteCovarianceGaussianMeasure_eval_hasGaussianLaw T f)
      (finiteCovarianceGaussianMeasure_eval_hasGaussianLaw T g)
      (Wick.wick cu j) (Wick.wick cv j)
    simpa only [eval_wick_eq_wickMonomial] using h
  have hcast : Integrable
      (fun ω ↦ ((wickMonomial j cu (ω f) * wickMonomial j cv (ω g) : ℝ) : ℂ)) μ :=
    hpairInt.ofReal
  simpa only [Complex.ofReal_mul] using hcast

set_option maxHeartbeats 600000 in
theorem gibbsActualWickDifference_four_term_covariance
    (d N j R : ℕ) [NeZero N] (L mass : ℝ) (hL : 0 < L) (hm : 0 < mass)
    (x y : FinLatticeSites d N) :
    let T := latticeCovarianceGJ d N (L / (N : ℝ)) mass
      (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm
    let w := gibbsCoarseMask d N R
    let one : FinLatticeSites d N → ℝ := fun _ ↦ 1
    let b11 := gibbsLatticeMultiplier d N L mass (one * one)
    let b1w := gibbsLatticeMultiplier d N L mass (one * w)
    let bw1 := gibbsLatticeMultiplier d N L mass (w * one)
    let bww := gibbsLatticeMultiplier d N L mass (w * w)
    let c := (gibbsLatticeCovarianceKernel d N b11 0).re
    let cK := (gibbsLatticeCovarianceKernel d N bww 0).re
    let μ := finiteCovarianceGaussianMeasure T
    let f := gibbsMaskedSiteTest d N one
    let g := gibbsMaskedSiteTest d N w
    (∫ ω, ((wickMonomial j c (ω (f x)) -
      wickMonomial j cK (ω (g x)) : ℝ) : ℂ) *
      ((wickMonomial j c (ω (f y)) -
      wickMonomial j cK (ω (g y)) : ℝ) : ℂ) ∂μ) =
      (j.factorial : ℂ) *
        (((gibbsLatticeCovarianceKernel d N b11 (x-y)).re : ℂ) ^ j -
         ((gibbsLatticeCovarianceKernel d N b1w (x-y)).re : ℂ) ^ j -
         ((gibbsLatticeCovarianceKernel d N bw1 (x-y)).re : ℂ) ^ j +
         ((gibbsLatticeCovarianceKernel d N bww (x-y)).re : ℂ) ^ j) := by
  dsimp only
  let T := latticeCovarianceGJ d N (L / (N : ℝ)) mass
    (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm
  let w := gibbsCoarseMask d N R
  let one : FinLatticeSites d N → ℝ := fun _ ↦ 1
  let b11 := gibbsLatticeMultiplier d N L mass (one * one)
  let b1w := gibbsLatticeMultiplier d N L mass (one * w)
  let bw1 := gibbsLatticeMultiplier d N L mass (w * one)
  let bww := gibbsLatticeMultiplier d N L mass (w * w)
  let c : ℝ := (gibbsLatticeCovarianceKernel d N b11 0).re
  let cK : ℝ := (gibbsLatticeCovarianceKernel d N bww 0).re
  let μ := finiteCovarianceGaussianMeasure T
  let f : FinLatticeSites d N → FinLatticeField d N :=
    fun z ↦ gibbsMaskedSiteTest d N one z
  let g : FinLatticeSites d N → FinLatticeField d N :=
    fun z ↦ gibbsMaskedSiteTest d N w z
  have hIff (a b' : FinLatticeSites d N) : Integrable
      (fun ω ↦ (wickMonomial j c (ω (f a)) : ℂ) *
        (wickMonomial j c (ω (f b')) : ℂ)) μ := by
    simpa [f, c, b11] using gibbsActualWickPair_integrable d N j L mass hL hm
      one one a b'
  have hIfc (a b' : FinLatticeSites d N) : Integrable
      (fun ω ↦ (wickMonomial j c (ω (f a)) : ℂ) *
        (wickMonomial j cK (ω (g b')) : ℂ)) μ := by
    simpa [f, g, c, cK, b11, bww] using gibbsActualWickPair_integrable d N j L mass hL hm
      one w a b'
  have hIcf (a b' : FinLatticeSites d N) : Integrable
      (fun ω ↦ (wickMonomial j cK (ω (g a)) : ℂ) *
        (wickMonomial j c (ω (f b')) : ℂ)) μ := by
    simpa [f, g, c, cK, b11, bww] using gibbsActualWickPair_integrable d N j L mass hL hm
      w one a b'
  have hIcc (a b' : FinLatticeSites d N) : Integrable
      (fun ω ↦ (wickMonomial j cK (ω (g a)) : ℂ) *
        (wickMonomial j cK (ω (g b')) : ℂ)) μ := by
    simpa [g, cK, bww] using gibbsActualWickPair_integrable d N j L mass hL hm
      w w a b'
  have hdiff := integral_wick_difference_pairing μ
    (fun ω ↦ wickMonomial j c (ω (f x)))
    (fun ω ↦ wickMonomial j c (ω (f y)))
    (fun ω ↦ wickMonomial j cK (ω (g y)))
    (fun ω ↦ wickMonomial j cK (ω (g x)))
    (hIff x y) (hIfc x y) (hIcf x y) (hIcc x y)
  have hFF := gibbsActualWickPair_local_covariance d N j L mass hL hm
    one one (fun _ ↦ rfl) (fun _ ↦ rfl) x y
  have hFC := gibbsActualWickPair_local_covariance d N j L mass hL hm
    one w (fun _ ↦ rfl) (gibbsCoarseMask_neg d N R) x y
  have hCF := gibbsActualWickPair_local_covariance d N j L mass hL hm
    w one (gibbsCoarseMask_neg d N R) (fun _ ↦ rfl) x y
  have hCC := gibbsActualWickPair_local_covariance d N j L mass hL hm
    w w (gibbsCoarseMask_neg d N R) (gibbsCoarseMask_neg d N R) x y
  have hFF' : (∫ ω, (wickMonomial j c (ω (f x)) : ℂ) *
      (wickMonomial j c (ω (f y)) : ℂ) ∂μ) =
      (j.factorial : ℂ) *
        ((gibbsLatticeCovarianceKernel d N b11 (x-y)).re : ℂ) ^ j := by
    simpa [f, c, b11] using hFF
  have hFC' : (∫ ω, (wickMonomial j c (ω (f x)) : ℂ) *
      (wickMonomial j cK (ω (g y)) : ℂ) ∂μ) =
      (j.factorial : ℂ) *
        ((gibbsLatticeCovarianceKernel d N b1w (x-y)).re : ℂ) ^ j := by
    simpa [f, g, c, cK, b11, bww, b1w] using hFC
  have hCF' : (∫ ω, (wickMonomial j cK (ω (g x)) : ℂ) *
      (wickMonomial j c (ω (f y)) : ℂ) ∂μ) =
      (j.factorial : ℂ) *
        ((gibbsLatticeCovarianceKernel d N bw1 (x-y)).re : ℂ) ^ j := by
    simpa [f, g, c, cK, b11, bww, bw1] using hCF
  have hCC' : (∫ ω, (wickMonomial j cK (ω (g x)) : ℂ) *
      (wickMonomial j cK (ω (g y)) : ℂ) ∂μ) =
      (j.factorial : ℂ) *
        ((gibbsLatticeCovarianceKernel d N bww (x-y)).re : ℂ) ^ j := by
    simpa [g, cK, bww] using hCC
  rw [hFF', hFC', hCF', hCC'] at hdiff
  rw [hdiff]
  ring

#print axioms gibbsActualWickDifference_four_term_covariance

theorem gibbsActualWickDifference_covariance
    (d N j R : ℕ) [NeZero N] (L mass : ℝ) (hL : 0 < L) (hm : 0 < mass)
    (x y : FinLatticeSites d N) :
    let T := latticeCovarianceGJ d N (L / (N : ℝ)) mass
      (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm
    let w := gibbsCoarseMask d N R
    let one : FinLatticeSites d N → ℝ := fun _ ↦ 1
    let b := gibbsLatticeMultiplier d N L mass one
    let bK := gibbsLatticeMultiplier d N L mass w
    let c := (gibbsLatticeCovarianceKernel d N b 0).re
    let cK := (gibbsLatticeCovarianceKernel d N bK 0).re
    let μ := finiteCovarianceGaussianMeasure T
    let f := gibbsMaskedSiteTest d N one
    let g := gibbsMaskedSiteTest d N w
    (∫ ω, ((wickMonomial j c (ω (f x)) -
      wickMonomial j cK (ω (g x)) : ℝ) : ℂ) *
      ((wickMonomial j c (ω (f y)) -
      wickMonomial j cK (ω (g y)) : ℝ) : ℂ) ∂μ) =
      (j.factorial : ℂ) *
        (((gibbsLatticeCovarianceKernel d N b (x-y)).re : ℂ) ^ j -
         ((gibbsLatticeCovarianceKernel d N bK (x-y)).re : ℂ) ^ j) := by
  dsimp only
  let w := gibbsCoarseMask d N R
  let one : FinLatticeSites d N → ℝ := fun _ ↦ 1
  let b := gibbsLatticeMultiplier d N L mass one
  let bK := gibbsLatticeMultiplier d N L mass w
  have hone : one * one = one := by
    funext p
    simp [one]
  have h1w : one * w = w := by
    funext p
    simp [one]
  have hw1 : w * one = w := by
    funext p
    simp [one]
  have hww : w * w = w := by
    funext p
    rcases gibbsCoarseMask_binary d N R p with hp | hp <;> simp [w, hp]
  have hb11 : gibbsLatticeMultiplier d N L mass (one * one) = b := by
    rw [hone]
  have hb1w : gibbsLatticeMultiplier d N L mass (one * w) = bK := by
    rw [h1w]
  have hbw1 : gibbsLatticeMultiplier d N L mass (w * one) = bK := by
    rw [hw1]
  have hbww : gibbsLatticeMultiplier d N L mass (w * w) = bK := by
    rw [hww]
  have hfour := gibbsActualWickDifference_four_term_covariance d N j R L mass hL hm x y
  simp only at hfour
  rw [hb11, hb1w, hbw1, hbww] at hfour
  rw [hfour]
  ring

#print axioms gibbsActualWickDifference_covariance

set_option maxHeartbeats 600000 in
theorem gibbsActualWickDifference_fourier_coefficient_second_moment
    (d N j R : ℕ) [NeZero N] (L mass : ℝ) (hL : 0 < L) (hm : 0 < mass)
    (q : FinLatticeSites d N) :
    let T := latticeCovarianceGJ d N (L / (N : ℝ)) mass
      (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm
    let w := gibbsCoarseMask d N R
    let one : FinLatticeSites d N → ℝ := fun _ ↦ 1
    let b := gibbsLatticeMultiplier d N L mass one
    let bK := gibbsLatticeMultiplier d N L mass w
    let c := (gibbsLatticeCovarianceKernel d N b 0).re
    let cK := (gibbsLatticeCovarianceKernel d N bK 0).re
    let μ := finiteCovarianceGaussianMeasure T
    let f := gibbsMaskedSiteTest d N one
    let g := gibbsMaskedSiteTest d N w
    let D : FinLatticeSites d N → WeakDual ℝ (FinLatticeField d N) → ℝ :=
      fun x ω ↦ wickMonomial j c (ω (f x)) - wickMonomial j cK (ω (g x))
    (∫ ω, (∑ x : FinLatticeSites d N,
      periodicFourierCharacter d N (-q) x * (D x ω : ℂ)) *
      star (∑ y : FinLatticeSites d N,
        periodicFourierCharacter d N (-q) y * (D y ω : ℂ)) ∂μ) =
      (j.factorial : ℂ) * (N : ℂ) ^ (2*d) *
        ((∑ p : Fin j → FinLatticeSites d N,
          if (∑ i, p i) = q then ∏ i, b (p i) else 0) -
         (∑ p : Fin j → FinLatticeSites d N,
          if (∑ i, p i) = q then ∏ i, bK (p i) else 0)) := by
  dsimp only
  let T := latticeCovarianceGJ d N (L / (N : ℝ)) mass
    (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm
  let w := gibbsCoarseMask d N R
  let one : FinLatticeSites d N → ℝ := fun _ ↦ 1
  let b := gibbsLatticeMultiplier d N L mass one
  let bK := gibbsLatticeMultiplier d N L mass w
  let c : ℝ := (gibbsLatticeCovarianceKernel d N b 0).re
  let cK : ℝ := (gibbsLatticeCovarianceKernel d N bK 0).re
  let μ := finiteCovarianceGaussianMeasure T
  let f : FinLatticeSites d N → FinLatticeField d N :=
    fun x ↦ gibbsMaskedSiteTest d N one x
  let g : FinLatticeSites d N → FinLatticeField d N :=
    fun x ↦ gibbsMaskedSiteTest d N w x
  let F (x : FinLatticeSites d N) (ω : WeakDual ℝ (FinLatticeField d N)) :=
    wickMonomial j c (ω (f x))
  let C (x : FinLatticeSites d N) (ω : WeakDual ℝ (FinLatticeField d N)) :=
    wickMonomial j cK (ω (g x))
  let D (x : FinLatticeSites d N) (ω : WeakDual ℝ (FinLatticeField d N)) :=
    F x ω - C x ω
  have hI (x y : FinLatticeSites d N) : Integrable
      (fun ω ↦ (D x ω : ℂ) * (D y ω : ℂ)) μ := by
    have hFF := gibbsActualWickPair_integrable d N j L mass hL hm one one x y
    have hFC := gibbsActualWickPair_integrable d N j L mass hL hm one w x y
    have hCF := gibbsActualWickPair_integrable d N j L mass hL hm w one x y
    have hCC := gibbsActualWickPair_integrable d N j L mass hL hm w w x y
    have hone : one * one = one := by
      funext p
      simp [one]
    have h1w : one * w = w := by
      funext p
      simp [one]
    have hw1 : w * one = w := by
      funext p
      simp [one]
    have hww : w * w = w := by
      funext p
      rcases gibbsCoarseMask_binary d N R p with hp | hp <;> simp [w, hp]
    have hFF' : Integrable (fun ω ↦ (F x ω : ℂ) * (F y ω : ℂ)) μ := by
      simpa [F, f, c, b, hone] using hFF
    have hFC' : Integrable (fun ω ↦ (F x ω : ℂ) * (C y ω : ℂ)) μ := by
      simpa [F, C, f, g, c, cK, b, bK, hone, hww] using hFC
    have hCF' : Integrable (fun ω ↦ (C x ω : ℂ) * (F y ω : ℂ)) μ := by
      simpa [F, C, f, g, c, cK, b, bK, hone, hww] using hCF
    have hCC' : Integrable (fun ω ↦ (C x ω : ℂ) * (C y ω : ℂ)) μ := by
      simpa [C, g, cK, bK, hww] using hCC
    have hA := hFF'.sub hFC'
    have hB := hCF'.sub hCC'
    have hAB := hA.sub hB
    have hExpanded : Integrable
        (fun ω ↦ ((F x ω : ℂ) * (F y ω : ℂ) -
          (F x ω : ℂ) * (C y ω : ℂ)) -
          ((C x ω : ℂ) * (F y ω : ℂ) -
          (C x ω : ℂ) * (C y ω : ℂ))) μ := hAB
    have hEq (ω : WeakDual ℝ (FinLatticeField d N)) :
        (D x ω : ℂ) * (D y ω : ℂ) =
          ((F x ω : ℂ) * (F y ω : ℂ) -
            (F x ω : ℂ) * (C y ω : ℂ)) -
            ((C x ω : ℂ) * (F y ω : ℂ) -
            (C x ω : ℂ) * (C y ω : ℂ)) := by
      simp only [D]
      push_cast
      ring
    exact hExpanded.congr
      (Filter.Eventually.of_forall fun ω ↦ (hEq ω).symm)
  have hD (x y : FinLatticeSites d N) :
      (∫ ω, (D x ω : ℂ) * (D y ω : ℂ) ∂μ) =
        (j.factorial : ℂ) *
          ((∑ p, b p * periodicFourierCharacter d N p (x-y)) ^ j -
           (∑ p, bK p * periodicFourierCharacter d N p (x-y)) ^ j) := by
    have hcov := gibbsActualWickDifference_covariance d N j R L mass hL hm x y
    simp only at hcov
    have hfull : (∑ p, b p * periodicFourierCharacter d N p (x-y)) =
        ((gibbsLatticeCovarianceKernel d N b (x-y)).re : ℂ) := by
      rw [← gibbsLatticeCovarianceKernel_real d N L mass one (fun _ ↦ rfl) (x-y)]
      rfl
    have hcoarse : (∑ p, bK p * periodicFourierCharacter d N p (x-y)) =
        ((gibbsLatticeCovarianceKernel d N bK (x-y)).re : ℂ) := by
      rw [← gibbsLatticeCovarianceKernel_real d N L mass w
        (gibbsCoarseMask_neg d N R) (x-y)]
      rfl
    rw [← hfull, ← hcoarse] at hcov
    simpa [F, C, D, f, g, c, cK, μ, b, bK, T] using hcov
  exact gibbsWickFourier_error_second_moment_of_covariance μ d N j D b bK q hI hD

#print axioms gibbsActualWickDifference_fourier_coefficient_second_moment


theorem gibbsActualWickFourier_coefficient_second_moment
    (d N j : ℕ) [NeZero N] (L mass : ℝ) (hL : 0 < L) (hm : 0 < mass)
    (q : FinLatticeSites d N) :
    let T := latticeCovarianceGJ d N (L / (N : ℝ)) mass
      (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm
    let f := gibbsMaskedSiteTest d N (fun _ ↦ 1)
    let b := gibbsLatticeMultiplier d N L mass (fun _ ↦ 1)
    let c := (∑ p, b p).re
    let μ := finiteCovarianceGaussianMeasure T
    (∫ ω, (∑ x : FinLatticeSites d N,
      periodicFourierCharacter d N (-q) x *
        (wickMonomial j c (ω (f x)) : ℂ)) *
      star (∑ y : FinLatticeSites d N,
        periodicFourierCharacter d N (-q) y *
          (wickMonomial j c (ω (f y)) : ℂ)) ∂μ) =
      (j.factorial : ℂ) * (N : ℂ) ^ (2*d) *
        (∑ p : Fin j → FinLatticeSites d N,
          if (∑ i, p i) = q then ∏ i, b (p i) else 0) := by
  dsimp only
  let T := latticeCovarianceGJ d N (L / (N : ℝ)) mass (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm
  let b : FinLatticeSites d N → ℂ := gibbsLatticeMultiplier d N L mass 1
  let c : ℝ := (∑ p, b p).re
  let f : FinLatticeSites d N → FinLatticeField d N :=
    fun x ↦ gibbsMaskedSiteTest d N 1 x
  let μ := finiteCovarianceGaussianMeasure T
  have hb (p : FinLatticeSites d N) : b (-p) = b p := by
    simp [b, gibbsLatticeMultiplier, fixedVolumeMassSymbol_neg]
  have hreal (z : FinLatticeSites d N) :
      gibbsLatticeCovarianceKernel d N b z =
        ((gibbsLatticeCovarianceKernel d N b z).re : ℂ) := by
    simpa [b] using gibbsLatticeCovarianceKernel_real d N L mass 1 (fun _ ↦ rfl) z
  have hcross (x y : FinLatticeSites d N) :
      ⟪T (f x), T (f y)⟫ =
        (gibbsLatticeCovarianceKernel d N b (x-y)).re := by
    simpa [f, b] using gibbsMaskedSiteTest_covariance_kernel d N L mass hL hm
      1 1 (fun _ ↦ rfl) (fun _ ↦ rfl) x y
  have hdiag (x : FinLatticeSites d N) : ⟪T (f x), T (f x)⟫ = c := by
    rw [hcross]
    simp [c, gibbsLatticeCovarianceKernel, periodicFourierCharacter_zero]
  have hW (x y : FinLatticeSites d N) :
      (∫ ω, (wickMonomial j c (ω (f x)) : ℂ) *
        (wickMonomial j c (ω (f y)) : ℂ) ∂μ) =
      (j.factorial : ℂ) *
        (∑ p, b p * periodicFourierCharacter d N p (x-y)) ^ j := by
    have hp := finiteCovarianceGaussianMeasure_wick_pairing T (f x) (f y) j j
    rw [hdiag x, hdiag y, if_pos rfl] at hp
    have hpairInt : Integrable
        (fun ω ↦ wickMonomial j c (ω (f x)) * wickMonomial j c (ω (f y))) μ := by
      have h := gibbs_gaussian_polynomial_pair_integrable
        (finiteCovarianceGaussianMeasure_eval_hasGaussianLaw T (f x))
        (finiteCovarianceGaussianMeasure_eval_hasGaussianLaw T (f y))
        (Wick.wick c j) (Wick.wick c j)
      simpa only [eval_wick_eq_wickMonomial] using h
    have hpair : (∫ ω, (wickMonomial j c (ω (f x)) : ℂ) *
        (wickMonomial j c (ω (f y)) : ℂ) ∂μ) =
        ((∫ ω, wickMonomial j c (ω (f x)) *
          wickMonomial j c (ω (f y)) ∂μ : ℝ) : ℂ) := by
      symm
      rw [← integral_complex_ofReal]
      apply integral_congr_ae
      filter_upwards with ω
      simp only [Complex.ofReal_mul]
    have hkernel : (∑ p, b p * periodicFourierCharacter d N p (x-y)) =
        ((gibbsLatticeCovarianceKernel d N b (x-y)).re : ℂ) := by
      rw [← hreal (x-y)]
      rfl
    rw [hpair, hp, hcross, hkernel]
    push_cast
    ring
  have hI (x y : FinLatticeSites d N) : Integrable
      (fun ω ↦ (wickMonomial j c (ω (f x)) : ℂ) *
        (wickMonomial j c (ω (f y)) : ℂ)) μ := by
    have hpairInt : Integrable
        (fun ω ↦ wickMonomial j c (ω (f x)) *
          wickMonomial j c (ω (f y))) μ := by
      have h := gibbs_gaussian_polynomial_pair_integrable
        (finiteCovarianceGaussianMeasure_eval_hasGaussianLaw T (f x))
        (finiteCovarianceGaussianMeasure_eval_hasGaussianLaw T (f y))
        (Wick.wick c j) (Wick.wick c j)
      simpa only [eval_wick_eq_wickMonomial] using h
    have hcast : Integrable
        (fun ω ↦ ((wickMonomial j c (ω (f x)) *
          wickMonomial j c (ω (f y)) : ℝ) : ℂ)) μ := hpairInt.ofReal
    simpa only [Complex.ofReal_mul] using hcast
  exact gibbsWickFourier_coefficient_second_moment μ d N j
    (fun x ω ↦ wickMonomial j c (ω (f x))) b q hI hW

#print axioms gibbsActualWickFourier_coefficient_second_moment

theorem gibbsActualWickFourier_coarse_coefficient_second_moment
    (d N j R : ℕ) [NeZero N] (L mass : ℝ) (hL : 0 < L) (hm : 0 < mass)
    (q : FinLatticeSites d N) :
    let T := latticeCovarianceGJ d N (L / (N : ℝ)) mass
      (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm
    let w := gibbsCoarseMask d N R
    let g := gibbsMaskedSiteTest d N w
    let bK := gibbsLatticeMultiplier d N L mass w
    let cK := (∑ p, bK p).re
    let μ := finiteCovarianceGaussianMeasure T
    (∫ ω, (∑ x : FinLatticeSites d N,
      periodicFourierCharacter d N (-q) x *
        (wickMonomial j cK (ω (g x)) : ℂ)) *
      star (∑ y : FinLatticeSites d N,
        periodicFourierCharacter d N (-q) y *
          (wickMonomial j cK (ω (g y)) : ℂ)) ∂μ) =
      (j.factorial : ℂ) * (N : ℂ) ^ (2*d) *
        (∑ p : Fin j → FinLatticeSites d N,
          if (∑ i, p i) = q then ∏ i, bK (p i) else 0) := by
  dsimp only
  let T := latticeCovarianceGJ d N (L / (N : ℝ)) mass
    (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm
  let w := gibbsCoarseMask d N R
  let bK : FinLatticeSites d N → ℂ := gibbsLatticeMultiplier d N L mass w
  let cK : ℝ := (∑ p, bK p).re
  let g : FinLatticeSites d N → FinLatticeField d N :=
    fun x ↦ gibbsMaskedSiteTest d N w x
  let μ := finiteCovarianceGaussianMeasure T
  have hw := gibbsCoarseMask_neg d N R
  have hbinary := gibbsCoarseMask_binary d N R
  have hsq : w * w = w := by
    funext p
    rcases hbinary p with hp | hp <;> simp [show w p = _ from hp]
  have hreal (z : FinLatticeSites d N) :
      gibbsLatticeCovarianceKernel d N bK z =
        ((gibbsLatticeCovarianceKernel d N bK z).re : ℂ) := by
    simpa [bK] using gibbsLatticeCovarianceKernel_real d N L mass w hw z
  have hcross (x y : FinLatticeSites d N) :
      ⟪T (g x), T (g y)⟫ =
        (gibbsLatticeCovarianceKernel d N bK (x-y)).re := by
    have h := gibbsMaskedSiteTest_covariance_kernel d N L mass hL hm
      w w hw hw x y
    rw [show w * w = w from hsq] at h
    simpa [g, bK] using h
  have hdiag (x : FinLatticeSites d N) : ⟪T (g x), T (g x)⟫ = cK := by
    rw [hcross]
    simp [cK, gibbsLatticeCovarianceKernel, periodicFourierCharacter_zero]
  have hI (x y : FinLatticeSites d N) : Integrable
      (fun ω ↦ (wickMonomial j cK (ω (g x)) : ℂ) *
        (wickMonomial j cK (ω (g y)) : ℂ)) μ := by
    have hpairInt : Integrable
        (fun ω ↦ wickMonomial j cK (ω (g x)) *
          wickMonomial j cK (ω (g y))) μ := by
      have h := gibbs_gaussian_polynomial_pair_integrable
        (finiteCovarianceGaussianMeasure_eval_hasGaussianLaw T (g x))
        (finiteCovarianceGaussianMeasure_eval_hasGaussianLaw T (g y))
        (Wick.wick cK j) (Wick.wick cK j)
      simpa only [eval_wick_eq_wickMonomial] using h
    have hcast : Integrable
        (fun ω ↦ ((wickMonomial j cK (ω (g x)) *
          wickMonomial j cK (ω (g y)) : ℝ) : ℂ)) μ := hpairInt.ofReal
    simpa only [Complex.ofReal_mul] using hcast
  have hW (x y : FinLatticeSites d N) :
      (∫ ω, (wickMonomial j cK (ω (g x)) : ℂ) *
        (wickMonomial j cK (ω (g y)) : ℂ) ∂μ) =
      (j.factorial : ℂ) *
        (∑ p, bK p * periodicFourierCharacter d N p (x-y)) ^ j := by
    have hp := finiteCovarianceGaussianMeasure_wick_pairing T (g x) (g y) j j
    rw [hdiag x, hdiag y, if_pos rfl] at hp
    have hpair : (∫ ω, (wickMonomial j cK (ω (g x)) : ℂ) *
        (wickMonomial j cK (ω (g y)) : ℂ) ∂μ) =
        ((∫ ω, wickMonomial j cK (ω (g x)) *
          wickMonomial j cK (ω (g y)) ∂μ : ℝ) : ℂ) := by
      symm
      rw [← integral_complex_ofReal]
      apply integral_congr_ae
      filter_upwards with ω
      simp only [Complex.ofReal_mul]
    have hkernel :
        (∑ p, bK p * periodicFourierCharacter d N p (x-y)) =
          ((gibbsLatticeCovarianceKernel d N bK (x-y)).re : ℂ) := by
      rw [← hreal (x-y)]
      rfl
    rw [hpair, hp, hcross, hkernel]
    push_cast
    ring
  exact gibbsWickFourier_coefficient_second_moment μ d N j
    (fun x ω ↦ wickMonomial j cK (ω (g x))) bK q hI hW

#print axioms gibbsActualWickFourier_coarse_coefficient_second_moment

theorem gibbsActualWickFourier_coarse_cross_coefficient_second_moment
    (d N j R : ℕ) [NeZero N] (L mass : ℝ) (hL : 0 < L) (hm : 0 < mass)
    (q : FinLatticeSites d N) :
    let T := latticeCovarianceGJ d N (L / (N : ℝ)) mass
      (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm
    let w := gibbsCoarseMask d N R
    let f := gibbsMaskedSiteTest d N (fun _ ↦ 1)
    let g := gibbsMaskedSiteTest d N w
    let bK := gibbsLatticeMultiplier d N L mass w
    let c := (gibbsLatticeCovarianceKernel d N
      (gibbsLatticeMultiplier d N L mass 1) 0).re
    let cK := (gibbsLatticeCovarianceKernel d N bK 0).re
    let μ := finiteCovarianceGaussianMeasure T
    (∫ ω, (∑ x : FinLatticeSites d N,
      periodicFourierCharacter d N (-q) x *
        (wickMonomial j c (ω (f x)) : ℂ)) *
      star (∑ y : FinLatticeSites d N,
        periodicFourierCharacter d N (-q) y *
          (wickMonomial j cK (ω (g y)) : ℂ)) ∂μ) =
      (j.factorial : ℂ) * (N : ℂ) ^ (2*d) *
        (∑ p : Fin j → FinLatticeSites d N,
          if (∑ i, p i) = q then ∏ i, bK (p i) else 0) := by
  dsimp only
  let T := latticeCovarianceGJ d N (L / (N : ℝ)) mass
    (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm
  let w := gibbsCoarseMask d N R
  let bK : FinLatticeSites d N → ℂ := gibbsLatticeMultiplier d N L mass w
  let c : ℝ := (gibbsLatticeCovarianceKernel d N
    (gibbsLatticeMultiplier d N L mass 1) 0).re
  let cK : ℝ := (gibbsLatticeCovarianceKernel d N bK 0).re
  let f : FinLatticeSites d N → FinLatticeField d N :=
    fun x ↦ gibbsMaskedSiteTest d N 1 x
  let g : FinLatticeSites d N → FinLatticeField d N :=
    fun x ↦ gibbsMaskedSiteTest d N w x
  let μ := finiteCovarianceGaussianMeasure T
  have hw := gibbsCoarseMask_neg d N R
  have hcross (x y : FinLatticeSites d N) :
      ⟪T (f x), T (g y)⟫ =
        (gibbsLatticeCovarianceKernel d N bK (x-y)).re := by
    simpa [f, g, bK] using gibbsMaskedSiteTest_covariance_kernel d N L mass hL hm
      1 w (fun _ ↦ rfl) hw x y
  have hdiagF (x : FinLatticeSites d N) : ⟪T (f x), T (f x)⟫ = c := by
    have h := gibbsMaskedSiteTest_covariance_kernel d N L mass hL hm
      1 1 (fun _ ↦ rfl) (fun _ ↦ rfl) x x
    simpa [f, c, gibbsLatticeCovarianceKernel, periodicFourierCharacter_zero] using h
  have hdiagG (y : FinLatticeSites d N) : ⟪T (g y), T (g y)⟫ = cK := by
    have h := gibbsMaskedSiteTest_covariance_kernel d N L mass hL hm
      w w hw hw y y
    rw [show w * w = w from by
      funext p
      rcases gibbsCoarseMask_binary d N R p with hp | hp <;>
        simp [show w p = _ from hp]] at h
    simpa [g, bK, cK] using h
  have hI (x y : FinLatticeSites d N) : Integrable
      (fun ω ↦ (wickMonomial j c (ω (f x)) : ℂ) *
        (wickMonomial j cK (ω (g y)) : ℂ)) μ := by
    have hpairInt : Integrable
        (fun ω ↦ wickMonomial j c (ω (f x)) *
          wickMonomial j cK (ω (g y))) μ := by
      have h := gibbs_gaussian_polynomial_pair_integrable
        (finiteCovarianceGaussianMeasure_eval_hasGaussianLaw T (f x))
        (finiteCovarianceGaussianMeasure_eval_hasGaussianLaw T (g y))
        (Wick.wick c j) (Wick.wick cK j)
      simpa only [eval_wick_eq_wickMonomial] using h
    have hcast : Integrable
        (fun ω ↦ ((wickMonomial j c (ω (f x)) *
          wickMonomial j cK (ω (g y)) : ℝ) : ℂ)) μ := hpairInt.ofReal
    simpa only [Complex.ofReal_mul] using hcast
  have hW (x y : FinLatticeSites d N) :
      (∫ ω, (wickMonomial j c (ω (f x)) : ℂ) *
        (wickMonomial j cK (ω (g y)) : ℂ) ∂μ) =
      (j.factorial : ℂ) *
        (∑ p, bK p * periodicFourierCharacter d N p (x-y)) ^ j := by
    have hp := finiteCovarianceGaussianMeasure_wick_pairing T (f x) (g y) j j
    rw [hdiagF x, hdiagG y, if_pos rfl] at hp
    have hpair : (∫ ω, (wickMonomial j c (ω (f x)) : ℂ) *
        (wickMonomial j cK (ω (g y)) : ℂ) ∂μ) =
        ((∫ ω, wickMonomial j c (ω (f x)) *
          wickMonomial j cK (ω (g y)) ∂μ : ℝ) : ℂ) := by
      symm
      rw [← integral_complex_ofReal]
      apply integral_congr_ae
      filter_upwards with ω
      simp only [Complex.ofReal_mul]
    have hkernel :
        (∑ p, bK p * periodicFourierCharacter d N p (x-y)) =
          ((gibbsLatticeCovarianceKernel d N bK (x-y)).re : ℂ) := by
      rw [← gibbsLatticeCovarianceKernel_real d N L mass w hw (x-y)]
      rfl
    rw [hpair, hp, hcross, hkernel]
    push_cast
    ring
  exact gibbsWickFourier_cross_coefficient_second_moment μ d N j
    (fun x ω ↦ wickMonomial j c (ω (f x)))
    (fun y ω ↦ wickMonomial j cK (ω (g y))) bK q hI hW

#print axioms gibbsActualWickFourier_coarse_cross_coefficient_second_moment
end Pphi2Clean.UpstreamLattice
