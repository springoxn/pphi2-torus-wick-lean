import AImathPPhi2Clean.GibbsMaskedSiteTest
import AImathPPhi2Clean.PeriodicFourierCovarianceLimit

noncomputable section
namespace Pphi2Clean.UpstreamLattice
open Pphi2Clean.Continuum MeasureTheory

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

/-- The square cutoff used for the coarse energy, with the full field at small grids. -/
def gibbsCoarseMask (d N R : ℕ) [NeZero N] (p : FinLatticeSites d N) : ℝ :=
  if N ≤ 4 * R ∨ periodicFrequencyRadius d N p ≤ R then 1 else 0

private theorem radius_neg (d N : ℕ) [NeZero N] (p : FinLatticeSites d N) :
    periodicFrequencyRadius d N (-p) = periodicFrequencyRadius d N p := by
  unfold periodicFrequencyRadius
  congr 1
  funext i
  change min (-(p i)).val (N - (-(p i)).val) = _
  by_cases hz : p i = 0
  · simp [hz]
  · letI : NeZero (p i) := ⟨hz⟩
    rw [ZMod.val_neg_of_ne_zero, Nat.sub_sub_self (ZMod.val_lt (p i)).le, min_comm]

theorem gibbsCoarseMask_neg (d N R : ℕ) [NeZero N] (p : FinLatticeSites d N) :
    gibbsCoarseMask d N R (-p) = gibbsCoarseMask d N R p := by
  simp [gibbsCoarseMask, radius_neg]

theorem gibbsCoarseMask_binary (d N R : ℕ) [NeZero N] (p : FinLatticeSites d N) :
    gibbsCoarseMask d N R p = 0 ∨ gibbsCoarseMask d N R p = 1 := by
  unfold gibbsCoarseMask
  split <;> simp

theorem gibbsMaskedSiteTest_one (d N : ℕ) [NeZero N] (x : FinLatticeSites d N) :
    gibbsMaskedSiteTest d N (fun _ ↦ 1) x = fun y ↦ if y = x then 1 else 0 := by
  classical
  let f : FinLatticeSites d N → ℂ := fun y ↦ if y = x then 1 else 0
  have hf (p : FinLatticeSites d N) : finiteFourierCoefficient d N f p =
      periodicFourierCharacter d N (-p) x := by
    simp [finiteFourierCoefficient, f, ite_mul]
  let g : FinLatticeSites d N → ℂ := fun y ↦ (gibbsMaskedSiteTest d N (fun _ ↦ 1) x y : ℂ)
  have hg (p : FinLatticeSites d N) : finiteFourierCoefficient d N g p =
      finiteFourierCoefficient d N f p := by
    rw [hf, gibbsMaskedSiteTest_fourier d N _ (fun _ ↦ rfl)]
    simp
  funext y
  have h : g y = f y := by rw [← finiteFourier_inversion d N g y, ← finiteFourier_inversion d N f y]; simp_rw [hg]
  simpa [g, f, apply_ite Complex.re] using congrArg Complex.re h

/-- Physical normalization of the massive residue multiplier with one spectral mask. -/
def gibbsLatticeMultiplier (d N : ℕ) [NeZero N] (L mass : ℝ)
    (w : FinLatticeSites d N → ℝ) (p : FinLatticeSites d N) : ℂ :=
  (L : ℂ)⁻¹ ^ d * ((w p : ℂ) / fixedVolumeMassSymbol d N L mass p)

def gibbsLatticeCovarianceKernel (d N : ℕ) [NeZero N] (b : FinLatticeSites d N → ℂ)
    (z : FinLatticeSites d N) : ℂ := ∑ p, b p * periodicFourierCharacter d N p z

theorem gibbsLatticeCovarianceKernel_real (d N : ℕ) [NeZero N] (L mass : ℝ)
    (w : FinLatticeSites d N → ℝ) (hw : ∀ p, w (-p) = w p) (z : FinLatticeSites d N) :
    let k := gibbsLatticeCovarianceKernel d N (gibbsLatticeMultiplier d N L mass w) z
    k = (k.re : ℂ) := by
  dsimp only
  let b := gibbsLatticeMultiplier d N L mass w
  have hr (p : FinLatticeSites d N) : star (b p) = b p := by
    simp [b, gibbsLatticeMultiplier, fixedVolumeMassSymbol_eq_real]
  have he (p : FinLatticeSites d N) : b (-p) = b p := by
    simp [b, gibbsLatticeMultiplier, fixedVolumeMassSymbol_neg, hw]
  have h : star (gibbsLatticeCovarianceKernel d N b z) = gibbsLatticeCovarianceKernel d N b z := by
    unfold gibbsLatticeCovarianceKernel
    simp only [star_sum, star_mul, periodicFourierCharacter_star, hr]
    simpa only [Equiv.neg_apply, he, mul_comm] using
      Equiv.sum_comp (Equiv.neg (FinLatticeSites d N)) (fun p ↦ b p * periodicFourierCharacter d N p z)
  change gibbsLatticeCovarianceKernel d N b z = _
  have hi := congrArg Complex.im h
  rw [Complex.star_def, Complex.conj_im] at hi
  apply Complex.ext
  · rfl
  · change (gibbsLatticeCovarianceKernel d N b z).im = 0
    linarith

theorem gibbsMaskedSiteTest_covariance_kernel (d N : ℕ) [NeZero N] (L mass : ℝ)
    (hL : 0 < L) (hm : 0 < mass) (u v : FinLatticeSites d N → ℝ)
    (hu : ∀ p, u (-p) = u p) (hv : ∀ p, v (-p) = v p) (x y : FinLatticeSites d N) :
    let T := latticeCovarianceGJ d N (L / (N : ℝ)) mass
      (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm
    ⟪T (gibbsMaskedSiteTest d N u x), T (gibbsMaskedSiteTest d N v y)⟫ =
      (gibbsLatticeCovarianceKernel d N (gibbsLatticeMultiplier d N L mass (u * v)) (x-y)).re := by
  dsimp only
  rw [gibbsMaskedSiteTest_covariance d N _ _ _ _ u v hu hv]
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  have hs : (((((L / (N : ℝ)) ^ d : ℝ)⁻¹ : ℝ) : ℂ)) * (N : ℂ)⁻¹ ^ d =
      (L : ℂ)⁻¹ ^ d := by
    push_cast
    rw [← inv_pow, ← mul_pow, ← mul_inv, div_mul_cancel₀ _ hn]
  unfold gibbsLatticeCovarianceKernel gibbsLatticeMultiplier
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [← Complex.re_ofReal_mul, ← mul_assoc, hs]
  congr 2
  apply Finset.sum_congr rfl
  intro p _
  have hp : periodicFourierCharacter d N p x * periodicFourierCharacter d N (-p) y =
      periodicFourierCharacter d N p (x-y) := by
    unfold periodicFourierCharacter
    rw [← AddChar.map_add_eq_mul, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp [sub_eq_add_neg, mul_add]
  rw [hp, Pi.mul_apply, Complex.ofReal_mul]
  rfl

#print axioms gibbsMaskedSiteTest_one
#print axioms gibbsMaskedSiteTest_covariance_kernel

/-- Exact homogeneous Wick energy error for the actual massive periodic
Gaussian and its sharp cutoff, including aliases on the residue group. -/
theorem gibbsActualLatticeEnergy_error (d N j R : ℕ) [NeZero N]
    (L mass : ℝ) (hL : 0 < L) (hm : 0 < mass) :
    let T := latticeCovarianceGJ d N (L / (N : ℝ)) mass
      (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm
    let f := gibbsMaskedSiteTest d N (fun _ ↦ 1)
    let g := gibbsMaskedSiteTest d N (gibbsCoarseMask d N R)
    let b := gibbsLatticeMultiplier d N L mass (fun _ ↦ 1)
    let bK := gibbsLatticeMultiplier d N L mass (gibbsCoarseMask d N R)
    let c := (gibbsLatticeCovarianceKernel d N b 0).re
    let cK := (gibbsLatticeCovarianceKernel d N bK 0).re
    (∫ ω, ((L / (N : ℝ)) ^ d * ∑ x,
      (wickMonomial j c (ω (f x)) - wickMonomial j cK (ω (g x)))) ^ 2
      ∂finiteCovarianceGaussianMeasure T) =
      L ^ (2*d) * (j.factorial : ℝ) *
        ((gibbsResidueSum d N j b).re - (gibbsResidueSum d N j bK).re) := by
  dsimp only
  let w := gibbsCoarseMask d N R
  have hw := gibbsCoarseMask_neg d N R
  have hi := gibbsCoarseMask_binary d N R
  have hsq : w * w = w := by
    funext p
    change w p * w p = w p
    rcases hi p with h | h <;> simp [show w p = _ from h]
  have hff (x y : FinLatticeSites d N) :=
    gibbsMaskedSiteTest_covariance_kernel d N L mass hL hm 1 1 (fun _ ↦ rfl) (fun _ ↦ rfl) x y
  have hgg (x y : FinLatticeSites d N) :=
    gibbsMaskedSiteTest_covariance_kernel d N L mass hL hm w w hw hw x y
  simp only [one_mul] at hff
  simp only [hsq] at hgg
  have hn := gibbsMaskedSiteTest_nested d N (L / (N : ℝ)) mass
    (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm w hw hi
  apply gibbsWickEnergy_error_eq_residue_of_covariance _ d N j L _ _ _ _ _ _
    (fun z ↦ (gibbsLatticeCovarianceKernel d N (gibbsLatticeMultiplier d N L mass 1) z).re)
    (fun z ↦ (gibbsLatticeCovarianceKernel d N (gibbsLatticeMultiplier d N L mass w) z).re)
    (gibbsLatticeCovarianceKernel_real d N L mass 1 (fun _ ↦ rfl)) (gibbsLatticeCovarianceKernel_real d N L mass w hw)
  · intro x
    simpa only [sub_self, Pi.one_def] using hff x x
  · intro x
    simpa only [sub_self] using hgg x x
  · exact hff
  · exact fun x y ↦ (hn x y).1.trans (hgg x y)
  · exact fun x y ↦ (hn x y).2.trans (hgg x y)
  · exact hgg

#print axioms gibbsActualLatticeEnergy_error


/-- Public form of the exact error, with the point variances as spectral sums. -/
theorem gibbsActualLatticeEnergy_error_sums (d N j R : ℕ) [NeZero N]
    (L mass : ℝ) (hL : 0 < L) (hm : 0 < mass) :
    let T := latticeCovarianceGJ d N (L / (N : ℝ)) mass
      (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm
    let f := gibbsMaskedSiteTest d N (fun _ ↦ 1)
    let g := gibbsMaskedSiteTest d N (gibbsCoarseMask d N R)
    let b := gibbsLatticeMultiplier d N L mass (fun _ ↦ 1)
    let bK := gibbsLatticeMultiplier d N L mass (gibbsCoarseMask d N R)
    let c := (∑ p, b p).re
    let cK := (∑ p, bK p).re
    (∫ ω, ((L / (N : ℝ)) ^ d * ∑ x,
      (wickMonomial j c (ω (f x)) - wickMonomial j cK (ω (g x)))) ^ 2
      ∂finiteCovarianceGaussianMeasure T) =
      L ^ (2*d) * (j.factorial : ℝ) *
        ((gibbsResidueSum d N j b).re - (gibbsResidueSum d N j bK).re) := by
  simpa only [gibbsLatticeCovarianceKernel, periodicFourierCharacter_zero, mul_one] using
    gibbsActualLatticeEnergy_error d N j R L mass hL hm

end Pphi2Clean.UpstreamLattice
