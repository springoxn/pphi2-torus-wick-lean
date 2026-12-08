import AImathPPhi2Clean.GibbsWickFactorialBudget
import AImathPPhi2Clean.GibbsWickActualWeightedMomentBound
import AImathPPhi2Clean.GibbsActualWickFullCarrierBudget
import AImathPPhi2Clean.GibbsActualMeasureLimit

noncomputable section
open MeasureTheory
open scoped NNReal
namespace Pphi2Clean.UpstreamLattice
open Pphi2Clean.Continuum

private theorem explicitYoungExponents (j : ℕ) (hj : 0 < j) (s : ℝ) (hs : 0 < s) :
    let u := 1 + min 1 s / (4 * (j : ℝ))
    ∃ q : ℝ, ∃ p : ℕ → ℝ, 1 < u ∧ 1 < q ∧ p 0 = u ∧ 4 ≤ s * q ∧
      (p (j-1))⁻¹ + q⁻¹ = 1 ∧
      (∀ k, k < j-1 → 1 < p k ∧ p k < p (k+1) ∧ u < p (k+1) ∧
        (p k)⁻¹ + u⁻¹ = 1 + (p (k+1))⁻¹) := by
  dsimp only
  let a : ℝ := min 1 s
  let d : ℝ := a / (4 * (j : ℝ))
  let u : ℝ := 1 + d
  let t : ℝ := d / u
  let b (k : ℕ) : ℝ := 1 - ((k : ℝ) + 1) * t
  let p (k : ℕ) : ℝ := (b k)⁻¹
  let q : ℝ := u / ((j : ℝ) * d)
  have ha : 0 < a := lt_min zero_lt_one hs
  have ha1 : a ≤ 1 := min_le_left ..
  have has : a ≤ s := min_le_right ..
  have hjr : 0 < (j : ℝ) := by exact_mod_cast hj
  have hd : 0 < d := by dsimp [d]; positivity
  have hu : 1 < u := by dsimp [u]; linarith
  have hu0 : 0 < u := by linarith
  have ht : 0 < t := div_pos hd hu0
  have hjd : (j : ℝ) * d = a / 4 := by dsimp [d]; field_simp
  have hjt : (j : ℝ) * t < 1 := by
    dsimp [t]
    rw [← mul_div_assoc, hjd]
    exact (div_lt_one hu0).2 (by linarith)
  have hq : 1 < q := by
    dsimp [q]
    apply (lt_div_iff₀ (mul_pos hjr hd)).2
    rw [hjd, one_mul]
    linarith
  have hsq : 4 ≤ s * q := by
    dsimp [q]
    rw [hjd, ← mul_div_assoc]
    apply (le_div_iff₀ (by positivity : 0 < a / 4)).2
    have hsu : s ≤ s * u := by nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hu.le)]
    linarith
  have hb0 : b 0 = u⁻¹ := by
    simp only [b, Nat.cast_zero, zero_add, one_mul, t]
    field_simp
    dsimp [u]
    ring
  have hpos (k : ℕ) (hk : k + 1 ≤ j) : 0 < b k := by
    have hkr : (k : ℝ) + 1 ≤ j := by exact_mod_cast hk
    dsimp [b]
    linarith [mul_le_mul_of_nonneg_right hkr ht.le]
  have hlt (k : ℕ) : b k < 1 := by dsimp [b]; linarith [mul_pos (show 0 < (k : ℝ) + 1 by positivity) ht]
  have hjcast : ((j - 1 : ℕ) : ℝ) + 1 = j := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hqi : q⁻¹ = (j : ℝ) * t := by
    dsimp [q,t]
    field_simp
  refine ⟨q, p, hu, hq, ?_, hsq, ?_, ?_⟩
  · simp [p,hb0,u,d,a]
  · simp only [p, inv_inv, hqi, b, hjcast]; ring
  · intro k hk
    have hk1 := hpos k (by omega)
    have hk2 := hpos (k+1) (by omega)
    have hdec : b (k+1) < b k := by simp only [b, Nat.cast_add, Nat.cast_one]; linarith
    have hdec0 : b (k+1) < b 0 := by
      simp only [b, Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add, one_mul]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) ht.le]
    refine ⟨(one_lt_inv₀ hk1).2 (hlt k), (inv_lt_inv₀ hk1 hk2).2 hdec, ?_, ?_⟩
    · have hi := (inv_lt_inv₀ (hpos 0 (by omega)) hk2).2 hdec0
      simpa only [hb0, inv_inv] using hi
    · change (b k)⁻¹⁻¹ + u⁻¹ = 1 + (b (k+1))⁻¹⁻¹
      rw [← hb0]
      simp only [inv_inv, b, Nat.cast_add, Nat.cast_one, Nat.cast_zero]
      ring

def gibbsHierarchyMomentConstant (L mass s : ℝ) : ℝ :=
  12 * Real.exp 1 * gibbsHierarchyShellConstant (L⁻¹ ^ (2 : ℕ) / min (mass ^ 2) (16 / L ^ 2)) s

/-- Full Gaussian moments with one explicit constant for all meshes and all positive Wick degrees. -/
theorem gibbsActualWickHierarchy_factorial_moment
    (N j : ℕ) [NeZero N] (L mass s : ℝ) (hL : 0 < L) (hm : 0 < mass)
    (hs : 0 < s) (hj : 0 < j) :
    (∫ ω, ‖gibbsActualFullWickCarrier N j L mass s ω‖ ^ 2
      ∂gibbsActualSiteGaussian N L mass hL hm) ≤
      gibbsHierarchyMomentConstant L mass s ^ j * (j.factorial : ℝ) ^ 2 := by
  let c : ℝ := L⁻¹ ^ (2 : ℕ) / min (mass ^ 2) (16 / L ^ 2)
  let B := gibbsHierarchyShellConstant c s
  let u : ℝ := 1 + min 1 s / (4 * (j : ℝ))
  obtain ⟨q, p, hu, hq, hp0, hsq, hholder, hstep⟩ := explicitYoungExponents j hj s hs
  change 1 < u at hu
  let M := gibbsActualKernelFullBudget L mass u hL hm hu
  let S := gibbsSobolevWeightShellBudget (s * q)
  let f := gibbsMassWeightNN N L mass hm
  let w := gibbsSobolevWeightNN N s
  have hMp : (∑ x, f x ^ u) ≤ M := by
    apply gibbsMassWeightNN_power_sum_le N L mass u hm M
    have h := gibbsMassWeight_power_le_shells N L mass u hL hm hu (fun _ : ℕ => True)
    change (∑ x : FinLatticeSites 2 N, gibbsMassWeight 2 N L mass x ^ u) ≤ ∑' r : ℕ, gibbsShellMajorant c u r
    simpa [gibbsShellMajorant, c] using h
  have hSp : (∑ x, w x ^ q) ≤ S := gibbsSobolevWeightNN_power_sum_le_shells N s q (by linarith)
  have hidx : j - 1 + 1 = j := by omega
  have hy : (∑ x, finiteGroupConvolutionPower f (j-1) x * w x) ≤
      M ^ ((j : ℝ) / u) * S ^ (1 / q) := by
    refine (finiteGroupConvolutionPower_weighted_holder f w u q p (j-1) hu hp0 hstep hq hholder).trans ?_
    rw [hidx]
    exact mul_le_mul' (NNReal.rpow_le_rpow hMp (by positivity)) (NNReal.rpow_le_rpow hSp (by positivity))
  have hyR := NNReal.coe_le_coe.mpr hy
  push_cast at hyR
  have hb := gibbsActualFullWickCarrier_gaussian_integral_norm_sq_le_lattice_budget N j L mass s hL hm hs hj
  have hB : 1 ≤ B := by
    have ha : 0 < min (1 : ℝ) s := lt_min zero_lt_one hs
    have hm1 : 1 ≤ max (1 : ℝ) ((2 * c) ^ (2 : ℕ)) := le_max_left ..
    have hratio : 0 ≤ (2 : ℝ) / min 1 s := by positivity
    unfold B gibbsHierarchyShellConstant
    nlinarith [mul_nonneg (sub_nonneg.mpr hm1) hratio]
  have hM : (M : ℝ) ≤ B * (j : ℝ) :=
    gibbsHierarchy_covarianceShell_le c s (by dsimp [c]; positivity) hs j hj
  have hS : (S : ℝ) ≤ 12 := gibbsSobolevWeightShell_explicit_bound _ hsq
  refine hb.trans (le_trans ?_ (gibbsHierarchy_factorial_budget j hj B u q M S hB hu.le hq.le
    M.coe_nonneg S.coe_nonneg hM hS))
  change (∑ x : FinLatticeSites 2 N, (w x : ℝ) *
      ((j.factorial : ℝ) * (finiteGroupConvolutionPower f (j-1) x : ℝ))) ≤ _
  calc
    _ = (j.factorial : ℝ) * ∑ x : FinLatticeSites 2 N,
        (finiteGroupConvolutionPower f (j-1) x : ℝ) * w x := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hyR (Nat.cast_nonneg j.factorial)

#print axioms gibbsActualWickHierarchy_factorial_moment
end Pphi2Clean.UpstreamLattice
