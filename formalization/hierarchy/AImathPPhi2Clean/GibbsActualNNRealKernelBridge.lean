import AImathPPhi2Clean.GibbsWickCutoffDecay
import AImathPPhi2Clean.GibbsFrequencyTail

open scoped NNReal

noncomputable section
namespace Pphi2Clean.UpstreamLattice
open Pphi2Clean.Continuum

def gibbsMassWeightNN (N : ℕ) [NeZero N] (L mass : ℝ)
    (hm : 0 < mass) (p : FinLatticeSites 2 N) : ℝ≥0 :=
  ⟨gibbsMassWeight 2 N L mass p,
    div_nonneg (by positivity) (fixedVolumeMassSymbolReal_pos 2 N L mass hm p).le⟩

def gibbsMassWeightNNCoarse (N R : ℕ) [NeZero N] (L mass : ℝ)
    (hm : 0 < mass) (p : FinLatticeSites 2 N) : ℝ≥0 :=
  if N ≤ 4 * R ∨ periodicFrequencyRadius 2 N p ≤ R then
    gibbsMassWeightNN N L mass hm p else 0

theorem gibbsLatticeMultiplier_one_eq_massWeightNN
    (N : ℕ) [NeZero N] (L mass : ℝ) (hm : 0 < mass)
    (p : FinLatticeSites 2 N) :
    gibbsLatticeMultiplier 2 N L mass (fun _ => 1) p =
      (gibbsMassWeightNN N L mass hm p : ℂ) := by
  have hmult : gibbsLatticeMultiplier 2 N L mass (fun _ => 1) p =
      (gibbsMassWeight 2 N L mass p : ℂ) := by
    simp [gibbsLatticeMultiplier, fixedVolumeMassSymbol_eq_real,
      gibbsMassWeight, div_eq_mul_inv]
  rw [hmult]
  norm_cast

theorem gibbsLatticeMultiplier_coarse_eq_massWeightNNCoarse
    (N R : ℕ) [NeZero N] (L mass : ℝ) (hm : 0 < mass)
    (p : FinLatticeSites 2 N) :
    gibbsLatticeMultiplier 2 N L mass (gibbsCoarseMask 2 N R) p =
      (gibbsMassWeightNNCoarse N R L mass hm p : ℂ) := by
  by_cases h : N ≤ 4 * R ∨ periodicFrequencyRadius 2 N p ≤ R
  · have hmask : gibbsCoarseMask 2 N R p = 1 := by
      simp [gibbsCoarseMask, h]
    rw [gibbsLatticeMultiplier, hmask]
    rw [gibbsMassWeightNNCoarse, if_pos h]
    exact gibbsLatticeMultiplier_one_eq_massWeightNN N L mass hm p
  · simp [gibbsMassWeightNNCoarse, gibbsCoarseMask, h,
      gibbsLatticeMultiplier]

theorem gibbsLatticeMultiplier_tuple_sum_eq_power
    (N j : ℕ) [NeZero N] (L mass : ℝ) (hm : 0 < mass)
    (q : FinLatticeSites 2 N) (hj : 0 < j) :
    (∑ p : Fin j → FinLatticeSites 2 N,
      if (∑ i, p i) = q then
        ∏ i, gibbsLatticeMultiplier 2 N L mass (fun _ => 1) (p i) else 0) =
      (finiteGroupConvolutionPower (gibbsMassWeightNN N L mass hm) (j - 1) q : ℂ) := by
  classical
  have hidx : (j - 1) + 1 = j := by omega
  rw [← hidx]
  have hprod (p : Fin ((j - 1) + 1) → FinLatticeSites 2 N) :
      (∏ i, gibbsLatticeMultiplier 2 N L mass (fun _ => 1) (p i)) =
        ∏ i, (gibbsMassWeightNN N L mass hm (p i) : ℂ) := by
    apply Finset.prod_congr rfl
    intro i hi
    exact gibbsLatticeMultiplier_one_eq_massWeightNN N L mass hm (p i)
  calc
    _ = ∑ p : Fin ((j - 1) + 1) → FinLatticeSites 2 N,
        if (∑ i, p i) = q then ∏ i, (gibbsMassWeightNN N L mass hm (p i) : ℂ) else 0 := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [hprod p]
    _ = (finiteGroupConvolutionPower (gibbsMassWeightNN N L mass hm) (j - 1) q : ℂ) := by
      rw [finiteGroupConvolutionTupleSum_coe,
        finiteGroupConvolutionTupleSum_eq_power]

theorem gibbsLatticeMultiplier_coarse_tuple_sum_eq_power
    (N R j : ℕ) [NeZero N] (L mass : ℝ) (hm : 0 < mass)
    (q : FinLatticeSites 2 N) (hj : 0 < j) :
    (∑ p : Fin j → FinLatticeSites 2 N,
      if (∑ i, p i) = q then
        ∏ i, gibbsLatticeMultiplier 2 N L mass (gibbsCoarseMask 2 N R) (p i) else 0) =
      (finiteGroupConvolutionPower
        (gibbsMassWeightNNCoarse N R L mass hm) (j - 1) q : ℂ) := by
  classical
  have hidx : (j - 1) + 1 = j := by omega
  rw [← hidx]
  have hprod (p : Fin ((j - 1) + 1) → FinLatticeSites 2 N) :
      (∏ i, gibbsLatticeMultiplier 2 N L mass (gibbsCoarseMask 2 N R) (p i)) =
        ∏ i, (gibbsMassWeightNNCoarse N R L mass hm (p i) : ℂ) := by
    apply Finset.prod_congr rfl
    intro i hi
    exact gibbsLatticeMultiplier_coarse_eq_massWeightNNCoarse N R L mass hm (p i)
  calc
    _ = ∑ p : Fin ((j - 1) + 1) → FinLatticeSites 2 N,
        if (∑ i, p i) = q then ∏ i, (gibbsMassWeightNNCoarse N R L mass hm (p i) : ℂ) else 0 := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [hprod p]
    _ = (finiteGroupConvolutionPower
        (gibbsMassWeightNNCoarse N R L mass hm) (j - 1) q : ℂ) := by
      rw [finiteGroupConvolutionTupleSum_coe,
        finiteGroupConvolutionTupleSum_eq_power]

theorem gibbsLatticeMultiplier_cutoff_tuple_difference_eq_power_difference
    (N R j : ℕ) [NeZero N] (L mass : ℝ) (hm : 0 < mass)
    (q : FinLatticeSites 2 N) (hj : 0 < j) :
    (∑ p : Fin j → FinLatticeSites 2 N,
      if (∑ i, p i) = q then
        ∏ i, gibbsLatticeMultiplier 2 N L mass (fun _ => 1) (p i) else 0) -
    (∑ p : Fin j → FinLatticeSites 2 N,
      if (∑ i, p i) = q then
        ∏ i, gibbsLatticeMultiplier 2 N L mass (gibbsCoarseMask 2 N R) (p i) else 0) =
    (finiteGroupConvolutionPower (gibbsMassWeightNN N L mass hm) (j - 1) q : ℂ) -
    (finiteGroupConvolutionPower
      (gibbsMassWeightNNCoarse N R L mass hm) (j - 1) q : ℂ) := by
  rw [gibbsLatticeMultiplier_tuple_sum_eq_power N j L mass hm q hj,
    gibbsLatticeMultiplier_coarse_tuple_sum_eq_power N R j L mass hm q hj]

theorem gibbsMassWeightNNCoarse_le (N R : ℕ) [NeZero N] (L mass : ℝ)
    (hm : 0 < mass) (p : FinLatticeSites 2 N) :
    gibbsMassWeightNNCoarse N R L mass hm p ≤ gibbsMassWeightNN N L mass hm p := by
  by_cases h : N ≤ 4 * R ∨ periodicFrequencyRadius 2 N p ≤ R <;>
    simp [gibbsMassWeightNNCoarse, h]

theorem gibbsMassWeightNN_power_sum_le (N : ℕ) [NeZero N] (L mass u : ℝ)
    (hm : 0 < mass) (M : ℝ≥0)
    (hfull : (∑ p : FinLatticeSites 2 N,
      gibbsMassWeight 2 N L mass p ^ u) ≤ (M : ℝ)) :
    (∑ p : FinLatticeSites 2 N,
      gibbsMassWeightNN N L mass hm p ^ u) ≤ M := by
  apply NNReal.coe_le_coe.mp
  rw [NNReal.coe_sum]
  calc
    (∑ p : FinLatticeSites 2 N,
      ↑(gibbsMassWeightNN N L mass hm p ^ u) : ℝ) =
      ∑ p : FinLatticeSites 2 N, gibbsMassWeight 2 N L mass p ^ u := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [NNReal.coe_rpow]
        rfl
    _ ≤ (M : ℝ) := hfull

theorem gibbsMassWeightNN_tail_sum_le (N R : ℕ) [NeZero N] (L mass u : ℝ)
    (hu : 0 < u) (hm : 0 < mass) (T : ℝ≥0)
    (htail : (∑ p : FinLatticeSites 2 N,
      (if N ≤ 4 * R ∨ periodicFrequencyRadius 2 N p ≤ R then 0 else
        gibbsMassWeight 2 N L mass p) ^ u) ≤ (T : ℝ)) :
    (∑ p : FinLatticeSites 2 N,
      (gibbsMassWeightNN N L mass hm p -
        gibbsMassWeightNNCoarse N R L mass hm p) ^ u) ≤ T := by
  apply NNReal.coe_le_coe.mp
  rw [NNReal.coe_sum]
  calc
    (∑ p : FinLatticeSites 2 N,
      ↑((gibbsMassWeightNN N L mass hm p -
        gibbsMassWeightNNCoarse N R L mass hm p) ^ u) : ℝ) =
      ∑ p : FinLatticeSites 2 N,
        (if N ≤ 4 * R ∨ periodicFrequencyRadius 2 N p ≤ R then 0 else
          gibbsMassWeight 2 N L mass p) ^ u := by
        apply Finset.sum_congr rfl
        intro p hp
        by_cases h : N ≤ 4 * R ∨ periodicFrequencyRadius 2 N p ≤ R
        · have hd : gibbsMassWeightNN N L mass hm p -
              gibbsMassWeightNNCoarse N R L mass hm p = 0 := by
            simp [gibbsMassWeightNNCoarse, h]
          rw [hd, NNReal.coe_rpow]
          simp [Real.zero_rpow (ne_of_gt hu), h]
        · have hd : gibbsMassWeightNN N L mass hm p -
              gibbsMassWeightNNCoarse N R L mass hm p =
                gibbsMassWeightNN N L mass hm p := by
            simp [gibbsMassWeightNNCoarse, h]
          rw [hd, NNReal.coe_rpow]
          change (gibbsMassWeight 2 N L mass p) ^ u = _
          simp [h]
    _ ≤ (T : ℝ) := htail

theorem gibbsActualFiniteGroupCutoffWick_bound
    (N R j : ℕ) [NeZero N] (L mass u : ℝ) (hu : 1 < u)
    (hm : 0 < mass) (M T : ℝ≥0)
    (hfull : (∑ p : FinLatticeSites 2 N,
      gibbsMassWeight 2 N L mass p ^ u) ≤ (M : ℝ))
    (htail : (∑ p : FinLatticeSites 2 N,
      (if N ≤ 4 * R ∨ periodicFrequencyRadius 2 N p ≤ R then 0 else
        gibbsMassWeight 2 N L mass p) ^ u) ≤ (T : ℝ))
    (p : ℕ → ℝ) (hp0 : p 0 = u)
    (hstep : ∀ k, k < j →
      1 < p k ∧ p k < p (k + 1) ∧ u < p (k + 1) ∧
        (p k)⁻¹ + u⁻¹ = 1 + (p (k + 1))⁻¹) :
    (∑ x : FinLatticeSites 2 N,
      (finiteGroupConvolutionPower (gibbsMassWeightNN N L mass hm) j x -
        finiteGroupConvolutionPower (gibbsMassWeightNNCoarse N R L mass hm) j x) ^
          (p j)) ≤
      finiteGroupCutoffErrorCoefficient M u p j * T ^ (p j / u) := by
  have hS := gibbsMassWeightNN_power_sum_le N L mass u hm M hfull
  have htailNN := gibbsMassWeightNN_tail_sum_le N R L mass u (by linarith) hm T htail
  have hit := finiteGroupYoung_cutoff_error_iterated_bound
    (gibbsMassWeightNN N L mass hm)
    (gibbsMassWeightNNCoarse N R L mass hm)
    (gibbsMassWeightNNCoarse_le N R L mass hm) u hu p hp0 j
    hstep
  have hbound := finiteGroupCutoffErrorBound_power_rate
    (∑ x : FinLatticeSites 2 N, gibbsMassWeightNN N L mass hm x ^ u)
    (∑ x : FinLatticeSites 2 N,
      (gibbsMassWeightNN N L mass hm x - gibbsMassWeightNNCoarse N R L mass hm x) ^ u)
    M hS u hu p hp0 j hstep
  have hexp : 0 ≤ p j / u := by
    have hpj : 0 < p j := by
      cases j with
      | zero => rw [hp0]; linarith
      | succ k =>
          have hk : k < k + 1 := by omega
          linarith [(hstep k hk).1, (hstep k hk).2.1]
    exact le_of_lt (div_pos hpj (by linarith))
  calc
    _ ≤ finiteGroupCutoffErrorCoefficient M u p j *
        (∑ x : FinLatticeSites 2 N,
          (gibbsMassWeightNN N L mass hm x - gibbsMassWeightNNCoarse N R L mass hm x) ^ u) ^
            (p j / u) := le_trans hit hbound
    _ ≤ finiteGroupCutoffErrorCoefficient M u p j * T ^ (p j / u) := by
      exact mul_le_mul_of_nonneg_left
        (NNReal.rpow_le_rpow htailNN hexp) (by positivity)

noncomputable def gibbsActualKernelFullBudget (L mass u : ℝ)
    (hL : 0 < L) (hm : 0 < mass) (_hu : 1 < u) : ℝ≥0 := by
  let C : ℝ := L⁻¹ ^ (2 : ℕ) / min (mass ^ 2) (16 / L ^ 2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hterm : ∀ r, 0 ≤ gibbsShellMajorant C u r := by
    intro r
    unfold gibbsShellMajorant
    positivity
  exact ⟨∑' r : ℕ, gibbsShellMajorant C u r, tsum_nonneg hterm⟩

noncomputable def gibbsActualKernelTailBudget (L mass u : ℝ) (R : ℕ)
    (hL : 0 < L) (hm : 0 < mass) (hu : 1 < u) : ℝ≥0 := by
  let C : ℝ := L⁻¹ ^ (2 : ℕ) / min (mass ^ 2) (16 / L ^ 2)
  let B : ℝ := 8 * (2 * C) ^ u *
    (((R : ℝ) + 1) ^ (2 - 2 * u) / (2 * u - 2))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hB : 0 ≤ B := by
    dsimp [B]
    apply mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8)
      (Real.rpow_nonneg (by positivity) u))
    apply div_nonneg (Real.rpow_nonneg (by positivity) _)
    linarith
  exact ⟨B, hB⟩

theorem gibbsActualFiniteGroupCutoffWick_shell_bound
    (N R j : ℕ) [NeZero N] (L mass u : ℝ)
    (hL : 0 < L) (hm : 0 < mass) (hu : 1 < u)
    (p : ℕ → ℝ) (hp0 : p 0 = u)
    (hstep : ∀ k, k < j →
      1 < p k ∧ p k < p (k + 1) ∧ u < p (k + 1) ∧
        (p k)⁻¹ + u⁻¹ = 1 + (p (k + 1))⁻¹) :
    (∑ x : FinLatticeSites 2 N,
      (finiteGroupConvolutionPower (gibbsMassWeightNN N L mass hm) j x -
        finiteGroupConvolutionPower (gibbsMassWeightNNCoarse N R L mass hm) j x) ^
          (p j)) ≤
      finiteGroupCutoffErrorCoefficient
        (gibbsActualKernelFullBudget L mass u hL hm hu) u p j *
      (gibbsActualKernelTailBudget L mass u R hL hm hu) ^ (p j / u) := by
  let C : ℝ := L⁻¹ ^ (2 : ℕ) / min (mass ^ 2) (16 / L ^ 2)
  let M := gibbsActualKernelFullBudget L mass u hL hm hu
  let T := gibbsActualKernelTailBudget L mass u R hL hm hu
  have hfull := gibbsMassWeight_power_le_shells N L mass u hL hm hu
    (fun _ : ℕ => True)
  have hfull' : (∑ p : FinLatticeSites 2 N,
      gibbsMassWeight 2 N L mass p ^ u) ≤ (M : ℝ) := by
    calc
      _ ≤ ∑' r : ℕ, gibbsShellMajorant C u r := by simpa [C] using hfull
      _ = (M : ℝ) := by rfl
  have htail := gibbsMassWeight_tail_power_le N R L mass u hL hm hu
  have htail_mask : (∑ p : FinLatticeSites 2 N,
      (if N ≤ 4 * R ∨ periodicFrequencyRadius 2 N p ≤ R then 0 else
        gibbsMassWeight 2 N L mass p) ^ u) ≤ (T : ℝ) := by
    by_cases hNR : N ≤ 4 * R
    · have hzero : (∑ p : FinLatticeSites 2 N,
        (if N ≤ 4 * R ∨ periodicFrequencyRadius 2 N p ≤ R then 0 else
          gibbsMassWeight 2 N L mass p) ^ u) = 0 := by
        apply Finset.sum_eq_zero
        intro p hp
        simp [hNR, Real.zero_rpow (ne_of_gt (by linarith : 0 < u))]
      rw [hzero]
      exact (NNReal.coe_nonneg T)
    · have heq : (∑ p : FinLatticeSites 2 N,
        (if N ≤ 4 * R ∨ periodicFrequencyRadius 2 N p ≤ R then 0 else
          gibbsMassWeight 2 N L mass p) ^ u) =
        ∑ p : FinLatticeSites 2 N,
          if R < periodicFrequencyRadius 2 N p then
            gibbsMassWeight 2 N L mass p ^ u else 0 := by
        apply Finset.sum_congr rfl
        intro p hp
        by_cases hr : R < periodicFrequencyRadius 2 N p
        · simp [hNR, hr]
        · have hr' : periodicFrequencyRadius 2 N p ≤ R := by omega
          simp [hNR, hr, hr', Real.zero_rpow (ne_of_gt (by linarith : 0 < u))]
      rw [heq]
      calc
        _ ≤ 8 * (2 * C) ^ u *
            (((R : ℝ) + 1) ^ (2 - 2 * u) / (2 * u - 2)) := by
              simpa [C] using htail
        _ = (T : ℝ) := by rfl
  exact gibbsActualFiniteGroupCutoffWick_bound N R j L mass u hu hm M T
    hfull' htail_mask p hp0 hstep

#print axioms gibbsLatticeMultiplier_one_eq_massWeightNN
#print axioms gibbsLatticeMultiplier_coarse_eq_massWeightNNCoarse
#print axioms gibbsLatticeMultiplier_tuple_sum_eq_power
#print axioms gibbsLatticeMultiplier_coarse_tuple_sum_eq_power
#print axioms gibbsLatticeMultiplier_cutoff_tuple_difference_eq_power_difference
#print axioms gibbsMassWeightNN_power_sum_le
#print axioms gibbsMassWeightNN_tail_sum_le
#print axioms gibbsActualFiniteGroupCutoffWick_bound
#print axioms gibbsActualFiniteGroupCutoffWick_shell_bound

end Pphi2Clean.UpstreamLattice