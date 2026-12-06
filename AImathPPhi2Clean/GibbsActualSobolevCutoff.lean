import AImathPPhi2Clean.GibbsActualNNRealKernelBridge
import AImathPPhi2Clean.GibbsSobolevWeightShell
import AImathPPhi2Clean.GibbsWickWeightedHolder
import AImathPPhi2Clean.GibbsWickCutoffExponentSequence

open scoped NNReal

noncomputable section
namespace Pphi2Clean.UpstreamLattice
open Pphi2Clean.Continuum

def gibbsSobolevWeightNN (N : ℕ) [NeZero N] (s : ℝ)
    (x : FinLatticeSites 2 N) : ℝ≥0 :=
  ⟨(1 + (periodicFrequencyRadius 2 N x : ℝ) ^ 2) ^ (-s), by positivity⟩

noncomputable def gibbsSobolevWeightShellBudget (t : ℝ) : ℝ≥0 := by
  let M := gibbsSobolevWeightShellMajorant t
  have hM (r : ℕ) : 0 ≤ M r := by
    dsimp [M, gibbsSobolevWeightShellMajorant]
    positivity
  exact ⟨∑' r : ℕ, M r, tsum_nonneg hM⟩

theorem gibbsSobolevWeightNN_power_sum_le_shells
    (N : ℕ) [NeZero N] (s q : ℝ) (hsq : 2 < s * q) :
    (∑ x : FinLatticeSites 2 N, gibbsSobolevWeightNN N s x ^ q) ≤
      gibbsSobolevWeightShellBudget (s * q) := by
  apply NNReal.coe_le_coe.mp
  rw [NNReal.coe_sum]
  calc
    (∑ x : FinLatticeSites 2 N,
      ↑(gibbsSobolevWeightNN N s x ^ q) : ℝ) =
        ∑ x : FinLatticeSites 2 N,
          (1 + (periodicFrequencyRadius 2 N x : ℝ) ^ 2) ^ (-(s * q)) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [NNReal.coe_rpow]
      change ((1 + (periodicFrequencyRadius 2 N x : ℝ) ^ 2) ^ (-s)) ^ q = _
      calc
        _ = (1 + (periodicFrequencyRadius 2 N x : ℝ) ^ 2) ^ ((-s) * q) := by
          rw [Real.rpow_mul (by positivity)]
        _ = (1 + (periodicFrequencyRadius 2 N x : ℝ) ^ 2) ^ (-(s * q)) := by
          congr 1
          ring
    _ ≤ ∑' r : ℕ, gibbsSobolevWeightShellMajorant (s * q) r :=
      gibbsSobolevWeight_power_sum_le_shells N (s * q) hsq
    _ = (gibbsSobolevWeightShellBudget (s * q) : ℝ) := by rfl

theorem gibbsActualSobolevCutoffWeighted_power_bound
    (N R j : ℕ) [NeZero N] (L mass s : ℝ)
    (hL : 0 < L) (hm : 0 < mass) (hs : 0 < s) (hj : 2 ≤ j) :
    ∃ u p q : ℝ, ∃ exponents : ℕ → ℝ, ∃ hu : 1 < u,
      1 < p ∧ 1 < q ∧
      exponents 0 = u ∧
      (∀ k, k < j - 1 →
        1 < exponents k ∧ exponents k < exponents (k + 1) ∧
        u < exponents (k + 1) ∧
        (exponents k)⁻¹ + u⁻¹ = 1 + (exponents (k + 1))⁻¹) ∧
      (∑ x : FinLatticeSites 2 N,
        (finiteGroupConvolutionPower (gibbsMassWeightNN N L mass hm) (j - 1) x -
          finiteGroupConvolutionPower (gibbsMassWeightNNCoarse N R L mass hm) (j - 1) x) *
            gibbsSobolevWeightNN N s x) ≤
        (finiteGroupCutoffErrorCoefficient
          (gibbsActualKernelFullBudget L mass u hL hm hu) u exponents (j - 1) *
          (gibbsActualKernelTailBudget L mass u R hL hm hu) ^
            (exponents (j - 1) / u)) ^ (1 / exponents (j - 1)) *
        (gibbsSobolevWeightShellBudget (s * q)) ^ (1 / q) := by
  obtain ⟨u, pEnd, q, exponents, hu, hpEnd, hq, he0, heEnd,
      hHolder, hsob, hsteps⟩ :=
    Pphi2Clean.exists_wick_cutoff_exponent_sequence j hj (s / 2)
      (by linarith)
  have hend : exponents (j - 1) = pEnd := by simpa using heEnd
  have hsq : 2 < s * q := by nlinarith
  have hsteps' : ∀ k, k < j - 1 →
      1 < exponents k ∧ exponents k < exponents (k + 1) ∧
      u < exponents (k + 1) ∧
      (exponents k)⁻¹ + u⁻¹ = 1 + (exponents (k + 1))⁻¹ := by
    intro k hk
    exact hsteps k (by omega)
  have hpj : 1 < exponents (j - 1) := by rw [hend]; exact hpEnd
  have hholder' : (exponents (j - 1))⁻¹ + q⁻¹ = 1 := by
    rw [hend]
    exact hHolder
  have hrel : (exponents (j - 1))⁻¹ + q⁻¹ = 1⁻¹ := by simpa using hholder'
  have hweight := gibbsSobolevWeightNN_power_sum_le_shells N s q hsq
  have herror := gibbsActualFiniteGroupCutoffWick_shell_bound
    N R (j - 1) L mass u hL hm hu exponents he0 hsteps'
  have hHolder' := Pphi2Clean.finiteGroupWeightedHolder_nonneg
    (fun x : FinLatticeSites 2 N =>
      finiteGroupConvolutionPower (gibbsMassWeightNN N L mass hm) (j - 1) x -
      finiteGroupConvolutionPower (gibbsMassWeightNNCoarse N R L mass hm) (j - 1) x)
    (gibbsSobolevWeightNN N s) (p := exponents (j - 1)) (q := q) hpj
    (lt_trans zero_lt_one hq) hrel
  have hpowErr :
      (∑ x : FinLatticeSites 2 N,
        (finiteGroupConvolutionPower (gibbsMassWeightNN N L mass hm) (j - 1) x -
          finiteGroupConvolutionPower (gibbsMassWeightNNCoarse N R L mass hm) (j - 1) x) ^
            (exponents (j - 1))) ^ (1 / exponents (j - 1)) ≤
        (finiteGroupCutoffErrorCoefficient
          (gibbsActualKernelFullBudget L mass u hL hm hu) u exponents (j - 1) *
          (gibbsActualKernelTailBudget L mass u R hL hm hu) ^
            (exponents (j - 1) / u)) ^ (1 / exponents (j - 1)) := by
    exact NNReal.rpow_le_rpow herror (by positivity)
  have hpowWeight :
      (∑ x : FinLatticeSites 2 N, gibbsSobolevWeightNN N s x ^ q) ^ (1 / q) ≤
        (gibbsSobolevWeightShellBudget (s * q)) ^ (1 / q) :=
    NNReal.rpow_le_rpow hweight (by positivity)
  refine ⟨u, pEnd, q, exponents, hu, hpEnd, hq, he0, hsteps', ?_⟩
  calc
    _ ≤
        (∑ x : FinLatticeSites 2 N,
          (finiteGroupConvolutionPower (gibbsMassWeightNN N L mass hm) (j - 1) x -
            finiteGroupConvolutionPower (gibbsMassWeightNNCoarse N R L mass hm) (j - 1) x) ^
              (exponents (j - 1))) ^ (1 / exponents (j - 1)) *
        (∑ x : FinLatticeSites 2 N, gibbsSobolevWeightNN N s x ^ q) ^ (1 / q) :=
      hHolder'
    _ ≤
        (finiteGroupCutoffErrorCoefficient
          (gibbsActualKernelFullBudget L mass u hL hm hu) u exponents (j - 1) *
          (gibbsActualKernelTailBudget L mass u R hL hm hu) ^
            (exponents (j - 1) / u)) ^ (1 / exponents (j - 1)) *
        (gibbsSobolevWeightShellBudget (s * q)) ^ (1 / q) := by
      exact mul_le_mul' hpowErr hpowWeight

/-- One Young exponent sequence works for every lattice size and cutoff radius. -/
theorem gibbsActualSobolevCutoffWeighted_power_bound_uniform
    (j : ℕ) (L mass s : ℝ) (hL : 0 < L) (hm : 0 < mass)
    (hs : 0 < s) (hj : 2 ≤ j) :
    ∃ u p q : ℝ, ∃ exponents : ℕ → ℝ, ∃ hu : 1 < u,
      1 < p ∧ 1 < q ∧
      exponents 0 = u ∧
      (∀ k, k < j - 1 →
        1 < exponents k ∧ exponents k < exponents (k + 1) ∧
        u < exponents (k + 1) ∧
        (exponents k)⁻¹ + u⁻¹ = 1 + (exponents (k + 1))⁻¹) ∧
      ∀ (N : ℕ) [NeZero N] (R : ℕ),
        (∑ x : FinLatticeSites 2 N,
          (finiteGroupConvolutionPower (gibbsMassWeightNN N L mass hm) (j - 1) x -
            finiteGroupConvolutionPower (gibbsMassWeightNNCoarse N R L mass hm) (j - 1) x) *
              gibbsSobolevWeightNN N s x) ≤
          (finiteGroupCutoffErrorCoefficient
            (gibbsActualKernelFullBudget L mass u hL hm hu) u exponents (j - 1) *
            (gibbsActualKernelTailBudget L mass u R hL hm hu) ^
              (exponents (j - 1) / u)) ^ (1 / exponents (j - 1)) *
          (gibbsSobolevWeightShellBudget (s * q)) ^ (1 / q) := by
  obtain ⟨u, pEnd, q, exponents, hu, hpEnd, hq, he0, heEnd,
      hHolder, hsob, hsteps⟩ :=
    Pphi2Clean.exists_wick_cutoff_exponent_sequence j hj (s / 2)
      (by linarith)
  have hend : exponents (j - 1) = pEnd := by simpa using heEnd
  have hsq : 2 < s * q := by nlinarith
  have hsteps' : ∀ k, k < j - 1 →
      1 < exponents k ∧ exponents k < exponents (k + 1) ∧
      u < exponents (k + 1) ∧
      (exponents k)⁻¹ + u⁻¹ = 1 + (exponents (k + 1))⁻¹ := by
    intro k hk
    exact hsteps k (by omega)
  have hpj : 1 < exponents (j - 1) := by rw [hend]; exact hpEnd
  have hholder' : (exponents (j - 1))⁻¹ + q⁻¹ = 1 := by
    rw [hend]
    exact hHolder
  have hrel : (exponents (j - 1))⁻¹ + q⁻¹ = 1⁻¹ := by simpa using hholder'
  refine ⟨u, pEnd, q, exponents, hu, hpEnd, hq, he0, hsteps', ?_⟩
  intro N _ R
  have hweight := gibbsSobolevWeightNN_power_sum_le_shells N s q hsq
  have herror := gibbsActualFiniteGroupCutoffWick_shell_bound
    N R (j - 1) L mass u hL hm hu exponents he0 hsteps'
  have hHolder' := Pphi2Clean.finiteGroupWeightedHolder_nonneg
    (fun x : FinLatticeSites 2 N =>
      finiteGroupConvolutionPower (gibbsMassWeightNN N L mass hm) (j - 1) x -
      finiteGroupConvolutionPower (gibbsMassWeightNNCoarse N R L mass hm) (j - 1) x)
    (gibbsSobolevWeightNN N s) (p := exponents (j - 1)) (q := q) hpj
    (lt_trans zero_lt_one hq) hrel
  have hpowErr :
      (∑ x : FinLatticeSites 2 N,
        (finiteGroupConvolutionPower (gibbsMassWeightNN N L mass hm) (j - 1) x -
          finiteGroupConvolutionPower (gibbsMassWeightNNCoarse N R L mass hm) (j - 1) x) ^
            (exponents (j - 1))) ^ (1 / exponents (j - 1)) ≤
        (finiteGroupCutoffErrorCoefficient
          (gibbsActualKernelFullBudget L mass u hL hm hu) u exponents (j - 1) *
          (gibbsActualKernelTailBudget L mass u R hL hm hu) ^
            (exponents (j - 1) / u)) ^ (1 / exponents (j - 1)) := by
    exact NNReal.rpow_le_rpow herror (by positivity)
  have hpowWeight :
      (∑ x : FinLatticeSites 2 N, gibbsSobolevWeightNN N s x ^ q) ^ (1 / q) ≤
        (gibbsSobolevWeightShellBudget (s * q)) ^ (1 / q) :=
    NNReal.rpow_le_rpow hweight (by positivity)
  calc
    _ ≤
        (∑ x : FinLatticeSites 2 N,
          (finiteGroupConvolutionPower (gibbsMassWeightNN N L mass hm) (j - 1) x -
            finiteGroupConvolutionPower (gibbsMassWeightNNCoarse N R L mass hm) (j - 1) x) ^
              (exponents (j - 1))) ^ (1 / exponents (j - 1)) *
        (∑ x : FinLatticeSites 2 N, gibbsSobolevWeightNN N s x ^ q) ^ (1 / q) :=
      hHolder'
    _ ≤
        (finiteGroupCutoffErrorCoefficient
          (gibbsActualKernelFullBudget L mass u hL hm hu) u exponents (j - 1) *
          (gibbsActualKernelTailBudget L mass u R hL hm hu) ^
            (exponents (j - 1) / u)) ^ (1 / exponents (j - 1)) *
        (gibbsSobolevWeightShellBudget (s * q)) ^ (1 / q) := by
      exact mul_le_mul' hpowErr hpowWeight

#print axioms gibbsSobolevWeightNN_power_sum_le_shells
#print axioms gibbsActualSobolevCutoffWeighted_power_bound
#print axioms gibbsActualSobolevCutoffWeighted_power_bound_uniform

end Pphi2Clean.UpstreamLattice
