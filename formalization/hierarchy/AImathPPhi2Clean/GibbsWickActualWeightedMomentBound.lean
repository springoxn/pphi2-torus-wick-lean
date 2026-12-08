import AImathPPhi2Clean.GibbsActualSobolevCutoff
import AImathPPhi2Clean.GibbsWickWeightedConvolutionBound

open scoped NNReal

noncomputable section
namespace Pphi2Clean.UpstreamLattice
open Pphi2Clean.Continuum

/-- The actual two-dimensional lattice covariance convolution, paired with
its negative Sobolev weight, has a direct Young-Holder bound uniform in the
grid size. The estimate retains the explicit order exponent j/u. -/
theorem gibbsActualSobolevWeightedConvolutionPower_bound
    (j : ℕ) (L mass s : ℝ) (hL : 0 < L) (hm : 0 < mass)
    (hs : 0 < s) (hj : 2 ≤ j) :
    ∃ u pEnd q : ℝ, ∃ exponents : ℕ → ℝ, ∃ hu : 1 < u,
      1 < pEnd ∧ 1 < q ∧ exponents 0 = u ∧
      exponents (j - 1) = pEnd ∧ pEnd⁻¹ + q⁻¹ = 1 ∧ 2 < s * q ∧
      ∀ (N : ℕ) [NeZero N],
        (∑ x : FinLatticeSites 2 N,
          finiteGroupConvolutionPower (gibbsMassWeightNN N L mass hm) (j - 1) x *
            gibbsSobolevWeightNN N s x) ≤
          (gibbsActualKernelFullBudget L mass u hL hm hu) ^ ((j : ℝ) / u) *
            (gibbsSobolevWeightShellBudget (s * q)) ^ (1 / q) := by
  obtain ⟨u, pEnd, q, exponents, hu, hpEnd, hq, he0, heEnd,
      hHolder, _hsob, hsteps⟩ :=
    Pphi2Clean.exists_wick_cutoff_exponent_sequence j hj (s / 2)
      (by positivity)
  have hidx : j - 1 + 1 = j := by omega
  have hend : exponents (j - 1) = pEnd := by simpa using heEnd
  have hsq : 2 < s * q := by nlinarith
  have hsteps' : ∀ k, k < j - 1 →
      1 < exponents k ∧ exponents k < exponents (k + 1) ∧
      u < exponents (k + 1) ∧
      (exponents k)⁻¹ + u⁻¹ = 1 + (exponents (k + 1))⁻¹ := by
    intro k hk
    exact hsteps k (by omega)
  have hholder : (exponents (j - 1))⁻¹ + q⁻¹ = 1 := by
    rw [hend]
    exact hHolder
  refine ⟨u, pEnd, q, exponents, hu, hpEnd, hq, he0, hend, hHolder, hsq, ?_⟩
  intro N hN
  let M := gibbsActualKernelFullBudget L mass u hL hm hu
  have hfullRaw := gibbsMassWeight_power_le_shells N L mass u hL hm hu
    (fun _ : ℕ => True)
  have hfull :
      (∑ p : FinLatticeSites 2 N, gibbsMassWeight 2 N L mass p ^ u) ≤ (M : ℝ) := by
    change (∑ p : FinLatticeSites 2 N, gibbsMassWeight 2 N L mass p ^ u) ≤
      ∑' r : ℕ, gibbsShellMajorant
        (L⁻¹ ^ (2 : ℕ) / min (mass ^ 2) (16 / L ^ 2)) u r
    simpa [gibbsShellMajorant] using hfullRaw
  have hfullNN := gibbsMassWeightNN_power_sum_le N L mass u hm M hfull
  have hweight := gibbsSobolevWeightNN_power_sum_le_shells N s q hsq
  have hweightRoot :
      (∑ x : FinLatticeSites 2 N, gibbsSobolevWeightNN N s x ^ q) ^ (1 / q) ≤
        (gibbsSobolevWeightShellBudget (s * q)) ^ (1 / q) :=
    NNReal.rpow_le_rpow hweight (by positivity)
  have hYoungHolder := Pphi2Clean.finiteGroupConvolutionPower_weighted_holder
    (gibbsMassWeightNN N L mass hm) (gibbsSobolevWeightNN N s)
    u q exponents (j - 1) hu he0 hsteps' hq hholder
  have hmassRoot :
      (∑ x : FinLatticeSites 2 N, gibbsMassWeightNN N L mass hm x ^ u) ^ ((j : ℝ) / u) ≤
        (M : ℝ≥0) ^ ((j : ℝ) / u) :=
    NNReal.rpow_le_rpow hfullNN (by positivity)
  have hYoungHolder' :
      (∑ x : FinLatticeSites 2 N,
        finiteGroupConvolutionPower (gibbsMassWeightNN N L mass hm) (j - 1) x *
          gibbsSobolevWeightNN N s x) ≤
        (∑ x : FinLatticeSites 2 N, gibbsMassWeightNN N L mass hm x ^ u) ^ ((j : ℝ) / u) *
          (∑ x : FinLatticeSites 2 N, gibbsSobolevWeightNN N s x ^ q) ^ (1 / q) := by
    simpa [hidx] using hYoungHolder
  calc
    _ ≤ (∑ x : FinLatticeSites 2 N, gibbsMassWeightNN N L mass hm x ^ u) ^ ((j : ℝ) / u) *
        (∑ x : FinLatticeSites 2 N, gibbsSobolevWeightNN N s x ^ q) ^ (1 / q) := hYoungHolder'
    _ ≤ (M : ℝ≥0) ^ ((j : ℝ) / u) *
        (gibbsSobolevWeightShellBudget (s * q)) ^ (1 / q) :=
          mul_le_mul' hmassRoot hweightRoot

#print axioms gibbsActualSobolevWeightedConvolutionPower_bound

end Pphi2Clean.UpstreamLattice
