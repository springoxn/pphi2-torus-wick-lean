import AImathPPhi2Clean.GibbsActualWickGaussianEnergy
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter MeasureTheory
open scoped Topology
namespace Pphi2Clean.UpstreamLattice
open Pphi2Clean.Continuum

/-- A single vanishing squared-error majorant works for all actual Gaussian
lattice laws, with the cutoff radius as its only varying parameter. -/
theorem gibbsActualWick_gaussian_vanishing_tail (j : ℕ) (L mass s : ℝ)
    (hL : 0 < L) (hm : 0 < mass) (hs : 0 < s) (hj : 2 ≤ j) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
      ∀ (N : ℕ) [NeZero N] (R : ℕ),
        let T := latticeCovarianceGJ 2 N (L / (N : ℝ)) mass
          (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm
        (∫ ω, ‖gibbsActualWickCutoffErrorCarrier N j R L mass s ω‖ ^ 2
          ∂finiteCovarianceGaussianMeasure T) ≤ err R := by
  obtain ⟨u, p, q, exponents, hu, hp, hq, he0, hsteps, htail⟩ :=
    gibbsActualWickCutoffErrorCarrier_gaussian_uniform_tail_bound j L mass s hL hm hs hj
  let e := exponents (j - 1)
  have he : 0 < e := by
    have h := (hsteps (j - 2) (by omega)).2.1
    have h' := (hsteps (j - 2) (by omega)).1
    have heq : j - 2 + 1 = j - 1 := by omega
    rw [heq] at h
    exact lt_trans (lt_trans zero_lt_one h') h
  let A := finiteGroupCutoffErrorCoefficient
    (gibbsActualKernelFullBudget L mass u hL hm hu) u exponents (j - 1)
  let B := (gibbsSobolevWeightShellBudget (s * q)) ^ (1 / q)
  let T (R : ℕ) := gibbsActualKernelTailBudget L mass u R hL hm hu
  let err (R : ℕ) := (j.factorial : ℝ) * (↑((A * T R ^ (e / u)) ^ (1 / e) * B) : ℝ)
  refine ⟨err, ?_, fun N hN R => @htail N hN R⟩
  have hbase : Tendsto (fun R : ℕ => (R : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hdecay : Tendsto (fun R : ℕ => ((R : ℝ) + 1) ^ (2 - 2 * u)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (show 0 < 2 * u - 2 by linarith)).comp hbase
    convert h using 1
    ext R
    congr 1
    ring
  have hT : Tendsto (fun R => (T R : ℝ)) atTop (𝓝 0) := by
    change Tendsto (fun R : ℕ => 8 * (2 * (L⁻¹ ^ (2 : ℕ) / min (mass ^ 2) (16 / L ^ 2))) ^ u *
      (((R : ℝ) + 1) ^ (2 - 2 * u) / (2 * u - 2))) atTop (𝓝 0)
    simpa using (hdecay.div_const (2 * u - 2)).const_mul
      (8 * (2 * (L⁻¹ ^ (2 : ℕ) / min (mass ^ 2) (16 / L ^ 2))) ^ u)
  have hpow : ∀ (f : ℕ → ℝ) (a : ℝ), 0 < a → Tendsto f atTop (𝓝 0) →
      Tendsto (fun R => f R ^ a) atTop (𝓝 0) := by
    intro f a ha hf
    simpa only [Function.comp_def, Real.zero_rpow (ne_of_gt ha)] using
      (Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto.comp hf
  have hTA : Tendsto (fun R => (A : ℝ) * (T R : ℝ) ^ (e / u)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (hpow _ _ (div_pos he (zero_lt_one.trans hu)) hT).const_mul (A : ℝ)
  have hfinal := ((hpow _ _ (one_div_pos.mpr he) hTA).mul_const (B : ℝ)).const_mul (j.factorial : ℝ)
  simpa only [zero_mul, mul_zero, err, NNReal.coe_mul, NNReal.coe_rpow] using hfinal

#print axioms gibbsActualWick_gaussian_vanishing_tail
end Pphi2Clean.UpstreamLattice
