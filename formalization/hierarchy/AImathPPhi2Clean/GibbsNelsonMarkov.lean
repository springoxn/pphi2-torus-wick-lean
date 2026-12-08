import AImathPPhi2Clean.GibbsNelsonEvent
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

noncomputable section
open MeasureTheory Filter
namespace Pphi2Clean.UpstreamLattice
open Pphi2Clean.Continuum

theorem gibbsMaskedPolynomialEnergy_measurable (N k : ℕ) [NeZero N]
    (a : Fin k → ℝ) (b L mass : ℝ) (w : FinLatticeSites 2 N → ℝ) :
    Measurable (gibbsMaskedPolynomialEnergy N k a b L mass w) := by
  unfold gibbsMaskedPolynomialEnergy
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro x _
  have hx (j : ℕ) (c : ℝ) : Measurable (fun ω : WeakDual ℝ (FinLatticeSites 2 N → ℝ) ↦
      wickMonomial j c (ω (gibbsMaskedSiteTest 2 N w x))) := by
    simp only [← eval_wick_eq_wickMonomial]
    exact (Polynomial.continuous (Wick.wick c j)).measurable.comp
      ((measurable_pi_apply _).comp (comap_measurable _))
  exact ((hx _ _).const_mul b).add (Finset.measurable_sum _ fun i _ ↦ (hx _ _).const_mul (a i))

/-- A normalized absolute moment bounds a one-sided error event. -/
theorem gibbs_negative_error_markov {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (E : Ω → ℝ) (hE : Measurable E) (t : ℝ) (ht : 0 < t) (p : ℕ) :
    μ {ω | E ω ≤ -t} ≤ ∫⁻ ω, ENNReal.ofReal ((|E ω| / t)^p) ∂μ := by
  apply meas_le_lintegral₀
    (((hE.abs.div_const t).pow_const p).ennreal_ofReal.aemeasurable)
  intro ω hω
  simp only [Set.mem_setOf_eq] at hω
  have hh : 1 ≤ |E ω| / t := (le_div_iff₀ ht).mpr (by linarith [neg_le_abs (E ω)])
  simpa using ENNReal.ofReal_le_ofReal (one_le_pow₀ hh (n := p))

/-- The dynamical cutoff and a single growing moment schedule give an
arbitrarily prescribed exponential bound, provided the normalized moments
of the actual Gaussian cutoff error satisfy the indicated estimate. -/
theorem gibbsNelson_exp_tail_of_moments (k d : ℕ) (hk : 0 < k) (he : Even k)
    (a : Fin k → ℝ) (b : ℝ) (hb : 0 < b) (L mass : ℝ) (hL : 0 < L) (hm : 0 < mass)
    (rate : ℝ)
    (hMom : ∀ᶠ n : ℕ in atTop, ∀ (N : ℕ) [NeZero N],
      let V := gibbsMaskedPolynomialEnergy N k a b L mass (fun _ ↦ 1)
      let W := gibbsMaskedPolynomialEnergy N k a b L mass (gibbsCoarseMask 2 N (n^d))
      let μ := finiteCovarianceGaussianMeasure (latticeCovarianceGJ 2 N (L / (N : ℝ)) mass
        (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm)
      (∫⁻ ω, ENNReal.ofReal (|V ω - W ω| ^ n) ∂μ) ≤
        ENNReal.ofReal (((n : ℝ)/2 * Real.exp (-rate)) ^ n)) :
    ∀ᶠ n : ℕ in atTop, ∀ (N : ℕ) [NeZero N],
      let V := gibbsMaskedPolynomialEnergy N k a b L mass (fun _ ↦ 1)
      let μ := finiteCovarianceGaussianMeasure (latticeCovarianceGJ 2 N (L / (N : ℝ)) mass
        (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm)
      μ {ω | V ω ≤ -(n : ℝ)} ≤ ENNReal.ofReal (Real.exp (-(n : ℝ) * rate)) := by
  filter_upwards [hMom, gibbsNelson_negative_event k d hk he a b hb L mass hL hm,
    eventually_gt_atTop (0 : ℕ)] with n hMom hEvent hn
  intro N _ V μ
  let W := gibbsMaskedPolynomialEnergy N k a b L mass (gibbsCoarseMask 2 N (n^d))
  let t : ℝ := (n : ℝ)/2
  have ht : 0 < t := div_pos (Nat.cast_pos.mpr hn) (by norm_num)
  have hE := (gibbsMaskedPolynomialEnergy_measurable N k a b L mass (fun _ ↦ 1)).sub
    (gibbsMaskedPolynomialEnergy_measurable N k a b L mass (gibbsCoarseMask 2 N (n^d)))
  have hsub : {ω | V ω ≤ -(n : ℝ)} ⊆ {ω | V ω - W ω ≤ -t} := by
    simpa only [t, neg_div] using hEvent N
  refine (measure_mono hsub).trans ((gibbs_negative_error_markov μ (fun ω ↦ V ω - W ω)
    hE t ht n).trans ?_)

  simp_rw [div_pow, ENNReal.ofReal_div_of_pos (pow_pos ht n), div_eq_mul_inv]
  have hF : Measurable (fun ω ↦ ENNReal.ofReal (|V ω - W ω| ^ n)) :=
    (hE.abs.pow_const n).ennreal_ofReal
  rw [lintegral_mul_const _ hF]
  refine (mul_le_mul_left (hMom N) _).trans_eq ?_
  rw [← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos (pow_pos ht n), mul_pow,
    mul_comm (t ^ n), mul_div_cancel_right₀ _ (pow_ne_zero _ ht.ne')]
  congr 1
  rw [← Real.exp_nat_mul]
  ring_nf

#print axioms gibbsNelson_exp_tail_of_moments
end Pphi2Clean.UpstreamLattice
