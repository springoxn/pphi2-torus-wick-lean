import AImathPPhi2Clean.GibbsLatticeFourierPairing
import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section
open MeasureTheory

namespace Pphi2Clean.UpstreamLattice

theorem integral_weighted_sum_mul_conj {Ω S : Type*} [MeasurableSpace Ω]
    [Fintype S] (μ : Measure Ω) (X : S → Ω → ℝ) (w : S → ℂ)
    (hI : ∀ x y, Integrable (fun ω ↦ (X x ω : ℂ) * (X y ω : ℂ)) μ) :
    (∫ ω, (∑ x, w x * (X x ω : ℂ)) * star (∑ y, w y * (X y ω : ℂ)) ∂μ) =
      ∑ x, ∑ y, (w x * star (w y)) *
        (∫ ω, (X x ω : ℂ) * (X y ω : ℂ) ∂μ) := by
  classical
  have hterm (x y : S) : Integrable
      (fun ω ↦ (w x * star (w y)) * ((X x ω : ℂ) * (X y ω : ℂ))) μ :=
    (hI x y).const_mul (w x * star (w y))
  have hexpand (ω : Ω) :
      (∑ x, w x * (X x ω : ℂ)) * star (∑ y, w y * (X y ω : ℂ)) =
        ∑ x, ∑ y, (w x * star (w y)) *
          ((X x ω : ℂ) * (X y ω : ℂ)) := by
    simp only [star_sum, star_mul, Complex.star_def, Complex.conj_ofReal]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    ring_nf
  calc
    _ = ∫ ω, ∑ x, ∑ y, (w x * star (w y)) *
          ((X x ω : ℂ) * (X y ω : ℂ)) ∂μ := by
      congr 1
      funext ω
      exact hexpand ω
    _ = ∑ x, ∑ y, ∫ ω, (w x * star (w y)) *
          ((X x ω : ℂ) * (X y ω : ℂ)) ∂μ := by
      rw [integral_finsetSum _ (fun x _ =>
        integrable_finsetSum _ (fun y _ => hterm x y))]
      simp_rw [integral_finsetSum _ (fun y _ => hterm _ y)]
    _ = ∑ x, ∑ y, (w x * star (w y)) *
          (∫ ω, (X x ω : ℂ) * (X y ω : ℂ) ∂μ) := by
      simp_rw [integral_const_mul]

theorem integral_weighted_two_sums_mul_conj {Ω S : Type*} [MeasurableSpace Ω]
    [Fintype S] (μ : Measure Ω) (X Y : S → Ω → ℝ) (w : S → ℂ)
    (hI : ∀ x y, Integrable (fun ω ↦ (X x ω : ℂ) * (Y y ω : ℂ)) μ) :
    (∫ ω, (∑ x, w x * (X x ω : ℂ)) * star (∑ y, w y * (Y y ω : ℂ)) ∂μ) =
      ∑ x, ∑ y, (w x * star (w y)) *
        (∫ ω, (X x ω : ℂ) * (Y y ω : ℂ) ∂μ) := by
  classical
  have hterm (x y : S) : Integrable
      (fun ω ↦ (w x * star (w y)) * ((X x ω : ℂ) * (Y y ω : ℂ))) μ :=
    (hI x y).const_mul (w x * star (w y))
  have hexpand (ω : Ω) :
      (∑ x, w x * (X x ω : ℂ)) * star (∑ y, w y * (Y y ω : ℂ)) =
        ∑ x, ∑ y, (w x * star (w y)) *
          ((X x ω : ℂ) * (Y y ω : ℂ)) := by
    simp only [star_sum, star_mul, Complex.star_def, Complex.conj_ofReal]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    ring_nf
  calc
    _ = ∫ ω, ∑ x, ∑ y, (w x * star (w y)) *
          ((X x ω : ℂ) * (Y y ω : ℂ)) ∂μ := by
      congr 1
      funext ω
      exact hexpand ω
    _ = ∑ x, ∑ y, ∫ ω, (w x * star (w y)) *
          ((X x ω : ℂ) * (Y y ω : ℂ)) ∂μ := by
      rw [integral_finsetSum _ (fun x _ =>
        integrable_finsetSum _ (fun y _ => hterm x y))]
      simp_rw [integral_finsetSum _ (fun y _ => hterm _ y)]
    _ = ∑ x, ∑ y, (w x * star (w y)) *
          (∫ ω, (X x ω : ℂ) * (Y y ω : ℂ) ∂μ) := by
      simp_rw [integral_const_mul]

theorem gibbsWickFourier_coefficient_second_moment
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (d N j : ℕ) [NeZero N]
    (X : FinLatticeSites d N → Ω → ℝ)
    (b : FinLatticeSites d N → ℂ) (q : FinLatticeSites d N)
    (hI : ∀ x y, Integrable
      (fun ω ↦ (X x ω : ℂ) * (X y ω : ℂ)) μ)
    (hW : ∀ x y,
      (∫ ω, (X x ω : ℂ) * (X y ω : ℂ) ∂μ) =
        (j.factorial : ℂ) *
          (∑ p, b p * periodicFourierCharacter d N p (x-y)) ^ j) :
    (∫ ω,
      (∑ x : FinLatticeSites d N,
        periodicFourierCharacter d N (-q) x * (X x ω : ℂ)) *
      star (∑ y : FinLatticeSites d N,
        periodicFourierCharacter d N (-q) y * (X y ω : ℂ)) ∂μ) =
      (j.factorial : ℂ) * (N : ℂ) ^ (2*d) *
        (∑ p : Fin j → FinLatticeSites d N,
          if (∑ i, p i) = q then ∏ i, b (p i) else 0) := by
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
  calc
    (∑ y : FinLatticeSites d N, ∑ x : FinLatticeSites d N,
        periodicFourierCharacter d N (-q) (x-y) *
          ((j.factorial : ℂ) *
            (∑ p, b p * periodicFourierCharacter d N p (x-y)) ^ j)) =
      (j.factorial : ℂ) *
        (∑ y : FinLatticeSites d N, ∑ x : FinLatticeSites d N,
          periodicFourierCharacter d N (-q) (x-y) *
            (∑ p, b p * periodicFourierCharacter d N p (x-y)) ^ j) := by
      calc
        _ = ∑ y, ∑ x, (j.factorial : ℂ) *
              (periodicFourierCharacter d N (-q) (x-y) *
                (∑ p, b p * periodicFourierCharacter d N p (x-y)) ^ j) := by
          apply Finset.sum_congr rfl
          intro y _
          apply Finset.sum_congr rfl
          intro x _
          ring
        _ = ∑ y, (j.factorial : ℂ) *
              (∑ x, periodicFourierCharacter d N (-q) (x-y) *
                (∑ p, b p * periodicFourierCharacter d N p (x-y)) ^ j) := by
          simp_rw [← Finset.mul_sum]
        _ = _ := by rw [← Finset.mul_sum]
    _ = (j.factorial : ℂ) *
        ((N : ℂ) ^ (2*d) *
          ∑ p : Fin j → FinLatticeSites d N,
            if (∑ i, p i) = q then ∏ i, b (p i) else 0) := by
      rw [gibbsFourier_sum_pair_kernel_pow_at]
    _ = (j.factorial : ℂ) * (N : ℂ) ^ (2*d) *
          ∑ p : Fin j → FinLatticeSites d N,
            if (∑ i, p i) = q then ∏ i, b (p i) else 0 := by ring

theorem gibbsWickFourier_cross_coefficient_second_moment
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (d N j : ℕ) [NeZero N]
    (X Y : FinLatticeSites d N → Ω → ℝ)
    (b : FinLatticeSites d N → ℂ) (q : FinLatticeSites d N)
    (hI : ∀ x y, Integrable
      (fun ω ↦ (X x ω : ℂ) * (Y y ω : ℂ)) μ)
    (hW : ∀ x y,
      (∫ ω, (X x ω : ℂ) * (Y y ω : ℂ) ∂μ) =
        (j.factorial : ℂ) *
          (∑ p, b p * periodicFourierCharacter d N p (x-y)) ^ j) :
    (∫ ω,
      (∑ x : FinLatticeSites d N,
        periodicFourierCharacter d N (-q) x * (X x ω : ℂ)) *
      star (∑ y : FinLatticeSites d N,
        periodicFourierCharacter d N (-q) y * (Y y ω : ℂ)) ∂μ) =
      (j.factorial : ℂ) * (N : ℂ) ^ (2*d) *
        (∑ p : Fin j → FinLatticeSites d N,
          if (∑ i, p i) = q then ∏ i, b (p i) else 0) := by
  classical
  rw [integral_weighted_two_sums_mul_conj μ X Y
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
  calc
    (∑ y : FinLatticeSites d N, ∑ x : FinLatticeSites d N,
        periodicFourierCharacter d N (-q) (x-y) *
          ((j.factorial : ℂ) *
            (∑ p, b p * periodicFourierCharacter d N p (x-y)) ^ j)) =
      (j.factorial : ℂ) *
        (∑ y : FinLatticeSites d N, ∑ x : FinLatticeSites d N,
          periodicFourierCharacter d N (-q) (x-y) *
            (∑ p, b p * periodicFourierCharacter d N p (x-y)) ^ j) := by
      calc
        _ = ∑ y, ∑ x, (j.factorial : ℂ) *
              (periodicFourierCharacter d N (-q) (x-y) *
                (∑ p, b p * periodicFourierCharacter d N p (x-y)) ^ j) := by
          apply Finset.sum_congr rfl
          intro y _
          apply Finset.sum_congr rfl
          intro x _
          ring
        _ = ∑ y, (j.factorial : ℂ) *
              (∑ x, periodicFourierCharacter d N (-q) (x-y) *
                (∑ p, b p * periodicFourierCharacter d N p (x-y)) ^ j) := by
          simp_rw [← Finset.mul_sum]
        _ = _ := by rw [← Finset.mul_sum]
    _ = (j.factorial : ℂ) *
        ((N : ℂ) ^ (2*d) *
          ∑ p : Fin j → FinLatticeSites d N,
            if (∑ i, p i) = q then ∏ i, b (p i) else 0) := by
      rw [gibbsFourier_sum_pair_kernel_pow_at]
    _ = (j.factorial : ℂ) * (N : ℂ) ^ (2*d) *
          ∑ p : Fin j → FinLatticeSites d N,
            if (∑ i, p i) = q then ∏ i, b (p i) else 0 := by ring

theorem gibbsWickFourier_error_second_moment_of_covariance
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (d N j : ℕ) [NeZero N]
    (D : FinLatticeSites d N → Ω → ℝ)
    (b bK : FinLatticeSites d N → ℂ) (q : FinLatticeSites d N)
    (hI : ∀ x y, Integrable
      (fun ω ↦ (D x ω : ℂ) * (D y ω : ℂ)) μ)
    (hD : ∀ x y,
      (∫ ω, (D x ω : ℂ) * (D y ω : ℂ) ∂μ) =
        (j.factorial : ℂ) *
          ((∑ p, b p * periodicFourierCharacter d N p (x-y)) ^ j -
            (∑ p, bK p * periodicFourierCharacter d N p (x-y)) ^ j)) :
    (∫ ω,
      (∑ x : FinLatticeSites d N,
        periodicFourierCharacter d N (-q) x * (D x ω : ℂ)) *
      star (∑ y : FinLatticeSites d N,
        periodicFourierCharacter d N (-q) y * (D y ω : ℂ)) ∂μ) =
      (j.factorial : ℂ) * (N : ℂ) ^ (2*d) *
        ((∑ p : Fin j → FinLatticeSites d N,
          if (∑ i, p i) = q then ∏ i, b (p i) else 0) -
         (∑ p : Fin j → FinLatticeSites d N,
          if (∑ i, p i) = q then ∏ i, bK (p i) else 0)) := by
  classical
  rw [integral_weighted_sum_mul_conj μ D
    (fun x ↦ periodicFourierCharacter d N (-q) x) hI]
  simp_rw [hD]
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
  calc
    (∑ y : FinLatticeSites d N, ∑ x : FinLatticeSites d N,
        periodicFourierCharacter d N (-q) (x-y) *
          ((j.factorial : ℂ) *
            ((∑ p, b p * periodicFourierCharacter d N p (x-y)) ^ j -
              (∑ p, bK p * periodicFourierCharacter d N p (x-y)) ^ j))) =
      (j.factorial : ℂ) *
        ((∑ y : FinLatticeSites d N, ∑ x : FinLatticeSites d N,
            periodicFourierCharacter d N (-q) (x-y) *
              (∑ p, b p * periodicFourierCharacter d N p (x-y)) ^ j) -
         (∑ y : FinLatticeSites d N, ∑ x : FinLatticeSites d N,
            periodicFourierCharacter d N (-q) (x-y) *
              (∑ p, bK p * periodicFourierCharacter d N p (x-y)) ^ j)) := by
      calc
        _ = ∑ y : FinLatticeSites d N, ∑ x : FinLatticeSites d N,
              (j.factorial : ℂ) *
                (periodicFourierCharacter d N (-q) (x-y) *
                  (∑ p, b p * periodicFourierCharacter d N p (x-y)) ^ j -
                 periodicFourierCharacter d N (-q) (x-y) *
                  (∑ p, bK p * periodicFourierCharacter d N p (x-y)) ^ j) := by
          apply Finset.sum_congr rfl
          intro y _
          apply Finset.sum_congr rfl
          intro x _
          ring
        _ = (j.factorial : ℂ) *
              ((∑ y : FinLatticeSites d N, ∑ x : FinLatticeSites d N,
                  periodicFourierCharacter d N (-q) (x-y) *
                    (∑ p, b p * periodicFourierCharacter d N p (x-y)) ^ j) -
               (∑ y : FinLatticeSites d N, ∑ x : FinLatticeSites d N,
                  periodicFourierCharacter d N (-q) (x-y) *
                    (∑ p, bK p * periodicFourierCharacter d N p (x-y)) ^ j)) := by
          simp_rw [mul_sub]
          simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = (j.factorial : ℂ) *
        ((N : ℂ) ^ (2*d) *
          (∑ p : Fin j → FinLatticeSites d N,
            if (∑ i, p i) = q then ∏ i, b (p i) else 0) -
         (N : ℂ) ^ (2*d) *
          (∑ p : Fin j → FinLatticeSites d N,
            if (∑ i, p i) = q then ∏ i, bK (p i) else 0)) := by
      rw [gibbsFourier_sum_pair_kernel_pow_at,
        gibbsFourier_sum_pair_kernel_pow_at]
    _ = (j.factorial : ℂ) * (N : ℂ) ^ (2*d) *
        ((∑ p : Fin j → FinLatticeSites d N,
          if (∑ i, p i) = q then ∏ i, b (p i) else 0) -
         (∑ p : Fin j → FinLatticeSites d N,
          if (∑ i, p i) = q then ∏ i, bK (p i) else 0)) := by ring

theorem integral_wick_difference_pairing
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X Y Z W : Ω → ℝ)
    (hXX : Integrable (fun ω ↦ (X ω : ℂ) * (Y ω : ℂ)) μ)
    (hXZ : Integrable (fun ω ↦ (X ω : ℂ) * (Z ω : ℂ)) μ)
    (hWY : Integrable (fun ω ↦ (W ω : ℂ) * (Y ω : ℂ)) μ)
    (hWZ : Integrable (fun ω ↦ (W ω : ℂ) * (Z ω : ℂ)) μ) :
    (∫ ω, ((X ω - W ω : ℝ) : ℂ) * ((Y ω - Z ω : ℝ) : ℂ) ∂μ) =
      (∫ ω, (X ω : ℂ) * (Y ω : ℂ) ∂μ) -
      (∫ ω, (X ω : ℂ) * (Z ω : ℂ) ∂μ) -
      (∫ ω, (W ω : ℂ) * (Y ω : ℂ) ∂μ) +
      (∫ ω, (W ω : ℂ) * (Z ω : ℂ) ∂μ) := by
  have hA : Integrable (fun ω ↦
      (X ω : ℂ) * (Y ω : ℂ) - (X ω : ℂ) * (Z ω : ℂ)) μ := hXX.sub hXZ
  have hB : Integrable (fun ω ↦
      (W ω : ℂ) * (Y ω : ℂ) - (W ω : ℂ) * (Z ω : ℂ)) μ := hWY.sub hWZ
  have hsum : Integrable (fun ω ↦
      ((X ω : ℂ) * (Y ω : ℂ) - (X ω : ℂ) * (Z ω : ℂ)) -
        ((W ω : ℂ) * (Y ω : ℂ) - (W ω : ℂ) * (Z ω : ℂ))) μ := hA.sub hB
  calc
    _ = ∫ ω, ((X ω : ℂ) * (Y ω : ℂ) - (X ω : ℂ) * (Z ω : ℂ)) -
        ((W ω : ℂ) * (Y ω : ℂ) - (W ω : ℂ) * (Z ω : ℂ)) ∂μ := by
      apply integral_congr_ae
      filter_upwards with ω
      push_cast
      ring
    _ = _ := by
      rw [integral_sub hA hB, integral_sub hXX hXZ, integral_sub hWY hWZ]
      ring

#print axioms integral_weighted_sum_mul_conj
#print axioms gibbsWickFourier_coefficient_second_moment
#print axioms integral_weighted_two_sums_mul_conj
#print axioms gibbsWickFourier_cross_coefficient_second_moment
#print axioms gibbsWickFourier_error_second_moment_of_covariance
#print axioms integral_wick_difference_pairing

end Pphi2Clean.UpstreamLattice
