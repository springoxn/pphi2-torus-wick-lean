import AImathPPhi2Clean.GibbsWickYoungIteration

open scoped NNReal

namespace Pphi2Clean

theorem finiteGroupConvolution_mono_left
    {G : Type*} [AddCommGroup G] [Fintype G]
    (f g h : G → ℝ≥0) (hfg : ∀ x, f x ≤ g x) :
    ∀ x, finiteGroupConvolution f h x ≤ finiteGroupConvolution g h x := by
  intro x
  unfold finiteGroupConvolution
  apply Finset.sum_le_sum
  intro y hy
  exact mul_le_mul_of_nonneg_right (hfg y) (by positivity)

theorem finiteGroupConvolution_mono_right
    {G : Type*} [AddCommGroup G] [Fintype G]
    (f g h : G → ℝ≥0) (hgh : ∀ x, g x ≤ h x) :
    ∀ x, finiteGroupConvolution f g x ≤ finiteGroupConvolution f h x := by
  intro x
  unfold finiteGroupConvolution
  apply Finset.sum_le_sum
  intro y hy
  exact mul_le_mul_of_nonneg_left (hgh (x - y)) (by positivity)

theorem finiteGroupConvolutionPower_mono
    {G : Type*} [AddCommGroup G] [Fintype G]
    (f g : G → ℝ≥0) (hfg : ∀ x, f x ≤ g x) :
    ∀ n x, finiteGroupConvolutionPower f n x ≤
      finiteGroupConvolutionPower g n x := by
  intro n
  induction n with
  | zero =>
      intro x
      exact hfg x
  | succ n ih =>
      intro x
      change finiteGroupConvolution
        (finiteGroupConvolutionPower f n) f x ≤
        finiteGroupConvolution
        (finiteGroupConvolutionPower g n) g x
      calc
        finiteGroupConvolution
            (finiteGroupConvolutionPower f n) f x ≤
          finiteGroupConvolution
            (finiteGroupConvolutionPower g n) f x :=
              finiteGroupConvolution_mono_left _ _ _ ih x
        _ ≤ finiteGroupConvolution
            (finiteGroupConvolutionPower g n) g x :=
              finiteGroupConvolution_mono_right _ _ _ hfg x

theorem finiteGroupConvolution_sub_decomposition
    {G : Type*} [AddCommGroup G] [Fintype G]
    (f c g d : G → ℝ≥0)
    (hcf : ∀ x, c x ≤ f x) (hdg : ∀ x, d x ≤ g x) :
    ∀ x, finiteGroupConvolution f g x =
      finiteGroupConvolution c d x +
        finiteGroupConvolution (fun y => f y - c y) g x +
        finiteGroupConvolution c (fun z => g z - d z) x := by
  intro x
  unfold finiteGroupConvolution
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y hy
  have h1 : c y + (f y - c y) = f y := add_tsub_cancel_of_le (hcf y)
  have h2 : d (x - y) + (g (x - y) - d (x - y)) = g (x - y) :=
    add_tsub_cancel_of_le (hdg (x - y))
  calc
    f y * g (x - y) =
        (c y + (f y - c y)) * (d (x - y) + (g (x - y) - d (x - y))) := by
          rw [h1, h2]
    _ = c y * d (x - y) + (f y - c y) *
          (d (x - y) + (g (x - y) - d (x - y))) +
          c y * (g (x - y) - d (x - y)) := by ring
    _ = c y * d (x - y) + (f y - c y) * g (x - y) +
          c y * (g (x - y) - d (x - y)) := by rw [h2]

/-- Recursive positive decomposition of a full-minus-retained covariance power.
The exact identity exposes one propagated previous tail and one new tail. -/
theorem finiteGroupConvolutionPower_succ_difference_decomposition
    {G : Type*} [AddCommGroup G] [Fintype G]
    (f c : G → ℝ≥0) (hcf : ∀ x, c x ≤ f x) :
    ∀ n x, finiteGroupConvolutionPower f (n + 1) x =
      finiteGroupConvolutionPower c (n + 1) x +
        finiteGroupConvolution
          (fun y => finiteGroupConvolutionPower f n y -
            finiteGroupConvolutionPower c n y) f x +
        finiteGroupConvolution (finiteGroupConvolutionPower c n)
          (fun y => f y - c y) x := by
  intro n x
  have hpow := finiteGroupConvolutionPower_mono c f hcf n
  simpa [finiteGroupConvolutionPower] using
    (finiteGroupConvolution_sub_decomposition
      (finiteGroupConvolutionPower f n)
      (finiteGroupConvolutionPower c n) f c hpow hcf x)

#print axioms finiteGroupConvolution_mono_left
#print axioms finiteGroupConvolution_mono_right
#print axioms finiteGroupConvolutionPower_mono
#print axioms finiteGroupConvolution_sub_decomposition
#print axioms finiteGroupConvolutionPower_succ_difference_decomposition

end Pphi2Clean
