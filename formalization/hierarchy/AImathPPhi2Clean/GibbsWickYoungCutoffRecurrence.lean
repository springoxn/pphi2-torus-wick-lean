import AImathPPhi2Clean.GibbsWickYoungMonotone
import AImathPPhi2Clean.WickYoungTriangleInequality

open scoped NNReal

namespace Pphi2Clean

/-- One recursive step for the powered full-minus-coarse convolution error.
The old error and the newly omitted covariance factor contribute separately. -/
theorem finiteGroupConvolutionPower_cutoff_difference_step_bound
    {G : Type*} [AddCommGroup G] [Fintype G]
    (f c : G → ℝ≥0) (hcf : ∀ x, c x ≤ f x) (n : ℕ)
    (p : ℝ) (hp : 1 ≤ p)
    (oldBound newBound : ℝ≥0)
    (hOld : (∑ x : G,
      (finiteGroupConvolution
        (fun y => finiteGroupConvolutionPower f n y -
          finiteGroupConvolutionPower c n y) f x) ^ p) ≤ oldBound)
    (hNew : (∑ x : G,
      (finiteGroupConvolution (finiteGroupConvolutionPower c n)
        (fun y => f y - c y) x) ^ p) ≤ newBound) :
    (∑ x : G,
      (finiteGroupConvolutionPower f (n + 1) x -
        finiteGroupConvolutionPower c (n + 1) x) ^ p) ≤
      (2 : ℝ≥0) ^ p * (oldBound + newBound) := by
  let old : G → ℝ≥0 := fun x =>
    finiteGroupConvolution
      (fun y => finiteGroupConvolutionPower f n y -
        finiteGroupConvolutionPower c n y) f x
  let fresh : G → ℝ≥0 := fun x =>
    finiteGroupConvolution (finiteGroupConvolutionPower c n)
      (fun y => f y - c y) x
  have hdiff (x : G) :
      finiteGroupConvolutionPower f (n + 1) x -
        finiteGroupConvolutionPower c (n + 1) x = old x + fresh x := by
    rw [finiteGroupConvolutionPower_succ_difference_decomposition f c hcf n x]
    dsimp [old, fresh]
    rw [add_assoc, add_tsub_cancel_left]
  calc
    (∑ x : G,
      (finiteGroupConvolutionPower f (n + 1) x -
        finiteGroupConvolutionPower c (n + 1) x) ^ p) ≤
      (2 : ℝ≥0) ^ p *
        ((∑ x : G, old x ^ p) + (∑ x : G, fresh x ^ p)) := by
          simpa only [hdiff] using finitePowerSum_rpow_add_le old fresh p hp
    _ ≤ (2 : ℝ≥0) ^ p * (oldBound + newBound) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (by simpa [old] using hOld) (by simpa [fresh] using hNew))
        (by positivity)

#print axioms finiteGroupConvolutionPower_cutoff_difference_step_bound

end Pphi2Clean
