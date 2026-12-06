import AImathPPhi2Clean.GibbsWickYoungIteration

open scoped NNReal

namespace Pphi2Clean

/-- Powered Young estimate for propagating an existing cutoff error through
one full covariance convolution step. -/
theorem finiteGroupYoung_propagated_error_bound
    {G : Type*} [AddCommGroup G] [Fintype G]
    (e f : G → ℝ≥0) {a b r : ℝ}
    (ha : 1 < a) (hb : 1 < b) (hr : 1 < r)
    (har : a < r) (hbr : b < r)
    (hrel : a⁻¹ + b⁻¹ = 1 + r⁻¹) :
    (∑ x : G, (finiteGroupConvolution e f x) ^ r) ≤
      (∑ x : G, e x ^ a) ^ (r / a) *
        (∑ x : G, f x ^ b) ^ (r / b) := by
  simpa [finiteGroupConvolution] using
    (finiteGroupYoung_rpow e f ha hb hr har hbr hrel)

#print axioms finiteGroupYoung_propagated_error_bound

end Pphi2Clean
