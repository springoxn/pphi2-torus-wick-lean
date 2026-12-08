import AImathPPhi2Clean.GibbsWickYoungIteration

open scoped NNReal

namespace Pphi2Clean

/-- Young bound for a repeated full convolution followed by one tail factor.
This is the analytic estimate used on each term of a telescoping convolution
identity; the algebraic comparison with the full-minus-cutoff difference is
separate. -/
theorem finiteGroupYoung_power_final_tail
    {G : Type*} [AddCommGroup G] [Fintype G]
    (f g : G → ℝ≥0) (u : ℝ) (hu : 1 < u)
    (p : ℕ → ℝ) (n : ℕ)
    (hpn : 1 < p n) (hpnext : 1 < p (n + 1))
    (hinc : p n < p (n + 1)) (huinc : u < p (n + 1))
    (hrec : (p n)⁻¹ + u⁻¹ = 1 + (p (n + 1))⁻¹) :
    (∑ x : G,
      (finiteGroupConvolution (finiteGroupConvolutionPower f n) g x) ^
        (p (n + 1))) ≤
      (∑ x : G, (finiteGroupConvolutionPower f n x) ^ (p n)) ^
          (p (n + 1) / p n) *
        (∑ x : G, g x ^ u) ^ (p (n + 1) / u) := by
  simpa [finiteGroupConvolution] using
    (finiteGroupYoung_rpow (finiteGroupConvolutionPower f n) g
      hpn hu hpnext hinc huinc hrec)

#print axioms finiteGroupYoung_power_final_tail

end Pphi2Clean
