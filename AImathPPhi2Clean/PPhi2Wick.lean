import Mathlib

noncomputable section

namespace Pphi2Clean

/-- Scalar Wick monomials, matching the upstream Pphi2 recurrence. -/
def wickMonomial : Nat → Real → Real → Real
  | 0, _, _ => 1
  | 1, _, x => x
  | n + 2, c, x => x * wickMonomial (n + 1) c x - (n + 1 : Real) * c * wickMonomial n c x

@[simp] theorem wickMonomial_zero (c x : Real) : wickMonomial 0 c x = 1 := rfl

@[simp] theorem wickMonomial_one (c x : Real) : wickMonomial 1 c x = x := rfl

theorem wickMonomial_succ_succ (n : Nat) (c x : Real) :
    wickMonomial (n + 2) c x =
      x * wickMonomial (n + 1) c x - (n + 1 : Real) * c * wickMonomial n c x := rfl

theorem wickMonomial_four (c x : Real) :
    wickMonomial 4 c x = x ^ 4 - 6 * c * x ^ 2 + 3 * c ^ 2 := by
  simp [wickMonomial_succ_succ]
  ring

/-- Quartic Wick ordering respects the split into independent Gaussian parts. -/
theorem wickMonomial_four_add (c₁ c₂ x y : Real) :
    wickMonomial 4 (c₁ + c₂) (x + y) =
      wickMonomial 4 c₁ x + 4 * wickMonomial 3 c₁ x * y +
      6 * wickMonomial 2 c₁ x * wickMonomial 2 c₂ y +
      4 * x * wickMonomial 3 c₂ y + wickMonomial 4 c₂ y := by
  simp [wickMonomial_succ_succ, wickMonomial_zero, wickMonomial_one]
  ring

/-- Exact full-to-coarse increment for the stable quartic Wick potential. -/
theorem wickQuarticQuadratic_four_add (g b c₁ c₂ x y : ℝ) :
    g * wickMonomial 4 (c₁ + c₂) (x + y) +
        b * wickMonomial 2 (c₁ + c₂) (x + y) =
      g * wickMonomial 4 c₁ x + b * wickMonomial 2 c₁ x +
        g * (4 * wickMonomial 3 c₁ x * y +
          6 * wickMonomial 2 c₁ x * wickMonomial 2 c₂ y +
          4 * x * wickMonomial 3 c₂ y + wickMonomial 4 c₂ y) +
        b * (2 * x * y + wickMonomial 2 c₂ y) := by
  rw [wickMonomial_four_add]
  simp [wickMonomial_succ_succ, wickMonomial_zero, wickMonomial_one]
  ring

end Pphi2Clean
