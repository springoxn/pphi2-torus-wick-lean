import AImathPPhi2Clean.PPhi2Wick
import AImathPPhi2Clean.Wick

open Polynomial

namespace Pphi2Clean

theorem eval_wick_eq_wickMonomial (c x : ℝ) (n : ℕ) :
    (Wick.wick c n).eval x = wickMonomial n c x := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [Wick.wick_add_two, wickMonomial_succ_succ]
    simp [ih0, ih1]

theorem derivative_wick_succ (c : ℝ) (n : ℕ) :
    derivative (Wick.wick c (n + 1)) = C ((n : ℝ) + 1) * Wick.wick c n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => rw [Wick.wick_two]; simp [pow_two]; ring
  | more n ih0 ih1 =>
    change derivative (Wick.wick c ((n + 1) + 2)) =
      C (((n + 2 : ℕ) : ℝ) + 1) * Wick.wick c (n + 2)
    rw [Wick.wick_add_two c (n + 1)]
    simp only [derivative_sub, derivative_mul, derivative_X, one_mul, derivative_C,
      zero_mul, zero_add, ih0, ih1]
    rw [Wick.wick_add_two c n]
    push_cast
    simp only [map_add, map_mul, map_one, map_ofNat]
    ring

theorem wick_raise (c : ℝ) (n : ℕ) :
    Wick.wick c (n + 1) = X * Wick.wick c n - C c * derivative (Wick.wick c n) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Wick.wick_add_two, derivative_wick_succ]
    push_cast
    simp only [map_mul]
    ring

/-- Polynomial Gaussian integration by parts implies the mixed Wick pairing,
    including the case of singular covariance. -/
theorem wick_pairing_of_stein (B : ℝ[X] →ₗ[ℝ] ℝ[X] →ₗ[ℝ] ℝ) (a b k : ℝ)
    (h1 : B 1 1 = 1)
    (hx : ∀ p q, B (X * p) q = a * B (derivative p) q + k * B p (derivative q))
    (hy : ∀ q, B 1 (X * q) = b * B 1 (derivative q)) (n m : ℕ) :
    B (Wick.wick a n) (Wick.wick b m) = if n = m then (n.factorial : ℝ) * k ^ n else 0 := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => simpa using h1
    | succ m =>
      rw [Wick.wick_zero, wick_raise, LinearMap.map_sub, hy]
      simp [← smul_eq_C_mul, smul_eq_mul]
  | succ n ih =>
    rw [wick_raise]
    simp only [LinearMap.map_sub, LinearMap.sub_apply, hx]
    simp only [← smul_eq_C_mul, LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul,
      add_sub_cancel_left]
    cases m with
    | zero => simp
    | succ m =>
      rw [derivative_wick_succ]
      simp only [← smul_eq_C_mul, LinearMap.map_smul, smul_eq_mul, ih, Nat.succ.injEq]
      split <;> rename_i h
      · subst m
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
        ring
      · simp

#print axioms eval_wick_eq_wickMonomial
#print axioms wick_pairing_of_stein

end Pphi2Clean
