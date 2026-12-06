import AImathPPhi2Clean.GibbsProductStein

open MeasureTheory ProbabilityTheory Polynomial

namespace Pphi2Clean.Continuum

private def gibbsLinear {n : ℕ} (a z : Fin n → ℝ) : ℝ := ∑ i, z i * a i

private noncomputable def gibbsSlice {n : ℕ} (i : Fin (n+1))
    (a : Fin (n+1) → ℝ) (z : Fin n → ℝ) : ℝ[X] :=
  X * C (a i) + C (∑ j, z j * a (i.succAbove j))

private theorem gibbsSlice_eval {n : ℕ} (i : Fin (n+1))
    (a : Fin (n+1) → ℝ) (x : ℝ) (z : Fin n → ℝ) :
    (gibbsSlice i a z).eval x = gibbsLinear a (i.insertNth x z) := by
  unfold gibbsLinear gibbsSlice
  rw [Fin.sum_univ_succAbove _ i]
  simp only [eval_add, eval_mul, eval_X, eval_C, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

/-- Integration by parts along a linear combination of independent Gaussian coordinates. -/
theorem productGaussian_linear_polynomial_stein {n : ℕ} (a b : Fin (n+1) → ℝ)
    (p q : ℝ[X]) :
    let μ := LatticeGaussian.productGaussian (n+1) 1
    let A := gibbsLinear a
    let B := gibbsLinear b
    (∀ i, Integrable (fun z ↦ z i * (p.eval (A z) * q.eval (B z))) μ) →
    Integrable (fun z ↦ p.derivative.eval (A z) * q.eval (B z)) μ →
    Integrable (fun z ↦ p.eval (A z) * q.derivative.eval (B z)) μ →
    (∫ z, A z * (p.eval (A z) * q.eval (B z)) ∂μ) =
      (∑ i, a i * a i) * (∫ z, p.derivative.eval (A z) * q.eval (B z) ∂μ) +
      (∑ i, a i * b i) * (∫ z, p.eval (A z) * q.derivative.eval (B z) ∂μ) := by
  dsimp only
  intro hi h₁ h₂
  let μ := LatticeGaussian.productGaussian (n+1) 1
  let F := fun z ↦ p.eval (gibbsLinear a z) * q.eval (gibbsLinear b z)
  let D₁ := fun z ↦ p.derivative.eval (gibbsLinear a z) * q.eval (gibbsLinear b z)
  let D₂ := fun z ↦ p.eval (gibbsLinear a z) * q.derivative.eval (gibbsLinear b z)
  have h (i : Fin (n+1)) : (∫ z, z i * F z ∂μ) =
      a i * (∫ z, D₁ z ∂μ) + b i * (∫ z, D₂ z ∂μ) := by
    have ha := h₁.const_mul (a i)
    have hb := h₂.const_mul (b i)
    have he := productGaussian_coordinate_stein i F
      (fun z ↦ a i * D₁ z + b i * D₂ z)
      (fun z ↦ p.comp (gibbsSlice i a z) * q.comp (gibbsSlice i b z))
      (fun x z ↦ by simp [F, eval_comp, gibbsSlice_eval])
      (fun x z ↦ by
        simp only [D₁, D₂, derivative_mul, derivative_comp, eval_add, eval_mul,
          eval_comp, gibbsSlice_eval]
        have hd (v : Fin (n+1) → ℝ) : (gibbsSlice i v z).derivative.eval x = v i := by
          simp [gibbsSlice, derivative_mul]
        rw [hd, hd]
        ring)
      (hi i) (ha.add hb)
    rw [integral_add ha hb, integral_const_mul, integral_const_mul] at he
    exact he
  change (∫ z, gibbsLinear a z * F z ∂μ) = _
  have hs (z : Fin (n+1) → ℝ) : gibbsLinear a z * F z = ∑ i, a i * (z i * F z) := by
    unfold gibbsLinear
    rw [Finset.sum_mul]
    congr 1; funext i; ring
  simp_rw [hs]
  rw [integral_finsetSum _ (fun i _ ↦ (hi i).const_mul (a i))]
  simp_rw [integral_const_mul]
  change (∑ i : Fin (n+1), a i * (∫ z, z i * F z ∂μ)) =
    (∑ i, a i * a i) * (∫ z, D₁ z ∂μ) + (∑ i, a i * b i) * (∫ z, D₂ z ∂μ)
  simp_rw [h, mul_add, ← mul_assoc]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]

#print axioms productGaussian_linear_polynomial_stein

end Pphi2Clean.Continuum
