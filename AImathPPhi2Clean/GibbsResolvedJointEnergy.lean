import AImathPPhi2Clean.GibbsActualCommonNoise

noncomputable section
open MeasureTheory ProbabilityTheory
namespace Pphi2Clean.UpstreamLattice
open Pphi2Clean.Continuum

/-- The resolved site block and actual coarse Wick energy share the same noise. -/
theorem gibbsResolvedSiteMode_coarseEnergy_joint_map {N m k R : ℕ} [NeZero N]
    (L mass : ℝ) (hL : 0 < L) (hm : 0 < mass) (hbox : 4 * R < N)
    (hdegree : k * R < N) (a : Fin k → ℝ) (lead : ℝ)
    (p : Fin m → Fin 2 → ℤ) (b : Fin m → Bool)
    (hp : ∀ j l, |p j l| ≤ (R : ℤ))
    (hinj : Function.Injective (fun j => (p j, b j)))
    (hrep : ∀ i j, p i = -p j → p i = p j)
    (re im : (Fin 2 → Fin (2 * R + 1)) → Fin m)
    (s : (Fin 2 → Fin (2 * R + 1)) → Bool)
    (hre : ∀ q, b (re q) = false) (him : ∀ q, b (im q) = true)
    (hparts : ∀ q, p (im q) = p (re q))
    (hr : ∀ q, torusIntegerFrequencyMode 2 R q = if s q then -p (re q) else p (re q)) :
    let Q := (gibbsWickPotential k a lead (gibbsCoarsePointVariance 2 N R L mass)).map
      Complex.ofRealHom
    let A := fun (ω : WeakDual ℝ (FinLatticeField 2 N)) j =>
      if b j then (gibbsSiteMode 2 N ω (integerLatticeMode 2 N (p j))).im
      else (gibbsSiteMode 2 N ω (integerLatticeMode 2 N (p j))).re
    let G := fun (z : Fin m → ℝ) => (L : ℂ)^2 *
      gibbsZeroModePolynomial (torusIntegerFrequencyMode 2 R) k Q.coeff (fun q =>
        let w : ℂ := ⟨z (re q), z (im q)⟩
        if s q then star w else w)
    let E := fun ω => (gibbsMaskedPolynomialEnergy N k a lead L mass (gibbsCoarseMask 2 N R) ω : ℂ)
    let μ := finiteCovarianceGaussianMeasure (latticeCovarianceGJ 2 N (L / (N : ℝ)) mass
      (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm)
    let σ := fun j => gibbsResolvedModeAmplitude 2 N L mass (p j) (b j)
    μ.map (fun ω => (A ω, E ω)) =
      (Measure.pi (fun _ : Fin m => gaussianReal 0 1)).map (fun z =>
        let y := fun j => σ j * z j
        (y, G y)) := by
  intro Q A G E μ σ
  classical
  have hA : Measurable A := by
    apply measurable_pi_lambda
    intro j
    simp only [A, gibbsSiteMode_part_eq_probe]
    exact (measurable_pi_apply _).comp (comap_measurable _)
  have hG : Measurable G := by
    apply Continuous.measurable
    let W := fun (z : Fin m → ℝ) q =>
      let w : ℂ := ⟨z (re q), z (im q)⟩
      if s q then star w else w
    have hW : Continuous W := by
      apply continuous_pi
      intro q
      dsimp only [W]
      have hw : Continuous (fun z : Fin m → ℝ => (⟨z (re q), z (im q)⟩ : ℂ)) := by
        have he (z : Fin m → ℝ) : (⟨z (re q), z (im q)⟩ : ℂ) =
            (z (re q) : ℂ) + (z (im q) : ℂ) * Complex.I := by
          apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
        simp_rw [he]
        fun_prop
      split_ifs <;> fun_prop
    exact continuous_const.mul ((gibbsZeroModePolynomial_continuous
      (torusIntegerFrequencyMode 2 R) k).comp (continuous_const.prodMk hW))
  have hE (ω : WeakDual ℝ (FinLatticeField 2 N)) : E ω = G (A ω) := by
    dsimp only [E, G]
    rw [gibbsCoarsePolynomialEnergy_eq_boxZeroMode N k R L mass hL.ne' hbox hdegree a lead ω]
    change (L : ℂ)^2 * gibbsZeroModePolynomial _ k Q.coeff _ = _
    congr 2
    funext q
    have hw : (⟨A ω (re q), A ω (im q)⟩ : ℂ) =
        gibbsSiteMode 2 N ω (integerLatticeMode 2 N (p (re q))) := by
      apply Complex.ext <;> simp [A, hre, him, hparts]
    rw [hw, hr q]
    cases hs : s q
    · rfl
    · simp only [ite_true]
      rw [show integerLatticeMode 2 N (-p (re q)) = -integerLatticeMode 2 N (p (re q)) from
        funext fun l => Int.cast_neg (p (re q) l), gibbsSiteMode_neg]
  let F := fun z : Fin m → ℝ => (z, G z)
  have hF : Measurable F := measurable_id.prodMk hG
  have hσ : Measurable (fun (z : Fin m → ℝ) j => σ j * z j) := by fun_prop
  have hfst : (gibbsFiniteCommonNoiseCoupling σ σ).map Prod.fst =
      (Measure.pi (fun _ : Fin m => gaussianReal 0 1)).map (fun z j => σ j * z j) := by
    rw [gibbsFiniteCommonNoiseCoupling, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have hM : μ.map A = (gibbsFiniteCommonNoiseCoupling σ σ).map Prod.fst :=
    gibbsResolvedSiteMode_commonNoise_firstMarginal (by omega) L mass hL hm p b hp hinj hrep σ
  rw [show (fun ω => (A ω, E ω)) = F ∘ A from funext fun ω => Prod.ext rfl (hE ω)]
  rw [← Measure.map_map hF hA, hM, hfst, Measure.map_map hF hσ]
  rfl

#print axioms gibbsResolvedSiteMode_coarseEnergy_joint_map
end Pphi2Clean.UpstreamLattice
