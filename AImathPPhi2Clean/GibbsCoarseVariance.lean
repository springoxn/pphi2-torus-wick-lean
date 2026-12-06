import AImathPPhi2Clean.GibbsFrequencyShell
import Mathlib.NumberTheory.Harmonic.Bounds

noncomputable section
namespace Pphi2Clean.UpstreamLattice
open Pphi2Clean.Continuum

private theorem gibbsCoarseMask_eq_zero_of_radius (N R : ℕ) [NeZero N]
    (p : FinLatticeSites 2 N) (h : 2 * R < periodicFrequencyRadius 2 N p) :
    gibbsCoarseMask 2 N R p = 0 := by
  have hn : ¬ N ≤ 4 * R := by
    intro hn
    have hb : periodicFrequencyRadius 2 N p ≤ 2 * R := by
      apply (periodicFrequencyRadius_le_iff 2 N p _).mpr
      intro i
      have hh := ZMod.val_lt (p i)
      omega
    omega
  simp [gibbsCoarseMask, hn, show ¬ periodicFrequencyRadius 2 N p ≤ R by omega]

/-- Point variance of the actual coarse lattice field, uniformly in the mesh. -/
theorem gibbsCoarseVariance_le_log (N R : ℕ) [NeZero N] (L mass : ℝ)
    (hL : 0 < L) (hm : 0 < mass) :
    let C := L⁻¹ ^ (2 : ℕ) / min (mass ^ 2) (16 / L ^ 2)
    let c := (∑ p, gibbsLatticeMultiplier 2 N L mass (gibbsCoarseMask 2 N R) p).re
    0 ≤ c ∧ c ≤ 16 * C * (1 + Real.log ((2 * R : ℕ) + 1)) := by
  dsimp only
  let C : ℝ := L⁻¹ ^ (2 : ℕ) / min (mass ^ 2) (16 / L ^ 2)
  let ρ := periodicFrequencyRadius 2 N
  let F (p : FinLatticeSites 2 N) :=
    (gibbsLatticeMultiplier 2 N L mass (gibbsCoarseMask 2 N R) p).re
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hb (p : FinLatticeSites 2 N) : 0 ≤ gibbsMassWeight 2 N L mass p :=
    div_nonneg (by positivity) (fixedVolumeMassSymbolReal_pos 2 N L mass hm p).le
  have hF (p : FinLatticeSites 2 N) : F p = 0 ∨ F p = gibbsMassWeight 2 N L mass p := by
    rcases gibbsCoarseMask_binary 2 N R p with h | h
    · left; simp [F, gibbsLatticeMultiplier, h]
    · right
      have he : gibbsLatticeMultiplier 2 N L mass (gibbsCoarseMask 2 N R) p =
          (gibbsMassWeight 2 N L mass p : ℂ) := by
        simp [gibbsLatticeMultiplier, h, fixedVolumeMassSymbol_eq_real, gibbsMassWeight, div_eq_mul_inv]
      exact congrArg Complex.re he
  have hF0 (p : FinLatticeSites 2 N) : 0 ≤ F p := by rcases hF p with h | h <;> simp [h, hb]
  have hFb (p : FinLatticeSites 2 N) : F p ≤ gibbsMassWeight 2 N L mass p := by
    rcases hF p with h | h <;> simp [h, hb]
  rw [Complex.re_sum]
  change 0 ≤ ∑ p, F p ∧ _
  refine ⟨Finset.sum_nonneg fun p _ ↦ hF0 p, ?_⟩
  let s := Finset.univ.filter (fun p ↦ ρ p ≤ 2 * R)
  let t := Finset.range (2 * R + 1)
  have hcut : (∑ p, F p) = ∑ p ∈ s, F p := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro p _ hp
    have hr : 2 * R < ρ p := by simpa [s] using hp
    simp [F, gibbsLatticeMultiplier, gibbsCoarseMask_eq_zero_of_radius N R p hr]
  rw [hcut, ← Finset.sum_fiberwise_of_maps_to (t := t) (g := ρ)
    (fun p hp ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hp).2)) F]
  calc
    _ ≤ ∑ r ∈ t, 16 * C * ((r : ℝ) + 1)⁻¹ := by
      apply Finset.sum_le_sum
      intro r _
      let z := (r : ℝ) + 1
      have hz : 0 < z := by dsimp [z]; positivity
      have hpt (p : FinLatticeSites 2 N) (hp : ρ p = r) : F p ≤ 2*C / z^2 := by
        have h := gibbsMassWeight_le_radius 2 N L mass hL hm p
        change gibbsMassWeight 2 N L mass p ≤ C / (1 + (ρ p : ℝ)^2) at h
        rw [hp] at h
        apply (hFb p).trans (h.trans ?_)
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        have hs : z ^ 2 ≤ 2 * (1 + (r : ℝ)^2) := by
          dsimp [z]; nlinarith [sq_nonneg ((r : ℝ) - 1)]
        nlinarith only [mul_le_mul_of_nonneg_left hs hC]
      calc
        _ ≤ ∑ p ∈ Finset.univ.filter (fun p ↦ ρ p = r), F p := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro p hp
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
          · exact fun p _ _ ↦ hF0 p
        _ ≤ ∑ _p ∈ Finset.univ.filter (fun p ↦ ρ p = r), 2*C / z^2 :=
          Finset.sum_le_sum fun p hp ↦ hpt p (Finset.mem_filter.mp hp).2
        _ ≤ (8 * z) * (2*C / z^2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have hc := gibbsFrequencyShell_card N r
          have hc' : (↑(Finset.univ.filter (fun p ↦ ρ p = r)).card : ℝ) ≤ ↑(8*r+4 : ℕ) := by
            exact_mod_cast hc
          push_cast at hc'
          dsimp [z]; linarith
        _ = _ := by
          change 8*z*(2*C/z^2) = 16*C*z⁻¹
          field_simp <;> ring
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have he : (harmonic (2 * R + 1) : ℝ) = ∑ r ∈ t, ((r : ℝ) + 1)⁻¹ := by
        simp [harmonic, t, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, Nat.cast_add]
      rw [← he]
      simpa only [Nat.cast_add, Nat.cast_one] using harmonic_le_one_add_log (2 * R + 1)

#print axioms gibbsCoarseVariance_le_log
end Pphi2Clean.UpstreamLattice
