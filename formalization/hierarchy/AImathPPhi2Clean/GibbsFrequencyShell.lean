import AImathPPhi2Clean.GibbsLatticeEnergyBound

noncomputable section
namespace Pphi2Clean.UpstreamLattice
open Pphi2Clean.Continuum

private def coordRadius (N : ℕ) [NeZero N] (x : ZMod N) : ℕ := min x.val (N - x.val)

private theorem coord_band_card (N r : ℕ) [NeZero N] :
    (Finset.univ.filter (fun x : ZMod N ↦ coordRadius N x ≤ r)).card ≤ 2 * r + 1 := by
  let s := Finset.univ.filter (fun x : ZMod N ↦ coordRadius N x ≤ r)
  let e : ZMod N ↪ ℕ := ⟨ZMod.val, fun x y h ↦ by
    simpa only [ZMod.natCast_zmod_val] using congrArg (fun n : ℕ ↦ (n : ZMod N)) h⟩
  have h : s.map e ⊆ Finset.range (r+1) ∪ Finset.Ico (N-r) N := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    have hx' : min x.val (N-x.val) ≤ r := (Finset.mem_filter.mp hx).2
    have hv := ZMod.val_lt x
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    change x.val < r+1 ∨ (N-r ≤ x.val ∧ x.val < N)
    omega
  have hc := (Finset.card_le_card h).trans (Finset.card_union_le _ _)
  simp only [Finset.card_map, Finset.card_range, Nat.card_Ico] at hc
  change s.card ≤ _
  omega

private theorem coord_edge_card (N r : ℕ) [NeZero N] :
    (Finset.univ.filter (fun x : ZMod N ↦ coordRadius N x = r)).card ≤ 2 := by
  let s := Finset.univ.filter (fun x : ZMod N ↦ coordRadius N x = r)
  let e : ZMod N ↪ ℕ := ⟨ZMod.val, fun x y h ↦ by
    simpa only [ZMod.natCast_zmod_val] using congrArg (fun n : ℕ ↦ (n : ZMod N)) h⟩
  have h : s.map e ⊆ ({r,N-r} : Finset ℕ) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    have hx' : min x.val (N-x.val) = r := (Finset.mem_filter.mp hx).2
    have hv := ZMod.val_lt x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    change x.val = r ∨ x.val = N-r
    omega
  simpa [s] using (Finset.card_le_card h).trans (Finset.card_insert_le _ _)

/-- The two-dimensional periodic frequency sphere has at most `8*r+4`
residues, including the small and even grids. -/
theorem gibbsFrequencyShell_card (N r : ℕ) [NeZero N] :
    (Finset.univ.filter (fun p : FinLatticeSites 2 N ↦ periodicFrequencyRadius 2 N p = r)).card
      ≤ 8 * r + 4 := by
  let s := Finset.univ.filter (fun p : FinLatticeSites 2 N ↦ periodicFrequencyRadius 2 N p = r)
  let a := Finset.univ.filter (fun x : ZMod N ↦ coordRadius N x = r)
  let b := Finset.univ.filter (fun x : ZMod N ↦ coordRadius N x ≤ r)
  let e := (finTwoArrowEquiv (ZMod N)).toEmbedding
  have hm : s.map e ⊆ a ×ˢ b ∪ b ×ˢ a := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hz
    have hr : periodicFrequencyRadius 2 N p = r := (Finset.mem_filter.mp hp).2
    have he : max (coordRadius N (p 0)) (coordRadius N (p 1)) = r := by
      have hle := (periodicFrequencyRadius_le_iff 2 N p r).mp hr.le
      apply le_antisymm (max_le (hle 0) (hle 1))
      rw [← hr]
      apply (periodicFrequencyRadius_le_iff 2 N p _).mpr
      intro i
      fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
    simp only [Finset.mem_union, Finset.mem_product, a, b, Finset.mem_filter,
      Finset.mem_univ, true_and]
    change (coordRadius N (p 0) = r ∧ coordRadius N (p 1) ≤ r) ∨
      (coordRadius N (p 0) ≤ r ∧ coordRadius N (p 1) = r)
    omega
  have h := (Finset.card_le_card hm).trans (Finset.card_union_le _ _)
  simp only [Finset.card_map, Finset.card_product] at h
  have ha : a.card ≤ 2 := coord_edge_card N r
  have hb : b.card ≤ 2*r+1 := coord_band_card N r
  change s.card ≤ _
  exact h.trans (by nlinarith [Nat.mul_le_mul ha hb, Nat.mul_le_mul hb ha])

#print axioms gibbsFrequencyShell_card

/-- A summable shell majorant for the full and truncated multiplier power sums. -/
def gibbsShellMajorant (C u : ℝ) (r : ℕ) : ℝ :=
  8 * (2 * C) ^ u * ((r : ℝ) + 1) ^ (1 - 2 * u)

theorem gibbsShellMajorant_summable (C u : ℝ) (hu : 1 < u) :
    Summable (gibbsShellMajorant C u) := by
  have h := Real.summable_nat_rpow.mpr (show 1 - 2 * u < -1 by linarith)
  have hs := (summable_nat_add_iff 1).mpr h
  change Summable (fun r : ℕ ↦ 8 * (2 * C) ^ u * ((r : ℝ) + 1) ^ (1 - 2 * u))
  exact (hs.mul_left (8 * (2 * C) ^ u)).congr (fun r ↦ by
    simp only [Nat.cast_add, Nat.cast_one])

theorem gibbsMassWeight_shell_power_le (N r : ℕ) [NeZero N] (L mass u : ℝ)
    (hL : 0 < L) (hm : 0 < mass) (hu : 1 < u) :
    let C := L⁻¹ ^ (2 : ℕ) / min (mass ^ 2) (16 / L ^ 2)
    (∑ p ∈ Finset.univ.filter (fun p : FinLatticeSites 2 N ↦ periodicFrequencyRadius 2 N p = r),
      gibbsMassWeight 2 N L mass p ^ u) ≤ gibbsShellMajorant C u r := by
  dsimp only
  let C : ℝ := L⁻¹ ^ (2 : ℕ) / min (mass ^ 2) (16 / L ^ 2)
  let x : ℝ := (r : ℝ) + 1
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hx : 0 < x := by dsimp [x]; positivity
  have hsq : x ^ (2 : ℕ) ≤ 2 * (1 + (r : ℝ)^2) := by
    dsimp [x]; nlinarith [sq_nonneg ((r : ℝ) - 1)]
  have hpoint (p : FinLatticeSites 2 N) (hp : periodicFrequencyRadius 2 N p = r) :
      gibbsMassWeight 2 N L mass p ^ u ≤ (2 * C / x ^ (2 : ℕ)) ^ u := by
    apply Real.rpow_le_rpow (div_nonneg (by positivity)
      (fixedVolumeMassSymbolReal_pos 2 N L mass hm p).le) _ (by linarith)
    have h := gibbsMassWeight_le_radius 2 N L mass hL hm p
    rw [hp] at h
    apply h.trans
    change C / (1 + (r : ℝ)^2) ≤ 2 * C / x ^ (2 : ℕ)
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hsq hC]
  calc
    _ ≤ ∑ _p ∈ Finset.univ.filter (fun p : FinLatticeSites 2 N ↦ periodicFrequencyRadius 2 N p = r),
        (2 * C / x ^ (2 : ℕ)) ^ u := by
      apply Finset.sum_le_sum
      intro p hp
      exact hpoint p (Finset.mem_filter.mp hp).2
    _ ≤ (8 * x) * (2 * C / x ^ (2 : ℕ)) ^ u := by
      rw [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by positivity) _)
      have h := gibbsFrequencyShell_card N r
      have hr : (↑(Finset.univ.filter (fun p : FinLatticeSites 2 N ↦ periodicFrequencyRadius 2 N p = r)).card : ℝ)
          ≤ (8 * r + 4 : ℕ) := by exact_mod_cast h
      push_cast at hr
      dsimp [x]; linarith
    _ = _ := by
      unfold gibbsShellMajorant
      change 8 * x * (2 * C / x ^ (2 : ℕ)) ^ u = 8 * (2 * C) ^ u * x ^ (1 - 2 * u)
      rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul hx.le]
      norm_num only [Nat.cast_ofNat]
      rw [Real.rpow_sub hx, Real.rpow_one]
      ring

#print axioms gibbsShellMajorant_summable
#print axioms gibbsMassWeight_shell_power_le

/-- Uniform power sum bound with an arbitrary radius selection. -/
theorem gibbsMassWeight_power_le_shells (N : ℕ) [NeZero N] (L mass u : ℝ)
    (hL : 0 < L) (hm : 0 < mass) (hu : 1 < u)
    (keep : ℕ → Prop) [DecidablePred keep] :
    let C := L⁻¹ ^ (2 : ℕ) / min (mass ^ 2) (16 / L ^ 2)
    (∑ p : FinLatticeSites 2 N,
      if keep (periodicFrequencyRadius 2 N p) then gibbsMassWeight 2 N L mass p ^ u else 0)
      ≤ ∑' r, if keep r then gibbsShellMajorant C u r else 0 := by
  dsimp only
  let C : ℝ := L⁻¹ ^ (2 : ℕ) / min (mass ^ 2) (16 / L ^ 2)
  let ρ := periodicFrequencyRadius 2 N
  let t := Finset.univ.image ρ
  let F (p : FinLatticeSites 2 N) := if keep (ρ p) then gibbsMassWeight 2 N L mass p ^ u else 0
  let M (r : ℕ) := if keep r then gibbsShellMajorant C u r else 0
  have hM (r) : 0 ≤ gibbsShellMajorant C u r := by unfold gibbsShellMajorant; positivity
  have h0 (r) : 0 ≤ M r := by dsimp [M]; split <;> simp [hM]
  have hs : Summable M := (gibbsShellMajorant_summable C u hu).of_nonneg_of_le h0
    (fun r ↦ by dsimp [M]; split <;> simp [hM])
  change (∑ p, F p) ≤ ∑' r, M r
  rw [← Finset.sum_fiberwise_of_maps_to (t := t) (g := ρ)
    (fun p hp ↦ Finset.mem_image_of_mem ρ hp) F]
  refine le_trans (Finset.sum_le_sum fun r _ ↦ ?_) (hs.sum_le_tsum t fun r _ ↦ h0 r)
  have he : (∑ p ∈ Finset.univ.filter (fun p ↦ ρ p = r), F p) =
      ∑ p ∈ Finset.univ.filter (fun p ↦ ρ p = r),
        if keep r then gibbsMassWeight 2 N L mass p ^ u else 0 := by
    apply Finset.sum_congr rfl
    intro p hp
    simp only [F, (Finset.mem_filter.mp hp).2]
  rw [he]
  by_cases hr : keep r
  · simpa only [M, ite_eq_left hr] using gibbsMassWeight_shell_power_le N r L mass u hL hm hu
  · simp [M, hr]

#print axioms gibbsMassWeight_power_le_shells
end Pphi2Clean.UpstreamLattice
