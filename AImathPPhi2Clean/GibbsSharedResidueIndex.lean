import AImathPPhi2Clean.GibbsFullSiteNoise

noncomputable section
open MeasureTheory
namespace Pphi2Clean.UpstreamLattice
open Pphi2Clean.Continuum Pphi2Clean.GaussianField

private abbrev Mode := Fin 2 → ℤ
private abbrev Blocks (N : ℕ) [NeZero N] := GibbsResidueBlocks N

private def toBlock (N : ℕ) [NeZero N] (p : Mode) : Blocks N :=
  ⟨gibbsResidueRep N (integerLatticeMode 2 N p), gibbsResidueRep_idem N _⟩

private theorem reduce_neg (N : ℕ) (p : Mode) :
    integerLatticeMode 2 N (-p) = -integerLatticeMode 2 N p := by
  funext j
  exact Int.cast_neg (p j)

private theorem canonicalBlock_inj (N R : ℕ) [NeZero N] (hN : 2 * R < N)
    (p q : Mode) (hp : ∀ j, |p j| ≤ (R : ℤ)) (hq : ∀ j, |q j| ≤ (R : ℤ))
    (hcp : gibbsNoiseRepresentative p = p) (hcq : gibbsNoiseRepresentative q = q)
    (h : toBlock N p = toBlock N q) : p = q := by
  have hr := congrArg Subtype.val h
  change gibbsResidueRep N (integerLatticeMode 2 N p) =
    gibbsResidueRep N (integerLatticeMode 2 N q) at hr
  have hred (a b : Mode) (ha : ∀ j, |a j| ≤ (R : ℤ)) (hb : ∀ j, |b j| ≤ (R : ℤ)) :
      integerLatticeMode 2 N a = integerLatticeMode 2 N b → a = b :=
    (gibbsFixedCutoff_reduce_eq_iff 2 N R hN a b ha hb).mp
  have hneg (a b : Mode) (ha : ∀ j, |a j| ≤ (R : ℤ)) (hb : ∀ j, |b j| ≤ (R : ℤ))
      (he : integerLatticeMode 2 N a = -integerLatticeMode 2 N b) : a = -b :=
    hred a (-b) ha (by simpa using hb) (by rwa [reduce_neg])
  have hresolve (he : p = -q) : p = q := by
    calc
      p = gibbsNoiseRepresentative p := hcp.symm
      _ = gibbsNoiseRepresentative q := by rw [he, gibbsNoiseRepresentative_neg]
      _ = q := hcq
  rcases gibbsResidueRep_eq_or N (integerLatticeMode 2 N p) with h₁ | h₁ <;>
    rcases gibbsResidueRep_eq_or N (integerLatticeMode 2 N q) with h₂ | h₂ <;>
    rw [h₁, h₂] at hr
  · exact hred p q hp hq hr
  · exact hresolve (hneg p q hp hq hr)
  · exact hresolve (hneg p q hp hq (by simpa using congrArg Neg.neg hr))
  · exact hred p q hp hq (by simpa using congrArg Neg.neg hr)

private def eligible (N R : ℕ) [NeZero N] (t : Blocks N) (p : Mode) : Prop :=
  (∀ j, |p j| ≤ (R : ℤ)) ∧ gibbsNoiseRepresentative p = p ∧ toBlock N p = t

/-- Even indices are reserved for the shared continuum noise. Odd indices
are disjoint across lattice sizes and residue blocks. -/
def gibbsSharedResidueIndex (N R : ℕ) [NeZero N] (i : Blocks N × Bool) : ℕ := by
  classical
  exact if h : ∃ p, eligible N R i.1 p then 2 * gibbsResolvedNoiseIndex h.choose i.2
    else 2 * Encodable.encode (N, (Fintype.equivFin (Blocks N)) i.1, i.2) + 1

 theorem gibbsSharedResidueIndex_on_box (N R : ℕ) [NeZero N] (hN : 2 * R < N)
    (p : Mode) (hp : ∀ j, |p j| ≤ (R : ℤ)) (hc : gibbsNoiseRepresentative p = p) (b : Bool) :
    gibbsSharedResidueIndex N R (toBlock N p, b) = 2 * gibbsResolvedNoiseIndex p b := by
  classical
  have h : ∃ q, eligible N R (toBlock N p) q := ⟨p, hp, hc, rfl⟩
  unfold gibbsSharedResidueIndex
  rw [dif_pos h]
  obtain ⟨hq, hcq, he⟩ := h.choose_spec
  rw [canonicalBlock_inj N R hN _ p hq hp hcq hc he]

 theorem gibbsSharedResidueIndex_injective (N R : ℕ) [NeZero N] (hN : 2 * R < N) :
    Function.Injective (gibbsSharedResidueIndex N R) := by
  classical
  intro i j h
  unfold gibbsSharedResidueIndex at h
  split_ifs at h with hi hj hj
  · have he : gibbsResolvedNoiseIndex hi.choose i.2 = gibbsResolvedNoiseIndex hj.choose j.2 := by omega
    have he' : (hi.choose, i.2) = (hj.choose, j.2) := gibbsResolvedNoiseIndex_injective he
    have hmode := congrArg (fun t : Mode × Bool => toBlock N t.1) he'
    rw [hi.choose_spec.2.2, hj.choose_spec.2.2] at hmode
    exact Prod.ext hmode (congrArg (fun t : Mode × Bool => t.2) he')
  · omega
  · omega
  · have he : (N, (Fintype.equivFin (Blocks N)) i.1, i.2) =
        (N, (Fintype.equivFin (Blocks N)) j.1, j.2) := Encodable.encode_injective (by omega)
    exact Prod.ext ((Fintype.equivFin (Blocks N)).injective (congrArg (fun t => t.2.1) he))
      (congrArg (fun t => t.2.2) he)

/-- A full actual site Gaussian sample with the continuum noise indices
reserved on an arbitrary resolved box. -/
def gibbsSharedSiteSample (N R : ℕ) [NeZero N] (L mass : ℝ) :
    (ℕ → ℝ) → WeakDual ℝ (FinLatticeField 2 N) :=
  gibbsResidueToSite N ∘ gibbsFullResidueSample N L mass (gibbsSharedResidueIndex N R)

 theorem gibbsSharedSiteSample_map (N R : ℕ) [NeZero N] (hN : 2 * R < N)
    (L mass : ℝ) (hL : 0 < L) (hm : 0 < mass) :
    (gaussianNoiseMeasure 1).map (gibbsSharedSiteSample N R L mass) =
    finiteCovarianceGaussianMeasure (latticeCovarianceGJ 2 N (L / (N : ℝ)) mass
      (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hm) :=
  gibbsActualSite_countableNoise_map N L mass hL hm _ (gibbsSharedResidueIndex_injective N R hN)

#print axioms gibbsSharedSiteSample_map
#print axioms gibbsSharedResidueIndex_on_box
end Pphi2Clean.UpstreamLattice
