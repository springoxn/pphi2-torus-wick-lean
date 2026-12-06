import AImathPPhi2Clean.GibbsNelsonCutoff
import AImathPPhi2Clean.GibbsPolynomialEnergyRate

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Pphi2Clean.UpstreamLattice
open Pphi2Clean.Continuum

/-- Actual site energy; the mask is used both on the field and in the
point variance for the binary symmetric masks used below. -/
def gibbsMaskedPolynomialEnergy (N k : ℕ) [NeZero N] (a : Fin k → ℝ) (b L mass : ℝ)
    (w : FinLatticeSites 2 N → ℝ) (ω : WeakDual ℝ (FinLatticeSites 2 N → ℝ)) : ℝ :=
  let g := gibbsMaskedSiteTest 2 N w
  let c := (∑ p, gibbsLatticeMultiplier 2 N L mass w p).re
  (L / (N : ℝ)) ^ (2 : ℕ) * ∑ x,
    (b * wickMonomial k c (ω (g x)) + ∑ i, a i * wickMonomial i.val c (ω (g x)))

/-- Event comparison on the actual lattice state space. The remaining
probability estimate concerns only the cutoff error. -/
theorem gibbsNelson_negative_event (k d : ℕ) (hk : 0 < k) (he : Even k)
    (a : Fin k → ℝ) (b : ℝ) (hb : 0 < b) (L mass : ℝ) (hL : 0 < L) (hm : 0 < mass) :
    ∀ᶠ n : ℕ in atTop, ∀ (N : ℕ) [NeZero N],
      let V := gibbsMaskedPolynomialEnergy N k a b L mass (fun _ ↦ 1)
      let W := gibbsMaskedPolynomialEnergy N k a b L mass (gibbsCoarseMask 2 N (n^d))
      {ω | V ω ≤ -(n : ℝ)} ⊆ {ω | V ω - W ω ≤ -(n : ℝ)/2} := by
  filter_upwards [gibbsCoarseEnergy_polynomial_cutoff k d hk he a b hb L mass hL hm] with n hn
  intro N _ V W ω hω
  have hs : -(n : ℝ)/2 ≤ W ω := hn N ω
  change V ω ≤ -(n : ℝ) at hω
  change V ω - W ω ≤ -(n : ℝ)/2
  linarith

#print axioms gibbsNelson_negative_event
end Pphi2Clean.UpstreamLattice
