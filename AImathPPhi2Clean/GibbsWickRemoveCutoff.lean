import AImathPPhi2Clean.GibbsFixedCutoffWickCarrierL2

open Filter
open scoped Topology
namespace Pphi2Clean.UpstreamLattice

/-- A vanishing approximation error for the same uncut sequence controls
both the distance between cutoff limits and the final uncut limit. -/
theorem gibbsWick_remove_cutoff {E : Type*} [MetricSpace E] [CompleteSpace E]
    (X : ℕ → E) (Y : ℕ → ℕ → E) (Z : ℕ → E) (err : ℕ → ℝ)
    (hY : ∀ R, Tendsto (Y R) atTop (𝓝 (Z R)))
    (herror : ∀ R, ∀ᶠ n in atTop, dist (X n) (Y R n) ≤ err R)
    (hzero : Tendsto err atTop (𝓝 0)) :
    ∃ limit : E, Tendsto Z atTop (𝓝 limit) ∧ Tendsto X atTop (𝓝 limit) ∧
      ∀ R, dist (Z R) limit ≤ err R := by
  have hpair (R S : ℕ) : dist (Z R) (Z S) ≤ err R + err S := by
    apply le_of_tendsto ((hY R).dist (hY S))
    filter_upwards [herror R, herror S] with n hR hS
    have h := dist_triangle (Y R n) (X n) (Y S n)
    rw [dist_comm (Y R n) (X n)] at h
    linarith
  have hCauchy : CauchySeq Z := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨R, hR⟩ := eventually_atTop.mp (hzero.eventually (gt_mem_nhds (half_pos hε)))
    refine ⟨R, fun i hi j hj => ?_⟩
    linarith [hpair i j, hR i hi, hR j hj]
  obtain ⟨limit, hlimit⟩ := cauchySeq_tendsto_of_complete hCauchy
  have hrate (R : ℕ) : dist (Z R) limit ≤ err R := by
    have hh : dist (Z R) limit ≤ err R + 0 :=
      le_of_tendsto_of_tendsto (tendsto_const_nhds.dist hlimit)
        (tendsto_const_nhds.add hzero) (Eventually.of_forall (hpair R))
    simpa only [add_zero] using hh
  refine ⟨limit, hlimit, Metric.tendsto_atTop.mpr ?_, hrate⟩
  intro ε hε
  obtain ⟨R, hR⟩ := (hzero.eventually (gt_mem_nhds (show 0 < ε / 3 by positivity))).exists
  have hconv : ∀ᶠ n in atTop, dist (Y R n) (Z R) < ε / 3 :=
    (Metric.tendsto_nhds.mp (hY R)) _ (by positivity)
  apply eventually_atTop.mp
  filter_upwards [hconv, herror R] with n hn he
  linarith [dist_triangle (X n) (Y R n) limit, dist_triangle (Y R n) (Z R) limit, hrate R]

#print axioms gibbsWick_remove_cutoff
end Pphi2Clean.UpstreamLattice
