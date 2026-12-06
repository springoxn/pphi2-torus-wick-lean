import Mathlib

open Filter MeasureTheory
open scoped Topology

namespace Pphi2Clean

/-- Coordinatewise convergence in measure implies convergence in measure for
the finite product equipped with its sup metric. -/
theorem tendstoInMeasure_pi_of_forall {Omega Index E : Type*}
    [MeasurableSpace Omega] [Fintype Index] [PseudoMetricSpace E]
    {mu : Measure Omega} [IsFiniteMeasure mu]
    {X : Nat -> Omega -> Index -> E} {Y : Omega -> Index -> E}
    (h : forall i, TendstoInMeasure mu (fun n omega => X n omega i) atTop
      (fun omega => Y omega i)) :
    TendstoInMeasure mu X atTop Y := by
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro epsilon hepsilon
  have hcoord (i : Index) :
      Tendsto (fun n => mu.real
        {omega | epsilon <= dist (X n omega i) (Y omega i)}) atTop (nhds 0) :=
    (tendstoInMeasure_iff_measureReal_dist.mp (h i)) epsilon hepsilon
  have hsum : Tendsto
      (fun n => Finset.univ.sum fun i => mu.real
        {omega | epsilon <= dist (X n omega i) (Y omega i)}) atTop (nhds 0) := by
    simpa using tendsto_finsetSum (Finset.univ : Finset Index)
      (fun i _ => hcoord i)
  have hset (n : Nat) :
      {omega | epsilon <= dist (X n omega) (Y omega)} =
        Set.iUnion fun i => {omega | epsilon <= dist (X n omega i) (Y omega i)} := by
    ext omega
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    rw [← not_lt, dist_pi_lt_iff hepsilon]
    simp only [not_forall, not_lt]
  have hle (n : Nat) :
      mu.real {omega | epsilon <= dist (X n omega) (Y omega)} <=
        Finset.univ.sum fun i => mu.real
          {omega | epsilon <= dist (X n omega i) (Y omega i)} := by
    rw [hset n]
    exact measureReal_iUnion_fintype_le _
  exact squeeze_zero' (Filter.Eventually.of_forall fun _ => measureReal_nonneg)
    (Filter.Eventually.of_forall hle) hsum

#print axioms tendstoInMeasure_pi_of_forall

end Pphi2Clean
