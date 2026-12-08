import AImathPPhi2Clean.GibbsFixedCutoffPolynomial
import Mathlib.MeasureTheory.Function.LpSpace.Basic

noncomputable section
open MeasureTheory Filter
namespace Pphi2Clean.UpstreamLattice

/-- A fixed-cutoff zero mode as a finite linear combination in `L²`.
Only the coefficients of the shared random monomials vary with the mesh. -/
def gibbsZeroModeLp {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} {d : ℕ} (p : ι → Fin d → ℤ) (k : ℕ)
    (Z : ι → Ω → ℂ)
    (hZ : ∀ j ≤ k, ∀ u : Fin j → ι, MemLp (fun ω ↦ ∏ i, Z (u i) ω) 2 μ)
    (a : ℕ → ℂ) (b : ι → ℂ) : Lp ℂ 2 μ :=
  ∑ j : Fin (k + 1), ∑ u : Fin j.val → ι,
    (if (∑ i, p (u i)) = 0 then a j.val * ∏ i, b (u i) else 0) •
      (hZ j.val (Nat.le_of_lt_succ j.isLt) u).toLp _

theorem gibbsZeroModeLp_continuous {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} {d : ℕ} (p : ι → Fin d → ℤ) (k : ℕ)
    (Z : ι → Ω → ℂ)
    (hZ : ∀ j ≤ k, ∀ u : Fin j → ι, MemLp (fun ω ↦ ∏ i, Z (u i) ω) 2 μ) :
    Continuous (fun ab : (ℕ → ℂ) × (ι → ℂ) ↦ gibbsZeroModeLp p k Z hZ ab.1 ab.2) := by
  unfold gibbsZeroModeLp
  apply continuous_finsetSum
  intro j _
  apply continuous_finsetSum
  intro u _
  have hc : Continuous (fun ab : (ℕ → ℂ) × (ι → ℂ) ↦
      if (∑ i, p (u i)) = 0 then ab.1 j.val * ∏ i, ab.2 (u i) else 0) := by
    split_ifs
    · exact ((continuous_apply j.val).comp continuous_fst).mul
        (continuous_finsetProd _ fun i _ ↦ (continuous_apply (u i)).comp continuous_snd)
    · exact continuous_const
  exact hc.smul continuous_const

/-- The `L²` element represents the same zero mode as the pointwise finite formula. -/
theorem gibbsZeroModeLp_ae_eq {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} {d : ℕ} (p : ι → Fin d → ℤ) (k : ℕ)
    (Z : ι → Ω → ℂ)
    (hZ : ∀ j ≤ k, ∀ u : Fin j → ι, MemLp (fun ω ↦ ∏ i, Z (u i) ω) 2 μ)
    (a : ℕ → ℂ) (b : ι → ℂ) :
    ⇑(gibbsZeroModeLp p k Z hZ a b) =ᵐ[μ]
      fun ω ↦ gibbsZeroModePolynomial p k a (fun i ↦ b i * Z i ω) := by
  classical
  let c (j : Fin (k+1)) (u : Fin j.val → ι) : ℂ :=
    if (∑ i, p (u i)) = 0 then a j.val * ∏ i, b (u i) else 0
  let F (j : Fin (k+1)) (u : Fin j.val → ι) : Lp ℂ 2 μ :=
    c j u • (hZ j.val (Nat.le_of_lt_succ j.isLt) u).toLp _
  have hu (j : Fin (k+1)) (u : Fin j.val → ι) :
      ⇑(F j u) =ᵐ[μ] fun ω ↦ c j u * ∏ i, Z (u i) ω := by
    refine (Lp.coeFn_smul _ _).trans ?_
    filter_upwards [(hZ j.val (Nat.le_of_lt_succ j.isLt) u).coeFn_toLp] with ω hω
    change c j u * _ = _
    rw [hω]
  have hj (j : Fin (k+1)) : ⇑(∑ u, F j u) =ᵐ[μ]
      fun ω ↦ a j.val * gibbsZeroModePower p j.val (fun i ↦ b i * Z i ω) := by
    refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
    filter_upwards [ae_all_iff.mpr (hu j)] with ω hω
    simp only [gibbsZeroModePower, Finset.mul_sum, hω]
    apply Finset.sum_congr rfl
    intro u _
    simp only [c, Finset.prod_mul_distrib]
    split_ifs <;> simp [mul_assoc]
  change ⇑(∑ j, ∑ u, F j u) =ᵐ[μ] _
  refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
  filter_upwards [ae_all_iff.mpr hj] with ω hω
  simp only [hω, gibbsZeroModePolynomial]
  exact Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ a j * gibbsZeroModePower p j (fun i ↦ b i * Z i ω)) (k + 1)

def gibbsOutputModePower {ι : Type*} [Fintype ι] {d : ℕ}
    (p : ι → Fin d → ℤ) (q : Fin d → ℤ) (j : ℕ) (b : ι → ℂ) : ℂ :=
  ∑ u : Fin j → ι,
    if (∑ i, p (u i)) = q then ∏ i, b (u i) else 0

def gibbsOutputModePolynomial {ι : Type*} [Fintype ι] {d : ℕ}
    (p : ι → Fin d → ℤ) (q : Fin d → ℤ) (k : ℕ)
    (a : ℕ → ℂ) (b : ι → ℂ) : ℂ :=
  ∑ j ∈ Finset.range (k + 1), a j * gibbsOutputModePower p q j b

/-- In the resolved regime, the lattice Fourier coefficient of a finite
Fourier power selects exactly the integer tuples with the prescribed total. -/
theorem gibbsFixedCutoff_sum_power_at {ι : Type*} [Fintype ι]
    (d N j R B : ℕ) [NeZero N] (hB : j * R ≤ B) (hN : 2 * B < N)
    (p : ι → Fin d → ℤ) (q : Fin d → ℤ)
    (hp : ∀ i l, |p i l| ≤ (R : ℤ))
    (hq : ∀ l, |q l| ≤ (B : ℤ)) (b : ι → ℂ) :
    (∑ x : FinLatticeSites d N,
      periodicFourierCharacter d N (fun l ↦ (-(q l) : ZMod N)) x *
        (∑ i, b i * periodicFourierCharacter d N
          (fun l ↦ (p i l : ZMod N)) x)^j) =
      (N : ℂ)^d * gibbsOutputModePower p q j b := by
  classical
  simp_rw [Fintype.sum_pow, Finset.prod_mul_distrib]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [gibbsOutputModePower, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  let pu : Fin d → ℤ := ∑ i, p (u i)
  have hpu : ∀ l, |pu l| ≤ ((j * R : ℕ) : ℤ) := by
    intro l
    change |(∑ i, p (u i)) l| ≤ ((j * R : ℕ) : ℤ)
    simp only [Finset.sum_apply]
    calc
      |∑ i, p (u i) l| ≤ ∑ i, |p (u i) l| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin j, (R : ℤ) := Finset.sum_le_sum fun i _ ↦ hp (u i) l
      _ = ((j * R : ℕ) : ℤ) := by simp [Nat.cast_mul]
  have hpuB : ∀ l, |pu l| ≤ (B : ℤ) := by
    intro l
    exact (hpu l).trans (by exact_mod_cast hB)
  have hred := gibbsFixedCutoff_reduce_eq_iff d N B hN pu q hpuB hq
  have hred' :
      (fun l ↦ (pu l : ZMod N)) = (fun l ↦ (q l : ZMod N)) ↔ pu = q := by
    change (fun l ↦ (pu l : ZMod N)) = (fun l ↦ (q l : ZMod N)) ↔ pu = q at hred
    exact hred
  calc
    _ = (∏ i, b (u i)) *
        ∑ x : FinLatticeSites d N,
          periodicFourierCharacter d N (fun l ↦ (-(q l) : ZMod N)) x *
            ∏ i, periodicFourierCharacter d N
              (fun l ↦ (p (u i) l : ZMod N)) x := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        ring
    _ = (∏ i, b (u i)) *
        if (fun l ↦ (pu l : ZMod N)) = (fun l ↦ (q l : ZMod N))
        then (N : ℂ)^d else 0 := by
        have hsum := gibbsFourier_sum_prod_at d N Finset.univ
          (fun i : Fin j ↦ (fun l ↦ (p (u i) l : ZMod N)))
          (fun l ↦ (q l : ZMod N))
        have hneg : -(fun l ↦ (q l : ZMod N)) = (fun l ↦ (-(q l : ZMod N))) := by
          funext l
          simp
        rw [hneg] at hsum
        have hsumfreq :
            (∑ i : Fin j, fun l ↦ (p (u i) l : ZMod N)) =
              (fun l ↦ (pu l : ZMod N)) := by
          funext l
          simp [pu, Finset.sum_apply]
        rw [hsumfreq] at hsum
        simpa only [Finset.sum_apply] using congrArg
          (fun z : ℂ ↦ (∏ i, b (u i)) * z) hsum
    _ = (N : ℂ)^d *
        (if pu = q then ∏ i, b (u i) else 0) := by
        by_cases h : pu = q
        · have hr := hred'.mpr h
          simp [h]
          ring
        · have hr : (fun l ↦ (pu l : ZMod N)) ≠ (fun l ↦ (q l : ZMod N)) :=
            fun he ↦ h (hred'.mp he)
          simp [hr, h]

theorem gibbsFixedCutoff_sum_eval_fourier_at {ι : Type*} [Fintype ι]
    (d N k R : ℕ) [NeZero N] (hN : 2 * (k * R) < N)
    (p : ι → Fin d → ℤ) (q : Fin d → ℤ)
    (hp : ∀ i l, |p i l| ≤ (R : ℤ))
    (hq : ∀ l, |q l| ≤ ((k * R : ℕ) : ℤ)) (b : ι → ℂ)
    (Q : Polynomial ℂ) (hQ : Q.natDegree ≤ k) :
    (∑ x : FinLatticeSites d N,
      periodicFourierCharacter d N (fun l ↦ (-(q l) : ZMod N)) x *
        Q.eval (∑ i, b i * periodicFourierCharacter d N
          (fun l ↦ (p i l : ZMod N)) x)) =
      (N : ℂ)^d * gibbsOutputModePolynomial p q k Q.coeff b := by
  classical
  simp_rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hQ)]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold gibbsOutputModePolynomial
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hjN : 2 * (j * R) < N := by
    exact (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right R hjk)).trans_lt hN
  calc
    (∑ x : FinLatticeSites d N,
        periodicFourierCharacter d N (fun l ↦ (-(q l) : ZMod N)) x *
          (Q.coeff j * (∑ i, b i * periodicFourierCharacter d N
            (fun l ↦ (p i l : ZMod N)) x)^j)) =
        Q.coeff j * (∑ x : FinLatticeSites d N,
          periodicFourierCharacter d N (fun l ↦ (-(q l) : ZMod N)) x *
            (∑ i, b i * periodicFourierCharacter d N
              (fun l ↦ (p i l : ZMod N)) x)^j) := by
      calc
        _ = ∑ x : FinLatticeSites d N,
            (periodicFourierCharacter d N (fun l ↦ (-(q l) : ZMod N)) x *
              (∑ i, b i * periodicFourierCharacter d N
                (fun l ↦ (p i l : ZMod N)) x)^j) * Q.coeff j := by
          apply Finset.sum_congr rfl
          intro x _
          ring
        _ = (∑ x : FinLatticeSites d N,
            periodicFourierCharacter d N (fun l ↦ (-(q l) : ZMod N)) x *
              (∑ i, b i * periodicFourierCharacter d N
                (fun l ↦ (p i l : ZMod N)) x)^j) * Q.coeff j := by
          rw [Finset.sum_mul]
        _ = Q.coeff j * (∑ x : FinLatticeSites d N,
            periodicFourierCharacter d N (fun l ↦ (-(q l) : ZMod N)) x *
              (∑ i, b i * periodicFourierCharacter d N
                (fun l ↦ (p i l : ZMod N)) x)^j) := by ring
    _ = Q.coeff j * ((N : ℂ)^d * gibbsOutputModePower p q j b) := by
      rw [gibbsFixedCutoff_sum_power_at d N j R (k * R) (Nat.mul_le_mul_right R hjk) hN p q hp hq b]
    _ = (N : ℂ)^d * (Q.coeff j * gibbsOutputModePower p q j b) := by ring

/-- The random coefficient at a prescribed Fourier frequency as a finite L2 sum. -/
def gibbsOutputModeLp {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} {d : ℕ} (p : ι → Fin d → ℤ) (q : Fin d → ℤ) (k : ℕ)
    (Z : ι → Ω → ℂ)
    (hZ : ∀ j ≤ k, ∀ u : Fin j → ι, MemLp (fun ω ↦ ∏ i, Z (u i) ω) 2 μ)
    (a : ℕ → ℂ) (b : ι → ℂ) : Lp ℂ 2 μ :=
  ∑ j : Fin (k + 1), ∑ u : Fin j.val → ι,
    (if (∑ i, p (u i)) = q then a j.val * ∏ i, b (u i) else 0) •
      (hZ j.val (Nat.le_of_lt_succ j.isLt) u).toLp _

theorem gibbsOutputModeLp_continuous {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ}
    (p : ι → Fin d → ℤ) (q : Fin d → ℤ) (k : ℕ)
    (Z : ι → Ω → ℂ)
    (hZ : ∀ j ≤ k, ∀ u : Fin j → ι, MemLp (fun ω ↦ ∏ i, Z (u i) ω) 2 μ) :
    Continuous (fun ab : (ℕ → ℂ) × (ι → ℂ) ↦
      gibbsOutputModeLp p q k Z hZ ab.1 ab.2) := by
  unfold gibbsOutputModeLp
  apply continuous_finsetSum
  intro j _
  apply continuous_finsetSum
  intro u _
  have hc : Continuous (fun ab : (ℕ → ℂ) × (ι → ℂ) ↦
      if (∑ i, p (u i)) = q then ab.1 j.val * ∏ i, ab.2 (u i) else 0) := by
    split_ifs
    · exact ((continuous_apply j.val).comp continuous_fst).mul
        (continuous_finsetProd _ fun i _ ↦ (continuous_apply (u i)).comp continuous_snd)
    · exact continuous_const
  exact hc.smul continuous_const

theorem gibbsOutputModeLp_ae_eq {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ}
    (p : ι → Fin d → ℤ) (q : Fin d → ℤ) (k : ℕ)
    (Z : ι → Ω → ℂ)
    (hZ : ∀ j ≤ k, ∀ u : Fin j → ι, MemLp (fun ω ↦ ∏ i, Z (u i) ω) 2 μ)
    (a : ℕ → ℂ) (b : ι → ℂ) :
    ⇑(gibbsOutputModeLp p q k Z hZ a b) =ᵐ[μ]
      fun ω ↦ gibbsOutputModePolynomial p q k a (fun i ↦ b i * Z i ω) := by
  classical
  let c (j : Fin (k + 1)) (u : Fin j.val → ι) : ℂ :=
    if (∑ i, p (u i)) = q then a j.val * ∏ i, b (u i) else 0
  let F (j : Fin (k + 1)) (u : Fin j.val → ι) : Lp ℂ 2 μ :=
    c j u • (hZ j.val (Nat.le_of_lt_succ j.isLt) u).toLp _
  have hu (j : Fin (k + 1)) (u : Fin j.val → ι) :
      ⇑(F j u) =ᵐ[μ] fun ω ↦ c j u * ∏ i, Z (u i) ω := by
    refine (Lp.coeFn_smul _ _).trans ?_
    filter_upwards [(hZ j.val (Nat.le_of_lt_succ j.isLt) u).coeFn_toLp] with ω hω
    change c j u * _ = _
    rw [hω]
  have hj (j : Fin (k + 1)) : ⇑(∑ u, F j u) =ᵐ[μ]
      fun ω ↦ a j.val * gibbsOutputModePower p q j.val (fun i ↦ b i * Z i ω) := by
    refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
    filter_upwards [ae_all_iff.mpr (hu j)] with ω hω
    simp only [gibbsOutputModePower, Finset.mul_sum, hω]
    apply Finset.sum_congr rfl
    intro u _
    simp only [c, Finset.prod_mul_distrib]
    split_ifs <;> simp [mul_assoc]
  change ⇑(∑ j, ∑ u, F j u) =ᵐ[μ] _
  refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
  filter_upwards [ae_all_iff.mpr hj] with ω hω
  simp only [hω, gibbsOutputModePolynomial]
  exact Fin.sum_univ_eq_sum_range
    (fun j : ℕ ↦ a j * gibbsOutputModePower p q j (fun i ↦ b i * Z i ω)) (k + 1)

theorem gibbsOutputModeLp_tendsto {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ}
    (p : ι → Fin d → ℤ) (q : Fin d → ℤ) (k : ℕ)
    (Z : ι → Ω → ℂ)
    (hZ : ∀ j ≤ k, ∀ u : Fin j → ι, MemLp (fun ω ↦ ∏ i, Z (u i) ω) 2 μ)
    (Q : ℕ → Polynomial ℂ) (b : ℕ → ι → ℂ)
    (aLim : ℕ → ℂ) (bLim : ι → ℂ)
    (ha : Tendsto (fun n ↦ (Q n).coeff) atTop (nhds aLim))
    (hb : Tendsto b atTop (nhds bLim)) :
    Tendsto (fun n ↦ gibbsOutputModeLp p q k Z hZ (Q n).coeff (b n))
      atTop (nhds (gibbsOutputModeLp p q k Z hZ aLim bLim)) := by
  have hab := ha.prodMk_nhds hb
  have hc := (gibbsOutputModeLp_continuous p q k Z hZ).tendsto (aLim, bLim)
  simpa only [Function.comp_def] using hc.comp hab

/-- Any finite family of prescribed output frequencies converges jointly in the
product of the corresponding Gaussian `L²` spaces. -/
theorem gibbsOutputModesLp_tendsto {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] {μ : Measure Ω} {d m : ℕ}
    (p : ι → Fin d → ℤ) (q : Fin m → Fin d → ℤ) (k : ℕ)
    (Z : ι → Ω → ℂ)
    (hZ : ∀ j ≤ k, ∀ u : Fin j → ι, MemLp (fun ω ↦ ∏ i, Z (u i) ω) 2 μ)
    (Q : ℕ → Polynomial ℂ) (b : ℕ → ι → ℂ)
    (aLim : ℕ → ℂ) (bLim : ι → ℂ)
    (ha : Tendsto (fun n ↦ (Q n).coeff) atTop (nhds aLim))
    (hb : Tendsto b atTop (nhds bLim)) :
    Tendsto (fun n r ↦ gibbsOutputModeLp p (q r) k Z hZ (Q n).coeff (b n))
      atTop (nhds (fun r ↦ gibbsOutputModeLp p (q r) k Z hZ aLim bLim)) := by
  apply tendsto_pi_nhds.mpr
  intro r
  exact gibbsOutputModeLp_tendsto p (q r) k Z hZ Q b aLim bLim ha hb

set_option maxHeartbeats 800000 in
/-- Fixed-cutoff normalized site averages converge in `L²` as soon as their
deterministic coefficients converge and the shared noise monomials have finite
second moment. The representation applies only in the no-alias regime. -/
theorem gibbsFixedCutoff_average_L2 {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} {d : ℕ} (p : ι → Fin d → ℤ) (k R : ℕ)
    (hp : ∀ i l, |p i l| ≤ (R : ℤ)) (Z : ι → Ω → ℂ)
    (hZ : ∀ j ≤ k, ∀ u : Fin j → ι, MemLp (fun ω ↦ ∏ i, Z (u i) ω) 2 μ)
    (Q : ℕ → Polynomial ℂ) (hQ : ∀ n, (Q n).natDegree ≤ k)
    (b : ℕ → ι → ℂ) (aLim : ℕ → ℂ) (bLim : ι → ℂ)
    (ha : Tendsto (fun n ↦ (Q n).coeff) atTop (nhds aLim))
    (hb : Tendsto b atTop (nhds bLim)) :
    let F := fun n ↦ gibbsZeroModeLp p k Z hZ (Q n).coeff (b n)
    Tendsto F atTop (nhds (gibbsZeroModeLp p k Z hZ aLim bLim)) ∧
      ∀ (n : ℕ) [NeZero n], k * R < n → ⇑(F n) =ᵐ[μ] fun ω ↦
        ((n : ℂ) ^ d)⁻¹ * ∑ x : FinLatticeSites d n,
          (Q n).eval (∑ i, (b n i * Z i ω) *
            periodicFourierCharacter d n (fun l ↦ (p i l : ZMod n)) x) := by
  intro F
  have hab := ha.prodMk_nhds hb
  have hc := (gibbsZeroModeLp_continuous p k Z hZ).tendsto (aLim, bLim)
  constructor
  · unfold F
    simpa only [Function.comp_def] using hc.comp hab
  unfold F
  intro n _ hn
  refine (gibbsZeroModeLp_ae_eq p k Z hZ (Q n).coeff (b n)).trans ?_
  apply Eventually.of_forall
  intro ω
  dsimp only
  rw [gibbsFixedCutoff_sum_eval d n k R hn p hp
    (fun i ↦ b n i * Z i ω) (Q n) (hQ n)]
  have hn0 : (n : ℂ) ≠ 0 := by
    exact_mod_cast (NeZero.ne n)
  have hne : (n : ℂ) ^ d ≠ 0 := pow_ne_zero _ hn0
  rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]

#print axioms gibbsFixedCutoff_average_L2
#print axioms gibbsFixedCutoff_sum_power_at
#print axioms gibbsFixedCutoff_sum_eval_fourier_at
#print axioms gibbsZeroModeLp_continuous
#print axioms gibbsZeroModeLp_ae_eq
#print axioms gibbsOutputModeLp_continuous
#print axioms gibbsOutputModeLp_ae_eq
#print axioms gibbsOutputModeLp_tendsto
#print axioms gibbsOutputModesLp_tendsto
end Pphi2Clean.UpstreamLattice
