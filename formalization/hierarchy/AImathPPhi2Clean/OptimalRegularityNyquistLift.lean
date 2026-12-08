import AImathPPhi2Clean.PeriodicFourierCovarianceLimit
import AImathPPhi2Clean.ArbitraryDimParameters
import AImathPPhi2Clean.RealFourierTestFunctions
import AImathPPhi2Clean.RealFourierSecondMoment
import AImathPPhi2Clean.TargetTruncationArbitraryDim
import AImathPPhi2Clean.CoordinateTightness
import AImathPPhi2Clean.ActualWeakLimitArbitraryDim
import Mathlib
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

noncomputable section
namespace Pphi2Clean.Continuum
open MeasureTheory ProbabilityTheory Pphi2Clean.UpstreamLattice

/-- Signed integer frequencies in the symmetric Nyquist box. The doubled
absolute-value inequality includes both signs of an even-lattice endpoint. -/
def inSymmetricNyquistBand (d N : ℕ) (k : Fin d → ℤ) : Prop :=
  ∀ i : Fin d, 2 * Int.natAbs (k i) ≤ N

/-- A coordinate is Nyquist precisely when N is even and its signed frequency
is either endpoint of the symmetric representative interval. -/
def isNyquistCoordinate (N : ℕ) (k : ℤ) : Prop :=
  N % 2 = 0 ∧ 2 * Int.natAbs k = N

/-- Number of endpoint-coordinate sign choices associated with a frequency. -/
noncomputable def nyquistMultiplicity (d N : ℕ) (k : Fin d → ℤ) : ℕ := by
  classical
  exact 2 ^ (Finset.univ.filter (fun i : Fin d => isNyquistCoordinate N (k i))).card

/-- The symmetric integer representatives for one lattice coordinate. For even
N both Nyquist endpoints are retained; for odd N this is the unique minimal
symmetric interval. -/
def symmetricNyquistInterval (N : ℕ) : Finset ℤ :=
  Finset.Icc (-((N / 2 : ℕ) : ℤ)) ((N / 2 : ℕ) : ℤ)

/-- A coordinate index for the finite signed interval. -/
def symmetricNyquistCoordinate (N : ℕ) : Fin (2 * (N / 2) + 1) → ℤ :=
  fun q => (q.val : ℤ) - ((N / 2 : ℕ) : ℤ)

/-- The involution on coordinate codes that reverses the symmetric interval. -/
def symmetricNyquistCoordinateOpposite (N : ℕ)
    (q : Fin (2 * (N / 2) + 1)) : Fin (2 * (N / 2) + 1) :=
  ⟨2 * (N / 2) - q.val, by omega⟩

theorem symmetricNyquistCoordinate_opposite (N : ℕ)
    (q : Fin (2 * (N / 2) + 1)) :
    symmetricNyquistCoordinate N (symmetricNyquistCoordinateOpposite N q) =
      -symmetricNyquistCoordinate N q := by
  simp only [symmetricNyquistCoordinate, symmetricNyquistCoordinateOpposite]
  push_cast
  omega

/-- The signed symmetric coordinate interval covers every residue, including
the duplicated even-N Nyquist endpoint. -/
theorem symmetricNyquistCoordinate_residue_surjective (N : ℕ) [NeZero N]
    (p : ZMod N) :
    ∃ q : Fin (2 * (N / 2) + 1),
      (symmetricNyquistCoordinate N q : ZMod N) = p := by
  have hv := ZMod.val_lt p
  by_cases hlow : p.val ≤ N / 2
  · refine ⟨⟨p.val + N / 2, by omega⟩, ?_⟩
    simp [symmetricNyquistCoordinate]
  · have hhigh : N - p.val ≤ N / 2 := by omega
    have hq : N / 2 - (N - p.val) < 2 * (N / 2) + 1 := by omega
    refine ⟨⟨N / 2 - (N - p.val), hq⟩, ?_⟩
    have hcoord :
        ((↑(N / 2 - (N - p.val)) : ℤ) - ↑(N / 2)) =
          -((↑(N - p.val) : ℤ)) := by omega
    rw [symmetricNyquistCoordinate, hcoord]
    rw [← ZMod.natCast_zmod_val p]
    simp only [Int.cast_neg, Int.cast_natCast]
    simp only [ZMod.val_natCast_of_lt hv]
    rw [Nat.cast_sub hv.le, ZMod.natCast_self]
    simp

/-- The finite d-dimensional product encoded as the image of a finite type. -/
def symmetricNyquistModes (d N : ℕ) : Finset (Fin d → ℤ) :=
  Finset.univ.image (fun q : Fin d → Fin (2 * (N / 2) + 1) =>
    fun i => symmetricNyquistCoordinate N (q i))

/-- Inside the signed Nyquist range, the residue's nearest periodic
frequency distance is exactly the signed integer representative's modulus. -/
theorem zmod_nearest_distance_intCast_eq (N : ℕ) [NeZero N] (k : ℤ)
    (hk : 2 * Int.natAbs k ≤ N) :
    min ((k : ZMod N).val) (N - (k : ZMod N).val) = Int.natAbs k := by
  have hN : 0 < N := NeZero.pos N
  by_cases hk0 : 0 ≤ k
  · have habsInt : (Int.natAbs k : ℤ) = k := Int.natAbs_of_nonneg hk0
    have hklt : k < (N : ℤ) := by omega
    have hvalInt : (((k : ZMod N).val : ℕ) : ℤ) = k := by
      rw [ZMod.val_intCast, Int.emod_eq_of_lt (by omega) hklt]
    have hvalInt' : (((k : ZMod N).val : ℕ) : ℤ) = (Int.natAbs k : ℤ) :=
      hvalInt.trans habsInt.symm
    have hval : (k : ZMod N).val = Int.natAbs k := by exact_mod_cast hvalInt'
    rw [hval]
    apply min_eq_left
    omega
  · have hkabs : k = -(Int.natAbs k : ℤ) := by
      have hnot : k ≠ (Int.natAbs k : ℤ) := by
        intro heq
        apply hk0
        rw [heq]
        positivity
      exact (Int.natAbs_eq k).resolve_left hnot
    have hnatAbs_lt : Int.natAbs k < N := by omega
    have hvalNat : ((Int.natAbs k : ℕ) : ZMod N).val = Int.natAbs k :=
      ZMod.val_natCast_of_lt hnatAbs_lt
    have hnonzero : (Int.natAbs k : ZMod N) ≠ 0 := by
      intro hz
      have hv := congrArg ZMod.val hz
      rw [hvalNat, ZMod.val_zero] at hv
      omega
    letI : NeZero (Int.natAbs k : ZMod N) := ⟨hnonzero⟩
    have hnegval : ((-(Int.natAbs k : ℤ) : ℤ) : ZMod N).val = N - Int.natAbs k := by
      simp only [Int.cast_neg, Int.cast_natCast]
      rw [ZMod.val_neg_of_ne_zero, hvalNat]
    have hval : (k : ZMod N).val = N - Int.natAbs k :=
      (congrArg (fun q : ℤ => (q : ZMod N).val) hkabs).trans hnegval
    have hsub : N - (N - Int.natAbs k) = Int.natAbs k :=
      Nat.sub_sub_self (Nat.le_of_lt hnatAbs_lt)
    rw [hval, hsub]
    apply min_eq_right
    omega

/-- The Fourier weight for the Hilbert carrier H^{-s}. -/
def optimalRegularityFourierWeight (d : ℕ) (s : ℝ) (k : Fin d → ℤ) : ℝ :=
  (1 + ∑ i : Fin d, (k i : ℝ) ^ 2) ^ (-s)

theorem optimalRegularity_frequency_norm_sq_le_sum (d : ℕ) (hd : 0 < d)
    (k : Fin d → ℤ) :
    ‖k‖ ^ 2 ≤ ∑ i : Fin d, (k i : ℝ) ^ 2 := by
  classical
  obtain ⟨i₀, hi₀, hmax⟩ :=
    Finset.exists_max_image Finset.univ (fun i : Fin d => ‖k i‖₊)
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)
  have hupper : ‖k‖ ≤ ‖(k i₀ : ℝ)‖ := by
    rw [Pi.norm_def]
    norm_cast
    exact Finset.sup_le fun i hi => hmax i hi
  have hlower : ‖(k i₀ : ℝ)‖ ≤ ‖k‖ := by
    simpa [Int.norm_eq_abs, Real.norm_eq_abs] using norm_le_pi_norm k i₀
  have hnorm : ‖k‖ = ‖(k i₀ : ℝ)‖ := le_antisymm hupper hlower
  rw [hnorm]
  simpa only [Real.norm_eq_abs, sq_abs] using
    (Finset.single_le_sum (s := Finset.univ)
      (fun i hi => sq_nonneg (k i : ℝ)) (Finset.mem_univ i₀))

theorem optimalRegularity_resolvent_weight_summable (d : ℕ) (hd : 0 < d)
    (s mass dispersion : ℝ) (hmass : 0 < mass) (hdispersion : 0 < dispersion)
    (hs : (d : ℝ) / 2 - 1 < s) :
    Summable (fun k : Fin d → ℤ =>
      optimalRegularityFourierWeight d s k /
        (mass ^ 2 + dispersion * ∑ i : Fin d, (k i : ℝ) ^ 2)) := by
  let Q : (Fin d → ℤ) → ℝ := fun k => ∑ i : Fin d, (k i : ℝ) ^ 2
  let δ : ℝ := min (mass ^ 2) dispersion
  let t : ℝ := s + 1
  let p : ℝ := 2 * t
  have ht : 0 < t := by
    dsimp [t]
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd
    linarith
  have hp : (d : ℝ) < p := by
    dsimp [p, t]
    linarith
  have hδ : 0 < δ := by
    dsimp [δ]
    exact lt_min (sq_pos_of_pos hmass) hdispersion
  have hδmass : δ ≤ mass ^ 2 := min_le_left _ _
  have hδdispersion : δ ≤ dispersion := min_le_right _ _
  have hQ (k : Fin d → ℤ) : 0 ≤ Q k := by
    dsimp [Q]
    exact Finset.sum_nonneg fun i hi => sq_nonneg (k i : ℝ)
  have hden (k : Fin d → ℤ) :
      δ * (1 + Q k) ≤ mass ^ 2 + dispersion * Q k := by
    have hmul := mul_le_mul_of_nonneg_right hδdispersion (hQ k)
    dsimp [δ] at hδmass hδdispersion
    dsimp [Q]
    nlinarith
  have hradial := Pphi2Clean.ArbitraryDim.radial_summable hd p hp
  have hmajor : Summable (fun k : Fin d → ℤ =>
      (δ⁻¹ * (2 : ℝ) ^ t) * (1 + ‖k‖) ^ (-p)) := hradial.mul_left _
  apply Summable.of_nonneg_of_le
  · intro k
    apply div_nonneg
    · unfold optimalRegularityFourierWeight
      exact Real.rpow_nonneg (by positivity) _
    · positivity
  · intro k
    let B := 1 + Q k
    have hB : 0 < B := by dsimp [B]; linarith [hQ k]
    have hdenPos : 0 < mass ^ 2 + dispersion * Q k := by positivity
    have hδB : 0 < δ * B := mul_pos hδ hB
    have hinv : (mass ^ 2 + dispersion * Q k)⁻¹ ≤ (δ * B)⁻¹ :=
      (inv_le_inv₀ hdenPos hδB).2 (by simpa [B] using hden k)
    have hA : 0 ≤ B ^ (-s) := Real.rpow_nonneg hB.le _
    have hbase : B ^ (-s) / (mass ^ 2 + dispersion * Q k) ≤
        δ⁻¹ * B ^ (-t) := by
      calc
        B ^ (-s) / (mass ^ 2 + dispersion * Q k) =
            B ^ (-s) * (mass ^ 2 + dispersion * Q k)⁻¹ := by rw [div_eq_mul_inv]
        _ ≤ B ^ (-s) * (δ * B)⁻¹ := mul_le_mul_of_nonneg_left hinv hA
        _ = δ⁻¹ * B ^ (-t) := by
          rw [mul_inv]
          calc
            B ^ (-s) * (δ⁻¹ * B⁻¹) = δ⁻¹ * (B ^ (-s) * B⁻¹) := by ring
            _ = δ⁻¹ * (B ^ (-s) * B ^ (-1 : ℝ)) := by
              rw [← Real.rpow_neg_one B]
            _ = δ⁻¹ * B ^ ((-s) + (-1 : ℝ)) := by
              rw [← Real.rpow_add hB]
            _ = _ := by congr 1; dsimp [t]; ring
    have hnormQ : ‖k‖ ^ 2 ≤ Q k := optimalRegularity_frequency_norm_sq_le_sum d hd k
    have hbaseNorm : 0 < 1 + ‖k‖ ^ 2 := by positivity
    have hQle : 1 + ‖k‖ ^ 2 ≤ B := by dsimp [B, Q]; linarith
    have hdecay : B ^ (-t) ≤ (1 + ‖k‖ ^ 2) ^ (-t) :=
      Real.rpow_le_rpow_of_nonpos hbaseNorm hQle (by linarith)
    have hnormNonneg : 0 ≤ ‖k‖ := norm_nonneg _
    have hhalf : (1 + ‖k‖) ^ 2 / 2 ≤ 1 + ‖k‖ ^ 2 := by
      nlinarith [sq_nonneg (‖k‖ - 1)]
    have hhalfPos : 0 < (1 + ‖k‖) ^ 2 / 2 := by positivity
    have hcompare := Real.rpow_le_rpow_of_nonpos hhalfPos hhalf (by linarith : -t ≤ 0)
    have hfactor : ((1 + ‖k‖) ^ 2 / 2) ^ (-t) =
        (2 : ℝ) ^ t * (1 + ‖k‖) ^ (-p) := by
      let a : ℝ := 1 + ‖k‖
      have ha : 0 < a := by dsimp [a]; positivity
      calc
        ((1 + ‖k‖) ^ 2 / 2) ^ (-t) =
            ((a ^ 2) * (2 : ℝ)⁻¹) ^ (-t) := by simp [a, div_eq_mul_inv]
        _ = (a ^ 2) ^ (-t) * ((2 : ℝ)⁻¹) ^ (-t) :=
          Real.mul_rpow (by positivity) (by norm_num)
        _ = a ^ ((2 : ℝ) * (-t)) * ((2 : ℝ)⁻¹) ^ (-t) := by
          calc
            (a ^ 2) ^ (-t) * ((2 : ℝ)⁻¹) ^ (-t) =
                (a ^ (2 : ℝ)) ^ (-t) * ((2 : ℝ)⁻¹) ^ (-t) := by
              rw [show a ^ 2 = a ^ (2 : ℝ) by
                exact (Real.rpow_natCast a 2).symm]
            _ = a ^ ((2 : ℝ) * (-t)) * ((2 : ℝ)⁻¹) ^ (-t) := by
              rw [Real.rpow_mul ha.le]
        _ = a ^ (-p) * (2 : ℝ) ^ t := by
          rw [show (2 : ℝ) * (-t) = -p by dsimp [p]; ring,
            Real.inv_rpow (by norm_num : 0 ≤ (2 : ℝ)),
            Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)) t]
          simp
        _ = (2 : ℝ) ^ t * (1 + ‖k‖) ^ (-p) := by simp [a, mul_comm]
    have htail : B ^ (-t) ≤ (2 : ℝ) ^ t * (1 + ‖k‖) ^ (-p) := by
      calc
        B ^ (-t) ≤ (1 + ‖k‖ ^ 2) ^ (-t) := hdecay
        _ ≤ ((1 + ‖k‖) ^ 2 / 2) ^ (-t) := hcompare
        _ = _ := hfactor
    change B ^ (-s) / (mass ^ 2 + dispersion * Q k) ≤ _
    calc
      _ ≤ δ⁻¹ * B ^ (-t) := hbase
      _ ≤ δ⁻¹ * ((2 : ℝ) ^ t * (1 + ‖k‖) ^ (-p)) :=
        mul_le_mul_of_nonneg_left htail (inv_nonneg.mpr hδ.le)
      _ = (δ⁻¹ * (2 : ℝ) ^ t) * (1 + ‖k‖) ^ (-p) := by ring
  · exact hmajor

/-- Weighted Fourier H^{-s}, represented by the corresponding weighted ℓ² space. -/
abbrev OptimalRegularityFourierCompletion (d : ℕ) :=
  lp (fun _ : Fin d → ℤ => ℂ) 2

instance optimalRegularityFourierCompletion_measurableSpace (d : ℕ) :
    MeasurableSpace (OptimalRegularityFourierCompletion d) :=
  borel (OptimalRegularityFourierCompletion d)

instance optimalRegularityFourierCompletion_borelSpace (d : ℕ) :
    BorelSpace (OptimalRegularityFourierCompletion d) := ⟨rfl⟩

def optimalRegularityWeightedCoefficients (d : ℕ) (s : ℝ)
    (c : (Fin d → ℤ) → ℂ) : (Fin d → ℤ) → ℂ :=
  fun k => (Real.sqrt (optimalRegularityFourierWeight d s k) : ℂ) * c k

theorem optimalRegularityWeightedCoefficients_memLp2_of_finite_support
    (d : ℕ) (s : ℝ) (N : ℕ) (c : (Fin d → ℤ) → ℂ)
    (hc : ∀ k, k ∉ symmetricNyquistModes d N → c k = 0) :
    Memℓp (optimalRegularityWeightedCoefficients d s c) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
  change Summable (fun k =>
    ‖(Real.sqrt (optimalRegularityFourierWeight d s k) : ℂ) * c k‖ ^ (2 : ℝ))
  refine summable_of_hasFiniteSupport ?_
  apply (symmetricNyquistModes d N).finite_toSet.subset
  intro k hk
  by_contra hkMode
  apply hk
  simp [hc k hkMode]

def optimalRegularityFourierEmbedding (d : ℕ) (s : ℝ) (N : ℕ)
    (c : (Fin d → ℤ) → ℂ)
    (hc : ∀ k, k ∉ symmetricNyquistModes d N → c k = 0) :
    OptimalRegularityFourierCompletion d :=
  ⟨optimalRegularityWeightedCoefficients d s c,
    optimalRegularityWeightedCoefficients_memLp2_of_finite_support
      d s N c hc⟩

theorem optimalRegularityFourierCompletion_norm_sq_eq_modes_sum
    (d N : ℕ) (x : OptimalRegularityFourierCompletion d)
    (hx : ∀ k, k ∉ symmetricNyquistModes d N → x k = 0) :
    ‖x‖ ^ 2 = (symmetricNyquistModes d N).sum (fun k => ‖x k‖ ^ 2) := by
  have hnorm : ‖x‖ ^ 2 = ∑' k : Fin d → ℤ, ‖x k‖ ^ 2 := by
    simpa using lp.norm_rpow_eq_tsum
      (by norm_num : 0 < (2 : ENNReal).toReal) x
  have hzero (k : Fin d → ℤ) (hk : k ∉ symmetricNyquistModes d N) :
      ‖x k‖ ^ 2 = 0 := by
    simp [hx k hk]
  rw [hnorm, tsum_eq_sum hzero]

/-- Reverse every coordinate code to negate a coded frequency. -/
def symmetricNyquistCodeOpposite (d N : ℕ)
    (q : Fin d → Fin (2 * (N / 2) + 1)) : Fin d → Fin (2 * (N / 2) + 1) :=
  fun i => symmetricNyquistCoordinateOpposite N (q i)

theorem symmetricNyquistModes_neg (d N : ℕ) (k : Fin d → ℤ)
    (hk : k ∈ symmetricNyquistModes d N) :
    -k ∈ symmetricNyquistModes d N := by
  classical
  rw [symmetricNyquistModes, Finset.mem_image] at hk ⊢
  obtain ⟨q, hq, hqk⟩ := hk
  refine ⟨symmetricNyquistCodeOpposite d N q, Finset.mem_univ _, ?_⟩
  funext i
  rw [symmetricNyquistCodeOpposite, symmetricNyquistCoordinate_opposite, ← hqk]
  rfl

theorem symmetricNyquistModes_neg_iff (d N : ℕ) (k : Fin d → ℤ) :
    -k ∈ symmetricNyquistModes d N ↔ k ∈ symmetricNyquistModes d N := by
  constructor
  · intro h
    have := symmetricNyquistModes_neg d N (-k) h
    simpa using this
  · exact symmetricNyquistModes_neg d N k

/-- Every discrete lattice mode has at least one signed representative in the
symmetric Nyquist box. Even lattices may have two at endpoint residues. -/
theorem symmetricNyquistModes_residue_surjective (d N : ℕ) [NeZero N]
    (p : Fin d → ZMod N) :
    ∃ k, k ∈ symmetricNyquistModes d N ∧ integerLatticeMode d N k = p := by
  classical
  choose q hq using fun i : Fin d => symmetricNyquistCoordinate_residue_surjective N (p i)
  refine ⟨fun i => symmetricNyquistCoordinate N (q i), ?_, ?_⟩
  · rw [symmetricNyquistModes, Finset.mem_image]
    exact ⟨q, Finset.mem_univ _, rfl⟩
  · funext i
    simpa [integerLatticeMode] using hq i

/-- Signed Nyquist representatives carrying the same periodic lattice character. -/
def symmetricNyquistResidueFiber (d N : ℕ) (k : Fin d → ℤ) :
    Finset (Fin d → ℤ) :=
  (symmetricNyquistModes d N).filter
    (fun q => integerLatticeMode d N q = integerLatticeMode d N k)

/-- The same fiber indexed directly by a discrete lattice residue. -/
def symmetricNyquistLatticeResidueFiber (d N : ℕ)
    (p : Fin d → ZMod N) : Finset (Fin d → ℤ) :=
  (symmetricNyquistModes d N).filter
    (fun q => integerLatticeMode d N q = p)

/-- Each mode receives the reciprocal of the number of symmetric representatives
in its discrete residue fiber. -/
noncomputable def symmetricNyquistFiberShare (d N : ℕ) (k : Fin d → ℤ) : ℝ :=
  ((symmetricNyquistResidueFiber d N k).card : ℝ)⁻¹

theorem symmetricNyquistFiberShare_sq_le_one (d N : ℕ)
    (k : Fin d → ℤ) (hk : k ∈ symmetricNyquistModes d N) :
    symmetricNyquistFiberShare d N k ^ 2 ≤ 1 := by
  have hmem : k ∈ symmetricNyquistResidueFiber d N k := by
    simp [symmetricNyquistResidueFiber, hk]
  have hcard : 1 ≤ (symmetricNyquistResidueFiber d N k).card :=
    Finset.one_le_card.mpr ⟨k, hmem⟩
  have hcardR : (1 : ℝ) ≤ (symmetricNyquistResidueFiber d N k).card := by
    exact_mod_cast hcard
  have hshare : 0 ≤ symmetricNyquistFiberShare d N k := by
    unfold symmetricNyquistFiberShare
    exact inv_nonneg.mpr (Nat.cast_nonneg _)
  have hshare_le : symmetricNyquistFiberShare d N k ≤ 1 := by
    unfold symmetricNyquistFiberShare
    exact inv_le_one_of_one_le₀ hcardR
  nlinarith [mul_nonneg (sub_nonneg.mpr hshare_le)
    (add_nonneg hshare (by norm_num : (0 : ℝ) ≤ 1))]

theorem integerLatticeMode_neg (d N : ℕ) (k : Fin d → ℤ) :
    integerLatticeMode d N (-k) = -integerLatticeMode d N k := by
  funext i
  simp [integerLatticeMode]

theorem symmetricNyquistResidueFiber_card_neg (d N : ℕ) (k : Fin d → ℤ) :
    (symmetricNyquistResidueFiber d N (-k)).card =
      (symmetricNyquistResidueFiber d N k).card := by
  classical
  apply Finset.card_bij (fun q _ => -q)
  · intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqBand, hqMode⟩
    refine Finset.mem_filter.mpr ⟨symmetricNyquistModes_neg d N q hqBand, ?_⟩
    calc
      integerLatticeMode d N (-q) = -integerLatticeMode d N q := integerLatticeMode_neg d N q
      _ = -integerLatticeMode d N (-k) := congrArg Neg.neg hqMode
      _ = integerLatticeMode d N k := by
        simpa only [neg_neg] using (integerLatticeMode_neg d N (-k)).symm
  · intro a ha b hb hab
    exact neg_injective hab
  · intro b hb
    rcases Finset.mem_filter.mp hb with ⟨hbBand, hbMode⟩
    refine ⟨-b, Finset.mem_filter.mpr ?_, by simp⟩
    refine ⟨symmetricNyquistModes_neg d N b hbBand, ?_⟩
    calc
      integerLatticeMode d N (-b) = -integerLatticeMode d N b := integerLatticeMode_neg d N b
      _ = -integerLatticeMode d N k := congrArg Neg.neg hbMode
      _ = integerLatticeMode d N (-k) := (integerLatticeMode_neg d N k).symm

theorem symmetricNyquistFiberShare_neg (d N : ℕ) (k : Fin d → ℤ) :
    symmetricNyquistFiberShare d N (-k) = symmetricNyquistFiberShare d N k := by
  simp [symmetricNyquistFiberShare, symmetricNyquistResidueFiber_card_neg]

theorem symmetricNyquistCoordinate_mem_interval (N : ℕ)
    (q : Fin (2 * (N / 2) + 1)) :
    symmetricNyquistCoordinate N q ∈ symmetricNyquistInterval N := by
  have hqNat : q.val ≤ 2 * (N / 2) := by omega
  have hqInt : (q.val : ℤ) ≤ (2 * (N / 2) : ℕ) := by exact_mod_cast hqNat
  have hqNonneg : (0 : ℤ) ≤ (q.val : ℤ) := Int.natCast_nonneg _
  simp only [symmetricNyquistCoordinate, symmetricNyquistInterval,
    Finset.mem_Icc]
  constructor <;> omega

/-- Every signed representative in the symmetric Nyquist box satisfies the
coordinatewise doubled-frequency cutoff, including both even-N endpoints. -/
theorem symmetricNyquistModes_subset_band (d N : ℕ) (k : Fin d → ℤ)
    (hk : k ∈ symmetricNyquistModes d N) :
    inSymmetricNyquistBand d N k := by
  classical
  rw [symmetricNyquistModes, Finset.mem_image] at hk
  obtain ⟨q, hq, hqk⟩ := hk
  intro i
  rw [← hqk]
  have hqNat : (q i).val ≤ 2 * (N / 2) := by omega
  have hqInt : ((q i).val : ℤ) ≤ ((2 * (N / 2) : ℕ) : ℤ) := by
    exact_mod_cast hqNat
  have hqNonneg : (0 : ℤ) ≤ ((q i).val : ℤ) := Int.natCast_nonneg _
  have hlo : -((N / 2 : ℕ) : ℤ) ≤ symmetricNyquistCoordinate N (q i) := by
    simp only [symmetricNyquistCoordinate]
    omega
  have hhi : symmetricNyquistCoordinate N (q i) ≤ ((N / 2 : ℕ) : ℤ) := by
    simp only [symmetricNyquistCoordinate]
    omega
  have habs : Int.natAbs (symmetricNyquistCoordinate N (q i)) ≤ N / 2 := by
    by_cases hnonneg : 0 ≤ symmetricNyquistCoordinate N (q i)
    · have hint : (Int.natAbs (symmetricNyquistCoordinate N (q i)) : ℤ) ≤
          ((N / 2 : ℕ) : ℤ) := by
        simpa [Int.natAbs_of_nonneg hnonneg] using hhi
      exact_mod_cast hint
    · have hneg : 0 ≤ -symmetricNyquistCoordinate N (q i) := by omega
      have hbound : -symmetricNyquistCoordinate N (q i) ≤ ((N / 2 : ℕ) : ℤ) := by
        omega
      have hint : (Int.natAbs (symmetricNyquistCoordinate N (q i)) : ℤ) ≤
          ((N / 2 : ℕ) : ℤ) := by
        rw [← Int.natAbs_neg, Int.natAbs_of_nonneg hneg]
        exact hbound
      exact_mod_cast hint
  exact (Nat.mul_le_mul_left 2 habs).trans (by omega)

/-- The multidimensional form applies the scalar nearest-distance identity
coordinate by coordinate to a symmetric Nyquist mode. -/
theorem symmetricNyquistMode_coordinate_distance_eq (d N : ℕ) [NeZero N]
    (k : Fin d → ℤ) (hk : k ∈ symmetricNyquistModes d N) (i : Fin d) :
    min (integerLatticeMode d N k i).val
        (N - (integerLatticeMode d N k i).val) = Int.natAbs (k i) := by
  apply zmod_nearest_distance_intCast_eq
  exact symmetricNyquistModes_subset_band d N k hk i

/-- The finite massive symbol on a signed Nyquist mode controls the full
Euclidean frequency square, not only its largest coordinate. -/
theorem fixedVolumeMassSymbolReal_ge_signed_mode
    (d N : ℕ) [NeZero N] (L mass : ℝ) (hL : 0 < L)
    (k : Fin d → ℤ) (hk : k ∈ symmetricNyquistModes d N) :
    mass ^ 2 + 16 / L ^ 2 * ∑ i : Fin d, (k i : ℝ) ^ 2 ≤
      fixedVolumeMassSymbolReal d N L mass (integerLatticeMode d N k) := by
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hcoord (i : Fin d) :
      ((min (integerLatticeMode d N k i).val
        (N - (integerLatticeMode d N k i).val) : ℕ) : ℝ) =
        |(k i : ℝ)| := by
    rw [symmetricNyquistMode_coordinate_distance_eq d N k hk i]
    have hInt : (Int.natAbs (k i) : ℤ) = |k i| := Int.natCast_natAbs _
    have hReal := congrArg (fun z : ℤ => (z : ℝ)) hInt
    simpa only [Int.cast_natCast, Int.cast_abs] using hReal
  have hsin (i : Fin d) :
      2 * |(k i : ℝ)| / (N : ℝ) ≤
        Real.sin (Real.pi * ((integerLatticeMode d N k i).val : ℝ) /
          (N : ℝ)) := by
    have h := stdAddChar_frequency_sin_lower (integerLatticeMode d N k i)
    rw [hcoord i] at h
    exact h
  have hscale :
      16 / L ^ 2 * ∑ i : Fin d, (k i : ℝ) ^ 2 ≤
        4 * (L / (N : ℝ))⁻¹ ^ 2 *
          ∑ i : Fin d,
            Real.sin (Real.pi * ((integerLatticeMode d N k i).val : ℝ) /
              (N : ℝ)) ^ 2 := by
    have hterm (i : Fin d) :
        16 / L ^ 2 * (k i : ℝ) ^ 2 ≤
          4 * (L / (N : ℝ))⁻¹ ^ 2 *
            Real.sin (Real.pi * ((integerLatticeMode d N k i).val : ℝ) /
              (N : ℝ)) ^ 2 := by
      have hs := hsin i
      have hleft : 0 ≤ 2 * |(k i : ℝ)| / (N : ℝ) := by positivity
      have hright : 0 ≤ Real.sin
          (Real.pi * ((integerLatticeMode d N k i).val : ℝ) / (N : ℝ)) :=
        le_trans hleft hs
      have hsquare :
          (2 * |(k i : ℝ)| / (N : ℝ)) ^ 2 ≤
            Real.sin (Real.pi * ((integerLatticeMode d N k i).val : ℝ) /
              (N : ℝ)) ^ 2 := by
        have hprod := mul_nonneg (sub_nonneg.mpr hs)
          (add_nonneg hright hleft)
        nlinarith
      have habs : |(k i : ℝ)| ^ 2 = (k i : ℝ) ^ 2 := sq_abs _
      have hscaled := mul_le_mul_of_nonneg_left hsquare
        (show 4 * (L / (N : ℝ))⁻¹ ^ 2 ≥ 0 by positivity)
      have heq : 4 * (L / (N : ℝ))⁻¹ ^ 2 *
          (2 * |(k i : ℝ)| / (N : ℝ)) ^ 2 =
          16 / L ^ 2 * (k i : ℝ) ^ 2 := by
        field_simp
        nlinarith [habs]
      nlinarith [hscaled, heq]
    have hsum' := Finset.sum_le_sum (s := Finset.univ)
      (fun i hi => hterm i)
    calc
      16 / L ^ 2 * ∑ i : Fin d, (k i : ℝ) ^ 2 =
          ∑ i : Fin d, 16 / L ^ 2 * (k i : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
      _ ≤ ∑ i : Fin d,
          4 * (L / (N : ℝ))⁻¹ ^ 2 *
            Real.sin (Real.pi * ((integerLatticeMode d N k i).val : ℝ) /
              (N : ℝ)) ^ 2 := hsum'
      _ = 4 * (L / (N : ℝ))⁻¹ ^ 2 *
          ∑ i : Fin d,
            Real.sin (Real.pi * ((integerLatticeMode d N k i).val : ℝ) /
              (N : ℝ)) ^ 2 := by rw [Finset.mul_sum]
  rw [fixedVolumeMassSymbolReal]
  nlinarith [hscale]

/-- Truncate a Fourier family to the finite symmetric Nyquist box. -/
def symmetricNyquistTruncation (d N : ℕ)
    (c : (Fin d → ℤ) → ℂ) : (Fin d → ℤ) → ℂ :=
  fun k => if k ∈ symmetricNyquistModes d N then c k else 0

theorem symmetricNyquistTruncation_eq_zero_outside (d N : ℕ)
    (c : (Fin d → ℤ) → ℂ) (k : Fin d → ℤ)
    (hk : k ∉ symmetricNyquistModes d N) :
    symmetricNyquistTruncation d N c k = 0 := by
  simp [symmetricNyquistTruncation, hk]

/-- Equal share assigned to each signed representative of a Nyquist residue. -/
def nyquistShare (d N : ℕ) (k : Fin d → ℤ) : ℝ :=
  (nyquistMultiplicity d N k : ℝ)⁻¹

theorem nyquistShare_mul_multiplicity (d N : ℕ) (k : Fin d → ℤ) :
    nyquistShare d N k * nyquistMultiplicity d N k = 1 := by
  unfold nyquistShare
  have hpos : (0 : ℝ) < nyquistMultiplicity d N k := by
    unfold nyquistMultiplicity
    positivity
  exact inv_mul_cancel₀ hpos.ne'

theorem nyquistMultiplicity_neg (d N : ℕ) (k : Fin d → ℤ) :
    nyquistMultiplicity d N (-k) = nyquistMultiplicity d N k := by
  classical
  unfold nyquistMultiplicity
  have hpred :
      (fun i : Fin d => isNyquistCoordinate N ((-k) i)) =
        (fun i : Fin d => isNyquistCoordinate N (k i)) := by
    funext i
    simp [isNyquistCoordinate]
  have hfilter :
      Finset.univ.filter (fun i : Fin d => isNyquistCoordinate N ((-k) i)) =
        Finset.univ.filter (fun i : Fin d => isNyquistCoordinate N (k i)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Iff.of_eq (congrFun hpred i)
  exact congrArg (fun n : ℕ => 2 ^ n) (congrArg Finset.card hfilter)

theorem nyquistShare_neg (d N : ℕ) (k : Fin d → ℤ) :
    nyquistShare d N (-k) = nyquistShare d N k := by
  simp [nyquistShare, nyquistMultiplicity_neg]

/-- Split a sampled Fourier coefficient equally across its signed Nyquist
representatives, and set all coefficients outside the finite band to zero. -/
def symmetricNyquistSplitCoefficients (d N : ℕ)
    (c : (Fin d → ℤ) → ℂ) : (Fin d → ℤ) → ℂ :=
  fun k => if k ∈ symmetricNyquistModes d N then
    (symmetricNyquistFiberShare d N k : ℂ) * c k else 0

/-- The continuous torus character associated with an integer frequency. -/
def continuousFourierCharacter (L : ℝ) (k : Fin d → ℤ)
    (x : Fin d → ℝ) : ℂ :=
  torusFourierPhase d L k x

theorem continuous_continuousFourierCharacter (L : ℝ) (k : Fin d → ℤ) :
    Continuous (continuousFourierCharacter (d := d) L k) := by
  unfold continuousFourierCharacter torusFourierPhase
  fun_prop

theorem continuousFourierCharacter_neg (L : ℝ) (k : Fin d → ℤ)
    (x : Fin d → ℝ) :
    continuousFourierCharacter L (-k) x =
      star (continuousFourierCharacter L k x) := by
  simpa [continuousFourierCharacter] using
    (torusFourierPhase_star_eq_neg d L k x).symm

/-- The normalized coefficient of a finite lattice field at the residue of an
integer frequency. The normalization is the inverse-transform factor. -/
def symmetricNyquistLatticeCoefficient (d N : ℕ) [NeZero N]
    (f : FinLatticeSites d N → ℂ) (k : Fin d → ℤ) : ℂ :=
  (N : ℂ)⁻¹ ^ d * finiteFourierCoefficient d N f (integerLatticeMode d N k)

theorem symmetricNyquistLatticeCoefficient_conjSymm (d N : ℕ)
    [NeZero N] (f : FinLatticeSites d N → ℂ)
    (hf : ∀ x, f x = star (f x)) (k : Fin d → ℤ) :
    symmetricNyquistLatticeCoefficient d N f (-k) =
      star (symmetricNyquistLatticeCoefficient d N f k) := by
  classical
  unfold symmetricNyquistLatticeCoefficient
  have hmode : integerLatticeMode d N (-k) = -integerLatticeMode d N k := by
    funext i
    simp [integerLatticeMode]
  rw [hmode]
  have hcoeff := finiteFourierCoefficient_star_neg d N f (integerLatticeMode d N k)
  have hreal : (fun x => star (f x)) = f := by
    funext x
    exact (hf x).symm
  rw [hreal] at hcoeff
  rw [hcoeff]
  simp

/-- The symmetric Nyquist lift as a finite Fourier series. Its coefficient
family is the equal-share split of the sampled lattice Fourier coefficients. -/
def symmetricNyquistFourierLift (d N : ℕ) (L : ℝ)
    (c : (Fin d → ℤ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  (symmetricNyquistModes d N).sum (fun k =>
    symmetricNyquistSplitCoefficients d N c k * continuousFourierCharacter L k x)

theorem continuousFourierCharacter_at_latticeSite (d N : ℕ) [NeZero N]
    (L : ℝ) (hL : L ≠ 0) (k : Fin d → ℤ) (x : FinLatticeSites d N) :
    continuousFourierCharacter L k
        (latticePhysicalPoint d N (L / (N : ℝ)) x) =
      periodicFourierCharacter d N (integerLatticeMode d N k) x := by
  simpa [continuousFourierCharacter] using
    (periodicFourierCharacter_eq_torusFourierPhase d N L hL k x).symm

theorem symmetricNyquistFourierLift_at_latticeSite (d N : ℕ) [NeZero N]
    (L : ℝ) (hL : L ≠ 0) (c : (Fin d → ℤ) → ℂ)
    (x : FinLatticeSites d N) :
    symmetricNyquistFourierLift d N L c
        (latticePhysicalPoint d N (L / (N : ℝ)) x) =
      (symmetricNyquistModes d N).sum (fun k =>
        symmetricNyquistSplitCoefficients d N c k *
          periodicFourierCharacter d N (integerLatticeMode d N k) x) := by
  unfold symmetricNyquistFourierLift
  apply Finset.sum_congr rfl
  intro k hk
  rw [continuousFourierCharacter_at_latticeSite d N L hL k x]

theorem continuous_symmetricNyquistFourierLift (d N : ℕ) (L : ℝ)
    (c : (Fin d → ℤ) → ℂ) :
    Continuous (symmetricNyquistFourierLift d N L c) := by
  unfold symmetricNyquistFourierLift
  apply continuous_finsetSum
  intro k hk
  exact continuous_const.mul (continuous_continuousFourierCharacter L k)

theorem symmetricNyquistSplitCoefficients_eq_zero_outside (d N : ℕ)
    (c : (Fin d → ℤ) → ℂ) (k : Fin d → ℤ)
    (hk : k ∉ symmetricNyquistModes d N) :
    symmetricNyquistSplitCoefficients d N c k = 0 := by
  simp [symmetricNyquistSplitCoefficients, hk]

theorem symmetricNyquistSplitCoefficients_conjSymm (d N : ℕ)
    (c : (Fin d → ℤ) → ℂ)
    (hc : ∀ k, c (-k) = star (c k)) (k : Fin d → ℤ) :
    symmetricNyquistSplitCoefficients d N c (-k) =
      star (symmetricNyquistSplitCoefficients d N c k) := by
  classical
  unfold symmetricNyquistSplitCoefficients
  have hm := symmetricNyquistModes_neg_iff d N k
  by_cases hk : k ∈ symmetricNyquistModes d N
  · have hneg : -k ∈ symmetricNyquistModes d N := hm.mpr hk
    simp [hk, hneg, symmetricNyquistFiberShare_neg, hc]
  · have hneg : -k ∉ symmetricNyquistModes d N := fun h => hk (hm.mp h)
    simp [hk, hneg]

theorem symmetricNyquistFourierLift_conjSymm (d N : ℕ) (L : ℝ)
    (c : (Fin d → ℤ) → ℂ)
    (hc : ∀ k, c (-k) = star (c k)) (x : Fin d → ℝ) :
    star (symmetricNyquistFourierLift d N L c x) =
      symmetricNyquistFourierLift d N L c x := by
  classical
  unfold symmetricNyquistFourierLift
  simp only [star_sum]
  symm
  apply Finset.sum_bij (fun k _ => -k)
  · intro k hk
    exact symmetricNyquistModes_neg d N k hk
  · intro k hk l hl hkl
    exact neg_injective hkl
  · intro k hk
    exact ⟨-k, symmetricNyquistModes_neg d N k hk, by simp⟩
  · intro k hk
    rw [symmetricNyquistSplitCoefficients_conjSymm d N c hc k,
      continuousFourierCharacter_neg]
    simp

/-- Apply the symmetric Nyquist split to the actual discrete Fourier transform
of a finite periodic lattice field. -/
def symmetricNyquistLatticeFieldLift (d N : ℕ) [NeZero N]
    (L : ℝ) (f : FinLatticeSites d N → ℂ) (x : Fin d → ℝ) : ℂ :=
  symmetricNyquistFourierLift d N L (symmetricNyquistLatticeCoefficient d N f) x

theorem continuous_symmetricNyquistLatticeFieldLift (d N : ℕ) [NeZero N]
    (L : ℝ) (f : FinLatticeSites d N → ℂ) :
    Continuous (symmetricNyquistLatticeFieldLift d N L f) := by
  exact continuous_symmetricNyquistFourierLift d N L
    (symmetricNyquistLatticeCoefficient d N f)

theorem symmetricNyquistLatticeFieldLift_real (d N : ℕ) [NeZero N]
    (L : ℝ) (f : FinLatticeSites d N → ℂ)
    (hf : ∀ x, f x = star (f x)) (x : Fin d → ℝ) :
    star (symmetricNyquistLatticeFieldLift d N L f x) =
      symmetricNyquistLatticeFieldLift d N L f x := by
  exact symmetricNyquistFourierLift_conjSymm d N L
    (symmetricNyquistLatticeCoefficient d N f)
    (symmetricNyquistLatticeCoefficient_conjSymm d N f hf) x

/-- The finite Nyquist lift's Fourier coefficients as an element of the
weighted H^{-s} Hilbert carrier. -/
def symmetricNyquistLatticeFourierCarrierLift (d N : ℕ) [NeZero N]
    (s : ℝ) (f : FinLatticeSites d N → ℂ) :
    OptimalRegularityFourierCompletion d :=
  optimalRegularityFourierEmbedding d s N
    (symmetricNyquistSplitCoefficients d N
      (symmetricNyquistLatticeCoefficient d N f))
    (fun k hk => symmetricNyquistSplitCoefficients_eq_zero_outside d N
      (symmetricNyquistLatticeCoefficient d N f) k hk)

/-- Direct Fourier-coefficient formula for the actual finite configuration. -/
def actualSymmetricNyquistCarrierLiftDirect (d N : ℕ) [NeZero N] (s : ℝ) :
    FiniteLatticeConfiguration (Fintype.card (FinLatticeSites d N)) →
      OptimalRegularityFourierCompletion d :=
  fun ξ => symmetricNyquistLatticeFourierCarrierLift d N s
    (fun x => (ξ (Pi.single
      ((Fintype.equivFin (FinLatticeSites d N)) x) (1 : ℝ) :
        FiniteLatticeField (Fintype.card (FinLatticeSites d N))) : ℂ))

/-- Carrier image of the lattice delta field at the site numbered by `j`. -/
def symmetricNyquistCarrierSiteVector (d N : ℕ) [NeZero N] (s : ℝ)
    (j : Fin (Fintype.card (FinLatticeSites d N))) :
    OptimalRegularityFourierCompletion d :=
  symmetricNyquistLatticeFourierCarrierLift d N s (fun x =>
    if (Fintype.equivFin (FinLatticeSites d N)) x = j then 1 else 0)

/-- Actual configuration map expressed as a finite linear combination of its
site evaluations and the corresponding Nyquist carrier vectors. -/
def actualSymmetricNyquistCarrierLift (d N : ℕ) [NeZero N] (s : ℝ) :
    FiniteLatticeConfiguration (Fintype.card (FinLatticeSites d N)) →
      OptimalRegularityFourierCompletion d :=
  fun ξ => ∑ j : Fin (Fintype.card (FinLatticeSites d N)),
    ξ (Pi.single j (1 : ℝ) : FiniteLatticeField
      (Fintype.card (FinLatticeSites d N))) •
        symmetricNyquistCarrierSiteVector d N s j

theorem actualFiniteConfigurationField_eq_siteExpansion (d N : ℕ) [NeZero N]
    (ξ : FiniteLatticeConfiguration (Fintype.card (FinLatticeSites d N))) :
    (fun x : FinLatticeSites d N =>
      (ξ (Pi.single ((Fintype.equivFin (FinLatticeSites d N)) x) (1 : ℝ) :
        FiniteLatticeField (Fintype.card (FinLatticeSites d N))) : ℂ)) =
    ∑ j : Fin (Fintype.card (FinLatticeSites d N)),
      (ξ (Pi.single j (1 : ℝ) :
        FiniteLatticeField (Fintype.card (FinLatticeSites d N))) : ℂ) •
        (fun x : FinLatticeSites d N =>
          if (Fintype.equivFin (FinLatticeSites d N)) x = j then 1 else 0) := by
  classical
  funext x
  simp [Finset.sum_apply, Pi.smul_apply]

theorem finiteFourierCoefficient_actual_eq_site_sum (d N : ℕ) [NeZero N]
    (ξ : FiniteLatticeConfiguration (Fintype.card (FinLatticeSites d N)))
    (p : FinLatticeSites d N) :
    finiteFourierCoefficient d N
        (fun x => (ξ (Pi.single ((Fintype.equivFin (FinLatticeSites d N)) x)
          (1 : ℝ) : FiniteLatticeField (Fintype.card (FinLatticeSites d N))) : ℂ)) p =
      ∑ j : Fin (Fintype.card (FinLatticeSites d N)),
        (ξ (Pi.single j (1 : ℝ) :
          FiniteLatticeField (Fintype.card (FinLatticeSites d N))) : ℂ) *
          finiteFourierCoefficient d N
            (fun x => if (Fintype.equivFin (FinLatticeSites d N)) x = j then 1 else 0) p := by
  classical
  rw [actualFiniteConfigurationField_eq_siteExpansion]
  unfold finiteFourierCoefficient
  simp_rw [Finset.sum_apply, Pi.smul_apply]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [smul_eq_mul]
  change (∑ x, (((ξ (Pi.single j (1 : ℝ) : FiniteLatticeField
      (Fintype.card (FinLatticeSites d N))) : ℂ) *
        (if (Fintype.equivFin (FinLatticeSites d N)) x = j then 1 else 0)) *
          periodicFourierCharacter d N (-p) x) =
    ((ξ (Pi.single j (1 : ℝ) : FiniteLatticeField
      (Fintype.card (FinLatticeSites d N))) : ℂ) *
        ∑ x, (if (Fintype.equivFin (FinLatticeSites d N)) x = j then 1 else 0) *
          periodicFourierCharacter d N (-p) x))
  calc
    _ = ∑ x, ((ξ (Pi.single j (1 : ℝ) : FiniteLatticeField
        (Fintype.card (FinLatticeSites d N))) : ℂ) *
          ((if (Fintype.equivFin (FinLatticeSites d N)) x = j then 1 else 0) *
            periodicFourierCharacter d N (-p) x)) := by
          apply Finset.sum_congr rfl
          intro x hx
          ring
    _ = (ξ (Pi.single j (1 : ℝ) : FiniteLatticeField
          (Fintype.card (FinLatticeSites d N))) : ℂ) *
        ∑ x, ((if (Fintype.equivFin (FinLatticeSites d N)) x = j then 1 else 0) *
          periodicFourierCharacter d N (-p) x) := by
          simp only [Finset.mul_sum]

/-- The real Fourier component of the actual lattice configuration is a real
linear combination of the lattice coordinates with character-real weights. -/
theorem finiteFourierCoefficient_actual_re (d N : ℕ) [NeZero N]
    (ξ : FiniteLatticeConfiguration (Fintype.card (FinLatticeSites d N)))
    (p : FinLatticeSites d N) :
    (finiteFourierCoefficient d N
      (fun x => (ξ (Pi.single ((Fintype.equivFin (FinLatticeSites d N)) x)
        (1 : ℝ) : FiniteLatticeField (Fintype.card (FinLatticeSites d N))) : ℂ)) p).re =
      ∑ x : FinLatticeSites d N,
        ξ (Pi.single ((Fintype.equivFin (FinLatticeSites d N)) x) (1 : ℝ) :
          FiniteLatticeField (Fintype.card (FinLatticeSites d N))) *
          (periodicFourierCharacter d N (-p) x).re := by
  simp [finiteFourierCoefficient, Complex.mul_re]

/-- The imaginary Fourier component is the corresponding real linear
combination with character-imaginary weights. -/
theorem finiteFourierCoefficient_actual_im (d N : ℕ) [NeZero N]
    (ξ : FiniteLatticeConfiguration (Fintype.card (FinLatticeSites d N)))
    (p : FinLatticeSites d N) :
    (finiteFourierCoefficient d N
      (fun x => (ξ (Pi.single ((Fintype.equivFin (FinLatticeSites d N)) x)
        (1 : ℝ) : FiniteLatticeField (Fintype.card (FinLatticeSites d N))) : ℂ)) p).im =
      ∑ x : FinLatticeSites d N,
        ξ (Pi.single ((Fintype.equivFin (FinLatticeSites d N)) x) (1 : ℝ) :
          FiniteLatticeField (Fintype.card (FinLatticeSites d N))) *
          (periodicFourierCharacter d N (-p) x).im := by
  simp [finiteFourierCoefficient, Complex.mul_im]

/-- Reconstruct a linear functional on a finite coordinate space from its
values on the coordinate vectors. -/
theorem weakDual_fin_coordinate_sum {n : ℕ}
    (ξ : WeakDual ℝ (Fin n → ℝ)) (f : Fin n → ℝ) :
    ξ f = ∑ j : Fin n, f j * ξ (Pi.single j (1 : ℝ)) := by
  have hf : f = ∑ j : Fin n, f j • (Pi.single j (1 : ℝ) : Fin n → ℝ) := by
    funext i
    simp [Pi.single_apply]
  calc
    ξ f = ξ (∑ j : Fin n, f j • (Pi.single j (1 : ℝ) : Fin n → ℝ)) := by
      rw [← hf]
    _ = ∑ j : Fin n, ξ (f j • (Pi.single j (1 : ℝ) : Fin n → ℝ)) := map_sum _ _ _
    _ = ∑ j : Fin n, f j * ξ (Pi.single j (1 : ℝ)) := by
      simp [map_smul]

/-- Real part of the lattice Fourier coefficient as one real test against the
numbered-site weak dual. -/
def actualLatticeFourierRealProbe (d N : ℕ) [NeZero N]
    (p : FinLatticeSites d N) : Fin (Fintype.card (FinLatticeSites d N)) → ℝ :=
  fun j => (periodicFourierCharacter d N (-p)
    ((Fintype.equivFin (FinLatticeSites d N)).symm j)).re

theorem finiteFourierCoefficient_actual_re_eq_probe (d N : ℕ) [NeZero N]
    (ξ : FiniteLatticeConfiguration (Fintype.card (FinLatticeSites d N)))
    (p : FinLatticeSites d N) :
    (finiteFourierCoefficient d N
      (fun x => (ξ (Pi.single ((Fintype.equivFin (FinLatticeSites d N)) x)
        (1 : ℝ) : FiniteLatticeField (Fintype.card (FinLatticeSites d N))) : ℂ)) p).re =
      ξ (actualLatticeFourierRealProbe d N p) := by
  rw [finiteFourierCoefficient_actual_re]
  have hsum :
      (∑ x : FinLatticeSites d N,
        ξ (Pi.single ((Fintype.equivFin (FinLatticeSites d N)) x) (1 : ℝ)) *
          (periodicFourierCharacter d N (-p) x).re) =
      ∑ j : Fin (Fintype.card (FinLatticeSites d N)),
        ξ (Pi.single j (1 : ℝ)) * actualLatticeFourierRealProbe d N p j := by
    simpa [actualLatticeFourierRealProbe] using
      (Fintype.equivFin (FinLatticeSites d N)).sum_comp
        (fun j => ξ (Pi.single j (1 : ℝ)) *
          (periodicFourierCharacter d N (-p)
            ((Fintype.equivFin (FinLatticeSites d N)).symm j)).re)
  calc
    _ = ∑ j : Fin (Fintype.card (FinLatticeSites d N)),
        actualLatticeFourierRealProbe d N p j * ξ (Pi.single j (1 : ℝ)) := by
      rw [hsum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = ξ (actualLatticeFourierRealProbe d N p) :=
      (weakDual_fin_coordinate_sum ξ _).symm

/-- Imaginary Fourier component as a real test on numbered lattice sites. -/
def actualLatticeFourierImagProbe (d N : ℕ) [NeZero N]
    (p : FinLatticeSites d N) : Fin (Fintype.card (FinLatticeSites d N)) → ℝ :=
  fun j => (periodicFourierCharacter d N (-p)
    ((Fintype.equivFin (FinLatticeSites d N)).symm j)).im

theorem actualLatticeFourierRealProbe_reindex_eq (d N : ℕ) [NeZero N]
    (L : ℝ) (hL : 0 < L) (k : Fin d → ℤ) :
    (fun x : FinLatticeSites d N =>
      actualLatticeFourierRealProbe d N (integerLatticeMode d N k)
        ((Fintype.equivFin (FinLatticeSites d N)) x)) =
      fun x => ((L / (N : ℝ)) ^ d)⁻¹ *
        latticeTestField (physicalTestEval d N (L / (N : ℝ)))
          (periodicCosineTest d L (-k) hL)
          ((Fintype.equivFin (FinLatticeSites d N)) x) := by
  funext x
  have hchar : periodicFourierCharacter d N
      (integerLatticeMode d N (-k)) x =
      torusFourierPhase d L (-k)
        (latticePhysicalPoint d N (L / (N : ℝ)) x) := by
    exact periodicFourierCharacter_eq_torusFourierPhase d N L hL.ne' (-k) x
  have hmode : -integerLatticeMode d N k = integerLatticeMode d N (-k) := by
    exact (integerLatticeMode_neg d N k).symm
  have hcos : periodicCosineTest d L (-k) hL
      (latticePhysicalPoint d N (L / (N : ℝ)) x) =
      (periodicFourierCharacter d N (integerLatticeMode d N (-k)) x).re := by
    rw [periodicCosineTest_apply, hchar]
    simp only [torusFourierPhase, Complex.exp_ofReal_mul_I_re]
  simp only [actualLatticeFourierRealProbe, Equiv.symm_apply_apply]
  change (periodicFourierCharacter d N (-integerLatticeMode d N k) x).re = _
  rw [hmode, ← hcos]
  simp [latticeTestField, physicalTestEval]
  field_simp [pow_ne_zero d
    (ne_of_gt (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))))]

theorem actualLatticeFourierImagProbe_reindex_eq (d N : ℕ) [NeZero N]
    (L : ℝ) (hL : 0 < L) (k : Fin d → ℤ) :
    (fun x : FinLatticeSites d N =>
      actualLatticeFourierImagProbe d N (integerLatticeMode d N k)
        ((Fintype.equivFin (FinLatticeSites d N)) x)) =
      fun x => ((L / (N : ℝ)) ^ d)⁻¹ *
        latticeTestField (physicalTestEval d N (L / (N : ℝ)))
          (periodicSineTest d L (-k) hL)
          ((Fintype.equivFin (FinLatticeSites d N)) x) := by
  funext x
  have hchar : periodicFourierCharacter d N
      (integerLatticeMode d N (-k)) x =
      torusFourierPhase d L (-k)
        (latticePhysicalPoint d N (L / (N : ℝ)) x) := by
    exact periodicFourierCharacter_eq_torusFourierPhase d N L hL.ne' (-k) x
  have hmode : -integerLatticeMode d N k = integerLatticeMode d N (-k) := by
    exact (integerLatticeMode_neg d N k).symm
  have hsin : periodicSineTest d L (-k) hL
      (latticePhysicalPoint d N (L / (N : ℝ)) x) =
      (periodicFourierCharacter d N (integerLatticeMode d N (-k)) x).im := by
    rw [periodicSineTest_apply, hchar]
    unfold torusFourierPhase
    change Real.sin _ = (Complex.exp ((↑_ : ℂ) * Complex.I)).im
    rw [Complex.exp_ofReal_mul_I_im]
  simp only [actualLatticeFourierImagProbe, Equiv.symm_apply_apply]
  change (periodicFourierCharacter d N (-integerLatticeMode d N k) x).im = _
  rw [hmode, ← hsin]
  simp [latticeTestField, physicalTestEval]
  field_simp [pow_ne_zero d
    (ne_of_gt (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))))]

theorem finiteFourierCoefficient_actual_im_eq_probe (d N : ℕ) [NeZero N]
    (ξ : FiniteLatticeConfiguration (Fintype.card (FinLatticeSites d N)))
    (p : FinLatticeSites d N) :
    (finiteFourierCoefficient d N
      (fun x => (ξ (Pi.single ((Fintype.equivFin (FinLatticeSites d N)) x)
        (1 : ℝ) : FiniteLatticeField (Fintype.card (FinLatticeSites d N))) : ℂ)) p).im =
      ξ (actualLatticeFourierImagProbe d N p) := by
  rw [finiteFourierCoefficient_actual_im]
  have hsum :
      (∑ x : FinLatticeSites d N,
        ξ (Pi.single ((Fintype.equivFin (FinLatticeSites d N)) x) (1 : ℝ)) *
          (periodicFourierCharacter d N (-p) x).im) =
      ∑ j : Fin (Fintype.card (FinLatticeSites d N)),
        ξ (Pi.single j (1 : ℝ)) * actualLatticeFourierImagProbe d N p j := by
    simpa [actualLatticeFourierImagProbe] using
      (Fintype.equivFin (FinLatticeSites d N)).sum_comp
        (fun j => ξ (Pi.single j (1 : ℝ)) *
          (periodicFourierCharacter d N (-p)
            ((Fintype.equivFin (FinLatticeSites d N)).symm j)).im)
  calc
    _ = ∑ j : Fin (Fintype.card (FinLatticeSites d N)),
        actualLatticeFourierImagProbe d N p j * ξ (Pi.single j (1 : ℝ)) := by
      rw [hsum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = ξ (actualLatticeFourierImagProbe d N p) :=
      (weakDual_fin_coordinate_sum ξ _).symm

theorem actualLatticeFourier_real_covariance (d N : ℕ) [NeZero N]
    (T : (Fin (Fintype.card (FinLatticeSites d N)) → ℝ) →L[ℝ]
      EuclideanSpace ℝ (Fin (Fintype.card (FinLatticeSites d N))))
    (p q : FinLatticeSites d N) :
    (∫ z, (finiteFourierCoefficient d N
        (fun x => (covarianceConfiguration T z
          (Pi.single ((Fintype.equivFin (FinLatticeSites d N)) x) (1 : ℝ)) : ℂ)) p).re *
        (finiteFourierCoefficient d N
          (fun x => (covarianceConfiguration T z
            (Pi.single ((Fintype.equivFin (FinLatticeSites d N)) x) (1 : ℝ)) : ℂ)) q).re
      ∂Pphi2Clean.LatticeGaussian.productGaussian
        (Fintype.card (Fin (Fintype.card (FinLatticeSites d N)))) 1) =
      @inner ℝ (EuclideanSpace ℝ (Fin (Fintype.card (FinLatticeSites d N)))) _
        (T (actualLatticeFourierRealProbe d N p))
        (T (actualLatticeFourierRealProbe d N q)) := by
  have hp (z : Fin (Fintype.card (Fin (Fintype.card (FinLatticeSites d N)))) → ℝ) :=
    finiteFourierCoefficient_actual_re_eq_probe d N (covarianceConfiguration T z) p
  have hq (z : Fin (Fintype.card (Fin (Fintype.card (FinLatticeSites d N)))) → ℝ) :=
    finiteFourierCoefficient_actual_re_eq_probe d N (covarianceConfiguration T z) q
  calc
    _ = ∫ z, covarianceConfiguration T z (actualLatticeFourierRealProbe d N p) *
        covarianceConfiguration T z (actualLatticeFourierRealProbe d N q) ∂_ := by
      apply integral_congr_ae
      filter_upwards [] with z
      rw [hp z, hq z]
    _ = _ := covarianceConfiguration_covariance T _ _

theorem actualLatticeFourier_imag_covariance (d N : ℕ) [NeZero N]
    (T : (Fin (Fintype.card (FinLatticeSites d N)) → ℝ) →L[ℝ]
      EuclideanSpace ℝ (Fin (Fintype.card (FinLatticeSites d N))))
    (p q : FinLatticeSites d N) :
    (∫ z, (finiteFourierCoefficient d N
        (fun x => (covarianceConfiguration T z
          (Pi.single ((Fintype.equivFin (FinLatticeSites d N)) x) (1 : ℝ)) : ℂ)) p).im *
        (finiteFourierCoefficient d N
          (fun x => (covarianceConfiguration T z
            (Pi.single ((Fintype.equivFin (FinLatticeSites d N)) x) (1 : ℝ)) : ℂ)) q).im
      ∂Pphi2Clean.LatticeGaussian.productGaussian
        (Fintype.card (Fin (Fintype.card (FinLatticeSites d N)))) 1) =
      @inner ℝ (EuclideanSpace ℝ (Fin (Fintype.card (FinLatticeSites d N)))) _
        (T (actualLatticeFourierImagProbe d N p))
        (T (actualLatticeFourierImagProbe d N q)) := by
  have hp (z : Fin (Fintype.card (Fin (Fintype.card (FinLatticeSites d N)))) → ℝ) :=
    finiteFourierCoefficient_actual_im_eq_probe d N (covarianceConfiguration T z) p
  have hq (z : Fin (Fintype.card (Fin (Fintype.card (FinLatticeSites d N)))) → ℝ) :=
    finiteFourierCoefficient_actual_im_eq_probe d N (covarianceConfiguration T z) q
  calc
    _ = ∫ z, covarianceConfiguration T z (actualLatticeFourierImagProbe d N p) *
        covarianceConfiguration T z (actualLatticeFourierImagProbe d N q) ∂_ := by
      apply integral_congr_ae
      filter_upwards [] with z
      rw [hp z, hq z]
    _ = _ := covarianceConfiguration_covariance T _ _

/-- The actual numbered lattice Gaussian Fourier real coordinates have the
physical discrete Green covariance, with the lattice coefficient normalization
kept explicit. -/
theorem actualLatticeFourier_real_covariance_eq_green (d N : ℕ) [NeZero N]
    (L mass : ℝ) (hL : 0 < L) (hmass : 0 < mass)
    (k l : Fin d → ℤ) :
    (∫ z, (finiteFourierCoefficient d N
        (fun x => (covarianceConfiguration
          (numberedLatticeCovarianceGJ d N (L / (N : ℝ)) mass
            (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hmass) z
          (Pi.single ((Fintype.equivFin (FinLatticeSites d N)) x)
            (1 : ℝ)) : ℂ)) (integerLatticeMode d N k)).re *
        (finiteFourierCoefficient d N
          (fun x => (covarianceConfiguration
            (numberedLatticeCovarianceGJ d N (L / (N : ℝ)) mass
              (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hmass) z
            (Pi.single ((Fintype.equivFin (FinLatticeSites d N)) x)
              (1 : ℝ)) : ℂ)) (integerLatticeMode d N l)).re
      ∂Pphi2Clean.LatticeGaussian.productGaussian
        (Fintype.card (Fin (Fintype.card (FinLatticeSites d N)))) 1) =
      ((L / (N : ℝ)) ^ d)⁻¹ ^ 2 *
        (discreteFourierGreenPairing d N L mass
          (periodicCosineTest d L (-k) hL)
          (periodicCosineTest d L (-l) hL)).re := by
  rw [actualLatticeFourier_real_covariance]
  have hk := actualLatticeFourierRealProbe_reindex_eq d N L hL k
  have hl := actualLatticeFourierRealProbe_reindex_eq d N L hL l
  have hk' : actualLatticeFourierRealProbe d N (integerLatticeMode d N k) =
      ((L / (N : ℝ)) ^ d)⁻¹ • fun x =>
        latticeTestField (physicalTestEval d N (L / (N : ℝ)))
          (periodicCosineTest d L (-k) hL)
          x := by
    funext j
    simpa only [Equiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul] using
      congrFun hk ((Fintype.equivFin (FinLatticeSites d N)).symm j)
  have hl' : actualLatticeFourierRealProbe d N (integerLatticeMode d N l) =
      ((L / (N : ℝ)) ^ d)⁻¹ • fun x =>
        latticeTestField (physicalTestEval d N (L / (N : ℝ)))
          (periodicCosineTest d L (-l) hL)
          x := by
    funext j
    simpa only [Equiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul] using
      congrFun hl ((Fintype.equivFin (FinLatticeSites d N)).symm j)
  rw [hk', hl']
  simp only [map_smul, real_inner_smul_left, real_inner_smul_right]
  have hgreen := numberedLatticeCovarianceGJ_physical_eq_fourier
    d N L mass hL hmass (periodicCosineTest d L (-k) hL)
      (periodicCosineTest d L (-l) hL)
  rw [hgreen]
  ring

theorem actualLatticeFourier_imag_covariance_eq_green (d N : ℕ) [NeZero N]
    (L mass : ℝ) (hL : 0 < L) (hmass : 0 < mass)
    (k l : Fin d → ℤ) :
    (∫ z, (finiteFourierCoefficient d N
        (fun x => (covarianceConfiguration
          (numberedLatticeCovarianceGJ d N (L / (N : ℝ)) mass
            (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hmass) z
          (Pi.single ((Fintype.equivFin (FinLatticeSites d N)) x)
            (1 : ℝ)) : ℂ)) (integerLatticeMode d N k)).im *
        (finiteFourierCoefficient d N
          (fun x => (covarianceConfiguration
            (numberedLatticeCovarianceGJ d N (L / (N : ℝ)) mass
              (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hmass) z
            (Pi.single ((Fintype.equivFin (FinLatticeSites d N)) x)
              (1 : ℝ)) : ℂ)) (integerLatticeMode d N l)).im
      ∂Pphi2Clean.LatticeGaussian.productGaussian
        (Fintype.card (Fin (Fintype.card (FinLatticeSites d N)))) 1) =
      ((L / (N : ℝ)) ^ d)⁻¹ ^ 2 *
        (discreteFourierGreenPairing d N L mass
          (periodicSineTest d L (-k) hL)
          (periodicSineTest d L (-l) hL)).re := by
  rw [actualLatticeFourier_imag_covariance]
  have hk := actualLatticeFourierImagProbe_reindex_eq d N L hL k
  have hl := actualLatticeFourierImagProbe_reindex_eq d N L hL l
  have hk' : actualLatticeFourierImagProbe d N (integerLatticeMode d N k) =
      ((L / (N : ℝ)) ^ d)⁻¹ • fun x =>
        latticeTestField (physicalTestEval d N (L / (N : ℝ)))
          (periodicSineTest d L (-k) hL) x := by
    funext j
    simpa only [Equiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul] using
      congrFun hk ((Fintype.equivFin (FinLatticeSites d N)).symm j)
  have hl' : actualLatticeFourierImagProbe d N (integerLatticeMode d N l) =
      ((L / (N : ℝ)) ^ d)⁻¹ • fun x =>
        latticeTestField (physicalTestEval d N (L / (N : ℝ)))
          (periodicSineTest d L (-l) hL) x := by
    funext j
    simpa only [Equiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul] using
      congrFun hl ((Fintype.equivFin (FinLatticeSites d N)).symm j)
  rw [hk', hl']
  simp only [map_smul, real_inner_smul_left, real_inner_smul_right]
  have hgreen := numberedLatticeCovarianceGJ_physical_eq_fourier
    d N L mass hL hmass (periodicSineTest d L (-k) hL)
      (periodicSineTest d L (-l) hL)
  rw [hgreen]
  ring

/-- The complex Fourier coefficient's second moment is the sum of its real and
imaginary physical Green energies. Keeping the two terms explicit preserves
the self-opposite Nyquist cases without assuming a generic-mode factor. -/
theorem actualLatticeFourierCoefficient_norm_sq_eq_green (d N : ℕ) [NeZero N]
    (L mass : ℝ) (hL : 0 < L) (hmass : 0 < mass) (k : Fin d → ℤ) :
    (∫ z, ‖finiteFourierCoefficient d N
        (fun x => (covarianceConfiguration
          (numberedLatticeCovarianceGJ d N (L / (N : ℝ)) mass
            (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hmass) z
          (Pi.single ((Fintype.equivFin (FinLatticeSites d N)) x)
            (1 : ℝ)) : ℂ)) (integerLatticeMode d N k)‖ ^ 2
      ∂Pphi2Clean.LatticeGaussian.productGaussian
        (Fintype.card (Fin (Fintype.card (FinLatticeSites d N)))) 1) =
      ((L / (N : ℝ)) ^ d)⁻¹ ^ 2 *
        ((discreteFourierGreenPairing d N L mass
          (periodicCosineTest d L (-k) hL)
          (periodicCosineTest d L (-k) hL)).re +
        (discreteFourierGreenPairing d N L mass
          (periodicSineTest d L (-k) hL)
          (periodicSineTest d L (-k) hL)).re) := by
  let T := numberedLatticeCovarianceGJ d N (L / (N : ℝ)) mass
    (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hmass
  let μ := Pphi2Clean.LatticeGaussian.productGaussian
    (Fintype.card (Fin (Fintype.card (FinLatticeSites d N)))) 1
  let c := fun z => finiteFourierCoefficient d N
    (fun x => (covarianceConfiguration T z
      (Pi.single ((Fintype.equivFin (FinLatticeSites d N)) x)
        (1 : ℝ)) : ℂ)) (integerLatticeMode d N k)
  let fc := actualLatticeFourierRealProbe d N (integerLatticeMode d N k)
  let fs := actualLatticeFourierImagProbe d N (integerLatticeMode d N k)
  have hcre (z) : (c z).re = covarianceConfiguration T z fc := by
    dsimp [c, fc]
    exact finiteFourierCoefficient_actual_re_eq_probe d N (covarianceConfiguration T z)
      (integerLatticeMode d N k)
  have hcim (z) : (c z).im = covarianceConfiguration T z fs := by
    dsimp [c, fs]
    exact finiteFourierCoefficient_actual_im_eq_probe d N (covarianceConfiguration T z)
      (integerLatticeMode d N k)
  have hrealInt : Integrable (fun z => (c z).re ^ 2) μ := by
    have h := (covarianceConfiguration_memLp T fc).integrable_sq
    apply h.congr
    filter_upwards [] with z
    rw [hcre z]
  have himagInt : Integrable (fun z => (c z).im ^ 2) μ := by
    have h := (covarianceConfiguration_memLp T fs).integrable_sq
    apply h.congr
    filter_upwards [] with z
    rw [hcim z]
  have hreal := actualLatticeFourier_real_covariance_eq_green d N L mass hL hmass k k
  have himag := actualLatticeFourier_imag_covariance_eq_green d N L mass hL hmass k k
  have hrealSq :
      (∫ z, (finiteFourierCoefficient d N
        (fun x => (covarianceConfiguration T z
          (Pi.single ((Fintype.equivFin (FinLatticeSites d N)) x)
            (1 : ℝ)) : ℂ)) (integerLatticeMode d N k)).re ^ 2 ∂μ) =
        ((L / (N : ℝ)) ^ d)⁻¹ ^ 2 *
          (discreteFourierGreenPairing d N L mass
            (periodicCosineTest d L (-k) hL)
            (periodicCosineTest d L (-k) hL)).re := by
    simpa only [pow_two] using hreal
  have himagSq :
      (∫ z, (finiteFourierCoefficient d N
        (fun x => (covarianceConfiguration T z
          (Pi.single ((Fintype.equivFin (FinLatticeSites d N)) x)
            (1 : ℝ)) : ℂ)) (integerLatticeMode d N k)).im ^ 2 ∂μ) =
        ((L / (N : ℝ)) ^ d)⁻¹ ^ 2 *
          (discreteFourierGreenPairing d N L mass
            (periodicSineTest d L (-k) hL)
            (periodicSineTest d L (-k) hL)).re := by
    simpa only [pow_two] using himag
  calc
    (∫ z, ‖c z‖ ^ 2 ∂μ) =
        ∫ z, (c z).re ^ 2 + (c z).im ^ 2 ∂μ := by
          apply integral_congr_ae
          filter_upwards [] with z
          rw [Complex.sq_norm, ← Complex.re_add_im (c z), Complex.normSq_add_mul_I]
          simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
    _ = (∫ z, (c z).re ^ 2 ∂μ) +
        ∫ z, (c z).im ^ 2 ∂μ := integral_add hrealInt himagInt
    _ = _ := by
      rw [show (∫ z, (c z).re ^ 2 ∂μ) = _ by simpa [c, μ] using hrealSq,
        show (∫ z, (c z).im ^ 2 ∂μ) = _ by simpa [c, μ] using himagSq]
      ring

theorem discreteFourierGreenPairing_cos_sin_eq_resolvent
    (d N : ℕ) [NeZero N] (L mass : ℝ) (hL : 0 < L) (hmass : 0 < mass)
    (k : Fin d → ℤ) :
    (discreteFourierGreenPairing d N L mass
        (periodicCosineTest d L (-k) hL) (periodicCosineTest d L (-k) hL)).re +
      (discreteFourierGreenPairing d N L mass
        (periodicSineTest d L (-k) hL) (periodicSineTest d L (-k) hL)).re =
      ((L : ℂ) ^ d /
        fixedVolumeMassSymbol d N L mass (integerLatticeMode d N k)).re := by
  have hmode := integerLatticeMode_neg d N k
  have hden : fixedVolumeMassSymbol d N L mass (integerLatticeMode d N (-k)) =
      fixedVolumeMassSymbol d N L mass (integerLatticeMode d N k) := by
    rw [hmode]
    exact fixedVolumeMassSymbol_neg d N L mass (integerLatticeMode d N k)
  have hcos := discreteFourierGreenPairing_periodicCosineTest d N L mass hL hmass (-k)
  have hsin := discreteFourierGreenPairing_periodicSineTest d N L mass hL hmass (-k)
  rw [hcos, hsin, hden]
  by_cases hself : integerLatticeMode d N (-k) = -integerLatticeMode d N (-k)
  · simp only [if_pos hself, Complex.zero_re, add_zero]
  · simp only [if_neg hself]
    have hsum :
        ((L : ℂ) ^ d /
          fixedVolumeMassSymbol d N L mass (integerLatticeMode d N k)) / 2 +
        ((L : ℂ) ^ d /
          fixedVolumeMassSymbol d N L mass (integerLatticeMode d N k)) / 2 =
        (L : ℂ) ^ d /
          fixedVolumeMassSymbol d N L mass (integerLatticeMode d N k) := by ring
    simpa using congrArg Complex.re hsum

def actualLatticeFourierCoefficientUnderGaussian (d N : ℕ) [NeZero N]
    (L mass : ℝ) (hL : 0 < L) (hmass : 0 < mass)
    (z : Fin (Fintype.card (Fin (Fintype.card (FinLatticeSites d N)))) → ℝ)
    (k : Fin d → ℤ) : ℂ :=
  finiteFourierCoefficient d N
    (fun x => (covarianceConfiguration
      (numberedLatticeCovarianceGJ d N (L / (N : ℝ)) mass
        (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hmass) z
      (Pi.single ((Fintype.equivFin (FinLatticeSites d N)) x)
        (1 : ℝ)) : ℂ)) (integerLatticeMode d N k)

private theorem actualLatticeFourierCoefficient_norm_sq_integrable
    (d N : ℕ) [NeZero N] (L mass : ℝ) (hL : 0 < L) (hmass : 0 < mass)
    (k : Fin d → ℤ) :
    Integrable (fun z => ‖actualLatticeFourierCoefficientUnderGaussian
      d N L mass hL hmass z k‖ ^ 2)
      (Pphi2Clean.LatticeGaussian.productGaussian
        (Fintype.card (Fin (Fintype.card (FinLatticeSites d N)))) 1) := by
  let T := numberedLatticeCovarianceGJ d N (L / (N : ℝ)) mass
    (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hmass
  let fc := actualLatticeFourierRealProbe d N (integerLatticeMode d N k)
  let fs := actualLatticeFourierImagProbe d N (integerLatticeMode d N k)
  refine ((covarianceConfiguration_memLp T fc).integrable_sq.add
    (covarianceConfiguration_memLp T fs).integrable_sq).congr ?_
  filter_upwards [] with z
  let c := actualLatticeFourierCoefficientUnderGaussian d N L mass hL hmass z k
  have hre : c.re = covarianceConfiguration T z fc :=
    finiteFourierCoefficient_actual_re_eq_probe d N (covarianceConfiguration T z) _
  have him : c.im = covarianceConfiguration T z fs :=
    finiteFourierCoefficient_actual_im_eq_probe d N (covarianceConfiguration T z) _
  change (covarianceConfiguration T z fc) ^ 2 +
    (covarianceConfiguration T z fs) ^ 2 = ‖c‖ ^ 2
  rw [← hre, ← him, Complex.sq_norm, ← Complex.re_add_im c, Complex.normSq_add_mul_I]
  simp

theorem actualLatticeFourierCoefficient_norm_sq_eq_resolvent
    (d N : ℕ) [NeZero N] (L mass : ℝ) (hL : 0 < L) (hmass : 0 < mass)
    (k : Fin d → ℤ) :
    (∫ z, ‖actualLatticeFourierCoefficientUnderGaussian d N L mass hL hmass z k‖ ^ 2
      ∂Pphi2Clean.LatticeGaussian.productGaussian
        (Fintype.card (Fin (Fintype.card (FinLatticeSites d N)))) 1) =
      ((L / (N : ℝ)) ^ d)⁻¹ ^ 2 *
        ((L : ℂ) ^ d /
          fixedVolumeMassSymbol d N L mass (integerLatticeMode d N k)).re := by
  calc
    _ = ((L / (N : ℝ)) ^ d)⁻¹ ^ 2 *
        ((discreteFourierGreenPairing d N L mass
          (periodicCosineTest d L (-k) hL)
          (periodicCosineTest d L (-k) hL)).re +
        (discreteFourierGreenPairing d N L mass
          (periodicSineTest d L (-k) hL)
          (periodicSineTest d L (-k) hL)).re) := by
      simpa only [actualLatticeFourierCoefficientUnderGaussian] using
        actualLatticeFourierCoefficient_norm_sq_eq_green d N L mass hL hmass k
    _ = _ := by
      rw [discreteFourierGreenPairing_cos_sin_eq_resolvent d N L mass hL hmass k]

theorem continuous_actualSymmetricNyquistCarrierLift (d N : ℕ) [NeZero N]
    (s : ℝ) : Continuous (actualSymmetricNyquistCarrierLift d N s) := by
  unfold actualSymmetricNyquistCarrierLift
  apply continuous_finsetSum
  intro j hj
  exact (WeakDual.eval_continuous (Pi.single j (1 : ℝ) : FiniteLatticeField
    (Fintype.card (FinLatticeSites d N)))).smul continuous_const

theorem actualSymmetricNyquistCarrierLift_eq_direct (d N : ℕ) [NeZero N]
    (s : ℝ) (ξ : FiniteLatticeConfiguration (Fintype.card (FinLatticeSites d N))) :
    actualSymmetricNyquistCarrierLift d N s ξ =
      actualSymmetricNyquistCarrierLiftDirect d N s ξ := by
  apply lp.ext
  funext k
  unfold actualSymmetricNyquistCarrierLift actualSymmetricNyquistCarrierLiftDirect
  rw [lp.coeFn_sum]
  simp only [Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply,
    Complex.real_smul]
  by_cases hk : k ∈ symmetricNyquistModes d N
  · simp only [actualSymmetricNyquistCarrierLift,
      actualSymmetricNyquistCarrierLiftDirect,
      symmetricNyquistCarrierSiteVector,
      symmetricNyquistLatticeFourierCarrierLift,
      optimalRegularityFourierEmbedding,
      optimalRegularityWeightedCoefficients,
      symmetricNyquistSplitCoefficients,
      symmetricNyquistLatticeCoefficient, hk]
    rw [finiteFourierCoefficient_actual_eq_site_sum]
    simp only [if_true]
    calc
      (∑ i : Fin (Fintype.card (FinLatticeSites d N)),
        (ξ (Pi.single i (1 : ℝ) : FiniteLatticeField
          (Fintype.card (FinLatticeSites d N))) : ℂ) *
          ((Real.sqrt (optimalRegularityFourierWeight d s k) : ℂ) *
            ((symmetricNyquistFiberShare d N k : ℂ) *
              ((N : ℂ)⁻¹ ^ d *
                finiteFourierCoefficient d N
                  (fun x => if (Fintype.equivFin (FinLatticeSites d N)) x = i then 1 else 0)
                  (integerLatticeMode d N k))))) =
        ∑ i : Fin (Fintype.card (FinLatticeSites d N)),
          ((Real.sqrt (optimalRegularityFourierWeight d s k) : ℂ) *
            (symmetricNyquistFiberShare d N k : ℂ) * (N : ℂ)⁻¹ ^ d) *
            ((ξ (Pi.single i (1 : ℝ) : FiniteLatticeField
              (Fintype.card (FinLatticeSites d N))) : ℂ) *
              finiteFourierCoefficient d N
                (fun x => if (Fintype.equivFin (FinLatticeSites d N)) x = i then 1 else 0)
                (integerLatticeMode d N k)) := by
          apply Finset.sum_congr rfl
          intro i hi
          ring
      _ = ((Real.sqrt (optimalRegularityFourierWeight d s k) : ℂ) *
            (symmetricNyquistFiberShare d N k : ℂ) * (N : ℂ)⁻¹ ^ d) *
          ∑ i : Fin (Fintype.card (FinLatticeSites d N)),
            ((ξ (Pi.single i (1 : ℝ) : FiniteLatticeField
              (Fintype.card (FinLatticeSites d N))) : ℂ) *
              finiteFourierCoefficient d N
                (fun x => if (Fintype.equivFin (FinLatticeSites d N)) x = i then 1 else 0)
                (integerLatticeMode d N k)) := by
          exact (Finset.mul_sum Finset.univ _ _).symm
      _ = (Real.sqrt (optimalRegularityFourierWeight d s k) : ℂ) *
          ((symmetricNyquistFiberShare d N k : ℂ) *
            ((N : ℂ)⁻¹ ^ d *
              ∑ i : Fin (Fintype.card (FinLatticeSites d N)),
                ((ξ (Pi.single i (1 : ℝ) : FiniteLatticeField
                  (Fintype.card (FinLatticeSites d N))) : ℂ) *
                  finiteFourierCoefficient d N
                    (fun x => if (Fintype.equivFin (FinLatticeSites d N)) x = i then 1 else 0)
                    (integerLatticeMode d N k)))) := by ring
  · simp [actualSymmetricNyquistCarrierLift,
      actualSymmetricNyquistCarrierLiftDirect,
      symmetricNyquistCarrierSiteVector,
      symmetricNyquistLatticeFourierCarrierLift,
      optimalRegularityFourierEmbedding,
      optimalRegularityWeightedCoefficients,
      symmetricNyquistSplitCoefficients,
      symmetricNyquistLatticeCoefficient, hk]

theorem continuous_actualSymmetricNyquistCarrierLiftDirect (d N : ℕ)
    [NeZero N] (s : ℝ) :
    Continuous (actualSymmetricNyquistCarrierLiftDirect d N s) := by
  have hfun : actualSymmetricNyquistCarrierLiftDirect d N s =
      actualSymmetricNyquistCarrierLift d N s := by
    funext ξ
    exact (actualSymmetricNyquistCarrierLift_eq_direct d N s ξ).symm
  rw [hfun]
  exact continuous_actualSymmetricNyquistCarrierLift d N s

/-- The actual finite periodic lattice Gaussian pushed to the symmetric
Nyquist Fourier coefficients in the weighted H^{-s} carrier. -/
def symmetricNyquistCarrierCoefficientMap (d N : ℕ) [NeZero N] (s : ℝ)
    (c : Fin (Fintype.card (FinLatticeSites d N)) → ℝ) :
    OptimalRegularityFourierCompletion d :=
  ∑ j, c j • symmetricNyquistCarrierSiteVector d N s j

theorem continuous_symmetricNyquistCarrierCoefficientMap (d N : ℕ)
    [NeZero N] (s : ℝ) :
    Continuous (symmetricNyquistCarrierCoefficientMap d N s) := by
  unfold symmetricNyquistCarrierCoefficientMap
  apply continuous_finsetSum
  intro j hj
  exact (continuous_apply j).smul continuous_const

theorem measurable_actualSymmetricNyquistCarrierLift (d N : ℕ)
    [NeZero N] (s : ℝ) :
    Measurable (actualSymmetricNyquistCarrierLift d N s) := by
  have hcoords : Measurable (fun ξ : FiniteLatticeConfiguration
      (Fintype.card (FinLatticeSites d N)) =>
        fun j : Fin (Fintype.card (FinLatticeSites d N)) =>
          ξ (Pi.single j (1 : ℝ) : FiniteLatticeField
            (Fintype.card (FinLatticeSites d N)))) := by
    apply measurable_pi_lambda
    intro j
    exact (measurable_pi_apply (Pi.single j (1 : ℝ) : FiniteLatticeField
      (Fintype.card (FinLatticeSites d N)))).comp (comap_measurable _)
  have hmap : Measurable (fun ξ : FiniteLatticeConfiguration
      (Fintype.card (FinLatticeSites d N)) =>
        symmetricNyquistCarrierCoefficientMap d N s (fun j =>
          ξ (Pi.single j (1 : ℝ) : FiniteLatticeField
            (Fintype.card (FinLatticeSites d N))))) :=
    (continuous_symmetricNyquistCarrierCoefficientMap d N s).measurable.comp hcoords
  have heq : actualSymmetricNyquistCarrierLift d N s =
      (fun ξ => symmetricNyquistCarrierCoefficientMap d N s (fun j =>
        ξ (Pi.single j (1 : ℝ) : FiniteLatticeField
          (Fintype.card (FinLatticeSites d N))))) := by
    funext ξ
    rfl
  rw [heq]
  exact hmap

def actualSymmetricNyquistGaussianMeasure (d N : ℕ) [NeZero N]
    (L mass s : ℝ) (hL : 0 < L) (hmass : 0 < mass) :
    Measure (OptimalRegularityFourierCompletion d) :=
  (Pphi2Clean.LatticeGaussian.productGaussian
    (Fintype.card (Fin (Fintype.card (FinLatticeSites d N)))) 1).map
    (fun z => actualSymmetricNyquistCarrierLift d N s
      (covarianceConfiguration
        (numberedLatticeCovarianceGJ d N (L / (N : ℝ)) mass
          (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hmass) z))

theorem actualSymmetricNyquistGaussianMeasure_probability (d N : ℕ)
    [NeZero N] (L mass s : ℝ) (hL : 0 < L) (hmass : 0 < mass) :
    IsProbabilityMeasure (actualSymmetricNyquistGaussianMeasure d N L mass s hL hmass) := by
  unfold actualSymmetricNyquistGaussianMeasure
  have hmeas := (measurable_actualSymmetricNyquistCarrierLift d N s).comp
    (covarianceConfiguration_measurable
      (numberedLatticeCovarianceGJ d N (L / (N : ℝ)) mass
        (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hmass))
  exact (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).2 inferInstance

theorem actualSymmetricNyquistCarrierLift_apply (d N : ℕ) [NeZero N]
    (s : ℝ) (ξ : FiniteLatticeConfiguration (Fintype.card (FinLatticeSites d N)))
    (k : Fin d → ℤ) :
    actualSymmetricNyquistCarrierLift d N s ξ k =
      optimalRegularityWeightedCoefficients d s
        (symmetricNyquistSplitCoefficients d N
          (symmetricNyquistLatticeCoefficient d N
            (fun x : FinLatticeSites d N =>
              (ξ (Pi.single ((Fintype.equivFin (FinLatticeSites d N)) x) (1 : ℝ) :
                FiniteLatticeField (Fintype.card (FinLatticeSites d N))) : ℂ)))) k := by
  rw [actualSymmetricNyquistCarrierLift_eq_direct d N s ξ]
  rfl

theorem actualSymmetricNyquistCarrierLift_coordinate_eq_zero_outside
    (d N : ℕ) [NeZero N] (s : ℝ)
    (ξ : FiniteLatticeConfiguration (Fintype.card (FinLatticeSites d N)))
    (k : Fin d → ℤ) (hk : k ∉ symmetricNyquistModes d N) :
    actualSymmetricNyquistCarrierLift d N s ξ k = 0 := by
  rw [actualSymmetricNyquistCarrierLift_apply]
  simp [optimalRegularityWeightedCoefficients,
    symmetricNyquistSplitCoefficients_eq_zero_outside d N
      (symmetricNyquistLatticeCoefficient d N
        (fun x : FinLatticeSites d N =>
          (ξ (Pi.single ((Fintype.equivFin (FinLatticeSites d N)) x) (1 : ℝ) :
            FiniteLatticeField (Fintype.card (FinLatticeSites d N))) : ℂ))) k hk]

theorem actualSymmetricNyquistCarrierLift_norm_sq_eq_modes_sum
    (d N : ℕ) [NeZero N] (s : ℝ)
    (ξ : FiniteLatticeConfiguration (Fintype.card (FinLatticeSites d N))) :
    ‖actualSymmetricNyquistCarrierLift d N s ξ‖ ^ 2 =
      (symmetricNyquistModes d N).sum (fun k =>
        ‖actualSymmetricNyquistCarrierLift d N s ξ k‖ ^ 2) := by
  apply optimalRegularityFourierCompletion_norm_sq_eq_modes_sum
  intro k hk
  exact actualSymmetricNyquistCarrierLift_coordinate_eq_zero_outside d N s ξ k hk

theorem actualSymmetricNyquistGaussianMeasure_coordinate_second_moment
    (d N : ℕ) [NeZero N] (L mass s : ℝ) (hL : 0 < L) (hmass : 0 < mass)
    (k : Fin d → ℤ) :
    (∫ x : OptimalRegularityFourierCompletion d, ‖x k‖ ^ 2 ∂
      actualSymmetricNyquistGaussianMeasure d N L mass s hL hmass) =
    (∫ z, ‖((actualSymmetricNyquistCarrierLift d N s ∘
      covarianceConfiguration
        (numberedLatticeCovarianceGJ d N (L / (N : ℝ)) mass
          (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hmass) ) z) k‖ ^ 2 ∂
      Pphi2Clean.LatticeGaussian.productGaussian
        (Fintype.card (Fin (Fintype.card (FinLatticeSites d N)))) 1) := by
  have hmap := (measurable_actualSymmetricNyquistCarrierLift d N s).comp
    (covarianceConfiguration_measurable
      (numberedLatticeCovarianceGJ d N (L / (N : ℝ)) mass
        (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hmass))
  have hcont : Continuous
      (fun x : OptimalRegularityFourierCompletion d => ‖x k‖ ^ 2) := by
    exact ((lp.evalCLM ℂ (fun _ : (Fin d → ℤ) => ℂ) 2 k).continuous.norm).pow 2
  unfold actualSymmetricNyquistGaussianMeasure
  exact integral_map hmap.aemeasurable hcont.aestronglyMeasurable

private theorem actualSymmetricNyquistCarrierLift_apply_in_band
    (d N : ℕ) [NeZero N] (s : ℝ)
    (ξ : FiniteLatticeConfiguration (Fintype.card (FinLatticeSites d N)))
    (k : Fin d → ℤ) (hk : k ∈ symmetricNyquistModes d N) :
    actualSymmetricNyquistCarrierLift d N s ξ k =
      ((Real.sqrt (optimalRegularityFourierWeight d s k) : ℂ) *
        (symmetricNyquistFiberShare d N k : ℂ) * ((N : ℂ)⁻¹ ^ d)) *
      finiteFourierCoefficient d N
        (fun x => (ξ (Pi.single ((Fintype.equivFin (FinLatticeSites d N)) x)
          (1 : ℝ)) : ℂ)) (integerLatticeMode d N k) := by
  rw [actualSymmetricNyquistCarrierLift_apply]
  simp only [optimalRegularityWeightedCoefficients, symmetricNyquistSplitCoefficients,
    hk, if_true, symmetricNyquistLatticeCoefficient]
  ring

theorem actualSymmetricNyquistGaussianMeasure_coordinate_sq_integrable
    (d N : ℕ) [NeZero N] (L mass s : ℝ) (hL : 0 < L) (hmass : 0 < mass)
    (k : Fin d → ℤ) :
    Integrable (fun x : OptimalRegularityFourierCompletion d => ‖x k‖ ^ 2)
      (actualSymmetricNyquistGaussianMeasure d N L mass s hL hmass) := by
  let T := numberedLatticeCovarianceGJ d N (L / (N : ℝ)) mass
    (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hmass
  have hmap := (measurable_actualSymmetricNyquistCarrierLift d N s).comp
    (covarianceConfiguration_measurable T)
  have hcont : Continuous (fun x : OptimalRegularityFourierCompletion d => ‖x k‖ ^ 2) :=
    ((lp.evalCLM ℂ (fun _ : (Fin d → ℤ) => ℂ) 2 k).continuous.norm).pow 2
  unfold actualSymmetricNyquistGaussianMeasure
  apply (integrable_map_measure hcont.aestronglyMeasurable hmap.aemeasurable).2
  by_cases hk : k ∈ symmetricNyquistModes d N
  · let β : ℂ := (Real.sqrt (optimalRegularityFourierWeight d s k) : ℂ) *
      (symmetricNyquistFiberShare d N k : ℂ) * ((N : ℂ)⁻¹ ^ d)
    have hraw := actualLatticeFourierCoefficient_norm_sq_integrable d N L mass hL hmass k
    apply (hraw.const_mul (‖β‖ ^ 2)).congr
    filter_upwards [] with z
    change _ = ‖actualSymmetricNyquistCarrierLift d N s (covarianceConfiguration T z) k‖ ^ 2
    simp only [actualSymmetricNyquistCarrierLift_apply_in_band d N s _ k hk,
      norm_mul, mul_pow, β, actualLatticeFourierCoefficientUnderGaussian, T]
  · refine (integrable_zero _ _ _).congr ?_
    filter_upwards [] with z
    change 0 = ‖actualSymmetricNyquistCarrierLift d N s (covarianceConfiguration T z) k‖ ^ 2
    simp [actualSymmetricNyquistCarrierLift_coordinate_eq_zero_outside d N s _ k hk]

theorem actualSymmetricNyquistGaussianMeasure_coordinate_second_moment_eq_raw
    (d N : ℕ) [NeZero N] (L mass s : ℝ) (hL : 0 < L) (hmass : 0 < mass)
    (k : Fin d → ℤ) (hk : k ∈ symmetricNyquistModes d N) :
    (∫ x : OptimalRegularityFourierCompletion d, ‖x k‖ ^ 2 ∂
      actualSymmetricNyquistGaussianMeasure d N L mass s hL hmass) =
      ‖(Real.sqrt (optimalRegularityFourierWeight d s k) : ℂ) *
        (symmetricNyquistFiberShare d N k : ℂ) * ((N : ℂ)⁻¹ ^ d)‖ ^ 2 *
        (∫ z, ‖actualLatticeFourierCoefficientUnderGaussian d N L mass hL hmass z k‖ ^ 2 ∂
          Pphi2Clean.LatticeGaussian.productGaussian
            (Fintype.card (Fin (Fintype.card (FinLatticeSites d N)))) 1) := by
  rw [actualSymmetricNyquistGaussianMeasure_coordinate_second_moment]
  let β : ℂ := (Real.sqrt (optimalRegularityFourierWeight d s k) : ℂ) *
    (symmetricNyquistFiberShare d N k : ℂ) * ((N : ℂ)⁻¹ ^ d)
  have hcoef (z : Fin (Fintype.card (Fin (Fintype.card (FinLatticeSites d N)))) → ℝ) :
      (actualSymmetricNyquistCarrierLift d N s
        (covarianceConfiguration
          (numberedLatticeCovarianceGJ d N (L / (N : ℝ)) mass
            (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hmass) z)) k =
        β * actualLatticeFourierCoefficientUnderGaussian d N L mass hL hmass z k := by
    exact actualSymmetricNyquistCarrierLift_apply_in_band d N s _ k hk
  have hpoint (z : Fin (Fintype.card (Fin (Fintype.card (FinLatticeSites d N)))) → ℝ) :
      ‖(actualSymmetricNyquistCarrierLift d N s
        (covarianceConfiguration
          (numberedLatticeCovarianceGJ d N (L / (N : ℝ)) mass
            (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hmass) z)) k‖ ^ 2 =
        ‖β‖ ^ 2 *
          ‖actualLatticeFourierCoefficientUnderGaussian d N L mass hL hmass z k‖ ^ 2 := by
    rw [hcoef z, norm_mul]
    ring
  calc
    _ = ∫ z, ‖β‖ ^ 2 *
          ‖actualLatticeFourierCoefficientUnderGaussian d N L mass hL hmass z k‖ ^ 2 ∂
          Pphi2Clean.LatticeGaussian.productGaussian
            (Fintype.card (Fin (Fintype.card (FinLatticeSites d N)))) 1 := by
      apply integral_congr_ae
      filter_upwards [] with z
      exact hpoint z
    _ = ‖β‖ ^ 2 *
          (∫ z, ‖actualLatticeFourierCoefficientUnderGaussian d N L mass hL hmass z k‖ ^ 2 ∂
            Pphi2Clean.LatticeGaussian.productGaussian
              (Fintype.card (Fin (Fintype.card (FinLatticeSites d N)))) 1) := by
      rw [integral_const_mul]

theorem actualSymmetricNyquistGaussianMeasure_coordinate_second_moment_eq_resolvent
    (d N : ℕ) [NeZero N] (L mass s : ℝ) (hL : 0 < L) (hmass : 0 < mass)
    (k : Fin d → ℤ) (hk : k ∈ symmetricNyquistModes d N) :
    (∫ x : OptimalRegularityFourierCompletion d, ‖x k‖ ^ 2 ∂
      actualSymmetricNyquistGaussianMeasure d N L mass s hL hmass) =
      ‖(Real.sqrt (optimalRegularityFourierWeight d s k) : ℂ) *
        (symmetricNyquistFiberShare d N k : ℂ) * ((N : ℂ)⁻¹ ^ d)‖ ^ 2 *
        ((L / (N : ℝ)) ^ d)⁻¹ ^ 2 *
        ((L : ℝ) ^ d /
          fixedVolumeMassSymbolReal d N L mass (integerLatticeMode d N k)) := by
  rw [actualSymmetricNyquistGaussianMeasure_coordinate_second_moment_eq_raw
      d N L mass s hL hmass k hk,
    actualLatticeFourierCoefficient_norm_sq_eq_resolvent d N L mass hL hmass k]
  have hsymbol : fixedVolumeMassSymbol d N L mass (integerLatticeMode d N k) =
      (fixedVolumeMassSymbolReal d N L mass (integerLatticeMode d N k) : ℂ) :=
    fixedVolumeMassSymbol_eq_real d N L mass (integerLatticeMode d N k)
  rw [hsymbol]
  have hquot : ((L : ℂ) ^ d /
      (fixedVolumeMassSymbolReal d N L mass (integerLatticeMode d N k) : ℂ)).re =
      (L : ℝ) ^ d /
        fixedVolumeMassSymbolReal d N L mass (integerLatticeMode d N k) := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_div]
    norm_cast
  rw [hquot]
  ring

theorem symmetricNyquistCarrier_normalization_cancel
    (d N : ℕ) [NeZero N] (L weight share : ℝ)
    (hL : 0 < L) (hweight : 0 ≤ weight) :
    ‖(Real.sqrt weight : ℂ) * (share : ℂ) * ((N : ℂ)⁻¹ ^ d)‖ ^ 2 *
        ((L / (N : ℝ)) ^ d)⁻¹ ^ 2 * L ^ d =
      weight * share ^ 2 / L ^ d := by
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hnorm :
      ‖(Real.sqrt weight : ℂ) * (share : ℂ) * ((N : ℂ)⁻¹ ^ d)‖ =
        Real.sqrt weight * |share| * ((N : ℝ) ^ d)⁻¹ := by
    simp [Complex.norm_mul, Complex.norm_real, Complex.norm_pow,
      norm_inv, Complex.norm_natCast,
      Real.norm_of_nonneg (Real.sqrt_nonneg weight), ← inv_pow]
  have hcell : ((L / (N : ℝ)) ^ d)⁻¹ = (N : ℝ) ^ d / L ^ d := by
    rw [div_pow, inv_div]
  rw [hnorm, hcell, mul_pow, mul_pow, Real.sq_sqrt hweight, sq_abs]
  field_simp
  <;> ring

theorem actualSymmetricNyquistGaussianMeasure_coordinate_second_moment_eq_normalized_resolvent
    (d N : ℕ) [NeZero N] (L mass s : ℝ) (hL : 0 < L) (hmass : 0 < mass)
    (k : Fin d → ℤ) (hk : k ∈ symmetricNyquistModes d N) :
    (∫ x : OptimalRegularityFourierCompletion d, ‖x k‖ ^ 2 ∂
      actualSymmetricNyquistGaussianMeasure d N L mass s hL hmass) =
      optimalRegularityFourierWeight d s k * symmetricNyquistFiberShare d N k ^ 2 /
        ((L : ℝ) ^ d *
          fixedVolumeMassSymbolReal d N L mass (integerLatticeMode d N k)) := by
  rw [actualSymmetricNyquistGaussianMeasure_coordinate_second_moment_eq_resolvent
    d N L mass s hL hmass k hk]
  have hw : 0 ≤ optimalRegularityFourierWeight d s k := by
    unfold optimalRegularityFourierWeight
    positivity
  have hcancel := symmetricNyquistCarrier_normalization_cancel d N L
    (optimalRegularityFourierWeight d s k) (symmetricNyquistFiberShare d N k) hL hw
  have hLpow : L ^ d ≠ 0 := pow_ne_zero _ hL.ne'
  have hsymbolPos := fixedVolumeMassSymbolReal_pos d N L mass hmass
    (integerLatticeMode d N k)
  have hsymbolNe :
      fixedVolumeMassSymbolReal d N L mass (integerLatticeMode d N k) ≠ 0 :=
    hsymbolPos.ne'
  calc
    _ = (‖(Real.sqrt (optimalRegularityFourierWeight d s k) : ℂ) *
          (symmetricNyquistFiberShare d N k : ℂ) * ((N : ℂ)⁻¹ ^ d)‖ ^ 2 *
          ((L / (N : ℝ)) ^ d)⁻¹ ^ 2 * (L : ℝ) ^ d) /
          fixedVolumeMassSymbolReal d N L mass (integerLatticeMode d N k) := by
      field_simp [hsymbolNe]
      <;> ring
    _ = (optimalRegularityFourierWeight d s k *
          symmetricNyquistFiberShare d N k ^ 2 / L ^ d) /
          fixedVolumeMassSymbolReal d N L mass (integerLatticeMode d N k) := by
      rw [hcancel]
    _ = _ := by
      field_simp [hLpow, hsymbolNe]
      <;> ring

theorem actualSymmetricNyquistGaussianMeasure_coordinate_second_moment_le_resolvent
    (d N : ℕ) [NeZero N] (L mass s : ℝ) (hL : 0 < L) (hmass : 0 < mass)
    (k : Fin d → ℤ) (hk : k ∈ symmetricNyquistModes d N) :
    (∫ x : OptimalRegularityFourierCompletion d, ‖x k‖ ^ 2 ∂
      actualSymmetricNyquistGaussianMeasure d N L mass s hL hmass) ≤
      optimalRegularityFourierWeight d s k * symmetricNyquistFiberShare d N k ^ 2 /
        ((L : ℝ) ^ d *
          (mass ^ 2 + 16 / L ^ 2 * ∑ i : Fin d, (k i : ℝ) ^ 2)) := by
  rw [actualSymmetricNyquistGaussianMeasure_coordinate_second_moment_eq_normalized_resolvent
    d N L mass s hL hmass k hk]
  have hsymbol := fixedVolumeMassSymbolReal_ge_signed_mode d N L mass hL k hk
  have hweight : 0 ≤ optimalRegularityFourierWeight d s k := by
    unfold optimalRegularityFourierWeight
    positivity
  have hshare : 0 ≤ symmetricNyquistFiberShare d N k ^ 2 := sq_nonneg _
  have hnum := mul_nonneg hweight hshare
  have hden : 0 < (L : ℝ) ^ d *
      (mass ^ 2 + 16 / L ^ 2 * ∑ i : Fin d, (k i : ℝ) ^ 2) := by
    positivity
  have hdenle : (L : ℝ) ^ d *
      (mass ^ 2 + 16 / L ^ 2 * ∑ i : Fin d, (k i : ℝ) ^ 2) ≤
      (L : ℝ) ^ d * fixedVolumeMassSymbolReal d N L mass (integerLatticeMode d N k) :=
    mul_le_mul_of_nonneg_left hsymbol (pow_nonneg hL.le d)
  exact div_le_div_of_nonneg_left hnum hden hdenle

theorem actualSymmetricNyquistGaussianMeasure_coordinate_second_moment_le_summable_majorant
    (d N : ℕ) [NeZero N] (L mass s : ℝ) (hL : 0 < L) (hmass : 0 < mass)
    (k : Fin d → ℤ) (hk : k ∈ symmetricNyquistModes d N) :
    (∫ x : OptimalRegularityFourierCompletion d, ‖x k‖ ^ 2 ∂
      actualSymmetricNyquistGaussianMeasure d N L mass s hL hmass) ≤
      optimalRegularityFourierWeight d s k /
        ((L : ℝ) ^ d *
          (mass ^ 2 + 16 / L ^ 2 * ∑ i : Fin d, (k i : ℝ) ^ 2)) := by
  have hweight : 0 ≤ optimalRegularityFourierWeight d s k := by
    unfold optimalRegularityFourierWeight
    positivity
  have hshare := symmetricNyquistFiberShare_sq_le_one d N k hk
  have hnum := mul_le_mul_of_nonneg_left hshare hweight
  have hden : 0 ≤ (L : ℝ) ^ d *
      (mass ^ 2 + 16 / L ^ 2 * ∑ i : Fin d, (k i : ℝ) ^ 2) := by
    positivity
  calc
    _ ≤ optimalRegularityFourierWeight d s k * symmetricNyquistFiberShare d N k ^ 2 /
        ((L : ℝ) ^ d *
          (mass ^ 2 + 16 / L ^ 2 * ∑ i : Fin d, (k i : ℝ) ^ 2)) :=
      actualSymmetricNyquistGaussianMeasure_coordinate_second_moment_le_resolvent
        d N L mass s hL hmass k hk
    _ ≤ _ := by simpa using div_le_div_of_nonneg_right hnum hden

theorem actualSymmetricNyquistGaussianMeasure_total_coordinate_second_moment_le
    (d N : ℕ) [NeZero N] (L mass s : ℝ) (hd : 0 < d)
    (hL : 0 < L) (hmass : 0 < mass)
    (hs : (d : ℝ) / 2 - 1 < s) :
    (symmetricNyquistModes d N).sum (fun k =>
      ∫ x : OptimalRegularityFourierCompletion d, ‖x k‖ ^ 2 ∂
        actualSymmetricNyquistGaussianMeasure d N L mass s hL hmass) ≤
      (L ^ d)⁻¹ * ∑' k : Fin d → ℤ,
        optimalRegularityFourierWeight d s k /
          (mass ^ 2 + 16 / L ^ 2 * ∑ i : Fin d, (k i : ℝ) ^ 2) := by
  let resolvent : (Fin d → ℤ) → ℝ := fun k =>
    optimalRegularityFourierWeight d s k /
      (mass ^ 2 + 16 / L ^ 2 * ∑ i : Fin d, (k i : ℝ) ^ 2)
  have hresolvent : Summable resolvent := by
    apply optimalRegularity_resolvent_weight_summable d hd s mass (16 / L ^ 2)
    · exact hmass
    · positivity
    · exact hs
  have hscale : Summable (fun k => (L ^ d)⁻¹ * resolvent k) :=
    hresolvent.mul_left _
  have hLpow : 0 < L ^ d := pow_pos hL d
  calc
    _ ≤ (symmetricNyquistModes d N).sum (fun k => (L ^ d)⁻¹ * resolvent k) := by
      apply Finset.sum_le_sum
      intro k hk
      have hcoord := actualSymmetricNyquistGaussianMeasure_coordinate_second_moment_le_summable_majorant
        d N L mass s hL hmass k hk
      have hden : mass ^ 2 + 16 / L ^ 2 * ∑ i : Fin d, (k i : ℝ) ^ 2 ≠ 0 := by
        positivity
      dsimp [resolvent]
      calc
        _ ≤ optimalRegularityFourierWeight d s k /
            (L ^ d * (mass ^ 2 + 16 / L ^ 2 *
              ∑ i : Fin d, (k i : ℝ) ^ 2)) := hcoord
        _ = (L ^ d)⁻¹ * resolvent k := by
          dsimp [resolvent]
          field_simp [hLpow.ne', hden]
          <;> ring
    _ ≤ ∑' k : Fin d → ℤ, (L ^ d)⁻¹ * resolvent k := by
      refine Summable.sum_le_tsum _ (fun k hk => ?_) hscale
      exact mul_nonneg (inv_nonneg.mpr hLpow.le) (div_nonneg (by
        unfold optimalRegularityFourierWeight
        positivity) (by positivity))
    _ = (L ^ d)⁻¹ * ∑' k : Fin d → ℤ, resolvent k := by
      rw [tsum_mul_left]
    _ = _ := by rfl

theorem actualSymmetricNyquistGaussianMeasure_norm_sq_eq_coordinate_sum
    (d N : ℕ) [NeZero N] (L mass s : ℝ) (hL : 0 < L) (hmass : 0 < mass) :
    (∫ x : OptimalRegularityFourierCompletion d, ‖x‖ ^ 2 ∂
      actualSymmetricNyquistGaussianMeasure d N L mass s hL hmass) =
      (symmetricNyquistModes d N).sum (fun k =>
        ∫ x : OptimalRegularityFourierCompletion d, ‖x k‖ ^ 2 ∂
          actualSymmetricNyquistGaussianMeasure d N L mass s hL hmass) := by
  rw [← integral_finsetSum _ (fun k _ =>
    actualSymmetricNyquistGaussianMeasure_coordinate_sq_integrable d N L mass s hL hmass k)]
  let T := numberedLatticeCovarianceGJ d N (L / (N : ℝ)) mass
    (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hmass
  have hmap : Measurable (fun z =>
      actualSymmetricNyquistCarrierLift d N s (covarianceConfiguration T z)) :=
    (measurable_actualSymmetricNyquistCarrierLift d N s).comp
      (covarianceConfiguration_measurable T)
  have hnorm : Continuous (fun x : OptimalRegularityFourierCompletion d => ‖x‖ ^ 2) :=
    continuous_id.norm.pow 2
  have hsum : Continuous (fun x : OptimalRegularityFourierCompletion d =>
      ∑ k ∈ symmetricNyquistModes d N, ‖x k‖ ^ 2) := by
    apply continuous_finsetSum
    intro k _
    exact ((lp.evalCLM ℂ (fun _ : (Fin d → ℤ) => ℂ) 2 k).continuous.norm).pow 2
  unfold actualSymmetricNyquistGaussianMeasure
  rw [integral_map hmap.aemeasurable hnorm.aestronglyMeasurable,
    integral_map hmap.aemeasurable hsum.aestronglyMeasurable]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z =>
    actualSymmetricNyquistCarrierLift_norm_sq_eq_modes_sum d N s
      (covarianceConfiguration T z))

theorem actualSymmetricNyquistGaussianMeasure_norm_sq_le
    (d N : ℕ) [NeZero N] (L mass s : ℝ) (hd : 0 < d)
    (hL : 0 < L) (hmass : 0 < mass) (hs : (d : ℝ) / 2 - 1 < s) :
    (∫ x : OptimalRegularityFourierCompletion d, ‖x‖ ^ 2 ∂
      actualSymmetricNyquistGaussianMeasure d N L mass s hL hmass) ≤
      (L ^ d)⁻¹ * ∑' k : Fin d → ℤ,
        optimalRegularityFourierWeight d s k /
          (mass ^ 2 + 16 / L ^ 2 * ∑ i : Fin d, (k i : ℝ) ^ 2) := by
  rw [actualSymmetricNyquistGaussianMeasure_norm_sq_eq_coordinate_sum]
  exact actualSymmetricNyquistGaussianMeasure_total_coordinate_second_moment_le
    d N L mass s hd hL hmass hs

open scoped Topology in
open Filter in
theorem actualSymmetricNyquistGaussianMeasure_uniform_fourier_tail
    (d : ℕ) (L mass s : ℝ) (hd : 0 < d)
    (hL : 0 < L) (hmass : 0 < mass) (hs : (d : ℝ) / 2 - 1 < s)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Finset (Fin d → ℤ), ∀ (N : ℕ) [NeZero N],
      (∫ x : OptimalRegularityFourierCompletion d,
        ∑' k : {k : Fin d → ℤ // k ∉ K}, ‖x k.val‖ ^ 2 ∂
          actualSymmetricNyquistGaussianMeasure d N L mass s hL hmass) < ε := by
  classical
  let w : (Fin d → ℤ) → ℝ := fun k =>
    optimalRegularityFourierWeight d s k /
      (mass ^ 2 + 16 / L ^ 2 * ∑ i : Fin d, (k i : ℝ) ^ 2)
  let C := (L ^ d)⁻¹
  have hw : Summable w :=
    optimalRegularity_resolvent_weight_summable d hd s mass (16 / L ^ 2)
      hmass (by positivity) hs
  have hw0 (k) : 0 ≤ C * w k := by
    unfold C w optimalRegularityFourierWeight
    positivity
  have hlim : Tendsto (fun K : Finset (Fin d → ℤ) =>
      C * ∑' k : {k : Fin d → ℤ // k ∉ K}, w k.val) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_tsum_compl_atTop_zero w).const_mul C
  obtain ⟨K, hK⟩ := ((tendsto_order.1 hlim).2 ε hε).exists
  refine ⟨K, ?_⟩
  intro N hN
  let μ := actualSymmetricNyquistGaussianMeasure d N L mass s hL hmass
  let f : {k : Fin d → ℤ // k ∉ K} → OptimalRegularityFourierCompletion d → ℝ :=
    fun k x => ‖x k.val‖ ^ 2
  have hi (k) : Integrable (f k) μ :=
    actualSymmetricNyquistGaussianMeasure_coordinate_sq_integrable d N L mass s hL hmass k.val
  have hn (k) : 0 ≤ ∫ x, f k x ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  have hb (k : {k : Fin d → ℤ // k ∉ K}) : (∫ x, f k x ∂μ) ≤ C * w k.val := by
    by_cases hk : k.val ∈ symmetricNyquistModes d N
    · have h := actualSymmetricNyquistGaussianMeasure_coordinate_second_moment_le_summable_majorant
        d N L mass s hL hmass k.val hk
      simpa only [f, μ, C, w, div_eq_mul_inv, mul_inv_rev, mul_assoc,
        mul_left_comm, mul_comm] using h
    · have hz : (∫ x, f k x ∂μ) = 0 := by
        change (∫ x : OptimalRegularityFourierCompletion d, ‖x k.val‖ ^ 2 ∂μ) = 0
        rw [actualSymmetricNyquistGaussianMeasure_coordinate_second_moment]
        simp [Function.comp_def,
          actualSymmetricNyquistCarrierLift_coordinate_eq_zero_outside d N s _ k.val hk]
      rw [hz]
      exact hw0 k.val
  have hsum : Summable (fun k : {k : Fin d → ℤ // k ∉ K} => C * w k.val) :=
    (hw.subtype _).mul_left C
  have ht := hsum.of_nonneg_of_le hn hb
  have heq := integral_tsum_of_summable_integral_norm hi (by
    apply ht.congr
    intro k
    congr 1
    funext x
    exact (Real.norm_of_nonneg (sq_nonneg ‖x k.val‖)).symm)
  change (∫ x, ∑' k, f k x ∂μ) < ε
  rw [← heq]
  apply lt_of_le_of_lt (ht.tsum_le_tsum hb hsum)
  rw [tsum_mul_left]
  exact hK

theorem actualSymmetricNyquistGaussianMeasure_norm_sq_integrable
    (d N : ℕ) [NeZero N] (L mass s : ℝ) (hL : 0 < L) (hmass : 0 < mass) :
    Integrable (fun x : OptimalRegularityFourierCompletion d => ‖x‖ ^ 2)
      (actualSymmetricNyquistGaussianMeasure d N L mass s hL hmass) := by
  have hsum : Integrable (∑ k ∈ symmetricNyquistModes d N,
      fun x : OptimalRegularityFourierCompletion d => ‖x k‖ ^ 2)
      (actualSymmetricNyquistGaussianMeasure d N L mass s hL hmass) :=
    integrable_finsetSum' _ (fun k _ =>
      actualSymmetricNyquistGaussianMeasure_coordinate_sq_integrable d N L mass s hL hmass k)
  apply hsum.congr
  let T := numberedLatticeCovarianceGJ d N (L / (N : ℝ)) mass
    (div_pos hL (Nat.cast_pos.mpr (NeZero.pos N))) hmass
  have hm : Measurable (fun z => actualSymmetricNyquistCarrierLift d N s
      (covarianceConfiguration T z)) :=
    (measurable_actualSymmetricNyquistCarrierLift d N s).comp
      (covarianceConfiguration_measurable T)
  unfold actualSymmetricNyquistGaussianMeasure
  apply (ae_map_iff hm.aemeasurable ?_).2
  swap
  · apply measurableSet_eq_fun _ (continuous_norm.pow 2).measurable
    have he : (∑ k ∈ symmetricNyquistModes d N,
        fun x : OptimalRegularityFourierCompletion d => ‖x k‖ ^ 2) =
        fun x => ∑ k ∈ symmetricNyquistModes d N, ‖x k‖ ^ 2 := by
      funext x
      simp only [Finset.sum_apply]
    rw [he]
    apply Continuous.measurable
    apply continuous_finsetSum
    intro k _
    exact ((lp.evalCLM ℂ (fun _ : (Fin d → ℤ) => ℂ) 2 k).continuous.norm).pow 2
  filter_upwards [] with z
  simpa only [Finset.sum_apply] using
    (actualSymmetricNyquistCarrierLift_norm_sq_eq_modes_sum d N s
      (covarianceConfiguration T z)).symm

theorem actualSymmetricNyquistGaussianMeasure_compact_containment
    (d : ℕ) (L mass s : ℝ) (hd : 0 < d)
    (hL : 0 < L) (hmass : 0 < mass) (hs : (d : ℝ) / 2 - 1 < s)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ A : Set (OptimalRegularityFourierCompletion d), IsCompact A ∧
      ∀ (N : ℕ) [NeZero N],
        actualSymmetricNyquistGaussianMeasure d N L mass s hL hmass Aᶜ ≤ ENNReal.ofReal ε := by
  classical
  letI p : Pphi2Clean.ArbitraryDim.Parameters := ⟨d, hd, (d : ℝ) + 1,
    by linarith [Nat.cast_nonneg (α := ℝ) d], 1, by norm_num⟩
  let X := OptimalRegularityFourierCompletion d
  let P (K : Finset (Fin d → ℤ)) (x : X) : X :=
    Pphi2Clean.ArbitraryDimGaussian.targetTruncation K x
  have hP K : Continuous (P K) :=
    Pphi2Clean.ArbitraryDimGaussian.continuous_targetTruncation K
  have htail K (x : X) : ‖x - P K x‖ ^ 2 =
      ∑' k : {k : Fin d → ℤ // k ∉ K}, ‖x k.val‖ ^ 2 := by
    have h := Pphi2Clean.ArbitraryDimGaussian.targetTruncation_tail_norm_sq K x
    change ‖x - P K x‖ ^ 2 = _ at h
    rw [h]
    calc
      _ = ∑' k : Fin d → ℤ, ((↑K : Set (Fin d → ℤ))ᶜ).indicator
          (fun j => ‖x j‖ ^ 2) k := by
        apply tsum_congr
        intro k
        by_cases hk : k ∈ K <;> simp [Set.indicator, hk]
      _ = _ := (tsum_subtype _ _).symm
  have hle K (x : X) : ‖x - P K x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have h := lp.norm_compl_sum_single (by norm_num : 0 < (2 : ENNReal).toReal) x K
    have hh : ‖x - P K x‖ ^ 2 = ‖x‖ ^ 2 - ∑ k ∈ K, ‖x k‖ ^ 2 := by
      change ‖x - ∑ k ∈ K, lp.single 2 k (x k)‖ ^ 2 = _
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h
    rw [hh]
    exact sub_le_self _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  let C := (L ^ d)⁻¹ * ∑' k : Fin d → ℤ,
    optimalRegularityFourierWeight d s k /
      (mass ^ 2 + 16 / L ^ 2 * ∑ i : Fin d, (k i : ℝ) ^ 2)
  have hC : 0 ≤ C := by
    apply mul_nonneg (by positivity)
    apply tsum_nonneg
    intro k
    unfold optimalRegularityFourierWeight
    positivity
  let δ (n : ℕ) := ε / 2 / 2 ^ n
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  let r (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hk (n : ℕ) := actualSymmetricNyquistGaussianMeasure_uniform_fourier_tail
    d L mass s hd hL hmass hs (mul_pos (hδ (n + 1)) (sq_pos_of_pos (hr n)))
  choose K hK using hk
  let R : ℕ → ℝ := fun n => match n with
    | 0 => Real.sqrt (C / δ 0 + 1)
    | n + 1 => r n
  have hR (n : ℕ) : 0 < R n := by
    cases n with
    | zero => exact Real.sqrt_pos.2 (by have := hδ 0; positivity)
    | succ n => exact hr n
  let f : ℕ → X → ℝ := fun n x => match n with
    | 0 => ‖x‖
    | n + 1 => ‖x - P (K n) x‖
  have hf (n : ℕ) : Continuous (f n) := by
    cases n with
    | zero => exact continuous_norm
    | succ n => exact (continuous_id.sub (hP (K n))).norm
  let A := observableBox f R
  have hclosed : IsClosed A := by
    have he : A = ⋂ n, {x | |f n x| ≤ R n} := by
      ext x
      simp [A, observableBox]
    rw [he]
    exact isClosed_iInter (fun n => isClosed_le (hf n).abs continuous_const)
  have hcompact : IsCompact A := by
    apply Pphi2Clean.ArbitraryDimGaussian.target_isCompact_of_uniform_truncation
      A hclosed (R 0) (hR 0).le
    · intro x hx
      simpa only [f, abs_of_nonneg (norm_nonneg x)] using hx 0
    · intro η hη
      obtain ⟨n : ℕ, hn⟩ := exists_nat_gt (1 / η)
      refine ⟨K n, fun x hx => ?_⟩
      have hx' := hx (n + 1)
      change |‖x - P (K n) x‖| ≤ r n at hx'
      rw [abs_of_nonneg (norm_nonneg _)] at hx'
      apply hx'.trans_lt
      apply (div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 1)).2
      have h := (div_lt_iff₀ hη).1 hn
      nlinarith
  let μ (i : ℕ) := actualSymmetricNyquistGaussianMeasure d (i + 1) L mass s hL hmass
  have hi (n i : ℕ) : Integrable (fun x => f n x ^ 2) (μ i) := by
    have h := actualSymmetricNyquistGaussianMeasure_norm_sq_integrable d (i + 1) L mass s hL hmass
    cases n with
    | zero => exact h
    | succ n =>
      refine h.mono (f := fun x : X => ‖x - P (K n) x‖ ^ 2)
        ((hf (n + 1)).pow 2).aestronglyMeasurable ?_
      filter_upwards [] with x
      simpa only [f, Real.norm_of_nonneg (sq_nonneg _)] using hle (K n) x
  have hb (n i : ℕ) : (∫ x, f n x ^ 2 ∂μ i) ≤ δ n * R n ^ 2 := by
    cases n with
    | zero =>
      change (∫ x : X, ‖x‖ ^ 2 ∂μ i) ≤ δ 0 * Real.sqrt (C / δ 0 + 1) ^ 2
      rw [Real.sq_sqrt (by have := hδ 0; positivity)]
      have he : δ 0 * (C / δ 0) = C := by field_simp [(hδ 0).ne']
      exact (actualSymmetricNyquistGaussianMeasure_norm_sq_le d (i + 1) L mass s hd hL hmass hs).trans
        (by nlinarith [hδ 0])
    | succ n =>
      change (∫ x : X, ‖x - P (K n) x‖ ^ 2 ∂μ i) ≤ δ (n + 1) * r n ^ 2
      simp_rw [htail]
      exact (hK n (i + 1)).le
  refine ⟨A, hcompact, ?_⟩
  intro N hN
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  change μ i Aᶜ ≤ _
  calc
    μ i Aᶜ ≤ ∑' n, ENNReal.ofReal ((δ n * R n ^ 2) / R n ^ 2) :=
      observableBox_compl_le μ f R (fun n => δ n * R n ^ 2) hR hi hb i
    _ = ∑' n, ENNReal.ofReal (δ n) := by
      apply tsum_congr
      intro n
      rw [mul_div_cancel_right₀ _ (sq_pos_of_pos (hR n)).ne']
    _ = ENNReal.ofReal (∑' n, δ n) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun n => (hδ n).le) (summable_geometric_two' ε)).symm
    _ = ENNReal.ofReal ε := by rw [tsum_geometric_two' ε]

private theorem integerLatticeMode_eq_of_small_difference (d N : ℕ)
    {q k : Fin d → ℤ} (hsmall : ∀ i, (k i - q i).natAbs < N)
    (h : integerLatticeMode d N q = integerLatticeMode d N k) : q = k := by
  funext i
  have hcast : ((q i : ℤ) : ZMod N) = ((k i : ℤ) : ZMod N) := congrFun h i
  have hdiv := (ZMod.intCast_eq_intCast_iff_dvd_sub (q i) (k i) N).1 hcast
  by_contra hne
  exact (not_le_of_gt (hsmall i))
    (Int.natAbs_le_of_dvd_ne_zero hdiv (sub_ne_zero.mpr (Ne.symm hne)))

/-- Strict interior frequencies have no other signed representative. -/
theorem symmetricNyquistModes_mem_and_share_eq_one (d N : ℕ) (k : Fin d → ℤ)
    (h : ∀ i, 2 * (k i).natAbs < N) :
    k ∈ symmetricNyquistModes d N ∧ symmetricNyquistFiberShare d N k = 1 := by
  classical
  have hk : k ∈ symmetricNyquistModes d N := by
    let q (i : Fin d) : Fin (2 * (N / 2) + 1) := by
      have hi := h i
      exact ⟨(k i + ((N / 2 : ℕ) : ℤ)).toNat, by omega⟩
    apply Finset.mem_image.mpr
    refine ⟨q, Finset.mem_univ _, ?_⟩
    funext i
    have hi := h i
    dsimp [symmetricNyquistCoordinate, q]
    omega
  refine ⟨hk, ?_⟩
  have hf : symmetricNyquistResidueFiber d N k = {k} := by
    ext q
    simp only [symmetricNyquistResidueFiber, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hb, he⟩
      apply integerLatticeMode_eq_of_small_difference d N _ he
      intro i
      have hi := h i
      have hbi := symmetricNyquistModes_subset_band d N q hb i
      omega
    · rintro rfl
      exact ⟨hk, rfl⟩
  simp [symmetricNyquistFiberShare, hf]

open Filter in
theorem integerLatticeMode_eventually_eq_iff (d : ℕ) (q k : Fin d → ℤ) :
    ∀ᶠ n : ℕ in atTop,
      integerLatticeMode d (n + 1) q = integerLatticeMode d (n + 1) k ↔ q = k := by
  classical
  filter_upwards [eventually_ge_atTop (Finset.univ.sup fun i : Fin d => (k i - q i).natAbs)] with n hn
  refine ⟨integerLatticeMode_eq_of_small_difference d (n + 1) ?_, fun e => congrArg _ e⟩
  intro i
  exact Nat.lt_succ_of_le ((Finset.le_sup (f := fun j : Fin d => (k j - q j).natAbs)
    (Finset.mem_univ i)).trans hn)

open scoped Topology in
open Filter in
theorem actualSymmetricNyquistGaussianMeasure_coordinate_second_moment_tendsto
    (d : ℕ) (L mass s : ℝ) (hL : 0 < L) (hmass : 0 < mass) (k : Fin d → ℤ) :
    Tendsto (fun n : ℕ => ∫ x : OptimalRegularityFourierCompletion d, ‖x k‖ ^ 2 ∂
      actualSymmetricNyquistGaussianMeasure d (n + 1) L mass s hL hmass) atTop
      (𝓝 (optimalRegularityFourierWeight d s k / (L ^ d * torusMassSymbol d L mass k))) := by
  classical
  have hinv := (Complex.continuous_re.tendsto _).comp
    (fixedVolumeMassSymbol_integerLatticeMode_inv_tendsto d L mass hmass k)
  have hr : Tendsto (fun n : ℕ =>
      (fixedVolumeMassSymbolReal d (n + 1) L mass (integerLatticeMode d (n + 1) k))⁻¹)
      atTop (𝓝 (torusMassSymbol d L mass k)⁻¹) := by
    simpa only [Function.comp_def, fixedVolumeMassSymbol_eq_real,
      ← Complex.ofReal_inv, Complex.ofReal_re] using hinv
  have ht := hr.const_mul (optimalRegularityFourierWeight d s k / L ^ d)
  have he (a b c : ℝ) : a / b * c⁻¹ = a / (b * c) := by
    simp only [div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_left_comm, mul_comm]
  simp only [he] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (Finset.univ.sup fun i : Fin d => 2 * (k i).natAbs)] with n hn
  obtain ⟨hk, hshare⟩ := symmetricNyquistModes_mem_and_share_eq_one d (n + 1) k fun i =>
    Nat.lt_succ_of_le ((Finset.le_sup (f := fun j : Fin d => 2 * (k j).natAbs)
      (Finset.mem_univ i)).trans hn)
  rw [actualSymmetricNyquistGaussianMeasure_coordinate_second_moment_eq_normalized_resolvent
    d (n + 1) L mass s hL hmass k hk, hshare, one_pow, mul_one]

private def optimalRegularityAuxiliaryParameters (d : ℕ) (hd : 0 < d) :
    Pphi2Clean.ArbitraryDim.Parameters :=
  ⟨d, hd, (d : ℝ) + 1, by linarith [Nat.cast_nonneg (α := ℝ) d], 1, by norm_num⟩

set_option backward.isDefEq.respectTransparency false in
open Pphi2Clean.ArbitraryDimGaussian in
theorem actualSymmetricNyquistCarrierLift_interior_eq_raw
    (d N : ℕ) [NeZero N] (hd : 0 < d) (L s : ℝ) (hL : 0 < L)
    (ξ : FiniteLatticeConfiguration (Fintype.card (FinLatticeSites d N)))
    (k : Fin d → ℤ) (h : ∀ i, 2 * (k i).natAbs < N) :
    letI := optimalRegularityAuxiliaryParameters d hd
    actualSymmetricNyquistCarrierLift d N s ξ k =
      ((Real.sqrt (optimalRegularityFourierWeight d s k) : ℂ) / (L : ℂ) ^ d) *
        actualRawAtomicLift N (L / (N : ℝ)) L hL ξ (-k) := by
  letI := optimalRegularityAuxiliaryParameters d hd
  obtain ⟨hk, hs⟩ := symmetricNyquistModes_mem_and_share_eq_one d N k h
  rw [actualSymmetricNyquistCarrierLift_apply_in_band d N s ξ k hk, hs,
    Complex.ofReal_one, mul_one,
    @actualRawAtomicLift_eq_rawAtomicFourierLift (optimalRegularityAuxiliaryParameters d hd)
      N _ (L / (N : ℝ)) L hL ξ (-k)]
  have hPhase (x : FinLatticeSites d N) :
      Pphi2Clean.ArbitraryDimRawLift.siteCoefficient N (L / (N : ℝ)) L x (-k) =
        ((L / (N : ℝ) : ℝ) : ℂ) ^ d *
          periodicFourierCharacter d N (-integerLatticeMode d N k) x := by
    rw [← integerLatticeMode_neg, ← continuousFourierCharacter_at_latticeSite d N L hL.ne']
    rfl
  unfold Pphi2Clean.ArbitraryDimRawLift.rawAtomicFourierLift finiteFourierCoefficient
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [hPhase]
  change _ = _ * ((ξ (Pi.single ((Fintype.equivFin (FinLatticeSites d N)) x)
    (1 : ℝ)) : ℂ) * _)
  push_cast
  have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [div_pow, inv_pow]
  field_simp

def actualSymmetricNyquistProbabilityMeasure (d n : ℕ) (L mass s : ℝ)
    (hL : 0 < L) (hmass : 0 < mass) : ProbabilityMeasure (OptimalRegularityFourierCompletion d) :=
  ⟨actualSymmetricNyquistGaussianMeasure d (n + 1) L mass s hL hmass,
    actualSymmetricNyquistGaussianMeasure_probability d (n + 1) L mass s hL hmass⟩

def optimalRegularityFiniteCoordinates {d : ℕ} (K : Finset (Fin d → ℤ))
    (x : OptimalRegularityFourierCompletion d) : K → ℂ := fun k => x k.val

theorem continuous_optimalRegularityFiniteCoordinates {d : ℕ} (K : Finset (Fin d → ℤ)) :
    Continuous (optimalRegularityFiniteCoordinates K) :=
  continuous_pi fun k => (lp.evalCLM ℂ (fun _ : (Fin d → ℤ) => ℂ) 2 k.val).continuous

open Pphi2Clean.ArbitraryDimGaussian in
private def optimalRegularityReadRaw {d : ℕ} (hd : 0 < d) (K : Finset (Fin d → ℤ))
    (L s : ℝ) (x : OptimalRegularityFourierCompletion d) : K → ℂ :=
  letI := optimalRegularityAuxiliaryParameters d hd
  fun k => ((Real.sqrt (optimalRegularityFourierWeight d s k.val) : ℂ) / (L : ℂ) ^ d) *
    (x (-k.val) / (Real.sqrt (targetWeight (-k.val)) : ℂ))

private theorem continuous_optimalRegularityReadRaw {d : ℕ} (hd : 0 < d)
    (K : Finset (Fin d → ℤ)) (L s : ℝ) : Continuous (optimalRegularityReadRaw hd K L s) := by
  apply continuous_pi
  intro k
  exact continuous_const.mul
    ((lp.evalCLM ℂ (fun _ : (Fin d → ℤ) => ℂ) 2 (-k.val)).continuous.div_const _)

open Pphi2Clean.ArbitraryDimGaussian in
def optimalRegularityFiniteGaussianLimit {d : ℕ} (hd : 0 < d) (K : Finset (Fin d → ℤ))
    (L mass s : ℝ) (hL : 0 < L) (hmass : 0 < mass) : ProbabilityMeasure (K → ℂ) :=
  letI := optimalRegularityAuxiliaryParameters d hd
  (actualTargetGaussianLimit L mass hL hmass).map (optimalRegularityReadRaw hd K L s)

set_option backward.isDefEq.respectTransparency false in
open Pphi2Clean.ArbitraryDimGaussian Filter in
open scoped Topology in
theorem actualSymmetricNyquistProbabilityMeasure_finite_marginal_tendsto
    {d : ℕ} (hd : 0 < d) (K : Finset (Fin d → ℤ))
    (L mass s : ℝ) (hL : 0 < L) (hmass : 0 < mass) :
    Tendsto (fun n => (actualSymmetricNyquistProbabilityMeasure d n L mass s hL hmass).map
      (optimalRegularityFiniteCoordinates K)) atTop
      (𝓝 (optimalRegularityFiniteGaussianLimit hd K L mass s hL hmass)) := by
  classical
  letI := optimalRegularityAuxiliaryParameters d hd
  have h := (ProbabilityMeasure.continuous_map
    (continuous_optimalRegularityReadRaw hd K L s)).continuousAt.tendsto.comp
    (actualTarget_fixedVolume_weak_tendsto_gaussianLimit L mass hL hmass)
  apply h.congr'
  let bound (k : Fin d → ℤ) := Finset.univ.sup (fun i : Fin d => 2 * (k i).natAbs)
  filter_upwards [eventually_ge_atTop (K.sup bound)] with n hn
  apply Subtype.ext
  let N := n + 1
  let a := L / (N : ℝ)
  have ha : 0 < a := div_pos hL (Nat.cast_pos.mpr (Nat.succ_pos n))
  let T := numberedLatticeCovarianceGJ d N a mass ha hmass
  have hraw := measurable_actualTargetLift N a L ha hL
  have hny := measurable_actualSymmetricNyquistCarrierLift d N s
  have hc := continuous_optimalRegularityFiniteCoordinates K
  have hr := continuous_optimalRegularityReadRaw hd K L s
  change Measure.map (optimalRegularityReadRaw hd K L s)
      (Measure.map (actualTargetLift N a L ha hL) (finiteCovarianceGaussianMeasure T)) =
    Measure.map (optimalRegularityFiniteCoordinates K)
      (actualSymmetricNyquistGaussianMeasure d N L mass s hL hmass)
  have he : actualSymmetricNyquistGaussianMeasure d N L mass s hL hmass =
      Measure.map (actualSymmetricNyquistCarrierLift d N s) (finiteCovarianceGaussianMeasure T) := by
    unfold finiteCovarianceGaussianMeasure actualSymmetricNyquistGaussianMeasure
    rw [Measure.map_map hny (covarianceConfiguration_measurable T)]
    rfl
  rw [he, Measure.map_map hr.measurable hraw, Measure.map_map hc.measurable hny]
  congr 1
  funext ξ k
  change _ = actualSymmetricNyquistCarrierLift d N s ξ k.val
  rw [actualSymmetricNyquistCarrierLift_interior_eq_raw d N hd L s hL ξ k.val]
  · simp only [Function.comp_apply, optimalRegularityReadRaw,
      @actualTargetLift_apply (optimalRegularityAuxiliaryParameters d hd) N _ a L ha hL ξ (-k.val)]
    rw [mul_comm (Real.sqrt (targetWeight (-k.val)) : ℂ), mul_div_cancel_right₀]
    apply Complex.ofReal_ne_zero.mpr
    apply ne_of_gt
    apply Real.sqrt_pos.2
    unfold targetWeight
    positivity
  · intro i
    exact Nat.lt_succ_of_le ((Finset.le_sup (f := fun j : Fin d => 2 * (k.val j).natAbs)
      (Finset.mem_univ i)).trans ((Finset.le_sup (f := bound) k.property).trans hn))

set_option backward.isDefEq.respectTransparency false in
open Pphi2Clean.ArbitraryDimGaussian Filter in
open scoped Topology in
theorem optimalRegularityLift_weak_limit_existsUnique
    {d : ℕ} (hd : 0 < d) (L mass s : ℝ) (hL : 0 < L) (hmass : 0 < mass)
    (hs : (d : ℝ) / 2 - 1 < s) :
    ∃! ν : ProbabilityMeasure (OptimalRegularityFourierCompletion d),
      Tendsto (fun n => actualSymmetricNyquistProbabilityMeasure d n L mass s hL hmass)
          atTop (𝓝 ν) ∧
        ∀ K : Finset (Fin d → ℤ), ν.map (optimalRegularityFiniteCoordinates K) =
          optimalRegularityFiniteGaussianLimit hd K L mass s hL hmass := by
  letI := optimalRegularityAuxiliaryParameters d hd
  let μ := fun n => actualSymmetricNyquistProbabilityMeasure d n L mass s hL hmass
  letI : TopologicalSpace.SeparableSpace (OptimalRegularityFourierCompletion d) :=
    @targetCompletion_separableSpace (optimalRegularityAuxiliaryParameters d hd)
  have ht : IsTightMeasureSet (Set.range (fun n =>
      (μ n : Measure (OptimalRegularityFourierCompletion d)))) := by
    apply (isTightMeasureSet_iff_exists_isCompact_measure_compl_le).2
    intro ε hε
    by_cases htop : ε = ⊤
    · exact ⟨∅, isCompact_empty, fun _ _ => htop ▸ le_top⟩
    obtain ⟨A, hA, hb⟩ := actualSymmetricNyquistGaussianMeasure_compact_containment
      d L mass s hd hL hmass hs ε.toReal (ENNReal.toReal_pos hε.ne' htop)
    refine ⟨A, hA, ?_⟩
    rintro _ ⟨n, rfl⟩
    rw [← ENNReal.ofReal_toReal htop]
    exact hb (n + 1)
  have hc : IsCompact (closure (Set.range μ)) := by
    apply isCompact_closure_of_isTightMeasureSet
    convert ht using 1
    ext x
    simp [eq_comm]
  have hsub (ns : ℕ → ℕ) : ∃ (ms : ℕ → ℕ) (ν : ProbabilityMeasure
      (OptimalRegularityFourierCompletion d)), StrictMono ms ∧
      Tendsto (fun j => μ (ns (ms j))) atTop (𝓝 ν) := by
    obtain ⟨ν, _, ms, hm, hl⟩ := hc.tendsto_subseq
      (fun n => subset_closure (Set.mem_range_self (ns n)))
    exact ⟨ms, ν, hm, hl⟩
  have hidentify (ns : ℕ → ℕ) (hns : Tendsto ns atTop atTop) (ν : ProbabilityMeasure _)
      (hν : Tendsto (fun n => μ (ns n)) atTop (𝓝 ν)) (K : Finset (Fin d → ℤ)) :
      ν.map (optimalRegularityFiniteCoordinates K) =
        optimalRegularityFiniteGaussianLimit hd K L mass s hL hmass :=
    tendsto_nhds_unique
      ((ProbabilityMeasure.continuous_map (continuous_optimalRegularityFiniteCoordinates K)).continuousAt.tendsto.comp hν)
      ((actualSymmetricNyquistProbabilityMeasure_finite_marginal_tendsto hd K L mass s hL hmass).comp hns)
  obtain ⟨ms, ν, hm, hl⟩ := hsub id
  have hν := hidentify ms hm.tendsto_atTop ν hl
  refine ⟨ν, ⟨?_, hν⟩, ?_⟩
  · apply Filter.tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨ts, ρ, hts, hρ⟩ := hsub ns
    have hρm := hidentify (ns ∘ ts) (hns.comp hts.tendsto_atTop) ρ hρ
    have he : ρ = ν := by
      apply target_probabilityMeasure_ext_of_finite_marginals
      intro K
      exact (hρm K).trans (hν K).symm
    exact ⟨ts, he ▸ hρ⟩
  · intro ρ hρ
    apply target_probabilityMeasure_ext_of_finite_marginals
    intro K
    exact (hρ.2 K).trans (hν K).symm

set_option backward.isDefEq.respectTransparency false in
open Pphi2Clean.ArbitraryDimGaussian in
theorem optimalRegularityFiniteGaussianLimit_eq_resolvent
    {d : ℕ} (hd : 0 < d) (K : Finset (Fin d → ℤ))
    (L mass s : ℝ) (hL : 0 < L) (hmass : 0 < mass) :
    letI := optimalRegularityAuxiliaryParameters d hd
    let J := K.image Neg.neg
    let j (k : K) : J := ⟨-k.val, Finset.mem_image.mpr ⟨k.val, k.property, rfl⟩⟩
    optimalRegularityFiniteGaussianLimit hd K L mass s hL hmass =
      (periodicResolventTargetProbabilityMeasure d (Fintype.card (J × Bool)) L mass hmass
        (targetRealFourierFamily J L hL)).map (fun z k =>
          ((Real.sqrt (optimalRegularityFourierWeight d s k.val) : ℂ) / (L : ℂ) ^ d) *
            ((z (targetFourierEnumeration J (j k, false)) : ℂ) +
              (z (targetFourierEnumeration J (j k, true)) : ℂ) * Complex.I)) := by
  classical
  letI := optimalRegularityAuxiliaryParameters d hd
  let J := K.image Neg.neg
  let j (k : K) : J := ⟨-k.val, Finset.mem_image.mpr ⟨k.val, k.property, rfl⟩⟩
  let R (x : J → ℂ) : K → ℂ := fun k =>
    ((Real.sqrt (optimalRegularityFourierWeight d s k.val) : ℂ) / (L : ℂ) ^ d) *
      (x (j k) / (Real.sqrt (targetWeight (-k.val)) : ℂ))
  have hR : Continuous R := continuous_pi fun k =>
    continuous_const.mul ((continuous_apply (j k)).div_const _)
  have hfactor : optimalRegularityReadRaw hd K L s = R ∘ targetFiniteCoordinates J := rfl
  let ν := actualTargetGaussianLimit L mass hL hmass
  have hm := actualTargetGaussianLimit_finite_marginal J L mass hL hmass
  apply Subtype.ext
  change Measure.map (optimalRegularityReadRaw hd K L s)
    (ν : Measure TargetCompletion) = _
  rw [hfactor, ← Measure.map_map hR.measurable (continuous_targetFiniteCoordinates J).measurable]
  change Measure.map R ((ν.map (targetFiniteCoordinates J) : ProbabilityMeasure (J → ℂ)) : Measure _) = _
  rw [hm]
  change Measure.map R (Measure.map (targetReconstructFinite J)
    (periodicResolventTargetProbabilityMeasure d (Fintype.card (J × Bool)) L mass hmass
      (targetRealFourierFamily J L hL)).val) = _
  rw [Measure.map_map hR.measurable (continuous_targetReconstructFinite J).measurable]
  congr 1
  funext z k
  have hweight : (Real.sqrt (targetWeight (-k.val)) : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    apply ne_of_gt
    apply Real.sqrt_pos.2
    unfold targetWeight
    positivity
  simp only [Function.comp_apply, R, targetReconstructFinite, j]
  rw [mul_comm (Real.sqrt (targetWeight (-k.val)) : ℂ), mul_div_cancel_right₀ _ hweight]

#print axioms optimalRegularityFiniteGaussianLimit_eq_resolvent
#print axioms optimalRegularityLift_weak_limit_existsUnique
#print axioms actualSymmetricNyquistProbabilityMeasure_finite_marginal_tendsto
#print axioms actualSymmetricNyquistCarrierLift_interior_eq_raw
#print axioms symmetricNyquistModes_mem_and_share_eq_one
#print axioms integerLatticeMode_eventually_eq_iff
#print axioms actualSymmetricNyquistGaussianMeasure_coordinate_second_moment_tendsto
#print axioms actualSymmetricNyquistGaussianMeasure_norm_sq_integrable
#print axioms actualSymmetricNyquistGaussianMeasure_compact_containment
#print axioms actualSymmetricNyquistGaussianMeasure_uniform_fourier_tail
#print axioms actualSymmetricNyquistGaussianMeasure_coordinate_sq_integrable
#print axioms actualSymmetricNyquistGaussianMeasure_norm_sq_eq_coordinate_sum
#print axioms actualSymmetricNyquistGaussianMeasure_norm_sq_le
#print axioms actualSymmetricNyquistCarrierLift_apply
#print axioms optimalRegularityFourierCompletion_norm_sq_eq_modes_sum
#print axioms actualSymmetricNyquistCarrierLift_coordinate_eq_zero_outside
#print axioms actualSymmetricNyquistCarrierLift_norm_sq_eq_modes_sum
#print axioms actualSymmetricNyquistGaussianMeasure_coordinate_second_moment
#print axioms actualSymmetricNyquistGaussianMeasure_coordinate_second_moment_eq_raw
#print axioms actualSymmetricNyquistGaussianMeasure_coordinate_second_moment_eq_resolvent
#print axioms symmetricNyquistCarrier_normalization_cancel
#print axioms actualSymmetricNyquistGaussianMeasure_coordinate_second_moment_eq_normalized_resolvent
#print axioms actualSymmetricNyquistGaussianMeasure_coordinate_second_moment_le_resolvent
#print axioms symmetricNyquistFiberShare_sq_le_one
#print axioms actualSymmetricNyquistGaussianMeasure_coordinate_second_moment_le_summable_majorant
#print axioms actualSymmetricNyquistGaussianMeasure_total_coordinate_second_moment_le

theorem symmetricNyquistLatticeFieldLift_at_latticeSite (d N : ℕ)
    [NeZero N] (L : ℝ) (hL : L ≠ 0)
    (f : FinLatticeSites d N → ℂ) (x : FinLatticeSites d N) :
    symmetricNyquistLatticeFieldLift d N L f
        (latticePhysicalPoint d N (L / (N : ℝ)) x) =
      (symmetricNyquistModes d N).sum (fun k =>
        symmetricNyquistSplitCoefficients d N
          (symmetricNyquistLatticeCoefficient d N f) k *
          periodicFourierCharacter d N (integerLatticeMode d N k) x) := by
  exact symmetricNyquistFourierLift_at_latticeSite d N L hL
    (symmetricNyquistLatticeCoefficient d N f) x

/-- Equal weights on a nonempty finite family of representatives preserve the
sum of the represented lattice character. This is the scalar identity used on
Nyquist faces, edges, and corners. -/
theorem equalSplitShares_sum (α : Type*) [Fintype α] [Nonempty α] :
    ∑ _ : α, (Fintype.card α : ℝ)⁻¹ = 1 := by
  classical
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card α : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ‹Nonempty α›).ne'
  field_simp

theorem symmetricNyquistResidueFiber_eq_of_mem (d N : ℕ)
    (k q : Fin d → ℤ) (hq : q ∈ symmetricNyquistResidueFiber d N k) :
    symmetricNyquistResidueFiber d N q = symmetricNyquistResidueFiber d N k := by
  classical
  apply Finset.ext
  intro r
  simp only [symmetricNyquistResidueFiber, Finset.mem_filter]
  constructor
  · rintro ⟨hr, hrq⟩
    refine ⟨hr, ?_⟩
    rw [hrq]
    exact (Finset.mem_filter.mp hq).2
  · rintro ⟨hr, hrk⟩
    refine ⟨hr, ?_⟩
    rw [(Finset.mem_filter.mp hq).2]
    exact hrk

theorem symmetricNyquistResidueFiber_shares_sum (d N : ℕ)
    (k : Fin d → ℤ) (hk : k ∈ symmetricNyquistModes d N) :
    (symmetricNyquistResidueFiber d N k).sum
      (fun q => symmetricNyquistFiberShare d N q) = 1 := by
  classical
  let F := symmetricNyquistResidueFiber d N k
  have hne : F.Nonempty := by
    refine ⟨k, ?_⟩
    simp [F, symmetricNyquistResidueFiber, hk]
  have hshare : ∀ q ∈ F, symmetricNyquistFiberShare d N q =
      ((F.card : ℝ)⁻¹) := by
    intro q hq
    unfold symmetricNyquistFiberShare
    rw [symmetricNyquistResidueFiber_eq_of_mem d N k q hq]
  rw [Finset.sum_congr rfl hshare, Finset.sum_const, nsmul_eq_mul]
  have hcard : (F.card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hne).ne'
  simpa [F] using (mul_inv_cancel₀ hcard)

/-- Squaring the equal fiber shares leaves one reciprocal fiber cardinality.
This is the multiplicity factor that enters the Gaussian carrier trace. -/
theorem symmetricNyquistResidueFiber_shares_sq_sum (d N : ℕ)
    (k : Fin d → ℤ) (hk : k ∈ symmetricNyquistModes d N) :
    (symmetricNyquistResidueFiber d N k).sum
      (fun q => symmetricNyquistFiberShare d N q ^ 2) =
        symmetricNyquistFiberShare d N k := by
  classical
  let F := symmetricNyquistResidueFiber d N k
  have hne : F.Nonempty := by
    refine ⟨k, ?_⟩
    simp [F, symmetricNyquistResidueFiber, hk]
  have hshare : ∀ q ∈ F, symmetricNyquistFiberShare d N q =
      ((F.card : ℝ)⁻¹) := by
    intro q hq
    unfold symmetricNyquistFiberShare
    rw [symmetricNyquistResidueFiber_eq_of_mem d N k q hq]
  rw [Finset.sum_congr rfl (fun q hq => by rw [hshare q hq]),
    Finset.sum_const, nsmul_eq_mul]
  have hcard : (F.card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hne).ne'
  change (F.card : ℝ) * ((F.card : ℝ)⁻¹ ^ 2) = (F.card : ℝ)⁻¹
  field_simp [hcard]

theorem symmetricNyquistLatticeResidueFiber_shares_sum
    (d N : ℕ) [NeZero N] (p : Fin d → ZMod N) :
    (symmetricNyquistLatticeResidueFiber d N p).sum
      (fun q => symmetricNyquistFiberShare d N q) = 1 := by
  obtain ⟨k, hk, hkp⟩ := symmetricNyquistModes_residue_surjective d N p
  rw [symmetricNyquistLatticeResidueFiber, ← hkp]
  exact symmetricNyquistResidueFiber_shares_sum d N k hk

theorem symmetricNyquistModes_fiberWeighted_sum (d N : ℕ) [NeZero N]
    (g : FinLatticeSites d N → ℂ) :
    (symmetricNyquistModes d N).sum
      (fun k => (symmetricNyquistFiberShare d N k : ℂ) *
        g (integerLatticeMode d N k)) =
      ∑ p : FinLatticeSites d N, g p := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := symmetricNyquistModes d N) (t := Finset.univ)
    (g := integerLatticeMode d N)
    (fun _ _ => Finset.mem_univ _)
    (fun k => (symmetricNyquistFiberShare d N k : ℂ) *
      g (integerLatticeMode d N k))]
  apply Finset.sum_congr rfl
  intro p hp
  let F := symmetricNyquistLatticeResidueFiber d N p
  have hshareR : F.sum (fun k => symmetricNyquistFiberShare d N k) = 1 := by
    exact symmetricNyquistLatticeResidueFiber_shares_sum d N p
  have hshareC : F.sum (fun k => (symmetricNyquistFiberShare d N k : ℂ)) = 1 := by
    have h := congrArg (fun r : ℝ => (r : ℂ)) hshareR
    simpa only [Complex.ofReal_sum, Complex.ofReal_one] using h
  change F.sum (fun k => (symmetricNyquistFiberShare d N k : ℂ) *
    g (integerLatticeMode d N k)) = g p
  calc
    F.sum (fun k => (symmetricNyquistFiberShare d N k : ℂ) *
        g (integerLatticeMode d N k)) =
      F.sum (fun k => (symmetricNyquistFiberShare d N k : ℂ) * g p) := by
        apply Finset.sum_congr rfl
        intro k hk
        have hk' := (Finset.mem_filter.mp hk).2
        rw [hk']
    _ = (F.sum fun k => (symmetricNyquistFiberShare d N k : ℂ)) * g p := by
      rw [← Finset.sum_mul]
    _ = g p := by rw [hshareC]; simp


/-- The fiber-weighted symmetric Nyquist lift reproduces every lattice field
at every physical lattice site, including even-N Nyquist residues. -/
theorem symmetricNyquistLatticeFieldLift_reconstructs (d N : ℕ)
    [NeZero N] (L : ℝ) (hL : L ≠ 0)
    (f : FinLatticeSites d N → ℂ) (x : FinLatticeSites d N) :
    symmetricNyquistLatticeFieldLift d N L f
        (latticePhysicalPoint d N (L / (N : ℝ)) x) = f x := by
  rw [symmetricNyquistLatticeFieldLift_at_latticeSite d N L hL f x]
  calc
    (symmetricNyquistModes d N).sum (fun k =>
      symmetricNyquistSplitCoefficients d N
        (symmetricNyquistLatticeCoefficient d N f) k *
        periodicFourierCharacter d N (integerLatticeMode d N k) x) =
      (symmetricNyquistModes d N).sum (fun k =>
        (symmetricNyquistFiberShare d N k : ℂ) *
          ((N : ℂ)⁻¹ ^ d *
            finiteFourierCoefficient d N f (integerLatticeMode d N k) *
            periodicFourierCharacter d N (integerLatticeMode d N k) x)) := by
        apply Finset.sum_congr rfl
        intro k hk
        simp [symmetricNyquistSplitCoefficients, hk,
          symmetricNyquistLatticeCoefficient]
        ring
    _ = ∑ p : FinLatticeSites d N,
        (N : ℂ)⁻¹ ^ d * finiteFourierCoefficient d N f p *
          periodicFourierCharacter d N p x :=
      symmetricNyquistModes_fiberWeighted_sum d N (fun p =>
        (N : ℂ)⁻¹ ^ d * finiteFourierCoefficient d N f p *
          periodicFourierCharacter d N p x)
    _ = (N : ℂ)⁻¹ ^ d *
        ∑ p : FinLatticeSites d N,
          finiteFourierCoefficient d N f p *
            periodicFourierCharacter d N p x := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      ring
    _ = f x := finiteFourier_inversion d N f x

#print axioms symmetricNyquistCoordinate_mem_interval
#print axioms symmetricNyquistSplitCoefficients_eq_zero_outside
#print axioms nyquistShare_mul_multiplicity
#print axioms symmetricNyquistModes_neg
#print axioms symmetricNyquistSplitCoefficients_conjSymm
#print axioms continuous_symmetricNyquistFourierLift
#print axioms symmetricNyquistFourierLift_conjSymm
#print axioms symmetricNyquistLatticeCoefficient_conjSymm
#print axioms continuous_symmetricNyquistLatticeFieldLift
#print axioms symmetricNyquistLatticeFieldLift_real
#print axioms continuousFourierCharacter_at_latticeSite
#print axioms symmetricNyquistFourierLift_at_latticeSite
#print axioms symmetricNyquistLatticeFieldLift_at_latticeSite
#print axioms symmetricNyquistLatticeFieldLift_reconstructs
#print axioms optimalRegularityWeightedCoefficients_memLp2_of_finite_support
#print axioms optimalRegularity_frequency_norm_sq_le_sum
#print axioms optimalRegularity_resolvent_weight_summable
#print axioms fixedVolumeMassSymbolReal_ge_signed_mode
#print axioms symmetricNyquistLatticeFourierCarrierLift
#print axioms actualSymmetricNyquistCarrierLiftDirect
#print axioms continuous_actualSymmetricNyquistCarrierLift
#print axioms actualSymmetricNyquistCarrierLift_eq_direct
#print axioms finiteFourierCoefficient_actual_re
#print axioms finiteFourierCoefficient_actual_im
#print axioms weakDual_fin_coordinate_sum
#print axioms finiteFourierCoefficient_actual_re_eq_probe
#print axioms finiteFourierCoefficient_actual_im_eq_probe
#print axioms actualLatticeFourierRealProbe_reindex_eq
#print axioms actualLatticeFourierImagProbe_reindex_eq
#print axioms actualLatticeFourier_real_covariance
#print axioms actualLatticeFourier_imag_covariance
#print axioms actualLatticeFourier_real_covariance_eq_green
#print axioms actualLatticeFourier_imag_covariance_eq_green
#print axioms actualLatticeFourierCoefficient_norm_sq_eq_green
#print axioms discreteFourierGreenPairing_cos_sin_eq_resolvent
#print axioms actualLatticeFourierCoefficient_norm_sq_eq_resolvent
#print axioms continuous_actualSymmetricNyquistCarrierLiftDirect
#print axioms measurable_actualSymmetricNyquistCarrierLift
#print axioms actualSymmetricNyquistGaussianMeasure_probability
#print axioms symmetricNyquistResidueFiber_shares_sum
#print axioms symmetricNyquistResidueFiber_shares_sq_sum
#print axioms symmetricNyquistLatticeResidueFiber_shares_sum
#print axioms symmetricNyquistCoordinate_residue_surjective
#print axioms symmetricNyquistModes_residue_surjective
#print axioms symmetricNyquistModes_fiberWeighted_sum
#print axioms symmetricNyquistResidueFiber_card_neg
#print axioms symmetricNyquistFiberShare_neg

#print axioms symmetricNyquistModes_subset_band

end Pphi2Clean.Continuum
