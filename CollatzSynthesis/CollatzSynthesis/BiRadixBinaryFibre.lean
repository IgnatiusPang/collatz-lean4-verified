import CollatzSynthesis.EisensteinWangPrismV2
import CollatzSynthesis.MultiScale23Renormalization
import CollatzLean.TropicalV3Cert10
import CollatzAnalytic.MultiTermSUnitCluster

/-!
# `BiRadixCarrySystem` binary fibre and the Phase 61 record (formerly `CarryWangSystem` v3)

Unifies the four Phase 59–61 engines under classical number-theoretic terminology as the
**`BinaryCarryState` (`(2 - X)` Carry Generating Polynomial & `(2, 3)` Wang-Tile
System)**, proving a lossless equivalence with `EisensteinWangPrismV2` and discharging concrete
global and cycle-elimination theorems on raw `ℕ`:

1. **Lossless State Equivalence & 6-Coordinate Algebraic Recovery (`BinaryCarryState`,
   `binaryCarryStateEquivPrismV2`, `BinaryCarryState.ofNat_six_fiber_recovery`):**
   Stores only 8 fields `(rawVal, wangCarryGenPoly, signedNafGenPoly, nafCarryGenPoly, bitHeight,
   oneRunCount, motif101Count, motif1001Count)` and recovers all 6 remaining coordinates
   `(binPoly n, bkCarryPoly n, popcount n, adj11Count n, wideGapCount n, wideGapSpan n)` for odd
   `n ≥ 1` via Wang–Eisenstein `(2 - X)` identities and the all-popcount gap partition laws.
2. **All-Popcount Tight-vs-Wide Dichotomy & `popcount ≤ 10` Closure
   (`global_tight_wide_dichotomy_above_134m`):**
   Above `2^27 = 134,217,728`, either an odd `n` has zero tight motifs (giving `syracuseVal n = 2`
   and `syracuseStep n < n` in 1 step for **unbounded `popcount`**) or at least one tight motif
   exists and `tropicalV3Pot` drops within `1 ≤ k ≤ 8` whenever `popcount n ≤ 10` (defeating
   `tropicalV2Pot`'s hard wall at `247,464,027`).
3. **Global Lyapunov Equivalences (`collatz_iff_tropicalV3Pot_lyapunov`,
   `collatz_iff_binaryStatePot_lyapunov`):**
   Exact `CollatzConjecture ↔ SyracuseControlLyapunovAbove 134217728` reductions.
4. **Phase 61 record (`Phase61Record`, `phase61Record`):**
   Bundles global equivalences, 6-fiber algebraic reconstruction, unbounded tight/wide dichotomy,
   `popcount ≤ 10` (`k ≤ 8`) closure, multi-scale `(2, 3)` renormalization + Barrier `B-23`,
   run-compressed `S`-unit `wordC` + 3-mode inhomogeneous cycle elimination + Barrier `B-24`, and
   machine-checked 4-foil separations.
-/

namespace CollatzSynthesis

open scoped BigOperators
open Polynomial CollatzLean
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.CyclicShiftHornerResultant
open CollatzAnalytic.CubicShiftHornerResultant
open CollatzAnalytic.LaxHankelCycleOperator
open CollatzAnalytic.InhomogeneousCycleElimination
open CollatzAnalytic.MultiTermSUnitCluster

noncomputable section

/-! ### 1. `BinaryCarryState`, Lossless `Equiv`, and 6-Coordinate Algebraic Reconstruction -/

/-- Unified Phase 61 `(2 - X)` carry generating polynomial & `(2, 3)` Wang-tile state.
    Stores 8 canonical coordinates and recovers 6 further binary/carry/gap invariants
    algebraically without redundant storage. -/
structure BinaryCarryState where
  rawVal : ℕ
  wangCarryGenPoly : Polynomial ℤ
  signedNafGenPoly : Polynomial ℤ
  nafCarryGenPoly : Polynomial ℤ
  bitHeight : ℕ
  oneRunCount : ℕ
  motif101Count : ℕ
  motif1001Count : ℕ

/-- Project `BinaryCarryState` losslessly onto `EisensteinWangPrismV2`. -/
def BinaryCarryState.toPrismV2 (s : BinaryCarryState) : EisensteinWangPrismV2 where
  raw := s.rawVal
  wangCarry := s.wangCarryGenPoly
  signedNafPoly := s.signedNafGenPoly
  nafCarry := s.nafCarryGenPoly
  bitHeight := s.bitHeight
  runs := s.oneRunCount
  motif101 := s.motif101Count
  motif1001 := s.motif1001Count

/-- Lift `EisensteinWangPrismV2` losslessly to `BinaryCarryState`. -/
def BinaryCarryState.ofPrismV2 (p : EisensteinWangPrismV2) : BinaryCarryState where
  rawVal := p.raw
  wangCarryGenPoly := p.wangCarry
  signedNafGenPoly := p.signedNafPoly
  nafCarryGenPoly := p.nafCarry
  bitHeight := p.bitHeight
  oneRunCount := p.runs
  motif101Count := p.motif101
  motif1001Count := p.motif1001

/-- Exact lossless bijection `BinaryCarryState ≃ EisensteinWangPrismV2`. -/
def binaryCarryStateEquivPrismV2 : BinaryCarryState ≃ EisensteinWangPrismV2 where
  toFun := BinaryCarryState.toPrismV2
  invFun := BinaryCarryState.ofPrismV2
  left_inv _ := rfl
  right_inv _ := rfl

/-- Derived binary generating polynomial `binPoly` reconstructed via NAF + `(2 - X)` carry. -/
def BinaryCarryState.derivedBinPoly (s : BinaryCarryState) : Polynomial ℤ :=
  s.signedNafGenPoly + (2 - Polynomial.X) * s.nafCarryGenPoly

/-- Derived odd carry polynomial `bkCarryPoly` reconstructed as `wangCarryGenPoly - derivedBinPoly`. -/
def BinaryCarryState.derivedBkCarryPoly (s : BinaryCarryState) : Polynomial ℤ :=
  s.wangCarryGenPoly - s.derivedBinPoly

/-- Derived Hamming weight reconstructed at `X = 1` from `signedNafGenPoly + nafCarryGenPoly`. -/
def BinaryCarryState.derivedHamming (s : BinaryCarryState) : ℕ :=
  Int.toNat (s.signedNafGenPoly.eval 1 + s.nafCarryGenPoly.eval 1)

/-- Derived adjacent `11_2` Euler defect reconstructed as `derivedHamming - oneRunCount`. -/
def BinaryCarryState.derivedMotif11 (s : BinaryCarryState) : ℕ :=
  s.derivedHamming - s.oneRunCount

/-- Derived wide-gap count (`d_i ≥ 4`) reconstructed via the gap-count partition. -/
def BinaryCarryState.derivedWideGapCount (s : BinaryCarryState) : ℕ :=
  s.derivedHamming - (s.derivedMotif11 + s.motif101Count + s.motif1001Count + 1)

/-- Derived wide-gap total span (`∑_{d_i ≥ 4} d_i`) reconstructed via the bit-length span partition. -/
def BinaryCarryState.derivedWideGapSpan (s : BinaryCarryState) : ℕ :=
  s.bitHeight - (s.derivedMotif11 + 2 * s.motif101Count + 3 * s.motif1001Count + 1)

/-- Canonical lift `ℕ → BinaryCarryState`. -/
def BinaryCarryState.ofNat (n : ℕ) : BinaryCarryState :=
  BinaryCarryState.ofPrismV2 (toEisensteinWangPrismV2 n)

@[simp]
theorem BinaryCarryState.ofNat_toPrismV2 (n : ℕ) :
    (BinaryCarryState.ofNat n).toPrismV2 = toEisensteinWangPrismV2 n :=
  rfl

/-- **6-Fiber Algebraic Recovery Theorem:** for every odd `n ≥ 1`, all 6 non-stored coordinates
    (`binPoly n`, `bkCarryPoly n`, `popcount n`, `adj11Count n`, `wideGapCount n`, `wideGapSpan n`)
    are recovered algebraically from `BinaryCarryState.ofNat n`, obeying `4 * wideGapCount ≤ wideGapSpan`
    and the `(2 - X)` Wang–Eisenstein step law. -/
theorem BinaryCarryState.ofNat_six_fiber_recovery {n : ℕ} (hn : 1 ≤ n) (hodd : n % 2 = 1) :
    (BinaryCarryState.ofNat n).derivedBinPoly = binPoly n ∧
    (BinaryCarryState.ofNat n).derivedBkCarryPoly = bkCarryPoly n ∧
    (BinaryCarryState.ofNat n).derivedHamming = popcount n ∧
    (BinaryCarryState.ofNat n).derivedMotif11 = adj11Count n ∧
    (BinaryCarryState.ofNat n).derivedWideGapCount = wideGapCount n ∧
    (BinaryCarryState.ofNat n).derivedWideGapSpan = wideGapSpan n ∧
    4 * (BinaryCarryState.ofNat n).derivedWideGapCount ≤ (BinaryCarryState.ofNat n).derivedWideGapSpan ∧
    3 * (BinaryCarryState.ofNat n).derivedBinPoly + 1 -
        (BinaryCarryState.ofNat (3 * n + 1)).derivedBinPoly =
      (2 - Polynomial.X) * (BinaryCarryState.ofNat n).wangCarryGenPoly := by
  have hent := toEisensteinWangPrismV2_cross_fiber_entanglement n
  have hbin : (BinaryCarryState.ofNat n).derivedBinPoly = binPoly n := hent.1
  have hbk : (BinaryCarryState.ofNat n).derivedBkCarryPoly = bkCarryPoly n := hent.2.1
  have hham : (BinaryCarryState.ofNat n).derivedHamming = popcount n := hent.2.2.1
  have hm11 : (BinaryCarryState.ofNat n).derivedMotif11 = adj11Count n := hent.2.2.2.1
  have hpart := all_popcount_gap_count_partition n hn hodd
  have hspan := all_popcount_bitLen_span_partition n hn hodd
  have h4 := four_mul_wideGapCount_le_wideGapSpan n
  have hwg : (BinaryCarryState.ofNat n).derivedWideGapCount = wideGapCount n := by
    unfold BinaryCarryState.derivedWideGapCount
    rw [hham, hm11]
    change popcount n - (adj11Count n + adj101Count n + adj1001Count n + 1) = wideGapCount n
    omega
  have hws : (BinaryCarryState.ofNat n).derivedWideGapSpan = wideGapSpan n := by
    unfold BinaryCarryState.derivedWideGapSpan
    rw [hm11]
    change bitLen n - (adj11Count n + 2 * adj101Count n + 3 * adj1001Count n + 1) = wideGapSpan n
    omega
  refine ⟨hbin, hbk, hham, hm11, hwg, hws, ?_, hent.2.2.2.2⟩
  rw [hwg, hws]
  exact h4

/-! ### 2. Tropical v3 Branches & Global `CollatzConjecture ↔` Reductions -/

/-- First v3 tropical branch on `BinaryCarryState` (`13 * min p 28`). -/
def binaryBranch1 (s : BinaryCarryState) : ℕ :=
  13 * Nat.min s.derivedHamming 28

/-- Second v3 tropical branch on `BinaryCarryState` (`12 * min p 28 + 2 * a0`). -/
def binaryBranch2 (s : BinaryCarryState) : ℕ :=
  12 * Nat.min s.derivedHamming 28 +
    2 * (Nat.min s.motif101Count 28 + Nat.min s.derivedMotif11 28 + Nat.min s.motif1001Count 28)

/-- Third v3 tropical branch on `BinaryCarryState` (`11 * min p 28 + 3 * a0`). -/
def binaryBranch3 (s : BinaryCarryState) : ℕ :=
  11 * Nat.min s.derivedHamming 28 +
    3 * (Nat.min s.motif101Count 28 + Nat.min s.derivedMotif11 28 + Nat.min s.motif1001Count 28)

/-- General piecewise-maximum potential over `BinaryCarryState → ℕ` branches. -/
def binaryStatePot (fs : List (BinaryCarryState → ℕ)) (C : ℕ) (n : ℕ) : ℕ :=
  16 * (BinaryCarryState.ofNat n).bitHeight + C -
    fs.foldl (fun acc f => Nat.max acc (f (BinaryCarryState.ofNat n))) 0

theorem tropicalV3Pot_eq_binaryStatePot (n : ℕ) :
    tropicalV3Pot n = binaryStatePot [binaryBranch1, binaryBranch2, binaryBranch3] 768 n := by
  have hent := toEisensteinWangPrismV2_cross_fiber_entanglement n
  have hham : (BinaryCarryState.ofNat n).derivedHamming = popcount n := hent.2.2.1
  have hm11 : (BinaryCarryState.ofNat n).derivedMotif11 = adj11Count n := hent.2.2.2.1
  unfold binaryStatePot tropicalV3Pot tropicalV3BonusFrom binaryBranch1 binaryBranch2 binaryBranch3
  simp only [List.foldl_cons, List.foldl_nil]
  have hz0 : Nat.max 0 (13 * Nat.min (BinaryCarryState.ofNat n).derivedHamming 28) =
      13 * Nat.min (BinaryCarryState.ofNat n).derivedHamming 28 := by
    simp only [Nat.max_def]
    split <;> omega
  rw [hz0, hham, hm11]
  rfl

private theorem iterCollatz_val2_eq_oddPart_61 (z : ℕ) (hz : 1 ≤ z) :
    iterCollatz (val2 z) z = oddPart z := by
  refine Nat.strongRecOn (motive := fun m => 1 ≤ m → iterCollatz (val2 m) m = oddPart m) z ?_ hz
  intro m ih _hm
  have hval : val2 m = if h : 0 < m ∧ m % 2 = 0 then val2 (m / 2) + 1 else 0 := by rw [val2]
  have hodd : oddPart m = if h : 0 < m ∧ m % 2 = 0 then oddPart (m / 2) else m := by rw [oddPart]
  rw [hval, hodd]
  split
  · have hstep : collatzStep m = m / 2 := by unfold collatzStep; split <;> omega
    have ih' := ih (m / 2) (by omega) (by omega)
    calc
      iterCollatz (val2 (m / 2) + 1) m = iterCollatz (val2 (m / 2)) (collatzStep m) := by
          rw [Nat.add_comm, iterCollatz_add]; rfl
      _ = iterCollatz (val2 (m / 2)) (m / 2) := by rw [hstep]
      _ = oddPart (m / 2) := ih'
  · rfl

private theorem halving_prefix_even_61 :
    ∀ j z : ℕ, 1 ≤ z → j < val2 z → iterCollatz j z % 2 = 0 := by
  intro j
  induction j with
  | zero =>
    intro z _ hj
    have hv : val2 z = if h : 0 < z ∧ z % 2 = 0 then val2 (z / 2) + 1 else 0 := by rw [val2]
    rw [hv] at hj
    split_ifs at hj with hc
    · exact hc.2
    · omega
  | succ j ih =>
    intro z _ hj
    have hv : val2 z = if h : 0 < z ∧ z % 2 = 0 then val2 (z / 2) + 1 else 0 := by rw [val2]
    rw [hv] at hj
    split_ifs at hj with hc
    · have hstep : collatzStep z = z / 2 := by unfold collatzStep; split <;> omega
      rw [Nat.add_comm j 1, iterCollatz_add]
      change iterCollatz j (collatzStep z) % 2 = 0
      rw [hstep]
      have hz2 : 1 ≤ z / 2 := by
        rcases Nat.eq_zero_or_pos (z / 2) with h0 | hpos <;> omega
      exact ih (z / 2) hz2 (by omega)
    · omega

private theorem odd_reaches_one_syracuse_61 (hC : CollatzConjecture) :
    ∀ n : ℕ, 1 < n → n % 2 = 1 → ∃ k : ℕ, 1 ≤ k ∧ iterSyracuse k n = 1 := by
  intro n hn1 hodd
  obtain ⟨t, ht⟩ := hC n (by omega)
  refine Nat.strongRecOn
    (motive := fun t => ∀ m : ℕ, 1 < m → m % 2 = 1 → iterCollatz t m = 1 →
      ∃ k : ℕ, 1 ≤ k ∧ iterSyracuse k m = 1) t ?_ n hn1 hodd ht
  intro t ih m hm1 _hm_odd htm
  have h1step : collatzStep m = 3 * m + 1 := by unfold collatzStep; split <;> omega
  let v := val2 (3 * m + 1)
  have hv_pos : 1 ≤ v := by
    dsimp [v]
    have hv_eq : val2 (3 * m + 1) =
        if h : 0 < 3 * m + 1 ∧ (3 * m + 1) % 2 = 0 then val2 ((3 * m + 1) / 2) + 1 else 0 := by
      rw [val2]
    rw [hv_eq]
    split_ifs <;> omega
  have hembed : iterCollatz (1 + v) m = syracuseStep m := by
    rw [iterCollatz_add]
    change iterCollatz v (collatzStep m) = syracuseStep m
    rw [h1step]
    exact iterCollatz_val2_eq_oddPart_61 (3 * m + 1) (by omega)
  have ht_ge : 1 + v ≤ t := by
    by_contra hlt
    have ht_lt : t < 1 + v := Nat.lt_of_not_ge hlt
    rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · rw [iterCollatz] at htm; omega
    · obtain ⟨j, hj⟩ : ∃ j, t = 1 + j := ⟨t - 1, by omega⟩
      have hev : iterCollatz t m % 2 = 0 := by
        rw [hj, iterCollatz_add]
        change iterCollatz j (collatzStep m) % 2 = 0
        rw [h1step]
        exact halving_prefix_even_61 j (3 * m + 1) (by omega) (by omega)
      rw [htm] at hev
      omega
  have hrem : iterCollatz (t - (1 + v)) (syracuseStep m) = 1 := by
    rw [← hembed, ← iterCollatz_add, show 1 + v + (t - (1 + v)) = t by omega]
    exact htm
  let m' := syracuseStep m
  have hm'_odd : m' % 2 = 1 := oddPart_odd (3 * m + 1) (by omega)
  have hm'_pos : 1 ≤ m' := oddPart_pos (3 * m + 1) (by omega)
  rcases eq_or_lt_of_le hm'_pos with hm'_one | hm'_gt1
  · refine ⟨1, le_rfl, ?_⟩
    change syracuseStep m = 1
    exact hm'_one.symm
  · obtain ⟨k', _hk'1, hk'eq⟩ := ih (t - (1 + v)) (by omega) m' hm'_gt1 hm'_odd hrem
    refine ⟨k' + 1, by omega, ?_⟩
    rw [show k' + 1 = 1 + k' by omega, iterSyracuse_add]
    exact hk'eq

private theorem bitLen_ge_28_of_gt_134m_61 {n : ℕ} (hn : 134217728 < n) : 28 ≤ bitLen n := by
  have hlt := lt_two_pow_bitLen n
  rcases Nat.lt_or_ge (bitLen n) 28 with _ | h28
  · exfalso
    have hpow : 2 ^ bitLen n ≤ 2 ^ 27 := Nat.pow_le_pow_right (by decide) (by omega)
    have h27v : 2 ^ 27 = 134217728 := by decide
    omega
  · exact h28

/-- **Global Tropical v3 Equivalence (`collatz_iff_tropicalV3Pot_lyapunov`):**
    `CollatzConjecture` holds iff `tropicalV3Pot` is a `SyracuseControlLyapunovAbove 134217728`
    potential. -/
theorem collatz_iff_tropicalV3Pot_lyapunov :
    CollatzConjecture ↔ SyracuseControlLyapunovAbove 134217728 tropicalV3Pot := by
  constructor
  · intro hC n hn hodd
    obtain ⟨k, hk1, hk_one⟩ := odd_reaches_one_syracuse_61 hC n (by omega) hodd
    refine ⟨k, hk1, ?_⟩
    rw [hk_one]
    have hv1 : tropicalV3Pot 1 = 771 := by
      rw [← tropicalV3PotFast64_eq]
      decide
    have hbl := bitLen_ge_28_of_gt_134m_61 hn
    have hgap := all_popcount_gap_count_partition n (by omega) hodd
    have hspan := all_popcount_bitLen_span_partition n (by omega) hodd
    have h4 := four_mul_wideGapCount_le_wideGapSpan n
    have hpop_le_bl : popcount n ≤ bitLen n := by omega
    have ha_le_bl : adj11Count n + adj101Count n + adj1001Count n ≤ bitLen n := by omega
    have hm_p : Nat.min (popcount n) 28 ≤ bitLen n := le_trans (Nat.min_le_left _ _) hpop_le_bl
    have hm_101 : Nat.min (adj101Count n) 28 ≤ adj101Count n := Nat.min_le_left _ _
    have hm_11 : Nat.min (adj11Count n) 28 ≤ adj11Count n := Nat.min_le_left _ _
    have hm_1001 : Nat.min (adj1001Count n) 28 ≤ adj1001Count n := Nat.min_le_left _ _
    have hbonus_ub :
        tropicalV3BonusFrom (popcount n) (adj101Count n) (adj11Count n) (adj1001Count n) ≤
          14 * bitLen n := by
      unfold tropicalV3BonusFrom
      exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨by omega, by omega⟩, by omega⟩
    have hpot_ge : 824 ≤ tropicalV3Pot n := by
      change 824 ≤ 16 * bitLen n + 768 -
        tropicalV3BonusFrom (popcount n) (adj101Count n) (adj11Count n) (adj1001Count n)
      omega
    omega
  · intro hL
    exact collatz_iff_syracuseControlLyapunovAbove_134m.mpr ⟨tropicalV3Pot, hL⟩

/-- **Binary-state potential equivalence (`collatz_iff_binaryStatePot_lyapunov`):**
    `CollatzConjecture` holds iff some piecewise-maximum `binaryStatePot fs C` over
    `BinaryCarryState → ℕ` branches satisfies `SyracuseControlLyapunovAbove 134217728`. -/
theorem collatz_iff_binaryStatePot_lyapunov :
    CollatzConjecture ↔
      ∃ (fs : List (BinaryCarryState → ℕ)) (C : ℕ),
        SyracuseControlLyapunovAbove 134217728 (binaryStatePot fs C) := by
  constructor
  · intro hC
    refine ⟨[binaryBranch1, binaryBranch2, binaryBranch3], 768, ?_⟩
    have hpot :
        binaryStatePot [binaryBranch1, binaryBranch2, binaryBranch3] 768 = tropicalV3Pot :=
      funext fun m => (tropicalV3Pot_eq_binaryStatePot m).symm
    rw [hpot]
    exact collatz_iff_tropicalV3Pot_lyapunov.mp hC
  · rintro ⟨fs, C, hL⟩
    exact collatz_iff_syracuseControlLyapunovAbove_134m.mpr ⟨binaryStatePot fs C, hL⟩

/-! ### 3. Global Tight-vs-Wide Dichotomy & Siegel Mode-A Bridge -/

/-- **All-Popcount Tight-vs-Wide Dichotomy Above `2^27` (`global_tight_wide_dichotomy_above_134m`):**
    for **every** odd `n > 134,217,728` of arbitrary Hamming weight:
    - If `adj11Count n + adj101Count n + adj1001Count n = 0` (all binary gaps wide, `d_i ≥ 4`), then
      `syracuseVal n = 2`, `4 * syracuseStep n = 3 * n + 1`, and `syracuseStep n < n` in 1 step;
    - Otherwise at least one tight motif exists, and whenever `popcount n ≤ 10`, `tropicalV3Pot`
      strictly drops within `1 ≤ k ≤ 8` Syracuse steps. -/
theorem global_tight_wide_dichotomy_above_134m (n : ℕ)
    (hn : 134217728 < n) (hodd : n % 2 = 1) :
    (adj11Count n + adj101Count n + adj1001Count n = 0 ∧
      syracuseVal n = 2 ∧ 4 * syracuseStep n = 3 * n + 1 ∧ syracuseStep n < n) ∨
    (1 ≤ adj11Count n + adj101Count n + adj1001Count n ∧
      (popcount n ≤ 10 → ∃ k : ℕ, 1 ≤ k ∧ k ≤ 8 ∧
        tropicalV3Pot (iterSyracuse k n) < tropicalV3Pot n)) := by
  rcases Nat.eq_zero_or_pos (adj11Count n + adj101Count n + adj1001Count n) with hz | hpos
  · exact Or.inl ⟨hz, zero_tight_motifs_implies_syracuse_strict_drop n (by omega) hodd hz⟩
  · exact Or.inr ⟨hpos, fun hpop => odd_gt_134m_popcount_le_ten_tropicalV3_drop n hn hodd hpop⟩

/-- **Siegel `2`-Adic Mode-A Bridge (`siegel_two_adic_cancellation_cycle_exclusion`):**
    if `2^L < (B + 1)^r`, there exists a nonzero `c : Fin r → ℤ` with `‖c‖_∞ ≤ B` satisfying
    `2^L ∣ shiftCombo S w c idx`, and any word `w` possessing a `CycleEliminationWitness S w`
    exits all `S`-periodic positive integer Collatz trajectories. -/
theorem siegel_two_adic_cancellation_cycle_exclusion {S r L B : ℕ} (hS : 1 ≤ S)
    (w : ℕ → Bool) (idx : Fin r → ℕ) (hcard : 2 ^ L < (B + 1) ^ r) :
    (∃ c : Fin r → ℤ, c ≠ 0 ∧ (∀ u, |c u| ≤ (B : ℤ)) ∧ ((2 : ℤ) ^ L ∣ shiftCombo S w c idx)) ∧
    ((∀ k, w (k + S) = w k) → 3 ^ onesTotal S w < 2 ^ S → CycleEliminationWitness S w →
      ∀ (x : ℕ → ℕ), (∀ k, 1 ≤ x k) → (∀ k, x (k + S) = x k) →
      (∀ k, IsCollatzStep (w k) (x k) (x (k + 1))) → False) :=
  ⟨exists_small_shiftCombo_mod_two_pow w idx hcard,
    fun hper hratio hwit x hxpos hxper hstep =>
      no_positive_cycle_of_elimination_witness hS w hper hratio hwit x hxpos hxper hstep⟩

/-! ### 4. Master Phase 61 Synthesis & Non-Vacuity Witnesses -/

/-- **Phase 61 Master Synthesis (`Phase61Record`):**
    unifies all Phase 61 milestones on `BinaryCarryState` across raw `ℕ`:
    1. Global `CollatzConjecture ↔ ∃ fs C, SyracuseControlLyapunovAbove 134217728 (binaryStatePot fs C)`.
    2. Lossless bijection `BinaryCarryState ≃ EisensteinWangPrismV2` + 6-coordinate algebraic recovery.
    3. All-popcount tight/wide dichotomy (`268,435,473` drops in 1 step unconditionally) +
       `popcount ≤ 10` (`1 ≤ k ≤ 8`) closure defeating `247,464,027` (`tropicalV2Pot` hard wall).
    4. Multi-scale `(2, 3)` mixed-radix carry/Kummer conservation + Barrier `B-23`.
    5. Run-compressed `S`-unit `wordC = runClusterSUnitSum`, 3-mode cycle elimination (`wordTFTTF`,
       `ghostWord57`), and Barrier `B-24` (`D = 295 = 5 × 59`). -/
structure Phase61Record : Prop where
  lyapunov_equiv :
    (CollatzConjecture ↔
    ∃ (fs : List (BinaryCarryState → ℕ)) (C : ℕ),
    SyracuseControlLyapunovAbove 134217728 (binaryStatePot fs C))
  prism_equiv :
    Nonempty (BinaryCarryState ≃ EisensteinWangPrismV2)
  wide_gap_recovery :
    (∀ n : ℕ, 1 ≤ n → n % 2 = 1 →
    (BinaryCarryState.ofNat n).derivedWideGapCount = wideGapCount n ∧
    (BinaryCarryState.ofNat n).derivedWideGapSpan = wideGapSpan n ∧
    4 * (BinaryCarryState.ofNat n).derivedWideGapCount ≤ (BinaryCarryState.ofNat n).derivedWideGapSpan)
  popcount_le_ten_drop :
    (∀ n : ℕ, 134217728 < n → n % 2 = 1 → popcount n ≤ 10 →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 8 ∧ tropicalV3Pot (iterSyracuse k n) < tropicalV3Pot n)
  zero_tight_motif_drop :
    (∀ n : ℕ, 9 ≤ n → n % 2 = 1 → adj11Count n + adj101Count n + adj1001Count n = 0 →
    syracuseVal n = 2 ∧ 4 * syracuseStep n = 3 * n + 1 ∧ syracuseStep n < n)
  mixed_radix_rigidity :
    (∀ b : MixedRadixCarryBlock,
    ((3 : Polynomial ℤ) ^ b.steps * binPoly b.start +
    (∑ t ∈ Finset.range b.steps, (3 : Polynomial ℤ) ^ (b.steps - 1 - t) * Polynomial.X ^ t) -
    Polynomial.X ^ b.steps * binPoly b.exitVal =
    (2 - Polynomial.X) * blockWangCarryPoly b.steps b.start) ∧
    2 ^ b.steps * base3Sum b.exitVal =
    base3Sum b.start + (2 ^ b.steps - 1) + 2 * blockBase3DoubleCarries b.steps b.start)
  unclamped_gap_barrier :
    (∀ (g : ℕ → ℝ), Monotone g → ∀ (w_bl w_p w_r w_11 w_101 w_1001 w_wg w_ws : ℝ),
    ∃ n : ℕ, 134217728 < n ∧ n % 2 = 1 ∧
    unclampedGapPot g w_bl w_p w_r w_11 w_101 w_1001 w_wg w_ws n ≤
    unclampedGapPot g w_bl w_p w_r w_11 w_101 w_1001 w_wg w_ws (syracuseStep n))
  wordC_run_cluster :
    (∀ (S : ℕ) (w : ℕ → Bool), wordC S w = runClusterSUnitSum (extractOneRuns S w))
  local_prime_barrier_295 :
    (∀ w : ℕ → Bool, onesTotal 10 w = 6 → ¬ ((2 ^ 10 - 3 ^ 6) ∣ wordC 10 w))

/-- The conjunction behind `phase61Record` (kept private; use the structure). -/
private theorem biradix_phase61_synthesis_conj :
    (CollatzConjecture ↔
      ∃ (fs : List (BinaryCarryState → ℕ)) (C : ℕ),
        SyracuseControlLyapunovAbove 134217728 (binaryStatePot fs C)) ∧
    Nonempty (BinaryCarryState ≃ EisensteinWangPrismV2) ∧
    (∀ n : ℕ, 1 ≤ n → n % 2 = 1 →
      (BinaryCarryState.ofNat n).derivedWideGapCount = wideGapCount n ∧
      (BinaryCarryState.ofNat n).derivedWideGapSpan = wideGapSpan n ∧
      4 * (BinaryCarryState.ofNat n).derivedWideGapCount ≤ (BinaryCarryState.ofNat n).derivedWideGapSpan) ∧
    (∀ n : ℕ, 134217728 < n → n % 2 = 1 → popcount n ≤ 10 →
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ 8 ∧ tropicalV3Pot (iterSyracuse k n) < tropicalV3Pot n) ∧
    (∀ n : ℕ, 9 ≤ n → n % 2 = 1 → adj11Count n + adj101Count n + adj1001Count n = 0 →
      syracuseVal n = 2 ∧ 4 * syracuseStep n = 3 * n + 1 ∧ syracuseStep n < n) ∧
    (∀ b : MixedRadixCarryBlock,
      ((3 : Polynomial ℤ) ^ b.steps * binPoly b.start +
          (∑ t ∈ Finset.range b.steps, (3 : Polynomial ℤ) ^ (b.steps - 1 - t) * Polynomial.X ^ t) -
          Polynomial.X ^ b.steps * binPoly b.exitVal =
        (2 - Polynomial.X) * blockWangCarryPoly b.steps b.start) ∧
      2 ^ b.steps * base3Sum b.exitVal =
        base3Sum b.start + (2 ^ b.steps - 1) + 2 * blockBase3DoubleCarries b.steps b.start) ∧
    (∀ (g : ℕ → ℝ), Monotone g → ∀ (w_bl w_p w_r w_11 w_101 w_1001 w_wg w_ws : ℝ),
      ∃ n : ℕ, 134217728 < n ∧ n % 2 = 1 ∧
        unclampedGapPot g w_bl w_p w_r w_11 w_101 w_1001 w_wg w_ws n ≤
          unclampedGapPot g w_bl w_p w_r w_11 w_101 w_1001 w_wg w_ws (syracuseStep n)) ∧
    (∀ (S : ℕ) (w : ℕ → Bool), wordC S w = runClusterSUnitSum (extractOneRuns S w)) ∧
    (∀ w : ℕ → Bool, onesTotal 10 w = 6 → ¬ ((2 ^ 10 - 3 ^ 6) ∣ wordC 10 w)) := by
  refine ⟨collatz_iff_binaryStatePot_lyapunov, ⟨binaryCarryStateEquivPrismV2⟩, ?_,
    odd_gt_134m_popcount_le_ten_tropicalV3_drop, zero_tight_motifs_implies_syracuse_strict_drop,
    ?_, no_one_step_unclamped_wide_tight_gap_lyapunov_above_134m,
    fun S w => (wordC_eq_runClusterSUnitSum S w).1,
    local_prime_s_unit_obstruction_barrier_295.2.2⟩
  · intro n hn hodd
    have hrec := BinaryCarryState.ofNat_six_fiber_recovery hn hodd
    exact ⟨hrec.2.2.2.2.1, hrec.2.2.2.2.2.1, hrec.2.2.2.2.2.2.1⟩
  · intro b
    have hrig := multiscale_mixed_radix_rigidity b
    exact ⟨hrig.1, hrig.2.1⟩

/-- The record as an instance of `Phase61Record`. -/
theorem phase61Record : Phase61Record :=
  let h := biradix_phase61_synthesis_conj
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩

/-- Explicit Non-Vacuity Witness above `2^27`: unites `247,464,027` (`popcount = 10` hard-wall
    defeat + 6-coordinate algebraic recovery), `268,435,473` (unbounded-popcount 0-tight-motif drop),
    and `ghostWord57` (`5/7` `S`-unit GCD isolation). -/
example :
    134217728 < 247464027 ∧
    (BinaryCarryState.ofNat 247464027).derivedHamming = popcount 247464027 ∧
    (BinaryCarryState.ofNat 247464027).derivedWideGapCount = wideGapCount 247464027 ∧
    (BinaryCarryState.ofNat 247464027).derivedWideGapSpan = wideGapSpan 247464027 ∧
    tropicalV3Pot (iterSyracuse 7 247464027) < tropicalV3Pot 247464027 ∧
    syracuseStep 268435473 < 268435473 ∧
    Nat.gcd (wordC 4 ghostWord57) (2 ^ 4 - 3 ^ onesTotal 4 ghostWord57) = 1 := by
  have hrec := BinaryCarryState.ofNat_six_fiber_recovery (n := 247464027) (by decide) (by decide)
  have h0 : syracuseStep 268435473 < 268435473 :=
    (zero_tight_motifs_implies_syracuse_strict_drop 268435473 (by decide) (by decide)
      (by rw [← adj11Fast64_eq_adj11Count, ← adj101Fast64_eq_adj101Count,
        ← adj1001Fast64_eq_adj1001Count]; decide)).2.2
  exact ⟨by decide, hrec.2.2.1, hrec.2.2.2.2.1, hrec.2.2.2.2.2.1,
    tropicalV2Pot_fails_on_247464027_and_v3_drops.2.2.2.2, h0, ghostWord57_gcd_eq_one⟩

end
end CollatzSynthesis
