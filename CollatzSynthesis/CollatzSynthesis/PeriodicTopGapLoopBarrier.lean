/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.ClosedCycleGapStokes
import CollatzSynthesis.TopJacobsthalUnzipBarrier

/-!
# Barrier `B-50`: Non-Absorbing Periodic `(cells.length, topCell, gapSum)` Traps on `ℕ` (Direction 1 Side B)

Formalizes the dual `ℕ`-realizability boundary showing that multi-step `{0, 1, 2}` carry-transfer
re-separation (`ClusterSymTape.stepReSeparate`) admits genuine `ℕ` trajectories above any height
floor `2^M` (`M ≥ 28` exceeds the `2^27` sieve) that preserve `cells.length = 1` and cycle either
`topCell` alone while strictly expanding, or **simultaneously** `(cells.length, topCell, gapSum)`
with `3^N < 2^W`:

1. **Part 1 — Strictly Rising Fixed-`topCell` Non-Absorbing 2-Cycle (`risingTopLoop2Tape`):**
   `ClusterTape.mk (13 * 2^(M+3) - 1) [(M + 7, 1)]` executes two non-absorbing `stepReSeparate`
   steps (`q = 2` then `q = 1`, top register `1 ↦ 5 ↦ 1`), keeping `totalVarCount = 0`,
   preserving `cells.length = 1` and `topCell = 1`, and strictly increasing `t0.eval < t1.eval < t2.eval`.
2. **Part 2 — Closed `(cells.length, topCell, gapSum)` Periodic Loop (`loopTopGapTape`):**
   For every `m ≥ 1`, `ClusterTape.mk (5 * ((2^(18m) - 1) / 27)) [(18m, 1)]` executes three
   non-absorbing steps (`q = 0, 1, 1`, top register `1 ↦ 3 ↦ 5 ↦ 1`, `W = S = 5` with `3^3 < 2^5`)
   returning to `(cells.length = 1, topCell = 1, gapSum = 18m)` (even though `x3 < x0`).

**Live Escape:** Couple `(topCell, gapSum)` conservation directly to lower-remainder `R` matching
(`u_{bp} = u_0` via `closed_cycle_reSeparate_dichotomy`) and the `2^S - 3^N` archimedean threshold
(`nonabsorbing_periodic_gapSum_strict_drop`).

**Ledger ID:** `B-50` (`periodic_top_and_gapSum_nonabsorbing_barrier`).
-/

namespace CollatzSynthesis.PeriodicTopGapLoopBarrier

open CollatzLean
open CollatzAnalytic.BoundedOnesRunsThree
open CollatzAnalytic.BoundedOnesRunsFive
open CollatzAnalytic.ClusterSymCrossFiber
open CollatzAnalytic.ClosedCycleGapStokes
open CollatzSynthesis.TopJacobsthalUnzipBarrier

/-! ## 1. Basic `val2` / `sumSyracuseVal` helpers -/

private theorem val2_odd_zero_50 (m : ℕ) (hm : m % 2 = 1) : val2 m = 0 := by
  rw [val2]
  have hne : ¬ (0 < m ∧ m % 2 = 0) := by omega
  simp [hne]

private theorem val2_two_pow_mul_odd_50 :
    ∀ (v t : ℕ), t % 2 = 1 → val2 (2 ^ v * t) = v
  | 0, t, ht => by simpa using val2_odd_zero_50 t ht
  | v + 1, t, ht => by
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ v) 2, Nat.mul_assoc]
    have hpos : 0 < 2 * (2 ^ v * t) :=
      Nat.mul_pos (by decide) (Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) (by omega))
    have hev : (2 * (2 ^ v * t)) % 2 = 0 := by omega
    rw [val2]
    simp only [hpos, hev, and_self, ↓reduceDIte]
    have hdiv : (2 * (2 ^ v * t)) / 2 = 2 ^ v * t := by omega
    rw [hdiv, val2_two_pow_mul_odd_50 v t ht]

private theorem pow_split_coeff (a b c : ℕ) (h : a = b + c) :
    2 ^ a = 2 ^ c * 2 ^ b := by
  rw [h, Nat.pow_add, Nat.mul_comm]

/-! ## 2. Part 1: Strictly rising 2-step fixed-`topCell` non-absorbing carrier -/

/-- `1`-register tape `(13 * 2^(M+3) - 1) + 2^(M+7) * 1 > 2^M`: preserves `cells.length = 1` and
`topCell = 1` across `2` steps (`1 ↦ 5 ↦ 1`) while strictly rising on every step. -/
def risingTopLoop2Tape (M : ℕ) : ClusterTape :=
  ClusterTape.mk (13 * 2 ^ (M + 3) - 1) [(M + 7, 1)]

theorem risingTopLoop2Tape_spec (M : ℕ) :
    let t0 := risingTopLoop2Tape M
    let t1 := t0.stepReSeparate
    let t2 := t1.stepReSeparate
    DisjointTape t0 ∧
    2 ^ M < t0.eval ∧
    t0.cells.length = 1 ∧ t1.cells.length = 1 ∧ t2.cells.length = 1 ∧
    t0.topCell = 1 ∧ t2.topCell = 1 ∧
    t0.eval < t1.eval ∧ t1.eval < t2.eval ∧
    t0.gapSum + 2 = t2.gapSum := by
  set p1 := 2 ^ (M + 1)
  have hp1_pos : 1 ≤ p1 := Nat.one_le_pow _ _ (by decide)
  have hp1_ev : p1 % 2 = 0 := by
    dsimp [p1]; rw [Nat.pow_succ, Nat.mul_comm]; exact Nat.mul_mod_right 2 _
  have hp2 : 2 ^ (M + 2) = 2 * p1 := by dsimp [p1]; rw [Nat.pow_succ]; ring
  have hp3 : 2 ^ (M + 3) = 4 * p1 := by
    simpa [p1, show (2 ^ 2 : ℕ) = 4 by decide] using pow_split_coeff (M + 3) (M + 1) 2 (by omega)
  have hp5 : 2 ^ (M + 5) = 16 * p1 := by
    simpa [p1, show (2 ^ 4 : ℕ) = 16 by decide] using pow_split_coeff (M + 5) (M + 1) 4 (by omega)
  have hp6 : 2 ^ (M + 6) = 32 * p1 := by
    simpa [p1, show (2 ^ 5 : ℕ) = 32 by decide] using pow_split_coeff (M + 6) (M + 1) 5 (by omega)
  have hp7 : 2 ^ (M + 7) = 64 * p1 := by
    simpa [p1, show (2 ^ 6 : ℕ) = 64 by decide] using pow_split_coeff (M + 7) (M + 1) 6 (by omega)
  have hp9 : 2 ^ (M + 9) = 256 * p1 := by
    simpa [p1, show (2 ^ 8 : ℕ) = 256 by decide] using pow_split_coeff (M + 9) (M + 1) 8 (by omega)
  have hc0_eq : 13 * 2 ^ (M + 3) - 1 = 52 * p1 - 1 := by rw [hp3]; omega
  have hc0_pos : 1 ≤ 13 * 2 ^ (M + 3) - 1 := by omega
  have hc0_odd : (13 * 2 ^ (M + 3) - 1) % 2 = 1 := by rw [hc0_eq]; omega
  have hc0_lt : 13 * 2 ^ (M + 3) - 1 < 2 ^ (M + 7) := by rw [hc0_eq, hp7]; omega
  have ht0_disj : DisjointTape (risingTopLoop2Tape M) :=
    ⟨hc0_pos, hc0_odd, by omega, by decide, by decide, hc0_lt, trivial⟩
  have hev0_gt : 2 ^ M < (risingTopLoop2Tape M).eval := by
    have hpM : 2 ^ M < 2 ^ (M + 7) := Nat.pow_lt_pow_right (by decide) (by omega)
    have hev : (risingTopLoop2Tape M).eval = (13 * 2 ^ (M + 3) - 1) + 2 ^ (M + 7) := by
      unfold risingTopLoop2Tape ClusterTape.eval; simp [evalCells]
    omega
  -- Step 1: c0 = 52*p1 - 1 ↦ 28*p1 - 1, gap M+7 ↦ M+6, c1 = 1 ↦ 5 (`q = 2`)
  have h1 : (risingTopLoop2Tape M).stepReSeparate =
      ClusterTape.mk (7 * 2 ^ (M + 2) - 1) [(M + 6, 5)] := by
    set op0 := 2 * 2 ^ (M + 6) + (7 * 2 ^ (M + 2) - 1)
    have hop0_odd : op0 % 2 = 1 := by
      dsimp [op0]; rw [hp6, hp2]; omega
    have hm1 : 3 * (13 * 2 ^ (M + 3) - 1) + 1 = 2 ^ 1 * op0 := by
      dsimp [op0]; rw [hp6, hp2, hp3]; omega
    have hr1_lt : 7 * 2 ^ (M + 2) - 1 < 2 ^ (M + 6) := by
      rw [hp6, hp2]; omega
    have hq1 : op0 / 2 ^ (M + 7 - 1) = 2 := by
      have hg : M + 7 - 1 = M + 6 := by omega
      have hp : 0 < 2 ^ (M + 6) := Nat.one_le_pow _ _ (by decide)
      rw [hg]
      dsimp [op0]
      rw [Nat.add_comm (2 * 2 ^ (M + 6)) _, Nat.mul_comm 2 (2 ^ (M + 6)),
        Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hr1_lt, Nat.zero_add]
    have hr1 : op0 % 2 ^ (M + 7 - 1) = 7 * 2 ^ (M + 2) - 1 := by
      have hg : M + 7 - 1 = M + 6 := by omega
      rw [hg]
      dsimp [op0]
      rw [Nat.add_comm (2 * 2 ^ (M + 6)) _, Nat.mul_comm 2 (2 ^ (M + 6)),
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr1_lt]
    have hm1' : 3 * 1 + 2 = 2 ^ 0 * 5 := by decide
    unfold risingTopLoop2Tape
    have hres := stepReSeparate_single (13 * 2 ^ (M + 3) - 1) (M + 7) 1 1 op0 2
      (7 * 2 ^ (M + 2) - 1) 0 5
      (by rw [hm1]; exact val2_two_pow_mul_odd_50 1 op0 hop0_odd)
      (by rw [hm1]; exact oddPart_two_pow_mul_odd_62 1 op0 hop0_odd)
      (by omega) hq1 hr1
      (by rw [hm1']; exact val2_two_pow_mul_odd_50 0 5 (by decide))
      (by rw [hm1']; exact oddPart_two_pow_mul_odd_62 0 5 (by decide))
    simpa [show M + 7 - 1 + 0 = M + 6 by omega] using hres
  -- Step 2: c0 = 14*p1 - 1 ↦ 5*p1 - 1, gap M+6 ↦ M+9, c1 = 5 ↦ 1 (`q = 1`)
  have h2 : (ClusterTape.mk (7 * 2 ^ (M + 2) - 1) [(M + 6, 5)]).stepReSeparate =
      ClusterTape.mk (5 * 2 ^ (M + 1) - 1) [(M + 9, 1)] := by
    set op1 := 2 ^ (M + 5) + (5 * 2 ^ (M + 1) - 1)
    have hop1_odd : op1 % 2 = 1 := by
      dsimp [op1, p1] at hp5 ⊢; rw [hp5]; omega
    have hm2 : 3 * (7 * 2 ^ (M + 2) - 1) + 1 = 2 ^ 1 * op1 := by
      dsimp [op1, p1] at hp5 hp2 ⊢; rw [hp5, hp2]; omega
    have hr2_lt : 5 * 2 ^ (M + 1) - 1 < 2 ^ (M + 5) := by
      dsimp [p1] at hp5 ⊢; rw [hp5]; omega
    have hq2 : op1 / 2 ^ (M + 6 - 1) = 1 := by
      have hg : M + 6 - 1 = M + 5 := by omega
      have hp : 0 < 2 ^ (M + 5) := Nat.one_le_pow _ _ (by decide)
      rw [hg]
      dsimp [op1]
      rw [Nat.add_comm (2 ^ (M + 5)) _, Nat.add_div_right _ hp, Nat.div_eq_of_lt hr2_lt]
    have hr2 : op1 % 2 ^ (M + 6 - 1) = 5 * 2 ^ (M + 1) - 1 := by
      have hg : M + 6 - 1 = M + 5 := by omega
      rw [hg]
      dsimp [op1]
      rw [Nat.add_comm (2 ^ (M + 5)) _, Nat.add_mod_right, Nat.mod_eq_of_lt hr2_lt]
    have hm2' : 3 * 5 + 1 = 2 ^ 4 * 1 := by decide
    have hres := stepReSeparate_single (7 * 2 ^ (M + 2) - 1) (M + 6) 5 1 op1 1
      (5 * 2 ^ (M + 1) - 1) 4 1
      (by rw [hm2]; exact val2_two_pow_mul_odd_50 1 op1 hop1_odd)
      (by rw [hm2]; exact oddPart_two_pow_mul_odd_62 1 op1 hop1_odd)
      (by omega) hq2 hr2
      (by rw [hm2']; exact val2_two_pow_mul_odd_50 4 1 (by decide))
      (by rw [hm2']; exact oddPart_two_pow_mul_odd_62 4 1 (by decide))
    simpa [show M + 6 - 1 + 4 = M + 9 by omega] using hres
  have h1_ev : (risingTopLoop2Tape M).eval < (risingTopLoop2Tape M).stepReSeparate.eval := by
    rw [h1]
    have he0 : (risingTopLoop2Tape M).eval = (13 * 2 ^ (M + 3) - 1) + 2 ^ (M + 7) := by
      unfold risingTopLoop2Tape ClusterTape.eval; simp [evalCells]
    have he1 : (ClusterTape.mk (7 * 2 ^ (M + 2) - 1) [(M + 6, 5)]).eval =
        (7 * 2 ^ (M + 2) - 1) + 2 ^ (M + 6) * 5 := by
      unfold ClusterTape.eval; simp [evalCells]
    rw [he0, he1, hp7, hp6, hp3, hp2]
    omega
  have h2_ev : (risingTopLoop2Tape M).stepReSeparate.eval <
      (risingTopLoop2Tape M).stepReSeparate.stepReSeparate.eval := by
    rw [h1, h2]
    have he1 : (ClusterTape.mk (7 * 2 ^ (M + 2) - 1) [(M + 6, 5)]).eval =
        (7 * 2 ^ (M + 2) - 1) + 2 ^ (M + 6) * 5 := by
      unfold ClusterTape.eval; simp [evalCells]
    have he2 : (ClusterTape.mk (5 * 2 ^ (M + 1) - 1) [(M + 9, 1)]).eval =
        (5 * 2 ^ (M + 1) - 1) + 2 ^ (M + 9) := by
      unfold ClusterTape.eval; simp [evalCells]
    rw [he1, he2, hp9, hp6, hp2]
    change (7 * (2 * p1) - 1) + (32 * p1) * 5 < (5 * p1 - 1) + 256 * p1
    omega
  refine ⟨ht0_disj, hev0_gt, rfl, ?_, ?_, rfl, ?_, h1_ev, h2_ev, ?_⟩
  · rw [h1]; rfl
  · rw [h1, h2]; rfl
  · rw [h1, h2]; rfl
  · rw [h1, h2]
    simp only [risingTopLoop2Tape, ClusterTape.gapSum, gapSumCells, Nat.add_zero]

/-! ## 3. Part 2: Exact 3-step `(cells.length, topCell, gapSum)` closed loop on `ℕ` -/

/-- Exact quotient `(2^(18*m) - 1) / 27`. -/
def q27 (m : ℕ) : ℕ := (2 ^ (18 * m) - 1) / 27

private theorem twenty_seven_dvd_two_pow_18_mul :
    ∀ m : ℕ, 27 ∣ (2 ^ (18 * m) - 1)
  | 0 => by decide
  | m + 1 => by
    obtain ⟨q, hq⟩ := twenty_seven_dvd_two_pow_18_mul m
    have hpow : 1 ≤ 2 ^ (18 * m) := Nat.one_le_pow _ _ (by decide)
    have hpow18 : 2 ^ 18 - 1 = 27 * 9709 := by decide
    refine ⟨2 ^ 18 * q + 9709, ?_⟩
    have hsplit : 2 ^ (18 * (m + 1)) - 1 =
        2 ^ 18 * (2 ^ (18 * m) - 1) + (2 ^ 18 - 1) := by
      rw [show 18 * (m + 1) = 18 + 18 * m by omega, Nat.pow_add]
      have hp18 : 1 ≤ 2 ^ 18 := by decide
      omega
    rw [hsplit, hq, hpow18]
    ring

private theorem q27_spec (m : ℕ) : 27 * q27 m + 1 = 2 ^ (18 * m) := by
  have hdvd := twenty_seven_dvd_two_pow_18_mul m
  have hp : 1 ≤ 2 ^ (18 * m) := Nat.one_le_pow _ _ (by decide)
  have hmul : 27 * q27 m = 2 ^ (18 * m) - 1 := Nat.mul_div_cancel' hdvd
  omega

private theorem mod32_inv27 : ∀ r < 32, (27 * r + 1) % 32 = 0 → r = 13 := by decide

private theorem q27_mod32 (m : ℕ) (hm : 1 ≤ m) : q27 m % 32 = 13 := by
  apply mod32_inv27 (q27 m % 32) (Nat.mod_lt _ (by decide))
  have h18m : 18 * m = 5 + (18 * m - 5) := by omega
  have h32 : 2 ^ (18 * m) % 32 = 0 := by
    rw [h18m, Nat.pow_add, show (2 ^ 5 : ℕ) = 32 by decide]
    exact Nat.mul_mod_right 32 _
  have hspec := q27_spec m
  have hm1 : (27 * q27 m + 1) % 32 = 0 := by rw [hspec, h32]
  have hm2 : (27 * (q27 m % 32) + 1) % 32 = (27 * q27 m + 1) % 32 := by
    simp [Nat.add_mod, Nat.mul_mod]
  omega

private theorem sumSyracuseVal_three_eq (x : ℕ) :
    sumSyracuseVal 3 x =
      syracuseVal x + syracuseVal (syracuseStep x) +
        syracuseVal (syracuseStep (syracuseStep x)) := by
  have h0 : iterSyracuse 0 x = x := rfl
  have h1 : iterSyracuse 1 x = syracuseStep x := rfl
  have h2 : iterSyracuse 2 x = syracuseStep (syracuseStep x) := rfl
  change sumBelow (fun i => syracuseVal (iterSyracuse i x)) 3 = _
  simp only [sumBelow]
  rw [h0, h1, h2, Nat.zero_add]

/-- Closed 3-step `(cells.length, topCell, gapSum)` periodic tape family `loopTopGapTape m` (`m ≥ 1`):
`c0 = 5 * q27 m`, gap `18 * m`, `topCell = 1`. -/
def loopTopGapTape (m : ℕ) : ClusterTape :=
  ClusterTape.mk (5 * q27 m) [(18 * m, 1)]

theorem loopTopGapTape_spec (m : ℕ) (hm : 1 ≤ m) :
    let t0 := loopTopGapTape m
    let t3 := iterReSeparate 3 t0
    DisjointTape t0 ∧
    2 ^ (18 * m) < t0.eval ∧
    t0.cells.length = 1 ∧
    t3.cells.length = 1 ∧
    t3.topCell = t0.topCell ∧ t0.topCell = 1 ∧
    t3.gapSum = t0.gapSum ∧ t0.gapSum = 18 * m ∧
    sumSyracuseVal 3 t0.eval = 5 ∧
    sumTopCarryVal 3 t0 = 5 ∧
    3 ^ 3 < 2 ^ 5 ∧
    t3 = ClusterTape.mk 1 [(18 * m, 1)] ∧
    t3.eval < t0.eval := by
  have h32 := q27_mod32 m hm
  set K := q27 m / 32
  have hQ_eq : q27 m = 32 * K + 13 := by
    have := Nat.div_add_mod (q27 m) 32
    omega
  have hspec := q27_spec m
  have hc0_pos : 1 ≤ 5 * q27 m := by omega
  have hc0_odd : (5 * q27 m) % 2 = 1 := by omega
  have hc0_lt : 5 * q27 m < 2 ^ (18 * m) := by omega
  have ht0_disj : DisjointTape (loopTopGapTape m) :=
    ⟨hc0_pos, hc0_odd, by omega, by decide, by decide, hc0_lt, trivial⟩
  have hev_gt : 2 ^ (18 * m) < (loopTopGapTape m).eval := by
    have hev : (loopTopGapTape m).eval = 5 * q27 m + 2 ^ (18 * m) := by
      unfold loopTopGapTape ClusterTape.eval; simp [evalCells]
    omega
  have hp2_18 : 2 ^ (18 * m) = 4 * 2 ^ (18 * m - 2) := by
    simpa [show (2 ^ 2 : ℕ) = 4 by decide] using
      pow_split_coeff (18 * m) (18 * m - 2) 2 (by omega)
  have hp4_18 : 2 ^ (18 * m) = 16 * 2 ^ (18 * m - 4) := by
    simpa [show (2 ^ 4 : ℕ) = 16 by decide] using
      pow_split_coeff (18 * m) (18 * m - 4) 4 (by omega)
  have hpow4_ev : 2 ^ (18 * m - 4) % 2 = 0 := by
    have hpow := pow_split_coeff (18 * m - 4) (18 * m - 5) 1 (by omega)
    rw [hpow, pow_one]; exact Nat.mul_mod_right 2 _
  -- Step 1: c0 = 5*(32*K+13) ↦ op0 = 120*K + 49, v0 = 2, q = 0, w = 0, c1 = 3, g = 18*m - 2
  set r0 := 120 * K + 49
  have hr0_odd : r0 % 2 = 1 := by dsimp [r0]; omega
  have hr0_lt : r0 < 2 ^ (18 * m - 2) := by
    have h1 : 4 * r0 = 15 * q27 m + 1 := by dsimp [r0]; omega
    omega
  have h1 : (loopTopGapTape m).stepReSeparate = ClusterTape.mk r0 [(18 * m - 2, 3)] := by
    have hm1 : 3 * (5 * q27 m) + 1 = 2 ^ 2 * r0 := by dsimp [r0]; omega
    have hm1' : 3 * 1 + 0 = 2 ^ 0 * 3 := by decide
    have hq0 : r0 / 2 ^ (18 * m - 2) = 0 := Nat.div_eq_of_lt hr0_lt
    have hmod0 : r0 % 2 ^ (18 * m - 2) = r0 := Nat.mod_eq_of_lt hr0_lt
    unfold loopTopGapTape
    have hres := stepReSeparate_single (5 * q27 m) (18 * m) 1 2 r0 0 r0 0 3
      (by rw [hm1]; exact val2_two_pow_mul_odd_50 2 r0 hr0_odd)
      (by rw [hm1]; exact oddPart_two_pow_mul_odd_62 2 r0 hr0_odd)
      (by omega) (by simpa using hq0) (by simpa using hmod0)
      (by rw [hm1']; exact val2_two_pow_mul_odd_50 0 3 (by decide))
      (by rw [hm1']; exact oddPart_two_pow_mul_odd_62 0 3 (by decide))
    simpa [Nat.add_zero] using hres
  -- Step 2: r0 = 120*K + 49 ↦ op1 = 2^(18*m - 4) + (36*K + 15), v1 = 2, q = 1, w = 1, c1 = 5, g = 18*m - 3
  set r1 := 36 * K + 15
  set op1 := 2 ^ (18 * m - 4) + r1
  have hop1_odd : op1 % 2 = 1 := by dsimp [op1, r1]; omega
  have hr1_lt : r1 < 2 ^ (18 * m - 4) := by
    have h16 : 16 * r1 = 18 * q27 m + 6 := by dsimp [r1]; omega
    omega
  have hm2 : 3 * r0 + 1 = 2 ^ 2 * op1 := by
    have h16 : 16 * r1 = 18 * q27 m + 6 := by dsimp [r1]; omega
    have h16op : 16 * op1 = 2 ^ (18 * m) + 16 * r1 := by rw [hp4_18]; dsimp [op1]; ring
    have h12r : 4 * (3 * r0 + 1) = 45 * q27 m + 7 := by dsimp [r0]; omega
    omega
  have h2 : (ClusterTape.mk r0 [(18 * m - 2, 3)]).stepReSeparate =
      ClusterTape.mk r1 [(18 * m - 3, 5)] := by
    have hg_eq : 18 * m - 2 - 2 = 18 * m - 4 := by omega
    have hpow4_pos : 0 < 2 ^ (18 * m - 4) := Nat.one_le_pow _ _ (by decide)
    have hq1 : op1 / 2 ^ (18 * m - 2 - 2) = 1 := by
      rw [hg_eq]
      dsimp [op1]
      rw [Nat.add_comm (2 ^ (18 * m - 4)) r1, Nat.add_div_right _ hpow4_pos, Nat.div_eq_of_lt hr1_lt]
    have hmod1 : op1 % 2 ^ (18 * m - 2 - 2) = r1 := by
      rw [hg_eq]
      dsimp [op1]
      rw [Nat.add_comm (2 ^ (18 * m - 4)) r1, Nat.add_mod_right, Nat.mod_eq_of_lt hr1_lt]
    have hm2' : 3 * 3 + 1 = 2 ^ 1 * 5 := by decide
    have hres := stepReSeparate_single r0 (18 * m - 2) 3 2 op1 1 r1 1 5
      (by rw [hm2]; exact val2_two_pow_mul_odd_50 2 op1 hop1_odd)
      (by rw [hm2]; exact oddPart_two_pow_mul_odd_62 2 op1 hop1_odd)
      (by omega) hq1 hmod1
      (by rw [hm2']; exact val2_two_pow_mul_odd_50 1 5 (by decide))
      (by rw [hm2']; exact oddPart_two_pow_mul_odd_62 1 5 (by decide))
    simpa [show 18 * m - 2 - 2 + 1 = 18 * m - 3 by omega] using hres
  -- Step 3: r1 = 36*K + 15 ↦ op2 = 2^(18*m - 4) + 1, v2 = 1, q = 1, w = 4, c1 = 1, g = 18*m
  set op2 := 2 ^ (18 * m - 4) + 1
  have hop2_odd : op2 % 2 = 1 := by dsimp [op2]; omega
  have h1_lt : 1 < 2 ^ (18 * m - 4) := by
    have : 2 ≤ 2 ^ (18 * m - 4) := Nat.le_self_pow (by omega) 2
    omega
  have hm3 : 3 * r1 + 1 = 2 ^ 1 * op2 := by
    have h8r : 8 * (3 * r1 + 1) = 27 * q27 m + 17 := by dsimp [r1]; omega
    have h8op : 8 * (2 * op2) = 16 * 2 ^ (18 * m - 4) + 16 := by dsimp [op2]; ring
    rw [← hp4_18] at h8op
    omega
  have h3 : (ClusterTape.mk r1 [(18 * m - 3, 5)]).stepReSeparate =
      ClusterTape.mk 1 [(18 * m, 1)] := by
    have hg_eq : 18 * m - 3 - 1 = 18 * m - 4 := by omega
    have hpow4_pos : 0 < 2 ^ (18 * m - 4) := Nat.one_le_pow _ _ (by decide)
    have hq2 : op2 / 2 ^ (18 * m - 3 - 1) = 1 := by
      rw [hg_eq]
      dsimp [op2]
      rw [Nat.add_comm (2 ^ (18 * m - 4)) 1, Nat.add_div_right _ hpow4_pos, Nat.div_eq_of_lt h1_lt]
    have hmod2 : op2 % 2 ^ (18 * m - 3 - 1) = 1 := by
      rw [hg_eq]
      dsimp [op2]
      rw [Nat.add_comm (2 ^ (18 * m - 4)) 1, Nat.add_mod_right, Nat.mod_eq_of_lt h1_lt]
    have hm3' : 3 * 5 + 1 = 2 ^ 4 * 1 := by decide
    have hres := stepReSeparate_single r1 (18 * m - 3) 5 1 op2 1 1 4 1
      (by rw [hm3]; exact val2_two_pow_mul_odd_50 1 op2 hop2_odd)
      (by rw [hm3]; exact oddPart_two_pow_mul_odd_62 1 op2 hop2_odd)
      (by omega) hq2 hmod2
      (by rw [hm3']; exact val2_two_pow_mul_odd_50 4 1 (by decide))
      (by rw [hm3']; exact oddPart_two_pow_mul_odd_62 4 1 (by decide))
    simpa [show 18 * m - 3 - 1 + 4 = 18 * m by omega] using hres
  have ht3_eq : iterReSeparate 3 (loopTopGapTape m) = ClusterTape.mk 1 [(18 * m, 1)] := by
    change (loopTopGapTape m).stepReSeparate.stepReSeparate.stepReSeparate = _
    rw [h1, h2, h3]
  have hS3 : sumSyracuseVal 3 (loopTopGapTape m).eval = 5 := by
    have hs1 := stepReSeparate_sound (loopTopGapTape m) ht0_disj
    have hs2 := stepReSeparate_sound (loopTopGapTape m).stepReSeparate hs1.2.2.1
    have hs3 := stepReSeparate_sound (loopTopGapTape m).stepReSeparate.stepReSeparate hs2.2.2.1
    have hv0 : syracuseVal (loopTopGapTape m).eval = 2 := by
      rw [hs1.1]
      unfold loopTopGapTape stepCellsMul3AddQ
      have hm1 : 3 * (5 * q27 m) + 1 = 2 ^ 2 * r0 := by dsimp [r0]; omega
      have hv_eq : val2 (3 * (5 * q27 m) + 1) = 2 := by
        rw [hm1]; exact val2_two_pow_mul_odd_50 2 r0 hr0_odd
      simp only [hv_eq, show ¬ (18 * m < 2) by omega, ↓reduceIte, show (2 : ℕ) ≠ 18 * m by omega]
    have hv1 : syracuseVal (loopTopGapTape m).stepReSeparate.eval = 2 := by
      rw [hs2.1, h1]
      unfold stepCellsMul3AddQ
      have hv_eq : val2 (3 * r0 + 1) = 2 := by
        rw [hm2]; exact val2_two_pow_mul_odd_50 2 op1 hop1_odd
      simp only [hv_eq, show ¬ (18 * m - 2 < 2) by omega, ↓reduceIte,
        show (2 : ℕ) ≠ 18 * m - 2 by omega]
    have hv2 : syracuseVal (loopTopGapTape m).stepReSeparate.stepReSeparate.eval = 1 := by
      rw [hs3.1, h1, h2]
      unfold stepCellsMul3AddQ
      have hv_eq : val2 (3 * r1 + 1) = 1 := by
        rw [hm3]; exact val2_two_pow_mul_odd_50 1 op2 hop2_odd
      simp only [hv_eq, show ¬ (18 * m - 3 < 1) by omega, ↓reduceIte,
        show (1 : ℕ) ≠ 18 * m - 3 by omega]
    rw [sumSyracuseVal_three_eq, hv0, hs1.2.1, hv1, hs2.2.1, hv2]
  have htel := iterReSeparate_gapSum_telescopes (loopTopGapTape m) ht0_disj 3
    (by rw [ht3_eq]; rfl)
  have hgap_eq : (iterReSeparate 3 (loopTopGapTape m)).gapSum = (loopTopGapTape m).gapSum := by
    rw [ht3_eq]; rfl
  have hW3 : sumTopCarryVal 3 (loopTopGapTape m) = 5 := by omega
  have hlt_eval : (iterReSeparate 3 (loopTopGapTape m)).eval < (loopTopGapTape m).eval := by
    rw [ht3_eq]
    have hl : (ClusterTape.mk 1 [(18 * m, 1)]).eval = 1 + 2 ^ (18 * m) := by
      unfold ClusterTape.eval; simp [evalCells]
    have hr : (loopTopGapTape m).eval = 5 * q27 m + 2 ^ (18 * m) := by
      unfold loopTopGapTape ClusterTape.eval; simp [evalCells]
    rw [hl, hr]
    omega
  refine ⟨ht0_disj, hev_gt, rfl, ?_, ?_, rfl, hgap_eq, rfl, hS3, hW3, by decide, ht3_eq, hlt_eval⟩
  · rw [ht3_eq]; rfl
  · rw [ht3_eq]; rfl

/-! ## 4. Main Barrier Theorem (`B-50`) & `> 2^27` Non-Vacuity -/

/-- **Barrier `B-50`: Non-Absorbing Periodic `(cells.length, topCell, gapSum)` Traps on `ℕ`
(`periodic_top_and_gapSum_nonabsorbing_barrier`):**
Above every floor `2 ^ M`, genuine `ℕ` `ClusterSymTape`s (`totalVarCount = 0`) realize:
1. A strictly rising `2`-step non-absorbing trajectory returning to `topCell = 1` with `cells.length = 1`;
2. An exact `3`-step non-absorbing trajectory returning simultaneously to `cells.length = 1`,
   `topCell = 1`, and `gapSum = 18 * (M + 2)` with `W = S = 5` and `3 ^ 3 < 2 ^ 5`. -/
theorem periodic_top_and_gapSum_nonabsorbing_barrier (M : ℕ) :
    (∃ st0 : ClusterSymTape,
      st0.Valid ∧ st0.totalVarCount = 0 ∧ st0.tape.cells.length = 1 ∧
      2 ^ M < st0.tape.eval ∧
      (iterReSeparate 2 st0.tape).cells.length = 1 ∧
      (iterReSeparate 2 st0.tape).topCell = st0.tape.topCell ∧
      st0.tape.eval < st0.tape.stepReSeparate.eval ∧
      st0.tape.stepReSeparate.eval < (iterReSeparate 2 st0.tape).eval) ∧
    (∃ t0 : ClusterTape,
      DisjointTape t0 ∧ t0.cells.length = 1 ∧ 2 ^ M < t0.eval ∧
      (iterReSeparate 3 t0).cells.length = t0.cells.length ∧
      (iterReSeparate 3 t0).topCell = t0.topCell ∧
      (iterReSeparate 3 t0).gapSum = t0.gapSum ∧
      sumTopCarryVal 3 t0 = sumSyracuseVal 3 t0.eval ∧
      sumSyracuseVal 3 t0.eval = 5 ∧
      3 ^ 3 < 2 ^ 5) := by
  obtain ⟨ht0_disj, hev0_gt, hlen0, _, hlen2, htop0, htop2, hev1, hev2, _⟩ := risingTopLoop2Tape_spec M
  set st0 := toFixSymTape (risingTopLoop2Tape M)
  have hst_val : st0.Valid := toFixSymTape_valid ht0_disj
  have hvar0 : st0.totalVarCount = 0 := toFixSymTape_totalVarCount (risingTopLoop2Tape M)
  obtain ⟨hd2, hev2_gt, hlen2_0, hlen2_3, htop_eq2, _, hgap_eq2, _, hS2, hW2, _, _, _⟩ :=
    loopTopGapTape_spec (M + 2) (by omega)
  have hpowM : 2 ^ M < 2 ^ (18 * (M + 2)) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hiter2_top : (iterReSeparate 2 st0.tape).topCell = st0.tape.topCell := by
    change (risingTopLoop2Tape M).stepReSeparate.stepReSeparate.topCell = (risingTopLoop2Tape M).topCell
    rw [htop2, htop0]
  have hiter2_len : (iterReSeparate 2 st0.tape).cells.length = 1 := hlen2
  have hiter2_lt : st0.tape.stepReSeparate.eval < (iterReSeparate 2 st0.tape).eval := hev2
  refine ⟨⟨st0, hst_val, hvar0, hlen0, hev0_gt, hiter2_len, hiter2_top, hev1, hiter2_lt⟩,
    ⟨loopTopGapTape (M + 2), hd2, hlen2_0, lt_trans hpowM hev2_gt, ?_, htop_eq2, hgap_eq2, ?_, hS2,
      by decide⟩⟩
  · rw [hlen2_3, hlen2_0]
  · omega

/-- Explicit `> 2^27` non-vacuity for both halves of `B-50` (`M = 28`). -/
example :
    2 ^ 27 < (risingTopLoop2Tape 28).eval ∧
    2 ^ 27 < (loopTopGapTape 2).eval ∧
    iterReSeparate 3 (loopTopGapTape 2) = ClusterTape.mk 1 [(36, 1)] := by
  obtain ⟨_, h28, _⟩ := risingTopLoop2Tape_spec 28
  obtain ⟨_, h36, _, _, _, _, _, _, _, _, _, ht3, _⟩ := loopTopGapTape_spec 2 (by decide)
  have hp1 : 2 ^ 27 < 2 ^ 28 := Nat.pow_lt_pow_right (by decide) (by decide)
  have hp2 : 2 ^ 27 < 2 ^ (18 * 2) := Nat.pow_lt_pow_right (by decide) (by decide)
  exact ⟨lt_trans hp1 h28, lt_trans hp2 h36, ht3⟩

#print axioms risingTopLoop2Tape_spec
#print axioms loopTopGapTape_spec
#print axioms periodic_top_and_gapSum_nonabsorbing_barrier

end CollatzSynthesis.PeriodicTopGapLoopBarrier
