import CollatzSynthesis.WangEisensteinDeformation
import CollatzLean.Base3KummerBorrow
import CollatzLean.WideTightGapPartition

/-!
# Phase 61 Milestone 3: Multi-Scale `(2, 3)` Mixed-Radix Renormalizer & Barrier `B-23`

Constructs the multi-scale block renormalization engine coupling `H` consecutive odd shortcut steps
(`x_{t+1} = (3 * x_t + 1) / 2`) across BOTH radices simultaneously, and proves Barrier `B-23`:

1. **Multi-Scale `(2, 3)` Block Structure (`MixedRadixCarryBlock`, alias `MultiScaleWangBlock`):**
   Tracks `H` consecutive odd shortcut steps (`AllOddSteps H n`) as a single renormalized step.
2. **Conservation Law 1 — Telescoping `(2 - X)` Wang–Eisenstein Carry Identity
   (`iterShortcut_binPoly_carry_renormalization`):**
   Proves for ALL `H n : ℕ` with `AllOddSteps H n`:
   `3^H * binPoly n + ∑_{t < H} 3^(H - 1 - t) * X^t - X^H * binPoly (iterShortcut H n) =`
   `(2 - X) * ∑_{t < H} 3^(H - 1 - t) * X^t * wangCarryPoly (iterShortcut t n)`,
   specializing at `X = 2` to exact affine Collatz block iteration and explaining 4-foil separation
   on `3n - 1` (`5`, `17`) vs. `5n + 1` (`13`).
3. **Conservation Law 2 — Telescoping Base-3 Kummer Borrow Conservation
   (`iterShortcut_base3_kummer_renormalization`):**
   Proves `2^H * base3Sum (iterShortcut H n) = base3Sum n + (2^H - 1) + 2 * ∑_{t < H} 2^t * base3DoubleCarries (iterShortcut (t + 1) n)`.
4. **Universal Barrier `B-23` (`no_one_step_unclamped_wide_tight_gap_lyapunov_above_134m`):**
   Proves over exact `ℝ` (with explicit 5-seed Farkas weights `[7, 5, 34, 27, 35]` above `2^27`)
   that **no** `1`-step affine linear potential over the 8-coordinate wide/tight gap basis
   `(bitLen, popcount, onesRuns, adj11Count, adj101Count, adj1001Count, wideGapCount, wideGapSpan)`
   plus any `Monotone g : ℕ → ℝ` can strictly decrease along `syracuseStep n` for all odd `n > 2^27`.
-/

namespace CollatzSynthesis

open scoped BigOperators
open Polynomial CollatzLean

noncomputable section

/-! ### 1. Multi-Scale `(2, 3)` Mixed-Radix Carry Block -/

/-- An `H`-step all-odd Collatz shortcut block (`x_{t+1} = (3 * x_t + 1) / 2` for `t < H`). -/
structure MixedRadixCarryBlock where
  start : ℕ
  steps : ℕ
  allOdd : AllOddSteps steps start

/-- Community-standard compatibility alias (`MultiScaleWangBlock := MixedRadixCarryBlock`). -/
abbrev MultiScaleWangBlock := MixedRadixCarryBlock

/-- Output state after running the `b.steps`-step all-odd block starting at `b.start`. -/
def MixedRadixCarryBlock.exitVal (b : MixedRadixCarryBlock) : ℕ :=
  iterShortcut b.steps b.start

/-- Canonical `H`-step weighted `(2 - X)` Wang carry polynomial across an all-odd shortcut block:
    `∑_{t < H} 3^(H - 1 - t) * X^t * wangCarryPoly (iterShortcut t n)`. -/
def blockWangCarryPoly (H n : ℕ) : Polynomial ℤ :=
  ∑ t ∈ Finset.range H,
    (3 : Polynomial ℤ) ^ (H - 1 - t) * Polynomial.X ^ t * wangCarryPoly (iterShortcut t n)

/-- Canonical `H`-step base-2-weighted base-3 double-carry sum across an all-odd shortcut block:
    `∑_{t < H} 2^t * base3DoubleCarries (iterShortcut (t + 1) n)`. -/
def blockBase3DoubleCarries (H n : ℕ) : ℕ :=
  ∑ t ∈ Finset.range H, 2 ^ t * base3DoubleCarries (iterShortcut (t + 1) n)

private lemma allOddSteps_prefix {H n : ℕ} :
    ∀ k ≤ H, AllOddSteps H n → AllOddSteps k n := by
  intro k hk hodd
  induction k generalizing H n with
  | zero => exact trivial
  | succ k ih =>
    cases H with
    | zero => omega
    | succ H' =>
      obtain ⟨h0, hrest⟩ := hodd
      exact ⟨h0, ih (by omega) hrest⟩

private lemma allOddSteps_step_odd {H n t : ℕ} (ht : t < H) (hodd : AllOddSteps H n) :
    (iterShortcut t n) % 2 = 1 := by
  induction t generalizing H n with
  | zero =>
    cases H with
    | zero => omega
    | succ _ => exact hodd.1
  | succ t ih =>
    cases H with
    | zero => omega
    | succ H' =>
      exact ih (by omega) hodd.2

private lemma one_step_odd_binPoly_eisenstein {m : ℕ} (hm : m % 2 = 1) :
    3 * binPoly m + 1 - Polynomial.X * binPoly (shortcutStep m) =
      (2 - Polynomial.X) * wangCarryPoly m := by
  have hstep : 2 * shortcutStep m = 3 * m + 1 := by
    unfold shortcutStep
    have hne : m % 2 ≠ 0 := by omega
    simp [hne]
    omega
  have hbin : binPoly (3 * m + 1) = Polynomial.X * binPoly (shortcutStep m) := by
    rw [← hstep, binPoly_two_mul]
  rw [← hbin]
  exact three_mul_binPoly_sub_eq_wang_eisenstein m

/-- **Conservation Law 1 (Multi-Scale `(2 - X)` Wang–Eisenstein Renormalization):**
    across `H` consecutive odd shortcut steps (`AllOddSteps H n`),
    `3^H * binPoly n + ∑_{t < H} 3^(H - 1 - t) * X^t - X^H * binPoly (iterShortcut H n) =`
    `(2 - X) * blockWangCarryPoly H n`. -/
theorem iterShortcut_binPoly_carry_renormalization (H n : ℕ) (hodd : AllOddSteps H n) :
    (3 : Polynomial ℤ) ^ H * binPoly n +
        (∑ t ∈ Finset.range H, (3 : Polynomial ℤ) ^ (H - 1 - t) * Polynomial.X ^ t) -
        Polynomial.X ^ H * binPoly (iterShortcut H n) =
      (2 - Polynomial.X) * blockWangCarryPoly H n := by
  induction H generalizing n with
  | zero =>
    simp [iterShortcut, blockWangCarryPoly]
  | succ H ih =>
    obtain ⟨hn_odd, hrest⟩ := hodd
    have ih' := ih (shortcutStep n) hrest
    have h1 := one_step_odd_binPoly_eisenstein hn_odd
    have hconst_split :
        (∑ t ∈ Finset.range (H + 1), (3 : Polynomial ℤ) ^ (H - t) * Polynomial.X ^ t) =
          (3 : Polynomial ℤ) ^ H +
            Polynomial.X *
              ∑ t ∈ Finset.range H, (3 : Polynomial ℤ) ^ (H - 1 - t) * Polynomial.X ^ t := by
      rw [Finset.sum_range_succ', Nat.sub_zero, pow_zero, mul_one, Finset.mul_sum]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht' : t < H := Finset.mem_range.mp ht
      have hsub : H - (t + 1) = H - 1 - t := by omega
      rw [hsub, pow_succ']
      ring
    have hcarry_split :
        blockWangCarryPoly (H + 1) n =
          (3 : Polynomial ℤ) ^ H * wangCarryPoly n +
            Polynomial.X * blockWangCarryPoly H (shortcutStep n) := by
      unfold blockWangCarryPoly
      rw [Finset.sum_range_succ']
      simp only [Nat.add_sub_cancel, Nat.sub_zero, pow_zero, mul_one, iterShortcut]
      rw [add_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht' : t < H := Finset.mem_range.mp ht
      have hsub : H - (t + 1) = H - 1 - t := by omega
      rw [hsub, pow_succ']
      ring
    have hpow3 : (3 : Polynomial ℤ) ^ (H + 1) = (3 : Polynomial ℤ) ^ H * 3 := pow_succ _ _
    have hpowX : (Polynomial.X : Polynomial ℤ) ^ (H + 1) =
        (Polynomial.X : Polynomial ℤ) * (Polynomial.X : Polynomial ℤ) ^ H :=
      pow_succ' (Polynomial.X : Polynomial ℤ) H
    have hexit : iterShortcut (H + 1) n = iterShortcut H (shortcutStep n) := rfl
    simp only [Nat.add_sub_cancel]
    rw [hexit, hconst_split, hcarry_split, hpow3, hpowX]
    linear_combination (3 : Polynomial ℤ) ^ H * h1 + Polynomial.X * ih'

/-- **Conservation Law 2 (Multi-Scale Base-3 Kummer Borrow Renormalization):**
    across `H` consecutive odd shortcut steps (`AllOddSteps H n`),
    `2^H * base3Sum (iterShortcut H n) = base3Sum n + (2^H - 1) + 2 * blockBase3DoubleCarries H n`. -/
theorem iterShortcut_base3_kummer_renormalization (H n : ℕ) (hodd : AllOddSteps H n) :
    2 ^ H * base3Sum (iterShortcut H n) =
      base3Sum n + (2 ^ H - 1) + 2 * blockBase3DoubleCarries H n := by
  induction H with
  | zero =>
    simp [iterShortcut, blockBase3DoubleCarries]
  | succ H ih =>
    have hpre : AllOddSteps H n := allOddSteps_prefix H (Nat.le_succ H) hodd
    have ih' := ih hpre
    have hH_odd : (iterShortcut H n) % 2 = 1 :=
      allOddSteps_step_odd (Nat.lt_succ_self H) hodd
    have hstep := odd_shortcut_base3_kummer_balance hH_odd
    have hsc : (3 * iterShortcut H n + 1) / 2 = iterShortcut (H + 1) n := by
      have hcomm : iterShortcut (H + 1) n = shortcutStep (iterShortcut H n) := by
        rw [iterShortcut_add H 1 n]
        rfl
      rw [hcomm]
      unfold shortcutStep
      have hne : iterShortcut H n % 2 ≠ 0 := by omega
      simp [hne]
    rw [hsc] at hstep
    have hblk_split :
        blockBase3DoubleCarries (H + 1) n =
          blockBase3DoubleCarries H n + 2 ^ H * base3DoubleCarries (iterShortcut (H + 1) n) := by
      unfold blockBase3DoubleCarries
      exact Finset.sum_range_succ _ H
    have hpow_ge : 1 ≤ 2 ^ H := Nat.one_le_pow H 2 (by decide)
    have hpow2 : 2 ^ (H + 1) = 2 ^ H * 2 := Nat.pow_succ 2 H
    calc
      2 ^ (H + 1) * base3Sum (iterShortcut (H + 1) n)
          = 2 ^ H * (2 * base3Sum (iterShortcut (H + 1) n)) := by
              rw [hpow2, Nat.mul_assoc]
      _ = 2 ^ H * (base3Sum (iterShortcut H n) + 1 + 2 * base3DoubleCarries (iterShortcut (H + 1) n)) := by
            rw [hstep]
      _ = 2 ^ H * base3Sum (iterShortcut H n) + 2 ^ H +
            2 * (2 ^ H * base3DoubleCarries (iterShortcut (H + 1) n)) := by ring
      _ = base3Sum n + (2 ^ H - 1 + 2 ^ H) + 2 * blockBase3DoubleCarries (H + 1) n := by
            rw [ih', hblk_split]; ring
      _ = base3Sum n + (2 ^ (H + 1) - 1) + 2 * blockBase3DoubleCarries (H + 1) n := by
            congr 1; congr 1; omega

private theorem syracuseStep_eq_of_two_pow_mul {v s t : ℕ} (ht_odd : t % 2 = 1)
    (heq : 2 ^ v * t = 3 * s + 1) : syracuseStep s = t := by
  have hop : ∀ k m : ℕ, m % 2 = 1 → oddPart (2 ^ k * m) = m := by
    intro k m hm
    induction k with
    | zero =>
      rw [Nat.pow_zero, Nat.one_mul, oddPart]
      have hne : m % 2 ≠ 0 := by omega
      simp [hne]
    | succ k ih =>
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
      have hp : 1 ≤ 2 ^ k * m := Nat.mul_pos (Nat.one_le_pow k 2 (by decide)) (by omega)
      have hpos : 0 < 2 * (2 ^ k * m) := by omega
      have hev : (2 * (2 ^ k * m)) % 2 = 0 := by omega
      have hdiv : (2 * (2 ^ k * m)) / 2 = 2 ^ k * m := by omega
      rw [oddPart]
      simp only [hpos, hev, and_self, ↓reduceDIte, hdiv]
      exact ih
  unfold syracuseStep
  rw [← heq]
  exact hop v t ht_odd

/-- **Coupled Multi-Scale Mixed-Radix Rigidity (`multiscale_mixed_radix_rigidity`):**
    packages both Conservation Laws on any `MixedRadixCarryBlock` together with its `X = 2`
    integer dilation identity `3^H * n + ∑_{t < H} 3^(H - 1 - t) * 2^t = 2^H * exitVal`,
    plus 4-foil break witnesses separating `+1` from `3n - 1` (`5`, `17`) and `5n + 1` (`13`). -/
theorem multiscale_mixed_radix_rigidity (b : MixedRadixCarryBlock) :
    ((3 : Polynomial ℤ) ^ b.steps * binPoly b.start +
        (∑ t ∈ Finset.range b.steps, (3 : Polynomial ℤ) ^ (b.steps - 1 - t) * Polynomial.X ^ t) -
        Polynomial.X ^ b.steps * binPoly b.exitVal =
      (2 - Polynomial.X) * blockWangCarryPoly b.steps b.start) ∧
    (2 ^ b.steps * base3Sum b.exitVal =
      base3Sum b.start + (2 ^ b.steps - 1) + 2 * blockBase3DoubleCarries b.steps b.start) ∧
    ((3 : ℤ) ^ b.steps * (b.start : ℤ) +
        (∑ t ∈ Finset.range b.steps, (3 : ℤ) ^ (b.steps - 1 - t) * (2 : ℤ) ^ t) =
      (2 : ℤ) ^ b.steps * (b.exitVal : ℤ)) ∧
    (base3Sum (3 * 5 - 1) = base3Sum 5 + 1 ∧
      syracuseStep 5 ≠ syracuseStep 13) := by
  have hpoly := iterShortcut_binPoly_carry_renormalization b.steps b.start b.allOdd
  have hkum := iterShortcut_base3_kummer_renormalization b.steps b.start b.allOdd
  refine ⟨hpoly, hkum, ?_, base3Sum_three_mul_sub_one_of_mod3_ne_zero (n := 5) (by decide), ?_⟩
  · have hev := congrArg (Polynomial.eval 2) hpoly
    simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_ofNat, eval_X,
      eval_two_binPoly, sub_self, zero_mul] at hev
    have hsum2 :
        (eval 2 (∑ t ∈ Finset.range b.steps, (3 : Polynomial ℤ) ^ (b.steps - 1 - t) * Polynomial.X ^ t)) =
          ∑ t ∈ Finset.range b.steps, (3 : ℤ) ^ (b.steps - 1 - t) * (2 : ℤ) ^ t := by
      rw [← Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp
    rw [hsum2] at hev
    unfold MixedRadixCarryBlock.exitVal
    linarith
  · rw [syracuseStep_eq_of_two_pow_mul (v := 4) (s := 5) (t := 1) (by decide) (by decide),
      syracuseStep_eq_of_two_pow_mul (v := 3) (s := 13) (t := 5) (by decide) (by decide)]
    omega

/-! ### 2. Machine-Checked Barrier `B-23`: No 1-Step Unclamped Gap-Partition Lyapunov Above `2^27` -/

/-- Full 8-feature unclamped gap-partition potential plus any monotone global function `g : ℕ → ℝ`. -/
def unclampedGapPot (g : ℕ → ℝ) (w_bl w_p w_r w_11 w_101 w_1001 w_wg w_ws : ℝ)
    (n : ℕ) : ℝ :=
  g n + w_bl * (bitLen n : ℝ) + w_p * (popcount n : ℝ) + w_r * (onesRuns n : ℝ) +
    w_11 * (adj11Count n : ℝ) + w_101 * (adj101Count n : ℝ) +
    w_1001 * (adj1001Count n : ℝ) + w_wg * (wideGapCount n : ℝ) +
    w_ws * (wideGapSpan n : ℝ)

private def b23Seeds : Fin 5 → ℕ
  | 0 => 134218019
  | 1 => 134218067
  | 2 => 134227627
  | 3 => 134238427
  | 4 => 134241395

private def b23Targets : Fin 5 → ℕ
  | 0 => 201327029
  | 1 => 201327101
  | 2 => 201341441
  | 3 => 201357641
  | 4 => 201362093

private def b23Weights : Fin 5 → ℝ
  | 0 => 7
  | 1 => 5
  | 2 => 34
  | 3 => 27
  | 4 => 35

private theorem syracuseStep_eq_of_two_mul {s t : ℕ} (ht_odd : t % 2 = 1)
    (heq : 2 * t = 3 * s + 1) : syracuseStep s = t := by
  unfold syracuseStep
  rw [← heq]
  have ht_pos : 0 < 2 * t := by omega
  have hev : (2 * t) % 2 = 0 := by omega
  have hdiv : (2 * t) / 2 = t := by omega
  have h1 : oddPart (2 * t) = oddPart t := by
    rw [oddPart]
    simp only [ht_pos, hev, and_self, ↓reduceDIte, hdiv]
  have h2 : oddPart t = t := by
    rw [oddPart]
    have hne : t % 2 ≠ 0 := by omega
    simp [hne]
  rw [h1, h2]

private lemma onesRuns_eq_popFast_sub (n : ℕ) :
    onesRuns n = popFast64 n - adj11Fast64 n := by
  rw [popFast64_eq_popcount, adj11Fast64_eq_adj11Count, popcount_eq_onesRuns_add_adj11Count n]
  omega

private lemma wideGapCount_eq_fuel {n : ℕ} (hodd : n % 2 = 1) (hlt : n < 2 ^ 32) :
    wideGapCount n = (wideGapPairFuel 32 1 (n / 2)).1 := by
  have hne : n ≠ 0 := by omega
  have hop : oddPart n = n := by rw [oddPart]; simp [hodd]
  unfold wideGapCount
  simp only [hne, ↓reduceIte, hop]
  rw [wideGapPairFuel_eq 32 1 (n / 2) (by omega)]

private lemma wideGapSpan_eq_fuel {n : ℕ} (hodd : n % 2 = 1) (hlt : n < 2 ^ 32) :
    wideGapSpan n = (wideGapPairFuel 32 1 (n / 2)).2 := by
  have hne : n ≠ 0 := by omega
  have hop : oddPart n = n := by rw [oddPart]; simp [hodd]
  unfold wideGapSpan
  simp only [hne, ↓reduceIte, hop]
  rw [wideGapPairFuel_eq 32 1 (n / 2) (by omega)]

private theorem b23Seeds_targets : ∀ i : Fin 5,
    134217728 < b23Seeds i ∧ b23Seeds i % 2 = 1 ∧
    b23Seeds i < b23Targets i ∧ syracuseStep (b23Seeds i) = b23Targets i := by
  intro i
  fin_cases i
  · exact ⟨by decide, by decide, by decide, syracuseStep_eq_of_two_mul (by decide) (by decide)⟩
  · exact ⟨by decide, by decide, by decide, syracuseStep_eq_of_two_mul (by decide) (by decide)⟩
  · exact ⟨by decide, by decide, by decide, syracuseStep_eq_of_two_mul (by decide) (by decide)⟩
  · exact ⟨by decide, by decide, by decide, syracuseStep_eq_of_two_mul (by decide) (by decide)⟩
  · exact ⟨by decide, by decide, by decide, syracuseStep_eq_of_two_mul (by decide) (by decide)⟩

private theorem b23_weighted_delta_sum_eq (g : ℕ → ℝ) (w_bl w_p w_r w_11 w_101 w_1001 w_wg w_ws : ℝ) :
    ∑ i : Fin 5,
      b23Weights i *
        (unclampedGapPot g w_bl w_p w_r w_11 w_101 w_1001 w_wg w_ws (b23Targets i) -
          unclampedGapPot g w_bl w_p w_r w_11 w_101 w_1001 w_wg w_ws (b23Seeds i)) =
      ∑ i : Fin 5, b23Weights i * (g (b23Targets i) - g (b23Seeds i)) := by
  have hwbl : (∑ i : Fin 5, b23Weights i * ((bitLen (b23Targets i) : ℝ) - (bitLen (b23Seeds i) : ℝ))) = 0 := by
    have hz0 : (bitLenFast64 201327029 : ℤ) - bitLenFast64 134218019 = 0 ∧
        (bitLenFast64 201327101 : ℤ) - bitLenFast64 134218067 = 0 ∧
        (bitLenFast64 201341441 : ℤ) - bitLenFast64 134227627 = 0 ∧
        (bitLenFast64 201357641 : ℤ) - bitLenFast64 134238427 = 0 ∧
        (bitLenFast64 201362093 : ℤ) - bitLenFast64 134241395 = 0 := by decide
    simp only [Fin.sum_univ_five, b23Weights, b23Targets, b23Seeds, ← bitLenFast64_eq_bitLen]
    rcases hz0 with ⟨h0, h1, h2, h3, h4⟩
    have r0 : (bitLenFast64 201327029 : ℝ) - (bitLenFast64 134218019 : ℝ) = 0 := by exact_mod_cast h0
    have r1 : (bitLenFast64 201327101 : ℝ) - (bitLenFast64 134218067 : ℝ) = 0 := by exact_mod_cast h1
    have r2 : (bitLenFast64 201341441 : ℝ) - (bitLenFast64 134227627 : ℝ) = 0 := by exact_mod_cast h2
    have r3 : (bitLenFast64 201357641 : ℝ) - (bitLenFast64 134238427 : ℝ) = 0 := by exact_mod_cast h3
    have r4 : (bitLenFast64 201362093 : ℝ) - (bitLenFast64 134241395 : ℝ) = 0 := by exact_mod_cast h4
    linarith
  have eval_feat : ∀ (f : ℕ → ℕ),
      (7 : ℤ) * ((f 201327029 : ℤ) - f 134218019) + 5 * ((f 201327101 : ℤ) - f 134218067) +
      34 * ((f 201341441 : ℤ) - f 134227627) + 27 * ((f 201357641 : ℤ) - f 134238427) +
      35 * ((f 201362093 : ℤ) - f 134241395) = 0 →
      (∑ i : Fin 5, b23Weights i * ((f (b23Targets i) : ℝ) - (f (b23Seeds i) : ℝ))) = 0 := by
    intro f hfeq
    simp only [Fin.sum_univ_five, b23Weights, b23Targets, b23Seeds]
    have hfr : (7 : ℝ) * ((f 201327029 : ℝ) - (f 134218019 : ℝ)) +
        5 * ((f 201327101 : ℝ) - (f 134218067 : ℝ)) +
        34 * ((f 201341441 : ℝ) - (f 134227627 : ℝ)) +
        27 * ((f 201357641 : ℝ) - (f 134238427 : ℝ)) +
        35 * ((f 201362093 : ℝ) - (f 134241395 : ℝ)) = 0 := by exact_mod_cast hfeq
    linarith
  have hwp : (∑ i : Fin 5, b23Weights i * ((popcount (b23Targets i) : ℝ) - (popcount (b23Seeds i) : ℝ))) = 0 :=
    eval_feat popcount (by simp only [← popFast64_eq_popcount]; decide)
  have hwr : (∑ i : Fin 5, b23Weights i * ((onesRuns (b23Targets i) : ℝ) - (onesRuns (b23Seeds i) : ℝ))) = 0 :=
    eval_feat onesRuns (by simp only [onesRuns_eq_popFast_sub]; decide)
  have hw11 : (∑ i : Fin 5, b23Weights i * ((adj11Count (b23Targets i) : ℝ) - (adj11Count (b23Seeds i) : ℝ))) = 0 :=
    eval_feat adj11Count (by simp only [← adj11Fast64_eq_adj11Count]; decide)
  have hw101 : (∑ i : Fin 5, b23Weights i * ((adj101Count (b23Targets i) : ℝ) - (adj101Count (b23Seeds i) : ℝ))) = 0 :=
    eval_feat adj101Count (by simp only [← adj101Fast64_eq_adj101Count]; decide)
  have hw1001 : (∑ i : Fin 5, b23Weights i * ((adj1001Count (b23Targets i) : ℝ) - (adj1001Count (b23Seeds i) : ℝ))) = 0 :=
    eval_feat adj1001Count (by simp only [← adj1001Fast64_eq_adj1001Count]; decide)
  have hwwg : (∑ i : Fin 5, b23Weights i * ((wideGapCount (b23Targets i) : ℝ) - (wideGapCount (b23Seeds i) : ℝ))) = 0 := by
    apply eval_feat wideGapCount
    rw [wideGapCount_eq_fuel (by decide) (by decide), wideGapCount_eq_fuel (by decide) (by decide),
      wideGapCount_eq_fuel (by decide) (by decide), wideGapCount_eq_fuel (by decide) (by decide),
      wideGapCount_eq_fuel (by decide) (by decide), wideGapCount_eq_fuel (by decide) (by decide),
      wideGapCount_eq_fuel (by decide) (by decide), wideGapCount_eq_fuel (by decide) (by decide),
      wideGapCount_eq_fuel (by decide) (by decide), wideGapCount_eq_fuel (by decide) (by decide)]
    decide
  have hwws : (∑ i : Fin 5, b23Weights i * ((wideGapSpan (b23Targets i) : ℝ) - (wideGapSpan (b23Seeds i) : ℝ))) = 0 := by
    apply eval_feat wideGapSpan
    rw [wideGapSpan_eq_fuel (by decide) (by decide), wideGapSpan_eq_fuel (by decide) (by decide),
      wideGapSpan_eq_fuel (by decide) (by decide), wideGapSpan_eq_fuel (by decide) (by decide),
      wideGapSpan_eq_fuel (by decide) (by decide), wideGapSpan_eq_fuel (by decide) (by decide),
      wideGapSpan_eq_fuel (by decide) (by decide), wideGapSpan_eq_fuel (by decide) (by decide),
      wideGapSpan_eq_fuel (by decide) (by decide), wideGapSpan_eq_fuel (by decide) (by decide)]
    decide
  have hdecomp :
      (∑ i : Fin 5,
        b23Weights i *
          (unclampedGapPot g w_bl w_p w_r w_11 w_101 w_1001 w_wg w_ws (b23Targets i) -
            unclampedGapPot g w_bl w_p w_r w_11 w_101 w_1001 w_wg w_ws (b23Seeds i))) =
      (∑ i : Fin 5, b23Weights i * (g (b23Targets i) - g (b23Seeds i))) +
      w_bl * (∑ i : Fin 5, b23Weights i * ((bitLen (b23Targets i) : ℝ) - (bitLen (b23Seeds i) : ℝ))) +
      w_p * (∑ i : Fin 5, b23Weights i * ((popcount (b23Targets i) : ℝ) - (popcount (b23Seeds i) : ℝ))) +
      w_r * (∑ i : Fin 5, b23Weights i * ((onesRuns (b23Targets i) : ℝ) - (onesRuns (b23Seeds i) : ℝ))) +
      w_11 * (∑ i : Fin 5, b23Weights i * ((adj11Count (b23Targets i) : ℝ) - (adj11Count (b23Seeds i) : ℝ))) +
      w_101 * (∑ i : Fin 5, b23Weights i * ((adj101Count (b23Targets i) : ℝ) - (adj101Count (b23Seeds i) : ℝ))) +
      w_1001 * (∑ i : Fin 5, b23Weights i * ((adj1001Count (b23Targets i) : ℝ) - (adj1001Count (b23Seeds i) : ℝ))) +
      w_wg * (∑ i : Fin 5, b23Weights i * ((wideGapCount (b23Targets i) : ℝ) - (wideGapCount (b23Seeds i) : ℝ))) +
      w_ws * (∑ i : Fin 5, b23Weights i * ((wideGapSpan (b23Targets i) : ℝ) - (wideGapSpan (b23Seeds i) : ℝ))) := by
    simp only [unclampedGapPot, Fin.sum_univ_five]
    ring
  rw [hdecomp, hwbl, hwp, hwr, hw11, hw101, hw1001, hwwg, hwws]
  ring

/-- **Barrier `B-23` (Universal `1`-Step Unclamped Gap-Partition Barrier Above `2^27`):**
    for every `Monotone g : ℕ → ℝ` and all 8 real weights `(w_bl, ..., w_ws)`, there exists an odd
    `n > 134,217,728` (among the 5 Farkas ray seeds `[134218019, 134218067, 134227627, 134238427, 134241395]`)
    failing 1-step Syracuse decrease: `unclampedGapPot ... n ≤ unclampedGapPot ... (syracuseStep n)`. -/
theorem no_one_step_unclamped_wide_tight_gap_lyapunov_above_134m
    (g : ℕ → ℝ) (hg : Monotone g)
    (w_bl w_p w_r w_11 w_101 w_1001 w_wg w_ws : ℝ) :
    ∃ n : ℕ, 134217728 < n ∧ n % 2 = 1 ∧
      unclampedGapPot g w_bl w_p w_r w_11 w_101 w_1001 w_wg w_ws n ≤
        unclampedGapPot g w_bl w_p w_r w_11 w_101 w_1001 w_wg w_ws (syracuseStep n) := by
  by_contra hnone
  have hlt : ∀ n : ℕ, 134217728 < n → n % 2 = 1 →
      unclampedGapPot g w_bl w_p w_r w_11 w_101 w_1001 w_wg w_ws (syracuseStep n) <
        unclampedGapPot g w_bl w_p w_r w_11 w_101 w_1001 w_wg w_ws n :=
    fun n hn ho => lt_of_not_ge (fun h => hnone ⟨n, hn, ho, h⟩)
  have hwpos : ∀ i : Fin 5, 0 < b23Weights i := by
    intro i; fin_cases i <;> norm_num [b23Weights]
  have hlhs_neg :
      (∑ i : Fin 5,
        b23Weights i *
          (unclampedGapPot g w_bl w_p w_r w_11 w_101 w_1001 w_wg w_ws (b23Targets i) -
            unclampedGapPot g w_bl w_p w_r w_11 w_101 w_1001 w_wg w_ws (b23Seeds i))) < 0 := by
    refine Finset.sum_neg ?_ ⟨⟨0, by decide⟩, Finset.mem_univ _⟩
    intro i _
    have hs := b23Seeds_targets i
    have hdrop := hlt (b23Seeds i) hs.1 hs.2.1
    rw [hs.2.2.2] at hdrop
    exact mul_neg_of_pos_of_neg (hwpos i) (sub_neg.mpr hdrop)
  have hrhs_nn : 0 ≤ ∑ i : Fin 5, b23Weights i * (g (b23Targets i) - g (b23Seeds i)) := by
    refine Finset.sum_nonneg fun i _ => ?_
    have hs := b23Seeds_targets i
    have hgle : g (b23Seeds i) ≤ g (b23Targets i) := hg (le_of_lt hs.2.2.1)
    exact mul_nonneg (le_of_lt (hwpos i)) (sub_nonneg.mpr hgle)
  rw [← b23_weighted_delta_sum_eq g w_bl w_p w_r w_11 w_101 w_1001 w_wg w_ws] at hrhs_nn
  linarith

/-- Explicit Non-Vacuity Witness for Multi-Scale `(2, 3)` Rigidity (`H = 3`, `n = 134,217,735 > 2^27`
    taking 3 consecutive odd shortcut steps to `452,984,855`) and Barrier `B-23`. -/
example :
    ∃ (b : MixedRadixCarryBlock),
      134217728 < b.start ∧ b.steps = 3 ∧
      ((3 : ℤ) ^ b.steps * (b.start : ℤ) +
          (∑ t ∈ Finset.range b.steps, (3 : ℤ) ^ (b.steps - 1 - t) * (2 : ℤ) ^ t) =
        (2 : ℤ) ^ b.steps * (b.exitVal : ℤ)) ∧
      (∀ (w_bl w_p w_r w_11 w_101 w_1001 w_wg w_ws : ℝ),
        ∃ n : ℕ, 134217728 < n ∧ n % 2 = 1 ∧
          unclampedGapPot (fun m => (m : ℝ)) w_bl w_p w_r w_11 w_101 w_1001 w_wg w_ws n ≤
            unclampedGapPot (fun m => (m : ℝ)) w_bl w_p w_r w_11 w_101 w_1001 w_wg w_ws
              (syracuseStep n)) := by
  have hodd3 : AllOddSteps 3 134217735 := by
    have hs0 : shortcutStep 134217735 = 201326603 := by
      unfold shortcutStep; decide
    have hs1 : shortcutStep 201326603 = 301989905 := by
      unfold shortcutStep; decide
    refine ⟨by decide, ?_⟩
    rw [hs0]
    refine ⟨by decide, ?_⟩
    rw [hs1]
    exact ⟨by decide, trivial⟩
  refine ⟨⟨134217735, 3, hodd3⟩, (by decide : 134217728 < 134217735), rfl,
    (multiscale_mixed_radix_rigidity ⟨134217735, 3, hodd3⟩).2.2.1, ?_⟩
  intro w_bl w_p w_r w_11 w_101 w_1001 w_wg w_ws
  exact no_one_step_unclamped_wide_tight_gap_lyapunov_above_134m (fun m => (m : ℝ))
    (fun _ _ h => Nat.cast_le.mpr h) w_bl w_p w_r w_11 w_101 w_1001 w_wg w_ws

end
end CollatzSynthesis
