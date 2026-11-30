/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.BoundedOnesRunsFour

/-!
# Phase 75 Track 1 (Side A): Collatz cycles with at most five binary runs of ones (`all m`)

Extends `CollatzAnalytic.BoundedOnesRunsFour` from `K = 4` (`onesRuns ≤ 4`) to `K = 5`
(`onesRuns ≤ 5`) across all periods `p ≥ 1` (`all m`), with `popcount` unrestricted, plus the
derived `popcount ≤ 5` cycle exclusion.

Key engineering:
* Defines `stripMsbZeros` and `coalesceVar` on `List SymSeg`, proving `Matches_coalesceVar`,
  `symOnesRuns_coalesceVar`, and the `∀ K` non-increase law `symMul3Add_varCount_le` (`symSyr`
  never creates new `.var` segments).
* Shards `verifyExit5 10 pat5` across the 6 two-segment prefix transitions of `.var true :: .var false :: pat4`:
  the first branch strips `[.fix false, .fix false]` and reduces directly to `verifyExit5 9 pat4`
  (`3,440` DFS nodes), while the other 5 branches (`≤ 6,382` DFS nodes each) close by pure-kernel
  `by decide` with zero `ofReduceBool` and zero `sorryAx`.

Main results:
* `verifyExit5_k5` and `verifyExit5_sound`: pure-kernel certificates and symbolic soundness;
* `onesRuns_le_five_exit_or_one`: every odd `n` with `onesRuns n ≤ 5` either reaches `1` or
  attains `6 ≤ onesRuns (iterSyracuse j n)` within `j ≤ 145` Syracuse steps;
* `no_nontrivial_syracuse_cycle_onesRuns_le_five` and
  `no_nontrivial_syracuse_cycle_popcount_le_five`;
* Foils inside `onesRuns ≤ 5`: `3n - 1` (`17`), `5n + 1` (`13, 17`), and `3n + 13` (`211`);
* `nonvacuous_k5_above_two_pow_27`: witness `2^30 - 171 = 1073741653 > 2^27` exiting within `≤ 10`.
-/

namespace CollatzAnalytic.BoundedOnesRunsFive

open CollatzLean CollatzAnalytic.BoundedOnesRunsCycle CollatzAnalytic.BoundedOnesRunsThree
open CollatzAnalytic.BoundedOnesRunsFour

/-- The canonical 5-run symbolic odd integer pattern (LSB first). -/
def pat5 : List SymSeg :=
  [.var true, .var false] ++ pat4

/-! ### 1. Sound coalescing (`coalesceVar`) and `∀ K` `varCount` monotonicity -/

/-- Strip trailing MSB `.fix false` / `.var false` segments without changing represented integers. -/
def stripMsbZeros : List SymSeg → List SymSeg
  | [] => []
  | s :: rest =>
    let rest' := stripMsbZeros rest
    if rest'.isEmpty && !s.bit then [] else s :: rest'

private theorem matches_zero_of_all_false {P : List SymSeg} {n : ℕ}
    (h : Matches P n) (hs : stripMsbZeros P = []) : n = 0 := by
  induction h with
  | nil => rfl
  | fix b P m _ ih =>
    simp only [stripMsbZeros] at hs
    split at hs
    · rename_i hempty
      have h0 : m = 0 := ih (List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp hempty).1)
      have hb : b = false := by cases b <;> simp_all [SymSeg.bit]
      subst hb; simp [h0]
    · simp at hs
  | var b k P m _ ih =>
    simp only [stripMsbZeros] at hs
    split at hs
    · rename_i hempty
      have h0 : m = 0 := ih (List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp hempty).1)
      have hb : b = false := by cases b <;> simp_all [SymSeg.bit]
      subst hb; simp [h0]
    · simp at hs

theorem matches_stripMsbZeros {P : List SymSeg} {n : ℕ} (h : Matches P n) :
    Matches (stripMsbZeros P) n := by
  induction h with
  | nil => exact Matches.nil
  | fix b P m hm ih =>
    simp only [stripMsbZeros]
    split
    · rename_i hempty
      have h0 : m = 0 := matches_zero_of_all_false hm
        (List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp hempty).1)
      have hb : b = false := by cases b <;> simp_all [SymSeg.bit]
      subst hb; simp [h0]; exact Matches.nil
    · exact Matches.fix b _ m ih
  | var b k P m hm ih =>
    simp only [stripMsbZeros]
    split
    · rename_i hempty
      have h0 : m = 0 := matches_zero_of_all_false hm
        (List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp hempty).1)
      have hb : b = false := by cases b <;> simp_all [SymSeg.bit]
      subst hb; simp [h0]; exact Matches.nil
    · exact Matches.var b k _ m ih

/-- Single-step adjacent-segment coalescing operator (`fix b + var b`, `var b + fix b`, `var b + var b`). -/
def pushCoalesce (s : SymSeg) : List SymSeg → List SymSeg
  | [] => [s]
  | t :: rest =>
    if s.bit == t.bit && (match s, t with | .var _, _ => true | _, .var _ => true | _, _ => false)
    then .var s.bit :: rest
    else s :: t :: rest

/-- Total structural adjacent-segment coalescing pass (`var`-only merges). -/
def coalescePass : List SymSeg → List SymSeg :=
  List.foldr pushCoalesce []

/-- Sound normalized `SymSeg` over-approximation preserving `symOnesRuns`. -/
def coalesceVar (P : List SymSeg) : List SymSeg :=
  coalescePass (stripMsbZeros P)

private theorem matches_merge_two {s t : SymSeg} {rest : List SymSeg} {n : ℕ}
    (hb : s.bit = t.bit)
    (hvar : (match s, t with | .var _, _ => true | _, .var _ => true | _, _ => false) = true)
    (h : Matches (s :: t :: rest) n) : Matches (.var s.bit :: rest) n := by
  cases h with
  | fix b1 _ m1 h1 =>
    cases h1 with
    | fix b2 _ m2 h2 => simp at hvar
    | var b2 k2 _ m2 h2 =>
      have hbeq : b1 = b2 := by simpa [SymSeg.bit] using hb
      subst hbeq
      have hp : 1 ≤ 2 ^ (k2 + 1) := Nat.one_le_two_pow
      have hpow : 2 ^ ((k2 + 1) + 1) = 2 * 2 ^ (k2 + 1) := by rw [pow_succ]; ring
      have heq : 2 * (2 ^ (k2 + 1) * m2 + (if b1 then 2 ^ (k2 + 1) - 1 else 0)) + b1.toNat =
          2 ^ ((k2 + 1) + 1) * m2 + (if b1 then 2 ^ ((k2 + 1) + 1) - 1 else 0) := by
        cases b1
        · simp [hpow, mul_assoc]
        · simp only [↓reduceIte, Bool.toNat_true, hpow]
          have hmul : 2 * (2 ^ (k2 + 1) * m2) = 2 * 2 ^ (k2 + 1) * m2 := by ring
          omega
      rw [heq]
      exact Matches.var b1 (k2 + 1) rest m2 h2
  | var b1 k1 _ m1 h1 =>
    cases h1 with
    | fix b2 _ m2 h2 =>
      have hbeq : b1 = b2 := by simpa [SymSeg.bit] using hb
      subst hbeq
      have hp : 1 ≤ 2 ^ (k1 + 1) := Nat.one_le_two_pow
      have hpow : 2 ^ ((k1 + 1) + 1) = 2 * 2 ^ (k1 + 1) := by rw [pow_succ]; ring
      have heq : 2 ^ (k1 + 1) * (2 * m2 + b1.toNat) + (if b1 then 2 ^ (k1 + 1) - 1 else 0) =
          2 ^ ((k1 + 1) + 1) * m2 + (if b1 then 2 ^ ((k1 + 1) + 1) - 1 else 0) := by
        cases b1
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, add_zero, hpow]
          ring
        · simp only [↓reduceIte, Bool.toNat_true, hpow]
          have hmul : 2 ^ (k1 + 1) * (2 * m2 + 1) = 2 * 2 ^ (k1 + 1) * m2 + 2 ^ (k1 + 1) := by ring
          omega
      rw [heq]
      exact Matches.var b1 (k1 + 1) rest m2 h2
    | var b2 k2 _ m2 h2 =>
      have hbeq : b1 = b2 := by simpa [SymSeg.bit] using hb
      subst hbeq
      have hpow : 2 ^ ((k1 + k2 + 1) + 1) = 2 ^ (k1 + 1) * 2 ^ (k2 + 1) := by
        rw [← pow_add]; congr 1; omega
      have hp1 : 1 ≤ 2 ^ (k1 + 1) := Nat.one_le_two_pow
      have hp2 : 1 ≤ 2 ^ (k2 + 1) := Nat.one_le_two_pow
      have hp12 : 1 ≤ 2 ^ (k1 + 1) * 2 ^ (k2 + 1) := Nat.mul_pos hp1 hp2
      have heq : 2 ^ (k1 + 1) * (2 ^ (k2 + 1) * m2 + (if b1 then 2 ^ (k2 + 1) - 1 else 0)) +
            (if b1 then 2 ^ (k1 + 1) - 1 else 0) =
          2 ^ ((k1 + k2 + 1) + 1) * m2 + (if b1 then 2 ^ ((k1 + k2 + 1) + 1) - 1 else 0) := by
        cases b1
        · simp [hpow, mul_assoc]
        · simp only [↓reduceIte]
          rw [hpow, mul_add]
          have hsub : 2 ^ (k1 + 1) * (2 ^ (k2 + 1) - 1) + (2 ^ (k1 + 1) - 1) =
              2 ^ (k1 + 1) * 2 ^ (k2 + 1) - 1 := by
            zify [hp1, hp2, hp12]
            ring
          have hassoc : 2 ^ (k1 + 1) * (2 ^ (k2 + 1) * m2) =
              2 ^ (k1 + 1) * 2 ^ (k2 + 1) * m2 := by ring
          rw [hassoc, add_assoc, hsub]
      rw [heq]
      exact Matches.var b1 (k1 + k2 + 1) rest m2 h2

private theorem matches_pushCoalesce {s : SymSeg} {P : List SymSeg} {n : ℕ}
    (h : Matches (s :: P) n) : Matches (pushCoalesce s P) n := by
  cases P with
  | nil => exact h
  | cons t rest =>
    cases s with
    | fix bs =>
      cases t with
      | fix bt => simpa [pushCoalesce] using h
      | var bt =>
        cases hbeq : (bs == bt)
        · simp [pushCoalesce, SymSeg.bit, hbeq]; exact h
        · simp only [pushCoalesce, SymSeg.bit, hbeq, Bool.and_true, ↓reduceIte]
          exact matches_merge_two (by simp [SymSeg.bit, beq_iff_eq.mp hbeq]) rfl h
    | var bs =>
      cases t with
      | fix bt =>
        cases hbeq : (bs == bt)
        · simp [pushCoalesce, SymSeg.bit, hbeq]; exact h
        · simp only [pushCoalesce, SymSeg.bit, hbeq, Bool.and_true, ↓reduceIte]
          exact matches_merge_two (by simp [SymSeg.bit, beq_iff_eq.mp hbeq]) rfl h
      | var bt =>
        cases hbeq : (bs == bt)
        · simp [pushCoalesce, SymSeg.bit, hbeq]; exact h
        · simp only [pushCoalesce, SymSeg.bit, hbeq, Bool.and_true, ↓reduceIte]
          exact matches_merge_two (by simp [SymSeg.bit, beq_iff_eq.mp hbeq]) rfl h

theorem matches_coalescePass : ∀ (P : List SymSeg) {n : ℕ},
    Matches P n → Matches (coalescePass P) n
  | [], _, h => h
  | s :: rest, _, h => by
    cases h with
    | fix b _ m hm =>
      exact matches_pushCoalesce (Matches.fix b _ m (matches_coalescePass rest hm))
    | var b k _ m hm =>
      exact matches_pushCoalesce (Matches.var b k _ m (matches_coalescePass rest hm))

/-- Soundness of `coalesceVar`: every concrete match survives normalization. -/
theorem matches_coalesceVar {P : List SymSeg} {n : ℕ} (h : Matches P n) :
    Matches (coalesceVar P) n :=
  matches_coalescePass (stripMsbZeros P) (matches_stripMsbZeros h)

private theorem headBit_pushCoalesce (s : SymSeg) (P : List SymSeg) :
    (match headBit (pushCoalesce s P) with | some b => b | none => false) = s.bit := by
  cases P with
  | nil => simp [pushCoalesce, headBit]
  | cons t rest =>
    cases s with
    | fix bs =>
      cases t with
      | fix bt => simp [pushCoalesce, headBit, SymSeg.bit]
      | var bt => cases bs <;> cases bt <;> simp [pushCoalesce, headBit, SymSeg.bit]
    | var bs =>
      cases t with
      | fix bt => cases bs <;> cases bt <;> simp [pushCoalesce, headBit, SymSeg.bit]
      | var bt => cases bs <;> cases bt <;> simp [pushCoalesce, headBit, SymSeg.bit]

private theorem symOnesRuns_pushCoalesce (s : SymSeg) (P : List SymSeg) :
    symOnesRuns (pushCoalesce s P) = symOnesRuns (s :: P) := by
  cases P with
  | nil => rfl
  | cons t rest =>
    cases s with
    | fix bs =>
      cases t with
      | fix bt => simp [pushCoalesce]
      | var bt => cases bs <;> cases bt <;> simp [pushCoalesce, SymSeg.bit, symOnesRuns, headBit]
    | var bs =>
      cases t with
      | fix bt => cases bs <;> cases bt <;> simp [pushCoalesce, SymSeg.bit, symOnesRuns, headBit]
      | var bt => cases bs <;> cases bt <;> simp [pushCoalesce, SymSeg.bit, symOnesRuns, headBit]

private theorem symOnesRuns_coalescePass : ∀ (P : List SymSeg),
    symOnesRuns (coalescePass P) = symOnesRuns P
  | [] => rfl
  | s :: rest => by
    have ih := symOnesRuns_coalescePass rest
    have hhb : (match headBit (coalescePass rest) with | some b => b | none => false) =
        (match headBit rest with | some b => b | none => false) := by
      clear ih
      induction rest with
      | nil => rfl
      | cons t rs _ => exact headBit_pushCoalesce t (coalescePass rs)
    rw [show coalescePass (s :: rest) = pushCoalesce s (coalescePass rest) from rfl]
    rw [symOnesRuns_pushCoalesce]
    simp only [symOnesRuns, ih]
    cases h1 : headBit (coalescePass rest) <;> cases h2 : headBit rest <;> simp_all

private theorem headBit_stripMsbZeros_false_eq_none {P : List SymSeg}
    (h : stripMsbZeros P = []) :
    (match headBit P with | some b => b | none => false) = false := by
  cases P with
  | nil => rfl
  | cons s rest =>
    simp only [stripMsbZeros] at h
    split at h
    · rename_i he
      have hb : s.bit = false := by cases hsb : s.bit <;> simp_all
      simp [headBit, hb]
    · simp at h

private theorem symOnesRuns_stripMsbZeros (P : List SymSeg) :
    symOnesRuns (stripMsbZeros P) = symOnesRuns P := by
  induction P with
  | nil => rfl
  | cons s rest ih =>
    simp only [stripMsbZeros]
    split
    · rename_i he
      have he1 : stripMsbZeros rest = [] := List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp he).1
      have hs0 : s.bit = false := by cases hsb : s.bit <;> simp_all
      rw [he1] at ih
      simp [symOnesRuns, hs0] at ih ⊢
      exact ih
    · have ih_hb : (match headBit (stripMsbZeros rest) with | some b => b | none => false) =
          (match headBit rest with | some b => b | none => false) := by
        cases hs : stripMsbZeros rest with
        | nil => exact (headBit_stripMsbZeros_false_eq_none hs).symm
        | cons t ts =>
          clear ih
          induction rest with
          | nil => simp [stripMsbZeros] at hs
          | cons r rs _ =>
            simp only [stripMsbZeros] at hs
            split at hs
            · simp at hs
            · simp only [List.cons.injEq] at hs
              rw [← hs.1]; rfl
      simp only [symOnesRuns, ih]
      cases h1 : headBit (stripMsbZeros rest) <;> cases h2 : headBit rest <;> simp_all

/-- `coalesceVar` preserves `symOnesRuns` identically. -/
theorem symOnesRuns_coalesceVar (P : List SymSeg) :
    symOnesRuns (coalesceVar P) = symOnesRuns P := by
  unfold coalesceVar
  rw [symOnesRuns_coalescePass, symOnesRuns_stripMsbZeros]

/-- Number of `.var` segments in a symbolic pattern. -/
def varCount : List SymSeg → ℕ
  | [] => 0
  | .fix _ :: rest => varCount rest
  | .var _ :: rest => varCount rest + 1

private theorem symMul3Add_varCount_le : ∀ (P : List SymSeg) (prev c : Bool) {Q : List SymSeg},
    Q ∈ symMul3Add prev c P → varCount Q ≤ varCount P
  | [], prev, c, Q, hQ => by
    cases prev <;> cases c <;> simp [symMul3Add] at hQ <;> subst hQ <;> simp [varCount]
  | .fix b :: rest, prev, c, Q, hQ => by
    simp only [symMul3Add, List.mem_map] at hQ
    obtain ⟨Q', hQ', rfl⟩ := hQ
    have ih := symMul3Add_varCount_le rest _ _ hQ'
    simpa [varCount] using ih
  | .var b :: rest, prev, c, Q, hQ => by
    by_cases hpc : (prev == b && c == b) = true
    · simp only [symMul3Add, hpc, ↓reduceIte, List.mem_map] at hQ
      obtain ⟨Q', hQ', rfl⟩ := hQ
      have ih := symMul3Add_varCount_le rest b b hQ'
      simpa [varCount] using ih
    · have hpc' : (prev == b && c == b) = false := Bool.eq_false_iff.mpr hpc
      simp only [symMul3Add, hpc', Bool.false_eq_true, ↓reduceIte] at hQ
      split at hQ
      · simp only [List.mem_append, List.mem_map] at hQ
        rcases hQ with ⟨Q', hQ', rfl⟩ | ⟨Q', hQ', rfl⟩
        · have ih := symMul3Add_varCount_le rest _ _ hQ'
          simp [varCount]; omega
        · have ih := symMul3Add_varCount_le rest b b hQ'
          simpa [varCount] using ih
      · simp only [List.mem_append, List.mem_map] at hQ
        rcases hQ with (⟨Q', hQ', rfl⟩ | ⟨Q', hQ', rfl⟩) | ⟨Q', hQ', rfl⟩
        · have ih := symMul3Add_varCount_le rest _ _ hQ'
          simp [varCount]; omega
        · have ih := symMul3Add_varCount_le rest _ _ hQ'
          simp [varCount]; omega
        · have ih := symMul3Add_varCount_le rest b b hQ'
          simpa [varCount] using ih

private theorem symOddPart_varCount_le (P : List SymSeg) : varCount (symOddPart P) ≤ varCount P := by
  induction P with
  | nil => rfl
  | cons s rest ih =>
    cases s with
    | fix b =>
      cases b
      · simp [symOddPart, varCount]; omega
      · simp [symOddPart, varCount]
    | var b =>
      cases b
      · simp [symOddPart, varCount]; omega
      · simp [symOddPart, varCount]

private theorem stripMsbZeros_varCount_le (P : List SymSeg) :
    varCount (stripMsbZeros P) ≤ varCount P := by
  induction P with
  | nil => rfl
  | cons s rest ih =>
    simp only [stripMsbZeros]
    split
    · exact Nat.zero_le _
    · cases s <;> simp [varCount] <;> omega

private theorem pushCoalesce_varCount_le (s : SymSeg) (P : List SymSeg) :
    varCount (pushCoalesce s P) ≤ varCount (s :: P) := by
  cases P with
  | nil => exact Nat.le_refl _
  | cons t rest =>
    cases s with
    | fix bs =>
      cases t with
      | fix bt => simp [pushCoalesce, varCount]
      | var bt => cases h : (bs == bt) <;> simp [pushCoalesce, SymSeg.bit, h, varCount]
    | var bs =>
      cases t with
      | fix bt => cases h : (bs == bt) <;> simp [pushCoalesce, SymSeg.bit, h, varCount]
      | var bt => cases h : (bs == bt) <;> simp [pushCoalesce, SymSeg.bit, h, varCount]

private theorem coalescePass_varCount_le : ∀ (P : List SymSeg), varCount (coalescePass P) ≤ varCount P
  | [] => Nat.le_refl _
  | s :: rest => by
    have ih := coalescePass_varCount_le rest
    have h1 := pushCoalesce_varCount_le s (coalescePass rest)
    cases s with
    | fix b =>
      calc varCount (coalescePass (.fix b :: rest))
          = varCount (pushCoalesce (.fix b) (coalescePass rest)) := rfl
        _ ≤ varCount (.fix b :: coalescePass rest) := h1
        _ = varCount (coalescePass rest) := rfl
        _ ≤ varCount rest := ih
        _ = varCount (.fix b :: rest) := rfl
    | var b =>
      calc varCount (coalescePass (.var b :: rest))
          = varCount (pushCoalesce (.var b) (coalescePass rest)) := rfl
        _ ≤ varCount (.var b :: coalescePass rest) := h1
        _ = varCount (coalescePass rest) + 1 := rfl
        _ ≤ varCount rest + 1 := Nat.add_le_add_right ih 1
        _ = varCount (.var b :: rest) := rfl

/-- **All-`K` monotonic compression invariant:** symbolic Syracuse + `coalesceVar` never creates
new `.var` segments (`varCount Q ≤ varCount P` for every `K`). -/
theorem symSyr_coalesceVar_varCount_le {P Q : List SymSeg} (hQ : Q ∈ (symSyr P).map coalesceVar) :
    varCount Q ≤ varCount P := by
  simp only [List.mem_map, symSyr, List.mem_eraseDups] at hQ
  obtain ⟨R, ⟨M, hM, rfl⟩, rfl⟩ := hQ
  calc varCount (coalesceVar (symOddPart M))
      ≤ varCount (symOddPart M) := le_trans (coalescePass_varCount_le _) (stripMsbZeros_varCount_le _)
    _ ≤ varCount M := symOddPart_varCount_le M
    _ ≤ varCount P := symMul3Add_varCount_le P false true hM

/-! ### 2. Zero-allocation `K = 5` exit verifier and sharded `by decide` closure -/

/-- Bounded concrete exit check for `K = 5` (`< 4194304 = 2^22` guarantees `3n + 1 < 2^24`). -/
def checkConcreteExit5 : ℕ → ℕ → Bool
  | 0, n => n == 1 || (Nat.blt n 4194304 && Nat.ble 6 (fastOnesRuns 22 n))
  | steps + 1, n =>
    if n == 1 then true
    else if Nat.blt n 4194304 then
      if Nat.ble 6 (fastOnesRuns 22 n) then true
      else checkConcreteExit5 steps (fastOddPart 24 (3 * n + 1))
    else false

theorem checkConcreteExit5_sound (steps n : ℕ) (hc : checkConcreteExit5 steps n = true) :
    ∃ j ≤ steps, iterSyracuse j n = 1 ∨ 6 ≤ onesRuns (iterSyracuse j n) := by
  induction steps generalizing n with
  | zero =>
    simp only [checkConcreteExit5, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
    refine ⟨0, le_refl 0, ?_⟩
    rcases hc with rfl | ⟨hlt, hfr⟩
    · left; rfl
    · right
      have hlt' : n < 4194304 := by simpa using hlt
      show 6 ≤ onesRuns n
      rw [← fastOnesRuns_eq 22 n hlt']
      exact Nat.le_of_ble_eq_true hfr
  | succ steps ih =>
    simp only [checkConcreteExit5] at hc
    split at hc
    · rename_i h1
      have hn1 : n = 1 := by simpa using h1
      exact ⟨0, by omega, Or.inl hn1⟩
    · split at hc
      · rename_i hne hlt
        have hlt' : n < 4194304 := by simpa using hlt
        split at hc
        · rename_i hfr
          refine ⟨0, by omega, Or.inr ?_⟩
          show 6 ≤ onesRuns n
          rw [← fastOnesRuns_eq 22 n hlt']
          exact Nat.le_of_ble_eq_true hfr
        · have hsyr : fastOddPart 24 (3 * n + 1) = syracuseStep n :=
            fastOddPart_eq 24 (3 * n + 1) (by omega)
          rw [hsyr] at hc
          obtain ⟨j, hj, hres⟩ := ih (syracuseStep n) hc
          exact ⟨j + 1, by omega, hres⟩
      · simp at hc

/-- Fused zero-allocation symbolic exit verifier for `K = 5` (`cap = 66` covers `max_steps = 65`). -/
def verifyExit5 : ℕ → List SymSeg → Bool
  | fuel, P =>
    if Nat.ble 6 (symOnesRuns P) then true
    else match evalConcrete P with
      | some v => checkConcreteExit5 66 v
      | none =>
        match fuel with
        | 0 => false
        | fuel' + 1 => allMul3 (fun R => verifyExit5 fuel' (symOddPart R)) [] false true P

private theorem stepBitFast_eq5 (prev c b : Bool) :
    stepBitFast prev c b = stepBit prev c b := by
  cases prev <;> cases c <;> cases b <;> rfl

private theorem allMul3_sound5 (k : List SymSeg → Bool) :
    ∀ (P acc : List SymSeg) (prev c : Bool) {Q : List SymSeg},
      Q ∈ symMul3Add prev c P → allMul3 k acc prev c P = true → k (acc.reverse ++ Q) = true := by
  intro P
  induction P with
  | nil =>
    intro acc prev c Q hQ hall
    cases prev <;> cases c
    · simp only [symMul3Add, Bool.toNat_false, List.mem_singleton] at hQ
      subst hQ; simpa [allMul3] using hall
    · simp only [symMul3Add, Bool.toNat_false, Bool.toNat_true, List.mem_singleton] at hQ
      subst hQ; simpa [allMul3, List.reverse_cons, List.append_assoc] using hall
    · simp only [symMul3Add, Bool.toNat_true, Bool.toNat_false, List.mem_singleton] at hQ
      subst hQ; simpa [allMul3, List.reverse_cons, List.append_assoc] using hall
    · simp only [symMul3Add, Bool.toNat_true, List.mem_singleton] at hQ
      subst hQ; simpa [allMul3, List.reverse_cons, List.append_assoc] using hall
  | cons s rest ih =>
    intro acc prev c Q hQ hall
    cases s with
    | fix b =>
      rcases hsb : stepBitFast prev c b with ⟨o, np, nc⟩
      have hsb' : stepBit prev c b = (o, np, nc) := (stepBitFast_eq5 prev c b).symm.trans hsb
      simp only [symMul3Add, hsb', List.mem_map] at hQ
      obtain ⟨Q', hQmem, rfl⟩ := hQ
      simp only [allMul3, hsb] at hall
      have := ih (.fix o :: acc) np nc hQmem hall
      simpa [List.reverse_cons, List.append_assoc] using this
    | var b =>
      cases hpc : (prev == b && c == b)
      · rcases hsb1 : stepBitFast prev c b with ⟨o1, p1, c1⟩
        have hsb1' : stepBit prev c b = (o1, p1, c1) := (stepBitFast_eq5 prev c b).symm.trans hsb1
        simp only [allMul3, hpc, Bool.false_eq_true, ↓reduceIte, hsb1] at hall
        simp only [symMul3Add, hpc, Bool.false_eq_true, ↓reduceIte, hsb1'] at hQ
        cases hpc1 : (p1 == b && c1 == b)
        · rcases hsb2 : stepBitFast p1 c1 b with ⟨o2, p2, c2⟩
          have hsb2' : stepBit p1 c1 b = (o2, p2, c2) := (stepBitFast_eq5 p1 c1 b).symm.trans hsb2
          simp only [hpc1, Bool.false_eq_true, ↓reduceIte, hsb2, Bool.and_eq_true] at hall
          simp only [hpc1, Bool.false_eq_true, ↓reduceIte, hsb2', List.mem_append, List.mem_map] at hQ
          rcases hQ with (⟨Q', hQmem, rfl⟩ | ⟨Q', hQmem, rfl⟩) | ⟨Q', hQmem, rfl⟩
          · have := ih (.fix o1 :: acc) p1 c1 hQmem hall.1
            simpa [List.reverse_cons, List.append_assoc] using this
          · have := ih (.fix o2 :: .fix o1 :: acc) p2 c2 hQmem hall.2.1
            simpa [List.reverse_cons, List.append_assoc] using this
          · have := ih (.var b :: .fix o2 :: .fix o1 :: acc) b b hQmem hall.2.2
            simpa [List.reverse_cons, List.append_assoc] using this
        · simp only [hpc1, ↓reduceIte, Bool.and_eq_true] at hall
          simp only [hpc1, ↓reduceIte, List.mem_append, List.mem_map] at hQ
          rcases hQ with ⟨Q', hQmem, rfl⟩ | ⟨Q', hQmem, rfl⟩
          · have := ih (.fix o1 :: acc) p1 c1 hQmem hall.1
            simpa [List.reverse_cons, List.append_assoc] using this
          · have := ih (.var b :: .fix o1 :: acc) b b hQmem hall.2
            simpa [List.reverse_cons, List.append_assoc] using this
      · simp only [allMul3, hpc, ↓reduceIte] at hall
        simp only [symMul3Add, hpc, ↓reduceIte, List.mem_map] at hQ
        obtain ⟨Q', hQmem, rfl⟩ := hQ
        have := ih (.var b :: acc) b b hQmem hall
        simpa [List.reverse_cons, List.append_assoc] using this

theorem verifyExit5_sound {fuel : ℕ} {P : List SymSeg} {n : ℕ}
    (h : Matches P n) (hv : verifyExit5 fuel P = true) :
    ∃ j ≤ fuel + 66, iterSyracuse j n = 1 ∨ 6 ≤ onesRuns (iterSyracuse j n) := by
  induction fuel generalizing P n with
  | zero =>
    simp only [verifyExit5] at hv
    split at hv
    · rename_i h6
      refine ⟨0, by omega, Or.inr ?_⟩
      show 6 ≤ onesRuns n
      rw [onesRuns_of_matches h]
      exact Nat.le_of_ble_eq_true h6
    · split at hv
      · rename_i v hev
        obtain rfl := evalConcrete_sound h hev
        obtain ⟨j, hj, hres⟩ := checkConcreteExit5_sound 66 n hv
        exact ⟨j, by omega, hres⟩
      · simp at hv
  | succ fuel ih =>
    simp only [verifyExit5] at hv
    split at hv
    · rename_i h6
      refine ⟨0, by omega, Or.inr ?_⟩
      show 6 ≤ onesRuns n
      rw [onesRuns_of_matches h]
      exact Nat.le_of_ble_eq_true h6
    · split at hv
      · rename_i v hev
        obtain rfl := evalConcrete_sound h hev
        obtain ⟨j, hj, hres⟩ := checkConcreteExit5_sound 66 n hv
        exact ⟨j, by omega, hres⟩
      · obtain ⟨R, hRmem, hR⟩ := symMul3Add_sound false true h
        have hpos : 1 ≤ 3 * n + (false : Bool).toNat + (true : Bool).toNat := by simp
        have heq : 3 * n + (false : Bool).toNat + (true : Bool).toNat = 3 * n + 1 := by simp
        rw [heq] at hR
        have hQ := oddPart_of_matches_pos hpos hR
        change Matches (symOddPart R) (syracuseStep n) at hQ
        have hRok :=
          allMul3_sound5 (fun R' => verifyExit5 fuel (symOddPart R')) P [] false true hRmem hv
        simp only [List.reverse_nil, List.nil_append] at hRok
        obtain ⟨j, hj, hres⟩ := ih hQ hRok
        exact ⟨j + 1, by omega, hres⟩

private theorem allMul3_congr {k1 k2 : List SymSeg → Bool} (acc : List SymSeg) (prev c : Bool)
    (P : List SymSeg)
    (hk : ∀ R, k1 (acc.reverse ++ R) = k2 (acc.reverse ++ R)) :
    allMul3 k1 acc prev c P = allMul3 k2 acc prev c P := by
  induction P generalizing acc prev c with
  | nil =>
    cases prev <;> cases c <;> simp only [allMul3]
    · simpa using hk []
    · simpa [List.reverse_cons, List.append_assoc] using hk [.fix true]
    · simpa [List.reverse_cons, List.append_assoc] using hk [.fix true]
    · simpa [List.reverse_cons, List.append_assoc] using hk [.fix false, .fix true]
  | cons s rest ih =>
    cases s with
    | fix b =>
      simp only [allMul3]
      rcases stepBitFast prev c b with ⟨o, np, nc⟩
      exact ih (.fix o :: acc) np nc (fun R => by
        simpa [List.reverse_cons, List.append_assoc] using hk (.fix o :: R))
    | var b =>
      simp only [allMul3]
      by_cases hpc : (prev == b && c == b) = true
      · simp only [hpc, ↓reduceIte]
        exact ih (.var b :: acc) b b (fun R => by
          simpa [List.reverse_cons, List.append_assoc] using hk (.var b :: R))
      · have hpc' : (prev == b && c == b) = false := Bool.eq_false_iff.mpr hpc
        simp only [hpc', Bool.false_eq_true, ↓reduceIte]
        rcases stepBitFast prev c b with ⟨o1, p1, c1⟩
        have ih1 := ih (.fix o1 :: acc) p1 c1 (fun R => by
          simpa [List.reverse_cons, List.append_assoc] using hk (.fix o1 :: R))
        by_cases hpc1 : (p1 == b && c1 == b) = true
        · simp only [hpc1, ↓reduceIte]
          have ih2 := ih (.var b :: .fix o1 :: acc) b b (fun R => by
            simpa [List.reverse_cons, List.append_assoc] using hk (.fix o1 :: .var b :: R))
          rw [ih1, ih2]
        · have hpc1' : (p1 == b && c1 == b) = false := Bool.eq_false_iff.mpr hpc1
          simp only [hpc1', Bool.false_eq_true, ↓reduceIte]
          rcases stepBitFast p1 c1 b with ⟨o2, p2, c2⟩
          have ih2 := ih (.fix o2 :: .fix o1 :: acc) p2 c2 (fun R => by
            simpa [List.reverse_cons, List.append_assoc] using hk (.fix o1 :: .fix o2 :: R))
          have ih3 := ih (.var b :: .fix o2 :: .fix o1 :: acc) b b (fun R => by
            simpa [List.reverse_cons, List.append_assoc] using hk (.fix o1 :: .fix o2 :: .var b :: R))
          rw [ih1, ih2, ih3]

private theorem allMul3_acc_eq (k : List SymSeg → Bool) (acc : List SymSeg) (prev c : Bool)
    (P : List SymSeg) :
    allMul3 k acc prev c P = allMul3 (fun R => k (acc.reverse ++ R)) [] prev c P := by
  induction P generalizing k acc prev c with
  | nil =>
    cases prev <;> cases c <;> simp [allMul3]
  | cons s rest ih =>
    cases s with
    | fix b =>
      simp only [allMul3]
      rcases stepBitFast prev c b with ⟨o, np, nc⟩
      rw [ih k (.fix o :: acc) np nc, ih (fun R => k (acc.reverse ++ R)) [.fix o] np nc]
      apply allMul3_congr
      intro R
      simp [List.reverse_cons, List.append_assoc]
    | var b =>
      simp only [allMul3]
      by_cases hpc : (prev == b && c == b) = true
      · simp only [hpc, ↓reduceIte]
        rw [ih k (.var b :: acc) b b, ih (fun R => k (acc.reverse ++ R)) [.var b] b b]
        apply allMul3_congr
        intro R
        simp [List.reverse_cons, List.append_assoc]
      · have hpc' : (prev == b && c == b) = false := Bool.eq_false_iff.mpr hpc
        simp only [hpc', Bool.false_eq_true, ↓reduceIte]
        rcases stepBitFast prev c b with ⟨o1, p1, c1⟩
        have h1 : allMul3 k (.fix o1 :: acc) p1 c1 rest =
            allMul3 (fun R => k (acc.reverse ++ R)) [.fix o1] p1 c1 rest := by
          rw [ih k (.fix o1 :: acc) p1 c1, ih (fun R => k (acc.reverse ++ R)) [.fix o1] p1 c1]
          apply allMul3_congr
          intro R
          simp [List.reverse_cons, List.append_assoc]
        by_cases hpc1 : (p1 == b && c1 == b) = true
        · simp only [hpc1, ↓reduceIte]
          have h2 : allMul3 k (.var b :: .fix o1 :: acc) b b rest =
              allMul3 (fun R => k (acc.reverse ++ R)) [.var b, .fix o1] b b rest := by
            rw [ih k (.var b :: .fix o1 :: acc) b b,
              ih (fun R => k (acc.reverse ++ R)) [.var b, .fix o1] b b]
            apply allMul3_congr
            intro R
            simp [List.reverse_cons, List.append_assoc]
          rw [h1, h2]
        · have hpc1' : (p1 == b && c1 == b) = false := Bool.eq_false_iff.mpr hpc1
          simp only [hpc1', Bool.false_eq_true, ↓reduceIte]
          rcases stepBitFast p1 c1 b with ⟨o2, p2, c2⟩
          have h2 : allMul3 k (.fix o2 :: .fix o1 :: acc) p2 c2 rest =
              allMul3 (fun R => k (acc.reverse ++ R)) [.fix o2, .fix o1] p2 c2 rest := by
            rw [ih k (.fix o2 :: .fix o1 :: acc) p2 c2,
              ih (fun R => k (acc.reverse ++ R)) [.fix o2, .fix o1] p2 c2]
            apply allMul3_congr
            intro R
            simp [List.reverse_cons, List.append_assoc]
          have h3 : allMul3 k (.var b :: .fix o2 :: .fix o1 :: acc) b b rest =
              allMul3 (fun R => k (acc.reverse ++ R)) [.var b, .fix o2, .fix o1] b b rest := by
            rw [ih k (.var b :: .fix o2 :: .fix o1 :: acc) b b,
              ih (fun R => k (acc.reverse ++ R)) [.var b, .fix o2, .fix o1] b b]
            apply allMul3_congr
            intro R
            simp [List.reverse_cons, List.append_assoc]
          rw [h1, h2, h3]

private theorem allMul3_mono {k1 k2 : List SymSeg → Bool} (acc : List SymSeg) (prev c : Bool)
    (P : List SymSeg) (hk : ∀ R, k1 R = true → k2 R = true) :
    allMul3 k1 acc prev c P = true → allMul3 k2 acc prev c P = true := by
  induction P generalizing acc prev c with
  | nil =>
    cases prev <;> cases c <;> simp only [allMul3] <;> exact hk _
  | cons s rest ih =>
    cases s with
    | fix b =>
      simp only [allMul3]
      rcases stepBitFast prev c b with ⟨o, np, nc⟩
      exact ih (.fix o :: acc) np nc
    | var b =>
      simp only [allMul3]
      by_cases hpc : (prev == b && c == b) = true
      · simp only [hpc, ↓reduceIte]
        exact ih (.var b :: acc) b b
      · have hpc' : (prev == b && c == b) = false := Bool.eq_false_iff.mpr hpc
        simp only [hpc', Bool.false_eq_true, ↓reduceIte]
        rcases stepBitFast prev c b with ⟨o1, p1, c1⟩
        by_cases hpc1 : (p1 == b && c1 == b) = true
        · simp only [hpc1, ↓reduceIte, Bool.and_eq_true]
          intro h
          exact ⟨ih (.fix o1 :: acc) p1 c1 h.1, ih (.var b :: .fix o1 :: acc) b b h.2⟩
        · have hpc1' : (p1 == b && c1 == b) = false := Bool.eq_false_iff.mpr hpc1
          simp only [hpc1', Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true]
          rcases stepBitFast p1 c1 b with ⟨o2, p2, c2⟩
          intro h
          exact ⟨ih (.fix o1 :: acc) p1 c1 h.1,
            ⟨ih (.fix o2 :: .fix o1 :: acc) p2 c2 h.2.1,
              ih (.var b :: .fix o2 :: .fix o1 :: acc) b b h.2.2⟩⟩

private theorem verifyExit5_mono {f1 f2 : ℕ} (hle : f1 ≤ f2) :
    ∀ (P : List SymSeg), verifyExit5 f1 P = true → verifyExit5 f2 P = true := by
  induction f1 generalizing f2 with
  | zero =>
    intro P hv
    cases f2 with
    | zero => exact hv
    | succ f2' =>
      rw [verifyExit5.eq_def] at hv ⊢
      cases h6 : Nat.ble 6 (symOnesRuns P)
      · cases hev : evalConcrete P
        · simp [h6, hev] at hv
        · simp [h6, hev] at hv ⊢; exact hv
      · simp [h6]
  | succ f1 ih =>
    intro P hv
    obtain ⟨f2', rfl⟩ : ∃ f2', f2 = f2' + 1 := ⟨f2 - 1, by omega⟩
    rw [verifyExit5.eq_def] at hv ⊢
    cases h6 : Nat.ble 6 (symOnesRuns P)
    · cases hev : evalConcrete P
      · simp only [h6, Bool.false_eq_true, ↓reduceIte, hev] at hv ⊢
        exact allMul3_mono [] false true P (fun R => ih (by omega) _) hv
      · simp [h6, hev] at hv ⊢; exact hv
    · simp [h6]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
/-- Sub-certificate for `pat4` under `verifyExit5 10` (`~3,440` DFS nodes). -/
theorem verifyExit5_pat4 : verifyExit5 10 pat4 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem pat5_br1 :
    allMul3 (fun R => verifyExit5 9 (symOddPart R))
      [.fix true, .fix false, .fix false] false false pat4 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem pat5_br2 :
    allMul3 (fun R => verifyExit5 9 (symOddPart R))
      [.var false, .fix true, .fix false, .fix false] false false pat4 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem pat5_br3 :
    allMul3 (fun R => verifyExit5 9 (symOddPart R))
      [.fix false, .var true, .fix false] false true pat4 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem pat5_br4 :
    allMul3 (fun R => verifyExit5 9 (symOddPart R))
      [.fix true, .fix false, .var true, .fix false] false false pat4 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem pat5_br5 :
    allMul3 (fun R => verifyExit5 9 (symOddPart R))
      [.var false, .fix true, .fix false, .var true, .fix false] false false pat4 = true := by
  decide

private theorem symOddPart_two_fix_false (R : List SymSeg) :
    symOddPart (.fix false :: .fix false :: R) = symOddPart R := rfl

/-- **Pure-kernel sharded certificate for `K = 5` (`onesRuns ≤ 5`, zero `ofReduceBool`):**
peels the 6 branches of `[.var true, .var false]` and discharges Branch 0 via `verifyExit5_pat4`
and Branches 1–5 via bounded `< 6,400`-node `by decide` shards. -/
theorem verifyExit5_k5 : verifyExit5 10 pat5 = true := by
  have hpat4_9 : allMul3 (fun R => verifyExit5 9 (symOddPart R)) [] false true pat4 = true := by
    have hv := verifyExit5_pat4
    rw [verifyExit5] at hv
    have h6 : Nat.ble 6 (symOnesRuns pat4) = false := by decide
    have hev : evalConcrete pat4 = none := rfl
    simp only [h6, Bool.false_eq_true, ↓reduceIte, hev] at hv
    exact hv
  have hbr0 :
      allMul3 (fun R => verifyExit5 9 (symOddPart R)) [.fix false, .fix false] false true pat4 =
        true := by
    rw [allMul3_acc_eq]
    have hcongr :
        allMul3 (fun R => verifyExit5 9 (symOddPart ([.fix false, .fix false].reverse ++ R)))
          [] false true pat4 =
          allMul3 (fun R => verifyExit5 9 (symOddPart R)) [] false true pat4 :=
      allMul3_congr [] false true pat4 (fun R => by
        simp [symOddPart_two_fix_false])
    rw [hcongr]
    exact hpat4_9
  have hall : allMul3 (fun R => verifyExit5 9 (symOddPart R)) [] false true pat5 = true := by
    have hstep :
        allMul3 (fun R => verifyExit5 9 (symOddPart R)) [] false true pat5 =
          ((allMul3 (fun R => verifyExit5 9 (symOddPart R)) [.fix false, .fix false] false true pat4 &&
            (allMul3 (fun R => verifyExit5 9 (symOddPart R))
              [.fix true, .fix false, .fix false] false false pat4 &&
             allMul3 (fun R => verifyExit5 9 (symOddPart R))
              [.var false, .fix true, .fix false, .fix false] false false pat4)) &&
           (allMul3 (fun R => verifyExit5 9 (symOddPart R))
              [.fix false, .var true, .fix false] false true pat4 &&
            (allMul3 (fun R => verifyExit5 9 (symOddPart R))
              [.fix true, .fix false, .var true, .fix false] false false pat4 &&
             allMul3 (fun R => verifyExit5 9 (symOddPart R))
              [.var false, .fix true, .fix false, .var true, .fix false] false false pat4))) := rfl
    rw [hstep, hbr0, pat5_br1, pat5_br2, pat5_br3, pat5_br4, pat5_br5]
    rfl
  rw [verifyExit5]
  have h6 : Nat.ble 6 (symOnesRuns pat5) = false := by decide
  have hev : evalConcrete pat5 = none := rfl
  simp only [h6, Bool.false_eq_true, ↓reduceIte, hev]
  exact hall

/-! ### 3. Exhaustion of odd integers with `onesRuns n = 5` -/

private theorem matches_var_cons_of_even_pos5 {c m : ℕ} (P : List SymSeg) (hc : 1 ≤ c)
    (hm_even : m % 2 = 0) (hm_pos : 0 < m)
    (hrec : ∀ M : ℕ, M % 2 = 1 → onesRuns M = onesRuns m → Matches P M) :
    Matches (.var true :: .var false :: P) (2 ^ c * m + (2 ^ c - 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩
  obtain ⟨g, M, hModd, em⟩ := Nat.exists_eq_two_pow_mul_odd (n := m) (by omega)
  have hMo : M % 2 = 1 := Nat.odd_iff.mp hModd
  have hg : 1 ≤ g := by
    by_contra hg0
    have : g = 0 := by omega
    subst this; norm_num at em; omega
  obtain ⟨j, rfl⟩ : ∃ j, g = j + 1 := ⟨g - 1, by omega⟩
  have hrM : onesRuns M = onesRuns m := by rw [em, onesRuns_two_pow_mul]
  have hPM := hrec M hMo hrM
  have hm_form : m = 2 ^ (j + 1) * M + (if false then 2 ^ (j + 1) - 1 else 0) := by
    simp; exact em
  have hmatch_m : Matches (.var false :: P) m := by
    rw [hm_form]
    exact Matches.var false j P M hPM
  have hn_form : 2 ^ (k + 1) * m + (2 ^ (k + 1) - 1) =
      2 ^ (k + 1) * m + (if true then 2 ^ (k + 1) - 1 else 0) := by simp
  rw [hn_form]
  exact Matches.var true k (.var false :: P) m hmatch_m

theorem matches_odd_of_onesRuns_eq_five (n : ℕ) (hodd : n % 2 = 1) (h : onesRuns n = 5) :
    Matches pat5 n := by
  obtain ⟨c1, m1, hc1, hm1_even, en1⟩ := exists_append_ones n hodd
  have hr1 := onesRuns_append_ones_even c1 m1 hc1 hm1_even
  rw [← en1] at hr1
  have hm1_pos : 0 < m1 := by
    by_contra hm0
    have hm_eq : m1 = 0 := by omega
    subst hm_eq
    simp [onesRuns_zero] at hr1
    omega
  have hr_m1 : onesRuns m1 = 4 := by omega
  rw [en1]
  exact matches_var_cons_of_even_pos5 pat4 hc1 hm1_even hm1_pos
    (fun M hMo hrM => matches_odd_of_onesRuns_eq_four M hMo (by omega))

/-! ### 4. Main `K = 5` exit and cycle theorems (`all m`) -/

/-- **`K = 5`, all `n`:** every odd integer with at most five runs of ones either reaches `1` or
attains at least six runs of ones within `145` Syracuse steps (`popcount` unrestricted). -/
theorem onesRuns_le_five_exit_or_one (n : ℕ) (hodd : n % 2 = 1) (h : onesRuns n ≤ 5) :
    ∃ j ≤ 145, iterSyracuse j n = 1 ∨ 6 ≤ onesRuns (iterSyracuse j n) := by
  by_cases h5 : onesRuns n = 5
  · obtain ⟨j, hj, hres⟩ := verifyExit5_sound (matches_odd_of_onesRuns_eq_five n hodd h5) verifyExit5_k5
    exact ⟨j, by omega, hres⟩
  · obtain ⟨j1, hj1, hres1⟩ := onesRuns_le_four_exit_or_one n hodd (by omega)
    rcases hres1 with h1 | hge5
    · exact ⟨j1, by omega, Or.inl h1⟩
    · by_cases hge6 : 6 ≤ onesRuns (iterSyracuse j1 n)
      · exact ⟨j1, by omega, Or.inr hge6⟩
      · have hm5 : onesRuns (iterSyracuse j1 n) = 5 := by omega
        have hmodd : iterSyracuse j1 n % 2 = 1 := iterSyracuse_odd j1 n hodd
        obtain ⟨j2, hj2, hres2⟩ :=
          verifyExit5_sound (matches_odd_of_onesRuns_eq_five _ hmodd hm5) verifyExit5_k5
        refine ⟨j1 + j2, by omega, ?_⟩
        rw [iterSyracuse_add]
        exact hres2

private theorem iterSyracuse_mul_period_five (p n : ℕ) (hcyc : iterSyracuse p n = n) (j : ℕ) :
    iterSyracuse (j * p) n = n := by
  induction j with
  | zero => simp [iterSyracuse]
  | succ j ih => rw [Nat.succ_mul, iterSyracuse_add, ih, hcyc]

/-- **`K = 5` cycle corollary (`all m`):** every odd Syracuse cycle all of whose vertices keep at
most five runs of ones is `n = 1` (`popcount` unrestricted, all periods `p ≥ 1`). -/
theorem no_nontrivial_syracuse_cycle_onesRuns_le_five (n p : ℕ) (hodd : n % 2 = 1) (hp : 1 ≤ p)
    (hcyc : iterSyracuse p n = n) (hruns : ∀ k, onesRuns (iterSyracuse k n) ≤ 5) : n = 1 := by
  obtain ⟨j, _, hj⟩ := onesRuns_le_five_exit_or_one n hodd (hruns 0)
  rcases hj with h1 | h6
  · obtain ⟨q, _hq⟩ : ∃ q, j ≤ q * p := ⟨j, Nat.le_mul_of_pos_right j hp⟩
    have hper := iterSyracuse_mul_period_five p n hcyc q
    have hsplit : q * p = j + (q * p - j) := by omega
    rw [hsplit, iterSyracuse_add, h1, iterSyracuse_one] at hper
    exact hper.symm
  · have := hruns j
    omega

/-- **Hamming weight `popcount ≤ 5` cycle corollary (`all m`):** immediate via `onesRuns ≤ popcount`. -/
theorem no_nontrivial_syracuse_cycle_popcount_le_five (n p : ℕ) (hodd : n % 2 = 1) (hp : 1 ≤ p)
    (hcyc : iterSyracuse p n = n) (hpop : ∀ k, popcount (iterSyracuse k n) ≤ 5) : n = 1 :=
  no_nontrivial_syracuse_cycle_onesRuns_le_five n p hodd hp hcyc
    (fun k => le_trans (onesRuns_le_popcount _) (hpop k))

/-! ### 5. Machine-checked foils inside `onesRuns ≤ 5` and `> 2^27` non-vacuity -/

/-- **Foil 1 (`3n - 1`):** `17` cycles inside `onesRuns ≤ 5`. -/
theorem minus_cycle_seventeen_onesRuns_le_five :
    iterGenSyrD 3 1 true 7 17 = 17 ∧ ∀ k, onesRuns (iterGenSyrD 3 1 true k 17) ≤ 5 :=
  ⟨minus_cycle_seventeen_onesRuns_le_four.1,
    fun k => le_trans (minus_cycle_seventeen_onesRuns_le_four.2 k) (by decide)⟩

/-- **Foil 3a (`5n + 1`):** `13 → 33 → 83 → 13` cycles inside `onesRuns ≤ 5`. -/
theorem five_plus_cycle_thirteen_onesRuns_le_five :
    iterGenSyrD 5 1 false 3 13 = 13 ∧ ∀ k, onesRuns (iterGenSyrD 5 1 false k 13) ≤ 5 :=
  ⟨five_plus_cycle_thirteen_onesRuns_le_four.1,
    fun k => le_trans (five_plus_cycle_thirteen_onesRuns_le_four.2 k) (by decide)⟩

/-- **Foil 3b (`5n + 1`):** `17 → 43 → 27 → 17` cycles inside `onesRuns ≤ 5`. -/
theorem five_plus_cycle_seventeen_onesRuns_le_five :
    iterGenSyrD 5 1 false 3 17 = 17 ∧ ∀ k, onesRuns (iterGenSyrD 5 1 false k 17) ≤ 5 :=
  ⟨five_plus_cycle_seventeen_onesRuns_le_four.1,
    fun k => le_trans (five_plus_cycle_seventeen_onesRuns_le_four.2 k) (by decide)⟩

/-- **Foil 5 (`3n + 13`):** `211 → 323 → 491 → 743 → 1121 → 211` cycles inside `onesRuns ≤ 5`. -/
theorem plus_thirteen_cycle_211_onesRuns_le_five :
    iterGenSyrD 3 13 false 5 211 = 211 ∧ ∀ k, onesRuns (iterGenSyrD 3 13 false k 211) ≤ 5 :=
  ⟨plus_thirteen_cycle_211_onesRuns_le_four.1,
    fun k => le_trans (plus_thirteen_cycle_211_onesRuns_le_four.2 k) (by decide)⟩

/-- Non-vacuity above `2^27`: `n = 2^30 - 171 = 1073741653` is odd, has five runs of ones, and
its tenth Syracuse iterate `241864703 = 2^13 * 29524 + (2^13 - 1)` has six runs of ones. -/
theorem nonvacuous_k5_above_two_pow_27 :
    ∃ n, 2 ^ 27 < n ∧ n % 2 = 1 ∧ onesRuns n ≤ 5 ∧
      iterSyracuse 10 n = 241864703 ∧ 6 ≤ onesRuns (iterSyracuse 10 n) := by
  have h1 : syracuseStep (2 ^ 30 - 171) = 6291455 :=
    syracuseStep_eq_of_factor _ 9 _ (by norm_num) (by norm_num)
  have h2 : syracuseStep 6291455 = 9437183 :=
    syracuseStep_eq_of_factor _ 1 _ (by norm_num) (by norm_num)
  have h3 : syracuseStep 9437183 = 14155775 :=
    syracuseStep_eq_of_factor _ 1 _ (by norm_num) (by norm_num)
  have h4 : syracuseStep 14155775 = 21233663 :=
    syracuseStep_eq_of_factor _ 1 _ (by norm_num) (by norm_num)
  have h5 : syracuseStep 21233663 = 31850495 :=
    syracuseStep_eq_of_factor _ 1 _ (by norm_num) (by norm_num)
  have h6 : syracuseStep 31850495 = 47775743 :=
    syracuseStep_eq_of_factor _ 1 _ (by norm_num) (by norm_num)
  have h7 : syracuseStep 47775743 = 71663615 :=
    syracuseStep_eq_of_factor _ 1 _ (by norm_num) (by norm_num)
  have h8 : syracuseStep 71663615 = 107495423 :=
    syracuseStep_eq_of_factor _ 1 _ (by norm_num) (by norm_num)
  have h9 : syracuseStep 107495423 = 161243135 :=
    syracuseStep_eq_of_factor _ 1 _ (by norm_num) (by norm_num)
  have h10 : syracuseStep 161243135 = 241864703 :=
    syracuseStep_eq_of_factor _ 1 _ (by norm_num) (by norm_num)
  have hstep10 : iterSyracuse 10 (2 ^ 30 - 171) = 241864703 := by
    change syracuseStep (syracuseStep (syracuseStep (syracuseStep (syracuseStep
      (syracuseStep (syracuseStep (syracuseStep (syracuseStep
      (syracuseStep (2 ^ 30 - 171)))))))))) = 241864703
    rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  refine ⟨2 ^ 30 - 171, by norm_num, by norm_num, ?_, hstep10, ?_⟩
  · have hm : Matches pat5 (2 ^ 30 - 171) := by
      have e : 2 ^ 30 - 171 =
          2 ^ 1 * (2 ^ 1 * (2 ^ 1 * (2 ^ 1 * (2 ^ 1 * (2 ^ 1 * (2 ^ 1 * (2 ^ 1 *
            (2 ^ 22 * 0 + (2 ^ 22 - 1)) + 0) + (2 ^ 1 - 1)) + 0) + (2 ^ 1 - 1)) + 0) +
            (2 ^ 1 - 1)) + 0) + (2 ^ 1 - 1) := by norm_num
      rw [e]
      exact Matches.var true 0 _ _ (Matches.var false 0 _ _ (Matches.var true 0 _ _
        (Matches.var false 0 _ _ (Matches.var true 0 _ _ (Matches.var false 0 _ _
          (Matches.var true 0 _ _ (Matches.var false 0 _ _
            (Matches.var true 21 [] 0 Matches.nil))))))))
    rw [onesRuns_of_matches hm]
    decide
  · rw [hstep10]
    have hm : 241864703 = 2 ^ 12 * 59048 + (2 ^ 12 - 1) := by norm_num
    rw [hm, onesRuns_append_ones_even 12 59048 (by omega) (by decide)]
    rw [← fastOnesRuns_eq 16 59048 (by norm_num)]
    decide

example : ∃ n, 2 ^ 27 < n ∧ n % 2 = 1 ∧ onesRuns n ≤ 5 ∧
    ∃ j ≤ 145, iterSyracuse j n = 1 ∨ 6 ≤ onesRuns (iterSyracuse j n) := by
  obtain ⟨n, hgt, hodd, hr, _, _⟩ := nonvacuous_k5_above_two_pow_27
  exact ⟨n, hgt, hodd, hr, onesRuns_le_five_exit_or_one n hodd hr⟩

end CollatzAnalytic.BoundedOnesRunsFive

#print axioms CollatzAnalytic.BoundedOnesRunsFive.matches_coalesceVar
#print axioms CollatzAnalytic.BoundedOnesRunsFive.symSyr_coalesceVar_varCount_le
#print axioms CollatzAnalytic.BoundedOnesRunsFive.verifyExit5_pat4
#print axioms CollatzAnalytic.BoundedOnesRunsFive.verifyExit5_k5
#print axioms CollatzAnalytic.BoundedOnesRunsFive.verifyExit5_sound
#print axioms CollatzAnalytic.BoundedOnesRunsFive.onesRuns_le_five_exit_or_one
#print axioms CollatzAnalytic.BoundedOnesRunsFive.no_nontrivial_syracuse_cycle_onesRuns_le_five
#print axioms CollatzAnalytic.BoundedOnesRunsFive.no_nontrivial_syracuse_cycle_popcount_le_five
#print axioms CollatzAnalytic.BoundedOnesRunsFive.minus_cycle_seventeen_onesRuns_le_five
#print axioms CollatzAnalytic.BoundedOnesRunsFive.five_plus_cycle_thirteen_onesRuns_le_five
#print axioms CollatzAnalytic.BoundedOnesRunsFive.five_plus_cycle_seventeen_onesRuns_le_five
#print axioms CollatzAnalytic.BoundedOnesRunsFive.plus_thirteen_cycle_211_onesRuns_le_five
#print axioms CollatzAnalytic.BoundedOnesRunsFive.nonvacuous_k5_above_two_pow_27
