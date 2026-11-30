/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.ClusterSymCrossFiber

/-!
# Barrier `B-49`: Top-Register Jacobsthal Carry-Unzipping Evades Lexicographic `(cells.length, totalVarCount, gapSum)` Ranking

Proves that although `ClusterSymTape.stepReSeparate` resolves both `B-48` (`cells.length` never
increases) and `B-45` (`totalVarCount` never increases), lexicographic descent on
`(cells.length, totalVarCount, -gapSum)` — i.e. assuming tying on `(cells.length, totalVarCount)`
forces `gapSum` not to expand arbitrarily — fails globally:

For every height floor `M`, every register count `K ≥ 1`, and every expansion jump `B`, the explicit
`K`-register relay family `jacobsthalUnzipTape (M + B + 1) K` with all-fixed bit patterns
(`fixBits`, `totalVarCount = 0`) satisfies:
1. `M < t.eval` and `t.cells.length = K` (`DisjointTape t`, `ClusterSymTape.Valid`);
2. `t.stepReSeparate.cells.length = K` and `totalVarCount = 0 → 0` (exact tie on both invariants);
3. `t.eval < syracuseStep t.eval` (`syracuseVal = 1` rising step);
4. `t.gapSum + B ≤ t.stepReSeparate.gapSum` (a top Jacobsthal cluster `J_m = (4^m - 1) / 3`
   unzips into `2m` trailing zeros in one carry-relay step, growing `gapSum` by `2m - 1 ≥ B`).

**Live Escape:** `BiRadixCarrySystem.cycle_min_disjoint_gapSum_lt_bitHeight` (`{2, 3, ∞}`
archimedean height clamp `gapSum < bitHeight`) plus `J_m ↦ 1` popcount burnout.

**Ledger ID:** `B-49` (`top_jacobsthal_carry_unzip_gapSum_barrier`).
-/

namespace CollatzSynthesis.TopJacobsthalUnzipBarrier

open CollatzLean
open CollatzAnalytic.BoundedOnesRunsThree
open CollatzAnalytic.BoundedOnesRunsFive
open CollatzAnalytic.ClusterSymCrossFiber

/-! ## 1. Canonical all-`fix` `SymSeg` encoding (`varCount = 0`) -/

/-- Encode any natural number `n` into its exact LSB-first all-`.fix` bit pattern (`varCount = 0`). -/
def fixBits : ℕ → List SymSeg
  | 0 => []
  | n + 1 => .fix ((n + 1) % 2 == 1) :: fixBits ((n + 1) / 2)
termination_by n => n

theorem varCount_fixBits : ∀ n : ℕ, varCount (fixBits n) = 0
  | 0 => by rw [fixBits]; rfl
  | n + 1 => by
    rw [fixBits]
    simpa [varCount] using varCount_fixBits ((n + 1) / 2)

theorem matches_fixBits : ∀ n : ℕ, Matches (fixBits n) n
  | 0 => by rw [fixBits]; exact Matches.nil
  | n + 1 => by
    rw [fixBits]
    have hih := matches_fixBits ((n + 1) / 2)
    have hm := Matches.fix ((n + 1) % 2 == 1) (fixBits ((n + 1) / 2)) ((n + 1) / 2) hih
    have heq : 2 * ((n + 1) / 2) + (((n + 1) % 2 == 1) : Bool).toNat = n + 1 := by
      rcases Nat.mod_two_eq_zero_or_one (n + 1) with h0 | h1
      · have hb : ((n + 1) % 2 == 1) = false := by simp [h0]
        rw [hb]; simp [Bool.toNat]; omega
      · have hb : ((n + 1) % 2 == 1) = true := by simp [h1]
        rw [hb]; simp [Bool.toNat]; omega
    rwa [heq] at hm
termination_by n => n

/-- Lift any `ClusterTape` to an all-`.fix` `ClusterSymTape` (`totalVarCount = 0`). -/
def toFixSymTape (t : ClusterTape) : ClusterSymTape :=
  { tape := t
    p0 := fixBits t.c0
    cellPats := t.cells.map (fun gc => fixBits gc.2) }

private theorem forall₂_matches_fixBits :
    ∀ cells : List (ℕ × ℕ), List.Forall₂ (fun P gc => Matches P gc.2) (cells.map (fun gc => fixBits gc.2)) cells
  | [] => List.Forall₂.nil
  | gc :: rest => List.Forall₂.cons (matches_fixBits gc.2) (forall₂_matches_fixBits rest)

private theorem sum_map_varCount_fixBits :
    ∀ cells : List (ℕ × ℕ), ((cells.map (fun gc => fixBits gc.2)).map varCount).sum = 0
  | [] => rfl
  | gc :: rest => by
    simp only [List.map_cons, List.sum_cons, varCount_fixBits]
    simpa using sum_map_varCount_fixBits rest

theorem toFixSymTape_valid {t : ClusterTape} (ht : DisjointTape t) :
    (toFixSymTape t).Valid :=
  ⟨ht, matches_fixBits t.c0, by simp [toFixSymTape], forall₂_matches_fixBits t.cells⟩

theorem toFixSymTape_totalVarCount (t : ClusterTape) :
    (toFixSymTape t).totalVarCount = 0 := by
  unfold ClusterSymTape.totalVarCount toFixSymTape
  rw [varCount_fixBits, sum_map_varCount_fixBits]

/-! ## 2. Jacobsthal top-register family & `K`-relay carry unzipping -/

/-- Jacobsthal sequence `J_m = (4^m - 1) / 3`, satisfying `3 * J_m + 1 = 2 ^ (2 * m)`. -/
def jacobsthal : ℕ → ℕ
  | 0 => 0
  | m + 1 => 4 * jacobsthal m + 1

theorem jacobsthal_eq : ∀ m : ℕ, 3 * jacobsthal m + 1 = 2 ^ (2 * m)
  | 0 => rfl
  | m + 1 => by
    unfold jacobsthal
    have ih := jacobsthal_eq m
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, Nat.pow_add, show 2 ^ 2 = 4 by decide]
    omega

theorem jacobsthal_pos_odd : ∀ m : ℕ, 1 ≤ m → 1 ≤ jacobsthal m ∧ jacobsthal m % 2 = 1
  | 0, hm => by omega
  | _ + 1, _ => by unfold jacobsthal; omega

theorem jacobsthal_pow_le : ∀ m : ℕ, 1 ≤ m → 2 ^ (2 * (m - 1)) ≤ jacobsthal m
  | 0, hm => by omega
  | 1, _ => by decide
  | m + 2, _ => by
    have ih := jacobsthal_pow_le (m + 1) (by omega)
    have hm2 : m + 2 - 1 = m + 1 := by omega
    have hm1 : m + 1 - 1 = m := by omega
    rw [hm2]
    rw [hm1] at ih
    unfold jacobsthal
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, Nat.pow_add, show 2 ^ 2 = 4 by decide]
    omega

/-- Explicit `K`-register Jacobsthal carry-relay tape (`c0 = 7`, `(K-2)` middle `(3, 3)` relays, top `(g, J_m)`). -/
def jacobsthalUnzipTape (m K : ℕ) : ClusterTape :=
  if K ≤ 1 then ClusterTape.mk 7 [(4, jacobsthal m)]
  else ClusterTape.mk 7 ((4, 3) :: (List.replicate (K - 2) (3, 3) ++ [(3, jacobsthal m)]))

private theorem disjointCells_rep3_jacobsthal (r m : ℕ) (hm : 1 ≤ m) :
    DisjointCells 3 (List.replicate r (3, 3) ++ [(3, jacobsthal m)]) := by
  induction r with
  | zero =>
    have hpo := jacobsthal_pos_odd m hm
    exact ⟨by decide, hpo.1, hpo.2, by decide, trivial⟩
  | succ k ih =>
    simpa [List.replicate_succ] using ⟨by decide, by decide, by decide, by decide, ih⟩

theorem jacobsthalUnzipTape_disjoint (m K : ℕ) (hm : 1 ≤ m) :
    DisjointTape (jacobsthalUnzipTape m K) := by
  unfold jacobsthalUnzipTape DisjointTape
  by_cases hK : K ≤ 1
  · simp only [hK, ↓reduceIte, DisjointCells]
    have hpo := jacobsthal_pos_odd m hm
    exact ⟨by decide, by decide, by decide, hpo.1, hpo.2, by decide, trivial⟩
  · simp only [hK, ↓reduceIte, DisjointCells]
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      disjointCells_rep3_jacobsthal (K - 2) m hm⟩

theorem jacobsthalUnzipTape_cells_length (m K : ℕ) (hK : 1 ≤ K) :
    (jacobsthalUnzipTape m K).cells.length = K := by
  unfold jacobsthalUnzipTape
  by_cases hK1 : K ≤ 1
  · simp [hK1]; omega
  · simp [hK1]; omega

private theorem evalCells_pos_ge_head :
    ∀ (cells : List (ℕ × ℕ)), cells ≠ [] →
      ∃ g c rest, cells = (g, c) :: rest ∧ 2 ^ g * c ≤ evalCells cells
  | [], hne => absurd rfl hne
  | (g, c) :: rest, _ => by
    refine ⟨g, c, rest, rfl, ?_⟩
    unfold evalCells
    exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)

private theorem evalCells_tail_jacobsthal (r m g : ℕ) (_hg : 3 ≤ g) (hm : 1 ≤ m) :
    2 ^ (2 * m) ≤ evalCells (List.replicate r (g, 3) ++ [(3, jacobsthal m)]) := by
  induction r with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, evalCells, Nat.add_zero]
    have hp := jacobsthal_pow_le m hm
    have hmul : 2 ^ 3 * 2 ^ (2 * (m - 1)) ≤ 2 ^ 3 * jacobsthal m := Nat.mul_le_mul_left _ hp
    have hge : 2 ^ (2 * m) ≤ 2 ^ 3 * 2 ^ (2 * (m - 1)) := by
      have hexp : 2 * m ≤ 3 + 2 * (m - 1) := by omega
      rw [← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) hexp
    exact le_trans hge hmul
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, evalCells]
    have hp3 : 1 ≤ 2 ^ g := Nat.one_le_two_pow
    have hmul : 2 ^ (2 * m) ≤ 2 ^ g * (3 + evalCells (List.replicate k (g, 3) ++ [(3, jacobsthal m)])) := by
      have h1 : evalCells (List.replicate k (g, 3) ++ [(3, jacobsthal m)]) ≤
          3 + evalCells (List.replicate k (g, 3) ++ [(3, jacobsthal m)]) := Nat.le_add_left _ 3
      have h2 : 1 * 2 ^ (2 * m) ≤ 2 ^ g * evalCells (List.replicate k (g, 3) ++ [(3, jacobsthal m)]) :=
        Nat.mul_le_mul hp3 ih
      have h3 : 2 ^ g * evalCells (List.replicate k (g, 3) ++ [(3, jacobsthal m)]) ≤
          2 ^ g * (3 + evalCells (List.replicate k (g, 3) ++ [(3, jacobsthal m)])) :=
        Nat.mul_le_mul_left _ h1
      omega
    exact hmul

theorem jacobsthalUnzipTape_eval_ge (m K : ℕ) (hm : 1 ≤ m) :
    2 ^ (2 * m) ≤ (jacobsthalUnzipTape m K).eval := by
  unfold jacobsthalUnzipTape ClusterTape.eval
  by_cases hK : K ≤ 1
  · simp only [hK, ↓reduceIte, evalCells]
    have hp := jacobsthal_pow_le m hm
    have hmul : 2 ^ 4 * 2 ^ (2 * (m - 1)) ≤ 2 ^ 4 * jacobsthal m := Nat.mul_le_mul_left _ hp
    have hge : 2 ^ (2 * m) ≤ 2 ^ 4 * 2 ^ (2 * (m - 1)) := by
      rw [← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · simp only [hK, ↓reduceIte, evalCells]
    have htail := evalCells_tail_jacobsthal (K - 2) m 3 (by decide) hm
    have hge : 2 ^ (2 * m) ≤ 2 ^ 4 * (3 + evalCells (List.replicate (K - 2) (3, 3) ++ [(3, jacobsthal m)])) := by
      have hp4 : 1 ≤ 2 ^ 4 := by decide
      have h1 : 1 * 2 ^ (2 * m) ≤ 2 ^ 4 * evalCells (List.replicate (K - 2) (3, 3) ++ [(3, jacobsthal m)]) :=
        Nat.mul_le_mul hp4 htail
      have h2 : 2 ^ 4 * evalCells (List.replicate (K - 2) (3, 3) ++ [(3, jacobsthal m)]) ≤
          2 ^ 4 * (3 + evalCells (List.replicate (K - 2) (3, 3) ++ [(3, jacobsthal m)])) :=
        Nat.mul_le_mul_left _ (Nat.le_add_left _ 3)
      omega
    omega

private theorem val2_odd_local_b49 (m : ℕ) (hm : m % 2 = 1) : val2 m = 0 := by
  rw [val2]
  have hne : ¬ (0 < m ∧ m % 2 = 0) := by omega
  simp [hne]

private theorem val2_two_pow_mul_odd_b49 :
    ∀ (v t : ℕ), t % 2 = 1 → val2 (2 ^ v * t) = v
  | 0, t, ht => by simpa using val2_odd_local_b49 t ht
  | v + 1, t, ht => by
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ v) 2, Nat.mul_assoc]
    have hpos : 0 < 2 * (2 ^ v * t) :=
      Nat.mul_pos (by decide) (Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) (by omega))
    have hev : (2 * (2 ^ v * t)) % 2 = 0 := by omega
    rw [val2]
    simp only [hpos, hev, and_self, ↓reduceDIte]
    have hdiv : (2 * (2 ^ v * t)) / 2 = 2 ^ v * t := by omega
    rw [hdiv, val2_two_pow_mul_odd_b49 v t ht]

private theorem stepCells_relay_jacobsthal :
    ∀ (r m : ℕ), 1 ≤ m →
      let cs := List.replicate r (3, 3) ++ [(3, jacobsthal m)]
      (stepCellsMul3AddQ 1 3 cs).1 = 1 ∧
      (stepCellsMul3AddQ 1 3 cs).2.1.cells.length = r + 1 ∧
      (stepCellsMul3AddQ 1 3 cs).2.2 = 2 * m
  | 0, m, hm => by
    simp only [List.replicate_zero, List.nil_append, stepCellsMul3AddQ]
    have hv3 : val2 (3 * 3 + 1) = 1 := by
      rw [show 3 * 3 + 1 = 2 ^ 1 * 5 by decide]
      exact val2_two_pow_mul_odd_b49 1 5 (by decide)
    have hop3 : oddPart (3 * 3 + 1) = 5 := by
      rw [show 3 * 3 + 1 = 2 ^ 1 * 5 by decide]
      exact oddPart_two_pow_mul_odd_62 1 5 (by decide)
    rw [hv3, hop3]
    simp only [show ¬ (3 < 1) by decide, ↓reduceIte, show (1 : ℕ) ≠ 3 by decide]
    have hq : 5 / 2 ^ (3 - 1) = 1 := by decide
    rw [hq]
    have hjeq := jacobsthal_eq m
    have hvj : val2 (3 * jacobsthal m + 1) = 2 * m := by
      rw [hjeq]
      simpa using val2_two_pow_mul_odd_b49 (2 * m) 1 (by decide)
    exact ⟨trivial, rfl, hvj⟩
  | k + 1, m, hm => by
    have ih := stepCells_relay_jacobsthal k m hm
    simp only [List.replicate_succ, List.cons_append]
    dsimp only [stepCellsMul3AddQ]
    have hv3 : val2 (3 * 3 + 1) = 1 := by
      rw [show 3 * 3 + 1 = 2 ^ 1 * 5 by decide]
      exact val2_two_pow_mul_odd_b49 1 5 (by decide)
    have hop3 : oddPart (3 * 3 + 1) = 5 := by
      rw [show 3 * 3 + 1 = 2 ^ 1 * 5 by decide]
      exact oddPart_two_pow_mul_odd_62 1 5 (by decide)
    rw [hv3, hop3]
    simp only [show ¬ (3 < 1) by decide, ↓reduceIte, show (1 : ℕ) ≠ 3 by decide]
    have hq : 5 / 2 ^ (3 - 1) = 1 := by decide
    rw [hq]
    dsimp only at ih ⊢
    exact ⟨trivial, by simp [ih.2.1], ih.2.2⟩

private theorem jacobsthalUnzipTape_step_metrics (m K : ℕ) (hm : 1 ≤ m) (hK : 1 ≤ K) :
    let t := jacobsthalUnzipTape m K
    syracuseVal t.eval = 1 ∧
    t.stepReSeparate.cells.length = K ∧
    t.topCarryVal = 2 * m ∧
    t.eval < syracuseStep t.eval ∧
    t.gapSum + (2 * m - 1) = t.stepReSeparate.gapSum := by
  have hdisj := jacobsthalUnzipTape_disjoint m K hm
  have hlen := jacobsthalUnzipTape_cells_length m K hK
  have hsnd := stepReSeparate_sound (jacobsthalUnzipTape m K) hdisj
  have hv7 : val2 (3 * 7 + 1) = 1 := by
    rw [show 3 * 7 + 1 = 2 ^ 1 * 11 by decide]
    exact val2_two_pow_mul_odd_b49 1 11 (by decide)
  have hop7 : oddPart (3 * 7 + 1) = 11 := by
    rw [show 3 * 7 + 1 = 2 ^ 1 * 11 by decide]
    exact oddPart_two_pow_mul_odd_62 1 11 (by decide)
  have hmetrics :
      (stepCellsMul3AddQ 1 (jacobsthalUnzipTape m K).c0 (jacobsthalUnzipTape m K).cells).1 = 1 ∧
      (jacobsthalUnzipTape m K).stepReSeparate.cells.length = K ∧
      (jacobsthalUnzipTape m K).topCarryVal = 2 * m := by
    unfold CollatzLean.ClusterTape.stepReSeparate CollatzLean.ClusterTape.topCarryVal
      jacobsthalUnzipTape
    by_cases hK1 : K ≤ 1
    · simp only [hK1, ↓reduceIte, stepCellsMul3AddQ]
      rw [hv7, hop7]
      simp only [show ¬ (4 < 1) by decide, ↓reduceIte, show (1 : ℕ) ≠ 4 by decide]
      have hq : 11 / 2 ^ (4 - 1) = 1 := by decide
      rw [hq]
      have hvj : val2 (3 * jacobsthal m + 1) = 2 * m := by
        rw [jacobsthal_eq m]
        simpa using val2_two_pow_mul_odd_b49 (2 * m) 1 (by decide)
      refine ⟨trivial, ?_, hvj⟩
      simp; omega
    · simp only [hK1, ↓reduceIte, stepCellsMul3AddQ]
      rw [hv7, hop7]
      simp only [show ¬ (4 < 1) by decide, ↓reduceIte, show (1 : ℕ) ≠ 4 by decide]
      have hq : 11 / 2 ^ (4 - 1) = 1 := by decide
      rw [hq]
      have hrel := stepCells_relay_jacobsthal (K - 2) m hm
      dsimp only at hrel
      refine ⟨trivial, ?_, hrel.2.2⟩
      simp [hrel.2.1]; omega
  have hsv : syracuseVal (jacobsthalUnzipTape m K).eval = 1 := by
    rw [hsnd.1, hmetrics.1]
  have hgt : (jacobsthalUnzipTape m K).eval < syracuseStep (jacobsthalUnzipTape m K).eval := by
    have hpos : 1 ≤ (jacobsthalUnzipTape m K).eval := (disjointTape_eval_pos_odd hdisj).1
    have hfact := two_pow_val2_mul_oddPart (3 * (jacobsthalUnzipTape m K).eval + 1) (by omega)
    change 2 ^ syracuseVal (jacobsthalUnzipTape m K).eval *
        syracuseStep (jacobsthalUnzipTape m K).eval =
      3 * (jacobsthalUnzipTape m K).eval + 1 at hfact
    rw [hsv, pow_one] at hfact
    omega
  have htel := stepReSeparate_gapSum_telescopes (jacobsthalUnzipTape m K) hdisj
    (by rw [hmetrics.2.1, hlen])
  rw [hsv, hmetrics.2.2] at htel
  refine ⟨hsv, hmetrics.2.1, hmetrics.2.2, hgt, ?_⟩
  omega

/-! ## 3. Barrier `B-49`: Machine-checked theorem & `> 2^27` non-vacuity -/

/-- **Barrier `B-49` (`top_jacobsthal_carry_unzip_gapSum_barrier`):**
Even when BOTH `cells.length` AND `SymSeg` `totalVarCount` tie across `ClusterSymTape.stepReSeparate`,
a rising Syracuse step (`t.eval < syracuseStep t.eval`) can expand `gapSum` by an arbitrary jump `B`
via top-register Jacobsthal carry unzipping (`K`-register relay into `J_{M+B+1}`). -/
theorem top_jacobsthal_carry_unzip_gapSum_barrier :
    ∀ (M K B : ℕ), 1 ≤ K →
      ∃ st st' : ClusterSymTape,
        st.Valid ∧ st'.Valid ∧
        st'.tape = st.tape.stepReSeparate ∧
        M < st.tape.eval ∧
        st.tape.cells.length = K ∧
        st'.tape.cells.length = K ∧
        st.totalVarCount = 0 ∧
        st'.totalVarCount = 0 ∧
        st.tape.eval < syracuseStep st.tape.eval ∧
        st.tape.gapSum + B ≤ st'.tape.gapSum := by
  intro M K B hK
  set m := M + B + 1
  have hm : 1 ≤ m := by omega
  set t0 := jacobsthalUnzipTape m K
  have hdisj0 := jacobsthalUnzipTape_disjoint m K hm
  have hlen0 := jacobsthalUnzipTape_cells_length m K hK
  have hmet := jacobsthalUnzipTape_step_metrics m K hm hK
  have hsnd := stepReSeparate_sound t0 hdisj0
  refine ⟨toFixSymTape t0, toFixSymTape t0.stepReSeparate,
    toFixSymTape_valid hdisj0, toFixSymTape_valid hsnd.2.2.1, rfl, ?_,
    hlen0, hmet.2.1, toFixSymTape_totalVarCount _, toFixSymTape_totalVarCount _,
    hmet.2.2.2.1, ?_⟩
  · have hM_lt : M < 2 ^ (2 * m) := lt_trans (by omega : M < 2 * m) Nat.lt_two_pow_self
    exact lt_of_lt_of_le hM_lt (jacobsthalUnzipTape_eval_ge m K hm)
  · have hjump : B ≤ 2 * m - 1 := by dsimp [m]; omega
    exact le_trans (Nat.add_le_add_left hjump _) hmet.2.2.2.2.le

/-- `> 2^27` non-vacuity witness: `m = 15, K = 3` exceeds `2^27` and jumps `gapSum` by `+29`
while `(cells.length, totalVarCount) = (3, 0) ↦ (3, 0)`. -/
example :
    let st := toFixSymTape (jacobsthalUnzipTape 15 3)
    let st' := toFixSymTape st.tape.stepReSeparate
    2 ^ 27 < st.tape.eval ∧
    st.Valid ∧ st'.Valid ∧
    st.tape.cells.length = 3 ∧ st'.tape.cells.length = 3 ∧
    st.totalVarCount = 0 ∧ st'.totalVarCount = 0 ∧
    st.tape.eval < syracuseStep st.tape.eval ∧
    st.tape.gapSum + 29 = st'.tape.gapSum := by
  have hdisj := jacobsthalUnzipTape_disjoint 15 3 (by decide)
  have hsnd := stepReSeparate_sound (jacobsthalUnzipTape 15 3) hdisj
  have hlen := jacobsthalUnzipTape_cells_length 15 3 (by decide)
  have hmet := jacobsthalUnzipTape_step_metrics 15 3 (by decide) (by decide)
  have hev : 2 ^ 27 < (jacobsthalUnzipTape 15 3).eval := by
    have h1 : 2 ^ 27 < 2 ^ (2 * 15) := Nat.pow_lt_pow_right (by decide) (by decide)
    exact lt_of_lt_of_le h1 (jacobsthalUnzipTape_eval_ge 15 3 (by decide))
  exact ⟨hev, toFixSymTape_valid hdisj, toFixSymTape_valid hsnd.2.2.1, hlen, hmet.2.1,
    toFixSymTape_totalVarCount _, toFixSymTape_totalVarCount _, hmet.2.2.2.1, hmet.2.2.2.2⟩

#print axioms top_jacobsthal_carry_unzip_gapSum_barrier

end CollatzSynthesis.TopJacobsthalUnzipBarrier
