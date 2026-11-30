/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzLean.ClusterCollisionCalculus
import CollatzLean.GenAffineStepOddD
import CollatzAnalytic.BoundedOnesRunsFive
import CollatzAnalytic.MacroClusterCycleExclusion

/-!
# Cross-Fiber Two-Scale Carry-Transfer Carrier: `ClusterTape` × `SymSeg` (Phase 77 Side A)

Resolves the dual blind spots between Barrier `B-48` (`MacroClusterSplittingBarrier.lean`, where
coarse `ClusterTape.stepExact` erases collided registers into an opaque integer) and Barrier
`B-45` (`SymbolicConveyorBeltBarrier.lean`, where `SymSeg` tracks `varCount` while forgetting exact
gap widths):

1. **Multi-Register `{0, 1, 2}` Carry-Transfer Re-Separation (`DisjointTape`, `stepMul3AddQ`,
   `stepReSeparate`):**
   Every disjoint `K`-register `ClusterTape` (`c_{j-1} < 2^{g_j}`) satisfies `3 * c_j + q < 3 * 2^{g_{j+1}}`
   for `q ∈ {0, 1, 2}`. Thus a collision either absorbs `c_j` completely (`v_0 ≥ g_1`, shrinking
   `cells.length` strictly by `1` while injecting `q' ∈ {1, 2}`) OR re-separates `op_0` modulo
   `2^{g_1 - v_0}` into an odd core `r_low < 2^{g_1 - v_0}` plus bounded carry `q' ∈ {0, 1, 2}`
   preserving `DisjointTape` across all `K` registers (`stepReSeparate_sound`).
2. **Telescoping Gap-Stokes Law (`stepReSeparate_gapSum_telescopes`):**
   Whenever `cells.length` ties, `t'.gapSum + syracuseVal t.eval = t.gapSum + t.topCarryVal`.
3. **Two-Scale `ClusterSymTape` Monotonicity (`clusterSymTape_stepReSeparate_exists`):**
   Combining `SymSeg` prefix truncation (`matches_mod_two_pow_varCount_le`) and `{0, 1, 2}` carry
   injection (`matches_mul3_add_q_oddPart_varCount_le`), both macroscopic `cells.length` and
   microscopic `totalVarCount` / `maxVarCount` are **monotonically non-increasing** across every step.
4. **Cross-Fiber `B-48` `mod4_drop` Recovery & `{2, 3, ∞}` Gap Budget:**
   `splittingTape_reSeparate_three_step_mod4_drop` proves that `B-48`'s `splittingTape L K`
   preserves `K` disjoint registers through `7 ↦ 3 ↦ 5 ≡ 1 (mod 4)` and hits `v = 3 ≥ 2` absorption
   on step `3`. `cycle_min_disjointTape_gap_bounds` connects `2 ^ gapSum ≤ x0` and
   `MacroClusterCycleExclusion.cycle_min_multiCluster_gap_lt_266`.
-/

namespace CollatzAnalytic.ClusterSymCrossFiber

open CollatzLean
open CollatzAnalytic.BoundedOnesRunsCycle
open CollatzAnalytic.BoundedOnesRunsThree
open CollatzAnalytic.BoundedOnesRunsFive
open CollatzAnalytic.MacroClusterCycleExclusion

/-! ## 1. Disjoint `ClusterTape` invariant, `gapSum`, and basic arithmetic helpers -/

/-- Structural cluster separation: each `c_{j-1}` lies strictly below `2 ^ g_j` (`1 ≤ g_j`, `c_j` odd). -/
def DisjointCells : ℕ → List (ℕ × ℕ) → Prop
  | _, [] => True
  | prev, (g, c) :: rest => 1 ≤ g ∧ 1 ≤ c ∧ c % 2 = 1 ∧ prev < 2 ^ g ∧ DisjointCells c rest

/-- Canonical disjoint multi-register tape invariant (`1 ≤ c0`, `c0` odd, all clusters separated). -/
def DisjointTape (t : ClusterTape) : Prop :=
  1 ≤ t.c0 ∧ t.c0 % 2 = 1 ∧ DisjointCells t.c0 t.cells

/-- Total binary zero-gap budget `∑ g_j` across upper registers. -/
def gapSumCells : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (g, _) :: rest => g + gapSumCells rest

/-- Total gap sum `∑ g_j` of a `ClusterTape`. -/
def _root_.CollatzLean.ClusterTape.gapSum (t : ClusterTape) : ℕ :=
  gapSumCells t.cells

private theorem evalCells_even_of_disjoint :
    ∀ (prev : ℕ) (cells : List (ℕ × ℕ)), DisjointCells prev cells → evalCells cells % 2 = 0
  | _, [], _ => rfl
  | _, (g, c) :: rest, ⟨hg, _, _, _, _⟩ => by
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    simp only [evalCells, Nat.pow_succ]
    have heq : 2 ^ g' * 2 * (c + evalCells rest) = 2 * (2 ^ g' * (c + evalCells rest)) := by ring
    rw [heq]
    exact Nat.mul_mod_right 2 _

theorem disjointTape_eval_pos_odd {t : ClusterTape} (ht : DisjointTape t) :
    1 ≤ t.eval ∧ t.eval % 2 = 1 := by
  rcases ht with ⟨hc0_pos, hc0_odd, hdisj⟩
  have hev := evalCells_even_of_disjoint t.c0 t.cells hdisj
  unfold ClusterTape.eval
  omega

private theorem two_pow_gapSumCells_le :
    ∀ (c : ℕ) (rest : List (ℕ × ℕ)), 1 ≤ c → DisjointCells c rest →
      2 ^ gapSumCells rest ≤ c + evalCells rest
  | c, [], hc, _ => by
    simp only [gapSumCells, Nat.pow_zero, evalCells, Nat.add_zero]
    exact hc
  | c, (g1, c1) :: rest, _, ⟨_, hc1, _, _, hrest⟩ => by
    have ih := two_pow_gapSumCells_le c1 rest hc1 hrest
    simp only [gapSumCells, evalCells, Nat.pow_add]
    have hmul : 2 ^ g1 * 2 ^ gapSumCells rest ≤ 2 ^ g1 * (c1 + evalCells rest) :=
      Nat.mul_le_mul_left (2 ^ g1) ih
    omega

/-- Archimedean gap-sum clamp: `2 ^ t.gapSum ≤ t.eval` for every `DisjointTape`. -/
theorem disjointTape_two_pow_gapSum_le {t : ClusterTape} (ht : DisjointTape t) :
    2 ^ t.gapSum ≤ t.eval := by
  unfold ClusterTape.gapSum ClusterTape.eval
  exact two_pow_gapSumCells_le t.c0 t.cells ht.1 ht.2.2

private theorem val2_odd_local (m : ℕ) (hm : m % 2 = 1) : val2 m = 0 := by
  rw [val2]
  have hne : ¬ (0 < m ∧ m % 2 = 0) := by omega
  simp [hne]

private theorem oddPart_of_odd_local (m : ℕ) (hm : m % 2 = 1) : oddPart m = m := by
  rw [oddPart]
  have hne : ¬ (0 < m ∧ m % 2 = 0) := by omega
  simp [hne]

private theorem val2_two_pow_mul_odd_local :
    ∀ (v t : ℕ), t % 2 = 1 → val2 (2 ^ v * t) = v
  | 0, t, ht => by simpa using val2_odd_local t ht
  | v + 1, t, ht => by
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ v) 2, Nat.mul_assoc]
    have hpos : 0 < 2 * (2 ^ v * t) :=
      Nat.mul_pos (by decide) (Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) (by omega))
    have hev : (2 * (2 ^ v * t)) % 2 = 0 := by omega
    rw [val2]
    simp only [hpos, hev, and_self, ↓reduceDIte]
    have hdiv : (2 * (2 ^ v * t)) / 2 = 2 ^ v * t := by omega
    rw [hdiv, val2_two_pow_mul_odd_local v t ht]

/-! ## 2. Multi-register `{0, 1, 2}` carry-transfer re-separation (`stepCellsMul3AddQ`) -/

/-- Exact recursive `(3 * eval + q)` odd-part re-separation on disjoint cluster cells, returning
`(vOut, tOut, wTop)` where `wTop` is the `2`-adic valuation emitted by the top-most cell. -/
def stepCellsMul3AddQ (q c0 : ℕ) : List (ℕ × ℕ) → ℕ × ClusterTape × ℕ
  | [] =>
      let m := 3 * c0 + q
      (val2 m, ClusterTape.mk (oddPart m) [], val2 m)
  | (g1, c1) :: rest =>
      let m := 3 * c0 + q
      let v0 := val2 m
      let op0 := oddPart m
      if g1 < v0 then
        let res := stepCellsMul3AddQ 2 c1 rest
        (g1, res.2.1, res.2.2)
      else if v0 = g1 then
        let res := stepCellsMul3AddQ 1 c1 rest
        (g1 + res.1, res.2.1, res.2.2)
      else
        let gRem := g1 - v0
        let qNext := op0 / 2 ^ gRem
        let rLow := op0 % 2 ^ gRem
        let res := stepCellsMul3AddQ qNext c1 rest
        (v0, ClusterTape.mk rLow ((gRem + res.1, res.2.1.c0) :: res.2.1.cells), res.2.2)

/-- Structure-preserving Syracuse step on `ClusterTape` via `{0, 1, 2}` carry-transfer re-separation. -/
def _root_.CollatzLean.ClusterTape.stepReSeparate (t : ClusterTape) : ClusterTape :=
  (stepCellsMul3AddQ 1 t.c0 t.cells).2.1

/-- `2`-adic valuation emitted at the top register during `stepReSeparate`. -/
def _root_.CollatzLean.ClusterTape.topCarryVal (t : ClusterTape) : ℕ :=
  (stepCellsMul3AddQ 1 t.c0 t.cells).2.2

/-- Master invariant of `stepCellsMul3AddQ` for all disjoint tapes and carries `q ≤ 2`. -/
theorem stepCellsMul3AddQ_spec :
    ∀ (cells : List (ℕ × ℕ)) (q c0 : ℕ),
      q ≤ 2 → 1 ≤ c0 → c0 % 2 = 1 → DisjointCells c0 cells →
      let res := stepCellsMul3AddQ q c0 cells
      (q ≠ 1 → res.1 = 0) ∧
      2 ^ res.1 * res.2.1.eval = 3 * (ClusterTape.mk c0 cells).eval + q ∧
      DisjointTape res.2.1 ∧
      res.2.1.cells.length ≤ cells.length ∧
      (res.2.1.cells.length = cells.length →
        res.2.1.gapSum + res.1 = gapSumCells cells + res.2.2)
  | [], q, c0, _, hc0_pos, hc0_odd, _ => by
    dsimp only [stepCellsMul3AddQ, ClusterTape.eval, evalCells, ClusterTape.gapSum, gapSumCells,
      List.length_nil]
    have hm_pos : 1 ≤ 3 * c0 + q := by omega
    have hfact : 2 ^ val2 (3 * c0 + q) * oddPart (3 * c0 + q) = 3 * c0 + q :=
      two_pow_val2_mul_oddPart _ hm_pos
    have hop_pos : 1 ≤ oddPart (3 * c0 + q) := oddPart_pos _ hm_pos
    have hop_odd : oddPart (3 * c0 + q) % 2 = 1 := oddPart_odd _ hm_pos
    refine ⟨?_, ?_, ⟨hop_pos, hop_odd, trivial⟩, le_rfl, ?_⟩
    · intro hne
      have hm_odd : (3 * c0 + q) % 2 = 1 := by omega
      exact val2_odd_local _ hm_odd
    · simpa only [Nat.add_zero] using hfact
    · intro _
      omega
  | (g1, c1) :: rest, q, c0, hq, hc0_pos, hc0_odd, ⟨hg1, hc1_pos, hc1_odd, hc0_lt, hrest⟩ => by
    have hm_pos : 1 ≤ 3 * c0 + q := by omega
    have hm_lt : 3 * c0 + q < 3 * 2 ^ g1 := by omega
    set v0 := val2 (3 * c0 + q)
    set op0 := oddPart (3 * c0 + q)
    have hfact : 2 ^ v0 * op0 = 3 * c0 + q := two_pow_val2_mul_oddPart _ hm_pos
    have hop_pos : 1 ≤ op0 := oddPart_pos _ hm_pos
    have hop_odd : op0 % 2 = 1 := oddPart_odd _ hm_pos
    by_cases hgt : g1 < v0
    · -- Branch 1 (`g1 < v0`): forces `v0 = g1 + 1`, `op0 = 1`, absorbs bottom cell with carry `q' = 2`.
      have hv0_ge : g1 + 1 ≤ v0 := hgt
      have h2_ge : 2 ^ (g1 + 1) ≤ 2 ^ v0 := Nat.pow_le_pow_right (by decide) hv0_ge
      have h2v_lt : 2 ^ v0 * op0 < 2 ^ (g1 + 2) := by
        rw [Nat.pow_succ, Nat.pow_succ]; omega
      have hop_lt2 : op0 < 2 := by
        have h1 : 2 ^ (g1 + 1) * op0 ≤ 2 ^ v0 * op0 := Nat.mul_le_mul_right op0 h2_ge
        rw [show 2 ^ (g1 + 2) = 2 ^ (g1 + 1) * 2 by rw [Nat.pow_succ]] at h2v_lt
        exact (Nat.mul_lt_mul_left (Nat.one_le_pow _ _ (by decide))).mp (lt_of_le_of_lt h1 h2v_lt)
      have hop1 : op0 = 1 := by omega
      have hv0_eq : v0 = g1 + 1 := by
        rcases Nat.lt_or_eq_of_le hv0_ge with hge2 | heq
        · have h4 : 2 ^ (g1 + 2) ≤ 2 ^ v0 := Nat.pow_le_pow_right (by decide) hge2
          rw [hop1, Nat.mul_one] at h2v_lt
          omega
        · exact heq.symm
      have hm_eq : 3 * c0 + q = 2 ^ (g1 + 1) := by
        calc 3 * c0 + q = 2 ^ v0 * op0 := hfact.symm
          _ = 2 ^ (g1 + 1) * 1 := by rw [hv0_eq, hop1]
          _ = 2 ^ (g1 + 1) := Nat.mul_one _
      have ih := stepCellsMul3AddQ_spec rest 2 c1 (by decide) hc1_pos hc1_odd hrest
      have hw0 : (stepCellsMul3AddQ 2 c1 rest).1 = 0 := ih.1 (by decide)
      have hq_eq1 : q = 1 := by
        have hev : (3 * c0 + q) % 2 = 0 := by
          rw [hm_eq, Nat.pow_succ, Nat.mul_comm]
          exact Nat.mul_mod_right 2 _
        omega
      dsimp only [stepCellsMul3AddQ]
      rw [if_pos hgt]
      have heval :
          2 ^ g1 * (stepCellsMul3AddQ 2 c1 rest).2.1.eval =
            3 * (ClusterTape.mk c0 ((g1, c1) :: rest)).eval + q := by
        have ih_ev := ih.2.1
        rw [hw0, Nat.pow_zero, Nat.one_mul] at ih_ev
        change 2 ^ g1 * (stepCellsMul3AddQ 2 c1 rest).2.1.eval =
          3 * (c0 + 2 ^ g1 * (c1 + evalCells rest)) + q
        have ih_ev' : (stepCellsMul3AddQ 2 c1 rest).2.1.eval = 3 * (c1 + evalCells rest) + 2 := ih_ev
        rw [ih_ev']
        set U := c1 + evalCells rest
        calc 2 ^ g1 * (3 * U + 2)
            = 2 ^ g1 * 2 + 3 * (2 ^ g1 * U) := by ring
          _ = 2 ^ (g1 + 1) + 3 * (2 ^ g1 * U) := by rw [← Nat.pow_succ]
          _ = (3 * c0 + q) + 3 * (2 ^ g1 * U) := by rw [← hm_eq]
          _ = 3 * (c0 + 2 ^ g1 * U) + q := by ring
      refine ⟨fun hne => absurd hq_eq1 hne, heval, ih.2.2.1, ?_, ?_⟩
      · have := ih.2.2.2.1
        simp only [List.length_cons]
        omega
      · intro hlen
        have := ih.2.2.2.1
        simp only [List.length_cons] at hlen
        omega
    · by_cases heq_vg : v0 = g1
      · -- Branch 2 (`v0 = g1`): forces `op0 = 1`, absorbs bottom cell with carry `q' = 1`.
        have hop_lt3 : op0 < 3 := by
          have hmul : 2 ^ g1 * op0 < 2 ^ g1 * 3 := calc
            2 ^ g1 * op0 = 2 ^ v0 * op0 := by rw [heq_vg]
            _ = 3 * c0 + q := hfact
            _ < 3 * 2 ^ g1 := hm_lt
            _ = 2 ^ g1 * 3 := Nat.mul_comm _ _
          exact (Nat.mul_lt_mul_left (Nat.one_le_pow _ _ (by decide))).mp hmul
        have hop1 : op0 = 1 := by omega
        have hm_eq : 3 * c0 + q = 2 ^ g1 := by
          calc 3 * c0 + q = 2 ^ v0 * op0 := hfact.symm
            _ = 2 ^ g1 * 1 := by rw [heq_vg, hop1]
            _ = 2 ^ g1 := Nat.mul_one _
        have hq_eq1 : q = 1 := by
          obtain ⟨g', rfl⟩ : ∃ g', g1 = g' + 1 := ⟨g1 - 1, by omega⟩
          have hev : (3 * c0 + q) % 2 = 0 := by
            rw [hm_eq, Nat.pow_succ, Nat.mul_comm]
            exact Nat.mul_mod_right 2 _
          omega
        have ih := stepCellsMul3AddQ_spec rest 1 c1 (by decide) hc1_pos hc1_odd hrest
        dsimp only [stepCellsMul3AddQ]
        have hgt' : ¬ g1 < val2 (3 * c0 + q) := hgt
        have heq' : val2 (3 * c0 + q) = g1 := heq_vg
        simp only [eq_false hgt', ↓reduceIte, eq_true heq']
        have heval :
            2 ^ (g1 + (stepCellsMul3AddQ 1 c1 rest).1) * (stepCellsMul3AddQ 1 c1 rest).2.1.eval =
              3 * (ClusterTape.mk c0 ((g1, c1) :: rest)).eval + q := by
          have ih_ev : 2 ^ (stepCellsMul3AddQ 1 c1 rest).1 *
              (stepCellsMul3AddQ 1 c1 rest).2.1.eval = 3 * (c1 + evalCells rest) + 1 := ih.2.1
          change _ = 3 * (c0 + 2 ^ g1 * (c1 + evalCells rest)) + q
          rw [Nat.pow_add, Nat.mul_assoc, ih_ev]
          set U := c1 + evalCells rest
          calc 2 ^ g1 * (3 * U + 1)
              = 2 ^ g1 + 3 * (2 ^ g1 * U) := by ring
            _ = (3 * c0 + q) + 3 * (2 ^ g1 * U) := by rw [← hm_eq]
            _ = 3 * (c0 + 2 ^ g1 * U) + q := by ring
        refine ⟨fun hne => absurd hq_eq1 hne, heval, ih.2.2.1, ?_, ?_⟩
        · have := ih.2.2.2.1
          simp only [List.length_cons]
          omega
        · intro hlen
          have := ih.2.2.2.1
          simp only [List.length_cons] at hlen
          omega
      · -- Branch 3 (`v0 < g1`): carry-transfer re-separation `op0 = 2^gRem * qNext + rLow`.
        have hv_lt : v0 < g1 := by omega
        set gRem := g1 - v0
        have hgRem_pos : 1 ≤ gRem := by omega
        have hpow_g1 : 2 ^ g1 = 2 ^ v0 * 2 ^ gRem := by
          have hs : v0 + gRem = g1 := by omega
          rw [← Nat.pow_add, hs]
        have hop_lt : op0 < 3 * 2 ^ gRem := by
          rw [hpow_g1] at hm_lt
          have h1 : 2 ^ v0 * op0 < 2 ^ v0 * (3 * 2 ^ gRem) := by
            rw [hfact]
            linarith [hm_lt]
          exact (Nat.mul_lt_mul_left (Nat.one_le_pow _ _ (by decide))).mp h1
        set qNext := op0 / 2 ^ gRem
        set rLow := op0 % 2 ^ gRem
        have hp_rem : 1 ≤ 2 ^ gRem := Nat.one_le_pow _ _ (by decide)
        have hqNext_le : qNext ≤ 2 := by
          dsimp [qNext]
          exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
        have hrLow_lt : rLow < 2 ^ gRem := Nat.mod_lt op0 hp_rem
        have hdiv_mod : op0 = 2 ^ gRem * qNext + rLow := (Nat.div_add_mod op0 (2 ^ gRem)).symm
        have hrLow_odd : rLow % 2 = 1 := by
          obtain ⟨r', hr'⟩ : ∃ r', gRem = r' + 1 := ⟨gRem - 1, by omega⟩
          have hev_pow : (2 ^ gRem) % 2 = 0 := by
            rw [hr', Nat.pow_succ, Nat.mul_comm]
            exact Nat.mul_mod_right 2 _
          have hmul_ev : (2 ^ gRem * qNext) % 2 = 0 := by
            rw [Nat.mul_mod, hev_pow]
            simp
          omega
        have hrLow_pos : 1 ≤ rLow := by omega
        have ih := stepCellsMul3AddQ_spec rest qNext c1 hqNext_le hc1_pos hc1_odd hrest
        dsimp only [stepCellsMul3AddQ]
        have hgt' : ¬ g1 < val2 (3 * c0 + q) := hgt
        have heq' : val2 (3 * c0 + q) ≠ g1 := heq_vg
        simp only [eq_false hgt', ↓reduceIte, eq_false heq']
        have heval :
            2 ^ v0 * (ClusterTape.mk rLow ((gRem + (stepCellsMul3AddQ qNext c1 rest).1,
              (stepCellsMul3AddQ qNext c1 rest).2.1.c0) ::
              (stepCellsMul3AddQ qNext c1 rest).2.1.cells)).eval =
              3 * (ClusterTape.mk c0 ((g1, c1) :: rest)).eval + q := by
          have ih_ev : 2 ^ (stepCellsMul3AddQ qNext c1 rest).1 *
              ((stepCellsMul3AddQ qNext c1 rest).2.1.c0 +
                evalCells (stepCellsMul3AddQ qNext c1 rest).2.1.cells) =
              3 * (c1 + evalCells rest) + qNext := ih.2.1
          change 2 ^ v0 * (rLow + 2 ^ (gRem + (stepCellsMul3AddQ qNext c1 rest).1) *
              ((stepCellsMul3AddQ qNext c1 rest).2.1.c0 +
                evalCells (stepCellsMul3AddQ qNext c1 rest).2.1.cells)) =
            3 * (c0 + 2 ^ g1 * (c1 + evalCells rest)) + q
          rw [Nat.pow_add 2 gRem (stepCellsMul3AddQ qNext c1 rest).1,
            Nat.mul_assoc (2 ^ gRem) (2 ^ (stepCellsMul3AddQ qNext c1 rest).1) _, ih_ev]
          have h1 : rLow + 2 ^ gRem * (3 * (c1 + evalCells rest) + qNext) =
              op0 + 2 ^ gRem * (3 * (c1 + evalCells rest)) := by
            rw [Nat.mul_add, hdiv_mod]
            ring
          rw [h1, Nat.mul_add, hfact, ← Nat.mul_assoc, ← hpow_g1]
          ring
        have hdisj_out :
            DisjointTape (ClusterTape.mk rLow ((gRem + (stepCellsMul3AddQ qNext c1 rest).1,
              (stepCellsMul3AddQ qNext c1 rest).2.1.c0) ::
              (stepCellsMul3AddQ qNext c1 rest).2.1.cells)) := by
          have hres_disj := ih.2.2.1
          refine ⟨hrLow_pos, hrLow_odd, by omega, hres_disj.1, hres_disj.2.1, ?_, hres_disj.2.2⟩
          have hp_w : 2 ^ gRem ≤ 2 ^ (gRem + (stepCellsMul3AddQ qNext c1 rest).1) :=
            Nat.pow_le_pow_right (by decide) (by omega)
          exact lt_of_lt_of_le hrLow_lt hp_w
        have hlen_le :
            ((gRem + (stepCellsMul3AddQ qNext c1 rest).1,
              (stepCellsMul3AddQ qNext c1 rest).2.1.c0) ::
              (stepCellsMul3AddQ qNext c1 rest).2.1.cells).length ≤ ((g1, c1) :: rest).length := by
          have := ih.2.2.2.1
          simp only [List.length_cons]
          omega
        refine ⟨?_, heval, hdisj_out, hlen_le, ?_⟩
        · intro hne
          have hm_odd : (3 * c0 + q) % 2 = 1 := by omega
          exact val2_odd_local _ hm_odd
        · intro hlen_eq
          simp only [List.length_cons, Nat.succ.injEq] at hlen_eq
          have ih_gap := ih.2.2.2.2 hlen_eq
          simp only [CollatzLean.ClusterTape.gapSum, gapSumCells] at ih_gap ⊢
          dsimp only [op0, qNext, gRem, v0] at ih_gap ⊢
          omega

/-- **Complete Two-Scale Re-Separation Soundness (`stepReSeparate_sound`):**
`stepReSeparate` commutes identically with `syracuseStep`, preserves `DisjointTape`, and never
increases cluster register count `cells.length`. -/
theorem stepReSeparate_sound (t : ClusterTape) (ht : DisjointTape t) :
    syracuseVal t.eval = (stepCellsMul3AddQ 1 t.c0 t.cells).1 ∧
    syracuseStep t.eval = t.stepReSeparate.eval ∧
    DisjointTape t.stepReSeparate ∧
    t.stepReSeparate.cells.length ≤ t.cells.length := by
  have hspec := stepCellsMul3AddQ_spec t.cells 1 t.c0 (by decide) ht.1 ht.2.1 ht.2.2
  have hodd_out : t.stepReSeparate.eval % 2 = 1 :=
    (disjointTape_eval_pos_odd hspec.2.2.1).2
  have hmul : 2 ^ (stepCellsMul3AddQ 1 t.c0 t.cells).1 * t.stepReSeparate.eval = 3 * t.eval + 1 :=
    hspec.2.1
  have hv_eq : syracuseVal t.eval = (stepCellsMul3AddQ 1 t.c0 t.cells).1 := by
    unfold syracuseVal
    rw [← hmul]
    exact val2_two_pow_mul_odd_local _ _ hodd_out
  have hs_eq : syracuseStep t.eval = t.stepReSeparate.eval := by
    unfold syracuseStep
    rw [← hmul]
    exact oddPart_two_pow_mul_odd_62 _ _ hodd_out
  exact ⟨hv_eq, hs_eq, hspec.2.2.1, hspec.2.2.2.1⟩

/-- **Telescoping Gap-Stokes Law (`stepReSeparate_gapSum_telescopes`):**
Whenever `cells.length` is preserved across a step, the total gap change equals `topCarryVal - syracuseVal`. -/
theorem stepReSeparate_gapSum_telescopes (t : ClusterTape) (ht : DisjointTape t)
    (hlen : t.stepReSeparate.cells.length = t.cells.length) :
    t.stepReSeparate.gapSum + syracuseVal t.eval = t.gapSum + t.topCarryVal := by
  have hspec := stepCellsMul3AddQ_spec t.cells 1 t.c0 (by decide) ht.1 ht.2.1 ht.2.2
  have hsnd := stepReSeparate_sound t ht
  have htel := hspec.2.2.2.2 hlen
  simp only [CollatzLean.ClusterTape.stepReSeparate, CollatzLean.ClusterTape.topCarryVal,
    CollatzLean.ClusterTape.gapSum] at htel hsnd ⊢
  rw [hsnd.1]
  exact htel

/-! ## 3. `SymSeg` truncation, `{0, 1, 2}` carry injection, and `ClusterSymTape` monotonicity -/

private theorem symMul3Add_varCount_le_local :
    ∀ (P : List SymSeg) (prev c : Bool) {Q : List SymSeg},
      Q ∈ symMul3Add prev c P → varCount Q ≤ varCount P
  | [], prev, c, Q, hQ => by
    cases prev <;> cases c <;> simp [symMul3Add] at hQ <;> subst hQ <;> simp [varCount]
  | .fix b :: rest, prev, c, Q, hQ => by
    simp only [symMul3Add, List.mem_map] at hQ
    obtain ⟨Q', hQ', rfl⟩ := hQ
    have ih := symMul3Add_varCount_le_local rest _ _ hQ'
    simpa [varCount] using ih
  | .var b :: rest, prev, c, Q, hQ => by
    by_cases hpc : (prev == b && c == b) = true
    · simp only [symMul3Add, hpc, ↓reduceIte, List.mem_map] at hQ
      obtain ⟨Q', hQ', rfl⟩ := hQ
      simpa [varCount] using symMul3Add_varCount_le_local rest b b hQ'
    · have hpc' : (prev == b && c == b) = false := Bool.eq_false_iff.mpr hpc
      simp only [symMul3Add, hpc', Bool.false_eq_true, ↓reduceIte] at hQ
      split at hQ
      · simp only [List.mem_append, List.mem_map] at hQ
        rcases hQ with ⟨Q', hQ', rfl⟩ | ⟨Q', hQ', rfl⟩
        · have ih := symMul3Add_varCount_le_local rest _ _ hQ'
          simp [varCount]; omega
        · simpa [varCount] using symMul3Add_varCount_le_local rest b b hQ'
      · simp only [List.mem_append, List.mem_map] at hQ
        rcases hQ with (⟨Q', hQ', rfl⟩ | ⟨Q', hQ', rfl⟩) | ⟨Q', hQ', rfl⟩
        · have ih := symMul3Add_varCount_le_local rest _ _ hQ'
          simp [varCount]; omega
        · have ih := symMul3Add_varCount_le_local rest _ _ hQ'
          simp [varCount]; omega
        · simpa [varCount] using symMul3Add_varCount_le_local rest b b hQ'

private theorem symOddPart_varCount_le_local (P : List SymSeg) :
    varCount (symOddPart P) ≤ varCount P := by
  induction P with
  | nil => rfl
  | cons s rest ih =>
    cases s with
    | fix b => cases b <;> simp [symOddPart, varCount] <;> omega
    | var b => cases b <;> simp [symOddPart, varCount] <;> omega

private theorem stripMsbZeros_varCount_le_local (P : List SymSeg) :
    varCount (stripMsbZeros P) ≤ varCount P := by
  induction P with
  | nil => rfl
  | cons s rest ih =>
    simp only [stripMsbZeros]
    split
    · exact Nat.zero_le _
    · cases s <;> simp [varCount] <;> omega

private theorem pushCoalesce_varCount_le_local (s : SymSeg) (P : List SymSeg) :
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

private theorem coalescePass_varCount_le_local :
    ∀ (P : List SymSeg), varCount (coalescePass P) ≤ varCount P
  | [] => Nat.le_refl _
  | s :: rest => by
    have ih := coalescePass_varCount_le_local rest
    have h1 := pushCoalesce_varCount_le_local s (coalescePass rest)
    cases s <;> change varCount (pushCoalesce _ (coalescePass rest)) ≤ _ <;>
      simp [varCount] at h1 ⊢ <;> omega

private theorem coalesceVar_varCount_le_local (P : List SymSeg) :
    varCount (coalesceVar P) ≤ varCount P :=
  le_trans (coalescePass_varCount_le_local _) (stripMsbZeros_varCount_le_local _)

/-- **`SymSeg` Prefix-Truncation Law (`matches_mod_two_pow_varCount_le`):**
Truncating a pattern-matched integer modulo `2 ^ W` never increases `varCount`. -/
theorem matches_mod_two_pow_varCount_le :
    ∀ {P : List SymSeg} {n : ℕ}, Matches P n → ∀ W : ℕ,
      ∃ P_low, Matches P_low (n % 2 ^ W) ∧ varCount P_low ≤ varCount P
  | _, _, Matches.nil, _ => ⟨[], by simp only [Nat.zero_mod]; exact Matches.nil, Nat.zero_le _⟩
  | _, _, Matches.fix b rest m hm, 0 =>
    ⟨[], by simp only [Nat.pow_zero, Nat.mod_one]; exact Matches.nil, Nat.zero_le _⟩
  | _, _, Matches.fix b rest m hm, W + 1 => by
    obtain ⟨Q, hQ, hvc⟩ := matches_mod_two_pow_varCount_le hm W
    refine ⟨.fix b :: Q, ?_, by simpa [varCount] using hvc⟩
    have hmod : (2 * m + b.toNat) % 2 ^ (W + 1) = 2 * (m % 2 ^ W) + b.toNat := by
      have hp : 1 ≤ 2 ^ W := Nat.one_le_two_pow
      have hdm : m = 2 ^ W * (m / 2 ^ W) + m % 2 ^ W := (Nat.div_add_mod m (2 ^ W)).symm
      have hmlt : m % 2 ^ W < 2 ^ W := Nat.mod_lt m hp
      have hb2 : b.toNat ≤ 1 := by cases b <;> simp
      have h2eq : 2 * m + b.toNat =
          2 ^ (W + 1) * (m / 2 ^ W) + (2 * (m % 2 ^ W) + b.toNat) := by
        conv_lhs => rw [hdm]
        rw [Nat.pow_succ]; ring
      rw [h2eq, Nat.mul_add_mod_self_left]
      exact Nat.mod_eq_of_lt (by rw [Nat.pow_succ]; omega)
    rw [hmod]
    exact Matches.fix b Q (m % 2 ^ W) hQ
  | _, _, Matches.var b k rest m hm, 0 =>
    ⟨[], by simp only [Nat.pow_zero, Nat.mod_one]; exact Matches.nil, Nat.zero_le _⟩
  | _, _, Matches.var b k rest m hm, W + 1 => by
    by_cases hle : W ≤ k
    · -- Prefix falls inside `.var b` of length `k + 1`: low `(W + 1)` bits are `0` or `2^(W+1) - 1`.
      have hdiv : 2 ^ (W + 1) ∣ 2 ^ (k + 1) := Nat.pow_dvd_pow 2 (by omega)
      rcases hdiv with ⟨q, hq⟩
      have heq_mul : 2 ^ (k + 1) * m = 2 ^ (W + 1) * (q * m) := by rw [hq, mul_assoc]
      rw [heq_mul, Nat.mul_add_mod_self_left]
      cases b
      · refine ⟨[], ?_, Nat.zero_le _⟩
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mod]
        exact Matches.nil
      · refine ⟨[.var true], ?_, by simp [varCount]⟩
        have hlt1 : 2 ^ (k + 1) - 1 = 2 ^ (W + 1) * (q - 1) + (2 ^ (W + 1) - 1) := by
          have hq1 : 1 ≤ q := by
            rcases Nat.eq_zero_or_pos q with rfl | hpos
            · have hk1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
              rw [Nat.mul_zero] at hq
              omega
            · exact hpos
          have hpW : 1 ≤ 2 ^ (W + 1) := Nat.one_le_two_pow
          have hqmul : 2 ^ (W + 1) * (q - 1) + 2 ^ (W + 1) = 2 ^ (W + 1) * q := by
            rw [Nat.mul_sub_left_distrib, Nat.mul_one]
            have : 2 ^ (W + 1) ≤ 2 ^ (W + 1) * q := Nat.le_mul_of_pos_right _ hq1
            omega
          omega
        have hmod1 : (if true then 2 ^ (k + 1) - 1 else 0) % 2 ^ (W + 1) = 2 ^ (W + 1) - 1 := by
          simp only [↓reduceIte]
          conv_lhs => rw [hlt1]
          rw [Nat.mul_add_mod_self_left]
          exact Nat.mod_eq_of_lt (by have := Nat.one_le_two_pow (n := W + 1); omega)
        rw [hmod1]
        simpa using Matches.var true W [] 0 Matches.nil
    · -- `k + 1 < W + 1`: recurse on upper `m` at bit width `W - k`.
      have hk_lt : k < W := by omega
      set W' := W - k
      have hW_eq : W + 1 = (k + 1) + W' := by omega
      obtain ⟨Q, hQ, hvc⟩ := matches_mod_two_pow_varCount_le hm W'
      refine ⟨.var b :: Q, ?_, by simp [varCount]; omega⟩
      have hr_lt : (if b then 2 ^ (k + 1) - 1 else 0) < 2 ^ (k + 1) := by
        cases b <;> simp [Nat.one_le_two_pow]
      have hm_eq : 2 ^ (k + 1) * m + (if b then 2 ^ (k + 1) - 1 else 0) =
          2 ^ (W + 1) * (m / 2 ^ W') +
            (2 ^ (k + 1) * (m % 2 ^ W') + (if b then 2 ^ (k + 1) - 1 else 0)) := by
        have hdm : m = 2 ^ W' * (m / 2 ^ W') + m % 2 ^ W' := (Nat.div_add_mod m (2 ^ W')).symm
        conv_lhs => rw [hdm]
        rw [hW_eq, Nat.pow_add]
        ring
      have hrem_lt : 2 ^ (k + 1) * (m % 2 ^ W') + (if b then 2 ^ (k + 1) - 1 else 0) < 2 ^ (W + 1) := by
        have hmlt : m % 2 ^ W' < 2 ^ W' := Nat.mod_lt m Nat.one_le_two_pow
        have hpow : 2 ^ (W + 1) = 2 ^ (k + 1) * 2 ^ W' := by rw [hW_eq, Nat.pow_add]
        rw [hpow]
        set A := 2 ^ (k + 1)
        set B := m % 2 ^ W'
        set C := 2 ^ W'
        nlinarith [hr_lt, hmlt]
      rw [hm_eq, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hrem_lt]
      exact Matches.var b k Q (m % 2 ^ W') hQ

/-- **`{0, 1, 2}` Carry-Injection `SymSeg` Monotonicity (`matches_mul3_add_q_oddPart_varCount_le`):**
Multiplying any `P`-matched integer `c ≥ 1` by `3`, adding `q ≤ 2`, taking `oddPart`, and coalescing
with `coalesceVar` preserves `Matches` and never increases `varCount`. -/
theorem matches_mul3_add_q_oddPart_varCount_le {P : List SymSeg} {c q : ℕ}
    (hc : 1 ≤ c) (hq : q ≤ 2) (h : Matches P c) :
    ∃ P', Matches P' (oddPart (3 * c + q)) ∧ varCount P' ≤ varCount P := by
  have hbits : ∃ prev carry : Bool, prev.toNat + carry.toNat = q := by
    interval_cases q
    · exact ⟨false, false, rfl⟩
    · exact ⟨false, true, rfl⟩
    · exact ⟨true, true, rfl⟩
  rcases hbits with ⟨prev, carry, hpc⟩
  obtain ⟨Q, hQmem, hQm⟩ := symMul3Add_sound prev carry h
  rw [Nat.add_assoc, hpc] at hQm
  have hodd := oddPart_of_matches_pos (by omega : 1 ≤ 3 * c + q) hQm
  refine ⟨coalesceVar (symOddPart Q), matches_coalesceVar hodd, ?_⟩
  exact le_trans (coalesceVar_varCount_le_local _)
    (le_trans (symOddPart_varCount_le_local _) (symMul3Add_varCount_le_local P prev carry hQmem))

/-- Joint two-scale `(ClusterTape × SymSeg)` carrier state. -/
structure ClusterSymTape where
  tape : ClusterTape
  p0 : List SymSeg
  cellPats : List (List SymSeg)

/-- Structural validity: underlying `DisjointTape` plus per-register `SymSeg` match witnesses. -/
def ClusterSymTape.Valid (st : ClusterSymTape) : Prop :=
  DisjointTape st.tape ∧
  Matches st.p0 st.tape.c0 ∧
  st.cellPats.length = st.tape.cells.length ∧
  List.Forall₂ (fun P gc => Matches P gc.2) st.cellPats st.tape.cells

/-- Total `.var` segments across all registers (`p0 :: cellPats`). -/
def ClusterSymTape.totalVarCount (st : ClusterSymTape) : ℕ :=
  varCount st.p0 + (st.cellPats.map varCount).sum

/-- Maximum per-register `.var` segments (`p0 :: cellPats`). -/
def ClusterSymTape.maxVarCount (st : ClusterSymTape) : ℕ :=
  (st.p0 :: st.cellPats).foldr (fun P acc => max (varCount P) acc) 0

private theorem clusterSym_step_aux :
    ∀ (cells : List (ℕ × ℕ)) (pats : List (List SymSeg)) (p0 : List SymSeg) (q c0 : ℕ),
      q ≤ 2 → 1 ≤ c0 → c0 % 2 = 1 → DisjointCells c0 cells →
      Matches p0 c0 → List.Forall₂ (fun P gc => Matches P gc.2) pats cells →
      let res := stepCellsMul3AddQ q c0 cells
      ∃ (p0' : List SymSeg) (pats' : List (List SymSeg)),
        Matches p0' res.2.1.c0 ∧
        List.Forall₂ (fun P gc => Matches P gc.2) pats' res.2.1.cells ∧
        varCount p0' + (pats'.map varCount).sum ≤ varCount p0 + (pats.map varCount).sum ∧
        (p0' :: pats').foldr (fun P acc => max (varCount P) acc) 0 ≤
          (p0 :: pats).foldr (fun P acc => max (varCount P) acc) 0
  | [], [], p0, q, c0, hq, hc0_pos, hc0_odd, _, hp0, List.Forall₂.nil => by
    obtain ⟨p0', hm', hvc'⟩ := matches_mul3_add_q_oddPart_varCount_le hc0_pos hq hp0
    refine ⟨p0', [], hm', List.Forall₂.nil, ?_, ?_⟩
    · simpa [stepCellsMul3AddQ, List.map_nil, List.sum_nil] using hvc'
    · simpa [stepCellsMul3AddQ, List.foldr] using hvc'
  | (g1, c1) :: rest, P1 :: patRest, p0, q, c0, hq, hc0_pos, hc0_odd,
      ⟨hg1, hc1_pos, hc1_odd, hc0_lt, hrest⟩, hp0, List.Forall₂.cons hP1 hPRest => by
    set v0 := val2 (3 * c0 + q)
    set op0 := oddPart (3 * c0 + q)
    by_cases hgt : g1 < v0
    · -- Branch 1 (`g1 < v0`): bottom `p0` is dropped!
      obtain ⟨p1', pats', hm', hfa', hsum', hmax'⟩ :=
        clusterSym_step_aux rest patRest P1 2 c1 (by decide) hc1_pos hc1_odd hrest hP1 hPRest
      refine ⟨p1', pats', ?_, ?_, ?_, ?_⟩
      · dsimp only [stepCellsMul3AddQ] at hm' ⊢; rw [if_pos hgt]; exact hm'
      · dsimp only [stepCellsMul3AddQ] at hfa' ⊢; rw [if_pos hgt]; exact hfa'
      · simp only [List.map_cons, List.sum_cons] at hsum' ⊢
        omega
      · simp only [List.foldr] at hmax' ⊢
        exact le_trans hmax' (le_max_right _ _)
    · by_cases heq_vg : v0 = g1
      · -- Branch 2 (`v0 = g1`): bottom `p0` is dropped!
        obtain ⟨p1', pats', hm', hfa', hsum', hmax'⟩ :=
          clusterSym_step_aux rest patRest P1 1 c1 (by decide) hc1_pos hc1_odd hrest hP1 hPRest
        refine ⟨p1', pats', ?_, ?_, ?_, ?_⟩
        · dsimp only [stepCellsMul3AddQ] at hm' ⊢; rw [if_neg hgt, if_pos heq_vg]; exact hm'
        · dsimp only [stepCellsMul3AddQ] at hfa' ⊢; rw [if_neg hgt, if_pos heq_vg]; exact hfa'
        · simp only [List.map_cons, List.sum_cons] at hsum' ⊢
          omega
        · simp only [List.foldr] at hmax' ⊢
          exact le_trans hmax' (le_max_right _ _)
      · -- Branch 3 (`v0 < g1`): `rLow = op0 % 2^(g1 - v0)` truncates `op0`, upper registers evolve!
        have hv_lt : v0 < g1 := by omega
        set gRem := g1 - v0
        have hp_rem : 1 ≤ 2 ^ gRem := Nat.one_le_pow _ _ (by decide)
        have hm_pos : 1 ≤ 3 * c0 + q := by omega
        have hm_lt : 3 * c0 + q < 3 * 2 ^ g1 := by omega
        have hpow_g1 : 2 ^ g1 = 2 ^ v0 * 2 ^ gRem := by
          have hs : v0 + gRem = g1 := by omega
          rw [← Nat.pow_add, hs]
        have hfact : 2 ^ v0 * op0 = 3 * c0 + q := two_pow_val2_mul_oddPart _ hm_pos
        have hop_lt : op0 < 3 * 2 ^ gRem := by
          rw [hpow_g1] at hm_lt
          have h1 : 2 ^ v0 * op0 < 2 ^ v0 * (3 * 2 ^ gRem) := by rw [hfact]; linarith [hm_lt]
          exact (Nat.mul_lt_mul_left (Nat.one_le_pow _ _ (by decide))).mp h1
        set qNext := op0 / 2 ^ gRem
        have hqNext_le : qNext ≤ 2 := by
          dsimp [qNext]
          exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
        obtain ⟨Pop, hPop, hPop_vc⟩ := matches_mul3_add_q_oddPart_varCount_le hc0_pos hq hp0
        obtain ⟨Plow, hPlow, hPlow_vc⟩ := matches_mod_two_pow_varCount_le hPop gRem
        obtain ⟨p1', pats', hm1', hfa1', hsum1', hmax1'⟩ :=
          clusterSym_step_aux rest patRest P1 qNext c1 hqNext_le hc1_pos hc1_odd hrest hP1 hPRest
        refine ⟨Plow, p1' :: pats', ?_, ?_, ?_, ?_⟩
        · dsimp only [stepCellsMul3AddQ]; rw [if_neg hgt, if_neg heq_vg]; exact hPlow
        · dsimp only [stepCellsMul3AddQ]; rw [if_neg hgt, if_neg heq_vg]
          exact List.Forall₂.cons hm1' hfa1'
        · simp only [List.map_cons, List.sum_cons] at hsum1' ⊢
          have hlow_le : varCount Plow ≤ varCount p0 := le_trans hPlow_vc hPop_vc
          omega
        · simp only [List.foldr] at hmax1' ⊢
          have hlow_le : varCount Plow ≤ varCount p0 := le_trans hPlow_vc hPop_vc
          exact max_le (le_trans hlow_le (le_max_left _ _)) (le_trans hmax1' (le_max_right _ _))

/-- **Two-Scale `ClusterSymTape` Monotonicity (`clusterSymTape_stepReSeparate_exists`):**
Every valid `ClusterSymTape` transitions via `stepReSeparate` to a valid `ClusterSymTape`
that preserves `DisjointTape`, commutes identically with `syracuseStep`, and keeps both
macroscopic register count `cells.length` and microscopic `totalVarCount` / `maxVarCount`
monotonically non-increasing. -/
theorem clusterSymTape_stepReSeparate_exists (st : ClusterSymTape) (hst : st.Valid) :
    ∃ st' : ClusterSymTape,
      st'.tape = st.tape.stepReSeparate ∧
      st'.Valid ∧
      syracuseStep st.tape.eval = st'.tape.eval ∧
      st'.tape.cells.length ≤ st.tape.cells.length ∧
      st'.totalVarCount ≤ st.totalVarCount ∧
      st'.maxVarCount ≤ st.maxVarCount := by
  rcases hst with ⟨ht_disj, hp0, hlen, hfa⟩
  obtain ⟨p0', pats', hp0', hfa', hsum, hmax⟩ :=
    clusterSym_step_aux st.tape.cells st.cellPats st.p0 1 st.tape.c0
      (by decide) ht_disj.1 ht_disj.2.1 ht_disj.2.2 hp0 hfa
  have hsnd := stepReSeparate_sound st.tape ht_disj
  let st' : ClusterSymTape := ⟨st.tape.stepReSeparate, p0', pats'⟩
  have hvalid' : st'.Valid :=
    ⟨hsnd.2.2.1, hp0', List.Forall₂.length_eq hfa', hfa'⟩
  exact ⟨st', rfl, hvalid', hsnd.2.1, hsnd.2.2.2, hsum, hmax⟩

/-! ## 4. Cross-Fiber `B-48` 3-Step `mod4_drop` Recovery & Cycle-Minimum Gap Budget -/

/-- Analytic mirror of `MacroClusterSplittingBarrier.sparseUpperCells`. -/
def sparseUpperCellsA (L : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | m + 1 => (L + 4, 1) :: List.replicate m (4, 1)

/-- Analytic mirror of `MacroClusterSplittingBarrier.splittingTape`. -/
def splittingTapeA (L K : ℕ) : ClusterTape :=
  ClusterTape.mk 7 ((4, 2 ^ L - 1) :: sparseUpperCellsA L (K - 1))

private theorem disjointCells_sparseUpper :
    ∀ (m : ℕ), 1 ≤ 2 ^ 4 → DisjointCells 1 (List.replicate m (4, 1))
  | 0, _ => trivial
  | m + 1, hp => by
    simp only [List.replicate_succ, DisjointCells]
    exact ⟨by decide, by decide, by decide, by decide, disjointCells_sparseUpper m hp⟩

private theorem disjointCells_sparseUpperA (L m : ℕ) (hL : 4 ≤ L) :
    DisjointCells (2 ^ L - 1) (sparseUpperCellsA L m) := by
  cases m with
  | zero => exact trivial
  | succ k =>
    simp only [sparseUpperCellsA, DisjointCells]
    have hp4 : 1 ≤ 2 ^ 4 := by decide
    have hpow : 2 ^ (L + 4) = 2 ^ L * 2 ^ 4 := Nat.pow_add 2 L 4
    have hlt : 2 ^ L - 1 < 2 ^ (L + 4) := by
      have hpL : 1 ≤ 2 ^ L := Nat.one_le_two_pow
      rw [hpow, show 2 ^ 4 = 16 by decide]
      omega
    exact ⟨by omega, by decide, by decide, hlt, disjointCells_sparseUpper k (by decide)⟩

private theorem disjointCells_sparseUpperA_map (L m : ℕ) (hL : 6 ≤ L) :
    DisjointCells (3 * 2 ^ (L - 1) - 1) (mapMul3Cells (sparseUpperCellsA L m)) := by
  cases m with
  | zero => exact trivial
  | succ k =>
    simp only [sparseUpperCellsA, mapMul3Cells, List.map_cons, List.map_replicate, DisjointCells]
    have hpowL : 2 ^ L = 2 * 2 ^ (L - 1) := by
      conv_lhs => rw [show L = (L - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    have hpow4 : 2 ^ (L + 4) = 32 * 2 ^ (L - 1) := by
      rw [show L + 4 = (L - 1) + 5 by omega, Nat.pow_add, Nat.mul_comm, show 2 ^ 5 = 32 by decide]
    have hlt : 3 * 2 ^ (L - 1) - 1 < 2 ^ (L + 4) := by
      have : 1 ≤ 2 ^ (L - 1) := Nat.one_le_two_pow
      omega
    have hr : ∀ n : ℕ, DisjointCells 3 (List.replicate n (4, 3)) := by
      intro n
      induction n with
      | zero => exact trivial
      | succ r ihr => exact ⟨by decide, by decide, by decide, by decide, ihr⟩
    exact ⟨by omega, by decide, by decide, hlt, hr k⟩

private def StrongSepCells : ℕ → List (ℕ × ℕ) → Prop
  | _, [] => True
  | prev, (g, c) :: rest => 1 ≤ g ∧ 1 ≤ c ∧ c % 2 = 1 ∧ 3 * prev < 2 ^ g ∧ StrongSepCells c rest

private theorem stepCells_zero_carry_of_strongSep :
    ∀ (cells : List (ℕ × ℕ)) (c0 : ℕ),
      1 ≤ c0 → c0 % 2 = 1 → StrongSepCells c0 cells →
      stepCellsMul3AddQ 0 c0 cells =
        (0, ClusterTape.mk (3 * c0) (mapMul3Cells cells), 0)
  | [], c0, _, hc0_odd, _ => by
    have hodd : (3 * c0) % 2 = 1 := by omega
    simp [stepCellsMul3AddQ, val2_odd_local _ hodd, oddPart_of_odd_local _ hodd, mapMul3Cells]
  | (g1, c1) :: rest, c0, hc0_pos, hc0_odd, ⟨hg1, hc1_pos, hc1_odd, h3lt, hrest⟩ => by
    have ih := stepCells_zero_carry_of_strongSep rest c1 hc1_pos hc1_odd hrest
    have hodd : (3 * c0) % 2 = 1 := by omega
    have hv0 : val2 (3 * c0) = 0 := val2_odd_local _ hodd
    have hop0 : oddPart (3 * c0) = 3 * c0 := oddPart_of_odd_local _ hodd
    have hdiv0 : (3 * c0) / 2 ^ g1 = 0 := Nat.div_eq_of_lt h3lt
    have hmod0 : (3 * c0) % 2 ^ g1 = 3 * c0 := Nat.mod_eq_of_lt h3lt
    have hgt : ¬ g1 < val2 (3 * c0 + 0) := by rw [Nat.add_zero, hv0]; omega
    have heq : ¬ val2 (3 * c0 + 0) = g1 := by rw [Nat.add_zero, hv0]; omega
    dsimp only [stepCellsMul3AddQ]
    rw [if_neg hgt, if_neg heq, Nat.add_zero, hv0, hop0, Nat.sub_zero, hdiv0, hmod0, ih]
    rfl

private theorem strongSep_rep_four (c : ℕ) (hc_pos : 1 ≤ c) (hc_odd : c % 2 = 1) (hc_lt : 3 * c < 16) :
    ∀ n : ℕ, StrongSepCells c (List.replicate n (4, c))
  | 0 => trivial
  | n + 1 => ⟨by decide, hc_pos, hc_odd, hc_lt, strongSep_rep_four c hc_pos hc_odd hc_lt n⟩

private theorem strongSep_sparseUpperA (L m : ℕ) (hL : 4 ≤ L) :
    StrongSepCells (3 * 2 ^ (L - 1) - 1) (sparseUpperCellsA L m) := by
  cases m with
  | zero => exact trivial
  | succ k =>
    simp only [sparseUpperCellsA, StrongSepCells]
    have hpL1 : 1 ≤ 2 ^ (L - 1) := Nat.one_le_two_pow
    have hpow4 : 2 ^ (L + 4) = 32 * 2 ^ (L - 1) := by
      rw [show L + 4 = (L - 1) + 5 by omega, Nat.pow_add, Nat.mul_comm, show 2 ^ 5 = 32 by decide]
    have h3lt : 3 * (3 * 2 ^ (L - 1) - 1) < 2 ^ (L + 4) := by rw [hpow4]; omega
    exact ⟨by omega, by decide, by decide, h3lt, strongSep_rep_four 1 (by decide) (by decide) (by decide) k⟩

private theorem strongSep_mapMul3_sparseUpperA_tail (L m : ℕ) (hL : 4 ≤ L) :
    StrongSepCells (3 * 2 ^ (L - 1) - 1)
      (match sparseUpperCellsA L m with
       | [] => []
       | (g, c) :: r => (g - 1, 3 * c) :: mapMul3Cells r) := by
  cases m with
  | zero => exact trivial
  | succ k =>
    simp only [sparseUpperCellsA, mapMul3Cells, List.map_replicate, StrongSepCells]
    have hpL1 : 1 ≤ 2 ^ (L - 1) := Nat.one_le_two_pow
    have hpow3 : 2 ^ (L + 4 - 1) = 16 * 2 ^ (L - 1) := by
      rw [show L + 4 - 1 = (L - 1) + 4 by omega, Nat.pow_add, Nat.mul_comm, show 2 ^ 4 = 16 by decide]
    have h3lt : 3 * (3 * 2 ^ (L - 1) - 1) < 2 ^ (L + 4 - 1) := by rw [hpow3]; omega
    exact ⟨by omega, by decide, by decide, h3lt, strongSep_rep_four 3 (by decide) (by decide) (by decide) k⟩

theorem splittingTapeA_disjoint (L K : ℕ) (hL : 4 ≤ L) :
    DisjointTape (splittingTapeA L K) := by
  simp only [splittingTapeA, DisjointTape, DisjointCells]
  have hpow : 2 ^ L = 2 * 2 ^ (L - 1) := by
    conv_lhs => rw [show L = (L - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have hp1 : 1 ≤ 2 ^ (L - 1) := Nat.one_le_two_pow
  have hc1_pos : 1 ≤ 2 ^ L - 1 := by omega
  have hc1_odd : (2 ^ L - 1) % 2 = 1 := by omega
  exact ⟨by decide, by decide, by decide, hc1_pos, hc1_odd, by decide,
    disjointCells_sparseUpperA L (K - 1) hL⟩

theorem splittingTapeA_cells_length (L K : ℕ) (hK : 1 ≤ K) :
    (splittingTapeA L K).cells.length = K := by
  unfold splittingTapeA
  cases h : K - 1 with
  | zero => simp [sparseUpperCellsA]; omega
  | succ m => simp [sparseUpperCellsA]; omega

private theorem step1_splittingTapeA (L K : ℕ) (hL : 4 ≤ L) :
    (splittingTapeA L K).stepReSeparate =
      ClusterTape.mk 3
        ((4, 3 * 2 ^ (L - 1) - 1) ::
          (match sparseUpperCellsA L (K - 1) with
           | [] => []
           | (g, c) :: r => (g - 1, 3 * c) :: mapMul3Cells r)) := by
  unfold CollatzLean.ClusterTape.stepReSeparate splittingTapeA
  dsimp only [stepCellsMul3AddQ]
  have hv7 : val2 (3 * 7 + 1) = 1 := by
    rw [show 3 * 7 + 1 = 2 ^ 1 * 11 by decide]
    exact val2_two_pow_mul_odd_local 1 11 (by decide)
  have hop7 : oddPart (3 * 7 + 1) = 11 := by
    rw [show 3 * 7 + 1 = 2 ^ 1 * 11 by decide]
    exact oddPart_two_pow_mul_odd_62 1 11 (by decide)
  rw [hv7, hop7]
  simp only [show ¬ (4 < 1) by decide, ↓reduceIte, show (1 : ℕ) ≠ 4 by decide]
  have hq : 11 / 2 ^ (4 - 1) = 1 := by decide
  have hr : 11 % 2 ^ (4 - 1) = 3 := by decide
  rw [hq, hr]
  have hpowL : 2 ^ L = 2 * 2 ^ (L - 1) := by
    conv_lhs => rw [show L = (L - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have hpL1 : 1 ≤ 2 ^ (L - 1) := Nat.one_le_two_pow
  have hmid : 3 * (2 ^ L - 1) + 1 = 2 ^ 1 * (3 * 2 ^ (L - 1) - 1) := by rw [hpowL]; omega
  have hmid_odd : (3 * 2 ^ (L - 1) - 1) % 2 = 1 := by
    obtain ⟨l', hl'⟩ : ∃ l', L - 1 = l' + 1 := ⟨L - 2, by omega⟩
    have hpl : 2 ^ (L - 1) = 2 * 2 ^ l' := by rw [hl', Nat.pow_succ, Nat.mul_comm]
    rw [hpl]; omega
  have hmid_pos : 1 ≤ 3 * 2 ^ (L - 1) - 1 := by omega
  cases hm : K - 1 with
  | zero =>
    simp only [sparseUpperCellsA, stepCellsMul3AddQ]
    rw [hmid]
    have hv1 : val2 (2 ^ 1 * (3 * 2 ^ (L - 1) - 1)) = 1 :=
      val2_two_pow_mul_odd_local 1 (3 * 2 ^ (L - 1) - 1) hmid_odd
    have hop1 : oddPart (2 ^ 1 * (3 * 2 ^ (L - 1) - 1)) = 3 * 2 ^ (L - 1) - 1 :=
      oddPart_two_pow_mul_odd_62 1 (3 * 2 ^ (L - 1) - 1) hmid_odd
    rw [hv1, hop1]
  | succ m =>
    have hss := strongSep_sparseUpperA L (m + 1) hL
    simp only [sparseUpperCellsA] at hss ⊢
    rcases hss with ⟨hg2, hc2_pos, hc2_odd, h3lt, hss_r⟩
    dsimp only [stepCellsMul3AddQ]
    rw [hmid]
    have hv1 : val2 (2 ^ 1 * (3 * 2 ^ (L - 1) - 1)) = 1 :=
      val2_two_pow_mul_odd_local 1 (3 * 2 ^ (L - 1) - 1) hmid_odd
    have hop1 : oddPart (2 ^ 1 * (3 * 2 ^ (L - 1) - 1)) = 3 * 2 ^ (L - 1) - 1 :=
      oddPart_two_pow_mul_odd_62 1 (3 * 2 ^ (L - 1) - 1) hmid_odd
    rw [hv1, hop1]
    have hg2_gt : 2 ≤ L + 4 := by omega
    have hgt2 : ¬ L + 4 < 1 := by omega
    have heq2 : ¬ (1 : ℕ) = L + 4 := by omega
    rw [if_neg hgt2, if_neg heq2]
    have hpow2 : 2 ^ (L + 4) = 2 * 2 ^ (L + 4 - 1) := by
      conv_lhs => rw [show L + 4 = (L + 4 - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    have hdiv0 : (3 * 2 ^ (L - 1) - 1) / 2 ^ (L + 4 - 1) = 0 :=
      Nat.div_eq_of_lt (by rw [hpow2] at h3lt; omega)
    have hmod0 : (3 * 2 ^ (L - 1) - 1) % 2 ^ (L + 4 - 1) = 3 * 2 ^ (L - 1) - 1 :=
      Nat.mod_eq_of_lt (by rw [hpow2] at h3lt; omega)
    rw [hdiv0, hmod0, stepCells_zero_carry_of_strongSep (List.replicate m (4, 1)) 1 hc2_pos hc2_odd hss_r]
    rfl

private theorem step2_splittingTapeA (L K : ℕ) (hL : 4 ≤ L) :
    let t1 := (splittingTapeA L K).stepReSeparate
    t1.stepReSeparate =
      ClusterTape.mk 5
        ((3, 9 * 2 ^ (L - 1) - 3) ::
          mapMul3Cells (match sparseUpperCellsA L (K - 1) with
                        | [] => []
                        | (g, c) :: r => (g - 1, 3 * c) :: mapMul3Cells r)) := by
  dsimp only
  rw [step1_splittingTapeA L K hL]
  unfold CollatzLean.ClusterTape.stepReSeparate
  dsimp only [stepCellsMul3AddQ]
  have hv3 : val2 (3 * 3 + 1) = 1 := by
    rw [show 3 * 3 + 1 = 2 ^ 1 * 5 by decide]
    exact val2_two_pow_mul_odd_local 1 5 (by decide)
  have hop3 : oddPart (3 * 3 + 1) = 5 := by
    rw [show 3 * 3 + 1 = 2 ^ 1 * 5 by decide]
    exact oddPart_two_pow_mul_odd_62 1 5 (by decide)
  rw [hv3, hop3]
  simp only [show ¬ (4 < 1) by decide, ↓reduceIte, show (1 : ℕ) ≠ 4 by decide]
  have hq : 5 / 2 ^ (4 - 1) = 0 := by decide
  have hr : 5 % 2 ^ (4 - 1) = 5 := by decide
  rw [hq, hr]
  have hpL1 : 1 ≤ 2 ^ (L - 1) := Nat.one_le_two_pow
  have hc1_pos : 1 ≤ 3 * 2 ^ (L - 1) - 1 := by omega
  have hc1_odd : (3 * 2 ^ (L - 1) - 1) % 2 = 1 := by
    obtain ⟨l', hl'⟩ : ∃ l', L - 1 = l' + 1 := ⟨L - 2, by omega⟩
    have hpl : 2 ^ (L - 1) = 2 * 2 ^ l' := by rw [hl', Nat.pow_succ, Nat.mul_comm]
    rw [hpl]; omega
  have hss := strongSep_mapMul3_sparseUpperA_tail L (K - 1) hL
  rw [stepCells_zero_carry_of_strongSep _ (3 * 2 ^ (L - 1) - 1) hc1_pos hc1_odd hss]
  have hmul3 : 3 * (3 * 2 ^ (L - 1) - 1) = 9 * 2 ^ (L - 1) - 3 := by omega
  rw [hmul3]
  rfl

private theorem mapMul3Cells_length (xs : List (ℕ × ℕ)) :
    (mapMul3Cells xs).length = xs.length := by
  simp [mapMul3Cells]

/-- **Cross-Fiber `B-48` 3-Step `mod4_drop` Recovery (`splittingTape_reSeparate_three_step_mod4_drop`):**
On `B-48`'s `splittingTapeA L K` (`4 ≤ L`, `1 ≤ K`), `stepReSeparate` preserves all `K` disjoint
registers through steps `1` and `2` (`7 ↦ 3 ↦ 5 ≡ 1 mod 4`), then executes `syracuseVal = 3 ≥ 2`
net halving contraction with genuine valuation absorption (`K → ≤ K - 1`) on step `3`. -/
theorem splittingTape_reSeparate_three_step_mod4_drop (L K : ℕ) (hL : 4 ≤ L) (hK : 1 ≤ K) :
    let t0 := splittingTapeA L K
    let t1 := t0.stepReSeparate
    let t2 := t1.stepReSeparate
    let t3 := t2.stepReSeparate
    DisjointTape t0 ∧ t0.cells.length = K ∧
    t1.cells.length = K ∧ t1.c0 = 3 ∧
    t2.cells.length = K ∧ t2.c0 = 5 ∧ t2.eval % 4 = 1 ∧
    syracuseVal t2.eval = 3 ∧
    iterSyracuse 3 t0.eval = t3.eval ∧
    t3.eval < t2.eval ∧
    t3.cells.length ≤ K - 1 := by
  have ht0 := splittingTapeA_disjoint L K hL
  have hlen0 := splittingTapeA_cells_length L K hK
  have hs1 := stepReSeparate_sound (splittingTapeA L K) ht0
  have hs2 := stepReSeparate_sound (splittingTapeA L K).stepReSeparate hs1.2.2.1
  have hs3 := stepReSeparate_sound (splittingTapeA L K).stepReSeparate.stepReSeparate hs2.2.2.1
  have h1_eq := step1_splittingTapeA L K hL
  have h2_eq := step2_splittingTapeA L K hL
  have hlen_tail :
      (match sparseUpperCellsA L (K - 1) with
       | [] => []
       | (g, c) :: r => (g - 1, 3 * c) :: mapMul3Cells r).length = K - 1 := by
    cases hm : K - 1 with
    | zero => simp [sparseUpperCellsA]
    | succ m => simp [sparseUpperCellsA, mapMul3Cells]
  have hlen1 : (splittingTapeA L K).stepReSeparate.cells.length = K := by
    rw [h1_eq]
    simp only [List.length_cons, hlen_tail]
    omega
  have hlen2 : (splittingTapeA L K).stepReSeparate.stepReSeparate.cells.length = K := by
    rw [h2_eq]
    simp only [List.length_cons, mapMul3Cells_length, hlen_tail]
    omega
  have ht2_mod4 : (splittingTapeA L K).stepReSeparate.stepReSeparate.eval % 4 = 1 := by
    rw [h2_eq]
    unfold ClusterTape.eval
    simp only [evalCells]
    have hpow3 : 2 ^ 3 = 8 := by decide
    rw [hpow3]
    omega
  have hv3 : syracuseVal (splittingTapeA L K).stepReSeparate.stepReSeparate.eval = 3 := by
    rw [hs3.1]
    conv_lhs => rw [h2_eq]
    dsimp only [stepCellsMul3AddQ]
    have hv5 : val2 (3 * 5 + 1) = 4 := by
      rw [show 3 * 5 + 1 = 2 ^ 4 * 1 by decide]
      exact val2_two_pow_mul_odd_local 4 1 (by decide)
    rw [hv5]
    simp only [show (3 : ℕ) < 4 by decide, ↓reduceIte]
  have hiter3 :
      iterSyracuse 3 (splittingTapeA L K).eval =
        (splittingTapeA L K).stepReSeparate.stepReSeparate.stepReSeparate.eval := by
    change syracuseStep (syracuseStep (syracuseStep (splittingTapeA L K).eval)) = _
    rw [hs1.2.1, hs2.2.1, hs3.2.1]
  have ht3_lt :
      (splittingTapeA L K).stepReSeparate.stepReSeparate.stepReSeparate.eval <
        (splittingTapeA L K).stepReSeparate.stepReSeparate.eval := by
    set t2 := (splittingTapeA L K).stepReSeparate.stepReSeparate
    set t3 := t2.stepReSeparate
    have hfact := two_pow_val2_mul_oddPart (3 * t2.eval + 1) (by omega)
    have hstep_eq : t3.eval = syracuseStep t2.eval := hs3.2.1.symm
    change 2 ^ syracuseVal t2.eval * syracuseStep t2.eval = 3 * t2.eval + 1 at hfact
    rw [hv3, ← hstep_eq, show 2 ^ 3 = 8 by decide] at hfact
    have ht2_ge5 : 5 ≤ t2.eval := by
      dsimp only [t2]; rw [h2_eq]; exact Nat.le_add_right 5 _
    omega
  have hlen3 : (splittingTapeA L K).stepReSeparate.stepReSeparate.stepReSeparate.cells.length ≤ K - 1 := by
    set t2 := (splittingTapeA L K).stepReSeparate.stepReSeparate
    have hcells3 : t2.stepReSeparate =
        (stepCellsMul3AddQ 1 5 ((3, 9 * 2 ^ (L - 1) - 3) ::
          mapMul3Cells (match sparseUpperCellsA L (K - 1) with
                        | [] => []
                        | (g, c) :: r => (g - 1, 3 * c) :: mapMul3Cells r))).2.1 := by
      unfold CollatzLean.ClusterTape.stepReSeparate; dsimp only [t2]; rw [h2_eq]
    have hdisj2 : DisjointTape t2 := hs2.2.2.1
    dsimp only [t2] at hdisj2
    rw [h2_eq] at hdisj2
    rcases hdisj2.2.2 with ⟨_, hc1_pos, hc1_odd, _, hrest_disj⟩
    have hspec_tail := stepCellsMul3AddQ_spec
      (mapMul3Cells (match sparseUpperCellsA L (K - 1) with
                     | [] => []
                     | (g, c) :: r => (g - 1, 3 * c) :: mapMul3Cells r))
      2 (9 * 2 ^ (L - 1) - 3) (by decide) hc1_pos hc1_odd hrest_disj
    have hstep_branch : t2.stepReSeparate =
        (stepCellsMul3AddQ 2 (9 * 2 ^ (L - 1) - 3)
          (mapMul3Cells (match sparseUpperCellsA L (K - 1) with
                         | [] => []
                         | (g, c) :: r => (g - 1, 3 * c) :: mapMul3Cells r))).2.1 := by
      rw [hcells3]
      dsimp only [stepCellsMul3AddQ]
      have hv5 : val2 (3 * 5 + 1) = 4 := by
        rw [show 3 * 5 + 1 = 2 ^ 4 * 1 by decide]
        exact val2_two_pow_mul_odd_local 4 1 (by decide)
      rw [hv5]
      simp only [show (3 : ℕ) < 4 by decide, ↓reduceIte]
    rw [hstep_branch]
    have hlt_tail := hspec_tail.2.2.2.1
    rw [mapMul3Cells_length, hlen_tail] at hlt_tail
    exact hlt_tail
  refine ⟨ht0, hlen0, hlen1, by rw [h1_eq], hlen2, by rw [h2_eq], ht2_mod4, hv3, hiter3, ht3_lt, hlen3⟩

private theorem filter_large_gaps_mul_le_gapSum :
    ∀ (cells : List (ℕ × ℕ)),
      (cells.filter (fun gc => decide (266 ≤ gc.1))).length * 266 ≤ gapSumCells cells
  | [] => by simp [gapSumCells]
  | (g, c) :: rest => by
    have ih := filter_large_gaps_mul_le_gapSum rest
    by_cases hg : 266 ≤ g
    · rw [List.filter_cons]
      simp only [decide_eq_true hg, ↓reduceIte, List.length_cons, Nat.add_mul, Nat.one_mul, gapSumCells]
      exact (Nat.add_le_add ih hg).trans (Nat.add_comm (gapSumCells rest) g).le
    · have hdf : decide (266 ≤ g) = false := decide_eq_false hg
      rw [List.filter_cons]
      simp only [hdf, Bool.false_eq_true, ↓reduceIte, gapSumCells]
      exact le_trans ih (Nat.le_add_left _ _)

/-- **Cross-Fiber Cycle-Minimum Gap-Budget Theorem (`cycle_min_disjointTape_gap_bounds`):**
Combines `DisjointTape` Archimedean gap clamping with `MacroClusterCycleExclusion.cycle_min_multiCluster_gap_lt_266`:
on any nontrivial Syracuse cycle minimum `x0 = t.eval`,
1. `2 ^ t.gapSum ≤ x0` (so `x0 < 2 ^ B → t.gapSum < B`);
2. At most `t.gapSum / 266` registers have gaps `≥ 266`;
3. Whenever the bottom cluster is maximal of length `1 ≤ l1 ≤ 64` separated from upper clusters,
   the first zero gap satisfies `g1 < 266`. -/
theorem cycle_min_disjointTape_gap_bounds (x0 p : ℕ) (t : ClusterTape)
    (ht : DisjointTape t) (heval : t.eval = x0) (hp : 1 ≤ p)
    (hcyc : iterSyracuse p x0 = x0) (hmin : ∀ k, x0 ≤ iterSyracuse k x0) :
    2 ^ t.gapSum ≤ x0 ∧
    (∀ B : ℕ, x0 < 2 ^ B → t.gapSum < B) ∧
    (t.cells.filter (fun gc => decide (266 ≤ gc.1))).length * 266 ≤ t.gapSum ∧
    (∀ (l1 g1 c1 : ℕ) (rest : List (ℕ × ℕ)),
      1 ≤ l1 → l1 ≤ 64 → t.c0 = 2 ^ l1 - 1 → t.cells = (g1, c1) :: rest → l1 ≤ g1 → g1 < 266) := by
  have h2pow : 2 ^ t.gapSum ≤ x0 := by rw [← heval]; exact disjointTape_two_pow_gapSum_le ht
  refine ⟨h2pow, ?_, filter_large_gaps_mul_le_gapSum t.cells, ?_⟩
  · intro B hlt
    have hpow : 2 ^ t.gapSum < 2 ^ B := lt_of_le_of_lt h2pow hlt
    by_contra hge
    have hrev : 2 ^ B ≤ 2 ^ t.gapSum := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · intro l1 g1 c1 rest hl1 hl64 hc0 hcells _
    have ht_rest : DisjointCells t.c0 t.cells := ht.2.2
    rw [hcells] at ht_rest
    rcases ht_rest with ⟨_, hc1_pos, _, _, _⟩
    set U := c1 + evalCells rest
    have hU : 1 ≤ U := by dsimp [U]; omega
    have hx_eq : (2 ^ l1 - 1) + 2 ^ g1 * U = x0 := by
      rw [← heval, ← hc0]
      unfold ClusterTape.eval
      rw [hcells]
      rfl
    rw [← hx_eq] at hcyc hmin
    exact cycle_min_multiCluster_gap_lt_266 l1 g1 U p hl1 hl64 hU hp hcyc hmin

/-! ## 5. Mandatory 5-Case Foil Checks, `> 2^27` Non-Vacuity, and Axiom Audit -/

/-- Foil 1 (`3n - 1` carry foil): `mod4_drop` breaks at `5 ≡ 1 (mod 4)` (`5 ↦ 7`). -/
example : CollatzLean.genSyrStepD 3 1 true 5 = 7 := by
  unfold CollatzLean.genSyrStepD
  change CollatzLean.oddPart (3 * 5 - 1) = 7
  rw [show 3 * 5 - 1 = 2 ^ 1 * 7 by decide, CollatzLean.oddPart_two_pow_mul_odd_62 1 7 (by decide)]

/-- Foil 2 (`5n + 1` slope foil): at `g1 = 3, c0 = 7 < 2^3`, carry quotient equals `4 ∉ {0, 1, 2}`. -/
example : (5 * 7 + 1) = 2 ^ 2 * 9 ∧ 9 / 2 ^ (3 - 2) = 4 := by decide

/-- Foil 3 (`3n + 13` `d > 1` foil): at `g1 = 1, c0 = 1 < 2^1`, `3 * 1 + 13 = 16 = 2^4 * 1` (`4 > g1 + 1`). -/
example : 3 * 1 + 13 = 2 ^ 4 * 1 ∧ CollatzLean.genSyrStepD 3 13 false 131 = 203 := by
  refine ⟨by decide, ?_⟩
  unfold CollatzLean.genSyrStepD
  change CollatzLean.oddPart (3 * 131 + 13) = 203
  rw [show 3 * 131 + 13 = 2 ^ 1 * 203 by decide, CollatzLean.oddPart_two_pow_mul_odd_62 1 203 (by decide)]

/-- `> 2^27` non-vacuity witness: `splittingTapeA 30 3` exceeds `2^27` and recovers `mod4_drop` in 3 steps. -/
example :
    let t0 := splittingTapeA 30 3
    2 ^ 27 < t0.eval ∧
    DisjointTape t0 ∧
    t0.stepReSeparate.stepReSeparate.c0 = 5 ∧
    syracuseVal t0.stepReSeparate.stepReSeparate.eval = 3 ∧
    t0.stepReSeparate.stepReSeparate.stepReSeparate.cells.length ≤ 2 := by
  have hrec := splittingTape_reSeparate_three_step_mod4_drop 30 3 (by decide) (by decide)
  dsimp only
  refine ⟨?_, hrec.1, hrec.2.2.2.2.2.1, hrec.2.2.2.2.2.2.2.1, hrec.2.2.2.2.2.2.2.2.2.2⟩
  have hpow : 2 ^ 27 < 2 ^ 28 := Nat.pow_lt_pow_right (by decide) (by decide)
  have hge : 2 ^ 28 ≤ (splittingTapeA 30 3).eval := by
    have hpow30 : 2 ^ 28 ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) (by decide)
    have hge_pow : 16 * (2 ^ 30 - 1) ≤ (splittingTapeA 30 3).eval := by
      unfold splittingTapeA ClusterTape.eval evalCells
      omega
    omega
  exact lt_of_lt_of_le hpow hge

#print axioms disjointTape_two_pow_gapSum_le
#print axioms stepCellsMul3AddQ_spec
#print axioms stepReSeparate_sound
#print axioms stepReSeparate_gapSum_telescopes
#print axioms matches_mod_two_pow_varCount_le
#print axioms matches_mul3_add_q_oddPart_varCount_le
#print axioms clusterSymTape_stepReSeparate_exists
#print axioms splittingTape_reSeparate_three_step_mod4_drop
#print axioms cycle_min_disjointTape_gap_bounds

end CollatzAnalytic.ClusterSymCrossFiber
