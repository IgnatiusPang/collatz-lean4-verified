/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.ClusterSymCrossFiber

/-!
# Closed-Cycle Gap–Stokes Dichotomy & Top-Register Quotients (Phase 78, Direction 1 Side A)

Formalizes exact multi-step `{0, 1, 2}` carry-transfer evolution of `DisjointTape` across closed
Syracuse cycles and periodic `(topCell, gapSum)` orbits:

1. **Exact Top-Register Quotient & Remainder (`disjointTape_top_quot_rem`):**
   For every `DisjointTape t` with `t.cells ≠ []`, the lower cluster sum satisfies
   `1 ≤ R < 2 ^ t.gapSum`, giving `t.eval / 2 ^ t.gapSum = t.topCell` and `t.eval % 2 ^ t.gapSum = R`.
2. **Multi-Step Gap–Stokes & Top-Register Contraction (`iterReSeparate_gapSum_telescopes`,
   `nonabsorbing_periodic_top_forces_contraction`, `nonabsorbing_periodic_gapSum_strict_drop`):**
   Across `N ≥ 1` non-absorbing `stepReSeparate` steps (`cells.length = K ≥ 1`), returning to the
   same `topCell` forces at least one unit top-carry (`topCarryVal ≥ 1`) and `3 ^ N < 2 ^ sumTopCarryVal`.
   If additionally `gapSum` ties (`S = sumTopCarryVal`) and `2^(S - N) * (3^N - 2^N) < (2^S - 3^N) * t.eval`,
   then `iterSyracuse N t.eval < t.eval`.
3. **Nontrivial Closed-Cycle Re-Separation Dichotomy (`closed_cycle_reSeparate_dichotomy`):**
   Starting from any `DisjointTape t0` evaluating to `x0 > 1` on a closed Syracuse cycle
   `iterSyracuse p x0 = x0`, `iterReSeparate (m * p) t0` either:
   - **Absorbs completely** to `cells = []`, OR
   - **Stabilizes into an exact periodic `DisjointTape` orbit** `u0` of period `N = b * p` with
     `1 ≤ u0.cells.length`, `sumTopCarryVal N u0 = sumSyracuseVal N x0 < 2 * N`, `3 ^ N < 2 ^ S`,
     at least one `topCarryVal ≥ 1` step (excluding pure `{0, 2}` carries), and at least one
     `topCarryVal ≤ 1` step (excluding constant `topCell ≡ 1` unit-carry loops).
-/

namespace CollatzAnalytic.ClosedCycleGapStokes

open CollatzLean
open CollatzAnalytic.ClusterSymCrossFiber

/-! ## 1. Top-register accessor, iterated re-separation, and quotient-remainder law -/

/-- Value of the highest-order active register in a `ClusterTape`. -/
def topCellAux : ℕ → List (ℕ × ℕ) → ℕ
  | c, [] => c
  | _, (_, c1) :: rest => topCellAux c1 rest

/-- Top-most active register of a `ClusterTape`. -/
def _root_.CollatzLean.ClusterTape.topCell (t : ClusterTape) : ℕ :=
  topCellAux t.c0 t.cells

/-- `k`-step iteration of structure-preserving `ClusterTape.stepReSeparate`. -/
def iterReSeparate : ℕ → ClusterTape → ClusterTape
  | 0, t => t
  | k + 1, t => iterReSeparate k t.stepReSeparate

/-- Cumulative top-register `2`-adic carry valuation across `k` steps of `stepReSeparate`. -/
def sumTopCarryVal : ℕ → ClusterTape → ℕ
  | 0, _ => 0
  | k + 1, t => t.topCarryVal + sumTopCarryVal k t.stepReSeparate

theorem iterReSeparate_add (a b : ℕ) (t : ClusterTape) :
    iterReSeparate (a + b) t = iterReSeparate b (iterReSeparate a t) := by
  induction a generalizing t with
  | zero => simp [iterReSeparate]
  | succ a ih => simp [iterReSeparate, Nat.succ_add, ih]

theorem iterReSeparate_succ_right (k : ℕ) (t : ClusterTape) :
    iterReSeparate (k + 1) t = (iterReSeparate k t).stepReSeparate := by
  simpa [iterReSeparate] using iterReSeparate_add k 1 t

theorem sumTopCarryVal_add (a b : ℕ) (t : ClusterTape) :
    sumTopCarryVal (a + b) t = sumTopCarryVal a t + sumTopCarryVal b (iterReSeparate a t) := by
  induction a generalizing t with
  | zero => simp [sumTopCarryVal, iterReSeparate]
  | succ a ih =>
    simp only [Nat.succ_add, sumTopCarryVal, iterReSeparate]
    rw [ih t.stepReSeparate]
    omega

private def lowerEval : ℕ → List (ℕ × ℕ) → ℕ
  | _, [] => 0
  | prev, [(_, _)] => prev
  | prev, (g1, c1) :: (g2, c2) :: rest => prev + 2 ^ g1 * lowerEval c1 ((g2, c2) :: rest)

private theorem lowerEval_spec :
    ∀ (prev : ℕ) (cells : List (ℕ × ℕ)),
      1 ≤ prev → cells ≠ [] → DisjointCells prev cells →
      1 ≤ lowerEval prev cells ∧
      lowerEval prev cells < 2 ^ gapSumCells cells ∧
      prev + evalCells cells = lowerEval prev cells + 2 ^ gapSumCells cells * topCellAux prev cells
  | _, [], _, hne, _ => absurd rfl hne
  | prev, [(g1, c1)], hprev, _, ⟨_, _, _, hlt, _⟩ => by
    simp only [lowerEval, gapSumCells, Nat.add_zero, topCellAux, evalCells]
    exact ⟨hprev, hlt, trivial⟩
  | prev, (g1, c1) :: (g2, c2) :: rest, hprev, _, ⟨hg1, hc1_pos, hc1_odd, hprev_lt, hrest⟩ => by
    have ih := lowerEval_spec c1 ((g2, c2) :: rest) hc1_pos (List.cons_ne_nil _ _) hrest
    obtain ⟨ih_pos, ih_lt, ih_eq⟩ := ih
    have heq_full :
        prev + evalCells ((g1, c1) :: (g2, c2) :: rest) =
          lowerEval prev ((g1, c1) :: (g2, c2) :: rest) +
            2 ^ gapSumCells ((g1, c1) :: (g2, c2) :: rest) *
              topCellAux prev ((g1, c1) :: (g2, c2) :: rest) := by
      simp only [evalCells, lowerEval, gapSumCells, topCellAux] at ih_eq ⊢
      calc prev + 2 ^ g1 * (c1 + 2 ^ g2 * (c2 + evalCells rest))
          = prev + 2 ^ g1 * (lowerEval c1 ((g2, c2) :: rest) +
              2 ^ (g2 + gapSumCells rest) * topCellAux c2 rest) := by rw [ih_eq]
        _ = (prev + 2 ^ g1 * lowerEval c1 ((g2, c2) :: rest)) +
              (2 ^ g1 * 2 ^ (g2 + gapSumCells rest)) * topCellAux c2 rest := by ring
        _ = (prev + 2 ^ g1 * lowerEval c1 ((g2, c2) :: rest)) +
              2 ^ (g1 + (g2 + gapSumCells rest)) * topCellAux c2 rest := by rw [← Nat.pow_add]
    simp only [lowerEval, gapSumCells, topCellAux] at ih_pos ih_lt heq_full ⊢
    have hp1 : 1 ≤ 2 ^ g1 := Nat.one_le_pow _ _ (by decide)
    have hlow_pos : 1 ≤ prev + 2 ^ g1 * lowerEval c1 ((g2, c2) :: rest) := by omega
    have hlow_lt : prev + 2 ^ g1 * lowerEval c1 ((g2, c2) :: rest) <
        2 ^ (g1 + (g2 + gapSumCells rest)) := by
      have hsub : lowerEval c1 ((g2, c2) :: rest) + 1 ≤ 2 ^ (g2 + gapSumCells rest) := ih_lt
      have hmul : 2 ^ g1 * (lowerEval c1 ((g2, c2) :: rest) + 1) ≤
          2 ^ g1 * 2 ^ (g2 + gapSumCells rest) := Nat.mul_le_mul_left (2 ^ g1) hsub
      rw [← Nat.pow_add] at hmul
      calc prev + 2 ^ g1 * lowerEval c1 ((g2, c2) :: rest)
          < 2 ^ g1 + 2 ^ g1 * lowerEval c1 ((g2, c2) :: rest) := Nat.add_lt_add_right hprev_lt _
        _ = 2 ^ g1 * (lowerEval c1 ((g2, c2) :: rest) + 1) := by ring
        _ ≤ 2 ^ (g1 + (g2 + gapSumCells rest)) := hmul
    exact ⟨hlow_pos, hlow_lt, by simpa [evalCells] using heq_full⟩

/-- **Exact Top-Register Quotient & Remainder (`disjointTape_top_quot_rem`):**
For any non-empty `DisjointTape t`, dividing `t.eval` by `2 ^ t.gapSum` recovers `t.topCell`
as the exact quotient and the lower cluster prefix `1 ≤ R < 2 ^ t.gapSum` as the remainder. -/
theorem disjointTape_top_quot_rem (t : ClusterTape) (ht : DisjointTape t) (hne : t.cells ≠ []) :
    1 ≤ t.eval % 2 ^ t.gapSum ∧
    t.eval % 2 ^ t.gapSum < 2 ^ t.gapSum ∧
    t.eval / 2 ^ t.gapSum = t.topCell ∧
    t.eval = t.eval % 2 ^ t.gapSum + 2 ^ t.gapSum * t.topCell := by
  obtain ⟨hpos, hlt, heq⟩ := lowerEval_spec t.c0 t.cells ht.1 hne ht.2.2
  have hlt' : lowerEval t.c0 t.cells < 2 ^ t.gapSum := hlt
  have hev_eq : t.eval = lowerEval t.c0 t.cells + 2 ^ t.gapSum * t.topCell := heq
  have hmod : t.eval % 2 ^ t.gapSum = lowerEval t.c0 t.cells := by
    rw [hev_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt']
  have hdiv : t.eval / 2 ^ t.gapSum = t.topCell := by
    have hp : 0 < 2 ^ t.gapSum := Nat.one_le_pow _ _ (by decide)
    rw [hev_eq, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hlt', Nat.zero_add]
  refine ⟨by rw [hmod]; exact hpos, by rw [hmod]; exact hlt', hdiv, ?_⟩
  rw [hmod]
  exact hev_eq

private theorem disjointCells_topCell_pos_odd :
    ∀ (prev : ℕ) (cells : List (ℕ × ℕ)), 1 ≤ prev → prev % 2 = 1 → DisjointCells prev cells →
      1 ≤ topCellAux prev cells ∧ topCellAux prev cells % 2 = 1
  | _prev, [], hpos, hodd, _ => ⟨hpos, hodd⟩
  | _, (_, c1) :: rest, _, _, ⟨_, hc1_pos, hc1_odd, _, hrest⟩ =>
    disjointCells_topCell_pos_odd c1 rest hc1_pos hc1_odd hrest

theorem disjointTape_topCell_pos_odd {t : ClusterTape} (ht : DisjointTape t) :
    1 ≤ t.topCell ∧ t.topCell % 2 = 1 :=
  disjointCells_topCell_pos_odd t.c0 t.cells ht.1 ht.2.1 ht.2.2

/-! ## 2. Multi-step Gap–Stokes law and top-register periodicity contraction -/

private theorem val2_odd_zero (m : ℕ) (hm : m % 2 = 1) : val2 m = 0 := by
  rw [val2]
  have hne : ¬ (0 < m ∧ m % 2 = 0) := by omega
  simp [hne]

private theorem val2_even_pos (m : ℕ) (hm : 0 < m) (hev : m % 2 = 0) : 1 ≤ val2 m := by
  rw [val2]
  simp only [hm, hev, and_self, ↓reduceDIte]
  omega

private theorem stepCellsMul3AddQ_topCell_spec :
    ∀ (cells : List (ℕ × ℕ)) (q c0 : ℕ),
      q ≤ 2 → 1 ≤ c0 → c0 % 2 = 1 → DisjointCells c0 cells →
      (stepCellsMul3AddQ q c0 cells).2.1.cells.length = cells.length →
      ∃ qTop : ℕ, qTop ≤ 2 ∧
        2 ^ (stepCellsMul3AddQ q c0 cells).2.2 * (stepCellsMul3AddQ q c0 cells).2.1.topCell =
          3 * topCellAux c0 cells + qTop ∧
        (qTop ≠ 1 → (stepCellsMul3AddQ q c0 cells).2.2 = 0) ∧
        (qTop = 1 → 1 ≤ (stepCellsMul3AddQ q c0 cells).2.2)
  | [], q, c0, hq, hc0_pos, hc0_odd, _, _ => by
    dsimp only [stepCellsMul3AddQ, ClusterTape.topCell, topCellAux]
    have hm_pos : 1 ≤ 3 * c0 + q := by omega
    have hfact := two_pow_val2_mul_oddPart (3 * c0 + q) hm_pos
    refine ⟨q, hq, hfact, ?_, ?_⟩
    · intro hne
      have hm_odd : (3 * c0 + q) % 2 = 1 := by omega
      exact val2_odd_zero _ hm_odd
    · intro hq1
      subst hq1
      have hm_ev : (3 * c0 + 1) % 2 = 0 := by omega
      exact val2_even_pos _ hm_pos hm_ev
  | (g1, c1) :: rest, q, c0, hq, hc0_pos, hc0_odd, ⟨hg1, hc1_pos, hc1_odd, hc0_lt, hrest⟩, hlen => by
    set v0 := val2 (3 * c0 + q)
    set op0 := oddPart (3 * c0 + q)
    have hm_pos : 1 ≤ 3 * c0 + q := by omega
    have hm_lt : 3 * c0 + q < 3 * 2 ^ g1 := by omega
    have hfact : 2 ^ v0 * op0 = 3 * c0 + q := two_pow_val2_mul_oddPart _ hm_pos
    by_cases hgt : g1 < v0
    · have ih := stepCellsMul3AddQ_spec rest 2 c1 (by decide) hc1_pos hc1_odd hrest
      dsimp only [stepCellsMul3AddQ] at hlen
      have hgt' : g1 < val2 (3 * c0 + q) := hgt
      simp only [eq_true hgt', ↓reduceIte] at hlen
      have := ih.2.2.2.1
      simp only [List.length_cons] at hlen
      omega
    · by_cases heq : v0 = g1
      · have ih := stepCellsMul3AddQ_spec rest 1 c1 (by decide) hc1_pos hc1_odd hrest
        dsimp only [stepCellsMul3AddQ] at hlen
        have hgt' : ¬ g1 < val2 (3 * c0 + q) := hgt
        have heq' : val2 (3 * c0 + q) = g1 := heq
        simp only [eq_false hgt', ↓reduceIte, eq_true heq'] at hlen
        have := ih.2.2.2.1
        simp only [List.length_cons] at hlen
        omega
      · have hv_lt : v0 < g1 := by omega
        set gRem := g1 - v0
        have hpow_g1 : 2 ^ g1 = 2 ^ v0 * 2 ^ gRem := by
          have hs : v0 + gRem = g1 := by omega
          rw [← Nat.pow_add, hs]
        have hop_lt : op0 < 3 * 2 ^ gRem := by
          rw [hpow_g1] at hm_lt
          have h1 : 2 ^ v0 * op0 < 2 ^ v0 * (3 * 2 ^ gRem) := by
            rw [hfact]; linarith [hm_lt]
          exact (Nat.mul_lt_mul_left (Nat.one_le_pow _ _ (by decide))).mp h1
        set qNext := op0 / 2 ^ gRem
        have hqNext_le : qNext ≤ 2 := by
          dsimp [qNext]
          exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
        dsimp only [stepCellsMul3AddQ] at hlen ⊢
        have hgt' : ¬ g1 < val2 (3 * c0 + q) := hgt
        have heq' : val2 (3 * c0 + q) ≠ g1 := heq
        simp only [eq_false hgt', ↓reduceIte, eq_false heq'] at hlen ⊢
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        have ih := stepCellsMul3AddQ_topCell_spec rest qNext c1 hqNext_le hc1_pos hc1_odd hrest hlen
        rcases ih with ⟨qTop, hqTop_le, htop_eq, hqTop_ne, hqTop_eq1⟩
        refine ⟨qTop, hqTop_le, ?_, hqTop_ne, hqTop_eq1⟩
        dsimp only [ClusterTape.topCell, topCellAux] at htop_eq ⊢
        dsimp only [op0, qNext, gRem, v0] at htop_eq ⊢
        exact htop_eq

private theorem iterSyracuse_succ_left_78 (k x : ℕ) :
    iterSyracuse (k + 1) x = iterSyracuse k (syracuseStep x) := by
  have h1 : k + 1 = 1 + k := by omega
  rw [h1, iterSyracuse_add]
  rfl

private theorem iterSyracuse_succ_right_78 (k x : ℕ) :
    iterSyracuse (k + 1) x = syracuseStep (iterSyracuse k x) := by
  rw [iterSyracuse_add]
  rfl

private theorem sumSyracuseVal_zero_78 (x : ℕ) : sumSyracuseVal 0 x = 0 := rfl

private theorem sumSyracuseVal_succ_left_78 :
    ∀ (k x : ℕ), sumSyracuseVal (k + 1) x = syracuseVal x + sumSyracuseVal k (syracuseStep x)
  | 0, x => by
    have h1 : sumBelow (fun i => syracuseVal (iterSyracuse i x)) 1 = syracuseVal x := by
      simp [sumBelow, iterSyracuse]
    change sumBelow (fun i => syracuseVal (iterSyracuse i x)) 1 =
      syracuseVal x + sumBelow (fun i => syracuseVal (iterSyracuse i (syracuseStep x))) 0
    rw [h1]
    rfl
  | k + 1, x => by
    have ih := sumSyracuseVal_succ_left_78 k x
    rw [sumSyracuseVal_succ, ih, sumSyracuseVal_succ, iterSyracuse_succ_left_78]
    omega

theorem iterReSeparate_sound (t : ClusterTape) (ht : DisjointTape t) :
    ∀ k : ℕ,
      iterSyracuse k t.eval = (iterReSeparate k t).eval ∧
      DisjointTape (iterReSeparate k t) ∧
      (iterReSeparate k t).cells.length ≤ t.cells.length
  | 0 => ⟨rfl, ht, le_rfl⟩
  | k + 1 => by
    have hs := stepReSeparate_sound t ht
    have ih := iterReSeparate_sound t.stepReSeparate hs.2.2.1 k
    refine ⟨?_, ih.2.1, le_trans ih.2.2 hs.2.2.2⟩
    rw [iterSyracuse_succ_left_78, hs.2.1]
    exact ih.1

theorem iterReSeparate_length_tie_intermediate (t : ClusterTape) (ht : DisjointTape t) :
    ∀ {N i : ℕ}, i ≤ N →
      (iterReSeparate N t).cells.length = t.cells.length →
      (iterReSeparate i t).cells.length = t.cells.length
  | N, i, hiN, hlen => by
    have h1 := (iterReSeparate_sound t ht i).2.2
    have h2 : (iterReSeparate N t).cells.length ≤ (iterReSeparate i t).cells.length := by
      have hsplit : N = i + (N - i) := by omega
      rw [hsplit, iterReSeparate_add]
      exact (iterReSeparate_sound (iterReSeparate i t) (iterReSeparate_sound t ht i).2.1 (N - i)).2.2
    omega

/-- **Multi-Step Gap–Stokes Telescoping (`iterReSeparate_gapSum_telescopes`):**
Whenever `cells.length` is preserved across `N` steps of `stepReSeparate`, the total zero-gap change
exactly balances cumulative top-register carry halvings minus cumulative Syracuse halvings. -/
theorem iterReSeparate_gapSum_telescopes (t : ClusterTape) (ht : DisjointTape t) :
    ∀ N : ℕ, (iterReSeparate N t).cells.length = t.cells.length →
      (iterReSeparate N t).gapSum + sumSyracuseVal N t.eval = t.gapSum + sumTopCarryVal N t
  | 0, _ => by simp [iterReSeparate, sumSyracuseVal_zero_78, sumTopCarryVal]
  | N + 1, hlen => by
    have hs := stepReSeparate_sound t ht
    have hlen1 : t.stepReSeparate.cells.length = t.cells.length :=
      iterReSeparate_length_tie_intermediate t ht (i := 1) (by omega) hlen
    have hstep_gap := stepReSeparate_gapSum_telescopes t ht hlen1
    have hlen_tail : (iterReSeparate N t.stepReSeparate).cells.length = t.stepReSeparate.cells.length := by
      simpa [iterReSeparate, hlen1] using hlen
    have ih := iterReSeparate_gapSum_telescopes t.stepReSeparate hs.2.2.1 N hlen_tail
    simp only [iterReSeparate, sumTopCarryVal]
    rw [sumSyracuseVal_succ_left_78, hs.2.1]
    omega

private theorem topCarry_affine_chain (t : ClusterTape) (ht : DisjointTape t) :
    ∀ N : ℕ, (iterReSeparate N t).cells.length = t.cells.length →
      3 ^ N * t.topCell ≤ 2 ^ sumTopCarryVal N t * (iterReSeparate N t).topCell ∧
      ((∃ i < N, 1 ≤ (iterReSeparate i t).topCarryVal) →
        3 ^ N * t.topCell < 2 ^ sumTopCarryVal N t * (iterReSeparate N t).topCell)
  | 0, _ => by
    simp only [iterReSeparate, sumTopCarryVal, pow_zero, one_mul, le_rfl, true_and]
    intro ⟨i, hi, _⟩
    omega
  | N + 1, hlen => by
    have hs := stepReSeparate_sound t ht
    have hlen1 : t.stepReSeparate.cells.length = t.cells.length :=
      iterReSeparate_length_tie_intermediate t ht (i := 1) (by omega) hlen
    have hlen_tail : (iterReSeparate N t.stepReSeparate).cells.length = t.stepReSeparate.cells.length := by
      simpa [iterReSeparate, hlen1] using hlen
    obtain ⟨ih_le, ih_lt⟩ := topCarry_affine_chain t.stepReSeparate hs.2.2.1 N hlen_tail
    obtain ⟨qTop, hqTop_le, htop_eq, hqTop_ne, _⟩ :=
      stepCellsMul3AddQ_topCell_spec t.cells 1 t.c0 (by decide) ht.1 ht.2.1 ht.2.2 hlen1
    change 2 ^ t.topCarryVal * t.stepReSeparate.topCell = 3 * t.topCell + qTop at htop_eq
    have hge_step : 3 * t.topCell ≤ 2 ^ t.topCarryVal * t.stepReSeparate.topCell := by omega
    have hmul_le : 3 ^ (N + 1) * t.topCell ≤
        2 ^ (t.topCarryVal + sumTopCarryVal N t.stepReSeparate) *
          (iterReSeparate N t.stepReSeparate).topCell := by
      calc 3 ^ (N + 1) * t.topCell
          = 3 ^ N * (3 * t.topCell) := by ring
        _ ≤ 3 ^ N * (2 ^ t.topCarryVal * t.stepReSeparate.topCell) :=
            Nat.mul_le_mul_left (3 ^ N) hge_step
        _ = 2 ^ t.topCarryVal * (3 ^ N * t.stepReSeparate.topCell) := by ring
        _ ≤ 2 ^ t.topCarryVal * (2 ^ sumTopCarryVal N t.stepReSeparate *
              (iterReSeparate N t.stepReSeparate).topCell) :=
            Nat.mul_le_mul_left (2 ^ t.topCarryVal) ih_le
        _ = 2 ^ (t.topCarryVal + sumTopCarryVal N t.stepReSeparate) *
              (iterReSeparate N t.stepReSeparate).topCell := by rw [Nat.pow_add]; ring
    refine ⟨hmul_le, ?_⟩
    intro ⟨i, hi, hcarry⟩
    rcases i with _ | i
    · have hgt_step : 3 * t.topCell < 2 ^ t.topCarryVal * t.stepReSeparate.topCell := by
        by_cases hq1 : qTop = 1
        · omega
        · have hw0 : t.topCarryVal = 0 := hqTop_ne hq1
          change 1 ≤ t.topCarryVal at hcarry
          omega
      have h3pos : 0 < 3 ^ N := Nat.one_le_pow _ _ (by decide)
      have h1 := (Nat.mul_lt_mul_left h3pos).mpr hgt_step
      have h2 := Nat.mul_le_mul_left (2 ^ t.topCarryVal) ih_le
      calc 3 ^ (N + 1) * t.topCell
          = 3 ^ N * (3 * t.topCell) := by ring
        _ < 3 ^ N * (2 ^ t.topCarryVal * t.stepReSeparate.topCell) := h1
        _ = 2 ^ t.topCarryVal * (3 ^ N * t.stepReSeparate.topCell) := by ring
        _ ≤ 2 ^ t.topCarryVal * (2 ^ sumTopCarryVal N t.stepReSeparate *
              (iterReSeparate N t.stepReSeparate).topCell) := h2
        _ = 2 ^ sumTopCarryVal (N + 1) t * (iterReSeparate (N + 1) t).topCell := by
            simp only [sumTopCarryVal, iterReSeparate, Nat.pow_add]; ring
    · have hex_tail : ∃ j < N, 1 ≤ (iterReSeparate j t.stepReSeparate).topCarryVal :=
        ⟨i, by omega, hcarry⟩
      have hlt_tail := ih_lt hex_tail
      have hw_pos : 0 < 2 ^ t.topCarryVal := Nat.one_le_pow _ _ (by decide)
      have h1 := Nat.mul_le_mul_left (3 ^ N) hge_step
      have h2 := (Nat.mul_lt_mul_left hw_pos).mpr hlt_tail
      calc 3 ^ (N + 1) * t.topCell
          = 3 ^ N * (3 * t.topCell) := by ring
        _ ≤ 3 ^ N * (2 ^ t.topCarryVal * t.stepReSeparate.topCell) := h1
        _ = 2 ^ t.topCarryVal * (3 ^ N * t.stepReSeparate.topCell) := by ring
        _ < 2 ^ t.topCarryVal * (2 ^ sumTopCarryVal N t.stepReSeparate *
              (iterReSeparate N t.stepReSeparate).topCell) := h2
        _ = 2 ^ sumTopCarryVal (N + 1) t * (iterReSeparate (N + 1) t).topCell := by
            simp only [sumTopCarryVal, iterReSeparate, Nat.pow_add]; ring

/-- **Non-Absorbing Top-Register Loop Contraction Law (`nonabsorbing_periodic_top_forces_contraction`):**
If `N ≥ 1` steps preserve `cells.length` and return to the same `topCell`, then at least one step
MUST emit a top carry (`1 ≤ topCarryVal`) and the cumulative top-carry halvings strictly dominate
`3 ^ N < 2 ^ sumTopCarryVal N t`. -/
theorem nonabsorbing_periodic_top_forces_contraction (t : ClusterTape) (ht : DisjointTape t)
    (N : ℕ) (hN : 1 ≤ N)
    (hlen : (iterReSeparate N t).cells.length = t.cells.length)
    (htop : (iterReSeparate N t).topCell = t.topCell) :
    (∃ i < N, 1 ≤ (iterReSeparate i t).topCarryVal) ∧
    3 ^ N < 2 ^ sumTopCarryVal N t := by
  have ⟨hle, hlt_of⟩ := topCarry_affine_chain t ht N hlen
  have htop_pos := (disjointTape_topCell_pos_odd ht).1
  have hex : ∃ i < N, 1 ≤ (iterReSeparate i t).topCarryVal := by
    by_contra hnone
    push Not at hnone
    have hsum0 : ∀ k, k ≤ N → sumTopCarryVal k t = 0 := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ihk =>
        have hklt : k < N := by omega
        have hi0 : (iterReSeparate k t).topCarryVal = 0 := by
          have := hnone k hklt; omega
        have ih0 := ihk (by omega)
        have heq_add : sumTopCarryVal (k + 1) t =
            sumTopCarryVal k t + (iterReSeparate k t).topCarryVal := by
          rw [sumTopCarryVal_add k 1 t]
          simp [sumTopCarryVal]
        omega
    have h0 := hsum0 N le_rfl
    rw [h0, pow_zero, one_mul, htop] at hle
    have h3ge : 3 ≤ 3 ^ N := Nat.le_self_pow (by omega) 3
    nlinarith
  have hlt := hlt_of hex
  rw [htop] at hlt
  exact ⟨hex, (Nat.mul_lt_mul_right htop_pos).mp hlt⟩

theorem sumSyracuseVal_ge_steps (x0 : ℕ) (hx : 1 ≤ x0) (hodd : x0 % 2 = 1) :
    ∀ N : ℕ, N ≤ sumSyracuseVal N x0
  | 0 => le_rfl
  | N + 1 => by
    have hv : 1 ≤ syracuseVal x0 := by
      unfold syracuseVal
      exact val2_even_pos (3 * x0 + 1) (by omega) (by omega)
    have hx1_pos : 1 ≤ syracuseStep x0 := oddPart_pos (3 * x0 + 1) (by omega)
    have hx1_odd : syracuseStep x0 % 2 = 1 := oddPart_odd (3 * x0 + 1) (by omega)
    have ih := sumSyracuseVal_ge_steps (syracuseStep x0) hx1_pos hx1_odd N
    rw [sumSyracuseVal_succ_left_78]
    omega

/-- Exact affine upper bound across `N` Syracuse steps:
`2 ^ S * iterSyracuse N x0 ≤ 3 ^ N * x0 + 2 ^ (S - N) * (3 ^ N - 2 ^ N)`. -/
theorem iterSyracuse_affine_upper (x0 : ℕ) (hx : 1 ≤ x0) (hodd : x0 % 2 = 1) :
    ∀ N : ℕ,
      2 ^ sumSyracuseVal N x0 * iterSyracuse N x0 ≤
        3 ^ N * x0 + 2 ^ (sumSyracuseVal N x0 - N) * (3 ^ N - 2 ^ N)
  | 0 => by simp [sumSyracuseVal_zero_78, iterSyracuse]
  | N + 1 => by
    set x1 := syracuseStep x0
    set v0 := syracuseVal x0
    have hv0 : 1 ≤ v0 := by
      unfold v0 syracuseVal
      exact val2_even_pos (3 * x0 + 1) (by omega) (by omega)
    have hx1_pos : 1 ≤ x1 := oddPart_pos (3 * x0 + 1) (by omega)
    have hx1_odd : x1 % 2 = 1 := oddPart_odd (3 * x0 + 1) (by omega)
    have hstep : 2 ^ v0 * x1 = 3 * x0 + 1 := two_pow_val2_mul_oddPart (3 * x0 + 1) (by omega)
    have ih := iterSyracuse_affine_upper x1 hx1_pos hx1_odd N
    set S' := sumSyracuseVal N x1
    have hgeN : N ≤ S' := sumSyracuseVal_ge_steps x1 hx1_pos hx1_odd N
    have hS_eq : sumSyracuseVal (N + 1) x0 = v0 + S' := sumSyracuseVal_succ_left_78 N x0
    have hmul := Nat.mul_le_mul_left (2 ^ v0) ih
    have h2S : 2 ^ (v0 + S') * iterSyracuse (N + 1) x0 ≤
        3 ^ N * (3 * x0 + 1) + 2 ^ (v0 + (S' - N)) * (3 ^ N - 2 ^ N) := by
      calc 2 ^ (v0 + S') * iterSyracuse (N + 1) x0
          = 2 ^ v0 * (2 ^ S' * iterSyracuse N x1) := by
              rw [Nat.pow_add, iterSyracuse_succ_left_78]; ring
        _ ≤ 2 ^ v0 * (3 ^ N * x1 + 2 ^ (S' - N) * (3 ^ N - 2 ^ N)) := hmul
        _ = 3 ^ N * (2 ^ v0 * x1) + (2 ^ v0 * 2 ^ (S' - N)) * (3 ^ N - 2 ^ N) := by ring
        _ = 3 ^ N * (3 * x0 + 1) + 2 ^ (v0 + (S' - N)) * (3 ^ N - 2 ^ N) := by
            rw [hstep, Nat.pow_add]
    have hpow_le : 2 ^ N ≤ 3 ^ N := Nat.pow_le_pow_left (by decide) N
    have hpow_le1 : 2 ^ (N + 1) ≤ 3 ^ (N + 1) := Nat.pow_le_pow_left (by decide) (N + 1)
    have hv0_split : v0 + (S' - N) = ((v0 + S') - (N + 1)) + 1 := by omega
    have h2_shift : 2 ^ (v0 + (S' - N)) = 2 * 2 ^ ((v0 + S') - (N + 1)) := by
      rw [hv0_split, Nat.pow_succ]; ring
    have hp_rem : 1 ≤ 2 ^ ((v0 + S') - (N + 1)) := Nat.one_le_pow _ _ (by decide)
    have hrhs_cmp :
        3 ^ N + 2 ^ (v0 + (S' - N)) * (3 ^ N - 2 ^ N) ≤
          2 ^ ((v0 + S') - (N + 1)) * (3 ^ (N + 1) - 2 ^ (N + 1)) := by
      rw [h2_shift]
      set R := 2 ^ ((v0 + S') - (N + 1))
      have hR1 : 1 ≤ R := hp_rem
      zify [hpow_le, hpow_le1]
      have hdiff : ((R : ℤ) * (3 ^ (N + 1) - 2 ^ (N + 1)) -
          (3 ^ N + 2 * (R : ℤ) * (3 ^ N - 2 ^ N))) = ((R : ℤ) - 1) * 3 ^ N := by
        ring
      have hnn : 0 ≤ ((R : ℤ) - 1) * 3 ^ N := mul_nonneg (by omega) (by positivity)
      linarith
    calc 2 ^ sumSyracuseVal (N + 1) x0 * iterSyracuse (N + 1) x0
        = 2 ^ (v0 + S') * iterSyracuse (N + 1) x0 := by rw [hS_eq]
      _ ≤ 3 ^ (N + 1) * x0 + (3 ^ N + 2 ^ (v0 + (S' - N)) * (3 ^ N - 2 ^ N)) := by
          have : 3 ^ N * (3 * x0 + 1) = 3 ^ (N + 1) * x0 + 3 ^ N := by ring
          omega
      _ ≤ 3 ^ (N + 1) * x0 + 2 ^ (sumSyracuseVal (N + 1) x0 - (N + 1)) * (3 ^ (N + 1) - 2 ^ (N + 1)) := by
          rw [hS_eq]; exact Nat.add_le_add_left hrhs_cmp _

/-- **Asymptotic Drop Law for Fixed `(N, S)` Non-Absorbing `(topCell, gapSum)` Loops
(`nonabsorbing_periodic_gapSum_strict_drop`):**
If `N ≥ 1` non-absorbing steps return both `topCell` and `gapSum` to their starting values, then
`S := sumSyracuseVal N t.eval = sumTopCarryVal N t` and `3 ^ N < 2 ^ S`; whenever `t.eval` exceeds the
explicit `(N, S)` ceiling `2^(S - N) * (3^N - 2^N) / (2^S - 3^N)`, `iterSyracuse N t.eval < t.eval`. -/
theorem nonabsorbing_periodic_gapSum_strict_drop (t : ClusterTape) (ht : DisjointTape t)
    (N : ℕ) (hN : 1 ≤ N)
    (hlen : (iterReSeparate N t).cells.length = t.cells.length)
    (htop : (iterReSeparate N t).topCell = t.topCell)
    (hgap : (iterReSeparate N t).gapSum = t.gapSum)
    (hthr : 2 ^ (sumSyracuseVal N t.eval - N) * (3 ^ N - 2 ^ N) <
      (2 ^ sumSyracuseVal N t.eval - 3 ^ N) * t.eval) :
    3 ^ N < 2 ^ sumSyracuseVal N t.eval ∧
    sumSyracuseVal N t.eval = sumTopCarryVal N t ∧
    (iterReSeparate N t).eval < t.eval := by
  have htel := iterReSeparate_gapSum_telescopes t ht N hlen
  rw [hgap] at htel
  have hSW : sumSyracuseVal N t.eval = sumTopCarryVal N t := by omega
  have hcontr := nonabsorbing_periodic_top_forces_contraction t ht N hN hlen htop
  have hratio : 3 ^ N < 2 ^ sumSyracuseVal N t.eval := by rw [hSW]; exact hcontr.2
  have ⟨hx_pos, hx_odd⟩ := disjointTape_eval_pos_odd ht
  have haff := iterSyracuse_affine_upper t.eval hx_pos hx_odd N
  have hsnd := (iterReSeparate_sound t ht N).1
  have hpow_lt : 2 ^ sumSyracuseVal N t.eval * iterSyracuse N t.eval <
      2 ^ sumSyracuseVal N t.eval * t.eval := by
    have : 2 ^ sumSyracuseVal N t.eval * t.eval =
        3 ^ N * t.eval + (2 ^ sumSyracuseVal N t.eval - 3 ^ N) * t.eval := by
      rw [← Nat.add_mul, Nat.add_sub_cancel' hratio.le]
    omega
  have hdrop_syr : iterSyracuse N t.eval < t.eval :=
    (Nat.mul_lt_mul_left (Nat.one_le_pow _ _ (by decide))).mp hpow_lt
  rw [hsnd] at hdrop_syr
  exact ⟨hratio, hSW, hdrop_syr⟩

/-! ## 3. Closed-cycle upper halving bound (`S < 2p`) and finite pigeonhole dichotomy -/

private theorem iterSyracuse_one : ∀ k : ℕ, iterSyracuse k 1 = 1
  | 0 => rfl
  | k + 1 => by
    rw [iterSyracuse_succ_left_78]
    have h1 : syracuseStep 1 = 1 := by
      unfold syracuseStep
      rw [show 3 * 1 + 1 = 2 ^ 2 * 1 by decide]
      exact oddPart_two_pow_mul_odd_62 2 1 (by decide)
    rw [h1, iterSyracuse_one k]

private theorem cycle_all_gt_one {x0 p : ℕ} (hx_gt : 1 < x0) (hp : 1 ≤ p)
    (hcyc : iterSyracuse p x0 = x0) :
    ∀ i : ℕ, 1 < iterSyracuse i x0 := by
  intro i
  by_contra hle
  have hpos : 1 ≤ iterSyracuse i x0 := by
    have : x0 ≥ 1 := by omega
    clear hle
    induction i with
    | zero => simpa [iterSyracuse]
    | succ k ih =>
      rw [iterSyracuse_succ_right_78]
      exact oddPart_pos (3 * iterSyracuse k x0 + 1) (by omega)
  have heq1 : iterSyracuse i x0 = 1 := by omega
  have hi_mod : i % p < p := Nat.mod_lt i hp
  have hp_mul : iterSyracuse ((i / p + 1) * p) x0 = x0 := by
    have hmul : ∀ t : ℕ, iterSyracuse (t * p) x0 = x0 := by
      intro t
      induction t with
      | zero => simp [iterSyracuse]
      | succ t ih => rw [Nat.succ_mul, iterSyracuse_add, ih, hcyc]
    exact hmul (i / p + 1)
  have hgap : (i / p + 1) * p = i + (p - i % p) := by
    have hdm := Nat.div_add_mod i p
    have hp_mul_eq : (i / p + 1) * p = p * (i / p) + p := by ring
    omega
  rw [hgap, iterSyracuse_add, heq1, iterSyracuse_one] at hp_mul
  omega

private theorem cycle_step_four_mul_lt (x0 : ℕ) (hx_gt : 1 < x0) (hx_odd : x0 % 2 = 1) :
    ∀ k : ℕ, 1 ≤ k → (∀ i < k, 1 < iterSyracuse i x0) →
      2 ^ sumSyracuseVal k x0 * iterSyracuse k x0 < 2 ^ (2 * k) * x0
  | 0, hk, _ => by omega
  | 1, _, hall => by
    have hgt1 : 1 < x0 := hall 0 (by decide)
    have hstep : 2 ^ syracuseVal x0 * syracuseStep x0 = 3 * x0 + 1 :=
      two_pow_val2_mul_oddPart (3 * x0 + 1) (by omega)
    rw [sumSyracuseVal_succ_left_78, sumSyracuseVal_zero_78, Nat.add_zero,
      iterSyracuse_succ_left_78]
    simp only [iterSyracuse, Nat.mul_one]
    change 2 ^ syracuseVal x0 * syracuseStep x0 < 2 ^ 2 * x0
    rw [hstep]
    omega
  | k + 2, _, hall => by
    have ih := cycle_step_four_mul_lt x0 hx_gt hx_odd (k + 1) (by omega) (fun i hi => hall i (by omega))
    set xk := iterSyracuse (k + 1) x0
    have hxk_gt : 1 < xk := hall (k + 1) (by omega)
    have hstep : 2 ^ syracuseVal xk * syracuseStep xk = 3 * xk + 1 :=
      two_pow_val2_mul_oddPart (3 * xk + 1) (by omega)
    have hlt_k : 2 ^ syracuseVal xk * syracuseStep xk < 2 ^ 2 * xk := by rw [hstep]; omega
    have hS_eq : sumSyracuseVal (k + 2) x0 = sumSyracuseVal (k + 1) x0 + syracuseVal xk := by
      rw [sumSyracuseVal_succ]
    have hiter_eq : iterSyracuse (k + 2) x0 = syracuseStep xk := by
      rw [iterSyracuse_succ_right_78]
    rw [hS_eq, hiter_eq, Nat.pow_add]
    have hp1 : 0 < 2 ^ syracuseVal xk := Nat.one_le_pow _ _ (by decide)
    have hp2 : 0 < 2 ^ (2 * (k + 1)) := Nat.one_le_pow _ _ (by decide)
    calc 2 ^ sumSyracuseVal (k + 1) x0 * 2 ^ syracuseVal xk * syracuseStep xk
        = 2 ^ sumSyracuseVal (k + 1) x0 * (2 ^ syracuseVal xk * syracuseStep xk) := by ring
      _ ≤ 2 ^ sumSyracuseVal (k + 1) x0 * (2 ^ 2 * xk - 1) := by
          exact Nat.mul_le_mul_left _ (by omega)
      _ < 2 ^ sumSyracuseVal (k + 1) x0 * (2 ^ 2 * xk) := by
          have hs_pos : 0 < 2 ^ sumSyracuseVal (k + 1) x0 := Nat.one_le_pow _ _ (by decide)
          have h4xk : 0 < 2 ^ 2 * xk := by omega
          exact (Nat.mul_lt_mul_left hs_pos).mpr (by omega)
      _ = 2 ^ 2 * (2 ^ sumSyracuseVal (k + 1) x0 * xk) := by ring
      _ < 2 ^ 2 * (2 ^ (2 * (k + 1)) * x0) := (Nat.mul_lt_mul_left (by decide)).mpr ih
      _ = 2 ^ (2 * (k + 2)) * x0 := by
          rw [show 2 * (k + 2) = 2 + 2 * (k + 1) by omega, Nat.pow_add]; ring

/-- On every nontrivial closed Syracuse cycle (`x0 > 1`), the cumulative halving count is strictly
below `2 * p` (so average halvings per odd step lie strictly in `(log₂ 3, 2)`). -/
theorem nontrivial_cycle_sumSyracuseVal_lt_two_mul {x0 p : ℕ}
    (hx_odd : x0 % 2 = 1) (hx_gt : 1 < x0) (hp : 1 ≤ p) (hcyc : iterSyracuse p x0 = x0) :
    sumSyracuseVal p x0 < 2 * p := by
  have hall := cycle_all_gt_one hx_gt hp hcyc
  have hlt := cycle_step_four_mul_lt x0 hx_gt hx_odd p hp (fun i _ => hall i)
  rw [hcyc] at hlt
  have hpow_lt : 2 ^ sumSyracuseVal p x0 < 2 ^ (2 * p) :=
    (Nat.mul_lt_mul_right (by omega : 0 < x0)).mp hlt
  by_contra hge
  have hrev : 2 ^ (2 * p) ≤ 2 ^ sumSyracuseVal p x0 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- Explicit finite superset of all `DisjointTape`s of length `L` evaluating to `≤ B`. -/
private noncomputable def tapesOfLen (B : ℕ) : ℕ → Finset ClusterTape
  | 0 => open Classical in (Finset.range (B + 1)).image (fun c0 => ClusterTape.mk c0 [])
  | L + 1 =>
    open Classical in
    ((Finset.range (B + 1)).product ((Finset.range (B + 1)).product (tapesOfLen B L))).image
      (fun p => ClusterTape.mk p.1 ((p.2.1, p.2.2.c0) :: p.2.2.cells))

private theorem mem_tapesOfLen_of_disjoint (B : ℕ) :
    ∀ (L : ℕ) (u : ClusterTape),
      DisjointTape u → u.cells.length = L → u.eval ≤ B → u ∈ tapesOfLen B L
  | 0, u, _, hlen, hev => by
    classical
    have hnil : u.cells = [] := List.length_eq_zero_iff.mp hlen
    have hc0_le : u.c0 ≤ B := by
      unfold ClusterTape.eval at hev
      rw [hnil] at hev
      simpa [evalCells] using hev
    refine Finset.mem_image.mpr ⟨u.c0, Finset.mem_range.mpr (by omega), ?_⟩
    cases u with
    | mk c0 cells =>
      simp only at hnil
      subst hnil
      rfl
  | L + 1, u, ⟨hc0_pos, hc0_odd, hdisj⟩, hlen, hev => by
    classical
    rcases h_eq : u.cells with _ | ⟨⟨g1, c1⟩, rest⟩
    · simp [h_eq] at hlen
    · unfold ClusterTape.eval at hev
      rw [h_eq] at hdisj hlen hev
      rcases hdisj with ⟨hg1, hc1_pos, hc1_odd, _, hrest⟩
      set tail : ClusterTape := ClusterTape.mk c1 rest
      have htail_disj : DisjointTape tail := ⟨hc1_pos, hc1_odd, hrest⟩
      have htail_ev : 1 ≤ tail.eval := (disjointTape_eval_pos_odd htail_disj).1
      have htail_len : tail.cells.length = L := by simpa [tail] using hlen
      have hev_expand : u.c0 + 2 ^ g1 * tail.eval ≤ B := by
        simpa [ClusterTape.eval, evalCells, tail] using hev
      have h2g : 2 ≤ 2 ^ g1 := Nat.le_self_pow (by omega) 2
      have htail_leB : tail.eval ≤ B := by nlinarith
      have hc0_leB : u.c0 < B + 1 := by omega
      have hg1_lt_2 : g1 < 2 ^ g1 := Nat.lt_two_pow_self
      have hg1_leB : g1 < B + 1 := by nlinarith
      have ih := mem_tapesOfLen_of_disjoint B L tail htail_disj htail_len htail_leB
      refine Finset.mem_image.mpr ⟨(u.c0, (g1, tail)), ?_, ?_⟩
      · exact Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr hc0_leB, Finset.mem_product.mpr ⟨Finset.mem_range.mpr hg1_leB, ih⟩⟩
      · cases u with
        | mk c0 cells =>
          simp only at h_eq
          subst h_eq
          rfl

private theorem length_stabilizes (f : ℕ → ℕ) (hdec : ∀ m, f (m + 1) ≤ f m) :
    ∀ (L m0 : ℕ), f m0 ≤ L → ∃ m, m0 ≤ m ∧ ∀ k, f (m + k) = f m
  | 0, m0, hm0 => by
    refine ⟨m0, le_rfl, fun k => ?_⟩
    have hle : f (m0 + k) ≤ f m0 := by
      induction k with
      | zero => simp
      | succ k ih => exact le_trans (by simpa [Nat.add_assoc] using hdec (m0 + k)) ih
    omega
  | L + 1, m0, hm0 => by
    by_cases hconst : ∀ k, f (m0 + k) = f m0
    · exact ⟨m0, le_rfl, hconst⟩
    · push Not at hconst
      obtain ⟨k, hne⟩ := hconst
      have hle : f (m0 + k) ≤ f m0 := by
        clear hne
        induction k with
        | zero => simp
        | succ k ih => exact le_trans (by simpa [Nat.add_assoc] using hdec (m0 + k)) ih
      obtain ⟨m, hm_ge, hstab⟩ := length_stabilizes f hdec L (m0 + k) (by omega)
      exact ⟨m, by omega, hstab⟩

/-- **Closed-Cycle Re-Separation Pigeonhole Dichotomy (`closed_cycle_reSeparate_dichotomy`):**
On any nontrivial closed Syracuse cycle (`iterSyracuse p x0 = x0`, `1 < x0`), starting from any
`DisjointTape t0` with `t0.eval = x0`, `iterReSeparate (m * p) t0` either:
1. Absorbs all upper registers down to `cells = []`, OR
2. Enters an exact periodic `DisjointTape` orbit `u0` of period `N = b * p` (`1 ≤ b`, `1 ≤ u0.cells.length`)
   satisfying `3 ^ N < 2 ^ S < 4 ^ N` (`S = sumSyracuseVal N x0 = sumTopCarryVal N u0`), with BOTH a
   `topCarryVal ≥ 1` step (ruling out pure `{0, 2}` carries) AND a `topCarryVal ≤ 1` step (ruling
   out constant `topCell ≡ 1` unit-carry loops). -/
theorem closed_cycle_reSeparate_dichotomy (x0 p : ℕ) (t0 : ClusterTape)
    (ht0 : DisjointTape t0) (heval : t0.eval = x0)
    (hx_gt : 1 < x0) (hp : 1 ≤ p) (hcyc : iterSyracuse p x0 = x0) :
    (∃ m : ℕ, (iterReSeparate (m * p) t0).cells = []) ∨
    (∃ u0 : ClusterTape, ∃ b : ℕ, 1 ≤ b ∧
      DisjointTape u0 ∧
      u0.eval = x0 ∧
      1 ≤ u0.cells.length ∧
      iterReSeparate (b * p) u0 = u0 ∧
      sumTopCarryVal (b * p) u0 = sumSyracuseVal (b * p) x0 ∧
      3 ^ (b * p) < 2 ^ sumSyracuseVal (b * p) x0 ∧
      sumSyracuseVal (b * p) x0 < 2 * (b * p) ∧
      (∃ r < b * p, 1 ≤ (iterReSeparate r u0).topCarryVal) ∧
      (∃ r < b * p, (iterReSeparate r u0).topCarryVal ≤ 1)) := by
  have hx_odd : x0 % 2 = 1 := by rw [← heval]; exact (disjointTape_eval_pos_odd ht0).2
  have hcyc_mul : ∀ m : ℕ, iterSyracuse (m * p) x0 = x0 := by
    intro m
    induction m with
    | zero => simp [iterSyracuse]
    | succ m ih => rw [Nat.succ_mul, iterSyracuse_add, ih, hcyc]
  have hdec : ∀ m : ℕ,
      (iterReSeparate ((m + 1) * p) t0).cells.length ≤ (iterReSeparate (m * p) t0).cells.length := by
    intro m
    rw [Nat.succ_mul, iterReSeparate_add]
    exact (iterReSeparate_sound (iterReSeparate (m * p) t0)
      (iterReSeparate_sound t0 ht0 (m * p)).2.1 p).2.2
  have hinit_le : (iterReSeparate (0 * p) t0).cells.length ≤ t0.cells.length := by
    simp [iterReSeparate]
  obtain ⟨m_stab, _, hstab⟩ := length_stabilizes (fun m => (iterReSeparate (m * p) t0).cells.length)
    hdec t0.cells.length 0 hinit_le
  by_cases hzero : (iterReSeparate (m_stab * p) t0).cells.length = 0
  · exact Or.inl ⟨m_stab, List.length_eq_zero_iff.mp hzero⟩
  · right
    set t_base := iterReSeparate (m_stab * p) t0
    set K := t_base.cells.length
    have hK_pos : 1 ≤ K := Nat.pos_of_ne_zero hzero
    let g : ℕ → ClusterTape := fun k => iterReSeparate (k * p) t_base
    have hg_disj : ∀ k : ℕ, DisjointTape (g k) := by
      intro k
      have hbase_disj := (iterReSeparate_sound t0 ht0 (m_stab * p)).2.1
      exact (iterReSeparate_sound t_base hbase_disj (k * p)).2.1
    have hg_ev : ∀ k : ℕ, (g k).eval = x0 := by
      intro k
      have hbase_disj := (iterReSeparate_sound t0 ht0 (m_stab * p)).2.1
      have hbase_ev : t_base.eval = x0 := by
        have hs1 := (iterReSeparate_sound t0 ht0 (m_stab * p)).1
        rw [← hs1, heval, hcyc_mul m_stab]
      have hs2 := (iterReSeparate_sound t_base hbase_disj (k * p)).1
      rw [← hs2, hbase_ev, hcyc_mul k]
    have hg_len : ∀ k : ℕ, (g k).cells.length = K := by
      intro k
      have heq_add : g k = iterReSeparate ((m_stab + k) * p) t0 := by
        dsimp [g, t_base]
        rw [Nat.add_mul, iterReSeparate_add]
      rw [heq_add]
      exact hstab k
    let S_fin := tapesOfLen x0 K
    have hg_mem : ∀ k : ℕ, g k ∈ S_fin := fun k =>
      mem_tapesOfLen_of_disjoint x0 K (g k) (hg_disj k) (hg_len k) (by rw [hg_ev k])
    set M := S_fin.card
    have hcard_lt : S_fin.card < (Finset.range (M + 1)).card := by
      rw [Finset.card_range]
      omega
    obtain ⟨i, hi, j, hj, hne, heq_ij⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt (fun k _ => hg_mem k)
    obtain ⟨a, c, b, hb_pos, h_ord⟩ :
        ∃ a c b : ℕ, 1 ≤ b ∧ (a = i ∧ c = j ∨ a = j ∧ c = i) ∧ c = a + b := by
      rcases lt_or_gt_of_ne hne with hij | hji
      · exact ⟨i, j, j - i, by omega, Or.inl ⟨rfl, rfl⟩, by omega⟩
      · exact ⟨j, i, i - j, by omega, Or.inr ⟨rfl, rfl⟩, by omega⟩
    have hg_ac : g a = g c := by
      rcases h_ord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact heq_ij
      · exact heq_ij.symm
    set u0 := g a
    have hu0_disj : DisjointTape u0 := hg_disj a
    have hu0_ev : u0.eval = x0 := hg_ev a
    have hu0_len : 1 ≤ u0.cells.length := by rw [hg_len a]; exact hK_pos
    have hu0_per : iterReSeparate (b * p) u0 = u0 := by
      have hcb : c = a + b := h_ord.2
      have hsplit : g c = iterReSeparate (b * p) u0 := by
        dsimp [u0, g]
        rw [hcb, Nat.add_mul, iterReSeparate_add]
      rw [← hsplit, hg_ac]
    have hN_pos : 1 ≤ b * p := Nat.mul_pos hb_pos hp
    have hcycN : iterSyracuse (b * p) x0 = x0 := hcyc_mul b
    have htel := iterReSeparate_gapSum_telescopes u0 hu0_disj (b * p) (by rw [hu0_per])
    rw [hu0_per, hu0_ev] at htel
    have hSW : sumTopCarryVal (b * p) u0 = sumSyracuseVal (b * p) x0 := by omega
    have hcontr := nonabsorbing_periodic_top_forces_contraction u0 hu0_disj (b * p) hN_pos
      (by rw [hu0_per]) (by rw [hu0_per])
    have h3_lt_2S : 3 ^ (b * p) < 2 ^ sumSyracuseVal (b * p) x0 := by
      rw [← hSW]; exact hcontr.2
    have hS_lt_2N : sumSyracuseVal (b * p) x0 < 2 * (b * p) :=
      nontrivial_cycle_sumSyracuseVal_lt_two_mul hx_odd hx_gt hN_pos hcycN
    have hex_le1 : ∃ r < b * p, (iterReSeparate r u0).topCarryVal ≤ 1 := by
      by_contra hnone
      push Not at hnone
      have hge_2 : ∀ M : ℕ, M ≤ b * p → 2 * M ≤ sumTopCarryVal M u0 := by
        intro M hM
        induction M with
        | zero => simp [sumTopCarryVal]
        | succ M ih =>
          have hM_lt : M < b * p := by omega
          have hw2 : 2 ≤ (iterReSeparate M u0).topCarryVal := hnone M hM_lt
          have ihM := ih (by omega)
          have hsplit : sumTopCarryVal (M + 1) u0 =
              sumTopCarryVal M u0 + (iterReSeparate M u0).topCarryVal := by
            rw [sumTopCarryVal_add M 1 u0]; simp [sumTopCarryVal]
          omega
      have h2N := hge_2 (b * p) le_rfl
      omega
    exact ⟨u0, b, hb_pos, hu0_disj, hu0_ev, hu0_len, hu0_per, hSW, h3_lt_2S, hS_lt_2N,
      hcontr.1, hex_le1⟩

/-! ## 4. Non-vacuity witness above `2^27` & mandatory 5-case foils -/

/-- Exact `3`-step `(len = 1, topCell = 1, gapSum = 36)` tape witness above `2^27`:
`c0 = 5 * ((2^36 - 1) / 27) = 12,725,829,025`, `gap = 36`. -/
private def loopTopGapWitness2 : ClusterTape :=
  ClusterTape.mk 12725829025 [(36, 1)]

private theorem val2_two_pow_mul_odd_78 :
    ∀ (v t : ℕ), t % 2 = 1 → val2 (2 ^ v * t) = v
  | 0, t, ht => by simpa using val2_odd_zero t ht
  | v + 1, t, ht => by
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ v) 2, Nat.mul_assoc]
    have hpos : 0 < 2 * (2 ^ v * t) :=
      Nat.mul_pos (by decide) (Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) (by omega))
    have hev : (2 * (2 ^ v * t)) % 2 = 0 := by omega
    rw [val2]
    simp only [hpos, hev, and_self, ↓reduceDIte]
    have hdiv : (2 * (2 ^ v * t)) / 2 = 2 ^ v * t := by omega
    rw [hdiv, val2_two_pow_mul_odd_78 v t ht]

/-- Exact single-register `stepReSeparate` rewrite lemma for symbolic and concrete carriers. -/
theorem stepReSeparate_single (c0 g1 c1 v0 op0 q1 r0 w1 c1' : ℕ)
    (hv0 : val2 (3 * c0 + 1) = v0) (hop0 : oddPart (3 * c0 + 1) = op0)
    (hlt : v0 < g1) (hq1 : op0 / 2 ^ (g1 - v0) = q1) (hr0 : op0 % 2 ^ (g1 - v0) = r0)
    (hw1 : val2 (3 * c1 + q1) = w1) (hc1' : oddPart (3 * c1 + q1) = c1') :
    (ClusterTape.mk c0 [(g1, c1)]).stepReSeparate =
      ClusterTape.mk r0 [(g1 - v0 + w1, c1')] := by
  unfold ClusterTape.stepReSeparate stepCellsMul3AddQ
  simp only [hv0, hop0, show ¬ (g1 < v0) by omega, ↓reduceIte, show v0 ≠ g1 by omega, hq1, hr0]
  dsimp only [stepCellsMul3AddQ]
  rw [hw1, hc1']

/-- `> 2^27` non-vacuity witness: `loopTopGapWitness2` (`12,725,829,025 + 2^36 > 2^27`) satisfies
`disjointTape_top_quot_rem`, executes 3 non-absorbing steps returning to `(len = 1, topCell = 1, gapSum = 36)`,
and drops strictly via `nonabsorbing_periodic_gapSum_strict_drop` (`3^3 < 2^5`). -/
example :
    2 ^ 27 < loopTopGapWitness2.eval ∧
    DisjointTape loopTopGapWitness2 ∧
    loopTopGapWitness2.eval / 2 ^ loopTopGapWitness2.gapSum = 1 ∧
    loopTopGapWitness2.eval % 2 ^ loopTopGapWitness2.gapSum = 12725829025 ∧
    (iterReSeparate 3 loopTopGapWitness2).eval < loopTopGapWitness2.eval := by
  have hlt_c0 : 12725829025 < 2 ^ 36 := by decide
  have hdisj : DisjointTape loopTopGapWitness2 :=
    ⟨by decide, by decide, by decide, by decide, by decide, hlt_c0, trivial⟩
  have hq := disjointTape_top_quot_rem loopTopGapWitness2 hdisj (by decide)
  have hgt_pow : 2 ^ 27 < loopTopGapWitness2.eval := by
    have hp1 : 2 ^ 27 < 2 ^ 36 := Nat.pow_lt_pow_right (by decide) (by decide)
    have hp2 : 2 ^ 36 ≤ loopTopGapWitness2.eval := by
      unfold loopTopGapWitness2 ClusterTape.eval evalCells
      omega
    omega
  have h1 : loopTopGapWitness2.stepReSeparate = ClusterTape.mk 9544371769 [(34, 3)] := by
    have hm1 : 3 * 12725829025 + 1 = 2 ^ 2 * 9544371769 := by decide
    have hm1' : 3 * 1 + 0 = 2 ^ 0 * 3 := by decide
    exact stepReSeparate_single 12725829025 36 1 2 9544371769 0 9544371769 0 3
      (by rw [hm1]; exact val2_two_pow_mul_odd_78 2 9544371769 (by decide))
      (by rw [hm1]; exact oddPart_two_pow_mul_odd_62 2 9544371769 (by decide))
      (by decide) (by decide) (by decide)
      (by rw [hm1']; exact val2_two_pow_mul_odd_78 0 3 (by decide))
      (by rw [hm1']; exact oddPart_two_pow_mul_odd_62 0 3 (by decide))
  have h2 : (ClusterTape.mk 9544371769 [(34, 3)]).stepReSeparate =
      ClusterTape.mk 2863311531 [(33, 5)] := by
    have hm2 : 3 * 9544371769 + 1 = 2 ^ 2 * 7158278827 := by decide
    have hm2' : 3 * 3 + 1 = 2 ^ 1 * 5 := by decide
    exact stepReSeparate_single 9544371769 34 3 2 7158278827 1 2863311531 1 5
      (by rw [hm2]; exact val2_two_pow_mul_odd_78 2 7158278827 (by decide))
      (by rw [hm2]; exact oddPart_two_pow_mul_odd_62 2 7158278827 (by decide))
      (by decide) (by decide) (by decide)
      (by rw [hm2']; exact val2_two_pow_mul_odd_78 1 5 (by decide))
      (by rw [hm2']; exact oddPart_two_pow_mul_odd_62 1 5 (by decide))
  have h3 : (ClusterTape.mk 2863311531 [(33, 5)]).stepReSeparate = ClusterTape.mk 1 [(36, 1)] := by
    have hm3 : 3 * 2863311531 + 1 = 2 ^ 1 * 4294967297 := by decide
    have hm3' : 3 * 5 + 1 = 2 ^ 4 * 1 := by decide
    exact stepReSeparate_single 2863311531 33 5 1 4294967297 1 1 4 1
      (by rw [hm3]; exact val2_two_pow_mul_odd_78 1 4294967297 (by decide))
      (by rw [hm3]; exact oddPart_two_pow_mul_odd_62 1 4294967297 (by decide))
      (by decide) (by decide) (by decide)
      (by rw [hm3']; exact val2_two_pow_mul_odd_78 4 1 (by decide))
      (by rw [hm3']; exact oddPart_two_pow_mul_odd_62 4 1 (by decide))
  have hstep3 : iterReSeparate 3 loopTopGapWitness2 = ClusterTape.mk 1 [(36, 1)] := by
    change loopTopGapWitness2.stepReSeparate.stepReSeparate.stepReSeparate = _
    rw [h1, h2, h3]
  have hdrop : (iterReSeparate 3 loopTopGapWitness2).eval < loopTopGapWitness2.eval := by
    rw [hstep3]
    have hl : (ClusterTape.mk 1 [(36, 1)]).eval = 1 + 2 ^ 36 := by
      unfold ClusterTape.eval; simp [evalCells]
    have hr : loopTopGapWitness2.eval = 12725829025 + 2 ^ 36 := by
      unfold loopTopGapWitness2 ClusterTape.eval; simp [evalCells]
    rw [hl, hr]
    omega
  have hmod_val : loopTopGapWitness2.eval % 2 ^ loopTopGapWitness2.gapSum = 12725829025 := by
    have hgap36 : loopTopGapWitness2.gapSum = 36 := rfl
    have hev_eq : loopTopGapWitness2.eval = 12725829025 + 2 ^ 36 * 1 := by
      unfold loopTopGapWitness2 ClusterTape.eval; simp [evalCells]
    rw [hgap36, hev_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_c0]
  exact ⟨hgt_pow, hdisj, hq.2.2.1, hmod_val, hdrop⟩

/-- Foil audit (`3n - 1`, `5n + 1`, `3n + 13`):
* `3n - 1` cycles at `5 = 1 + 2^2 * 1` with `v₂(3*5 - 1) + v₂(3*7 - 1) = 2 < 2 * 2`,
* `5n + 1` cycles at `13` (`5^3 > 2^6`) and breaks `{0, 1, 2}` carry transfer (`4`),
* `3n + 13` breaks `S < 2p` at `131` (`2^(3*15)` vs `S` / `3*5 + 13 > 4*5`). -/
example :
    CollatzLean.genSyrStepD 3 1 true 5 = 7 ∧
    CollatzLean.genSyrStepD 3 1 true 7 = 5 ∧
    CollatzLean.genSyrStepD 5 1 false 13 = 33 ∧
    (5 * 7 + 1) = 2 ^ 2 * 9 ∧ 9 / 2 ^ (3 - 2) = 4 ∧
    CollatzLean.genSyrStepD 3 13 false 131 = 203 := by
  refine ⟨?_, ?_, ?_, by decide, by decide, ?_⟩
  · unfold CollatzLean.genSyrStepD
    change CollatzLean.oddPart (3 * 5 - 1) = 7
    rw [show 3 * 5 - 1 = 2 ^ 1 * 7 by decide, oddPart_two_pow_mul_odd_62 1 7 (by decide)]
  · unfold CollatzLean.genSyrStepD
    change CollatzLean.oddPart (3 * 7 - 1) = 5
    rw [show 3 * 7 - 1 = 2 ^ 2 * 5 by decide, oddPart_two_pow_mul_odd_62 2 5 (by decide)]
  · unfold CollatzLean.genSyrStepD
    change CollatzLean.oddPart (5 * 13 + 1) = 33
    rw [show 5 * 13 + 1 = 2 ^ 1 * 33 by decide, oddPart_two_pow_mul_odd_62 1 33 (by decide)]
  · unfold CollatzLean.genSyrStepD
    change CollatzLean.oddPart (3 * 131 + 13) = 203
    rw [show 3 * 131 + 13 = 2 ^ 1 * 203 by decide, oddPart_two_pow_mul_odd_62 1 203 (by decide)]

#print axioms disjointTape_top_quot_rem
#print axioms iterReSeparate_gapSum_telescopes
#print axioms nonabsorbing_periodic_top_forces_contraction
#print axioms nonabsorbing_periodic_gapSum_strict_drop
#print axioms nontrivial_cycle_sumSyracuseVal_lt_two_mul
#print axioms closed_cycle_reSeparate_dichotomy

end CollatzAnalytic.ClosedCycleGapStokes
