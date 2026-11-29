import Mathlib.Tactic
import CollatzLean.ClusterCollisionCalculus
import CollatzLean.GenAffineStepOddD
import CollatzAnalytic.BoundedOnesRunsCycle

/-!
# Barrier B-48: ClusterTape Register Erasure Is Blind to `onesRuns` Splitting

Proves that strict register erasure on `ClusterTape` (`(t.stepExact).cells.length < t.cells.length`)
does **not** prevent an upward step in both value (`t.eval < syracuseStep t.eval`) and maximal
ones-run complexity (`onesRuns t.eval < onesRuns (syracuseStep t.eval)`):

For every threshold `M : ℕ` and every register count `K ≥ 1`, let `L := M + 5` and
`t := ClusterTape.mk 7 ((4, 2 ^ L - 1) :: sparseUpperCells L (K - 1))`. Then:
1. `M < t.eval` and `t.cells.length = K` (`K + 1` total clusters);
2. `onesRuns t.eval = K + 1`;
3. `(t.stepExact).cells.length < t.cells.length` (strict `ClusterTape` register erasure to `≤ K - 1`);
4. `t.eval < syracuseStep t.eval` (`v = 1` rising Syracuse step);
5. `onesRuns (syracuseStep t.eval) = K + 2 > onesRuns t.eval` (`111₂ = 7` splits carry-free into
   `11₂` and `1^L ↦ 1 0 1^(L-1)`, adding one fresh `1`-run while preserving all `K - 1` upper runs).

Thus register-count descent alone cannot serve as a monotone Lyapunov variant for `onesRuns ≥ K`.

**Ledger ID:** `B-48` (`clusterTape_erasure_blind_to_onesRuns_splitting_barrier`).
-/

namespace CollatzSynthesis.MacroClusterSplittingBarrier

open CollatzLean
open CollatzAnalytic.BoundedOnesRunsCycle

/-! ## 1. Sparse upper cells and `upperS` evaluation -/

/-- Isolated unit registers spaced by `4`-bit gaps above a gap `L + 4`. -/
def sparseUpperCells (L : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | m + 1 => (L + 4, 1) :: List.replicate m (4, 1)

/-- Sparse `16`-adic integer sum `S_m = ∑_{i=0}^{m-1} 16^i`. -/
def upperS : ℕ → ℕ
  | 0 => 0
  | m + 1 => 1 + 16 * upperS m

/-- Explicit `(K)`-cell `ClusterTape` witnessing register erasure alongside `onesRuns` splitting. -/
def splittingTape (L K : ℕ) : ClusterTape :=
  ClusterTape.mk 7 ((4, 2 ^ L - 1) :: sparseUpperCells L (K - 1))

theorem splittingTape_cells_length (L K : ℕ) (hK : 1 ≤ K) :
    (splittingTape L K).cells.length = K := by
  unfold splittingTape
  cases h : K - 1 with
  | zero =>
    simp only [sparseUpperCells, List.length_cons, List.length_nil]
    omega
  | succ m =>
    simp only [sparseUpperCells, List.length_cons, List.length_replicate]
    omega

private theorem one_add_evalCells_rep (m : ℕ) :
    1 + evalCells (List.replicate m (4, 1)) = upperS (m + 1) := by
  induction m with
  | zero => simp [evalCells, upperS]
  | succ m ih =>
    simp only [List.replicate_succ, evalCells]
    change 1 + 2 ^ 4 * (1 + evalCells (List.replicate m (4, 1))) = upperS (m + 2)
    rw [ih]
    unfold upperS
    norm_num

theorem evalCells_sparseUpperCells (L m : ℕ) :
    evalCells (sparseUpperCells L m) = 2 ^ (L + 4) * upperS m := by
  cases m with
  | zero => simp [sparseUpperCells, evalCells, upperS]
  | succ m =>
    simp only [sparseUpperCells, evalCells]
    rw [one_add_evalCells_rep m]

theorem splittingTape_eval (L K : ℕ) :
    (splittingTape L K).eval =
      7 + 16 * ((2 ^ L - 1) + 2 ^ (L + 4) * upperS (K - 1)) := by
  unfold splittingTape ClusterTape.eval
  simp only [evalCells]
  rw [evalCells_sparseUpperCells, show 2 ^ 4 = 16 by decide]

theorem splittingTape_eval_gt (M K : ℕ) :
    M < (splittingTape (M + 5) K).eval := by
  have hpow : M + 10 ≤ 2 ^ (M + 4) := by
    induction M with
    | zero => decide
    | succ m ih =>
      have : 2 ^ (m + 1 + 4) = 2 * 2 ^ (m + 4) := by
        rw [show m + 1 + 4 = (m + 4) + 1 by omega, pow_succ]; ring
      omega
  have hpowL : 2 ^ (M + 5) ≥ 2 * (M + 10) := by
    rw [show M + 5 = (M + 4) + 1 by omega, pow_succ]; omega
  rw [splittingTape_eval]
  have hp1 : 1 ≤ 2 ^ (M + 5) := Nat.one_le_two_pow
  omega

/-! ## 2. Exact `onesRuns` before and after `syracuseStep` (`4 ≤ L`) -/

theorem onesRuns_upperS (m : ℕ) : onesRuns (upperS m) = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold upperS
    rw [show 1 + 16 * upperS m = 2 ^ 4 * upperS m + 1 by ring]
    rw [onesRuns_append_far_one 4 (upperS m) (by decide), ih]

theorem onesRuns_three_mul_upperS (m : ℕ) : onesRuns (3 * upperS m) = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold upperS
    have heq : 3 * (1 + 16 * upperS m) = 2 ^ 2 * (4 * (3 * upperS m)) + (2 ^ 2 - 1) := by ring
    have hev : (4 * (3 * upperS m)) % 2 = 0 := by omega
    rw [heq, onesRuns_append_ones_even 2 (4 * (3 * upperS m)) (by decide) hev]
    rw [show 4 * (3 * upperS m) = 2 ^ 2 * (3 * upperS m) by ring, onesRuns_two_pow_mul, ih]

theorem splittingTape_onesRuns_before (L K : ℕ) (hL : 4 ≤ L) (hK : 1 ≤ K) :
    onesRuns (splittingTape L K).eval = K + 1 := by
  rw [splittingTape_eval]
  set X := (2 ^ L - 1) + 2 ^ (L + 4) * upperS (K - 1)
  have houter : 7 + 16 * X = 2 ^ 3 * (2 * X) + (2 ^ 3 - 1) := by ring
  rw [houter, onesRuns_append_ones_even 3 (2 * X) (by decide) (by omega), onesRuns_two_mul]
  have hX : X = 2 ^ L * (2 ^ 4 * upperS (K - 1)) + (2 ^ L - 1) := by
    dsimp [X]
    rw [Nat.pow_add 2 L 4]
    ring
  rw [hX, onesRuns_append_ones_even L (2 ^ 4 * upperS (K - 1)) (by omega) (by decide),
    onesRuns_two_pow_mul, onesRuns_upperS]
  omega

theorem splittingTape_syracuse_val_and_gt (L K : ℕ) (hL : 4 ≤ L) :
    syracuseStep (splittingTape L K).eval =
      11 + 24 * ((2 ^ L - 1) + 2 ^ (L + 4) * upperS (K - 1)) ∧
    (splittingTape L K).eval < syracuseStep (splittingTape L K).eval := by
  rw [splittingTape_eval]
  set X := (2 ^ L - 1) + 2 ^ (L + 4) * upperS (K - 1)
  have hs : syracuseStep (7 + 16 * X) = 11 + 24 * X :=
    syracuseStep_eq_of_factor _ 1 (11 + 24 * X) (by ring) (by omega)
  refine ⟨hs, ?_⟩
  rw [hs]
  have _ := hL
  omega

theorem splittingTape_onesRuns_after (L K : ℕ) (hL : 4 ≤ L) (hK : 1 ≤ K) :
    onesRuns (syracuseStep (splittingTape L K).eval) = K + 2 := by
  rw [(splittingTape_syracuse_val_and_gt L K hL).1]
  set S := upperS (K - 1)
  have hpL1 : 1 ≤ 2 ^ (L - 1) := Nat.one_le_two_pow
  have hpowL : 2 ^ L = 2 * 2 ^ (L - 1) := by
    conv_lhs => rw [show L = (L - 1) + 1 by omega, Nat.pow_succ]; ring
  have hpowL4 : 2 ^ (L + 4) = 32 * 2 ^ (L - 1) := by
    rw [show L + 4 = (L - 1) + 5 by omega, Nat.pow_add]; ring
  have h1 : 11 + 24 * ((2 ^ L - 1) + 2 ^ (L + 4) * S) =
      2 ^ 4 * (2 ^ (L - 1) * (2 ^ 4 * (3 * S) + 2) + (2 ^ (L - 1) - 1)) + 3 := by
    have h2 : 2 ^ L ≥ 2 := by rw [hpowL]; omega
    zify [h2, hpL1]
    have hpowL_z : (2 : ℤ) ^ L = 2 * (2 : ℤ) ^ (L - 1) := by exact_mod_cast hpowL
    have hpowL4_z : (2 : ℤ) ^ (L + 4) = 32 * (2 : ℤ) ^ (L - 1) := by exact_mod_cast hpowL4
    rw [hpowL_z, hpowL4_z]
    ring
  set M := 2 ^ (L - 1) * (2 ^ 4 * (3 * S) + 2) + (2 ^ (L - 1) - 1)
  have houter : 2 ^ 4 * M + 3 = 2 ^ 2 * (4 * M) + (2 ^ 2 - 1) := by ring
  rw [h1, houter, onesRuns_append_ones_even 2 (4 * M) (by decide) (by omega),
    show 4 * M = 2 ^ 2 * M by ring, onesRuns_two_pow_mul]
  dsimp [M]
  have hLm1 : 1 ≤ L - 1 := by omega
  have hev_inner : (2 ^ 4 * (3 * S) + 2) % 2 = 0 := by omega
  rw [onesRuns_append_ones_even (L - 1) _ hLm1 hev_inner]
  rw [show 2 ^ 4 * (3 * S) + 2 = 2 * (2 ^ 3 * (3 * S) + 1) by ring, onesRuns_two_mul]
  rw [onesRuns_append_far_one 3 (3 * S) (by decide), onesRuns_three_mul_upperS]
  omega

/-! ## 3. Barrier `B-48`, Non-Vacuity (`> 2^27`), Foils, and Axiom Audit -/

/-- **Barrier `B-48` (`clusterTape_erasure_blind_to_onesRuns_splitting_barrier`):**
Strict register erasure on `ClusterTape` (`(t.stepExact).cells.length < t.cells.length`) is
blind to `onesRuns` growth: for every floor `M : ℕ` and every register count `K ≥ 1`, there is
a `K`-cell `ClusterTape` `t` with `M < t.eval` and `onesRuns t.eval = K + 1` whose single
Syracuse step strictly erases a `ClusterTape` register while strictly increasing both the integer
value `t.eval < syracuseStep t.eval` and `onesRuns` (`K + 1 ↦ K + 2`). -/
theorem clusterTape_erasure_blind_to_onesRuns_splitting_barrier :
    ∀ M K : ℕ, 1 ≤ K →
      ∃ t : ClusterTape,
        M < t.eval ∧
        t.cells.length = K ∧
        onesRuns t.eval = K + 1 ∧
        (t.stepExact).cells.length < t.cells.length ∧
        t.eval < syracuseStep t.eval ∧
        onesRuns t.eval < onesRuns (syracuseStep t.eval) := by
  intro M K hK
  refine ⟨splittingTape (M + 5) K, splittingTape_eval_gt M K,
    splittingTape_cells_length (M + 5) K hK,
    splittingTape_onesRuns_before (M + 5) K (by omega) hK, ?_,
    (splittingTape_syracuse_val_and_gt (M + 5) K (by omega)).2, ?_⟩
  · unfold splittingTape
    exact clusterTape_collision_erases_register 7 4 (2 ^ (M + 5) - 1)
      (sparseUpperCells (M + 5) (K - 1)) (by decide)
  · rw [splittingTape_onesRuns_before (M + 5) K (by omega) hK,
      splittingTape_onesRuns_after (M + 5) K (by omega) hK]
    omega

/-- Non-vacuity witness above `2^27`: `M = 2^27`, `K = 3` (`L = 30` explicit small tape). -/
example :
    let t := splittingTape 30 3
    2 ^ 27 < t.eval ∧
    t.cells.length = 3 ∧
    onesRuns t.eval = 4 ∧
    (t.stepExact).cells.length < t.cells.length ∧
    t.eval < syracuseStep t.eval ∧
    onesRuns (syracuseStep t.eval) = 5 := by
  refine ⟨?_, splittingTape_cells_length 30 3 (by decide),
    splittingTape_onesRuns_before 30 3 (by decide) (by decide), ?_,
    (splittingTape_syracuse_val_and_gt 30 3 (by decide)).2,
    splittingTape_onesRuns_after 30 3 (by decide) (by decide)⟩
  · rw [splittingTape_eval]
    have hpow : 2 ^ 27 < 2 ^ 30 := Nat.pow_lt_pow_right (by decide) (by decide)
    omega
  · unfold splittingTape
    exact clusterTape_collision_erases_register 7 4 (2 ^ 30 - 1)
      (sparseUpperCells 30 2) (by decide)

/-- Foil (`3n - 1` carry foil): `5` cycles under `3n - 1` (`5 ↔ 7`), whereas under `3n + 1`
our splitting core `7` splits `111₂ ↦ 11₂, 10...`. -/
example : CollatzLean.iterGenSyrD 3 1 true 2 5 = 5 :=
  CollatzLean.minus1_cycles_5_17.1

/-- Foil (`3n + 13` `d > 1` foil): `131` cycles under `3n + 13`. -/
example : CollatzLean.iterGenSyrD 3 13 false 15 131 = 131 :=
  CollatzLean.plus13_cycle_131

#print axioms splittingTape_onesRuns_before
#print axioms splittingTape_onesRuns_after
#print axioms clusterTape_erasure_blind_to_onesRuns_splitting_barrier

end CollatzSynthesis.MacroClusterSplittingBarrier
