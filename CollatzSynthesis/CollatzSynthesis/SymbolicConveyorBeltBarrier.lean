/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.BoundedOnesRunsFive
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

/-!
# Barrier `B-45`: Monotone Runs–Window Conveyor-Belt & Fixed-Window Coalescing Loop

Formalizes the Side B obstruction discovered in Track 1 (`simulations/discovery/symseg_conveyor_belt_all_k_lab.py`):

1. **No Monotone `(onesRuns, mod 2^L)` Ranking Across All `K` (`conveyor_belt_no_monotone_runs_window_lyapunov`):**
   Even though `symSyr` never increases `varCount` and `BoundedOnesRunsFive` closes every cycle
   with `onesRuns ≤ 5`, **no** potential `Φ : ℕ → ZMod (2 ^ L) → ℝ` that is non-increasing in
   `onesRuns` (`r₂ ≤ r₁ → Φ r₁ w ≤ Φ r₂ w`) can strictly decrease along all `onesRuns`-unbounded
   trajectories above `M` (`∀ L M Φ`): the explicit conveyor-belt family
   `n = 1 + 2 ^ (L + 19 + M) * (2 ^ 30 - 1)` keeps `iterSyracuse t n ≡ 1 (mod 2^L)` across
   `0 ≤ t ≤ 8` while `onesRuns` drops from `10` at step `7` to `8` at step `8`.
2. **Fixed-Window Run-Coalescing Loops (`coalesceWindow_spurious_loop_L_le_four`):**
   Coalescing adjacent same-bit `fix` pairs beyond a fixed segment index `L` creates self-loops
   inside `symOnesRuns ≤ 3` at `L ∈ {0, 2, 4}` (`P = [.var true, .fix false, .fix true]` loops back
   to `P` in `3` symbolic steps) despite every concrete `Matches P n` exiting `onesRuns ≤ 3`.

Refutes ranking purely by `(K - onesRuns, n mod 2^L)` without tracking suffix/height growth
(`varCount`, `topSuffixVal`, or `2`-adic carry exhaustion).
-/

namespace CollatzSynthesis.SymbolicConveyorBeltBarrier

open CollatzLean CollatzAnalytic.BoundedOnesRunsCycle CollatzAnalytic.BoundedOnesRunsThree
open CollatzAnalytic.BoundedOnesRunsFour CollatzAnalytic.BoundedOnesRunsFive

/-! ### 1. Exact isolated conveyor-belt orbit `1 + 2^G * m` -/

private theorem syracuseStep_one_add_two_pow (g m : ℕ) (hg : 3 ≤ g) (_hm : m % 2 = 1) :
    syracuseStep (1 + 2 ^ g * m) = 1 + 2 ^ (g - 2) * (3 * m) := by
  obtain ⟨k, rfl⟩ : ∃ k, g = k + 3 := ⟨g - 3, by omega⟩
  have hpow3 : 2 ^ (k + 3) = 4 * 2 ^ (k + 1) := by
    rw [show k + 3 = (k + 1) + 2 by omega, Nat.pow_add]; ring
  have hodd : (1 + 2 ^ (k + 1) * (3 * m)) % 2 = 1 := by
    rw [pow_succ, show 2 ^ k * 2 * (3 * m) = 2 * (2 ^ k * (3 * m)) by ring]; omega
  apply syracuseStep_eq_of_factor _ 2 _
  · rw [show k + 3 - 2 = k + 1 by omega, hpow3]; ring
  · exact hodd

private theorem iterSyracuse_one_add_two_pow :
    ∀ (t G m : ℕ), 2 * t + 1 ≤ G → m % 2 = 1 →
      iterSyracuse t (1 + 2 ^ G * m) = 1 + 2 ^ (G - 2 * t) * (3 ^ t * m) := by
  intro t
  induction t with
  | zero => intro G m _ _; simp [iterSyracuse]
  | succ t ih =>
    intro G m hG hm
    have hlt : 2 * t + 1 ≤ G := by omega
    have hg3 : 3 ≤ G - 2 * t := by omega
    have hm_odd : (3 ^ t * m) % 2 = 1 := by
      have h3odd : ∀ j : ℕ, 3 ^ j % 2 = 1 := by
        intro j
        induction j with
        | zero => rfl
        | succ j ihj => rw [pow_succ, Nat.mul_mod, ihj]
      rw [Nat.mul_mod, h3odd t, hm]
    rw [iterSyracuse_add t 1 _, ih G m hlt hm]
    change syracuseStep (1 + 2 ^ (G - 2 * t) * (3 ^ t * m)) = _
    rw [syracuseStep_one_add_two_pow (G - 2 * t) (3 ^ t * m) hg3 hm_odd]
    have hsub : G - 2 * t - 2 = G - 2 * (t + 1) := by omega
    rw [hsub, pow_succ', mul_assoc]

/-! ### 2. Exact `onesRuns` drop (`10 → 8`) on the conveyor-belt witness -/

private theorem onesRuns_three_pow_7_mersenne30 :
    onesRuns (3 ^ 7 * (2 ^ 30 - 1)) = 9 := by
  rw [← fastOnesRuns_eq 45 (3 ^ 7 * (2 ^ 30 - 1)) (by decide)]; decide

private theorem onesRuns_three_pow_8_mersenne30 :
    onesRuns (3 ^ 8 * (2 ^ 30 - 1)) = 7 := by
  rw [← fastOnesRuns_eq 45 (3 ^ 8 * (2 ^ 30 - 1)) (by decide)]; decide

private theorem onesRuns_conveyor_step7 (g : ℕ) (hg : 2 ≤ g) :
    onesRuns (1 + 2 ^ g * (3 ^ 7 * (2 ^ 30 - 1))) = 10 := by
  rw [add_comm, onesRuns_append_far_one g _ hg, onesRuns_three_pow_7_mersenne30]

private theorem onesRuns_conveyor_step8 (g : ℕ) (hg : 2 ≤ g) :
    onesRuns (1 + 2 ^ g * (3 ^ 8 * (2 ^ 30 - 1))) = 8 := by
  rw [add_comm, onesRuns_append_far_one g _ hg, onesRuns_three_pow_8_mersenne30]

private theorem zmod_one_add_two_pow_mul (L g m : ℕ) (hL : L ≤ g) :
    ((1 + 2 ^ g * m : ℕ) : ZMod (2 ^ L)) = 1 := by
  have hdvd : 2 ^ L ∣ 2 ^ g * m := dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hL) m
  rw [Nat.cast_add, Nat.cast_one, (ZMod.natCast_eq_zero_iff (2 ^ g * m) (2 ^ L)).mpr hdvd, add_zero]

private theorem conveyor_orbit_abstract (L M m₀ : ℕ) (hm_pos : 1 ≤ m₀) (hm_odd : m₀ % 2 = 1)
    (hr7_m : onesRuns (3 ^ 7 * m₀) = 9) (hr8_m : onesRuns (3 ^ 8 * m₀) = 7) :
    let n := 1 + 2 ^ (L + 19 + M) * m₀
    M < n ∧ n % 2 = 1 ∧
    iterSyracuse 8 n < iterSyracuse 7 n ∧
    ((iterSyracuse 7 n : ℕ) : ZMod (2 ^ L)) = ((iterSyracuse 8 n : ℕ) : ZMod (2 ^ L)) ∧
    onesRuns (iterSyracuse 8 n) < onesRuns (iterSyracuse 7 n) ∧
    onesRuns (iterSyracuse 7 n) = 10 ∧
    onesRuns (iterSyracuse 8 n) = 8 ∧
    ((iterSyracuse 7 n : ℕ) : ZMod (2 ^ L)) = 1 ∧
    ((iterSyracuse 8 n : ℕ) : ZMod (2 ^ L)) = 1 := by
  dsimp only
  set G := L + 19 + M
  have hMlt : M < 2 ^ G := by
    have := Nat.lt_two_pow_self (n := G)
    omega
  have hn_gt : M < 1 + 2 ^ G * m₀ := by
    have hmul : 2 ^ G ≤ 2 ^ G * m₀ := Nat.le_mul_of_pos_right _ hm_pos
    omega
  have hn_odd : (1 + 2 ^ G * m₀) % 2 = 1 := by
    have hev : (2 ^ G * m₀) % 2 = 0 := by
      have hG1 : G = (L + 18 + M) + 1 := by omega
      rw [hG1, pow_succ, show 2 ^ (L + 18 + M) * 2 * m₀ = 2 * (2 ^ (L + 18 + M) * m₀) by ring]
      omega
    omega
  have h7 := iterSyracuse_one_add_two_pow 7 G m₀ (by omega) hm_odd
  have h8 := iterSyracuse_one_add_two_pow 8 G m₀ (by omega) hm_odd
  have hlt_val : iterSyracuse 8 (1 + 2 ^ G * m₀) < iterSyracuse 7 (1 + 2 ^ G * m₀) := by
    rw [h7, h8]
    have hsplit : 2 ^ (G - 2 * 7) = 4 * 2 ^ (G - 2 * 8) := by
      rw [show G - 2 * 7 = (G - 2 * 8) + 2 by omega, Nat.pow_add]; ring
    have h3 : 3 ^ 8 * m₀ < 4 * (3 ^ 7 * m₀) := by
      rw [← mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right (by decide : 3 ^ 8 < 4 * 3 ^ 7) hm_pos
    have hp : 0 < 2 ^ (G - 2 * 8) := Nat.pow_pos (by decide)
    have hmul := Nat.mul_lt_mul_of_pos_left h3 hp
    have hrhs : 2 ^ (G - 2 * 7) * (3 ^ 7 * m₀) = 2 ^ (G - 2 * 8) * (4 * (3 ^ 7 * m₀)) := by
      rw [hsplit]; ring
    rw [hrhs]
    exact Nat.add_lt_add_left hmul 1
  have hz7 : ((iterSyracuse 7 (1 + 2 ^ G * m₀) : ℕ) : ZMod (2 ^ L)) = 1 := by
    rw [h7]; exact zmod_one_add_two_pow_mul L (G - 2 * 7) _ (by omega)
  have hz8 : ((iterSyracuse 8 (1 + 2 ^ G * m₀) : ℕ) : ZMod (2 ^ L)) = 1 := by
    rw [h8]; exact zmod_one_add_two_pow_mul L (G - 2 * 8) _ (by omega)
  have hg7 : 2 ≤ G - 2 * 7 := by omega
  have hg8 : 2 ≤ G - 2 * 8 := by omega
  have hr7 : onesRuns (iterSyracuse 7 (1 + 2 ^ G * m₀)) = 10 := by
    rw [h7, add_comm, onesRuns_append_far_one _ _ hg7, hr7_m]
  have hr8 : onesRuns (iterSyracuse 8 (1 + 2 ^ G * m₀)) = 8 := by
    rw [h8, add_comm, onesRuns_append_far_one _ _ hg8, hr8_m]
  refine ⟨hn_gt, hn_odd, hlt_val, hz7.trans hz8.symm, ?_, hr7, hr8, hz7, hz8⟩
  rw [hr7, hr8]; decide

/-- **Barrier `B-45` (`conveyor_belt_no_monotone_runs_window_lyapunov`):**
No potential `Φ : ℕ → ZMod (2 ^ L) → ℝ` that is non-increasing in `onesRuns` (`r₂ ≤ r₁ → Φ r₁ w ≤ Φ r₂ w`,
i.e. monotone in `K - onesRuns`) can strictly decrease along every Syracuse trajectory above `M`,
even when conditioned jointly on `n mod 2^L` and restricted to `1`-step transitions with
`n_7 ≡ n_8 ≡ 1 (mod 2^L)`. -/
theorem conveyor_belt_no_monotone_runs_window_lyapunov (L M : ℕ)
    (Φ : ℕ → ZMod (2 ^ L) → ℝ)
    (hmono : ∀ r₁ r₂ w, r₂ ≤ r₁ → Φ r₁ w ≤ Φ r₂ w) :
    ∃ n : ℕ, M < n ∧ n % 2 = 1 ∧
      iterSyracuse 8 n < iterSyracuse 7 n ∧
      ((iterSyracuse 7 n : ℕ) : ZMod (2 ^ L)) = ((iterSyracuse 8 n : ℕ) : ZMod (2 ^ L)) ∧
      onesRuns (iterSyracuse 8 n) < onesRuns (iterSyracuse 7 n) ∧
      Φ (onesRuns (iterSyracuse 7 n)) ((iterSyracuse 7 n : ℕ) : ZMod (2 ^ L)) ≤
        Φ (onesRuns (iterSyracuse 8 n)) ((iterSyracuse 8 n : ℕ) : ZMod (2 ^ L)) := by
  have hr7_m : onesRuns (3 ^ 7 * 1073741823) = 9 := by
    rw [← fastOnesRuns_eq 45 (3 ^ 7 * 1073741823) (by decide)]; decide
  have hr8_m : onesRuns (3 ^ 8 * 1073741823) = 7 := by
    rw [← fastOnesRuns_eq 45 (3 ^ 8 * 1073741823) (by decide)]; decide
  obtain ⟨h1, h2, h3, h4, h5, hr7, hr8, hz7, hz8⟩ :=
    conveyor_orbit_abstract L M 1073741823 (by decide) (by decide) hr7_m hr8_m
  refine ⟨1 + 2 ^ (L + 19 + M) * 1073741823, h1, h2, h3, h4, h5, ?_⟩
  rw [hz7, hz8, hr7, hr8]
  exact hmono 10 8 1 (by decide)

/-! ### 4. Companion: fixed-window full run-coalescing produces spurious `K ≤ 3` cycles -/

/-- Full tail run-coalescing beyond segment index `L`: keeps the first `L` segments intact and
merges ALL adjacent same-bit segments (`fix+fix ⇝ var` included) beyond `L`. -/
def pushCoalesceAll (s : SymSeg) : List SymSeg → List SymSeg
  | [] => [s]
  | t :: rest => if s.bit == t.bit then .var s.bit :: rest else s :: t :: rest

def coalesceWindow (L : ℕ) (P : List SymSeg) : List SymSeg :=
  let T := stripMsbZeros P
  (T.take L) ++ (T.drop L).foldr pushCoalesceAll []

private def symSyrWindow_step (L : ℕ) (P : List SymSeg) : List (List SymSeg) :=
  ((symMul3Add false true P).map (fun R => coalesceWindow L (symOddPart R))).eraseDups

private theorem matches_append_take_drop : ∀ (A B : List SymSeg) {n : ℕ},
    Matches (A ++ B) n → ∀ B', (∀ m, Matches B m → Matches B' m) → Matches (A ++ B') n
  | [], _, _, h, _, hB => hB _ h
  | _ :: A', B, n, h, B', hB => by
    cases h with
    | fix b _ m hm => exact Matches.fix b _ m (matches_append_take_drop A' B hm B' hB)
    | var b k _ m hm => exact Matches.var b k _ m (matches_append_take_drop A' B hm B' hB)

private theorem matches_pushCoalesceAll {s : SymSeg} {P : List SymSeg} {n : ℕ}
    (h : Matches (s :: P) n) : Matches (pushCoalesceAll s P) n := by
  cases P with
  | nil => exact h
  | cons t rest =>
    simp only [pushCoalesceAll]
    by_cases hb : s.bit == t.bit
    · simp only [hb, ↓reduceIte]
      have hbeq : s.bit = t.bit := beq_iff_eq.mp hb
      cases h with
      | fix b1 _ m1 h1 =>
        cases h1 with
        | fix b2 _ m2 h2 =>
          have heq : b1 = b2 := by simpa [SymSeg.bit] using hbeq
          subst heq
          have hp : 2 * (2 * m2 + b1.toNat) + b1.toNat =
              2 ^ (1 + 1) * m2 + (if b1 then 2 ^ (1 + 1) - 1 else 0) := by
            cases b1 <;> (simp; ring)
          rw [hp]
          exact Matches.var b1 1 rest m2 h2
        | var b2 k2 _ m2 h2 =>
          have heq : b1 = b2 := by simpa [SymSeg.bit] using hbeq
          subst heq
          have hpow : 2 ^ ((k2 + 1) + 1) = 2 * 2 ^ (k2 + 1) := by rw [pow_succ]; ring
          have hp1 : 1 ≤ 2 ^ (k2 + 1) := Nat.one_le_two_pow
          have hp : 2 * (2 ^ (k2 + 1) * m2 + (if b1 then 2 ^ (k2 + 1) - 1 else 0)) + b1.toNat =
              2 ^ ((k2 + 1) + 1) * m2 + (if b1 then 2 ^ ((k2 + 1) + 1) - 1 else 0) := by
            cases b1
            · simp [hpow, mul_assoc]
            · simp only [↓reduceIte, Bool.toNat_true, hpow]
              have hmul : 2 * (2 ^ (k2 + 1) * m2) = 2 * 2 ^ (k2 + 1) * m2 := by ring
              omega
          rw [hp]
          exact Matches.var b1 (k2 + 1) rest m2 h2
      | var b1 k1 _ m1 h1 =>
        cases h1 with
        | fix b2 _ m2 h2 =>
          have heq : b1 = b2 := by simpa [SymSeg.bit] using hbeq
          subst heq
          have hpow : 2 ^ ((k1 + 1) + 1) = 2 * 2 ^ (k1 + 1) := by rw [pow_succ]; ring
          have hp1 : 1 ≤ 2 ^ (k1 + 1) := Nat.one_le_two_pow
          have hp : 2 ^ (k1 + 1) * (2 * m2 + b1.toNat) + (if b1 then 2 ^ (k1 + 1) - 1 else 0) =
              2 ^ ((k1 + 1) + 1) * m2 + (if b1 then 2 ^ ((k1 + 1) + 1) - 1 else 0) := by
            cases b1
            · simp [hpow]; ring
            · simp only [↓reduceIte, Bool.toNat_true, hpow]
              have hmul : 2 ^ (k1 + 1) * (2 * m2 + 1) = 2 * 2 ^ (k1 + 1) * m2 + 2 ^ (k1 + 1) := by ring
              omega
          rw [hp]
          exact Matches.var b1 (k1 + 1) rest m2 h2
        | var b2 k2 _ m2 h2 =>
          have heq : b1 = b2 := by simpa [SymSeg.bit] using hbeq
          subst heq
          have hpow : 2 ^ ((k1 + k2 + 1) + 1) = 2 ^ (k1 + 1) * 2 ^ (k2 + 1) := by
            rw [← pow_add]; congr 1; omega
          have hp1 : 1 ≤ 2 ^ (k1 + 1) := Nat.one_le_two_pow
          have hp2 : 1 ≤ 2 ^ (k2 + 1) := Nat.one_le_two_pow
          have hp12 : 1 ≤ 2 ^ (k1 + 1) * 2 ^ (k2 + 1) := Nat.mul_pos hp1 hp2
          have hp : 2 ^ (k1 + 1) * (2 ^ (k2 + 1) * m2 + (if b1 then 2 ^ (k2 + 1) - 1 else 0)) +
                (if b1 then 2 ^ (k1 + 1) - 1 else 0) =
              2 ^ ((k1 + k2 + 1) + 1) * m2 + (if b1 then 2 ^ ((k1 + k2 + 1) + 1) - 1 else 0) := by
            cases b1
            · simp [hpow, mul_assoc]
            · simp only [↓reduceIte]
              rw [hpow, mul_add]
              have hsub : 2 ^ (k1 + 1) * (2 ^ (k2 + 1) - 1) + (2 ^ (k1 + 1) - 1) =
                  2 ^ (k1 + 1) * 2 ^ (k2 + 1) - 1 := by
                zify [hp1, hp2, hp12]; ring
              have hassoc : 2 ^ (k1 + 1) * (2 ^ (k2 + 1) * m2) =
                  2 ^ (k1 + 1) * 2 ^ (k2 + 1) * m2 := by ring
              rw [hassoc, add_assoc, hsub]
          rw [hp]
          exact Matches.var b1 (k1 + k2 + 1) rest m2 h2
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]; exact h

private theorem matches_foldr_pushCoalesceAll : ∀ (B : List SymSeg) {m : ℕ},
    Matches B m → Matches (B.foldr pushCoalesceAll []) m
  | [], _, h => h
  | s :: rest, _, h => by
    cases h with
    | fix b _ m hm =>
      exact matches_pushCoalesceAll (Matches.fix b _ m (matches_foldr_pushCoalesceAll rest hm))
    | var b k _ m hm =>
      exact matches_pushCoalesceAll (Matches.var b k _ m (matches_foldr_pushCoalesceAll rest hm))

/-- Soundness of `coalesceWindow L`: every concrete match survives fixed-window run-coalescing. -/
theorem matches_coalesceWindow (L : ℕ) {P : List SymSeg} {n : ℕ} (h : Matches P n) :
    Matches (coalesceWindow L P) n := by
  unfold coalesceWindow
  have ht := matches_stripMsbZeros h
  rw [← List.take_append_drop L (stripMsbZeros P)] at ht
  exact matches_append_take_drop _ _ ht _ (fun m hm => matches_foldr_pushCoalesceAll _ hm)

/-- **Re-Plan Trigger #1 formalization (`coalesceWindow_spurious_loop_L_le_four`):**
for `L ∈ [0, 2, 4]`, fixed-window `fix+fix ⇝ var` coalescing creates an explicit `3`-step symbolic
cycle from `P = [.var true, .fix false, .fix true]` inside `symOnesRuns = 2 ≤ 3` (even though all
concrete `Matches P n` exit `onesRuns ≤ 3` in `≤ 22` Syracuse steps). -/
theorem coalesceWindow_spurious_loop_L_le_four :
    let P := [.var true, .fix false, .fix true]
    symOnesRuns P = 2 ∧
    (∀ L ∈ ([0, 2, 4] : List ℕ),
      ∃ Q₁ ∈ symSyrWindow_step L P, ∃ Q₂ ∈ symSyrWindow_step L Q₁,
        P ∈ symSyrWindow_step L Q₂ ∧ symOnesRuns Q₁ ≤ 3 ∧ symOnesRuns Q₂ ≤ 3) := by
  decide

/-! ### 5. Explicit `> 2^27` conveyor-belt non-vacuity witness -/

example :
    let n := 1 + 2 ^ 30 * (2 ^ 30 - 1)
    2 ^ 27 < n ∧ n % 2 = 1 ∧
    iterSyracuse 8 n < iterSyracuse 7 n ∧
    iterSyracuse 7 n % 2 ^ 10 = 1 ∧ iterSyracuse 8 n % 2 ^ 10 = 1 ∧
    onesRuns (iterSyracuse 7 n) = 10 ∧ onesRuns (iterSyracuse 8 n) = 8 := by
  dsimp only
  have h7 : iterSyracuse 7 (1 + 2 ^ 30 * (2 ^ 30 - 1)) = 1 + 2 ^ 16 * (3 ^ 7 * (2 ^ 30 - 1)) :=
    iterSyracuse_one_add_two_pow 7 30 (2 ^ 30 - 1) (by decide) (by decide)
  have h8 : iterSyracuse 8 (1 + 2 ^ 30 * (2 ^ 30 - 1)) = 1 + 2 ^ 14 * (3 ^ 8 * (2 ^ 30 - 1)) :=
    iterSyracuse_one_add_two_pow 8 30 (2 ^ 30 - 1) (by decide) (by decide)
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h8, h7]; decide
  · rw [h7]; decide
  · rw [h8]; decide
  · rw [h7]; exact onesRuns_conveyor_step7 16 (by decide)
  · rw [h8]; exact onesRuns_conveyor_step8 14 (by decide)

end CollatzSynthesis.SymbolicConveyorBeltBarrier

#print axioms CollatzSynthesis.SymbolicConveyorBeltBarrier.conveyor_belt_no_monotone_runs_window_lyapunov
#print axioms CollatzSynthesis.SymbolicConveyorBeltBarrier.coalesceWindow_spurious_loop_L_le_four