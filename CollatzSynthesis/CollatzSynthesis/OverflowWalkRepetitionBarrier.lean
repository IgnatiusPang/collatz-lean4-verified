/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzLean.OverflowCarryTransducer
import CollatzSynthesis.OverflowBoundedValuationBarrier
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

/-!
# Barrier `B-43` (Wall 3 / Track 4): Consecutive Walk Caps vs. Multi-Walk Envelope Evasion

Resolves the open escape listed in `B-34` (`OverflowBoundedValuationBarrier.lean`):

1. **Side A (`overflow_consec_rising_repetition_cap`, positive):** Along `r` consecutive rising
   overflow steps satisfying `3^t * x_i ≤ 2^(W + e) * x_{i+1}`, any excursion envelope
   `x_r ≤ R * x_0` bounds the consecutive repetition count `r` via
   `(3^t)^r ≤ R * (2^(W + e))^r`.
   Wait-free concrete instance: at `(W = 16, r₀ = 27, t = 12, q = 233, e = 3)`, every upper
   block `u : ℕ` satisfies `3^12 * n ≤ 2^19 * syr^[12](n)`, so inside `R = 16` at most
   `r ≤ 204` consecutive repetitions are possible (`(3^12)^205 > 16 * (2^19)^205`).

2. **Side B (`overflow_multi_walk_realizable`, Barrier `B-43`):** Bounding consecutive
   repetitions of a **single** closed walk does not close the `(residue mod 2^W, valuation e)`
   graph against **multi-walk alternating compositions**. For **every** window `W ≥ 1`,
   **every** finite list `ws : List (OverflowWalkEdge W)` of valid overflow transitions,
   **every** odd target residue `r_end < 2^W`, and **every** lower bound `U : ℕ`, there exists
   `n ≥ U` realizing the **entire** multi-walk with exact residues `ed.r0 (mod 2^W)` and exact
   hand-off valuations `ed.e`.

   Explicit witness above `2^28` (`alternating_two_walk_envelope_evasion_above_2_28`):
   alternating the `(W = 16, r₀ = 27, t = 12)` rising edge (`e = 3`, `3^12 / 2^19 ≈ 1.014`) and
   falling edge (`e = 4`, `3^12 / 2^20 ≈ 0.507`) realizes a closed residue self-loop `27 → 27 → 27
   (mod 2^16)` above `2^28` whose consecutive single-walk repetition is `1` and whose orbit values
   remain strictly inside envelope ratio `R = 2` (`n₂ < n₀ < n₁ < 2 * n₂`).
-/

namespace CollatzSynthesis

open CollatzLean

private theorem val2_two_pow_mul_odd_b43 (v t : ℕ) (ht : t % 2 = 1) :
    val2 (2 ^ v * t) = v := by
  induction v with
  | zero =>
    rw [Nat.pow_zero, Nat.one_mul, val2]
    have hne : t % 2 ≠ 0 := by omega
    simp [hne]
  | succ v ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ v) 2, Nat.mul_assoc]
    have hpos : 0 < 2 * (2 ^ v * t) :=
      Nat.mul_pos (by decide) (Nat.mul_pos (Nat.pos_of_ne_zero (by positivity)) (by omega))
    have hev : (2 * (2 ^ v * t)) % 2 = 0 := by omega
    have hdiv : (2 * (2 ^ v * t)) / 2 = 2 ^ v * t := by omega
    rw [val2]
    simp only [hpos, hev, and_self, ↓reduceDIte, hdiv]
    rw [ih]

private theorem exists_mul_mod_eq_one_b43 (n k : ℕ) (h : Nat.Coprime n k) (hk : 1 < k) :
    ∃ m, n * m % k = 1 := by
  have h2 : ((n : ZMod k) * (n : ZMod k)⁻¹) = 1 := ZMod.coe_mul_inv_eq_one n h
  refine ⟨((n : ZMod k)⁻¹).val, ?_⟩
  have : NeZero k := ⟨by omega⟩
  have h3 : ((n * ((n : ZMod k)⁻¹).val : ℕ) : ZMod k) = ((1 : ℕ) : ZMod k) := by
    push_cast; rw [ZMod.natCast_zmod_val]; exact h2
  have h4 := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h3
  rw [h4, Nat.mod_eq_of_lt hk]

/-!
## 1. Side A: Positive Consecutive-Repetition Cap Inside an Excursion Envelope
-/

/-- Iterated multiplicative drift along `r` steps: if `p * x (i + 1) ≥ q_num * x i` for all
`i < r`, then `q_num ^ r * x 0 ≤ p ^ r * x r`. -/
theorem rising_step_iter_pow_le (p q_num r : ℕ) (x : ℕ → ℕ)
    (hstep : ∀ i < r, q_num * x i ≤ p * x (i + 1)) :
    q_num ^ r * x 0 ≤ p ^ r * x r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h_prev : q_num ^ r * x 0 ≤ p ^ r * x r := ih (fun i hi => hstep i (by omega))
    have h_last : q_num * x r ≤ p * x (r + 1) := hstep r (Nat.lt_succ_self r)
    calc q_num ^ (r + 1) * x 0
        = q_num * (q_num ^ r * x 0) := by rw [pow_succ]; ring
      _ ≤ q_num * (p ^ r * x r) := Nat.mul_le_mul_left q_num h_prev
      _ = p ^ r * (q_num * x r) := by ring
      _ ≤ p ^ r * (p * x (r + 1)) := Nat.mul_le_mul_left (p ^ r) h_last
      _ = p ^ (r + 1) * x (r + 1) := by rw [pow_succ]; ring

/-- **Side A (`overflow_consec_rising_repetition_cap`):** Inside an excursion envelope `x r ≤ R * x 0`
(`x 0 ≥ 1`), `r` consecutive rising overflow transitions satisfying `3^t * x i ≤ 2^(W + e) * x (i + 1)`
must obey `(3 ^ t) ^ r ≤ R * (2 ^ (W + e)) ^ r`. -/
theorem overflow_consec_rising_repetition_cap {W t e R r : ℕ} {x : ℕ → ℕ}
    (hx0 : 1 ≤ x 0)
    (hstep : ∀ i < r, 3 ^ t * x i ≤ 2 ^ (W + e) * x (i + 1))
    (henv : x r ≤ R * x 0) :
    (3 ^ t) ^ r ≤ R * (2 ^ (W + e)) ^ r := by
  have h_iter := rising_step_iter_pow_le (2 ^ (W + e)) (3 ^ t) r x hstep
  have h_ub : (2 ^ (W + e)) ^ r * x r ≤ (R * (2 ^ (W + e)) ^ r) * x 0 := by
    calc (2 ^ (W + e)) ^ r * x r
        ≤ (2 ^ (W + e)) ^ r * (R * x 0) := Nat.mul_le_mul_left _ henv
      _ = (R * (2 ^ (W + e)) ^ r) * x 0 := by ring
  exact Nat.le_of_mul_le_mul_right (le_trans h_iter h_ub) hx0

private theorem syr_single_step_of_eq {x v y : ℕ}
    (heq : 3 * x + 1 = 2 ^ v * y) (hodd : y % 2 = 1) :
    syracuseStep x = y ∧ syracuseVal x = v := by
  constructor
  · unfold syracuseStep; rw [heq, oddPart_two_pow_mul_odd_62 v y hodd]
  · unfold syracuseVal; rw [heq, val2_two_pow_mul_odd_b43 v y hodd]

private def syrTraceRevLast (x₀ : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => x₀
  | (_, y) :: _ => y

private def syrTraceRevCheck (x₀ : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (v, y) :: rest =>
      decide (3 * syrTraceRevLast x₀ rest + 1 = 2 ^ v * y ∧ y % 2 = 1) &&
        syrTraceRevCheck x₀ rest

private theorem syrTraceRevCheck_sound (x₀ : ℕ) :
    ∀ L : List (ℕ × ℕ), syrTraceRevCheck x₀ L = true →
      iterSyracuse L.length x₀ = syrTraceRevLast x₀ L ∧
      sumSyracuseVal L.length x₀ = (L.map Prod.fst).sum
  | [], _ => by simp [syrTraceRevLast, iterSyracuse, sumSyracuseVal, sumBelow]
  | (v, y) :: rest, hchk => by
    simp only [syrTraceRevCheck, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨heq, hodd⟩, hrest⟩ := hchk
    obtain ⟨ih_it, ih_sum⟩ := syrTraceRevCheck_sound x₀ rest hrest
    obtain ⟨hst, hv⟩ := syr_single_step_of_eq heq hodd
    have h_it_succ : iterSyracuse (rest.length + 1) x₀ =
        syracuseStep (iterSyracuse rest.length x₀) := by
      rw [iterSyracuse_add rest.length 1 x₀]; rfl
    rw [List.length_cons, h_it_succ, sumSyracuseVal_succ, ih_it, ih_sum, hst, hv]
    simp [syrTraceRevLast, add_comm]

private def trace27_11 : List (ℕ × ℕ) :=
  [(1, 155), (2, 103), (1, 137), (2, 91), (2, 121), (1, 161),
   (1, 107), (1, 71), (1, 47), (2, 31), (1, 41)]

private lemma w16_r27_overflow_facts :
    sumSyracuseVal (12 - 1) 27 = 15 ∧
    sumSyracuseVal 12 27 = 16 ∧
    2 ^ (sumSyracuseVal 12 27 - 16) * syracuseStep (iterSyracuse (12 - 1) 27) = 233 := by
  have h11 : iterSyracuse 11 27 = 155 ∧ sumSyracuseVal 11 27 = 15 := by
    have hchk : syrTraceRevCheck 27 trace27_11 = true := by decide
    simpa [trace27_11, syrTraceRevLast] using syrTraceRevCheck_sound 27 trace27_11 hchk
  have hst12 : syracuseStep (iterSyracuse 11 27) = 233 ∧ syracuseVal (iterSyracuse 11 27) = 1 := by
    rw [h11.1]
    exact syr_single_step_of_eq (by decide : 3 * 155 + 1 = 2 ^ 1 * 233) (by decide)
  have hsum12 : sumSyracuseVal 12 27 = 16 := by
    rw [show (12 : ℕ) = 11 + 1 by rfl, sumSyracuseVal_succ, h11.2, hst12.2]
  refine ⟨by simpa using h11.2, hsum12, ?_⟩
  rw [hsum12, Nat.sub_self, Nat.pow_zero, Nat.one_mul]
  simpa using hst12.1

/-- Concrete Side A verification at `W = 16, r₀ = 27, t = 12, e = 3`:
for EVERY upper block `u : ℕ`, if `n = 2^16 * u + 27` has hand-off valuation
`val2 (3^12 * u + 233) = 3`, then `3^12 * n ≤ 2^19 * iterSyracuse 12 n`. -/
theorem overflow_step_27_w16_rising_bound (u : ℕ)
    (he : val2 (3 ^ 12 * u + 233) = 3) :
    3 ^ 12 * (2 ^ 16 * u + 27) ≤ 2 ^ (16 + 3) * iterSyracuse 12 (2 ^ 16 * u + 27) := by
  have ht : 1 ≤ (12 : ℕ) := by decide
  obtain ⟨h11, h12, hq⟩ := w16_r27_overflow_facts
  have hprev : sumSyracuseVal (12 - 1) 27 < 16 := by omega
  have hover : 16 ≤ sumSyracuseVal 12 27 := by omega
  have htr := overflow_carry_transfer 16 12 27 u ht hprev hover
  rw [hq] at htr
  have hfact := two_pow_val2_mul_oddPart (3 ^ 12 * u + 233) (by omega)
  rw [he, ← htr] at hfact
  have hmul : 2 ^ (16 + 3) * iterSyracuse 12 (2 ^ 16 * u + 27) = 2 ^ 16 * (3 ^ 12 * u + 233) := by
    rw [pow_add, mul_assoc, hfact]
  rw [hmul]
  omega

set_option exponentiation.threshold 5000 in
/-- Non-vacuity of the Side A cap: for `W = 16, t = 12, e = 3, R = 16`, `r = 204` is the exact
maximum repetition count (`(3^12)^204 ≤ 16 * (2^19)^204 < (3^12)^205`). -/
example : (3 ^ 12) ^ 204 ≤ 16 * (2 ^ (16 + 3)) ^ 204 ∧
    16 * (2 ^ (16 + 3)) ^ 205 < (3 ^ 12) ^ 205 := by
  norm_num

/-!
## 2. Side B (`B-43`): Universal Multi-Walk Realizability & Alternating `R = 2` Evasion
-/

/-- A valid `W`-window first-overflow edge `(r0, t, e)`: odd residue `r0 < 2^W` whose first
overflow occurs at Syracuse step `t ≥ 1`, paired with prescribed hand-off valuation `e`. -/
structure OverflowWalkEdge (W : ℕ) where
  r0 : ℕ
  t : ℕ
  e : ℕ
  hr0_odd : r0 % 2 = 1
  hr0_lt : r0 < 2 ^ W
  ht : 1 ≤ t
  hprev : sumSyracuseVal (t - 1) r0 < W
  hover : W ≤ sumSyracuseVal t r0

/-- Upper-block hand-off offset `q = 2^(sumSyracuseVal t r0 - W) * syracuseStep (iterSyracuse (t - 1) r0)`
at the first overflow step of `ed`. -/
def OverflowWalkEdge.handoffQ {W : ℕ} (ed : OverflowWalkEdge W) : ℕ :=
  2 ^ (sumSyracuseVal ed.t ed.r0 - W) * syracuseStep (iterSyracuse (ed.t - 1) ed.r0)

/-- Inductive multi-walk execution predicate on `iterSyracuse`: starting from `n`, the orbit
executes every edge `ed` in `ws` with exact window residue `ed.r0 (mod 2^W)` and exact
hand-off valuation `ed.e`, landing in `r_end (mod 2^W)`. -/
def ExecutesOverflowWalk (W : ℕ) : List (OverflowWalkEdge W) → ℕ → ℕ → Prop
  | [], r_end, n => n % 2 ^ W = r_end
  | ed :: rest, r_end, n =>
      n % 2 ^ W = ed.r0 ∧
      val2 (3 ^ ed.t * (n / 2 ^ W) + ed.handoffQ) = ed.e ∧
      ExecutesOverflowWalk W rest r_end (iterSyracuse ed.t n)

/-- Arithmetic-progression invariant: for every `W ≥ 1`, every list `ws` of valid overflow edges,
and every odd `r_end < 2^W`, there exist `M ≥ W` and odd `B` such that every `2^M * z + B`
executes the entire multi-walk `ws` and ends in `r_end (mod 2^W)`. -/
theorem overflow_multi_walk_ap (W : ℕ) (hW : 1 ≤ W) :
    ∀ (ws : List (OverflowWalkEdge W)) (r_end : ℕ),
      r_end % 2 = 1 → r_end < 2 ^ W →
      ∃ M B : ℕ, W ≤ M ∧ B % 2 = 1 ∧
        ∀ z : ℕ, ExecutesOverflowWalk W ws r_end (2 ^ M * z + B)
  | [], r_end, hr_odd, hr_lt => by
    refine ⟨W, r_end, le_rfl, hr_odd, fun z => ?_⟩
    simp only [ExecutesOverflowWalk]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
  | ed :: rest, r_end, hr_odd, hr_lt => by
    obtain ⟨M', B', hWM', hB'_odd, h_ih⟩ := overflow_multi_walk_ap W hW rest r_end hr_odd hr_lt
    set q := ed.handoffQ
    set P := 2 ^ ed.e * 2 ^ M'
    have h2W_ge2 : 2 ≤ 2 ^ W := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ W := Nat.pow_le_pow_right (by decide) hW
    have h2M'_ge2 : 2 ≤ 2 ^ M' := le_trans h2W_ge2 (Nat.pow_le_pow_right (by decide) hWM')
    have hP1 : 1 < P := by
      have h1 : 1 ≤ 2 ^ ed.e := Nat.one_le_two_pow
      dsimp [P]; nlinarith
    have hcop : Nat.Coprime (3 ^ ed.t) P := by
      dsimp [P]; rw [← pow_add]
      exact Nat.Coprime.pow _ _ (by decide)
    obtain ⟨inv, hinv⟩ := exists_mul_mod_eq_one_b43 _ _ hcop hP1
    obtain ⟨k, hk⟩ : ∃ k, 3 ^ ed.t * inv = P * k + 1 :=
      ⟨3 ^ ed.t * inv / P, by have := Nat.div_add_mod (3 ^ ed.t * inv) P; omega⟩
    set a := 2 ^ ed.e * B' + (P - 1) * q
    have haq : a + q = 2 ^ ed.e * B' + P * q := by
      have hsub : (P - 1) * q + q = P * q := by
        have : P - 1 + 1 = P := by omega
        calc (P - 1) * q + q = (P - 1 + 1) * q := by ring
          _ = P * q := by rw [this]
      dsimp [a]; omega
    set M := W + (ed.e + M')
    set B := 2 ^ W * (inv * a) + ed.r0
    have h2W_ev : 2 ^ W % 2 = 0 := by
      obtain ⟨w, hw⟩ : ∃ w, W = w + 1 := ⟨W - 1, by omega⟩
      rw [hw, pow_succ]; omega
    have hB_odd : B % 2 = 1 := by
      dsimp [B]
      rw [Nat.add_mod, Nat.mul_mod, h2W_ev, Nat.zero_mul, Nat.zero_mod, zero_add, Nat.mod_mod]
      exact ed.hr0_odd
    refine ⟨M, B, by omega, hB_odd, fun z => ?_⟩
    set u := inv * a + P * z
    have hn_eq : 2 ^ M * z + B = 2 ^ W * u + ed.r0 := by
      have h2M : 2 ^ M = 2 ^ W * P := by dsimp [M, P]; rw [pow_add, pow_add]
      dsimp [B, u]; rw [h2M]; ring
    set z' := k * a + q + 3 ^ ed.t * z
    have hx_alg : 3 ^ ed.t * u + q = 2 ^ ed.e * (2 ^ M' * z' + B') := by
      calc 3 ^ ed.t * (inv * a + P * z) + q
          = (3 ^ ed.t * inv) * a + P * (3 ^ ed.t * z) + q := by ring
        _ = (P * k + 1) * a + P * (3 ^ ed.t * z) + q := by rw [hk]
        _ = P * (k * a) + (a + q) + P * (3 ^ ed.t * z) := by ring
        _ = P * (k * a) + (2 ^ ed.e * B' + P * q) + P * (3 ^ ed.t * z) := by rw [haq]
        _ = 2 ^ ed.e * (2 ^ M' * (k * a + q + 3 ^ ed.t * z) + B') := by dsimp [P]; ring
    have h2M'_ev : 2 ^ M' % 2 = 0 := by
      obtain ⟨m', hm'⟩ : ∃ m', M' = m' + 1 := ⟨M' - 1, by omega⟩
      rw [hm', pow_succ]; omega
    have h_next_odd : (2 ^ M' * z' + B') % 2 = 1 := by
      rw [Nat.add_mod, Nat.mul_mod, h2M'_ev, Nat.zero_mul, Nat.zero_mod, zero_add, Nat.mod_mod]
      exact hB'_odd
    simp only [ExecutesOverflowWalk]
    rw [hn_eq]
    have h2W_pos : 0 < 2 ^ W := Nat.pow_pos (by decide)
    refine ⟨?_, ?_, ?_⟩
    · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ed.hr0_lt]
    · rw [Nat.mul_add_div h2W_pos, Nat.div_eq_of_lt ed.hr0_lt, add_zero]
      dsimp [q] at hx_alg
      rw [hx_alg]
      exact val2_two_pow_mul_odd_b43 ed.e _ h_next_odd
    · have htr := overflow_carry_transfer W ed.t ed.r0 u ed.ht ed.hprev ed.hover
      change iterSyracuse ed.t (2 ^ W * u + ed.r0) =
          oddPart (3 ^ ed.t * u + ed.handoffQ) at htr
      rw [htr, show ed.handoffQ = q from rfl, hx_alg, oddPart_two_pow_mul_odd_62 ed.e _ h_next_odd]
      exact h_ih z'

/-- **Barrier `B-43` (`overflow_multi_walk_realizable`):**
For EVERY window `W ≥ 1`, EVERY finite list `ws : List (OverflowWalkEdge W)` of overflow steps,
EVERY odd target residue `r_end < 2^W`, and EVERY threshold `U : ℕ`, there exists `n ≥ U` realizing
the entire multi-walk `ws` and landing in `r_end (mod 2^W)`. Thus bounding single-walk
consecutive repetitions cannot prune multi-walk closed cycles on the `(residue mod 2^W, e)`
overflow graph. -/
theorem overflow_multi_walk_realizable (W : ℕ) (hW : 1 ≤ W)
    (ws : List (OverflowWalkEdge W)) (r_end : ℕ)
    (hr_odd : r_end % 2 = 1) (hr_lt : r_end < 2 ^ W) (U : ℕ) :
    ∃ n : ℕ, U ≤ n ∧ ExecutesOverflowWalk W ws r_end n := by
  obtain ⟨M, B, hWM, _, hall⟩ := overflow_multi_walk_ap W hW ws r_end hr_odd hr_lt
  have h2M_pos : 1 ≤ 2 ^ M := Nat.one_le_two_pow
  refine ⟨2 ^ M * U + B, ?_, hall U⟩
  have h1 : U ≤ 2 ^ M * U := Nat.le_mul_of_pos_left U h2M_pos
  omega

/-- Rising overflow edge at `W = 16, r₀ = 27, t = 12, e = 3` (`3^12 = 531,441 > 524,288 = 2^19`). -/
def edgeRise27 : OverflowWalkEdge 16 where
  r0 := 27
  t := 12
  e := 3
  hr0_odd := by decide
  hr0_lt := by decide
  ht := by decide
  hprev := by have := w16_r27_overflow_facts.1; omega
  hover := by have := w16_r27_overflow_facts.2.1; omega

/-- Falling overflow edge at `W = 16, r₀ = 27, t = 12, e = 4` (`3^12 = 531,441 < 1,048,576 = 2^20`). -/
def edgeFall27 : OverflowWalkEdge 16 where
  r0 := 27
  t := 12
  e := 4
  hr0_odd := by decide
  hr0_lt := by decide
  ht := by decide
  hprev := by have := w16_r27_overflow_facts.1; omega
  hover := by have := w16_r27_overflow_facts.2.1; omega

private lemma w16_r27_hprev : sumSyracuseVal (12 - 1) 27 < 16 := by
  have h1 := w16_r27_overflow_facts.1
  omega

private lemma w16_r27_hover : 16 ≤ sumSyracuseVal 12 27 := by
  have h2 := w16_r27_overflow_facts.2.1
  omega

private lemma w16_r27_alt_bounds {u₀ u₁ n₂ : ℕ} (_hu₀ : 4096 ≤ u₀)
    (hf1 : 8 * (65536 * u₁ + 27) = 531441 * u₀ + 233)
    (hf2 : 16 * n₂ = 531441 * u₁ + 233) :
    n₂ < 65536 * u₀ + 27 ∧
    65536 * u₀ + 27 < 65536 * u₁ + 27 ∧
    65536 * u₁ + 27 < 2 * n₂ := by
  have h1 : 524288 * u₁ + 216 = 531441 * u₀ + 233 := by linarith
  have hlt1 : 65536 * u₀ + 27 < 65536 * u₁ + 27 := by nlinarith
  have hlt2 : 65536 * u₁ + 27 < 2 * n₂ := by linarith
  have hcomb : 8388608 * n₂ = 282429536481 * u₀ + 131193601 := by linarith
  have hlt0 : n₂ < 65536 * u₀ + 27 := by linarith
  exact ⟨hlt0, hlt1, hlt2⟩

/-- **Explicit `> 2^28` 2-Walk Alternating Envelope-`2` Evasion Witness (Anti-False-Positive):**
Alternating `[edgeRise27, edgeFall27]` executes a closed `27 → 27 → 27 (mod 2^16)` walk above
`2^28` whose consecutive repetition per edge is `1` while all iterates stay strictly inside
excursion envelope `R = 2` (`n₂ < n₀ < n₁ < 2 * n₂`). -/
theorem alternating_two_walk_envelope_evasion_above_2_28 :
    ∃ n₀ : ℕ, 2 ^ 28 < n₀ ∧
      let n₁ := iterSyracuse 12 n₀
      let n₂ := iterSyracuse 12 n₁
      n₀ % 2 ^ 16 = 27 ∧ n₁ % 2 ^ 16 = 27 ∧ n₂ % 2 ^ 16 = 27 ∧
      val2 (3 ^ 12 * (n₀ / 2 ^ 16) + 233) = 3 ∧
      val2 (3 ^ 12 * (n₁ / 2 ^ 16) + 233) = 4 ∧
      n₂ < n₀ ∧ n₀ < n₁ ∧ n₁ < 2 * n₂ := by
  obtain ⟨n₀, hn₀_ge, hexec⟩ := overflow_multi_walk_realizable 16 (by decide)
    [edgeRise27, edgeFall27] 27 (by decide) (by decide) (2 ^ 28 + 1)
  simp only [ExecutesOverflowWalk, edgeRise27, edgeFall27, OverflowWalkEdge.handoffQ] at hexec
  have hq := w16_r27_overflow_facts.2.2
  rw [hq] at hexec
  obtain ⟨hr0, hv0, hr1, hv1, hr2⟩ := hexec
  obtain ⟨n₁, hn1_eq⟩ : ∃ n₁, n₁ = iterSyracuse 12 n₀ := ⟨_, rfl⟩
  obtain ⟨n₂, hn2_eq⟩ : ∃ n₂, n₂ = iterSyracuse 12 n₁ := ⟨_, rfl⟩
  rw [← hn1_eq] at hv1 hr1
  rw [← hn1_eq, ← hn2_eq] at hr2
  have hprev : sumSyracuseVal (12 - 1) 27 < 16 := w16_r27_hprev
  have hover : 16 ≤ sumSyracuseVal 12 27 := w16_r27_hover
  have h_n0_eq : 2 ^ 16 * (n₀ / 2 ^ 16) + 27 = n₀ := by
    rw [← hr0]; exact Nat.div_add_mod n₀ (2 ^ 16)
  have h_n1_eq : 2 ^ 16 * (n₁ / 2 ^ 16) + 27 = n₁ := by
    rw [← hr1]; exact Nat.div_add_mod n₁ (2 ^ 16)
  have hstep1 : n₁ = oddPart (3 ^ 12 * (n₀ / 2 ^ 16) + 233) := by
    have htr := overflow_carry_transfer 16 12 27 (n₀ / 2 ^ 16) (by decide) hprev hover
    rw [hq, h_n0_eq, ← hn1_eq] at htr
    exact htr
  have hstep2 : n₂ = oddPart (3 ^ 12 * (n₁ / 2 ^ 16) + 233) := by
    have htr := overflow_carry_transfer 16 12 27 (n₁ / 2 ^ 16) (by decide) hprev hover
    rw [hq, h_n1_eq, ← hn2_eq] at htr
    exact htr
  have hf1_pow : 2 ^ 3 * n₁ = 3 ^ 12 * (n₀ / 2 ^ 16) + 233 := by
    have h := two_pow_val2_mul_oddPart (3 ^ 12 * (n₀ / 2 ^ 16) + 233)
      (Nat.add_pos_right _ (by decide : 0 < 233))
    rw [hv0, ← hstep1] at h
    exact h
  have hf2_pow : 2 ^ 4 * n₂ = 3 ^ 12 * (n₁ / 2 ^ 16) + 233 := by
    have h := two_pow_val2_mul_oddPart (3 ^ 12 * (n₁ / 2 ^ 16) + 233)
      (Nat.add_pos_right _ (by decide : 0 < 233))
    rw [hv1, ← hstep2] at h
    exact h
  have h65 : (2 ^ 16 : ℕ) = 65536 := by norm_num
  have h_n0_65 : n₀ = 65536 * (n₀ / 65536) + 27 := by rw [← h65]; exact h_n0_eq.symm
  have h_n1_65 : n₁ = 65536 * (n₁ / 65536) + 27 := by rw [← h65]; exact h_n1_eq.symm
  have hf1 : 8 * (65536 * (n₁ / 65536) + 27) = 531441 * (n₀ / 65536) + 233 := by
    rw [← h_n1_65]
    simpa only [show (2 ^ 3 : ℕ) = 8 by decide, show (3 ^ 12 : ℕ) = 531441 by decide, h65]
      using hf1_pow
  have hf2 : 16 * n₂ = 531441 * (n₁ / 65536) + 233 := by
    simpa only [show (2 ^ 4 : ℕ) = 16 by decide, show (3 ^ 12 : ℕ) = 531441 by decide, h65]
      using hf2_pow
  have hu₀ : 4096 ≤ n₀ / 65536 := by
    have hdiv := Nat.div_le_div_right (c := 2 ^ 16) hn₀_ge
    have hc : (2 ^ 28 + 1) / 2 ^ 16 = 4096 := by norm_num
    rw [hc, h65] at hdiv
    exact hdiv
  obtain ⟨h_lt3, h_lt1, h_lt2⟩ := w16_r27_alt_bounds hu₀ hf1 hf2
  rw [← h_n0_65] at h_lt3 h_lt1
  rw [← h_n1_65] at h_lt1 h_lt2
  refine ⟨n₀, Nat.lt_of_succ_le hn₀_ge, hr0, ?_, ?_, hv0, ?_, ?_, ?_, ?_⟩
  · simpa [← hn1_eq] using hr1
  · simpa [← hn1_eq, ← hn2_eq] using hr2
  · simpa [← hn1_eq] using hv1
  · simpa [← hn1_eq, ← hn2_eq] using h_lt3
  · simpa [← hn1_eq] using h_lt1
  · simpa [← hn1_eq, ← hn2_eq] using h_lt2

end CollatzSynthesis
