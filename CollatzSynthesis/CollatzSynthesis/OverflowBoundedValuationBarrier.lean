import CollatzLean.OverflowCarryTransducer
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

/-!
# Phase 66 (D2): Barrier `B-34` — bounded valuation leaves the window residue free

`B-31` showed that residue-only pruning on the overflow hand-off fails, but the realising upper
blocks were astronomically large. The size-aware repair is: inside a cycle every element lies
within a bounded ratio of the minimum, so the hand-off valuation
`e = val2 (3 ^ t * u + q)` is confined to a short interval (lab: at most `2k + 1` values for
envelope ratio `2 ^ k`), and by the lock `overflow_output_mod_three_pow_lock` the output class
mod `3 ^ t` is confined to as many classes.

This file proves that the repair does not prune residue walks: for **every** prescribed
valuation `e` (in particular every `e` inside the envelope interval) and **every** odd target
residue `r1 < 2 ^ W`, there are arbitrarily large upper blocks `u` whose hand-off has valuation
exactly `e` and lands in the class `r1 (mod 2 ^ W)`.

So the transfer graph on `(residue mod 2 ^ W, valuation e)` is complete, with or without the size
bound. Closing a walk exactly reproduces the cycle equation `n = C / (2 ^ S - 3 ^ T)`; the lab
(`simulations/discovery/overflow_size_bridge_lab.py`) exhibits closed walks realised by integers
above `2 ^ 28` that shadow rational ghost cycles to more than 150 low bits.

**Live escape:** the envelope bounds how many times one closed walk can repeat; that is the
cycle equation's archimedean content and is what the cascade (`ExcursionEnvelopeLaws`) exploits.
Any gain must come from there, not from the residue/valuation automaton.
-/

namespace CollatzSynthesis

open CollatzLean

private theorem val2_two_pow_mul_odd_b34 (v t : ℕ) (ht : t % 2 = 1) :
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

private theorem exists_mul_mod_eq_one_b34 (n k : ℕ) (h : Nat.Coprime n k) (hk : 1 < k) :
    ∃ m, n * m % k = 1 := by
  have h2 : ((n : ZMod k) * (n : ZMod k)⁻¹) = 1 := ZMod.coe_mul_inv_eq_one n h
  refine ⟨((n : ZMod k)⁻¹).val, ?_⟩
  have : NeZero k := ⟨by omega⟩
  have h3 : ((n * ((n : ZMod k)⁻¹).val : ℕ) : ZMod k) = ((1 : ℕ) : ZMod k) := by
    push_cast; rw [ZMod.natCast_zmod_val]; exact h2
  have h4 := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h3
  rw [h4, Nat.mod_eq_of_lt hk]

/-- **Barrier `B-34` (`overflow_bounded_valuation_residue_free`):** at the first overflow step
    `t` of any window residue `r0`, for every valuation `e`, every odd residue `r1 < 2 ^ W` and
    every bound `U`, some upper block `u ≥ U` has hand-off valuation exactly `e` and output
    `≡ r1 (mod 2 ^ W)`. -/
theorem overflow_bounded_valuation_residue_free (W t r0 : ℕ) (hW : 1 ≤ W) (ht : 1 ≤ t)
    (hprev : sumSyracuseVal (t - 1) r0 < W) (hover : W ≤ sumSyracuseVal t r0)
    (e r1 : ℕ) (hr1 : r1 % 2 = 1) (hlt : r1 < 2 ^ W) (U : ℕ) :
    ∃ u : ℕ, U ≤ u ∧
      val2 (3 ^ t * u +
        2 ^ (sumSyracuseVal t r0 - W) * syracuseStep (iterSyracuse (t - 1) r0)) = e ∧
      iterSyracuse t (2 ^ W * u + r0) % 2 ^ W = r1 := by
  obtain ⟨q, hq⟩ : ∃ q, q =
      2 ^ (sumSyracuseVal t r0 - W) * syracuseStep (iterSyracuse (t - 1) r0) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = 2 ^ e * 2 ^ W := ⟨_, rfl⟩
  have hP1 : 1 < P := by
    have h1 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
    have h2 : 2 ≤ 2 ^ W := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ W := Nat.pow_le_pow_right (by decide) hW
    rw [hP]; nlinarith
  have hcop : Nat.Coprime (3 ^ t) P := by
    rw [hP, ← pow_add]
    exact Nat.Coprime.pow _ _ (by decide)
  obtain ⟨inv, hinv⟩ := exists_mul_mod_eq_one_b34 _ _ hcop hP1
  obtain ⟨k, hk⟩ : ∃ k, 3 ^ t * inv = P * k + 1 :=
    ⟨3 ^ t * inv / P, by have := Nat.div_add_mod (3 ^ t * inv) P; omega⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 2 ^ e * r1 + (P - 1) * q := ⟨_, rfl⟩
  have haq : a + q = 2 ^ e * r1 + P * q := by
    have hsub : (P - 1) * q + q = P * q := by
      have : P - 1 + 1 = P := by omega
      calc (P - 1) * q + q = (P - 1 + 1) * q := by ring
        _ = P * q := by rw [this]
    rw [ha]; omega
  refine ⟨inv * a + P * U, ?_, ?_⟩
  · have : U ≤ P * U := Nat.le_mul_of_pos_left U (by omega)
    omega
  have hx : 3 ^ t * (inv * a + P * U) + q =
      2 ^ e * (2 ^ W * (k * a + q + 3 ^ t * U) + r1) := by
    calc 3 ^ t * (inv * a + P * U) + q
        = (3 ^ t * inv) * a + P * (3 ^ t * U) + q := by ring
      _ = (P * k + 1) * a + P * (3 ^ t * U) + q := by rw [hk]
      _ = P * (k * a) + (a + q) + P * (3 ^ t * U) := by ring
      _ = P * (k * a) + (2 ^ e * r1 + P * q) + P * (3 ^ t * U) := by rw [haq]
      _ = 2 ^ e * (2 ^ W * (k * a + q + 3 ^ t * U) + r1) := by rw [hP]; ring
  have hodd : (2 ^ W * (k * a + q + 3 ^ t * U) + r1) % 2 = 1 := by
    obtain ⟨w, rfl⟩ : ∃ w, W = w + 1 := ⟨W - 1, by omega⟩
    rw [pow_succ, mul_assoc, mul_comm (2 ^ w), mul_assoc]
    omega
  rw [← hq]
  constructor
  · rw [hx]; exact val2_two_pow_mul_odd_b34 e _ hodd
  · rw [overflow_carry_transfer W t r0 _ ht hprev hover, ← hq, hx,
      oddPart_two_pow_mul_odd_62 e _ hodd, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

/-- **Non-vacuity above `2 ^ 28`:** window `W = 16`, residue `r0 = 27`, prescribed valuation
    `e = 4` and target residue `r1 = 27`: at the first overflow step `t`, some upper block
    `u ≥ 2 ^ 13` (so `n = 2 ^ 16 * u + 27 > 2 ^ 28`) returns to the class `27 (mod 2 ^ 16)`. -/
example : ∃ t u : ℕ, 2 ^ 28 < 2 ^ 16 * u + 27 ∧
    iterSyracuse t (2 ^ 16 * u + 27) % 2 ^ 16 = 27 := by
  obtain ⟨t, ht, _, hprev, hover⟩ := exists_first_overflow 27 16 (by decide) (by decide)
  obtain ⟨u, hU, _, hres⟩ := overflow_bounded_valuation_residue_free 16 t 27 (by decide)
    ht hprev hover 4 27 (by decide) (by decide) (2 ^ 13)
  refine ⟨t, u, ?_, hres⟩
  have : 2 ^ 16 * 2 ^ 13 ≤ 2 ^ 16 * u := Nat.mul_le_mul_left _ hU
  omega

end CollatzSynthesis
