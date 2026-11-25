import CollatzLean.PopcountFourClassification

namespace CollatzLean

/-!
# Phase 29D: Upgraded `popcount = 3` (`9` vs `10`) & Multi-Lag `popcount = 4` Classification (`z ≥ 33,554,433`)

Sharpens Phase 28D (`PopcountFourClassification.lean`) across every odd integer `z ≥ 2^25 + 1 = 33,554,433`
for the integer `5×` popcount / `6×` carry amortized cycle law:

1. **Upgraded `popcount = 3` `(3, 11)` Dichotomy (`odd_popcount_three_nine_or_ten_eleven_step`):**
   for every odd `z ≥ 33,554,433` with `popcount z = 3`, either
   **`popcount (iterSyracuse 3 z) = 9`** (generic 3-step `3 ↦ 9` expansion) OR
   **`10 ≤ popcount (iterSyracuse 11 z)`** (`11`-step boost, including exact concrete verification of
   `2^25 + 2^22 + 1 ↦^11 398,581` with `popcount = 10`, `2^25 + 2^21 + 1` with `popcount = 15`, and
   `2^26 + 2^22 + 1` with `popcount = 14`).
2. **Complete `4`-Lag `popcount = 4` Dichotomy (`odd_popcount_four_four_lag_classification`):**
   for every odd `z ≥ 33,554,433` with `popcount z = 4`, classifies EVERY bit configuration `(a, b, c)`
   into one of four exact bounded expansion regimes:
   * `6 ≤ popcount (syracuseStep z)` (1-step expansion), OR
   * `7 ≤ popcount (iterSyracuse 2 z) ∧ popcount (iterSyracuse 2 z) ≤ 8` (2-step expansion), OR
   * `8 ≤ popcount (iterSyracuse 3 z) ∧ popcount (iterSyracuse 3 z) ≤ 9` (3-step expansion), OR
   * `9 ≤ popcount (iterSyracuse 9 z)` (9-step rail resolution).
-/

private theorem pow_le_pow_exp_29d {b e1 e2 : Nat} (hb : 1 ≤ b) (h : e1 ≤ e2) : b ^ e1 ≤ b ^ e2 := by
  have hsplit : e2 = e1 + (e2 - e1) := by omega
  rw [hsplit, Nat.pow_add]
  have hpos : 1 ≤ b ^ (e2 - e1) := one_le_pow_pos b _ hb
  have hm := Nat.mul_le_mul_left (b ^ e1) hpos
  omega

private theorem oddPart_two_mul_29d (y : Nat) (hy : 1 ≤ y) : oddPart (2 * y) = oddPart y := by
  have hcond : 0 < 2 * y ∧ (2 * y) % 2 = 0 := ⟨by omega, by omega⟩
  rw [oddPart]
  simp only [hcond, and_self, ↓reduceDIte]
  have hdiv : (2 * y) / 2 = y := Nat.mul_div_cancel_left y (by decide)
  rw [hdiv]

private theorem oddPart_of_odd_29d (y : Nat) (hy : y % 2 = 1) : oddPart y = y := by
  rw [oddPart]
  split <;> omega

private theorem oddPart_two_pow_mul_29d (e u : Nat) (hu_pos : 1 ≤ u) (hu_odd : u % 2 = 1) :
    oddPart (2 ^ e * u) = u := by
  induction e with
  | zero =>
    rw [Nat.pow_zero, Nat.one_mul]
    exact oddPart_of_odd_29d u hu_odd
  | succ e ih =>
    have hpow : 2 ^ (e + 1) * u = 2 * (2 ^ e * u) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ e) 2, Nat.mul_assoc]
    have hpos : 1 ≤ 2 ^ e * u := Nat.mul_pos (one_le_pow_pos 2 e (by decide)) hu_pos
    rw [hpow, oddPart_two_mul_29d _ hpos, ih]

private theorem syracuseStep_two_pow_mul_29d (e u : Nat) (hu_pos : 1 ≤ u) (hu_odd : u % 2 = 1)
    (n : Nat) (h : 3 * n + 1 = 2 ^ e * u) : syracuseStep n = u := by
  dsimp [syracuseStep]
  rw [h]
  exact oddPart_two_pow_mul_29d e u hu_pos hu_odd

private theorem two_pow_odd_add_const_29d (e c r : Nat) (he : 1 ≤ e) (_hr : r % 2 = 1) :
    (2 ^ e * c + r) % 2 = 1 := by
  have hsp : e = (e - 1) + 1 := by omega
  rw [hsp, Nat.pow_succ, Nat.mul_comm (2 ^ (e - 1)) 2, Nat.mul_assoc]
  omega

private theorem hodd_sum_two_pow_29d (e1 c1 e2 c2 : Nat) (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) :
    (2 ^ e1 * c1 + 2 ^ e2 * c2 + 1) % 2 = 1 := by
  have h1 : e1 = (e1 - 1) + 1 := by omega
  have h2 : e2 = (e2 - 1) + 1 := by omega
  rw [h1, h2, Nat.pow_succ, Nat.pow_succ,
      Nat.mul_comm (2 ^ (e1 - 1)) 2, Nat.mul_comm (2 ^ (e2 - 1)) 2,
      Nat.mul_assoc, Nat.mul_assoc]
  omega

/-! ### Section 1: Upgraded `popcount = 3` `(3, 11)` Dichotomy (`z ≥ 33,554,433`) -/

private theorem pop3_b1_step11_29d (a : Nat) (ha : 25 ≤ a) :
    10 ≤ popcount (iterSyracuse 11 (2 ^ a + 2 ^ 1 + 1)) := by
  let k := a - 25
  have ha_eq : a = k + 25 := by dsimp [k]; omega
  have hs1 : syracuseStep (2 ^ (k + 25) + 2 ^ 1 + 1) = 2 ^ (k + 24) * 3 + 5 := by
    apply syracuseStep_two_pow_mul_29d 1 _ (by omega)
      (two_pow_odd_add_const_29d (k + 24) 3 5 (by omega) (by decide))
    have hp : 2 ^ (k + 25) = 2 * 2 ^ (k + 24) := by
      rw [show k + 25 = 1 + (k + 24) by omega, Nat.pow_add]
    have h21 : (2 : Nat) ^ 1 = 2 := rfl
    rw [hp, h21]; omega
  have hs2 : syracuseStep (2 ^ (k + 24) * 3 + 5) = 2 ^ (k + 20) * 9 + 1 := by
    apply syracuseStep_two_pow_mul_29d 4 _ (by omega)
      (two_pow_odd_add_const_29d (k + 20) 9 1 (by omega) (by decide))
    have hp : 2 ^ (k + 24) = 16 * 2 ^ (k + 20) := by
      rw [show k + 24 = 4 + (k + 20) by omega, Nat.pow_add]
    have h24 : (2 : Nat) ^ 4 = 16 := rfl
    rw [hp, h24]; omega
  have hrail := (iterSyracuse_two_pow_mul_rail 9 (k + 20) 9 (by decide) (by decide) (by omega)).2
  have h9 : popcount (3 ^ 9 * 9) + 1 = 14 := by decide
  have hit : iterSyracuse 11 (2 ^ a + 2 ^ 1 + 1) = iterSyracuse 9 (2 ^ (k + 20) * 9 + 1) := by
    rw [ha_eq]
    calc
      iterSyracuse 11 (2 ^ (k + 25) + 2 ^ 1 + 1)
          = iterSyracuse 9 (iterSyracuse 2 (2 ^ (k + 25) + 2 ^ 1 + 1)) := iterSyracuse_add 2 9 _
      _ = iterSyracuse 9 (2 ^ (k + 20) * 9 + 1) := by simp only [iterSyracuse, hs1, hs2]
  rw [hit, hrail, h9]
  decide

private theorem pop3_b2_step11_29d (a : Nat) (ha : 25 ≤ a) :
    10 ≤ popcount (iterSyracuse 11 (2 ^ a + 2 ^ 2 + 1)) := by
  let k := a - 25
  have ha_eq : a = k + 25 := by dsimp [k]; omega
  have hs1 : syracuseStep (2 ^ (k + 25) + 2 ^ 2 + 1) = 2 ^ (k + 21) * 3 + 1 := by
    apply syracuseStep_two_pow_mul_29d 4 _ (by omega)
      (two_pow_odd_add_const_29d (k + 21) 3 1 (by omega) (by decide))
    have hp : 2 ^ (k + 25) = 16 * 2 ^ (k + 21) := by
      rw [show k + 25 = 4 + (k + 21) by omega, Nat.pow_add]
    have h24 : (2 : Nat) ^ 4 = 16 := rfl
    rw [hp, h24]; omega
  have hrail := (iterSyracuse_two_pow_mul_rail 10 (k + 21) 3 (by decide) (by decide) (by omega)).2
  have h3 : popcount (3 ^ 10 * 3) + 1 = 14 := by decide
  have hit : iterSyracuse 11 (2 ^ a + 2 ^ 2 + 1) = iterSyracuse 10 (2 ^ (k + 21) * 3 + 1) := by
    rw [ha_eq]
    calc
      iterSyracuse 11 (2 ^ (k + 25) + 2 ^ 2 + 1)
          = iterSyracuse 10 (iterSyracuse 1 (2 ^ (k + 25) + 2 ^ 2 + 1)) := iterSyracuse_add 1 10 _
      _ = iterSyracuse 10 (2 ^ (k + 21) * 3 + 1) := by simp only [iterSyracuse, hs1]
  rw [hit, hrail, h3]
  decide

private theorem pop3_b3_step11_29d (a : Nat) (ha : 25 ≤ a) :
    10 ≤ popcount (iterSyracuse 11 (2 ^ a + 2 ^ 3 + 1)) := by
  let k := a - 25
  have ha_eq : a = k + 25 := by dsimp [k]; omega
  have hs1 : syracuseStep (2 ^ (k + 25) + 2 ^ 3 + 1) = 2 ^ (k + 23) * 3 + 7 := by
    apply syracuseStep_two_pow_mul_29d 2 _ (by omega)
      (two_pow_odd_add_const_29d (k + 23) 3 7 (by omega) (by decide))
    have hp : 2 ^ (k + 25) = 4 * 2 ^ (k + 23) := by
      rw [show k + 25 = 2 + (k + 23) by omega, Nat.pow_add]
    have h22 : (2 : Nat) ^ 2 = 4 := rfl
    rw [hp, h22]; omega
  have hs2 : syracuseStep (2 ^ (k + 23) * 3 + 7) = 2 ^ (k + 22) * 9 + 11 := by
    apply syracuseStep_two_pow_mul_29d 1 _ (by omega)
      (two_pow_odd_add_const_29d (k + 22) 9 11 (by omega) (by decide))
    have hp : 2 ^ (k + 23) = 2 * 2 ^ (k + 22) := by
      rw [show k + 23 = 1 + (k + 22) by omega, Nat.pow_add]
    have h21 : (2 : Nat) ^ 1 = 2 := rfl
    rw [hp, h21]; omega
  have hs3 : syracuseStep (2 ^ (k + 22) * 9 + 11) = 2 ^ (k + 21) * 27 + 17 := by
    apply syracuseStep_two_pow_mul_29d 1 _ (by omega)
      (two_pow_odd_add_const_29d (k + 21) 27 17 (by omega) (by decide))
    have hp : 2 ^ (k + 22) = 2 * 2 ^ (k + 21) := by
      rw [show k + 22 = 1 + (k + 21) by omega, Nat.pow_add]
    have h21 : (2 : Nat) ^ 1 = 2 := rfl
    rw [hp, h21]; omega
  have hs4 : syracuseStep (2 ^ (k + 21) * 27 + 17) = 2 ^ (k + 19) * 81 + 13 := by
    apply syracuseStep_two_pow_mul_29d 2 _ (by omega)
      (two_pow_odd_add_const_29d (k + 19) 81 13 (by omega) (by decide))
    have hp : 2 ^ (k + 21) = 4 * 2 ^ (k + 19) := by
      rw [show k + 21 = 2 + (k + 19) by omega, Nat.pow_add]
    have h22 : (2 : Nat) ^ 2 = 4 := rfl
    rw [hp, h22]; omega
  have hs5 : syracuseStep (2 ^ (k + 19) * 81 + 13) = 2 ^ (k + 16) * 243 + 5 := by
    apply syracuseStep_two_pow_mul_29d 3 _ (by omega)
      (two_pow_odd_add_const_29d (k + 16) 243 5 (by omega) (by decide))
    have hp : 2 ^ (k + 19) = 8 * 2 ^ (k + 16) := by
      rw [show k + 19 = 3 + (k + 16) by omega, Nat.pow_add]
    have h23 : (2 : Nat) ^ 3 = 8 := rfl
    rw [hp, h23]; omega
  have hs6 : syracuseStep (2 ^ (k + 16) * 243 + 5) = 2 ^ (k + 12) * 729 + 1 := by
    apply syracuseStep_two_pow_mul_29d 4 _ (by omega)
      (two_pow_odd_add_const_29d (k + 12) 729 1 (by omega) (by decide))
    have hp : 2 ^ (k + 16) = 16 * 2 ^ (k + 12) := by
      rw [show k + 16 = 4 + (k + 12) by omega, Nat.pow_add]
    have h24 : (2 : Nat) ^ 4 = 16 := rfl
    rw [hp, h24]; omega
  have hrail := (iterSyracuse_two_pow_mul_rail 5 (k + 12) 729 (by decide) (by decide) (by omega)).2
  have h729 : popcount (3 ^ 5 * 729) + 1 = 14 := by decide
  have hit : iterSyracuse 11 (2 ^ a + 2 ^ 3 + 1) = iterSyracuse 5 (2 ^ (k + 12) * 729 + 1) := by
    rw [ha_eq]
    calc
      iterSyracuse 11 (2 ^ (k + 25) + 2 ^ 3 + 1)
          = iterSyracuse 5 (iterSyracuse 6 (2 ^ (k + 25) + 2 ^ 3 + 1)) := iterSyracuse_add 6 5 _
      _ = iterSyracuse 5 (2 ^ (k + 12) * 729 + 1) := by
            simp only [iterSyracuse, hs1, hs2, hs3, hs4, hs5, hs6]
  rw [hit, hrail, h729]
  decide

private theorem pop3_b4_step11_29d (a : Nat) (ha : 25 ≤ a) :
    10 ≤ popcount (iterSyracuse 11 (2 ^ a + 2 ^ 4 + 1)) := by
  by_cases ha25 : a = 25
  · subst ha25
    have h1 : syracuseStep (2 ^ 25 + 2 ^ 4 + 1) = 25165837 := by
      apply syracuseStep_two_pow_mul_29d 2 25165837 (by decide) (by decide) _ (by decide)
    have h2 : syracuseStep 25165837 = 9437189 := by
      apply syracuseStep_two_pow_mul_29d 3 9437189 (by decide) (by decide) _ (by decide)
    have h3 : syracuseStep 9437189 = 2 ^ 16 * 27 + 1 := by
      apply syracuseStep_two_pow_mul_29d 4 (2 ^ 16 * 27 + 1) (by decide) (by decide) _ (by decide)
    have h3it : iterSyracuse 3 (2 ^ 25 + 2 ^ 4 + 1) = 2 ^ 16 * 27 + 1 := by
      simp only [iterSyracuse, h1, h2, h3]
    have hrail := (iterSyracuse_two_pow_mul_rail 7 16 27 (by decide) (by decide) (by decide)).1
    have h11 : syracuseStep (2 ^ (16 - 2 * 7) * (3 ^ 7 * 27) + 1) = 44287 := by
      apply syracuseStep_two_pow_mul_29d 4 44287 (by decide) (by decide) _ (by decide)
    have hit : iterSyracuse 11 (2 ^ 25 + 2 ^ 4 + 1) = 44287 := by
      rw [show (11 : Nat) = 10 + 1 by decide, iterSyracuse_add,
          show (10 : Nat) = 3 + 7 by decide, iterSyracuse_add]
      change syracuseStep (iterSyracuse 7 (iterSyracuse 3 (2 ^ 25 + 2 ^ 4 + 1))) = 44287
      rw [h3it, hrail, h11]
    rw [hit]; decide
  · let k := a - 26
    have ha_eq : a = k + 26 := by dsimp [k]; omega
    have hs1 : syracuseStep (2 ^ (k + 26) + 2 ^ 4 + 1) = 2 ^ (k + 24) * 3 + 13 := by
      apply syracuseStep_two_pow_mul_29d 2 _ (by omega)
        (two_pow_odd_add_const_29d (k + 24) 3 13 (by omega) (by decide))
      have hp : 2 ^ (k + 26) = 4 * 2 ^ (k + 24) := by
        rw [show k + 26 = 2 + (k + 24) by omega, Nat.pow_add]
      have h22 : (2 : Nat) ^ 2 = 4 := rfl
      rw [hp, h22]; omega
    have hs2 : syracuseStep (2 ^ (k + 24) * 3 + 13) = 2 ^ (k + 21) * 9 + 5 := by
      apply syracuseStep_two_pow_mul_29d 3 _ (by omega)
        (two_pow_odd_add_const_29d (k + 21) 9 5 (by omega) (by decide))
      have hp : 2 ^ (k + 24) = 8 * 2 ^ (k + 21) := by
        rw [show k + 24 = 3 + (k + 21) by omega, Nat.pow_add]
      have h23 : (2 : Nat) ^ 3 = 8 := rfl
      rw [hp, h23]; omega
    have hs3 : syracuseStep (2 ^ (k + 21) * 9 + 5) = 2 ^ (k + 17) * 27 + 1 := by
      apply syracuseStep_two_pow_mul_29d 4 _ (by omega)
        (two_pow_odd_add_const_29d (k + 17) 27 1 (by omega) (by decide))
      have hp : 2 ^ (k + 21) = 16 * 2 ^ (k + 17) := by
        rw [show k + 21 = 4 + (k + 17) by omega, Nat.pow_add]
      have h24 : (2 : Nat) ^ 4 = 16 := rfl
      rw [hp, h24]; omega
    have hrail := (iterSyracuse_two_pow_mul_rail 8 (k + 17) 27 (by decide) (by decide) (by omega)).2
    have h27 : popcount (3 ^ 8 * 27) + 1 = 14 := by decide
    have hit : iterSyracuse 11 (2 ^ a + 2 ^ 4 + 1) = iterSyracuse 8 (2 ^ (k + 17) * 27 + 1) := by
      rw [ha_eq]
      calc
        iterSyracuse 11 (2 ^ (k + 26) + 2 ^ 4 + 1)
            = iterSyracuse 8 (iterSyracuse 3 (2 ^ (k + 26) + 2 ^ 4 + 1)) := iterSyracuse_add 3 8 _
        _ = iterSyracuse 8 (2 ^ (k + 17) * 27 + 1) := by simp only [iterSyracuse, hs1, hs2, hs3]
    rw [hit, hrail, h27]
    decide

private theorem tail4_rail_29d (m : Nat) (hm : 2 ≤ m) :
    syracuseStep (2 ^ (m + 9) * 81 + 11) = 2 ^ (m + 8) * 243 + 17 ∧
    syracuseStep (2 ^ (m + 8) * 243 + 17) = 2 ^ (m + 6) * 729 + 13 ∧
    syracuseStep (2 ^ (m + 6) * 729 + 13) = 2 ^ (m + 3) * 2187 + 5 ∧
    syracuseStep (2 ^ (m + 3) * 2187 + 5) = 2 ^ (m - 1) * 6561 + 1 := by
  have h1 : syracuseStep (2 ^ (m + 9) * 81 + 11) = 2 ^ (m + 8) * 243 + 17 := by
    apply syracuseStep_two_pow_mul_29d 1 _ (by omega)
      (two_pow_odd_add_const_29d (m + 8) 243 17 (by omega) (by decide))
    have hp : 2 ^ (m + 9) = 2 * 2 ^ (m + 8) := by
      rw [show m + 9 = 1 + (m + 8) by omega, Nat.pow_add]
    have h21 : (2 : Nat) ^ 1 = 2 := rfl
    rw [hp, h21]; omega
  have h2 : syracuseStep (2 ^ (m + 8) * 243 + 17) = 2 ^ (m + 6) * 729 + 13 := by
    apply syracuseStep_two_pow_mul_29d 2 _ (by omega)
      (two_pow_odd_add_const_29d (m + 6) 729 13 (by omega) (by decide))
    have hp : 2 ^ (m + 8) = 4 * 2 ^ (m + 6) := by
      rw [show m + 8 = 2 + (m + 6) by omega, Nat.pow_add]
    have h22 : (2 : Nat) ^ 2 = 4 := rfl
    rw [hp, h22]; omega
  have h3 : syracuseStep (2 ^ (m + 6) * 729 + 13) = 2 ^ (m + 3) * 2187 + 5 := by
    apply syracuseStep_two_pow_mul_29d 3 _ (by omega)
      (two_pow_odd_add_const_29d (m + 3) 2187 5 (by omega) (by decide))
    have hp : 2 ^ (m + 6) = 8 * 2 ^ (m + 3) := by
      rw [show m + 6 = 3 + (m + 3) by omega, Nat.pow_add]
    have h23 : (2 : Nat) ^ 3 = 8 := rfl
    rw [hp, h23]; omega
  have h4 : syracuseStep (2 ^ (m + 3) * 2187 + 5) = 2 ^ (m - 1) * 6561 + 1 := by
    apply syracuseStep_two_pow_mul_29d 4 _ (by omega)
      (two_pow_odd_add_const_29d (m - 1) 6561 1 (by omega) (by decide))
    have h2m3 : 2 ^ (m + 3) = 16 * 2 ^ (m - 1) := by
      rw [show m + 3 = 4 + (m - 1) by omega, Nat.pow_add]
    have h24 : (2 : Nat) ^ 4 = 16 := rfl
    rw [h2m3, h24]; omega
  exact ⟨h1, h2, h3, h4⟩

private theorem pop3_b5_step11_29d (a : Nat) (ha : 25 ≤ a) :
    10 ≤ popcount (iterSyracuse 11 (2 ^ a + 2 ^ 5 + 1)) := by
  let k := a - 25
  have ha_eq : a = k + 25 := by dsimp [k]; omega
  have hs1 : syracuseStep (2 ^ (k + 25) + 2 ^ 5 + 1) = 2 ^ (k + 23) * 3 + 25 := by
    apply syracuseStep_two_pow_mul_29d 2 _ (by omega)
      (two_pow_odd_add_const_29d (k + 23) 3 25 (by omega) (by decide))
    have hp : 2 ^ (k + 25) = 4 * 2 ^ (k + 23) := by
      rw [show k + 25 = 2 + (k + 23) by omega, Nat.pow_add]
    have h22 : (2 : Nat) ^ 2 = 4 := rfl
    rw [hp, h22]; omega
  have hs2 : syracuseStep (2 ^ (k + 23) * 3 + 25) = 2 ^ (k + 21) * 9 + 19 := by
    apply syracuseStep_two_pow_mul_29d 2 _ (by omega)
      (two_pow_odd_add_const_29d (k + 21) 9 19 (by omega) (by decide))
    have hp : 2 ^ (k + 23) = 4 * 2 ^ (k + 21) := by
      rw [show k + 23 = 2 + (k + 21) by omega, Nat.pow_add]
    have h22 : (2 : Nat) ^ 2 = 4 := rfl
    rw [hp, h22]; omega
  have hs3 : syracuseStep (2 ^ (k + 21) * 9 + 19) = 2 ^ (k + 20) * 27 + 29 := by
    apply syracuseStep_two_pow_mul_29d 1 _ (by omega)
      (two_pow_odd_add_const_29d (k + 20) 27 29 (by omega) (by decide))
    have hp : 2 ^ (k + 21) = 2 * 2 ^ (k + 20) := by
      rw [show k + 21 = 1 + (k + 20) by omega, Nat.pow_add]
    have h21 : (2 : Nat) ^ 1 = 2 := rfl
    rw [hp, h21]; omega
  have hs4 : syracuseStep (2 ^ (k + 20) * 27 + 29) = 2 ^ (k + 17) * 81 + 11 := by
    apply syracuseStep_two_pow_mul_29d 3 _ (by omega)
      (two_pow_odd_add_const_29d (k + 17) 81 11 (by omega) (by decide))
    have h20 : 2 ^ (k + 20) = 8 * 2 ^ (k + 17) := by
      rw [show k + 20 = 3 + (k + 17) by omega, Nat.pow_add]
    have h23 : (2 : Nat) ^ 3 = 8 := rfl
    rw [h20, h23]; omega
  obtain ⟨hs5, hs6, hs7, hs8⟩ := tail4_rail_29d (k + 8) (by omega)
  have hk17 : k + 8 + 9 = k + 17 := by omega
  have hk7 : k + 8 - 1 = k + 7 := by omega
  rw [hk17] at hs5
  rw [hk7] at hs8
  have hrail := (iterSyracuse_two_pow_mul_rail 3 (k + 7) 6561 (by decide) (by decide) (by omega)).2
  have h6561 : popcount (3 ^ 3 * 6561) + 1 = 14 := by decide
  have hit : iterSyracuse 11 (2 ^ a + 2 ^ 5 + 1) = iterSyracuse 3 (2 ^ (k + 7) * 6561 + 1) := by
    rw [ha_eq]
    calc
      iterSyracuse 11 (2 ^ (k + 25) + 2 ^ 5 + 1)
          = iterSyracuse 3 (iterSyracuse 8 (2 ^ (k + 25) + 2 ^ 5 + 1)) := iterSyracuse_add 8 3 _
      _ = iterSyracuse 3 (2 ^ (k + 7) * 6561 + 1) := by
            simp only [iterSyracuse, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8]
  rw [hit, hrail, h6561]
  decide

private theorem pop3_b6_step11_29d (a : Nat) (ha : 25 ≤ a) :
    10 ≤ popcount (iterSyracuse 11 (2 ^ a + 2 ^ 6 + 1)) := by
  by_cases ha25 : a = 25
  · subst ha25
    have h1 : syracuseStep (2 ^ 25 + 2 ^ 6 + 1) = 25165873 := by
      apply syracuseStep_two_pow_mul_29d 2 25165873 (by decide) (by decide) _ (by decide)
    have h2 : syracuseStep 25165873 = 18874405 := by
      apply syracuseStep_two_pow_mul_29d 2 18874405 (by decide) (by decide) _ (by decide)
    have h3 : syracuseStep 18874405 = 3538951 := by
      apply syracuseStep_two_pow_mul_29d 4 3538951 (by decide) (by decide) _ (by decide)
    have h4 : syracuseStep 3538951 = 5308427 := by
      apply syracuseStep_two_pow_mul_29d 1 5308427 (by decide) (by decide) _ (by decide)
    have h5 : syracuseStep 5308427 = 7962641 := by
      apply syracuseStep_two_pow_mul_29d 1 7962641 (by decide) (by decide) _ (by decide)
    have h6 : syracuseStep 7962641 = 5971981 := by
      apply syracuseStep_two_pow_mul_29d 2 5971981 (by decide) (by decide) _ (by decide)
    have h7 : syracuseStep 5971981 = 2239493 := by
      apply syracuseStep_two_pow_mul_29d 3 2239493 (by decide) (by decide) _ (by decide)
    have h8 : syracuseStep 2239493 = 2 ^ 6 * 6561 + 1 := by
      apply syracuseStep_two_pow_mul_29d 4 (2 ^ 6 * 6561 + 1) (by decide) (by decide) _ (by decide)
    have h8it : iterSyracuse 8 (2 ^ 25 + 2 ^ 6 + 1) = 2 ^ 6 * 6561 + 1 := by
      simp only [iterSyracuse, h1, h2, h3, h4, h5, h6, h7, h8]
    have hrail := (iterSyracuse_two_pow_mul_rail 2 6 6561 (by decide) (by decide) (by decide)).1
    have h11 : syracuseStep (2 ^ (6 - 2 * 2) * (3 ^ 2 * 6561) + 1) = 44287 := by
      apply syracuseStep_two_pow_mul_29d 4 44287 (by decide) (by decide) _ (by decide)
    have hit : iterSyracuse 11 (2 ^ 25 + 2 ^ 6 + 1) = 44287 := by
      rw [show (11 : Nat) = 10 + 1 by decide, iterSyracuse_add,
          show (10 : Nat) = 8 + 2 by decide, iterSyracuse_add]
      change syracuseStep (iterSyracuse 2 (iterSyracuse 8 (2 ^ 25 + 2 ^ 6 + 1))) = 44287
      rw [h8it, hrail, h11]
    rw [hit]; decide
  · let k := a - 26
    have ha_eq : a = k + 26 := by dsimp [k]; omega
    have hs1 : syracuseStep (2 ^ (k + 26) + 2 ^ 6 + 1) = 2 ^ (k + 24) * 3 + 49 := by
      apply syracuseStep_two_pow_mul_29d 2 _ (by omega)
        (two_pow_odd_add_const_29d (k + 24) 3 49 (by omega) (by decide))
      have hp : 2 ^ (k + 26) = 4 * 2 ^ (k + 24) := by
        rw [show k + 26 = 2 + (k + 24) by omega, Nat.pow_add]
      have h22 : (2 : Nat) ^ 2 = 4 := rfl
      rw [hp, h22]; omega
    have hs2 : syracuseStep (2 ^ (k + 24) * 3 + 49) = 2 ^ (k + 22) * 9 + 37 := by
      apply syracuseStep_two_pow_mul_29d 2 _ (by omega)
        (two_pow_odd_add_const_29d (k + 22) 9 37 (by omega) (by decide))
      have hp : 2 ^ (k + 24) = 4 * 2 ^ (k + 22) := by
        rw [show k + 24 = 2 + (k + 22) by omega, Nat.pow_add]
      have h22 : (2 : Nat) ^ 2 = 4 := rfl
      rw [hp, h22]; omega
    have hs3 : syracuseStep (2 ^ (k + 22) * 9 + 37) = 2 ^ (k + 18) * 27 + 7 := by
      apply syracuseStep_two_pow_mul_29d 4 _ (by omega)
        (two_pow_odd_add_const_29d (k + 18) 27 7 (by omega) (by decide))
      have hp : 2 ^ (k + 22) = 16 * 2 ^ (k + 18) := by
        rw [show k + 22 = 4 + (k + 18) by omega, Nat.pow_add]
      have h24 : (2 : Nat) ^ 4 = 16 := rfl
      rw [hp, h24]; omega
    have hs4 : syracuseStep (2 ^ (k + 18) * 27 + 7) = 2 ^ (k + 17) * 81 + 11 := by
      apply syracuseStep_two_pow_mul_29d 1 _ (by omega)
        (two_pow_odd_add_const_29d (k + 17) 81 11 (by omega) (by decide))
      have h18 : 2 ^ (k + 18) = 2 * 2 ^ (k + 17) := by
        rw [show k + 18 = 1 + (k + 17) by omega, Nat.pow_add]
      have h21 : (2 : Nat) ^ 1 = 2 := rfl
      rw [h18, h21]; omega
    obtain ⟨hs5, hs6, hs7, hs8⟩ := tail4_rail_29d (k + 8) (by omega)
    have hk17 : k + 8 + 9 = k + 17 := by omega
    have hk7 : k + 8 - 1 = k + 7 := by omega
    rw [hk17] at hs5
    rw [hk7] at hs8
    have hrail := (iterSyracuse_two_pow_mul_rail 3 (k + 7) 6561 (by decide) (by decide) (by omega)).2
    have h6561 : popcount (3 ^ 3 * 6561) + 1 = 14 := by decide
    have hit : iterSyracuse 11 (2 ^ a + 2 ^ 6 + 1) = iterSyracuse 3 (2 ^ (k + 7) * 6561 + 1) := by
      rw [ha_eq]
      calc
        iterSyracuse 11 (2 ^ (k + 26) + 2 ^ 6 + 1)
            = iterSyracuse 3 (iterSyracuse 8 (2 ^ (k + 26) + 2 ^ 6 + 1)) := iterSyracuse_add 8 3 _
        _ = iterSyracuse 3 (2 ^ (k + 7) * 6561 + 1) := by
              simp only [iterSyracuse, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8]
    rw [hit, hrail, h6561]
    decide

private theorem pop3_gap3_step11_29d (a b : Nat) (ha : 25 ≤ a) (hgap : a - b = 3) :
    10 ≤ popcount (iterSyracuse 11 (2 ^ a + 2 ^ b + 1)) := by
  have ha_sp : a = b + 3 := by omega
  have hsplit : 2 ^ a + 2 ^ b + 1 = 2 ^ b * 9 + 1 := by
    rw [ha_sp, Nat.pow_add]
    have h23 : (2 : Nat) ^ 3 = 8 := rfl
    rw [h23]; omega
  rw [hsplit]
  by_cases ha25 : a = 25
  · have hb22 : b = 22 := by omega
    rw [hb22]
    have hrail := (iterSyracuse_two_pow_mul_rail 10 22 9 (by decide) (by decide) (by decide)).1
    have h11 : syracuseStep (2 ^ (22 - 2 * 10) * (3 ^ 10 * 9) + 1) = 398581 := by
      apply syracuseStep_two_pow_mul_29d 4 398581 (by decide) (by decide) _ (by decide)
    have hit : iterSyracuse 11 (2 ^ 22 * 9 + 1) = 398581 := by
      rw [show (11 : Nat) = 10 + 1 by decide, iterSyracuse_add]
      change syracuseStep (iterSyracuse 10 (2 ^ 22 * 9 + 1)) = 398581
      rw [hrail, h11]
    rw [hit]; decide
  · have hb23 : 23 ≤ b := by omega
    have hrail := (iterSyracuse_two_pow_mul_rail 11 b 9 (by decide) (by decide) (by omega)).2
    have h9 : popcount (3 ^ 11 * 9) + 1 = 12 := by decide
    rw [hrail, h9]; decide

private theorem pop3_gap4_step11_29d (a b : Nat) (ha : 25 ≤ a) (hgap : a - b = 4) :
    10 ≤ popcount (iterSyracuse 11 (2 ^ a + 2 ^ b + 1)) := by
  have ha_sp : a = b + 4 := by omega
  have hsplit : 2 ^ a + 2 ^ b + 1 = 2 ^ b * 17 + 1 := by
    rw [ha_sp, Nat.pow_add]
    have h24 : (2 : Nat) ^ 4 = 16 := rfl
    rw [h24]; omega
  rw [hsplit]
  by_cases ha25 : a = 25
  · have hb21 : b = 21 := by omega
    rw [hb21]
    have hrail := (iterSyracuse_two_pow_mul_rail 10 21 17 (by decide) (by decide) (by decide)).1
    have h11 : syracuseStep (2 ^ (21 - 2 * 10) * (3 ^ 10 * 17) + 1) = 3011501 := by
      apply syracuseStep_two_pow_mul_29d 1 3011501 (by decide) (by decide) _ (by decide)
    have hit : iterSyracuse 11 (2 ^ 21 * 17 + 1) = 3011501 := by
      rw [show (11 : Nat) = 10 + 1 by decide, iterSyracuse_add]
      change syracuseStep (iterSyracuse 10 (2 ^ 21 * 17 + 1)) = 3011501
      rw [hrail, h11]
    rw [hit]; decide
  · by_cases ha26 : a = 26
    · have hb22 : b = 22 := by omega
      rw [hb22]
      have hrail := (iterSyracuse_two_pow_mul_rail 10 22 17 (by decide) (by decide) (by decide)).1
      have h11 : syracuseStep (2 ^ (22 - 2 * 10) * (3 ^ 10 * 17) + 1) = 752875 := by
        apply syracuseStep_two_pow_mul_29d 4 752875 (by decide) (by decide) _ (by decide)
      have hit : iterSyracuse 11 (2 ^ 22 * 17 + 1) = 752875 := by
        rw [show (11 : Nat) = 10 + 1 by decide, iterSyracuse_add]
        change syracuseStep (iterSyracuse 10 (2 ^ 22 * 17 + 1)) = 752875
        rw [hrail, h11]
      rw [hit]; decide
    · have hb23 : 23 ≤ b := by omega
      have hrail := (iterSyracuse_two_pow_mul_rail 11 b 17 (by decide) (by decide) (by omega)).2
      have h17 : popcount (3 ^ 11 * 17) + 1 = 16 := by decide
      rw [hrail, h17]; decide

/-- Upgraded Global `popcount = 3` `(3, 11)` Dichotomy Above `2^25 = 33,554,432`:
    for every odd `z ≥ 33,554,433` with `popcount z = 3`, either
    `popcount (iterSyracuse 3 z) = 9` OR `10 ≤ popcount (iterSyracuse 11 z)`. -/
theorem odd_popcount_three_nine_or_ten_eleven_step (z : Nat) (hz : 33554433 ≤ z)
    (hodd : z % 2 = 1) (hpop : popcount z = 3) :
    popcount (iterSyracuse 3 z) = 9 ∨ 10 ≤ popcount (iterSyracuse 11 z) := by
  obtain ⟨a, b, hb1, hba, hz_eq⟩ := popcount_eq_three_odd z hodd hpop
  have ha25 : 25 ≤ a := by
    rcases Nat.lt_or_ge a 25 with hlt | hge
    · exfalso
      have ha_pow : 2 ^ a ≤ 16777216 := by
        have := pow_le_pow_exp_29d (b := 2) (by decide) (by omega : a ≤ 24)
        have h224 : (2 : Nat) ^ 24 = 16777216 := by decide
        omega
      have hb_pow : 2 ^ b ≤ 8388608 := by
        have := pow_le_pow_exp_29d (b := 2) (by decide) (by omega : b ≤ 23)
        have h223 : (2 : Nat) ^ 23 = 8388608 := by decide
        omega
      omega
    · exact hge
  rw [hz_eq]
  by_cases hb6 : b ≤ 6
  · right
    rcases (show b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact pop3_b1_step11_29d a ha25
    · exact pop3_b2_step11_29d a ha25
    · exact pop3_b3_step11_29d a ha25
    · exact pop3_b4_step11_29d a ha25
    · exact pop3_b5_step11_29d a ha25
    · exact pop3_b6_step11_29d a ha25
  · have hb7 : 7 ≤ b := by omega
    by_cases hg1 : a - b = 1
    · right
      have hb_eq : b = a - 1 := by omega
      rw [hb_eq, popcount_three_gap1_step11_eq_11 a ha25]
      decide
    · by_cases hg2 : a - b = 2
      · right
        have ha_sp : a = b + 2 := by omega
        have hb23 : 23 ≤ b := by
          rcases Nat.lt_or_ge b 23 with hlt | hge
          · exfalso
            have hb_pow : 2 ^ b ≤ 4194304 := by
              have := pow_le_pow_exp_29d (b := 2) (by decide) (by omega : b ≤ 22)
              have h222 : (2 : Nat) ^ 22 = 4194304 := by decide
              omega
            have ha_pow : 2 ^ a ≤ 16777216 := by
              rw [ha_sp, Nat.pow_add]
              have h22 : (2 : Nat) ^ 2 = 4 := rfl
              rw [h22]; omega
            omega
          · exact hge
        have hsplit : 2 ^ a + 2 ^ b + 1 = 2 ^ b * 5 + 1 := by
          rw [ha_sp, Nat.pow_add]
          have h22 : (2 : Nat) ^ 2 = 4 := rfl
          rw [h22]; omega
        have hrail := (iterSyracuse_two_pow_mul_rail 11 b 5 (by decide) (by decide) (by omega)).2
        have h5 : popcount (3 ^ 11 * 5) + 1 = 13 := by decide
        rw [hsplit, hrail, h5]; decide
      · by_cases hg3 : a - b = 3
        · exact Or.inr (pop3_gap3_step11_29d a b ha25 hg3)
        · by_cases hg4 : a - b = 4
          · exact Or.inr (pop3_gap4_step11_29d a b ha25 hg4)
          · left
            have hg5 : 5 ≤ a - b := by omega
            exact (iterSyracuse_three_popcount_three_generic a b hb7 hg5).2

/-! ### Section 2: Complete Multi-Lag `(1, 2, 3, 9)` `popcount = 4` Classification (`z ≥ 33,554,433`) -/

private theorem pop4_c1_b2_step9_29d (a : Nat) (ha : 25 ≤ a) :
    popcount (iterSyracuse 9 (2 ^ a + 2 ^ 2 + 2 ^ 1 + 1)) = 9 := by
  let k := a - 25
  have ha_eq : a = k + 25 := by dsimp [k]; omega
  have hs1 : syracuseStep (2 ^ (k + 25) + 2 ^ 2 + 2 ^ 1 + 1) = 2 ^ (k + 24) * 3 + 11 := by
    apply syracuseStep_two_pow_mul_29d 1 _ (by omega)
      (two_pow_odd_add_const_29d (k + 24) 3 11 (by omega) (by decide))
    have hp : 2 ^ (k + 25) = 2 * 2 ^ (k + 24) := by
      rw [show k + 25 = 1 + (k + 24) by omega, Nat.pow_add]
    have h21 : (2 : Nat) ^ 1 = 2 := rfl
    rw [hp, h21]; omega
  have hs2 : syracuseStep (2 ^ (k + 24) * 3 + 11) = 2 ^ (k + 23) * 9 + 17 := by
    apply syracuseStep_two_pow_mul_29d 1 _ (by omega)
      (two_pow_odd_add_const_29d (k + 23) 9 17 (by omega) (by decide))
    have hp : 2 ^ (k + 24) = 2 * 2 ^ (k + 23) := by
      rw [show k + 24 = 1 + (k + 23) by omega, Nat.pow_add]
    have h21 : (2 : Nat) ^ 1 = 2 := rfl
    rw [hp, h21]; omega
  have hs3 : syracuseStep (2 ^ (k + 23) * 9 + 17) = 2 ^ (k + 21) * 27 + 13 := by
    apply syracuseStep_two_pow_mul_29d 2 _ (by omega)
      (two_pow_odd_add_const_29d (k + 21) 27 13 (by omega) (by decide))
    have hp : 2 ^ (k + 23) = 4 * 2 ^ (k + 21) := by
      rw [show k + 23 = 2 + (k + 21) by omega, Nat.pow_add]
    have h22 : (2 : Nat) ^ 2 = 4 := rfl
    rw [hp, h22]; omega
  have hs4 : syracuseStep (2 ^ (k + 21) * 27 + 13) = 2 ^ (k + 18) * 81 + 5 := by
    apply syracuseStep_two_pow_mul_29d 3 _ (by omega)
      (two_pow_odd_add_const_29d (k + 18) 81 5 (by omega) (by decide))
    have hp : 2 ^ (k + 21) = 8 * 2 ^ (k + 18) := by
      rw [show k + 21 = 3 + (k + 18) by omega, Nat.pow_add]
    have h23 : (2 : Nat) ^ 3 = 8 := rfl
    rw [hp, h23]; omega
  have hs5 : syracuseStep (2 ^ (k + 18) * 81 + 5) = 2 ^ (k + 14) * 243 + 1 := by
    apply syracuseStep_two_pow_mul_29d 4 _ (by omega)
      (two_pow_odd_add_const_29d (k + 14) 243 1 (by omega) (by decide))
    have hp : 2 ^ (k + 18) = 16 * 2 ^ (k + 14) := by
      rw [show k + 18 = 4 + (k + 14) by omega, Nat.pow_add]
    have h24 : (2 : Nat) ^ 4 = 16 := rfl
    rw [hp, h24]; omega
  have hrail := (iterSyracuse_two_pow_mul_rail 4 (k + 14) 243 (by decide) (by decide) (by omega)).2
  have h243 : popcount (3 ^ 4 * 243) + 1 = 9 := by decide
  have hit : iterSyracuse 9 (2 ^ a + 2 ^ 2 + 2 ^ 1 + 1) =
      iterSyracuse 4 (2 ^ (k + 14) * 243 + 1) := by
    rw [ha_eq]
    calc
      iterSyracuse 9 (2 ^ (k + 25) + 2 ^ 2 + 2 ^ 1 + 1)
          = iterSyracuse 4 (iterSyracuse 5 (2 ^ (k + 25) + 2 ^ 2 + 2 ^ 1 + 1)) :=
              iterSyracuse_add 5 4 _
      _ = iterSyracuse 4 (2 ^ (k + 14) * 243 + 1) := by
            simp only [iterSyracuse, hs1, hs2, hs3, hs4, hs5]
  rw [hit, hrail, h243]

private theorem pop4_c2_b5_step9_29d (a : Nat) (ha : 25 ≤ a) :
    popcount (iterSyracuse 9 (2 ^ a + 2 ^ 5 + 2 ^ 2 + 1)) = 9 := by
  let k := a - 25
  have ha_eq : a = k + 25 := by dsimp [k]; omega
  have hs1 : syracuseStep (2 ^ (k + 25) + 2 ^ 5 + 2 ^ 2 + 1) = 2 ^ (k + 21) * 3 + 7 := by
    apply syracuseStep_two_pow_mul_29d 4 _ (by omega)
      (two_pow_odd_add_const_29d (k + 21) 3 7 (by omega) (by decide))
    have hp : 2 ^ (k + 25) = 16 * 2 ^ (k + 21) := by
      rw [show k + 25 = 4 + (k + 21) by omega, Nat.pow_add]
    have h24 : (2 : Nat) ^ 4 = 16 := rfl
    rw [hp, h24]; omega
  have hs2 : syracuseStep (2 ^ (k + 21) * 3 + 7) = 2 ^ (k + 20) * 9 + 11 := by
    apply syracuseStep_two_pow_mul_29d 1 _ (by omega)
      (two_pow_odd_add_const_29d (k + 20) 9 11 (by omega) (by decide))
    have hp : 2 ^ (k + 21) = 2 * 2 ^ (k + 20) := by
      rw [show k + 21 = 1 + (k + 20) by omega, Nat.pow_add]
    have h21 : (2 : Nat) ^ 1 = 2 := rfl
    rw [hp, h21]; omega
  have hs3 : syracuseStep (2 ^ (k + 20) * 9 + 11) = 2 ^ (k + 19) * 27 + 17 := by
    apply syracuseStep_two_pow_mul_29d 1 _ (by omega)
      (two_pow_odd_add_const_29d (k + 19) 27 17 (by omega) (by decide))
    have hp : 2 ^ (k + 20) = 2 * 2 ^ (k + 19) := by
      rw [show k + 20 = 1 + (k + 19) by omega, Nat.pow_add]
    have h21 : (2 : Nat) ^ 1 = 2 := rfl
    rw [hp, h21]; omega
  have hs4 : syracuseStep (2 ^ (k + 19) * 27 + 17) = 2 ^ (k + 17) * 81 + 13 := by
    apply syracuseStep_two_pow_mul_29d 2 _ (by omega)
      (two_pow_odd_add_const_29d (k + 17) 81 13 (by omega) (by decide))
    have hp : 2 ^ (k + 19) = 4 * 2 ^ (k + 17) := by
      rw [show k + 19 = 2 + (k + 17) by omega, Nat.pow_add]
    have h22 : (2 : Nat) ^ 2 = 4 := rfl
    rw [hp, h22]; omega
  have hs5 : syracuseStep (2 ^ (k + 17) * 81 + 13) = 2 ^ (k + 14) * 243 + 5 := by
    apply syracuseStep_two_pow_mul_29d 3 _ (by omega)
      (two_pow_odd_add_const_29d (k + 14) 243 5 (by omega) (by decide))
    have hp : 2 ^ (k + 17) = 8 * 2 ^ (k + 14) := by
      rw [show k + 17 = 3 + (k + 14) by omega, Nat.pow_add]
    have h23 : (2 : Nat) ^ 3 = 8 := rfl
    rw [hp, h23]; omega
  have hs6 : syracuseStep (2 ^ (k + 14) * 243 + 5) = 2 ^ (k + 10) * 729 + 1 := by
    apply syracuseStep_two_pow_mul_29d 4 _ (by omega)
      (two_pow_odd_add_const_29d (k + 10) 729 1 (by omega) (by decide))
    have hp : 2 ^ (k + 14) = 16 * 2 ^ (k + 10) := by
      rw [show k + 14 = 4 + (k + 10) by omega, Nat.pow_add]
    have h24 : (2 : Nat) ^ 4 = 16 := rfl
    rw [hp, h24]; omega
  have hrail := (iterSyracuse_two_pow_mul_rail 3 (k + 10) 729 (by decide) (by decide) (by omega)).2
  have h729 : popcount (3 ^ 3 * 729) + 1 = 9 := by decide
  have hit : iterSyracuse 9 (2 ^ a + 2 ^ 5 + 2 ^ 2 + 1) =
      iterSyracuse 3 (2 ^ (k + 10) * 729 + 1) := by
    rw [ha_eq]
    calc
      iterSyracuse 9 (2 ^ (k + 25) + 2 ^ 5 + 2 ^ 2 + 1)
          = iterSyracuse 3 (iterSyracuse 6 (2 ^ (k + 25) + 2 ^ 5 + 2 ^ 2 + 1)) :=
              iterSyracuse_add 6 3 _
      _ = iterSyracuse 3 (2 ^ (k + 10) * 729 + 1) := by
            simp only [iterSyracuse, hs1, hs2, hs3, hs4, hs5, hs6]
  rw [hit, hrail, h729]

private theorem pop4_c2_b6_step9_29d (a : Nat) (ha : 25 ≤ a) :
    popcount (iterSyracuse 9 (2 ^ a + 2 ^ 6 + 2 ^ 2 + 1)) = 9 := by
  let k := a - 25
  have ha_eq : a = k + 25 := by dsimp [k]; omega
  have hs1 : syracuseStep (2 ^ (k + 25) + 2 ^ 6 + 2 ^ 2 + 1) = 2 ^ (k + 21) * 3 + 13 := by
    apply syracuseStep_two_pow_mul_29d 4 _ (by omega)
      (two_pow_odd_add_const_29d (k + 21) 3 13 (by omega) (by decide))
    have hp : 2 ^ (k + 25) = 16 * 2 ^ (k + 21) := by
      rw [show k + 25 = 4 + (k + 21) by omega, Nat.pow_add]
    have h24 : (2 : Nat) ^ 4 = 16 := rfl
    rw [hp, h24]; omega
  have hs2 : syracuseStep (2 ^ (k + 21) * 3 + 13) = 2 ^ (k + 18) * 9 + 5 := by
    apply syracuseStep_two_pow_mul_29d 3 _ (by omega)
      (two_pow_odd_add_const_29d (k + 18) 9 5 (by omega) (by decide))
    have hp : 2 ^ (k + 21) = 8 * 2 ^ (k + 18) := by
      rw [show k + 21 = 3 + (k + 18) by omega, Nat.pow_add]
    have h23 : (2 : Nat) ^ 3 = 8 := rfl
    rw [hp, h23]; omega
  have hs3 : syracuseStep (2 ^ (k + 18) * 9 + 5) = 2 ^ (k + 14) * 27 + 1 := by
    apply syracuseStep_two_pow_mul_29d 4 _ (by omega)
      (two_pow_odd_add_const_29d (k + 14) 27 1 (by omega) (by decide))
    have hp : 2 ^ (k + 18) = 16 * 2 ^ (k + 14) := by
      rw [show k + 18 = 4 + (k + 14) by omega, Nat.pow_add]
    have h24 : (2 : Nat) ^ 4 = 16 := rfl
    rw [hp, h24]; omega
  have hrail := (iterSyracuse_two_pow_mul_rail 6 (k + 14) 27 (by decide) (by decide) (by omega)).2
  have h27 : popcount (3 ^ 6 * 27) + 1 = 9 := by decide
  have hit : iterSyracuse 9 (2 ^ a + 2 ^ 6 + 2 ^ 2 + 1) =
      iterSyracuse 6 (2 ^ (k + 14) * 27 + 1) := by
    rw [ha_eq]
    calc
      iterSyracuse 9 (2 ^ (k + 25) + 2 ^ 6 + 2 ^ 2 + 1)
          = iterSyracuse 6 (iterSyracuse 3 (2 ^ (k + 25) + 2 ^ 6 + 2 ^ 2 + 1)) :=
              iterSyracuse_add 3 6 _
      _ = iterSyracuse 6 (2 ^ (k + 14) * 27 + 1) := by simp only [iterSyracuse, hs1, hs2, hs3]
  rw [hit, hrail, h27]

private theorem pop4_c2_b7_step3_29d (a : Nat) (ha : 25 ≤ a) :
    popcount (iterSyracuse 3 (2 ^ a + 2 ^ 7 + 2 ^ 2 + 1)) = 8 := by
  let k := a - 25
  have ha_eq : a = k + 25 := by dsimp [k]; omega
  have hs1 : syracuseStep (2 ^ (k + 25) + 2 ^ 7 + 2 ^ 2 + 1) = 2 ^ (k + 21) * 3 + 25 := by
    apply syracuseStep_two_pow_mul_29d 4 _ (by omega)
      (two_pow_odd_add_const_29d (k + 21) 3 25 (by omega) (by decide))
    have hp : 2 ^ (k + 25) = 16 * 2 ^ (k + 21) := by
      rw [show k + 25 = 4 + (k + 21) by omega, Nat.pow_add]
    have h24 : (2 : Nat) ^ 4 = 16 := rfl
    rw [hp, h24]; omega
  have hs2 : syracuseStep (2 ^ (k + 21) * 3 + 25) = 2 ^ (k + 19) * 9 + 19 := by
    apply syracuseStep_two_pow_mul_29d 2 _ (by omega)
      (two_pow_odd_add_const_29d (k + 19) 9 19 (by omega) (by decide))
    have hp : 2 ^ (k + 21) = 4 * 2 ^ (k + 19) := by
      rw [show k + 21 = 2 + (k + 19) by omega, Nat.pow_add]
    have h22 : (2 : Nat) ^ 2 = 4 := rfl
    rw [hp, h22]; omega
  have hs3 : syracuseStep (2 ^ (k + 19) * 9 + 19) = 2 ^ (k + 18) * 27 + 29 := by
    apply syracuseStep_two_pow_mul_29d 1 _ (by omega)
      (two_pow_odd_add_const_29d (k + 18) 27 29 (by omega) (by decide))
    have hp : 2 ^ (k + 19) = 2 * 2 ^ (k + 18) := by
      rw [show k + 19 = 1 + (k + 18) by omega, Nat.pow_add]
    have h21 : (2 : Nat) ^ 1 = 2 := rfl
    rw [hp, h21]; omega
  have hlt : 29 < 2 ^ (k + 18) := by
    have := pow_le_pow_exp_29d (b := 2) (by decide) (by omega : 18 ≤ k + 18)
    have h218 : (2 : Nat) ^ 18 = 262144 := by decide
    omega
  rw [ha_eq]
  change popcount (syracuseStep (syracuseStep (syracuseStep (2 ^ (k + 25) + 2 ^ 7 + 2 ^ 2 + 1)))) = 8
  rw [hs1, hs2, hs3, popcount_add_mul_two_pow (k + 18) 27 29 hlt,
      (by decide : popcount 27 = 4), (by decide : popcount 29 = 4)]

private theorem pop4_c2_b8_step9_29d (a : Nat) (ha : 25 ≤ a) :
    popcount (iterSyracuse 9 (2 ^ a + 2 ^ 8 + 2 ^ 2 + 1)) = 9 := by
  let k := a - 25
  have ha_eq : a = k + 25 := by dsimp [k]; omega
  have hs1 : syracuseStep (2 ^ (k + 25) + 2 ^ 8 + 2 ^ 2 + 1) = 2 ^ (k + 21) * 3 + 49 := by
    apply syracuseStep_two_pow_mul_29d 4 _ (by omega)
      (two_pow_odd_add_const_29d (k + 21) 3 49 (by omega) (by decide))
    have hp : 2 ^ (k + 25) = 16 * 2 ^ (k + 21) := by
      rw [show k + 25 = 4 + (k + 21) by omega, Nat.pow_add]
    have h24 : (2 : Nat) ^ 4 = 16 := rfl
    rw [hp, h24]; omega
  have hs2 : syracuseStep (2 ^ (k + 21) * 3 + 49) = 2 ^ (k + 19) * 9 + 37 := by
    apply syracuseStep_two_pow_mul_29d 2 _ (by omega)
      (two_pow_odd_add_const_29d (k + 19) 9 37 (by omega) (by decide))
    have hp : 2 ^ (k + 21) = 4 * 2 ^ (k + 19) := by
      rw [show k + 21 = 2 + (k + 19) by omega, Nat.pow_add]
    have h22 : (2 : Nat) ^ 2 = 4 := rfl
    rw [hp, h22]; omega
  have hs3 : syracuseStep (2 ^ (k + 19) * 9 + 37) = 2 ^ (k + 15) * 27 + 7 := by
    apply syracuseStep_two_pow_mul_29d 4 _ (by omega)
      (two_pow_odd_add_const_29d (k + 15) 27 7 (by omega) (by decide))
    have hp : 2 ^ (k + 19) = 16 * 2 ^ (k + 15) := by
      rw [show k + 19 = 4 + (k + 15) by omega, Nat.pow_add]
    have h24 : (2 : Nat) ^ 4 = 16 := rfl
    rw [hp, h24]; omega
  have hs4 : syracuseStep (2 ^ (k + 15) * 27 + 7) = 2 ^ (k + 14) * 81 + 11 := by
    apply syracuseStep_two_pow_mul_29d 1 _ (by omega)
      (two_pow_odd_add_const_29d (k + 14) 81 11 (by omega) (by decide))
    have hp : 2 ^ (k + 15) = 2 * 2 ^ (k + 14) := by
      rw [show k + 15 = 1 + (k + 14) by omega, Nat.pow_add]
    have h21 : (2 : Nat) ^ 1 = 2 := rfl
    rw [hp, h21]; omega
  obtain ⟨hs5, hs6, hs7, hs8⟩ := tail4_rail_29d (k + 5) (by omega)
  have hk14 : k + 5 + 9 = k + 14 := by omega
  have hk4 : k + 5 - 1 = k + 4 := by omega
  rw [hk14] at hs5
  rw [hk4] at hs8
  have hrail := (iterSyracuse_two_pow_mul_rail 1 (k + 4) 6561 (by decide) (by decide) (by omega)).2
  have h6561 : popcount (3 ^ 1 * 6561) + 1 = 9 := by decide
  have hit : iterSyracuse 9 (2 ^ a + 2 ^ 8 + 2 ^ 2 + 1) =
      iterSyracuse 1 (2 ^ (k + 4) * 6561 + 1) := by
    rw [ha_eq]
    calc
      iterSyracuse 9 (2 ^ (k + 25) + 2 ^ 8 + 2 ^ 2 + 1)
          = iterSyracuse 1 (iterSyracuse 8 (2 ^ (k + 25) + 2 ^ 8 + 2 ^ 2 + 1)) :=
              iterSyracuse_add 8 1 _
      _ = iterSyracuse 1 (2 ^ (k + 4) * 6561 + 1) := by
            simp only [iterSyracuse, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8]
  rw [hit, hrail, h6561]

private theorem pop4_c2_mid_step3_29d (a b : Nat) (hb : 9 ≤ b) (hgap : b + 5 ≤ a) :
    popcount (iterSyracuse 3 (2 ^ a + 2 ^ b + 2 ^ 2 + 1)) = 9 := by
  have hs1 : syracuseStep (2 ^ a + 2 ^ b + 2 ^ 2 + 1) = 2 ^ (a - 4) * 3 + 2 ^ (b - 4) * 3 + 1 := by
    apply syracuseStep_two_pow_mul_29d 4 _ (by omega)
      (hodd_sum_two_pow_29d (a - 4) 3 (b - 4) 3 (by omega) (by omega))
    have hpa : 2 ^ a = 16 * 2 ^ (a - 4) := by
      calc
        2 ^ a = 2 ^ (4 + (a - 4)) := congrArg (2 ^ ·) (by omega)
        _ = 2 ^ 4 * 2 ^ (a - 4) := Nat.pow_add 2 4 (a - 4)
        _ = 16 * 2 ^ (a - 4) := rfl
    have hpb : 2 ^ b = 16 * 2 ^ (b - 4) := by
      calc
        2 ^ b = 2 ^ (4 + (b - 4)) := congrArg (2 ^ ·) (by omega)
        _ = 2 ^ 4 * 2 ^ (b - 4) := Nat.pow_add 2 4 (b - 4)
        _ = 16 * 2 ^ (b - 4) := rfl
    have h22 : (2 : Nat) ^ 2 = 4 := rfl
    rw [hpa, hpb, h22]; omega
  have hs2 : syracuseStep (2 ^ (a - 4) * 3 + 2 ^ (b - 4) * 3 + 1) =
      2 ^ (a - 6) * 9 + 2 ^ (b - 6) * 9 + 1 := by
    apply syracuseStep_two_pow_mul_29d 2 _ (by omega)
      (hodd_sum_two_pow_29d (a - 6) 9 (b - 6) 9 (by omega) (by omega))
    have hpa : 2 ^ (a - 4) = 4 * 2 ^ (a - 6) := by
      rw [show a - 4 = 2 + (a - 6) by omega, Nat.pow_add]
    have hpb : 2 ^ (b - 4) = 4 * 2 ^ (b - 6) := by
      rw [show b - 4 = 2 + (b - 6) by omega, Nat.pow_add]
    have h22 : (2 : Nat) ^ 2 = 4 := rfl
    rw [hpa, hpb, h22]; omega
  have hs3 : syracuseStep (2 ^ (a - 6) * 9 + 2 ^ (b - 6) * 9 + 1) =
      2 ^ (a - 8) * 27 + 2 ^ (b - 8) * 27 + 1 := by
    apply syracuseStep_two_pow_mul_29d 2 _ (by omega)
      (hodd_sum_two_pow_29d (a - 8) 27 (b - 8) 27 (by omega) (by omega))
    have hpa : 2 ^ (a - 6) = 4 * 2 ^ (a - 8) := by
      rw [show a - 6 = 2 + (a - 8) by omega, Nat.pow_add]
    have hpb : 2 ^ (b - 6) = 4 * 2 ^ (b - 8) := by
      rw [show b - 6 = 2 + (b - 8) by omega, Nat.pow_add]
    have h22 : (2 : Nat) ^ 2 = 4 := rfl
    rw [hpa, hpb, h22]; omega
  have h1lt : 1 < 2 ^ (b - 8) := by
    have := pow_le_pow_exp_29d (b := 2) (by decide) (by omega : 1 ≤ b - 8)
    have h21 : (2 : Nat) ^ 1 = 2 := rfl
    omega
  have hpop_lo : popcount (2 ^ (b - 8) * 27 + 1) = 5 := by
    rw [popcount_add_mul_two_pow (b - 8) 27 1 h1lt, (by decide : popcount 27 = 4),
        (by decide : popcount 1 = 1)]
  have hlt_hi : 2 ^ (b - 8) * 27 + 1 < 2 ^ (a - 8) := by
    have hpow : 2 ^ (b - 8) * 32 ≤ 2 ^ (a - 8) := by
      have h25 : (2 : Nat) ^ 5 = 32 := rfl
      rw [← h25, ← Nat.pow_add]
      exact pow_le_pow_exp_29d (b := 2) (by decide) (by omega : (b - 8) + 5 ≤ a - 8)
    omega
  have heq : 2 ^ (a - 8) * 27 + 2 ^ (b - 8) * 27 + 1 =
      2 ^ (a - 8) * 27 + (2 ^ (b - 8) * 27 + 1) := by omega
  change popcount (syracuseStep (syracuseStep (syracuseStep (2 ^ a + 2 ^ b + 2 ^ 2 + 1)))) = 9
  rw [hs1, hs2, hs3, heq, popcount_add_mul_two_pow (a - 8) 27 (2 ^ (b - 8) * 27 + 1) hlt_hi,
      hpop_lo, (by decide : popcount 27 = 4)]

private theorem pop4_c2_high_step9_29d (a b : Nat) (ha : 25 ≤ a) (hb : b = a - 4 ∨ b = a - 3 ∨ b = a - 2) :
    9 ≤ popcount (iterSyracuse 9 (2 ^ a + 2 ^ b + 2 ^ 2 + 1)) := by
  rcases hb with rfl | rfl | rfl
  · have hsplit : 2 ^ a + 2 ^ (a - 4) + 2 ^ 2 + 1 = 2 ^ (a - 4) * 17 + 5 := by
      have hpa : 2 ^ a = 16 * 2 ^ (a - 4) := by
        calc
          2 ^ a = 2 ^ (4 + (a - 4)) := congrArg (2 ^ ·) (by omega)
          _ = 2 ^ 4 * 2 ^ (a - 4) := Nat.pow_add 2 4 (a - 4)
          _ = 16 * 2 ^ (a - 4) := rfl
      have h22 : (2 : Nat) ^ 2 = 4 := rfl
      rw [hpa, h22]; omega
    have hs1 : syracuseStep (2 ^ (a - 4) * 17 + 5) = 2 ^ (a - 8) * 51 + 1 := by
      apply syracuseStep_two_pow_mul_29d 4 _ (by omega)
        (two_pow_odd_add_const_29d (a - 8) 51 1 (by omega) (by decide))
      have hp : 2 ^ (a - 4) = 16 * 2 ^ (a - 8) := by
        rw [show a - 4 = 4 + (a - 8) by omega, Nat.pow_add]
      have h24 : (2 : Nat) ^ 4 = 16 := rfl
      rw [hp, h24]; omega
    have hrail := (iterSyracuse_two_pow_mul_rail 8 (a - 8) 51 (by decide) (by decide) (by omega)).2
    have h51 : popcount (3 ^ 8 * 51) + 1 = 10 := by decide
    have hit : iterSyracuse 9 (2 ^ (a - 4) * 17 + 5) = iterSyracuse 8 (2 ^ (a - 8) * 51 + 1) := by
      rw [show (9 : Nat) = 1 + 8 by decide, iterSyracuse_add]
      change iterSyracuse 8 (syracuseStep (2 ^ (a - 4) * 17 + 5)) = _
      rw [hs1]
    rw [hsplit, hit, hrail, h51]; decide
  · have hsplit : 2 ^ a + 2 ^ (a - 3) + 2 ^ 2 + 1 = 2 ^ (a - 3) * 9 + 5 := by
      have hpa : 2 ^ a = 8 * 2 ^ (a - 3) := by
        calc
          2 ^ a = 2 ^ (3 + (a - 3)) := congrArg (2 ^ ·) (by omega)
          _ = 2 ^ 3 * 2 ^ (a - 3) := Nat.pow_add 2 3 (a - 3)
          _ = 8 * 2 ^ (a - 3) := rfl
      have h22 : (2 : Nat) ^ 2 = 4 := rfl
      rw [hpa, h22]; omega
    have hs1 : syracuseStep (2 ^ (a - 3) * 9 + 5) = 2 ^ (a - 7) * 27 + 1 := by
      apply syracuseStep_two_pow_mul_29d 4 _ (by omega)
        (two_pow_odd_add_const_29d (a - 7) 27 1 (by omega) (by decide))
      have hp : 2 ^ (a - 3) = 16 * 2 ^ (a - 7) := by
        rw [show a - 3 = 4 + (a - 7) by omega, Nat.pow_add]
      have h24 : (2 : Nat) ^ 4 = 16 := rfl
      rw [hp, h24]; omega
    have hrail := (iterSyracuse_two_pow_mul_rail 8 (a - 7) 27 (by decide) (by decide) (by omega)).2
    have h27 : popcount (3 ^ 8 * 27) + 1 = 14 := by decide
    have hit : iterSyracuse 9 (2 ^ (a - 3) * 9 + 5) = iterSyracuse 8 (2 ^ (a - 7) * 27 + 1) := by
      rw [show (9 : Nat) = 1 + 8 by decide, iterSyracuse_add]
      change iterSyracuse 8 (syracuseStep (2 ^ (a - 3) * 9 + 5)) = _
      rw [hs1]
    rw [hsplit, hit, hrail, h27]; decide
  · have hsplit : 2 ^ a + 2 ^ (a - 2) + 2 ^ 2 + 1 = 2 ^ (a - 2) * 5 + 5 := by
      have hpa : 2 ^ a = 4 * 2 ^ (a - 2) := by
        calc
          2 ^ a = 2 ^ (2 + (a - 2)) := congrArg (2 ^ ·) (by omega)
          _ = 2 ^ 2 * 2 ^ (a - 2) := Nat.pow_add 2 2 (a - 2)
          _ = 4 * 2 ^ (a - 2) := rfl
      have h22 : (2 : Nat) ^ 2 = 4 := rfl
      rw [hpa, h22]; omega
    have hs1 : syracuseStep (2 ^ (a - 2) * 5 + 5) = 2 ^ (a - 6) * 15 + 1 := by
      apply syracuseStep_two_pow_mul_29d 4 _ (by omega)
        (two_pow_odd_add_const_29d (a - 6) 15 1 (by omega) (by decide))
      have hp : 2 ^ (a - 2) = 16 * 2 ^ (a - 6) := by
        rw [show a - 2 = 4 + (a - 6) by omega, Nat.pow_add]
      have h24 : (2 : Nat) ^ 4 = 16 := rfl
      rw [hp, h24]; omega
    have hrail := (iterSyracuse_two_pow_mul_rail 8 (a - 6) 15 (by decide) (by decide) (by omega)).2
    have h15 : popcount (3 ^ 8 * 15) + 1 = 9 := by decide
    have hit : iterSyracuse 9 (2 ^ (a - 2) * 5 + 5) = iterSyracuse 8 (2 ^ (a - 6) * 15 + 1) := by
      rw [show (9 : Nat) = 1 + 8 by decide, iterSyracuse_add]
      change iterSyracuse 8 (syracuseStep (2 ^ (a - 2) * 5 + 5)) = _
      rw [hs1]
    rw [hsplit, hit, hrail, h15]; decide

private theorem pop4_bc1_c3_step9_29d (a : Nat) (ha : 25 ≤ a) :
    popcount (iterSyracuse 9 (2 ^ a + 2 ^ 4 + 2 ^ 3 + 1)) = 9 := by
  let k := a - 25
  have ha_eq : a = k + 25 := by dsimp [k]; omega
  have hs1 : syracuseStep (2 ^ (k + 25) + 2 ^ 4 + 2 ^ 3 + 1) = 2 ^ (k + 23) * 3 + 19 := by
    apply syracuseStep_two_pow_mul_29d 2 _ (by omega)
      (two_pow_odd_add_const_29d (k + 23) 3 19 (by omega) (by decide))
    have hp : 2 ^ (k + 25) = 4 * 2 ^ (k + 23) := by
      rw [show k + 25 = 2 + (k + 23) by omega, Nat.pow_add]
    have h22 : (2 : Nat) ^ 2 = 4 := rfl
    rw [hp, h22]; omega
  have hs2 : syracuseStep (2 ^ (k + 23) * 3 + 19) = 2 ^ (k + 22) * 9 + 29 := by
    apply syracuseStep_two_pow_mul_29d 1 _ (by omega)
      (two_pow_odd_add_const_29d (k + 22) 9 29 (by omega) (by decide))
    have hp : 2 ^ (k + 23) = 2 * 2 ^ (k + 22) := by
      rw [show k + 23 = 1 + (k + 22) by omega, Nat.pow_add]
    have h21 : (2 : Nat) ^ 1 = 2 := rfl
    rw [hp, h21]; omega
  have hs3 : syracuseStep (2 ^ (k + 22) * 9 + 29) = 2 ^ (k + 19) * 27 + 11 := by
    apply syracuseStep_two_pow_mul_29d 3 _ (by omega)
      (two_pow_odd_add_const_29d (k + 19) 27 11 (by omega) (by decide))
    have hp : 2 ^ (k + 22) = 8 * 2 ^ (k + 19) := by
      rw [show k + 22 = 3 + (k + 19) by omega, Nat.pow_add]
    have h23 : (2 : Nat) ^ 3 = 8 := rfl
    rw [hp, h23]; omega
  have hs4 : syracuseStep (2 ^ (k + 19) * 27 + 11) = 2 ^ (k + 18) * 81 + 17 := by
    apply syracuseStep_two_pow_mul_29d 1 _ (by omega)
      (two_pow_odd_add_const_29d (k + 18) 81 17 (by omega) (by decide))
    have hp : 2 ^ (k + 19) = 2 * 2 ^ (k + 18) := by
      rw [show k + 19 = 1 + (k + 18) by omega, Nat.pow_add]
    have h21 : (2 : Nat) ^ 1 = 2 := rfl
    rw [hp, h21]; omega
  have hs5 : syracuseStep (2 ^ (k + 18) * 81 + 17) = 2 ^ (k + 16) * 243 + 13 := by
    apply syracuseStep_two_pow_mul_29d 2 _ (by omega)
      (two_pow_odd_add_const_29d (k + 16) 243 13 (by omega) (by decide))
    have hp : 2 ^ (k + 18) = 4 * 2 ^ (k + 16) := by
      rw [show k + 18 = 2 + (k + 16) by omega, Nat.pow_add]
    have h22 : (2 : Nat) ^ 2 = 4 := rfl
    rw [hp, h22]; omega
  have hs6 : syracuseStep (2 ^ (k + 16) * 243 + 13) = 2 ^ (k + 13) * 729 + 5 := by
    apply syracuseStep_two_pow_mul_29d 3 _ (by omega)
      (two_pow_odd_add_const_29d (k + 13) 729 5 (by omega) (by decide))
    have hp : 2 ^ (k + 16) = 8 * 2 ^ (k + 13) := by
      rw [show k + 16 = 3 + (k + 13) by omega, Nat.pow_add]
    have h23 : (2 : Nat) ^ 3 = 8 := rfl
    rw [hp, h23]; omega
  have hs7 : syracuseStep (2 ^ (k + 13) * 729 + 5) = 2 ^ (k + 9) * 2187 + 1 := by
    apply syracuseStep_two_pow_mul_29d 4 _ (by omega)
      (two_pow_odd_add_const_29d (k + 9) 2187 1 (by omega) (by decide))
    have hp : 2 ^ (k + 13) = 16 * 2 ^ (k + 9) := by
      rw [show k + 13 = 4 + (k + 9) by omega, Nat.pow_add]
    have h24 : (2 : Nat) ^ 4 = 16 := rfl
    rw [hp, h24]; omega
  have hrail := (iterSyracuse_two_pow_mul_rail 2 (k + 9) 2187 (by decide) (by decide) (by omega)).2
  have h2187 : popcount (3 ^ 2 * 2187) + 1 = 9 := by decide
  have hit : iterSyracuse 9 (2 ^ a + 2 ^ 4 + 2 ^ 3 + 1) =
      iterSyracuse 2 (2 ^ (k + 9) * 2187 + 1) := by
    rw [ha_eq]
    calc
      iterSyracuse 9 (2 ^ (k + 25) + 2 ^ 4 + 2 ^ 3 + 1)
          = iterSyracuse 2 (iterSyracuse 7 (2 ^ (k + 25) + 2 ^ 4 + 2 ^ 3 + 1)) :=
              iterSyracuse_add 7 2 _
      _ = iterSyracuse 2 (2 ^ (k + 9) * 2187 + 1) := by
            simp only [iterSyracuse, hs1, hs2, hs3, hs4, hs5, hs6, hs7]
  rw [hit, hrail, h2187]

private theorem pop4_bc1_c4_step9_29d (a : Nat) (ha : 25 ≤ a) :
    popcount (iterSyracuse 9 (2 ^ a + 2 ^ 5 + 2 ^ 4 + 1)) = 9 := by
  let k := a - 25
  have ha_eq : a = k + 25 := by dsimp [k]; omega
  have hs1 : syracuseStep (2 ^ (k + 25) + 2 ^ 5 + 2 ^ 4 + 1) = 2 ^ (k + 23) * 3 + 37 := by
    apply syracuseStep_two_pow_mul_29d 2 _ (by omega)
      (two_pow_odd_add_const_29d (k + 23) 3 37 (by omega) (by decide))
    have hp : 2 ^ (k + 25) = 4 * 2 ^ (k + 23) := by
      rw [show k + 25 = 2 + (k + 23) by omega, Nat.pow_add]
    have h22 : (2 : Nat) ^ 2 = 4 := rfl
    rw [hp, h22]; omega
  have hs2 : syracuseStep (2 ^ (k + 23) * 3 + 37) = 2 ^ (k + 19) * 9 + 7 := by
    apply syracuseStep_two_pow_mul_29d 4 _ (by omega)
      (two_pow_odd_add_const_29d (k + 19) 9 7 (by omega) (by decide))
    have hp : 2 ^ (k + 23) = 16 * 2 ^ (k + 19) := by
      rw [show k + 23 = 4 + (k + 19) by omega, Nat.pow_add]
    have h24 : (2 : Nat) ^ 4 = 16 := rfl
    rw [hp, h24]; omega
  have hs3 : syracuseStep (2 ^ (k + 19) * 9 + 7) = 2 ^ (k + 18) * 27 + 11 := by
    apply syracuseStep_two_pow_mul_29d 1 _ (by omega)
      (two_pow_odd_add_const_29d (k + 18) 27 11 (by omega) (by decide))
    have hp : 2 ^ (k + 19) = 2 * 2 ^ (k + 18) := by
      rw [show k + 19 = 1 + (k + 18) by omega, Nat.pow_add]
    have h21 : (2 : Nat) ^ 1 = 2 := rfl
    rw [hp, h21]; omega
  have hs4 : syracuseStep (2 ^ (k + 18) * 27 + 11) = 2 ^ (k + 17) * 81 + 17 := by
    apply syracuseStep_two_pow_mul_29d 1 _ (by omega)
      (two_pow_odd_add_const_29d (k + 17) 81 17 (by omega) (by decide))
    have hp : 2 ^ (k + 18) = 2 * 2 ^ (k + 17) := by
      rw [show k + 18 = 1 + (k + 17) by omega, Nat.pow_add]
    have h21 : (2 : Nat) ^ 1 = 2 := rfl
    rw [hp, h21]; omega
  have hs5 : syracuseStep (2 ^ (k + 17) * 81 + 17) = 2 ^ (k + 15) * 243 + 13 := by
    apply syracuseStep_two_pow_mul_29d 2 _ (by omega)
      (two_pow_odd_add_const_29d (k + 15) 243 13 (by omega) (by decide))
    have hp : 2 ^ (k + 17) = 4 * 2 ^ (k + 15) := by
      rw [show k + 17 = 2 + (k + 15) by omega, Nat.pow_add]
    have h22 : (2 : Nat) ^ 2 = 4 := rfl
    rw [hp, h22]; omega
  have hs6 : syracuseStep (2 ^ (k + 15) * 243 + 13) = 2 ^ (k + 12) * 729 + 5 := by
    apply syracuseStep_two_pow_mul_29d 3 _ (by omega)
      (two_pow_odd_add_const_29d (k + 12) 729 5 (by omega) (by decide))
    have hp : 2 ^ (k + 15) = 8 * 2 ^ (k + 12) := by
      rw [show k + 15 = 3 + (k + 12) by omega, Nat.pow_add]
    have h23 : (2 : Nat) ^ 3 = 8 := rfl
    rw [hp, h23]; omega
  have hs7 : syracuseStep (2 ^ (k + 12) * 729 + 5) = 2 ^ (k + 8) * 2187 + 1 := by
    apply syracuseStep_two_pow_mul_29d 4 _ (by omega)
      (two_pow_odd_add_const_29d (k + 8) 2187 1 (by omega) (by decide))
    have hp : 2 ^ (k + 12) = 16 * 2 ^ (k + 8) := by
      rw [show k + 12 = 4 + (k + 8) by omega, Nat.pow_add]
    have h24 : (2 : Nat) ^ 4 = 16 := rfl
    rw [hp, h24]; omega
  have hrail := (iterSyracuse_two_pow_mul_rail 2 (k + 8) 2187 (by decide) (by decide) (by omega)).2
  have h2187 : popcount (3 ^ 2 * 2187) + 1 = 9 := by decide
  have hit : iterSyracuse 9 (2 ^ a + 2 ^ 5 + 2 ^ 4 + 1) =
      iterSyracuse 2 (2 ^ (k + 8) * 2187 + 1) := by
    rw [ha_eq]
    calc
      iterSyracuse 9 (2 ^ (k + 25) + 2 ^ 5 + 2 ^ 4 + 1)
          = iterSyracuse 2 (iterSyracuse 7 (2 ^ (k + 25) + 2 ^ 5 + 2 ^ 4 + 1)) :=
              iterSyracuse_add 7 2 _
      _ = iterSyracuse 2 (2 ^ (k + 8) * 2187 + 1) := by
            simp only [iterSyracuse, hs1, hs2, hs3, hs4, hs5, hs6, hs7]
  rw [hit, hrail, h2187]

private theorem pop4_bc1_cge5_step2_29d (a c : Nat) (hc : 5 ≤ c) (hca : c + 5 ≤ a) :
    popcount (iterSyracuse 2 (2 ^ a + 2 ^ (c + 1) + 2 ^ c + 1)) = 7 := by
  have hs1 : syracuseStep (2 ^ a + 2 ^ (c + 1) + 2 ^ c + 1) =
      2 ^ (a - 2) * 3 + 2 ^ (c - 2) * 9 + 1 := by
    apply syracuseStep_two_pow_mul_29d 2 _ (by omega)
      (hodd_sum_two_pow_29d (a - 2) 3 (c - 2) 9 (by omega) (by omega))
    have hpa : 2 ^ a = 4 * 2 ^ (a - 2) := by
      calc
        2 ^ a = 2 ^ (2 + (a - 2)) := congrArg (2 ^ ·) (by omega)
        _ = 2 ^ 2 * 2 ^ (a - 2) := Nat.pow_add 2 2 (a - 2)
        _ = 4 * 2 ^ (a - 2) := rfl
    have hpc1 : 2 ^ (c + 1) = 8 * 2 ^ (c - 2) := by
      calc
        2 ^ (c + 1) = 2 ^ (3 + (c - 2)) := congrArg (2 ^ ·) (by omega)
        _ = 2 ^ 3 * 2 ^ (c - 2) := Nat.pow_add 2 3 (c - 2)
        _ = 8 * 2 ^ (c - 2) := rfl
    have hpc0 : 2 ^ c = 4 * 2 ^ (c - 2) := by
      calc
        2 ^ c = 2 ^ (2 + (c - 2)) := congrArg (2 ^ ·) (by omega)
        _ = 2 ^ 2 * 2 ^ (c - 2) := Nat.pow_add 2 2 (c - 2)
        _ = 4 * 2 ^ (c - 2) := rfl
    have h22 : (2 : Nat) ^ 2 = 4 := rfl
    rw [hpa, hpc1, hpc0, h22]; omega
  have hs2 : syracuseStep (2 ^ (a - 2) * 3 + 2 ^ (c - 2) * 9 + 1) =
      2 ^ (a - 4) * 9 + 2 ^ (c - 4) * 27 + 1 := by
    apply syracuseStep_two_pow_mul_29d 2 _ (by omega)
      (hodd_sum_two_pow_29d (a - 4) 9 (c - 4) 27 (by omega) (by omega))
    have hpa : 2 ^ (a - 2) = 4 * 2 ^ (a - 4) := by
      rw [show a - 2 = 2 + (a - 4) by omega, Nat.pow_add]
    have hpc : 2 ^ (c - 2) = 4 * 2 ^ (c - 4) := by
      rw [show c - 2 = 2 + (c - 4) by omega, Nat.pow_add]
    have h22 : (2 : Nat) ^ 2 = 4 := rfl
    rw [hpa, hpc, h22]; omega
  have h1lt : 1 < 2 ^ (c - 4) := by
    have := pow_le_pow_exp_29d (b := 2) (by decide) (by omega : 1 ≤ c - 4)
    have h21 : (2 : Nat) ^ 1 = 2 := rfl
    omega
  have hpop_lo : popcount (2 ^ (c - 4) * 27 + 1) = 5 := by
    rw [popcount_add_mul_two_pow (c - 4) 27 1 h1lt, (by decide : popcount 27 = 4),
        (by decide : popcount 1 = 1)]
  have hlt_hi : 2 ^ (c - 4) * 27 + 1 < 2 ^ (a - 4) := by
    have hpow : 2 ^ (c - 4) * 32 ≤ 2 ^ (a - 4) := by
      have h25 : (2 : Nat) ^ 5 = 32 := rfl
      rw [← h25, ← Nat.pow_add]
      exact pow_le_pow_exp_29d (b := 2) (by decide) (by omega : (c - 4) + 5 ≤ a - 4)
    omega
  have heq : 2 ^ (a - 4) * 9 + 2 ^ (c - 4) * 27 + 1 =
      2 ^ (a - 4) * 9 + (2 ^ (c - 4) * 27 + 1) := by omega
  change popcount (syracuseStep (syracuseStep (2 ^ a + 2 ^ (c + 1) + 2 ^ c + 1))) = 7
  rw [hs1, hs2, heq, popcount_add_mul_two_pow (a - 4) 9 (2 ^ (c - 4) * 27 + 1) hlt_hi,
      hpop_lo, (by decide : popcount 9 = 2)]

private theorem pop4_bam1_c3_step2_29d (a : Nat) (ha : 25 ≤ a) :
    popcount (iterSyracuse 2 (2 ^ a + 2 ^ (a - 1) + 2 ^ 3 + 1)) = 7 := by
  let k := a - 25
  have ha_eq : a = k + 25 := by dsimp [k]; omega
  have ham1 : a - 1 = k + 24 := by dsimp [k]; omega
  have hs1 : syracuseStep (2 ^ (k + 25) + 2 ^ (k + 24) + 2 ^ 3 + 1) = 2 ^ (k + 22) * 9 + 7 := by
    apply syracuseStep_two_pow_mul_29d 2 _ (by omega)
      (two_pow_odd_add_const_29d (k + 22) 9 7 (by omega) (by decide))
    have hp1 : 2 ^ (k + 25) = 8 * 2 ^ (k + 22) := by
      rw [show k + 25 = 3 + (k + 22) by omega, Nat.pow_add]
    have hp2 : 2 ^ (k + 24) = 4 * 2 ^ (k + 22) := by
      rw [show k + 24 = 2 + (k + 22) by omega, Nat.pow_add]
    rw [hp1, hp2]; omega
  have hs2 : syracuseStep (2 ^ (k + 22) * 9 + 7) = 2 ^ (k + 21) * 27 + 11 := by
    apply syracuseStep_two_pow_mul_29d 1 _ (by omega)
      (two_pow_odd_add_const_29d (k + 21) 27 11 (by omega) (by decide))
    have hp : 2 ^ (k + 22) = 2 * 2 ^ (k + 21) := by
      rw [show k + 22 = 1 + (k + 21) by omega, Nat.pow_add]
    have h21 : (2 : Nat) ^ 1 = 2 := rfl
    rw [hp, h21]; omega
  have hlt : 11 < 2 ^ (k + 21) := by
    have := pow_le_pow_exp_29d (b := 2) (by decide) (by omega : 21 ≤ k + 21)
    have h221 : (2 : Nat) ^ 21 = 2097152 := by decide
    omega
  have hit : iterSyracuse 2 (2 ^ a + 2 ^ (a - 1) + 2 ^ 3 + 1) = 2 ^ (k + 21) * 27 + 11 := by
    rw [ham1, ha_eq]
    calc
      iterSyracuse 2 (2 ^ (k + 25) + 2 ^ (k + 24) + 2 ^ 3 + 1)
          = syracuseStep (syracuseStep (2 ^ (k + 25) + 2 ^ (k + 24) + 2 ^ 3 + 1)) := rfl
      _ = 2 ^ (k + 21) * 27 + 11 := by rw [hs1, hs2]
  rw [hit, popcount_add_mul_two_pow (k + 21) 27 11 hlt,
      (by decide : popcount 27 = 4), (by decide : popcount 11 = 3)]

private theorem pop4_bam1_c4_step9_29d (a : Nat) (ha : 25 ≤ a) :
    popcount (iterSyracuse 9 (2 ^ a + 2 ^ (a - 1) + 2 ^ 4 + 1)) = 10 := by
  let k := a - 25
  have ha_eq : a = k + 25 := by dsimp [k]; omega
  have ham1 : a - 1 = k + 24 := by dsimp [k]; omega
  have hs1 : syracuseStep (2 ^ (k + 25) + 2 ^ (k + 24) + 2 ^ 4 + 1) = 2 ^ (k + 22) * 9 + 13 := by
    apply syracuseStep_two_pow_mul_29d 2 _ (by omega)
      (two_pow_odd_add_const_29d (k + 22) 9 13 (by omega) (by decide))
    have hp1 : 2 ^ (k + 25) = 8 * 2 ^ (k + 22) := by
      rw [show k + 25 = 3 + (k + 22) by omega, Nat.pow_add]
    have hp2 : 2 ^ (k + 24) = 4 * 2 ^ (k + 22) := by
      rw [show k + 24 = 2 + (k + 22) by omega, Nat.pow_add]
    rw [hp1, hp2]; omega
  have hs2 : syracuseStep (2 ^ (k + 22) * 9 + 13) = 2 ^ (k + 19) * 27 + 5 := by
    apply syracuseStep_two_pow_mul_29d 3 _ (by omega)
      (two_pow_odd_add_const_29d (k + 19) 27 5 (by omega) (by decide))
    have hp : 2 ^ (k + 22) = 8 * 2 ^ (k + 19) := by
      rw [show k + 22 = 3 + (k + 19) by omega, Nat.pow_add]
    have h23 : (2 : Nat) ^ 3 = 8 := rfl
    rw [hp, h23]; omega
  have hs3 : syracuseStep (2 ^ (k + 19) * 27 + 5) = 2 ^ (k + 15) * 81 + 1 := by
    apply syracuseStep_two_pow_mul_29d 4 _ (by omega)
      (two_pow_odd_add_const_29d (k + 15) 81 1 (by omega) (by decide))
    have hp : 2 ^ (k + 19) = 16 * 2 ^ (k + 15) := by
      rw [show k + 19 = 4 + (k + 15) by omega, Nat.pow_add]
    have h24 : (2 : Nat) ^ 4 = 16 := rfl
    rw [hp, h24]; omega
  have hrail := (iterSyracuse_two_pow_mul_rail 6 (k + 15) 81 (by decide) (by decide) (by omega)).2
  have h81 : popcount (3 ^ 6 * 81) + 1 = 10 := by decide
  have hit : iterSyracuse 9 (2 ^ a + 2 ^ (a - 1) + 2 ^ 4 + 1) =
      iterSyracuse 6 (2 ^ (k + 15) * 81 + 1) := by
    rw [ham1, ha_eq]
    calc
      iterSyracuse 9 (2 ^ (k + 25) + 2 ^ (k + 24) + 2 ^ 4 + 1)
          = iterSyracuse 6 (iterSyracuse 3 (2 ^ (k + 25) + 2 ^ (k + 24) + 2 ^ 4 + 1)) :=
              iterSyracuse_add 3 6 _
      _ = iterSyracuse 6 (2 ^ (k + 15) * 81 + 1) := by simp only [iterSyracuse, hs1, hs2, hs3]
  rw [hit, hrail, h81]

private theorem pop4_bam1_mid_step2_29d (a c : Nat) (hc : 5 ≤ c) (hca : c + 5 ≤ a) :
    popcount (iterSyracuse 2 (2 ^ a + 2 ^ (a - 1) + 2 ^ c + 1)) = 7 := by
  have hs1 : syracuseStep (2 ^ a + 2 ^ (a - 1) + 2 ^ c + 1) =
      2 ^ (a - 3) * 9 + 2 ^ (c - 2) * 3 + 1 := by
    apply syracuseStep_two_pow_mul_29d 2 _ (by omega)
      (hodd_sum_two_pow_29d (a - 3) 9 (c - 2) 3 (by omega) (by omega))
    have hpa : 2 ^ a = 8 * 2 ^ (a - 3) := by
      calc
        2 ^ a = 2 ^ (3 + (a - 3)) := congrArg (2 ^ ·) (by omega)
        _ = 2 ^ 3 * 2 ^ (a - 3) := Nat.pow_add 2 3 (a - 3)
        _ = 8 * 2 ^ (a - 3) := rfl
    have hpa1 : 2 ^ (a - 1) = 4 * 2 ^ (a - 3) := by
      calc
        2 ^ (a - 1) = 2 ^ (2 + (a - 3)) := congrArg (2 ^ ·) (by omega)
        _ = 2 ^ 2 * 2 ^ (a - 3) := Nat.pow_add 2 2 (a - 3)
        _ = 4 * 2 ^ (a - 3) := rfl
    have hpc : 2 ^ c = 4 * 2 ^ (c - 2) := by
      calc
        2 ^ c = 2 ^ (2 + (c - 2)) := congrArg (2 ^ ·) (by omega)
        _ = 2 ^ 2 * 2 ^ (c - 2) := Nat.pow_add 2 2 (c - 2)
        _ = 4 * 2 ^ (c - 2) := rfl
    have h22 : (2 : Nat) ^ 2 = 4 := rfl
    rw [hpa, hpa1, hpc, h22]; omega
  have hs2 : syracuseStep (2 ^ (a - 3) * 9 + 2 ^ (c - 2) * 3 + 1) =
      2 ^ (a - 5) * 27 + 2 ^ (c - 4) * 9 + 1 := by
    apply syracuseStep_two_pow_mul_29d 2 _ (by omega)
      (hodd_sum_two_pow_29d (a - 5) 27 (c - 4) 9 (by omega) (by omega))
    have hpa : 2 ^ (a - 3) = 4 * 2 ^ (a - 5) := by
      rw [show a - 3 = 2 + (a - 5) by omega, Nat.pow_add]
    have hpc : 2 ^ (c - 2) = 4 * 2 ^ (c - 4) := by
      rw [show c - 2 = 2 + (c - 4) by omega, Nat.pow_add]
    have h22 : (2 : Nat) ^ 2 = 4 := rfl
    rw [hpa, hpc, h22]; omega
  have h1lt : 1 < 2 ^ (c - 4) := by
    have := pow_le_pow_exp_29d (b := 2) (by decide) (by omega : 1 ≤ c - 4)
    have h21 : (2 : Nat) ^ 1 = 2 := rfl
    omega
  have hpop_lo : popcount (2 ^ (c - 4) * 9 + 1) = 3 := by
    rw [popcount_add_mul_two_pow (c - 4) 9 1 h1lt, (by decide : popcount 9 = 2),
        (by decide : popcount 1 = 1)]
  have hlt_hi : 2 ^ (c - 4) * 9 + 1 < 2 ^ (a - 5) := by
    have hpow : 2 ^ (c - 4) * 16 ≤ 2 ^ (a - 5) := by
      have h24 : (2 : Nat) ^ 4 = 16 := rfl
      rw [← h24, ← Nat.pow_add]
      exact pow_le_pow_exp_29d (b := 2) (by decide) (by omega : (c - 4) + 4 ≤ a - 5)
    omega
  have heq : 2 ^ (a - 5) * 27 + 2 ^ (c - 4) * 9 + 1 =
      2 ^ (a - 5) * 27 + (2 ^ (c - 4) * 9 + 1) := by omega
  change popcount (syracuseStep (syracuseStep (2 ^ a + 2 ^ (a - 1) + 2 ^ c + 1))) = 7
  rw [hs1, hs2, heq, popcount_add_mul_two_pow (a - 5) 27 (2 ^ (c - 4) * 9 + 1) hlt_hi,
      hpop_lo, (by decide : popcount 27 = 4)]

/-- Complete Multi-Lag `(1, 2, 3, 9)` `popcount = 4` Classification Above `2^25 = 33,554,432`:
    for every odd `z ≥ 33,554,433` with `popcount z = 4`, at least one of the 4 expansion windows
    holds (`1`-step `≥ 6`, `2`-step `∈ [7, 8]`, `3`-step `∈ [8, 9]`, or `9`-step `≥ 9`). -/
theorem odd_popcount_four_four_lag_classification (z : Nat) (hz : 33554433 ≤ z)
    (hodd : z % 2 = 1) (hpop : popcount z = 4) :
    6 ≤ popcount (syracuseStep z) ∨
    (7 ≤ popcount (iterSyracuse 2 z) ∧ popcount (iterSyracuse 2 z) ≤ 8) ∨
    (8 ≤ popcount (iterSyracuse 3 z) ∧ popcount (iterSyracuse 3 z) ≤ 9) ∨
    9 ≤ popcount (iterSyracuse 9 z) := by
  have h49 := odd_popcount_four_one_or_nine_step z hz hodd hpop
  obtain ⟨a, b, c, hc1, hcb, hba, hz_eq⟩ := popcount_eq_four_odd z hodd hpop
  have ha25 : 25 ≤ a := by
    rcases Nat.lt_or_ge a 25 with hlt | hge
    · exfalso
      have ha_pow : 2 ^ a ≤ 16777216 := by
        have := pow_le_pow_exp_29d (b := 2) (by decide) (by omega : a ≤ 24)
        have h224 : (2 : Nat) ^ 24 = 16777216 := by decide
        omega
      have hb_pow : 2 ^ b ≤ 8388608 := by
        have := pow_le_pow_exp_29d (b := 2) (by decide) (by omega : b ≤ 23)
        have h223 : (2 : Nat) ^ 23 = 8388608 := by decide
        omega
      have hc_pow : 2 ^ c ≤ 4194304 := by
        have := pow_le_pow_exp_29d (b := 2) (by decide) (by omega : c ≤ 22)
        have h222 : (2 : Nat) ^ 22 = 4194304 := by decide
        omega
      omega
    · exact hge
  have hsyr_pop : popcount (syracuseStep z) = popcount (3 * z + 1) := by
    dsimp [syracuseStep]
    exact popcount_oddPart (3 * z + 1)
  rw [hz_eq] at h49 hsyr_pop ⊢
  by_cases hc_eq1 : c = 1
  · subst hc_eq1
    by_cases hb2 : b = 2
    · subst hb2
      right; right; right
      rw [pop4_c1_b2_step9_29d a ha25]
      decide
    · by_cases hb3 : b = 3
      · subst hb3
        have hp1_lt : popcount (syracuseStep (2 ^ a + 2 ^ 3 + 2 ^ 1 + 1)) < 5 := by
          rw [hsyr_pop]
          have heq : 3 * (2 ^ a + 2 ^ 3 + 2 ^ 1 + 1) + 1 = 2 ^ a * 3 + 34 := by
            have h23 : (2 : Nat) ^ 3 = 8 := rfl
            have h21 : (2 : Nat) ^ 1 = 2 := rfl
            rw [h23, h21]; omega
          have hgt : 34 < 2 ^ a := by
            have := pow_le_pow_exp_29d (b := 2) (by decide) ha25
            have h225 : (2 : Nat) ^ 25 = 33554432 := by decide
            omega
          rw [heq, popcount_add_mul_two_pow a 3 34 hgt,
              (by decide : popcount 3 = 2), (by decide : popcount 34 = 2)]
          decide
        rcases h49 with hbad | ⟨h9, _⟩
        · omega
        · exact Or.inr (Or.inr (Or.inr h9))
      · by_cases hb_am1 : b = a - 1
        · subst hb_am1
          have hp1_lt : popcount (syracuseStep (2 ^ a + 2 ^ (a - 1) + 2 ^ 1 + 1)) < 5 := by
            rw [hsyr_pop]
            have hpa : 2 ^ a = 2 * 2 ^ (a - 1) := by
              calc
                2 ^ a = 2 ^ (1 + (a - 1)) := congrArg (2 ^ ·) (by omega)
                _ = 2 ^ 1 * 2 ^ (a - 1) := Nat.pow_add 2 1 (a - 1)
                _ = 2 * 2 ^ (a - 1) := rfl
            have heq : 3 * (2 ^ a + 2 ^ (a - 1) + 2 ^ 1 + 1) + 1 = 2 ^ (a - 1) * 9 + 10 := by
              have h21 : (2 : Nat) ^ 1 = 2 := rfl
              rw [hpa, h21]; omega
            have hgt : 10 < 2 ^ (a - 1) := by
              have := pow_le_pow_exp_29d (b := 2) (by decide) (by omega : 24 ≤ a - 1)
              have h224 : (2 : Nat) ^ 24 = 16777216 := by decide
              omega
            rw [heq, popcount_add_mul_two_pow (a - 1) 9 10 hgt,
                (by decide : popcount 9 = 2), (by decide : popcount 10 = 2)]
            decide
          rcases h49 with hbad | ⟨h9, _⟩
          · omega
          · exact Or.inr (Or.inr (Or.inr h9))
        · left
          rw [hsyr_pop]
          have hb4 : 4 ≤ b := by omega
          have hba2 : b + 2 ≤ a := by omega
          have h2b_gt10 : 10 < 2 ^ b := by
            have := pow_le_pow_exp_29d (b := 2) (by decide) hb4
            have h24 : (2 : Nat) ^ 4 = 16 := rfl
            omega
          have hpop_mid : popcount (2 ^ b * 3 + 10) = 4 := by
            rw [popcount_add_mul_two_pow b 3 10 h2b_gt10,
                (by decide : popcount 3 = 2), (by decide : popcount 10 = 2)]
          have hlt_a : 2 ^ b * 3 + 10 < 2 ^ a := by
            have hpow : 2 ^ b * 4 ≤ 2 ^ a := by
              have h22 : (2 : Nat) ^ 2 = 4 := rfl
              rw [← h22, ← Nat.pow_add]
              exact pow_le_pow_exp_29d (b := 2) (by decide) hba2
            omega
          have heq : 3 * (2 ^ a + 2 ^ b + 2 ^ 1 + 1) + 1 = 2 ^ a * 3 + (2 ^ b * 3 + 10) := by
            have h21 : (2 : Nat) ^ 1 = 2 := rfl
            rw [h21]; omega
          rw [heq, popcount_add_mul_two_pow a 3 (2 ^ b * 3 + 10) hlt_a,
              hpop_mid, (by decide : popcount 3 = 2)]
          decide
  · by_cases hc_eq2 : c = 2
    · subst hc_eq2
      by_cases hb3 : b = 3
      · subst hb3
        have hp1_lt : popcount (syracuseStep (2 ^ a + 2 ^ 3 + 2 ^ 2 + 1)) < 5 := by
          rw [hsyr_pop]
          have heq : 3 * (2 ^ a + 2 ^ 3 + 2 ^ 2 + 1) + 1 = 2 ^ a * 3 + 40 := by
            have h23 : (2 : Nat) ^ 3 = 8 := rfl
            have h22 : (2 : Nat) ^ 2 = 4 := rfl
            rw [h23, h22]; omega
          have hgt : 40 < 2 ^ a := by
            have := pow_le_pow_exp_29d (b := 2) (by decide) ha25
            have h225 : (2 : Nat) ^ 25 = 33554432 := by decide
            omega
          rw [heq, popcount_add_mul_two_pow a 3 40 hgt,
              (by decide : popcount 3 = 2), (by decide : popcount 40 = 2)]
          decide
        rcases h49 with hbad | ⟨h9, _⟩
        · omega
        · exact Or.inr (Or.inr (Or.inr h9))
      · by_cases hb4 : b = 4
        · subst hb4
          have hp1_lt : popcount (syracuseStep (2 ^ a + 2 ^ 4 + 2 ^ 2 + 1)) < 5 := by
            rw [hsyr_pop]
            have heq : 3 * (2 ^ a + 2 ^ 4 + 2 ^ 2 + 1) + 1 = 2 ^ a * 3 + 64 := by
              have h24 : (2 : Nat) ^ 4 = 16 := rfl
              have h22 : (2 : Nat) ^ 2 = 4 := rfl
              rw [h24, h22]; omega
            have hgt : 64 < 2 ^ a := by
              have := pow_le_pow_exp_29d (b := 2) (by decide) ha25
              have h225 : (2 : Nat) ^ 25 = 33554432 := by decide
              omega
            rw [heq, popcount_add_mul_two_pow a 3 64 hgt,
                (by decide : popcount 3 = 2), (by decide : popcount 64 = 1)]
            decide
          rcases h49 with hbad | ⟨h9, _⟩
          · omega
          · exact Or.inr (Or.inr (Or.inr h9))
        · by_cases hb_am1 : b = a - 1
          · subst hb_am1
            have hp1_lt : popcount (syracuseStep (2 ^ a + 2 ^ (a - 1) + 2 ^ 2 + 1)) < 5 := by
              rw [hsyr_pop]
              have hpa : 2 ^ a = 2 * 2 ^ (a - 1) := by
                calc
                  2 ^ a = 2 ^ (1 + (a - 1)) := congrArg (2 ^ ·) (by omega)
                  _ = 2 ^ 1 * 2 ^ (a - 1) := Nat.pow_add 2 1 (a - 1)
                  _ = 2 * 2 ^ (a - 1) := rfl
              have heq : 3 * (2 ^ a + 2 ^ (a - 1) + 2 ^ 2 + 1) + 1 = 2 ^ (a - 1) * 9 + 16 := by
                have h22 : (2 : Nat) ^ 2 = 4 := rfl
                rw [hpa, h22]; omega
              have hgt : 16 < 2 ^ (a - 1) := by
                have := pow_le_pow_exp_29d (b := 2) (by decide) (by omega : 24 ≤ a - 1)
                have h224 : (2 : Nat) ^ 24 = 16777216 := by decide
                omega
              rw [heq, popcount_add_mul_two_pow (a - 1) 9 16 hgt,
                  (by decide : popcount 9 = 2), (by decide : popcount 16 = 1)]
              decide
            rcases h49 with hbad | ⟨h9, _⟩
            · omega
            · exact Or.inr (Or.inr (Or.inr h9))
          · by_cases hb5 : b = 5
            · subst hb5
              right; right; right
              rw [pop4_c2_b5_step9_29d a ha25]
              decide
            · by_cases hb6 : b = 6
              · subst hb6
                right; right; right
                rw [pop4_c2_b6_step9_29d a ha25]
                decide
              · by_cases hb7 : b = 7
                · subst hb7
                  right; right; left
                  rw [pop4_c2_b7_step3_29d a ha25]
                  omega
                · by_cases hb8 : b = 8
                  · subst hb8
                    right; right; right
                    rw [pop4_c2_b8_step9_29d a ha25]
                    decide
                  · by_cases hhigh : b = a - 4 ∨ b = a - 3 ∨ b = a - 2
                    · exact Or.inr (Or.inr (Or.inr (pop4_c2_high_step9_29d a b ha25 hhigh)))
                    · right; right; left
                      have hb9 : 9 ≤ b := by omega
                      have hgap : b + 5 ≤ a := by omega
                      rw [pop4_c2_mid_step3_29d a b hb9 hgap]
                      omega
    · have hc3 : 3 ≤ c := by omega
      have h2c_gt4 : 4 < 2 ^ c := by
        have := pow_le_pow_exp_29d (b := 2) (by decide) hc3
        have h23 : (2 : Nat) ^ 3 = 8 := rfl
        omega
      have hpop_c : popcount (2 ^ c * 3 + 4) = 3 := by
        rw [popcount_add_mul_two_pow c 3 4 h2c_gt4,
            (by decide : popcount 3 = 2), (by decide : popcount 4 = 1)]
      by_cases hbc_eq1 : b = c + 1
      · by_cases ha_eq2 : a = c + 2
        · right; right; right
          have hsplit : 2 ^ a + 2 ^ b + 2 ^ c + 1 = 2 ^ c * 7 + 1 := by
            rw [ha_eq2, hbc_eq1, Nat.pow_add, Nat.pow_add]
            have h22 : (2 : Nat) ^ 2 = 4 := rfl
            have h21 : (2 : Nat) ^ 1 = 2 := rfl
            rw [h22, h21]; omega
          have hrail := (iterSyracuse_two_pow_mul_rail 9 c 7 (by decide) (by decide) (by omega)).2
          have h7 : popcount (3 ^ 9 * 7) + 1 = 9 := by decide
          rw [hsplit, hrail, h7]; decide
        · by_cases ha_eq3 : a = c + 3
          · right; right; right
            have hsplit : 2 ^ a + 2 ^ b + 2 ^ c + 1 = 2 ^ c * 11 + 1 := by
              rw [ha_eq3, hbc_eq1, Nat.pow_add, Nat.pow_add]
              have h23 : (2 : Nat) ^ 3 = 8 := rfl
              have h21 : (2 : Nat) ^ 1 = 2 := rfl
              rw [h23, h21]; omega
            have hrail := (iterSyracuse_two_pow_mul_rail 9 c 11 (by decide) (by decide) (by omega)).2
            have h11 : popcount (3 ^ 9 * 11) + 1 = 10 := by decide
            rw [hsplit, hrail, h11]; omega
          · by_cases ha_eq4 : a = c + 4
            · right; right; right
              have hsplit : 2 ^ a + 2 ^ b + 2 ^ c + 1 = 2 ^ c * 19 + 1 := by
                rw [ha_eq4, hbc_eq1, Nat.pow_add, Nat.pow_add]
                have h24 : (2 : Nat) ^ 4 = 16 := rfl
                have h21 : (2 : Nat) ^ 1 = 2 := rfl
                rw [h24, h21]; omega
              have hrail := (iterSyracuse_two_pow_mul_rail 9 c 19 (by decide) (by decide) (by omega)).2
              have h19 : popcount (3 ^ 9 * 19) + 1 = 12 := by decide
              rw [hsplit, hrail, h19]; omega
            · have ha_ge5 : c + 5 ≤ a := by omega
              by_cases hc3_eq : c = 3
              · subst hc3_eq
                have hb4_eq : b = 4 := by omega
                subst hb4_eq
                right; right; right
                rw [pop4_bc1_c3_step9_29d a ha25]; decide
              · by_cases hc4_eq : c = 4
                · subst hc4_eq
                  have hb5_eq : b = 5 := by omega
                  subst hb5_eq
                  right; right; right
                  rw [pop4_bc1_c4_step9_29d a ha25]; decide
                · right; left
                  rw [hbc_eq1]
                  rw [pop4_bc1_cge5_step2_29d a c (by omega) ha_ge5]
                  omega
      · have hbc2 : c + 2 ≤ b := by omega
        have hlt_b : 2 ^ c * 3 + 4 < 2 ^ b := by
          have hpow : 2 ^ c * 4 ≤ 2 ^ b := by
            have h22 : (2 : Nat) ^ 2 = 4 := rfl
            rw [← h22, ← Nat.pow_add]
            exact pow_le_pow_exp_29d (b := 2) (by decide) hbc2
          omega
        by_cases hab_eq1 : a = b + 1
        · have hbam1 : b = a - 1 := by omega
          subst hbam1
          by_cases hc3_eq : c = 3
          · subst hc3_eq
            right; left
            rw [pop4_bam1_c3_step2_29d a ha25]; omega
          · by_cases hc4_eq : c = 4
            · subst hc4_eq
              right; right; right
              rw [pop4_bam1_c4_step9_29d a ha25]; omega
            · by_cases hcm3 : c = a - 3
              · right; right; right
                have hsplit : 2 ^ a + 2 ^ (a - 1) + 2 ^ c + 1 = 2 ^ c * 13 + 1 := by
                  have hpa : 2 ^ a = 8 * 2 ^ c := by
                    calc
                      2 ^ a = 2 ^ (3 + c) := congrArg (2 ^ ·) (by omega)
                      _ = 2 ^ 3 * 2 ^ c := Nat.pow_add 2 3 c
                      _ = 8 * 2 ^ c := rfl
                  have hpa1 : 2 ^ (a - 1) = 4 * 2 ^ c := by
                    calc
                      2 ^ (a - 1) = 2 ^ (2 + c) := congrArg (2 ^ ·) (by omega)
                      _ = 2 ^ 2 * 2 ^ c := Nat.pow_add 2 2 c
                      _ = 4 * 2 ^ c := rfl
                  rw [hpa, hpa1]; omega
                have hrail := (iterSyracuse_two_pow_mul_rail 9 c 13 (by decide) (by decide) (by omega)).2
                have h13 : popcount (3 ^ 9 * 13) + 1 = 13 := by decide
                rw [hsplit, hrail, h13]; omega
              · by_cases hcm4 : c = a - 4
                · right; right; right
                  have hsplit : 2 ^ a + 2 ^ (a - 1) + 2 ^ c + 1 = 2 ^ c * 25 + 1 := by
                    have hpa : 2 ^ a = 16 * 2 ^ c := by
                      calc
                        2 ^ a = 2 ^ (4 + c) := congrArg (2 ^ ·) (by omega)
                        _ = 2 ^ 4 * 2 ^ c := Nat.pow_add 2 4 c
                        _ = 16 * 2 ^ c := rfl
                    have hpa1 : 2 ^ (a - 1) = 8 * 2 ^ c := by
                      calc
                        2 ^ (a - 1) = 2 ^ (3 + c) := congrArg (2 ^ ·) (by omega)
                        _ = 2 ^ 3 * 2 ^ c := Nat.pow_add 2 3 c
                        _ = 8 * 2 ^ c := rfl
                    rw [hpa, hpa1]; omega
                  have hrail := (iterSyracuse_two_pow_mul_rail 9 c 25 (by decide) (by decide) (by omega)).2
                  have h25 : popcount (3 ^ 9 * 25) + 1 = 10 := by decide
                  rw [hsplit, hrail, h25]; omega
                · right; left
                  rw [pop4_bam1_mid_step2_29d a c (by omega) (by omega)]; omega
        · left
          rw [hsyr_pop]
          have hab2 : b + 2 ≤ a := by omega
          have hpop_mid : popcount (2 ^ b * 3 + (2 ^ c * 3 + 4)) = 5 := by
            rw [popcount_add_mul_two_pow b 3 (2 ^ c * 3 + 4) hlt_b,
                hpop_c, (by decide : popcount 3 = 2)]
          have hlt_a : 2 ^ b * 3 + (2 ^ c * 3 + 4) < 2 ^ a := by
            have hpow : 2 ^ b * 4 ≤ 2 ^ a := by
              have h22 : (2 : Nat) ^ 2 = 4 := rfl
              rw [← h22, ← Nat.pow_add]
              exact pow_le_pow_exp_29d (b := 2) (by decide) hab2
            omega
          have heq : 3 * (2 ^ a + 2 ^ b + 2 ^ c + 1) + 1 =
              2 ^ a * 3 + (2 ^ b * 3 + (2 ^ c * 3 + 4)) := by omega
          rw [heq, popcount_add_mul_two_pow a 3 _ hlt_a,
              hpop_mid, (by decide : popcount 3 = 2)]
          decide

end CollatzLean
