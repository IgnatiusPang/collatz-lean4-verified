import CollatzLean.PopcountFour
import CollatzLean.PopcountThreeClassification
import CollatzLean.SyracuseRailElevenStep

namespace CollatzLean

/-!
# Phase 28D: Odd `popcount = 4` Classification (`1`-Step `≥ 5` or `9`-Step `∈ [9, 10]`) & `popcount = 3` `(3, 11)` Upgrade

Strengthens Phase 26D (`PopcountThreeClassification.lean`) and Phase 27D (`SyracuseRailElevenStep.lean`)
to discharge **every** `popcount = 3` and `popcount = 4` odd integer `z ≥ 33,554,433` cleanly for the
4-lag `(9/2)` popcount & `(11/2)` carry potential in Phase 28E:

1. **`odd_popcount_three_three_or_eleven_step`:**
   for EVERY odd `z ≥ 33,554,433` with `popcount z = 3`, proves
   **`7 ≤ popcount (iterSyracuse 3 z) ∨ 11 ≤ popcount (iterSyracuse 11 z)`**!
2. **`odd_popcount_four_one_or_nine_step`:**
   for EVERY odd `z ≥ 33,554,433` with `popcount z = 4`, classifies all `(a, b, c)` triples
   into:
   * Generic single-step jump **`5 ≤ popcount (syracuseStep z)`**, OR
   * The 7 exceptional modular families (`(b,c) ∈ {(3,1),(3,2),(4,2),(a-2,a-3),(a-1,1),(a-1,2),(a-1,a-2)}`),
     each climbing the `v₂ = 2` Syracuse rail to **`9 ≤ popcount (iterSyracuse 9 z) ≤ 10`**!
-/

private theorem pow_le_pow_exp_28d {b e1 e2 : Nat} (hb : 1 ≤ b) (h : e1 ≤ e2) : b ^ e1 ≤ b ^ e2 := by
  have hsplit : e2 = e1 + (e2 - e1) := by omega
  rw [hsplit, Nat.pow_add]
  have hpos : 1 ≤ b ^ (e2 - e1) := one_le_pow_pos b _ hb
  have hm := Nat.mul_le_mul_left (b ^ e1) hpos
  omega

private theorem oddPart_two_mul_28d (y : Nat) (hy : 1 ≤ y) : oddPart (2 * y) = oddPart y := by
  have hcond : 0 < 2 * y ∧ (2 * y) % 2 = 0 := ⟨by omega, by omega⟩
  rw [oddPart]
  simp only [hcond, and_self, ↓reduceDIte]
  have hdiv : (2 * y) / 2 = y := Nat.mul_div_cancel_left y (by decide)
  rw [hdiv]

private theorem oddPart_of_odd_28d (y : Nat) (hy : y % 2 = 1) : oddPart y = y := by
  rw [oddPart]
  split <;> omega

private theorem oddPart_two_pow_mul_28d (e u : Nat) (hu_pos : 1 ≤ u) (hu_odd : u % 2 = 1) :
    oddPart (2 ^ e * u) = u := by
  induction e with
  | zero =>
    rw [Nat.pow_zero, Nat.one_mul]
    exact oddPart_of_odd_28d u hu_odd
  | succ e ih =>
    have hpow : 2 ^ (e + 1) * u = 2 * (2 ^ e * u) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ e) 2, Nat.mul_assoc]
    have hpos : 1 ≤ 2 ^ e * u := Nat.mul_pos (one_le_pow_pos 2 e (by decide)) hu_pos
    rw [hpow, oddPart_two_mul_28d _ hpos, ih]

private theorem syracuseStep_two_pow_mul_28d (e u : Nat) (hu_pos : 1 ≤ u) (hu_odd : u % 2 = 1)
    (n : Nat) (h : 3 * n + 1 = 2 ^ e * u) : syracuseStep n = u := by
  dsimp [syracuseStep]
  rw [h]
  exact oddPart_two_pow_mul_28d e u hu_pos hu_odd

private theorem two_pow_odd_add_const_28d (e c r : Nat) (he : 1 ≤ e) (_hr : r % 2 = 1) :
    (2 ^ e * c + r) % 2 = 1 := by
  have hsp : e = (e - 1) + 1 := by omega
  rw [hsp, Nat.pow_succ, Nat.mul_comm (2 ^ (e - 1)) 2, Nat.mul_assoc]
  omega

private theorem hodd_sum_28d (e1 c1 e2 c2 : Nat) (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) :
    (2 ^ e1 * c1 + 2 ^ e2 * c2 + 1) % 2 = 1 := by
  have h1 : e1 = (e1 - 1) + 1 := by omega
  have h2 : e2 = (e2 - 1) + 1 := by omega
  rw [h1, h2, Nat.pow_succ, Nat.pow_succ,
      Nat.mul_comm (2 ^ (e1 - 1)) 2, Nat.mul_comm (2 ^ (e2 - 1)) 2,
      Nat.mul_assoc, Nat.mul_assoc]
  omega

/-! ### Section 1: Upgraded `popcount = 3` `(3, 11)` Dichotomy (`z ≥ 33,554,433`) -/

private theorem pop3_step3_of_gap3_28d (a b : Nat) (hb : 7 ≤ b) (hgap : a - b = 3) :
    popcount (iterSyracuse 3 (2 ^ a + 2 ^ b + 1)) = 7 := by
  have ha_sp : a = b + 3 := by omega
  have hsplit : 2 ^ a + 2 ^ b + 1 = 2 ^ b * 9 + 1 := by
    rw [ha_sp, Nat.pow_add]
    have h23 : (2 : Nat) ^ 3 = 8 := rfl
    rw [h23]; omega
  have hrail := (iterSyracuse_two_pow_mul_rail 3 b 9 (by decide) (by decide) (by omega)).2
  have h243 : popcount (3 ^ 3 * 9) + 1 = 7 := by decide
  rw [hsplit, hrail, h243]

private theorem pop3_step3_of_gap4_28d (a b : Nat) (hb : 7 ≤ b) (hgap : a - b = 4) :
    popcount (iterSyracuse 3 (2 ^ a + 2 ^ b + 1)) = 7 := by
  have ha_sp : a = b + 4 := by omega
  have hsplit : 2 ^ a + 2 ^ b + 1 = 2 ^ b * 17 + 1 := by
    rw [ha_sp, Nat.pow_add]
    have h24 : (2 : Nat) ^ 4 = 16 := rfl
    rw [h24]; omega
  have hrail := (iterSyracuse_two_pow_mul_rail 3 b 17 (by decide) (by decide) (by omega)).2
  have h459 : popcount (3 ^ 3 * 17) + 1 = 7 := by decide
  rw [hsplit, hrail, h459]

private theorem pop3_b1_step11_28d (a : Nat) (ha : 25 ≤ a) :
    popcount (iterSyracuse 11 (2 ^ a + 2 ^ 1 + 1)) = 14 := by
  let k := a - 25
  have ha_eq : a = k + 25 := by dsimp [k]; omega
  have hs1 : syracuseStep (2 ^ (k + 25) + 2 ^ 1 + 1) = 2 ^ (k + 24) * 3 + 5 := by
    apply syracuseStep_two_pow_mul_28d 1 _ (by omega)
      (two_pow_odd_add_const_28d (k + 24) 3 5 (by omega) (by decide))
    have hp : 2 ^ (k + 25) = 2 * 2 ^ (k + 24) := by
      rw [show k + 25 = 1 + (k + 24) by omega, Nat.pow_add]
    have h21 : (2 : Nat) ^ 1 = 2 := rfl
    rw [hp, h21]; omega
  have hs2 : syracuseStep (2 ^ (k + 24) * 3 + 5) = 2 ^ (k + 20) * 9 + 1 := by
    apply syracuseStep_two_pow_mul_28d 4 _ (by omega)
      (two_pow_odd_add_const_28d (k + 20) 9 1 (by omega) (by decide))
    have hp : 2 ^ (k + 24) = 16 * 2 ^ (k + 20) := by
      rw [show k + 24 = 4 + (k + 20) by omega, Nat.pow_add]
    have h24 : (2 : Nat) ^ 4 = 16 := rfl
    rw [hp, h24]; omega
  have hrail := (iterSyracuse_two_pow_mul_rail 9 (k + 20) 9 (by decide) (by decide) (by omega)).2
  have h19683 : popcount (3 ^ 9 * 9) + 1 = 14 := by decide
  have hit : iterSyracuse 11 (2 ^ a + 2 ^ 1 + 1) =
      iterSyracuse 9 (2 ^ (k + 20) * 9 + 1) := by
    rw [ha_eq]
    calc
      iterSyracuse 11 (2 ^ (k + 25) + 2 ^ 1 + 1)
          = iterSyracuse 9 (iterSyracuse 2 (2 ^ (k + 25) + 2 ^ 1 + 1)) :=
              iterSyracuse_add 2 9 _
      _ = iterSyracuse 9 (2 ^ (k + 20) * 9 + 1) := by simp only [iterSyracuse, hs1, hs2]
  rw [hit, hrail, h19683]

private theorem pop3_b2_step11_28d (a : Nat) (ha : 25 ≤ a) :
    popcount (iterSyracuse 11 (2 ^ a + 2 ^ 2 + 1)) = 14 := by
  let k := a - 25
  have ha_eq : a = k + 25 := by dsimp [k]; omega
  have hs1 : syracuseStep (2 ^ (k + 25) + 2 ^ 2 + 1) = 2 ^ (k + 21) * 3 + 1 := by
    apply syracuseStep_two_pow_mul_28d 4 _ (by omega)
      (two_pow_odd_add_const_28d (k + 21) 3 1 (by omega) (by decide))
    have hp : 2 ^ (k + 25) = 16 * 2 ^ (k + 21) := by
      rw [show k + 25 = 4 + (k + 21) by omega, Nat.pow_add]
    have h24 : (2 : Nat) ^ 4 = 16 := rfl
    rw [hp, h24]; omega
  have hrail := (iterSyracuse_two_pow_mul_rail 10 (k + 21) 3 (by decide) (by decide) (by omega)).2
  have h59049 : popcount (3 ^ 10 * 3) + 1 = 14 := by decide
  have hit : iterSyracuse 11 (2 ^ a + 2 ^ 2 + 1) =
      iterSyracuse 10 (2 ^ (k + 21) * 3 + 1) := by
    rw [ha_eq]
    calc
      iterSyracuse 11 (2 ^ (k + 25) + 2 ^ 2 + 1)
          = iterSyracuse 10 (iterSyracuse 1 (2 ^ (k + 25) + 2 ^ 2 + 1)) :=
              iterSyracuse_add 1 10 _
      _ = iterSyracuse 10 (2 ^ (k + 21) * 3 + 1) := by simp only [iterSyracuse, hs1]
  rw [hit, hrail, h59049]

private theorem pop3_b3_step11_28d (a : Nat) (ha : 25 ≤ a) :
    popcount (iterSyracuse 11 (2 ^ a + 2 ^ 3 + 1)) = 14 := by
  let k := a - 25
  have ha_eq : a = k + 25 := by dsimp [k]; omega
  have hs1 : syracuseStep (2 ^ (k + 25) + 2 ^ 3 + 1) = 2 ^ (k + 23) * 3 + 7 := by
    apply syracuseStep_two_pow_mul_28d 2 _ (by omega)
      (two_pow_odd_add_const_28d (k + 23) 3 7 (by omega) (by decide))
    have hp : 2 ^ (k + 25) = 4 * 2 ^ (k + 23) := by
      rw [show k + 25 = 2 + (k + 23) by omega, Nat.pow_add]
    have h22 : (2 : Nat) ^ 2 = 4 := rfl
    rw [hp, h22]; omega
  have hs2 : syracuseStep (2 ^ (k + 23) * 3 + 7) = 2 ^ (k + 22) * 9 + 11 := by
    apply syracuseStep_two_pow_mul_28d 1 _ (by omega)
      (two_pow_odd_add_const_28d (k + 22) 9 11 (by omega) (by decide))
    have hp : 2 ^ (k + 23) = 2 * 2 ^ (k + 22) := by
      rw [show k + 23 = 1 + (k + 22) by omega, Nat.pow_add]
    have h21 : (2 : Nat) ^ 1 = 2 := rfl
    rw [hp, h21]; omega
  have hs3 : syracuseStep (2 ^ (k + 22) * 9 + 11) = 2 ^ (k + 21) * 27 + 17 := by
    apply syracuseStep_two_pow_mul_28d 1 _ (by omega)
      (two_pow_odd_add_const_28d (k + 21) 27 17 (by omega) (by decide))
    have hp : 2 ^ (k + 22) = 2 * 2 ^ (k + 21) := by
      rw [show k + 22 = 1 + (k + 21) by omega, Nat.pow_add]
    have h21 : (2 : Nat) ^ 1 = 2 := rfl
    rw [hp, h21]; omega
  have hs4 : syracuseStep (2 ^ (k + 21) * 27 + 17) = 2 ^ (k + 19) * 81 + 13 := by
    apply syracuseStep_two_pow_mul_28d 2 _ (by omega)
      (two_pow_odd_add_const_28d (k + 19) 81 13 (by omega) (by decide))
    have hp : 2 ^ (k + 21) = 4 * 2 ^ (k + 19) := by
      rw [show k + 21 = 2 + (k + 19) by omega, Nat.pow_add]
    have h22 : (2 : Nat) ^ 2 = 4 := rfl
    rw [hp, h22]; omega
  have hs5 : syracuseStep (2 ^ (k + 19) * 81 + 13) = 2 ^ (k + 16) * 243 + 5 := by
    apply syracuseStep_two_pow_mul_28d 3 _ (by omega)
      (two_pow_odd_add_const_28d (k + 16) 243 5 (by omega) (by decide))
    have hp : 2 ^ (k + 19) = 8 * 2 ^ (k + 16) := by
      rw [show k + 19 = 3 + (k + 16) by omega, Nat.pow_add]
    have h23 : (2 : Nat) ^ 3 = 8 := rfl
    rw [hp, h23]; omega
  have hs6 : syracuseStep (2 ^ (k + 16) * 243 + 5) = 2 ^ (k + 12) * 729 + 1 := by
    apply syracuseStep_two_pow_mul_28d 4 _ (by omega)
      (two_pow_odd_add_const_28d (k + 12) 729 1 (by omega) (by decide))
    have hp : 2 ^ (k + 16) = 16 * 2 ^ (k + 12) := by
      rw [show k + 16 = 4 + (k + 12) by omega, Nat.pow_add]
    have h24 : (2 : Nat) ^ 4 = 16 := rfl
    rw [hp, h24]; omega
  have hrail := (iterSyracuse_two_pow_mul_rail 5 (k + 12) 729 (by decide) (by decide) (by omega)).2
  have h729 : popcount (3 ^ 5 * 729) + 1 = 14 := by decide
  have hit : iterSyracuse 11 (2 ^ a + 2 ^ 3 + 1) =
      iterSyracuse 5 (2 ^ (k + 12) * 729 + 1) := by
    rw [ha_eq]
    calc
      iterSyracuse 11 (2 ^ (k + 25) + 2 ^ 3 + 1)
          = iterSyracuse 5 (iterSyracuse 6 (2 ^ (k + 25) + 2 ^ 3 + 1)) :=
              iterSyracuse_add 6 5 _
      _ = iterSyracuse 5 (2 ^ (k + 12) * 729 + 1) := by
            simp only [iterSyracuse, hs1, hs2, hs3, hs4, hs5, hs6]
  rw [hit, hrail, h729]

private theorem pop3_b4_step11_28d (a : Nat) (ha : 25 ≤ a) :
    11 ≤ popcount (iterSyracuse 11 (2 ^ a + 2 ^ 4 + 1)) := by
  by_cases ha25 : a = 25
  · subst ha25
    have h1 : syracuseStep (2 ^ 25 + 2 ^ 4 + 1) = 25165837 := by
      apply syracuseStep_two_pow_mul_28d 2 25165837 (by decide) (by decide) _ (by decide)
    have h2 : syracuseStep 25165837 = 9437189 := by
      apply syracuseStep_two_pow_mul_28d 3 9437189 (by decide) (by decide) _ (by decide)
    have h3 : syracuseStep 9437189 = 2 ^ 16 * 27 + 1 := by
      apply syracuseStep_two_pow_mul_28d 4 (2 ^ 16 * 27 + 1) (by decide) (by decide) _ (by decide)
    have h3it : iterSyracuse 3 (2 ^ 25 + 2 ^ 4 + 1) = 2 ^ 16 * 27 + 1 := by
      simp only [iterSyracuse, h1, h2, h3]
    have hrail := (iterSyracuse_two_pow_mul_rail 7 16 27 (by decide) (by decide) (by decide)).1
    have h11 : syracuseStep (2 ^ (16 - 2 * 7) * (3 ^ 7 * 27) + 1) = 44287 := by
      apply syracuseStep_two_pow_mul_28d 4 44287 (by decide) (by decide) _ (by decide)
    have hit : iterSyracuse 11 (2 ^ 25 + 2 ^ 4 + 1) = 44287 := by
      rw [show (11 : Nat) = 10 + 1 by decide, iterSyracuse_add,
          show (10 : Nat) = 3 + 7 by decide, iterSyracuse_add]
      change syracuseStep (iterSyracuse 7 (iterSyracuse 3 (2 ^ 25 + 2 ^ 4 + 1))) = 44287
      rw [h3it, hrail, h11]
    rw [hit]
    decide
  · let k := a - 26
    have ha_eq : a = k + 26 := by dsimp [k]; omega
    have hs1 : syracuseStep (2 ^ (k + 26) + 2 ^ 4 + 1) = 2 ^ (k + 24) * 3 + 13 := by
      apply syracuseStep_two_pow_mul_28d 2 _ (by omega)
        (two_pow_odd_add_const_28d (k + 24) 3 13 (by omega) (by decide))
      have hp : 2 ^ (k + 26) = 4 * 2 ^ (k + 24) := by
        rw [show k + 26 = 2 + (k + 24) by omega, Nat.pow_add]
      have h22 : (2 : Nat) ^ 2 = 4 := rfl
      rw [hp, h22]; omega
    have hs2 : syracuseStep (2 ^ (k + 24) * 3 + 13) = 2 ^ (k + 21) * 9 + 5 := by
      apply syracuseStep_two_pow_mul_28d 3 _ (by omega)
        (two_pow_odd_add_const_28d (k + 21) 9 5 (by omega) (by decide))
      have hp : 2 ^ (k + 24) = 8 * 2 ^ (k + 21) := by
        rw [show k + 24 = 3 + (k + 21) by omega, Nat.pow_add]
      have h23 : (2 : Nat) ^ 3 = 8 := rfl
      rw [hp, h23]; omega
    have hs3 : syracuseStep (2 ^ (k + 21) * 9 + 5) = 2 ^ (k + 17) * 27 + 1 := by
      apply syracuseStep_two_pow_mul_28d 4 _ (by omega)
        (two_pow_odd_add_const_28d (k + 17) 27 1 (by omega) (by decide))
      have hp : 2 ^ (k + 21) = 16 * 2 ^ (k + 17) := by
        rw [show k + 21 = 4 + (k + 17) by omega, Nat.pow_add]
      have h24 : (2 : Nat) ^ 4 = 16 := rfl
      rw [hp, h24]; omega
    have hrail := (iterSyracuse_two_pow_mul_rail 8 (k + 17) 27 (by decide) (by decide) (by omega)).2
    have h27 : popcount (3 ^ 8 * 27) + 1 = 14 := by decide
    have hit : iterSyracuse 11 (2 ^ a + 2 ^ 4 + 1) =
        iterSyracuse 8 (2 ^ (k + 17) * 27 + 1) := by
      rw [ha_eq]
      calc
        iterSyracuse 11 (2 ^ (k + 26) + 2 ^ 4 + 1)
            = iterSyracuse 8 (iterSyracuse 3 (2 ^ (k + 26) + 2 ^ 4 + 1)) :=
                iterSyracuse_add 3 8 _
        _ = iterSyracuse 8 (2 ^ (k + 17) * 27 + 1) := by simp only [iterSyracuse, hs1, hs2, hs3]
    rw [hit, hrail, h27]
    decide

private theorem pop3_tail4_rail_28d (m : Nat) (hm : 2 ≤ m) :
    syracuseStep (2 ^ (m + 9) * 81 + 11) = 2 ^ (m + 8) * 243 + 17 ∧
    syracuseStep (2 ^ (m + 8) * 243 + 17) = 2 ^ (m + 6) * 729 + 13 ∧
    syracuseStep (2 ^ (m + 6) * 729 + 13) = 2 ^ (m + 3) * 2187 + 5 ∧
    syracuseStep (2 ^ (m + 3) * 2187 + 5) = 2 ^ (m - 1) * 6561 + 1 := by
  have h1 : syracuseStep (2 ^ (m + 9) * 81 + 11) = 2 ^ (m + 8) * 243 + 17 := by
    apply syracuseStep_two_pow_mul_28d 1 _ (by omega)
      (two_pow_odd_add_const_28d (m + 8) 243 17 (by omega) (by decide))
    have hp : 2 ^ (m + 9) = 2 * 2 ^ (m + 8) := by
      rw [show m + 9 = 1 + (m + 8) by omega, Nat.pow_add]
    have h21 : (2 : Nat) ^ 1 = 2 := rfl
    rw [hp, h21]; omega
  have h2 : syracuseStep (2 ^ (m + 8) * 243 + 17) = 2 ^ (m + 6) * 729 + 13 := by
    apply syracuseStep_two_pow_mul_28d 2 _ (by omega)
      (two_pow_odd_add_const_28d (m + 6) 729 13 (by omega) (by decide))
    have hp : 2 ^ (m + 8) = 4 * 2 ^ (m + 6) := by
      rw [show m + 8 = 2 + (m + 6) by omega, Nat.pow_add]
    have h22 : (2 : Nat) ^ 2 = 4 := rfl
    rw [hp, h22]; omega
  have h3 : syracuseStep (2 ^ (m + 6) * 729 + 13) = 2 ^ (m + 3) * 2187 + 5 := by
    apply syracuseStep_two_pow_mul_28d 3 _ (by omega)
      (two_pow_odd_add_const_28d (m + 3) 2187 5 (by omega) (by decide))
    have hp : 2 ^ (m + 6) = 8 * 2 ^ (m + 3) := by
      rw [show m + 6 = 3 + (m + 3) by omega, Nat.pow_add]
    have h23 : (2 : Nat) ^ 3 = 8 := rfl
    rw [hp, h23]; omega
  have h4 : syracuseStep (2 ^ (m + 3) * 2187 + 5) = 2 ^ (m - 1) * 6561 + 1 := by
    apply syracuseStep_two_pow_mul_28d 4 _ (by omega)
      (two_pow_odd_add_const_28d (m - 1) 6561 1 (by omega) (by decide))
    have h2m3 : 2 ^ (m + 3) = 16 * 2 ^ (m - 1) := by
      rw [show m + 3 = 4 + (m - 1) by omega, Nat.pow_add]
    have h24 : (2 : Nat) ^ 4 = 16 := rfl
    rw [h2m3, h24]
    omega
  exact ⟨h1, h2, h3, h4⟩

private theorem pop3_b5_step11_28d (a : Nat) (ha : 25 ≤ a) :
    popcount (iterSyracuse 11 (2 ^ a + 2 ^ 5 + 1)) = 14 := by
  let k := a - 25
  have ha_eq : a = k + 25 := by dsimp [k]; omega
  have hs1 : syracuseStep (2 ^ (k + 25) + 2 ^ 5 + 1) = 2 ^ (k + 23) * 3 + 25 := by
    apply syracuseStep_two_pow_mul_28d 2 _ (by omega)
      (two_pow_odd_add_const_28d (k + 23) 3 25 (by omega) (by decide))
    have hp : 2 ^ (k + 25) = 4 * 2 ^ (k + 23) := by
      rw [show k + 25 = 2 + (k + 23) by omega, Nat.pow_add]
    have h22 : (2 : Nat) ^ 2 = 4 := rfl
    rw [hp, h22]; omega
  have hs2 : syracuseStep (2 ^ (k + 23) * 3 + 25) = 2 ^ (k + 21) * 9 + 19 := by
    apply syracuseStep_two_pow_mul_28d 2 _ (by omega)
      (two_pow_odd_add_const_28d (k + 21) 9 19 (by omega) (by decide))
    have hp : 2 ^ (k + 23) = 4 * 2 ^ (k + 21) := by
      rw [show k + 23 = 2 + (k + 21) by omega, Nat.pow_add]
    have h22 : (2 : Nat) ^ 2 = 4 := rfl
    rw [hp, h22]; omega
  have hs3 : syracuseStep (2 ^ (k + 21) * 9 + 19) = 2 ^ (k + 20) * 27 + 29 := by
    apply syracuseStep_two_pow_mul_28d 1 _ (by omega)
      (two_pow_odd_add_const_28d (k + 20) 27 29 (by omega) (by decide))
    have hp : 2 ^ (k + 21) = 2 * 2 ^ (k + 20) := by
      rw [show k + 21 = 1 + (k + 20) by omega, Nat.pow_add]
    have h21 : (2 : Nat) ^ 1 = 2 := rfl
    rw [hp, h21]; omega
  have hs4 : syracuseStep (2 ^ (k + 20) * 27 + 29) = 2 ^ (k + 17) * 81 + 11 := by
    apply syracuseStep_two_pow_mul_28d 3 _ (by omega)
      (two_pow_odd_add_const_28d (k + 17) 81 11 (by omega) (by decide))
    have h20 : 2 ^ (k + 20) = 8 * 2 ^ (k + 17) := by
      rw [show k + 20 = 3 + (k + 17) by omega, Nat.pow_add]
    have h23 : (2 : Nat) ^ 3 = 8 := rfl
    rw [h20, h23]; omega
  obtain ⟨hs5, hs6, hs7, hs8⟩ := pop3_tail4_rail_28d (k + 8) (by omega)
  have hk17 : k + 8 + 9 = k + 17 := by omega
  have hk7 : k + 8 - 1 = k + 7 := by omega
  rw [hk17] at hs5
  rw [hk7] at hs8
  have hrail := (iterSyracuse_two_pow_mul_rail 3 (k + 7) 6561 (by decide) (by decide) (by omega)).2
  have h6561 : popcount (3 ^ 3 * 6561) + 1 = 14 := by decide
  have hit : iterSyracuse 11 (2 ^ a + 2 ^ 5 + 1) =
      iterSyracuse 3 (2 ^ (k + 7) * 6561 + 1) := by
    rw [ha_eq]
    calc
      iterSyracuse 11 (2 ^ (k + 25) + 2 ^ 5 + 1)
          = iterSyracuse 3 (iterSyracuse 8 (2 ^ (k + 25) + 2 ^ 5 + 1)) :=
              iterSyracuse_add 8 3 _
      _ = iterSyracuse 3 (2 ^ (k + 7) * 6561 + 1) := by
            simp only [iterSyracuse, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8]
  rw [hit, hrail, h6561]

private theorem pop3_b6_step11_28d (a : Nat) (ha : 25 ≤ a) :
    11 ≤ popcount (iterSyracuse 11 (2 ^ a + 2 ^ 6 + 1)) := by
  by_cases ha25 : a = 25
  · subst ha25
    have h1 : syracuseStep (2 ^ 25 + 2 ^ 6 + 1) = 25165873 := by
      apply syracuseStep_two_pow_mul_28d 2 25165873 (by decide) (by decide) _ (by decide)
    have h2 : syracuseStep 25165873 = 18874405 := by
      apply syracuseStep_two_pow_mul_28d 2 18874405 (by decide) (by decide) _ (by decide)
    have h3 : syracuseStep 18874405 = 3538951 := by
      apply syracuseStep_two_pow_mul_28d 4 3538951 (by decide) (by decide) _ (by decide)
    have h4 : syracuseStep 3538951 = 5308427 := by
      apply syracuseStep_two_pow_mul_28d 1 5308427 (by decide) (by decide) _ (by decide)
    have h5 : syracuseStep 5308427 = 7962641 := by
      apply syracuseStep_two_pow_mul_28d 1 7962641 (by decide) (by decide) _ (by decide)
    have h6 : syracuseStep 7962641 = 5971981 := by
      apply syracuseStep_two_pow_mul_28d 2 5971981 (by decide) (by decide) _ (by decide)
    have h7 : syracuseStep 5971981 = 2239493 := by
      apply syracuseStep_two_pow_mul_28d 3 2239493 (by decide) (by decide) _ (by decide)
    have h8 : syracuseStep 2239493 = 2 ^ 6 * 6561 + 1 := by
      apply syracuseStep_two_pow_mul_28d 4 (2 ^ 6 * 6561 + 1) (by decide) (by decide) _ (by decide)
    have h8it : iterSyracuse 8 (2 ^ 25 + 2 ^ 6 + 1) = 2 ^ 6 * 6561 + 1 := by
      simp only [iterSyracuse, h1, h2, h3, h4, h5, h6, h7, h8]
    have hrail := (iterSyracuse_two_pow_mul_rail 2 6 6561 (by decide) (by decide) (by decide)).1
    have h11 : syracuseStep (2 ^ (6 - 2 * 2) * (3 ^ 2 * 6561) + 1) = 44287 := by
      apply syracuseStep_two_pow_mul_28d 4 44287 (by decide) (by decide) _ (by decide)
    have hit : iterSyracuse 11 (2 ^ 25 + 2 ^ 6 + 1) = 44287 := by
      rw [show (11 : Nat) = 10 + 1 by decide, iterSyracuse_add,
          show (10 : Nat) = 8 + 2 by decide, iterSyracuse_add]
      change syracuseStep (iterSyracuse 2 (iterSyracuse 8 (2 ^ 25 + 2 ^ 6 + 1))) = 44287
      rw [h8it, hrail, h11]
    rw [hit]
    decide
  · let k := a - 26
    have ha_eq : a = k + 26 := by dsimp [k]; omega
    have hs1 : syracuseStep (2 ^ (k + 26) + 2 ^ 6 + 1) = 2 ^ (k + 24) * 3 + 49 := by
      apply syracuseStep_two_pow_mul_28d 2 _ (by omega)
        (two_pow_odd_add_const_28d (k + 24) 3 49 (by omega) (by decide))
      have hp : 2 ^ (k + 26) = 4 * 2 ^ (k + 24) := by
        rw [show k + 26 = 2 + (k + 24) by omega, Nat.pow_add]
      have h22 : (2 : Nat) ^ 2 = 4 := rfl
      rw [hp, h22]; omega
    have hs2 : syracuseStep (2 ^ (k + 24) * 3 + 49) = 2 ^ (k + 22) * 9 + 37 := by
      apply syracuseStep_two_pow_mul_28d 2 _ (by omega)
        (two_pow_odd_add_const_28d (k + 22) 9 37 (by omega) (by decide))
      have hp : 2 ^ (k + 24) = 4 * 2 ^ (k + 22) := by
        rw [show k + 24 = 2 + (k + 22) by omega, Nat.pow_add]
      have h22 : (2 : Nat) ^ 2 = 4 := rfl
      rw [hp, h22]; omega
    have hs3 : syracuseStep (2 ^ (k + 22) * 9 + 37) = 2 ^ (k + 18) * 27 + 7 := by
      apply syracuseStep_two_pow_mul_28d 4 _ (by omega)
        (two_pow_odd_add_const_28d (k + 18) 27 7 (by omega) (by decide))
      have hp : 2 ^ (k + 22) = 16 * 2 ^ (k + 18) := by
        rw [show k + 22 = 4 + (k + 18) by omega, Nat.pow_add]
      have h24 : (2 : Nat) ^ 4 = 16 := rfl
      rw [hp, h24]; omega
    have hs4 : syracuseStep (2 ^ (k + 18) * 27 + 7) = 2 ^ (k + 17) * 81 + 11 := by
      apply syracuseStep_two_pow_mul_28d 1 _ (by omega)
        (two_pow_odd_add_const_28d (k + 17) 81 11 (by omega) (by decide))
      have h18 : 2 ^ (k + 18) = 2 * 2 ^ (k + 17) := by
        rw [show k + 18 = 1 + (k + 17) by omega, Nat.pow_add]
      have h21 : (2 : Nat) ^ 1 = 2 := rfl
      rw [h18, h21]; omega
    obtain ⟨hs5, hs6, hs7, hs8⟩ := pop3_tail4_rail_28d (k + 8) (by omega)
    have hk17 : k + 8 + 9 = k + 17 := by omega
    have hk7 : k + 8 - 1 = k + 7 := by omega
    rw [hk17] at hs5
    rw [hk7] at hs8
    have hrail := (iterSyracuse_two_pow_mul_rail 3 (k + 7) 6561 (by decide) (by decide) (by omega)).2
    have h6561 : popcount (3 ^ 3 * 6561) + 1 = 14 := by decide
    have hit : iterSyracuse 11 (2 ^ a + 2 ^ 6 + 1) =
        iterSyracuse 3 (2 ^ (k + 7) * 6561 + 1) := by
      rw [ha_eq]
      calc
        iterSyracuse 11 (2 ^ (k + 26) + 2 ^ 6 + 1)
            = iterSyracuse 3 (iterSyracuse 8 (2 ^ (k + 26) + 2 ^ 6 + 1)) :=
                iterSyracuse_add 8 3 _
        _ = iterSyracuse 3 (2 ^ (k + 7) * 6561 + 1) := by
              simp only [iterSyracuse, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8]
    rw [hit, hrail, h6561]
    decide

/-- Upgraded Global `popcount = 3` `(3, 11)` Dichotomy Above `2^25 = 33,554,432`:
    for every odd `z ≥ 33,554,433` with `popcount z = 3`, either
    `7 ≤ popcount (iterSyracuse 3 z)` OR `11 ≤ popcount (iterSyracuse 11 z)`. -/
theorem odd_popcount_three_three_or_eleven_step (z : Nat) (hz : 33554433 ≤ z)
    (hodd : z % 2 = 1) (hpop : popcount z = 3) :
    7 ≤ popcount (iterSyracuse 3 z) ∨ 11 ≤ popcount (iterSyracuse 11 z) := by
  obtain ⟨a, b, hb1, hba, hz_eq⟩ := popcount_eq_three_odd z hodd hpop
  have ha25 : 25 ≤ a := by
    rcases Nat.lt_or_ge a 25 with hlt | hge
    · exfalso
      have ha_pow : 2 ^ a ≤ 16777216 := by
        have := pow_le_pow_exp_28d (b := 2) (by decide) (by omega : a ≤ 24)
        have h224 : (2 : Nat) ^ 24 = 16777216 := by decide
        omega
      have hb_pow : 2 ^ b ≤ 8388608 := by
        have := pow_le_pow_exp_28d (b := 2) (by decide) (by omega : b ≤ 23)
        have h223 : (2 : Nat) ^ 23 = 8388608 := by decide
        omega
      omega
    · exact hge
  rw [hz_eq]
  by_cases hb6 : b ≤ 6
  · right
    rcases (show b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · rw [pop3_b1_step11_28d a ha25]; decide
    · rw [pop3_b2_step11_28d a ha25]; decide
    · rw [pop3_b3_step11_28d a ha25]; decide
    · exact pop3_b4_step11_28d a ha25
    · rw [pop3_b5_step11_28d a ha25]; decide
    · exact pop3_b6_step11_28d a ha25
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
              have := pow_le_pow_exp_28d (b := 2) (by decide) (by omega : b ≤ 22)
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
        rw [hsplit, hrail, h5]
        decide
      · left
        by_cases hg3 : a - b = 3
        · rw [pop3_step3_of_gap3_28d a b hb7 hg3]
          decide
        · by_cases hg4 : a - b = 4
          · rw [pop3_step3_of_gap4_28d a b hb7 hg4]
            decide
          · have hg5 : 5 ≤ a - b := by omega
            rw [(iterSyracuse_three_popcount_three_generic a b hb7 hg5).2]
            decide

/-! ### Section 2: Complete Symbolic `popcount = 4` Classification (`z ≥ 33,554,433`) -/

private theorem pop4_exc_b3_c1_28d (a : Nat) (ha : 25 ≤ a) :
    popcount (iterSyracuse 9 (2 ^ a + 2 ^ 3 + 2 ^ 1 + 1)) = 9 := by
  let k := a - 25
  have ha_eq : a = k + 25 := by dsimp [k]; omega
  have hs1 : syracuseStep (2 ^ (k + 25) + 2 ^ 3 + 2 ^ 1 + 1) = 2 ^ (k + 24) * 3 + 17 := by
    apply syracuseStep_two_pow_mul_28d 1 _ (by omega)
      (two_pow_odd_add_const_28d (k + 24) 3 17 (by omega) (by decide))
    have hp : 2 ^ (k + 25) = 2 * 2 ^ (k + 24) := by
      rw [show k + 25 = 1 + (k + 24) by omega, Nat.pow_add]
    have h21 : (2 : Nat) ^ 1 = 2 := rfl
    rw [hp, h21]; omega
  have hs2 : syracuseStep (2 ^ (k + 24) * 3 + 17) = 2 ^ (k + 22) * 9 + 13 := by
    apply syracuseStep_two_pow_mul_28d 2 _ (by omega)
      (two_pow_odd_add_const_28d (k + 22) 9 13 (by omega) (by decide))
    have hp : 2 ^ (k + 24) = 4 * 2 ^ (k + 22) := by
      rw [show k + 24 = 2 + (k + 22) by omega, Nat.pow_add]
    have h22 : (2 : Nat) ^ 2 = 4 := rfl
    rw [hp, h22]; omega
  have hs3 : syracuseStep (2 ^ (k + 22) * 9 + 13) = 2 ^ (k + 19) * 27 + 5 := by
    apply syracuseStep_two_pow_mul_28d 3 _ (by omega)
      (two_pow_odd_add_const_28d (k + 19) 27 5 (by omega) (by decide))
    have hp : 2 ^ (k + 22) = 8 * 2 ^ (k + 19) := by
      rw [show k + 22 = 3 + (k + 19) by omega, Nat.pow_add]
    have h23 : (2 : Nat) ^ 3 = 8 := rfl
    rw [hp, h23]; omega
  have hs4 : syracuseStep (2 ^ (k + 19) * 27 + 5) = 2 ^ (k + 15) * 81 + 1 := by
    apply syracuseStep_two_pow_mul_28d 4 _ (by omega)
      (two_pow_odd_add_const_28d (k + 15) 81 1 (by omega) (by decide))
    have hp : 2 ^ (k + 19) = 16 * 2 ^ (k + 15) := by
      rw [show k + 19 = 4 + (k + 15) by omega, Nat.pow_add]
    have h24 : (2 : Nat) ^ 4 = 16 := rfl
    rw [hp, h24]; omega
  have hrail := (iterSyracuse_two_pow_mul_rail 5 (k + 15) 81 (by decide) (by decide) (by omega)).2
  have h81 : popcount (3 ^ 5 * 81) + 1 = 9 := by decide
  have hit : iterSyracuse 9 (2 ^ a + 2 ^ 3 + 2 ^ 1 + 1) =
      iterSyracuse 5 (2 ^ (k + 15) * 81 + 1) := by
    rw [ha_eq]
    calc
      iterSyracuse 9 (2 ^ (k + 25) + 2 ^ 3 + 2 ^ 1 + 1)
          = iterSyracuse 5 (iterSyracuse 4 (2 ^ (k + 25) + 2 ^ 3 + 2 ^ 1 + 1)) :=
              iterSyracuse_add 4 5 _
      _ = iterSyracuse 5 (2 ^ (k + 15) * 81 + 1) := by simp only [iterSyracuse, hs1, hs2, hs3, hs4]
  rw [hit, hrail, h81]

private theorem pop4_exc_b3_c2_28d (a : Nat) (ha : 25 ≤ a) :
    popcount (iterSyracuse 9 (2 ^ a + 2 ^ 3 + 2 ^ 2 + 1)) = 9 := by
  let k := a - 25
  have ha_eq : a = k + 25 := by dsimp [k]; omega
  have hs1 : syracuseStep (2 ^ (k + 25) + 2 ^ 3 + 2 ^ 2 + 1) = 2 ^ (k + 22) * 3 + 5 := by
    apply syracuseStep_two_pow_mul_28d 3 _ (by omega)
      (two_pow_odd_add_const_28d (k + 22) 3 5 (by omega) (by decide))
    have hp : 2 ^ (k + 25) = 8 * 2 ^ (k + 22) := by
      rw [show k + 25 = 3 + (k + 22) by omega, Nat.pow_add]
    have h23 : (2 : Nat) ^ 3 = 8 := rfl
    rw [hp, h23]; omega
  have hs2 : syracuseStep (2 ^ (k + 22) * 3 + 5) = 2 ^ (k + 18) * 9 + 1 := by
    apply syracuseStep_two_pow_mul_28d 4 _ (by omega)
      (two_pow_odd_add_const_28d (k + 18) 9 1 (by omega) (by decide))
    have hp : 2 ^ (k + 22) = 16 * 2 ^ (k + 18) := by
      rw [show k + 22 = 4 + (k + 18) by omega, Nat.pow_add]
    have h24 : (2 : Nat) ^ 4 = 16 := rfl
    rw [hp, h24]; omega
  have hrail := (iterSyracuse_two_pow_mul_rail 7 (k + 18) 9 (by decide) (by decide) (by omega)).2
  have h9 : popcount (3 ^ 7 * 9) + 1 = 9 := by decide
  have hit : iterSyracuse 9 (2 ^ a + 2 ^ 3 + 2 ^ 2 + 1) =
      iterSyracuse 7 (2 ^ (k + 18) * 9 + 1) := by
    rw [ha_eq]
    calc
      iterSyracuse 9 (2 ^ (k + 25) + 2 ^ 3 + 2 ^ 2 + 1)
          = iterSyracuse 7 (iterSyracuse 2 (2 ^ (k + 25) + 2 ^ 3 + 2 ^ 2 + 1)) :=
              iterSyracuse_add 2 7 _
      _ = iterSyracuse 7 (2 ^ (k + 18) * 9 + 1) := by simp only [iterSyracuse, hs1, hs2]
  rw [hit, hrail, h9]

private theorem pop4_exc_b4_c2_28d (a : Nat) (ha : 25 ≤ a) :
    popcount (iterSyracuse 9 (2 ^ a + 2 ^ 4 + 2 ^ 2 + 1)) = 9 := by
  let k := a - 25
  have ha_eq : a = k + 25 := by dsimp [k]; omega
  have hs1 : syracuseStep (2 ^ (k + 25) + 2 ^ 4 + 2 ^ 2 + 1) = 2 ^ (k + 19) * 3 + 1 := by
    apply syracuseStep_two_pow_mul_28d 6 _ (by omega)
      (two_pow_odd_add_const_28d (k + 19) 3 1 (by omega) (by decide))
    have hp : 2 ^ (k + 25) = 64 * 2 ^ (k + 19) := by
      rw [show k + 25 = 6 + (k + 19) by omega, Nat.pow_add]
    have h26 : (2 : Nat) ^ 6 = 64 := rfl
    rw [hp, h26]; omega
  have hrail := (iterSyracuse_two_pow_mul_rail 8 (k + 19) 3 (by decide) (by decide) (by omega)).2
  have h3 : popcount (3 ^ 8 * 3) + 1 = 9 := by decide
  have hit : iterSyracuse 9 (2 ^ a + 2 ^ 4 + 2 ^ 2 + 1) =
      iterSyracuse 8 (2 ^ (k + 19) * 3 + 1) := by
    rw [ha_eq]
    calc
      iterSyracuse 9 (2 ^ (k + 25) + 2 ^ 4 + 2 ^ 2 + 1)
          = iterSyracuse 8 (iterSyracuse 1 (2 ^ (k + 25) + 2 ^ 4 + 2 ^ 2 + 1)) :=
              iterSyracuse_add 1 8 _
      _ = iterSyracuse 8 (2 ^ (k + 19) * 3 + 1) := by simp only [iterSyracuse, hs1]
  rw [hit, hrail, h3]

private theorem pop4_exc_am1_c1_28d (a : Nat) (ha : 25 ≤ a) :
    popcount (iterSyracuse 9 (2 ^ a + 2 ^ (a - 1) + 2 ^ 1 + 1)) = 10 := by
  let k := a - 25
  have ha_eq : a = k + 25 := by dsimp [k]; omega
  have ham1 : a - 1 = k + 24 := by dsimp [k]; omega
  have hs1 : syracuseStep (2 ^ (k + 25) + 2 ^ (k + 24) + 2 ^ 1 + 1) = 2 ^ (k + 23) * 9 + 5 := by
    apply syracuseStep_two_pow_mul_28d 1 _ (by omega)
      (two_pow_odd_add_const_28d (k + 23) 9 5 (by omega) (by decide))
    have hp1 : 2 ^ (k + 25) = 4 * 2 ^ (k + 23) := by
      rw [show k + 25 = 2 + (k + 23) by omega, Nat.pow_add]
    have hp2 : 2 ^ (k + 24) = 2 * 2 ^ (k + 23) := by
      rw [show k + 24 = 1 + (k + 23) by omega, Nat.pow_add]
    rw [hp1, hp2]; omega
  have hs2 : syracuseStep (2 ^ (k + 23) * 9 + 5) = 2 ^ (k + 19) * 27 + 1 := by
    apply syracuseStep_two_pow_mul_28d 4 _ (by omega)
      (two_pow_odd_add_const_28d (k + 19) 27 1 (by omega) (by decide))
    have hp : 2 ^ (k + 23) = 16 * 2 ^ (k + 19) := by
      rw [show k + 23 = 4 + (k + 19) by omega, Nat.pow_add]
    have h24 : (2 : Nat) ^ 4 = 16 := rfl
    rw [hp, h24]; omega
  have hrail := (iterSyracuse_two_pow_mul_rail 7 (k + 19) 27 (by decide) (by decide) (by omega)).2
  have h27 : popcount (3 ^ 7 * 27) + 1 = 10 := by decide
  have hit : iterSyracuse 9 (2 ^ a + 2 ^ (a - 1) + 2 ^ 1 + 1) =
      iterSyracuse 7 (2 ^ (k + 19) * 27 + 1) := by
    rw [ham1, ha_eq]
    calc
      iterSyracuse 9 (2 ^ (k + 25) + 2 ^ (k + 24) + 2 ^ 1 + 1)
          = iterSyracuse 7 (iterSyracuse 2 (2 ^ (k + 25) + 2 ^ (k + 24) + 2 ^ 1 + 1)) :=
              iterSyracuse_add 2 7 _
      _ = iterSyracuse 7 (2 ^ (k + 19) * 27 + 1) := by simp only [iterSyracuse, hs1, hs2]
  rw [hit, hrail, h27]

private theorem pop4_exc_am1_c2_28d (a : Nat) (ha : 25 ≤ a) :
    popcount (iterSyracuse 9 (2 ^ a + 2 ^ (a - 1) + 2 ^ 2 + 1)) = 10 := by
  let k := a - 25
  have ha_eq : a = k + 25 := by dsimp [k]; omega
  have ham1 : a - 1 = k + 24 := by dsimp [k]; omega
  have hs1 : syracuseStep (2 ^ (k + 25) + 2 ^ (k + 24) + 2 ^ 2 + 1) = 2 ^ (k + 20) * 9 + 1 := by
    apply syracuseStep_two_pow_mul_28d 4 _ (by omega)
      (two_pow_odd_add_const_28d (k + 20) 9 1 (by omega) (by decide))
    have hp1 : 2 ^ (k + 25) = 32 * 2 ^ (k + 20) := by
      rw [show k + 25 = 5 + (k + 20) by omega, Nat.pow_add]
    have hp2 : 2 ^ (k + 24) = 16 * 2 ^ (k + 20) := by
      rw [show k + 24 = 4 + (k + 20) by omega, Nat.pow_add]
    rw [hp1, hp2]; omega
  have hrail := (iterSyracuse_two_pow_mul_rail 8 (k + 20) 9 (by decide) (by decide) (by omega)).2
  have h9 : popcount (3 ^ 8 * 9) + 1 = 10 := by decide
  have hit : iterSyracuse 9 (2 ^ a + 2 ^ (a - 1) + 2 ^ 2 + 1) =
      iterSyracuse 8 (2 ^ (k + 20) * 9 + 1) := by
    rw [ham1, ha_eq]
    calc
      iterSyracuse 9 (2 ^ (k + 25) + 2 ^ (k + 24) + 2 ^ 2 + 1)
          = iterSyracuse 8 (iterSyracuse 1 (2 ^ (k + 25) + 2 ^ (k + 24) + 2 ^ 2 + 1)) :=
              iterSyracuse_add 1 8 _
      _ = iterSyracuse 8 (2 ^ (k + 20) * 9 + 1) := by simp only [iterSyracuse, hs1]
  rw [hit, hrail, h9]

/-- Upgraded Global `popcount = 4` Classification Above `2^25 = 33,554,432`:
    for every odd `z ≥ 33,554,433` with `popcount z = 4`, either
    `5 ≤ popcount (syracuseStep z)` (generic single-step expansion), OR
    `9 ≤ popcount (iterSyracuse 9 z) ∧ popcount (iterSyracuse 9 z) ≤ 10` (all 7 exceptional families). -/
theorem odd_popcount_four_one_or_nine_step (z : Nat) (hz : 33554433 ≤ z)
    (hodd : z % 2 = 1) (hpop : popcount z = 4) :
    5 ≤ popcount (syracuseStep z) ∨
    (9 ≤ popcount (iterSyracuse 9 z) ∧ popcount (iterSyracuse 9 z) ≤ 10) := by
  obtain ⟨a, b, c, hc1, hcb, hba, hz_eq⟩ := popcount_eq_four_odd z hodd hpop
  have ha25 : 25 ≤ a := by
    rcases Nat.lt_or_ge a 25 with hlt | hge
    · exfalso
      have ha_pow : 2 ^ a ≤ 16777216 := by
        have := pow_le_pow_exp_28d (b := 2) (by decide) (by omega : a ≤ 24)
        have h224 : (2 : Nat) ^ 24 = 16777216 := by decide
        omega
      have hb_pow : 2 ^ b ≤ 8388608 := by
        have := pow_le_pow_exp_28d (b := 2) (by decide) (by omega : b ≤ 23)
        have h223 : (2 : Nat) ^ 23 = 8388608 := by decide
        omega
      have hc_pow : 2 ^ c ≤ 4194304 := by
        have := pow_le_pow_exp_28d (b := 2) (by decide) (by omega : c ≤ 22)
        have h222 : (2 : Nat) ^ 22 = 4194304 := by decide
        omega
      omega
    · exact hge
  have hsyr_pop : popcount (syracuseStep z) = popcount (3 * z + 1) := by
    dsimp [syracuseStep]
    exact popcount_oddPart (3 * z + 1)
  rw [hz_eq] at hsyr_pop ⊢
  by_cases hc_eq1 : c = 1
  · subst hc_eq1
    by_cases hb2 : b = 2
    · subst hb2
      left
      rw [hsyr_pop]
      have heq : 3 * (2 ^ a + 2 ^ 2 + 2 ^ 1 + 1) + 1 = 2 ^ a * 3 + 22 := by
        have h22 : (2 : Nat) ^ 2 = 4 := rfl
        have h21 : (2 : Nat) ^ 1 = 2 := rfl
        rw [h22, h21]; omega
      have ha_gt : 22 < 2 ^ a := by
        have := pow_le_pow_exp_28d (b := 2) (by decide) ha25
        have h225 : (2 : Nat) ^ 25 = 33554432 := by decide
        omega
      rw [heq, popcount_add_mul_two_pow a 3 22 ha_gt, (by decide : popcount 3 = 2), (by decide : popcount 22 = 3)]
      decide
    · by_cases hb3 : b = 3
      · subst hb3
        right
        rw [pop4_exc_b3_c1_28d a ha25]
        omega
      · by_cases hb_am1 : b = a - 1
        · subst hb_am1
          right
          rw [pop4_exc_am1_c1_28d a ha25]
          omega
        · left
          rw [hsyr_pop]
          have hb4 : 4 ≤ b := by omega
          have hba2 : b + 2 ≤ a := by omega
          have h2b_gt10 : 10 < 2 ^ b := by
            have := pow_le_pow_exp_28d (b := 2) (by decide) hb4
            have h24 : (2 : Nat) ^ 4 = 16 := rfl
            omega
          have hpop_mid : popcount (2 ^ b * 3 + 10) = 4 := by
            rw [popcount_add_mul_two_pow b 3 10 h2b_gt10, (by decide : popcount 3 = 2), (by decide : popcount 10 = 2)]
          have hlt_a : 2 ^ b * 3 + 10 < 2 ^ a := by
            have hpow : 2 ^ b * 4 ≤ 2 ^ a := by
              have h22 : (2 : Nat) ^ 2 = 4 := rfl
              rw [← h22, ← Nat.pow_add]
              exact pow_le_pow_exp_28d (b := 2) (by decide) hba2
            omega
          have heq : 3 * (2 ^ a + 2 ^ b + 2 ^ 1 + 1) + 1 = 2 ^ a * 3 + (2 ^ b * 3 + 10) := by
            have h21 : (2 : Nat) ^ 1 = 2 := rfl
            rw [h21]; omega
          rw [heq, popcount_add_mul_two_pow a 3 (2 ^ b * 3 + 10) hlt_a, hpop_mid, (by decide : popcount 3 = 2)]
          decide
  · by_cases hc_eq2 : c = 2
    · subst hc_eq2
      by_cases hb3 : b = 3
      · subst hb3
        right
        rw [pop4_exc_b3_c2_28d a ha25]
        omega
      · by_cases hb4 : b = 4
        · subst hb4
          right
          rw [pop4_exc_b4_c2_28d a ha25]
          omega
        · by_cases hb_am1 : b = a - 1
          · subst hb_am1
            right
            rw [pop4_exc_am1_c2_28d a ha25]
            omega
          · left
            rw [hsyr_pop]
            have hb5 : 5 ≤ b := by omega
            have hba2 : b + 2 ≤ a := by omega
            have h2b_gt16 : 16 < 2 ^ b := by
              have := pow_le_pow_exp_28d (b := 2) (by decide) hb5
              have h25 : (2 : Nat) ^ 5 = 32 := rfl
              omega
            have hpop_mid : popcount (2 ^ b * 3 + 16) = 3 := by
              rw [popcount_add_mul_two_pow b 3 16 h2b_gt16, (by decide : popcount 3 = 2), (by decide : popcount 16 = 1)]
            have hlt_a : 2 ^ b * 3 + 16 < 2 ^ a := by
              have hpow : 2 ^ b * 4 ≤ 2 ^ a := by
                have h22 : (2 : Nat) ^ 2 = 4 := rfl
                rw [← h22, ← Nat.pow_add]
                exact pow_le_pow_exp_28d (b := 2) (by decide) hba2
              omega
            have heq : 3 * (2 ^ a + 2 ^ b + 2 ^ 2 + 1) + 1 = 2 ^ a * 3 + (2 ^ b * 3 + 16) := by
              have h22 : (2 : Nat) ^ 2 = 4 := rfl
              rw [h22]; omega
            rw [heq, popcount_add_mul_two_pow a 3 (2 ^ b * 3 + 16) hlt_a, hpop_mid, (by decide : popcount 3 = 2)]
            decide
    · have hc3 : 3 ≤ c := by omega
      have h2c_gt4 : 4 < 2 ^ c := by
        have := pow_le_pow_exp_28d (b := 2) (by decide) hc3
        have h23 : (2 : Nat) ^ 3 = 8 := rfl
        omega
      have hpop_c : popcount (2 ^ c * 3 + 4) = 3 := by
        rw [popcount_add_mul_two_pow c 3 4 h2c_gt4, (by decide : popcount 3 = 2), (by decide : popcount 4 = 1)]
      by_cases hbc_eq1 : b = c + 1
      · by_cases ha_eq2 : a = c + 2
        · right
          have hsplit : 2 ^ a + 2 ^ b + 2 ^ c + 1 = 2 ^ c * 7 + 1 := by
            rw [ha_eq2, hbc_eq1, Nat.pow_add, Nat.pow_add]
            have h22 : (2 : Nat) ^ 2 = 4 := rfl
            have h21 : (2 : Nat) ^ 1 = 2 := rfl
            rw [h22, h21]; omega
          have hrail := (iterSyracuse_two_pow_mul_rail 9 c 7 (by decide) (by decide) (by omega)).2
          have h7 : popcount (3 ^ 9 * 7) + 1 = 9 := by decide
          rw [hsplit, hrail, h7]
          omega
        · by_cases ha_eq3 : a = c + 3
          · right
            have hsplit : 2 ^ a + 2 ^ b + 2 ^ c + 1 = 2 ^ c * 11 + 1 := by
              rw [ha_eq3, hbc_eq1, Nat.pow_add, Nat.pow_add]
              have h23 : (2 : Nat) ^ 3 = 8 := rfl
              have h21 : (2 : Nat) ^ 1 = 2 := rfl
              rw [h23, h21]; omega
            have hrail := (iterSyracuse_two_pow_mul_rail 9 c 11 (by decide) (by decide) (by omega)).2
            have h11 : popcount (3 ^ 9 * 11) + 1 = 10 := by decide
            rw [hsplit, hrail, h11]
            omega
          · left
            rw [hsyr_pop]
            have ha_ge4 : c + 4 ≤ a := by omega
            have hlt_a : 2 ^ c * 9 + 4 < 2 ^ a := by
              have hpow : 2 ^ c * 16 ≤ 2 ^ a := by
                have h24 : (2 : Nat) ^ 4 = 16 := rfl
                rw [← h24, ← Nat.pow_add]
                exact pow_le_pow_exp_28d (b := 2) (by decide) ha_ge4
              omega
            have heq : 3 * (2 ^ a + 2 ^ b + 2 ^ c + 1) + 1 = 2 ^ a * 3 + (2 ^ c * 9 + 4) := by
              rw [hbc_eq1, Nat.pow_add]
              have h21 : (2 : Nat) ^ 1 = 2 := rfl
              rw [h21]; omega
            have hpop_mid : popcount (2 ^ c * 9 + 4) = 3 := by
              rw [popcount_add_mul_two_pow c 9 4 h2c_gt4, (by decide : popcount 9 = 2), (by decide : popcount 4 = 1)]
            rw [heq, popcount_add_mul_two_pow a 3 (2 ^ c * 9 + 4) hlt_a, hpop_mid, (by decide : popcount 3 = 2)]
            decide
      · have hbc2 : c + 2 ≤ b := by omega
        have hlt_b : 2 ^ c * 3 + 4 < 2 ^ b := by
          have hpow : 2 ^ c * 4 ≤ 2 ^ b := by
            have h22 : (2 : Nat) ^ 2 = 4 := rfl
            rw [← h22, ← Nat.pow_add]
            exact pow_le_pow_exp_28d (b := 2) (by decide) hbc2
          omega
        left
        rw [hsyr_pop]
        by_cases hab_eq1 : a = b + 1
        · have heq : 3 * (2 ^ a + 2 ^ b + 2 ^ c + 1) + 1 = 2 ^ b * 9 + (2 ^ c * 3 + 4) := by
            rw [hab_eq1, Nat.pow_add]
            have h21 : (2 : Nat) ^ 1 = 2 := rfl
            rw [h21]; omega
          rw [heq, popcount_add_mul_two_pow b 9 (2 ^ c * 3 + 4) hlt_b, hpop_c, (by decide : popcount 9 = 2)]
          decide
        · have hab2 : b + 2 ≤ a := by omega
          have hpop_mid : popcount (2 ^ b * 3 + (2 ^ c * 3 + 4)) = 5 := by
            rw [popcount_add_mul_two_pow b 3 (2 ^ c * 3 + 4) hlt_b, hpop_c, (by decide : popcount 3 = 2)]
          have hlt_a : 2 ^ b * 3 + (2 ^ c * 3 + 4) < 2 ^ a := by
            have hpow : 2 ^ b * 4 ≤ 2 ^ a := by
              have h22 : (2 : Nat) ^ 2 = 4 := rfl
              rw [← h22, ← Nat.pow_add]
              exact pow_le_pow_exp_28d (b := 2) (by decide) hab2
            omega
          have heq : 3 * (2 ^ a + 2 ^ b + 2 ^ c + 1) + 1 =
              2 ^ a * 3 + (2 ^ b * 3 + (2 ^ c * 3 + 4)) := by omega
          rw [heq, popcount_add_mul_two_pow a 3 _ hlt_a, hpop_mid, (by decide : popcount 3 = 2)]
          decide

end CollatzLean
