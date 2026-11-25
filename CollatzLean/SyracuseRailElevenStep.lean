import CollatzLean.PopcountThreeClassification
import CollatzLean.StreamSieve33M

namespace CollatzLean

/-!
# Phase 27D: Universal `k`-Step `v₂ = 2` Syracuse Rail & Exact `11`-Step Escalation (`pop = 2, 3`)

Proves an exact arbitrary-length symbolic rail law for Syracuse iteration along `v₂ = 2` rails:

1. **Arbitrary-Length `v₂ = 2` Rail Theorem (`iterSyracuse_two_pow_mul_rail`):**
   Whenever `u` is odd and `2 * k + 1 ≤ e`,
   `iterSyracuse k (2 ^ e * u + 1) = 2 ^ (e - 2 * k) * (3 ^ k * u) + 1` and
   `popcount (iterSyracuse k (2 ^ e * u + 1)) = popcount (3 ^ k * u) + 1`.
2. **Exact `11`-Step Escalations Above `2^25 = 33,554,432`:**
   * **`popcount_two_step11_eq_14`:** every odd `popcount = 2` integer `y ≥ 33,554,433` jumps to
     exact Hamming weight **`14`** after `11` Syracuse steps (`popcount (3^11) + 1 = 14`).
   * **`popcount_three_gap1_step11_eq_11`:** every `gap = 1` odd `popcount = 3` integer
     `2^a + 2^(a-1) + 1` (`a ≥ 25`) jumps to exact Hamming weight **`11`** after `11` Syracuse steps!
3. **`odd_popcount_three_gap1_or_ge_five`:**
   Splits every odd `popcount = 3` integer `y ≥ 33,554,433` cleanly into either the `11`-step `gap-1`
   rail (`pop = 3 ↦ 11`) OR `5 ≤ popcount (iterSyracuse 3 y) ≤ 9` in 3 steps — powering the global
   integer **`4 * o + 6`** popcount & **`5 * o + 6`** carry laws in Phase 27E!
-/

private theorem pow_le_pow_exp_27d {b e1 e2 : Nat} (hb : 1 ≤ b) (h : e1 ≤ e2) : b ^ e1 ≤ b ^ e2 := by
  have hsplit : e2 = e1 + (e2 - e1) := by omega
  rw [hsplit, Nat.pow_add]
  have hpos : 1 ≤ b ^ (e2 - e1) := one_le_pow_pos b _ hb
  have hm := Nat.mul_le_mul_left (b ^ e1) hpos
  omega

private theorem oddPart_two_mul_27d (y : Nat) (hy : 1 ≤ y) : oddPart (2 * y) = oddPart y := by
  have hcond : 0 < 2 * y ∧ (2 * y) % 2 = 0 := ⟨by omega, by omega⟩
  rw [oddPart]
  simp only [hcond, and_self, ↓reduceDIte]
  have hdiv : (2 * y) / 2 = y := Nat.mul_div_cancel_left y (by decide)
  rw [hdiv]

private theorem oddPart_of_odd_27d (y : Nat) (hy : y % 2 = 1) : oddPart y = y := by
  rw [oddPart]
  split <;> omega

private theorem oddPart_two_pow_mul_27d (e u : Nat) (hu_pos : 1 ≤ u) (hu_odd : u % 2 = 1) :
    oddPart (2 ^ e * u) = u := by
  induction e with
  | zero =>
    rw [Nat.pow_zero, Nat.one_mul]
    exact oddPart_of_odd_27d u hu_odd
  | succ e ih =>
    have hpow : 2 ^ (e + 1) * u = 2 * (2 ^ e * u) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ e) 2, Nat.mul_assoc]
    have hpos : 1 ≤ 2 ^ e * u := Nat.mul_pos (one_le_pow_pos 2 e (by decide)) hu_pos
    rw [hpow, oddPart_two_mul_27d _ hpos, ih]

private theorem syracuseStep_two_pow_mul_27d (e u : Nat) (hu_pos : 1 ≤ u) (hu_odd : u % 2 = 1)
    (n : Nat) (h : 3 * n + 1 = 2 ^ e * u) : syracuseStep n = u := by
  dsimp [syracuseStep]
  rw [h]
  exact oddPart_two_pow_mul_27d e u hu_pos hu_odd

private theorem two_pow_odd_add_const_27d (e c r : Nat) (he : 1 ≤ e) (hr : r % 2 = 1) :
    (2 ^ e * c + r) % 2 = 1 := by
  have hsp : e = (e - 1) + 1 := by omega
  rw [hsp, Nat.pow_succ, Nat.mul_comm (2 ^ (e - 1)) 2, Nat.mul_assoc]
  omega

/-- Single-Step `v₂ = 2` Syracuse Rail Law:
    for every odd `u` and `e ≥ 3`, `syracuseStep (2^e * u + 1) = 2^(e - 2) * (3 * u) + 1`. -/
theorem syracuseStep_two_pow_mul_rail_one (e u : Nat) (_hu_odd : u % 2 = 1) (he : 3 ≤ e) :
    syracuseStep (2 ^ e * u + 1) = 2 ^ (e - 2) * (3 * u) + 1 := by
  have hmod : (2 ^ (e - 2) * (3 * u) + 1) % 2 = 1 :=
    two_pow_odd_add_const_27d (e - 2) (3 * u) 1 (by omega) (by decide)
  apply syracuseStep_two_pow_mul_27d 2 _ (by omega) hmod
  have hp : 2 ^ e = 4 * 2 ^ (e - 2) := by
    have he_eq : e = 2 + (e - 2) := by omega
    calc
      2 ^ e = 2 ^ (2 + (e - 2)) := by rw [← he_eq]
      _ = 2 ^ 2 * 2 ^ (e - 2) := Nat.pow_add 2 2 (e - 2)
      _ = 4 * 2 ^ (e - 2) := rfl
  have h22 : (2 : Nat) ^ 2 = 4 := rfl
  rw [hp, h22]
  have h1 : 3 * (4 * 2 ^ (e - 2) * u) = 4 * (2 ^ (e - 2) * (3 * u)) := by
    rw [Nat.mul_assoc 4 (2 ^ (e - 2)) u, Nat.mul_left_comm 3 4, Nat.mul_left_comm 3 (2 ^ (e - 2))]
  omega

/-- Universal `k`-Step `v₂ = 2` Syracuse Rail Theorem:
    for all odd `u ≥ 1` and `2 * k + 1 ≤ e`:
    `iterSyracuse k (2^e * u + 1) = 2^(e - 2*k) * (3^k * u) + 1` and its exact `popcount` is
    `popcount (3^k * u) + 1`. -/
theorem iterSyracuse_two_pow_mul_rail (k e u : Nat) (hu_pos : 1 ≤ u) (hu_odd : u % 2 = 1)
    (he : 2 * k + 1 ≤ e) :
    iterSyracuse k (2 ^ e * u + 1) = 2 ^ (e - 2 * k) * (3 ^ k * u) + 1 ∧
    popcount (iterSyracuse k (2 ^ e * u + 1)) = popcount (3 ^ k * u) + 1 := by
  have hit : ∀ (k e u : Nat), 1 ≤ u → u % 2 = 1 → 2 * k + 1 ≤ e →
      iterSyracuse k (2 ^ e * u + 1) = 2 ^ (e - 2 * k) * (3 ^ k * u) + 1 := by
    intro k
    induction k with
    | zero =>
      intro e u _ _ _
      simp [iterSyracuse]
    | succ k ih =>
      intro e u hu_pos hu_odd he
      have he3 : 3 ≤ e := by omega
      have h1 := syracuseStep_two_pow_mul_rail_one e u hu_odd he3
      have h3u_pos : 1 ≤ 3 * u := by omega
      have h3u_odd : (3 * u) % 2 = 1 := by omega
      have ih' := ih (e - 2) (3 * u) h3u_pos h3u_odd (by omega)
      have hstep : iterSyracuse (k + 1) (2 ^ e * u + 1) =
          iterSyracuse k (syracuseStep (2 ^ e * u + 1)) := by
        have hadd : k + 1 = 1 + k := by omega
        rw [hadd, iterSyracuse_add]
        rfl
      rw [hstep, h1, ih']
      have hexp : e - 2 - 2 * k = e - 2 * (k + 1) := by omega
      have h3pow : 3 ^ k * (3 * u) = 3 ^ (k + 1) * u := by
        rw [← Nat.mul_assoc, ← Nat.pow_succ]
      rw [hexp, h3pow]
  have heq := hit k e u hu_pos hu_odd he
  have hr : 1 < 2 ^ (e - 2 * k) := by
    have hle := pow_le_pow_exp_27d (b := 2) (by decide) (by omega : 1 ≤ e - 2 * k)
    have h21 : (2 : Nat) ^ 1 = 2 := rfl
    omega
  refine ⟨heq, ?_⟩
  rw [heq, popcount_add_mul_two_pow (e - 2 * k) (3 ^ k * u) 1 hr, (by decide : popcount 1 = 1)]

/-- `11`-Step Escalation on `popcount = 2` Above `2^25`:
    every odd `y ≥ 33,554,433` with `popcount y = 2` jumps to exact Hamming weight **`14`**
    in `11` Syracuse steps (`popcount (3^11) + 1 = 14`). -/
theorem popcount_two_step11_eq_14 (y : Nat) (hy : 33554433 ≤ y)
    (hodd : y % 2 = 1) (hpop : popcount y = 2) :
    popcount (iterSyracuse 11 y) = 14 := by
  obtain ⟨a, _, hy_eq⟩ := popcount_eq_two_odd y hodd hpop
  have ha25 : 25 ≤ a := by
    rcases Nat.lt_or_ge a 25 with hlt | hge
    · exfalso
      have hle := pow_le_pow_exp_27d (b := 2) (by decide) (by omega : a ≤ 24)
      have h224 : (2 : Nat) ^ 24 = 16777216 := by decide
      omega
    · exact hge
  have hrail := (iterSyracuse_two_pow_mul_rail 11 a 1 (by decide) (by decide) (by omega)).2
  have h311 : popcount (3 ^ 11 * 1) + 1 = 14 := by decide
  have hy1 : y = 2 ^ a * 1 + 1 := by simpa [Nat.mul_one] using hy_eq
  rw [hy1, hrail, h311]

/-- `11`-Step Escalation on `gap = 1` (`2^a + 2^(a-1) + 1`) Above `2^25`:
    jumps to exact Hamming weight **`11`** in `11` Syracuse steps (`popcount (3^12) + 1 = 11`). -/
theorem popcount_three_gap1_step11_eq_11 (a : Nat) (ha : 25 ≤ a) :
    popcount (iterSyracuse 11 (2 ^ a + 2 ^ (a - 1) + 1)) = 11 := by
  have ha_eq : 2 ^ a + 2 ^ (a - 1) + 1 = 2 ^ (a - 1) * 3 + 1 := by
    have hp : 2 ^ a = 2 * 2 ^ (a - 1) := by
      have hsp : a = 1 + (a - 1) := by omega
      calc
        2 ^ a = 2 ^ (1 + (a - 1)) := by rw [← hsp]
        _ = 2 ^ 1 * 2 ^ (a - 1) := Nat.pow_add 2 1 (a - 1)
        _ = 2 * 2 ^ (a - 1) := rfl
    rw [hp]
    omega
  have hrail := (iterSyracuse_two_pow_mul_rail 11 (a - 1) 3 (by decide) (by decide) (by omega)).2
  have h312 : popcount (3 ^ 11 * 3) + 1 = 11 := by decide
  rw [ha_eq, hrail, h312]

private theorem pop3_low_ge_five_27d (a b : Nat) (ha : 12 ≤ a) (hb1 : 1 ≤ b) (hb6 : b ≤ 6) :
    5 ≤ popcount (iterSyracuse 3 (2 ^ a + 2 ^ b + 1)) := by
  let k := a - 12
  have ha_eq : a = k + 12 := by dsimp [k]; omega
  rcases (show b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl
  · have hs1 : syracuseStep (2 ^ (k + 12) + 2 ^ 1 + 1) = 2 ^ (k + 11) * 3 + 5 := by
      apply syracuseStep_two_pow_mul_27d 1 _ (by omega)
        (two_pow_odd_add_const_27d (k + 11) 3 5 (by omega) (by decide))
      have hp : 2 ^ (k + 12) = 2 * 2 ^ (k + 11) := by
        rw [show k + 12 = 1 + (k + 11) by omega, Nat.pow_add]
      rw [hp]; omega
    have hs2 : syracuseStep (2 ^ (k + 11) * 3 + 5) = 2 ^ (k + 7) * 9 + 1 := by
      apply syracuseStep_two_pow_mul_27d 4 _ (by omega)
        (two_pow_odd_add_const_27d (k + 7) 9 1 (by omega) (by decide))
      have hp : 2 ^ (k + 11) = 16 * 2 ^ (k + 7) := by
        rw [show k + 11 = 4 + (k + 7) by omega, Nat.pow_add]
      rw [hp]; omega
    have hs3 : syracuseStep (2 ^ (k + 7) * 9 + 1) = 2 ^ (k + 5) * 27 + 1 := by
      apply syracuseStep_two_pow_mul_27d 2 _ (by omega)
        (two_pow_odd_add_const_27d (k + 5) 27 1 (by omega) (by decide))
      have hp : 2 ^ (k + 7) = 4 * 2 ^ (k + 5) := by
        rw [show k + 7 = 2 + (k + 5) by omega, Nat.pow_add]
      rw [hp]; omega
    have hit3 : iterSyracuse 3 (2 ^ a + 2 ^ 1 + 1) = 2 ^ (k + 5) * 27 + 1 := by
      rw [ha_eq]; simp only [iterSyracuse, hs1, hs2, hs3]
    have hr : 1 < 2 ^ (k + 5) := by
      have hle := pow_le_pow_exp_27d (b := 2) (by decide) (by omega : 5 ≤ k + 5)
      have h25 : (2 : Nat) ^ 5 = 32 := rfl
      omega
    rw [hit3, popcount_add_mul_two_pow (k + 5) 27 1 hr,
        (by decide : popcount 27 = 4), (by decide : popcount 1 = 1)]
    omega
  · have hs1 : syracuseStep (2 ^ (k + 12) + 2 ^ 2 + 1) = 2 ^ (k + 8) * 3 + 1 := by
      apply syracuseStep_two_pow_mul_27d 4 _ (by omega)
        (two_pow_odd_add_const_27d (k + 8) 3 1 (by omega) (by decide))
      have hp : 2 ^ (k + 12) = 16 * 2 ^ (k + 8) := by
        rw [show k + 12 = 4 + (k + 8) by omega, Nat.pow_add]
      rw [hp]; omega
    have hs2 : syracuseStep (2 ^ (k + 8) * 3 + 1) = 2 ^ (k + 6) * 9 + 1 := by
      apply syracuseStep_two_pow_mul_27d 2 _ (by omega)
        (two_pow_odd_add_const_27d (k + 6) 9 1 (by omega) (by decide))
      have hp : 2 ^ (k + 8) = 4 * 2 ^ (k + 6) := by
        rw [show k + 8 = 2 + (k + 6) by omega, Nat.pow_add]
      rw [hp]; omega
    have hs3 : syracuseStep (2 ^ (k + 6) * 9 + 1) = 2 ^ (k + 4) * 27 + 1 := by
      apply syracuseStep_two_pow_mul_27d 2 _ (by omega)
        (two_pow_odd_add_const_27d (k + 4) 27 1 (by omega) (by decide))
      have hp : 2 ^ (k + 6) = 4 * 2 ^ (k + 4) := by
        rw [show k + 6 = 2 + (k + 4) by omega, Nat.pow_add]
      rw [hp]; omega
    have hit3 : iterSyracuse 3 (2 ^ a + 2 ^ 2 + 1) = 2 ^ (k + 4) * 27 + 1 := by
      rw [ha_eq]; simp only [iterSyracuse, hs1, hs2, hs3]
    have hr : 1 < 2 ^ (k + 4) := by
      have hle := pow_le_pow_exp_27d (b := 2) (by decide) (by omega : 4 ≤ k + 4)
      have h24 : (2 : Nat) ^ 4 = 16 := rfl
      omega
    rw [hit3, popcount_add_mul_two_pow (k + 4) 27 1 hr,
        (by decide : popcount 27 = 4), (by decide : popcount 1 = 1)]
    omega
  · have hs1 : syracuseStep (2 ^ (k + 12) + 2 ^ 3 + 1) = 2 ^ (k + 10) * 3 + 7 := by
      apply syracuseStep_two_pow_mul_27d 2 _ (by omega)
        (two_pow_odd_add_const_27d (k + 10) 3 7 (by omega) (by decide))
      have hp : 2 ^ (k + 12) = 4 * 2 ^ (k + 10) := by
        rw [show k + 12 = 2 + (k + 10) by omega, Nat.pow_add]
      rw [hp]; omega
    have hs2 : syracuseStep (2 ^ (k + 10) * 3 + 7) = 2 ^ (k + 9) * 9 + 11 := by
      apply syracuseStep_two_pow_mul_27d 1 _ (by omega)
        (two_pow_odd_add_const_27d (k + 9) 9 11 (by omega) (by decide))
      have hp : 2 ^ (k + 10) = 2 * 2 ^ (k + 9) := by
        rw [show k + 10 = 1 + (k + 9) by omega, Nat.pow_add]
      rw [hp]; omega
    have hs3 : syracuseStep (2 ^ (k + 9) * 9 + 11) = 2 ^ (k + 8) * 27 + 17 := by
      apply syracuseStep_two_pow_mul_27d 1 _ (by omega)
        (two_pow_odd_add_const_27d (k + 8) 27 17 (by omega) (by decide))
      have hp : 2 ^ (k + 9) = 2 * 2 ^ (k + 8) := by
        rw [show k + 9 = 1 + (k + 8) by omega, Nat.pow_add]
      rw [hp]; omega
    have hit3 : iterSyracuse 3 (2 ^ a + 2 ^ 3 + 1) = 2 ^ (k + 8) * 27 + 17 := by
      rw [ha_eq]; simp only [iterSyracuse, hs1, hs2, hs3]
    have hr : 17 < 2 ^ (k + 8) := by
      have hle := pow_le_pow_exp_27d (b := 2) (by decide) (by omega : 8 ≤ k + 8)
      have h28 : (2 : Nat) ^ 8 = 256 := rfl
      omega
    rw [hit3, popcount_add_mul_two_pow (k + 8) 27 17 hr,
        (by decide : popcount 27 = 4), (by decide : popcount 17 = 2)]
    omega
  · have hs1 : syracuseStep (2 ^ (k + 12) + 2 ^ 4 + 1) = 2 ^ (k + 10) * 3 + 13 := by
      apply syracuseStep_two_pow_mul_27d 2 _ (by omega)
        (two_pow_odd_add_const_27d (k + 10) 3 13 (by omega) (by decide))
      have hp : 2 ^ (k + 12) = 4 * 2 ^ (k + 10) := by
        rw [show k + 12 = 2 + (k + 10) by omega, Nat.pow_add]
      rw [hp]; omega
    have hs2 : syracuseStep (2 ^ (k + 10) * 3 + 13) = 2 ^ (k + 7) * 9 + 5 := by
      apply syracuseStep_two_pow_mul_27d 3 _ (by omega)
        (two_pow_odd_add_const_27d (k + 7) 9 5 (by omega) (by decide))
      have hp : 2 ^ (k + 10) = 8 * 2 ^ (k + 7) := by
        rw [show k + 10 = 3 + (k + 7) by omega, Nat.pow_add]
      rw [hp]; omega
    have hs3 : syracuseStep (2 ^ (k + 7) * 9 + 5) = 2 ^ (k + 3) * 27 + 1 := by
      apply syracuseStep_two_pow_mul_27d 4 _ (by omega)
        (two_pow_odd_add_const_27d (k + 3) 27 1 (by omega) (by decide))
      have hp : 2 ^ (k + 7) = 16 * 2 ^ (k + 3) := by
        rw [show k + 7 = 4 + (k + 3) by omega, Nat.pow_add]
      rw [hp]; omega
    have hit3 : iterSyracuse 3 (2 ^ a + 2 ^ 4 + 1) = 2 ^ (k + 3) * 27 + 1 := by
      rw [ha_eq]; simp only [iterSyracuse, hs1, hs2, hs3]
    have hr : 1 < 2 ^ (k + 3) := by
      have hle := pow_le_pow_exp_27d (b := 2) (by decide) (by omega : 3 ≤ k + 3)
      have h23 : (2 : Nat) ^ 3 = 8 := rfl
      omega
    rw [hit3, popcount_add_mul_two_pow (k + 3) 27 1 hr,
        (by decide : popcount 27 = 4), (by decide : popcount 1 = 1)]
    omega
  · have hs1 : syracuseStep (2 ^ (k + 12) + 2 ^ 5 + 1) = 2 ^ (k + 10) * 3 + 25 := by
      apply syracuseStep_two_pow_mul_27d 2 _ (by omega)
        (two_pow_odd_add_const_27d (k + 10) 3 25 (by omega) (by decide))
      have hp : 2 ^ (k + 12) = 4 * 2 ^ (k + 10) := by
        rw [show k + 12 = 2 + (k + 10) by omega, Nat.pow_add]
      rw [hp]; omega
    have hs2 : syracuseStep (2 ^ (k + 10) * 3 + 25) = 2 ^ (k + 8) * 9 + 19 := by
      apply syracuseStep_two_pow_mul_27d 2 _ (by omega)
        (two_pow_odd_add_const_27d (k + 8) 9 19 (by omega) (by decide))
      have hp : 2 ^ (k + 10) = 4 * 2 ^ (k + 8) := by
        rw [show k + 10 = 2 + (k + 8) by omega, Nat.pow_add]
      rw [hp]; omega
    have hs3 : syracuseStep (2 ^ (k + 8) * 9 + 19) = 2 ^ (k + 7) * 27 + 29 := by
      apply syracuseStep_two_pow_mul_27d 1 _ (by omega)
        (two_pow_odd_add_const_27d (k + 7) 27 29 (by omega) (by decide))
      have hp : 2 ^ (k + 8) = 2 * 2 ^ (k + 7) := by
        rw [show k + 8 = 1 + (k + 7) by omega, Nat.pow_add]
      rw [hp]; omega
    have hit3 : iterSyracuse 3 (2 ^ a + 2 ^ 5 + 1) = 2 ^ (k + 7) * 27 + 29 := by
      rw [ha_eq]; simp only [iterSyracuse, hs1, hs2, hs3]
    have hr : 29 < 2 ^ (k + 7) := by
      have hle := pow_le_pow_exp_27d (b := 2) (by decide) (by omega : 7 ≤ k + 7)
      have h27 : (2 : Nat) ^ 7 = 128 := rfl
      omega
    rw [hit3, popcount_add_mul_two_pow (k + 7) 27 29 hr,
        (by decide : popcount 27 = 4), (by decide : popcount 29 = 4)]
    omega
  · have hs1 : syracuseStep (2 ^ (k + 12) + 2 ^ 6 + 1) = 2 ^ (k + 10) * 3 + 49 := by
      apply syracuseStep_two_pow_mul_27d 2 _ (by omega)
        (two_pow_odd_add_const_27d (k + 10) 3 49 (by omega) (by decide))
      have hp : 2 ^ (k + 12) = 4 * 2 ^ (k + 10) := by
        rw [show k + 12 = 2 + (k + 10) by omega, Nat.pow_add]
      rw [hp]; omega
    have hs2 : syracuseStep (2 ^ (k + 10) * 3 + 49) = 2 ^ (k + 8) * 9 + 37 := by
      apply syracuseStep_two_pow_mul_27d 2 _ (by omega)
        (two_pow_odd_add_const_27d (k + 8) 9 37 (by omega) (by decide))
      have hp : 2 ^ (k + 10) = 4 * 2 ^ (k + 8) := by
        rw [show k + 10 = 2 + (k + 8) by omega, Nat.pow_add]
      rw [hp]; omega
    have hs3 : syracuseStep (2 ^ (k + 8) * 9 + 37) = 2 ^ (k + 4) * 27 + 7 := by
      apply syracuseStep_two_pow_mul_27d 4 _ (by omega)
        (two_pow_odd_add_const_27d (k + 4) 27 7 (by omega) (by decide))
      have hp : 2 ^ (k + 8) = 16 * 2 ^ (k + 4) := by
        rw [show k + 8 = 4 + (k + 4) by omega, Nat.pow_add]
      rw [hp]; omega
    have hit3 : iterSyracuse 3 (2 ^ a + 2 ^ 6 + 1) = 2 ^ (k + 4) * 27 + 7 := by
      rw [ha_eq]; simp only [iterSyracuse, hs1, hs2, hs3]
    have hr : 7 < 2 ^ (k + 4) := by
      have hle := pow_le_pow_exp_27d (b := 2) (by decide) (by omega : 4 ≤ k + 4)
      have h24 : (2 : Nat) ^ 4 = 16 := rfl
      omega
    rw [hit3, popcount_add_mul_two_pow (k + 4) 27 7 hr,
        (by decide : popcount 27 = 4), (by decide : popcount 7 = 3)]
    omega

/-- Non-`Gap-1` `popcount = 3` Dichotomy Above `2^25`:
    every odd `y ≥ 33,554,433` with `popcount y = 3` is EITHER a `gap = 1` seed
    `2^a + 2^(a-1) + 1` (`25 ≤ a`) hitting `popcount = 11` in `11` Syracuse steps, OR jumps
    strictly inside `[5, 9]` in just `3` Syracuse steps (`5 ≤ popcount (iterSyracuse 3 y) ≤ 9`). -/
theorem odd_popcount_three_gap1_or_ge_five (y : Nat) (hy : 33554433 ≤ y)
    (hodd : y % 2 = 1) (hpop : popcount y = 3) :
    (∃ a, 25 ≤ a ∧ y = 2 ^ a + 2 ^ (a - 1) + 1 ∧ popcount (iterSyracuse 11 y) = 11) ∨
    (5 ≤ popcount (iterSyracuse 3 y) ∧ popcount (iterSyracuse 3 y) ≤ 9) := by
  obtain ⟨a, b, hb1, hba, hy_eq⟩ := popcount_eq_three_odd y hodd hpop
  have ha25 : 25 ≤ a := by
    rcases Nat.lt_or_ge a 25 with hlt | hge
    · exfalso
      have ha_pow : 2 ^ a ≤ 16777216 := by
        have := pow_le_pow_exp_27d (b := 2) (by decide) (by omega : a ≤ 24)
        have h224 : (2 : Nat) ^ 24 = 16777216 := by decide
        omega
      have hb_pow : 2 ^ b ≤ 8388608 := by
        have := pow_le_pow_exp_27d (b := 2) (by decide) (by omega : b ≤ 23)
        have h223 : (2 : Nat) ^ 23 = 8388608 := by decide
        omega
      omega
    · exact hge
  by_cases hg1 : a - b = 1
  · left
    have hb_eq : b = a - 1 := by omega
    refine ⟨a, ha25, ?_, ?_⟩
    · rw [hb_eq] at hy_eq
      exact hy_eq
    · rw [hy_eq, hb_eq]
      exact popcount_three_gap1_step11_eq_11 a ha25
  · right
    have hup := (odd_popcount_three_three_step_bounds y (by omega) hodd hpop).2
    refine ⟨?_, hup⟩
    rw [hy_eq]
    by_cases hb6 : b ≤ 6
    · exact pop3_low_ge_five_27d a b (by omega) hb1 hb6
    · have hb7 : 7 ≤ b := by omega
      have hg2 : 2 ≤ a - b := by omega
      by_cases hg_eq2 : a - b = 2
      · have hsplit : 2 ^ a + 2 ^ b + 1 = 2 ^ b * 5 + 1 := by
          have ha_sp : a = b + 2 := by omega
          rw [ha_sp, Nat.pow_add]
          have h22 : (2 : Nat) ^ 2 = 4 := rfl
          rw [h22]; omega
        have hrail := (iterSyracuse_two_pow_mul_rail 3 b 5 (by decide) (by decide) (by omega)).2
        have h135 : popcount (3 ^ 3 * 5) + 1 = 5 := by decide
        rw [hsplit, hrail, h135]
        omega
      · by_cases hg_eq3 : a - b = 3
        · have hsplit : 2 ^ a + 2 ^ b + 1 = 2 ^ b * 9 + 1 := by
            have ha_sp : a = b + 3 := by omega
            rw [ha_sp, Nat.pow_add]
            have h23 : (2 : Nat) ^ 3 = 8 := rfl
            rw [h23]; omega
          have hrail := (iterSyracuse_two_pow_mul_rail 3 b 9 (by decide) (by decide) (by omega)).2
          have h243 : popcount (3 ^ 3 * 9) + 1 = 7 := by decide
          rw [hsplit, hrail, h243]
          omega
        · by_cases hg_eq4 : a - b = 4
          · have hsplit : 2 ^ a + 2 ^ b + 1 = 2 ^ b * 17 + 1 := by
              have ha_sp : a = b + 4 := by omega
              rw [ha_sp, Nat.pow_add]
              have h24 : (2 : Nat) ^ 4 = 16 := rfl
              rw [h24]; omega
            have hrail := (iterSyracuse_two_pow_mul_rail 3 b 17 (by decide) (by decide) (by omega)).2
            have h459 : popcount (3 ^ 3 * 17) + 1 = 7 := by decide
            rw [hsplit, hrail, h459]
            omega
          · have hg5 : 5 ≤ a - b := by omega
            have hgen := (iterSyracuse_three_popcount_three_generic a b hb7 hg5).2
            omega

end CollatzLean

