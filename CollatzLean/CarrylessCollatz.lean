import CollatzLean.FunctionField

/-!
# Phase 37A: The `F₂[x]` Collatz Map in Core XOR Form, and the Carry Identity

`FunctionField.lean` (Phases 1–8) already proves the function-field theorem
`poly_collatz_conjecture` for a hand-rolled carry-free addition `f2Add`. This module does not
claim that theorem as new. It adds:

1. `f2Add_eq_xor`: the library's `f2Add` is Lean's built-in `^^^` on `Nat`.
2. `clStep_eq_polyShortcut`, `iterCl_eq_iterPolyShortcut`: the XOR-form shortcut map
   `clStep n = n / 2` or `(n ^^^ 2 n ^^^ 1) / 2` is the library's `polyShortcut`.
3. `carryless_collatz`: a second, self-contained proof in XOR form that every `n ≥ 1` reaches
   `1` under the shortcut map (the library's shortcut statement is private), via the degree
   descent `carryless_descent`.
4. `add_eq_xor_add_two_mul_and`, `three_mul_add_one_eq_carryless_add_carries`: for odd `n`,
   `3 n + 1 = (n ^^^ 2 n ^^^ 1) + 2 * ((n &&& 2 n) + 1)`; the integer map is the carry-less map
   plus an explicit carry term.
-/

namespace CollatzLean

/-- Carry-less Collatz step: `f / x`, or `((x + 1) f + 1) / x`, on `F₂[x]` encoded in binary. -/
def clStep (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else (n ^^^ (2 * n) ^^^ 1) / 2

def iterCl : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => iterCl k (clStep n)

theorem iterCl_add (a b n : Nat) : iterCl (a + b) n = iterCl b (iterCl a n) := by
  induction a generalizing n with
  | zero => simp [iterCl]
  | succ a ih =>
    have e : a + 1 + b = (a + b) + 1 := by omega
    rw [e]; simp only [iterCl]; exact ih _

/-- Multiplication by `x + 1`. -/
def clG (j : Nat) : Nat := j ^^^ (2 * j)

theorem two_mul_xor (a b : Nat) : 2 * a ^^^ 2 * b = 2 * (a ^^^ b) := by
  have h := @Nat.shiftLeft_xor_distrib 1 a b
  simp only [Nat.shiftLeft_eq, Nat.pow_one] at h
  rw [Nat.mul_comm 2 a, Nat.mul_comm 2 b, Nat.mul_comm 2 (a ^^^ b)]
  exact h.symm

theorem xor_mod_two (a b : Nat) : (a ^^^ b) % 2 = (a % 2 + b % 2) % 2 := by
  have h := @Nat.xor_mod_two_eq_one a b
  omega

theorem eq_of_xor_eq_zero (a b : Nat) (h : a ^^^ b = 0) : a = b := by
  have e : a ^^^ (a ^^^ b) = b := by
    rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  rw [h, Nat.xor_zero] at e
  exact e

theorem clG_two_mul (i : Nat) : clG (2 * i) = 2 * clG i := by
  unfold clG; exact two_mul_xor i (2 * i)

theorem clG_mod_two (j : Nat) : clG j % 2 = j % 2 := by
  unfold clG; rw [xor_mod_two]; omega

theorem clG_lt (j d : Nat) (h : j < 2 ^ d) : clG j < 2 ^ (d + 1) := by
  unfold clG
  have e : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
  exact Nat.xor_lt_two_pow (by omega) (by omega)

theorem clG_two_pow_mul (t o : Nat) : clG (2 ^ t * o) = 2 ^ t * clG o := by
  induction t with
  | zero => simp
  | succ t ih =>
    have e : 2 ^ (t + 1) * o = 2 * (2 ^ t * o) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ t) 2, Nat.mul_assoc]
    rw [e, clG_two_mul, ih, Nat.pow_succ, Nat.mul_comm (2 ^ t) 2, Nat.mul_assoc]

theorem clStep_even (n : Nat) (h : n % 2 = 0) : clStep n = n / 2 := by
  simp [clStep, h]

/-- For odd `n`, the carry-less step is `n / 2 ^^^ n`. -/
theorem clStep_odd (n : Nat) (h : n % 2 = 1) : clStep n = n / 2 ^^^ n := by
  have hne : ¬ n % 2 = 0 := by omega
  simp only [clStep, hne, ↓reduceIte]
  rw [Nat.xor_div_two, Nat.xor_div_two]
  have e1 : 2 * n / 2 = n := by omega
  have e2 : 1 / 2 = 0 := by decide
  rw [e1, e2, Nat.xor_zero]

/-- The step from `2 j + 1`, in terms of `j`: parity flips relative to `j`, and the half is
    `j / 2 ^^^ j`. -/
theorem clStep_two_mul_add_one (j : Nat) :
    clStep (2 * j + 1) % 2 = (j + 1) % 2 ∧ clStep (2 * j + 1) / 2 = j / 2 ^^^ j := by
  rw [clStep_odd (2 * j + 1) (by omega)]
  have e : (2 * j + 1) / 2 = j := by omega
  rw [e]
  constructor
  · rw [xor_mod_two]; omega
  · rw [Nat.xor_div_two, e]

/-- From `2 (2 i) + 1` the step lands on `2 * clG i + 1`. -/
theorem clStep_four_mul_add_one (i : Nat) : clStep (2 * (2 * i) + 1) = 2 * clG i + 1 := by
  obtain ⟨hp, hd⟩ := clStep_two_mul_add_one (2 * i)
  have e : 2 * i / 2 = i := by omega
  rw [e] at hd
  unfold clG
  omega

/-- **Inner descent.** From `2 (2^t o) + 1` with `o` odd, the orbit reaches a positive value below
    `2 ^ d` whenever `2^t o < 2 ^ d`. -/
theorem carryless_descent_aux (t : Nat) :
    ∀ o d, o % 2 = 1 → 2 ^ t * o < 2 ^ d →
      ∃ s, 1 ≤ iterCl s (2 * (2 ^ t * o) + 1) ∧ iterCl s (2 * (2 ^ t * o) + 1) < 2 ^ d := by
  induction t with
  | zero =>
    intro o d ho hlt
    simp only [Nat.pow_zero, Nat.one_mul] at hlt ⊢
    obtain ⟨hp, hd⟩ := clStep_two_mul_add_one o
    refine ⟨2, ?_⟩
    have heven : clStep (2 * o + 1) % 2 = 0 := by omega
    simp only [iterCl]
    rw [clStep_even _ heven, hd]
    constructor
    · rcases Nat.eq_zero_or_pos (o / 2 ^^^ o) with h0 | hpos
      · have := eq_of_xor_eq_zero _ _ h0
        omega
      · exact hpos
    · exact Nat.xor_lt_two_pow (by omega) hlt
  | succ t ih =>
    intro o d ho hlt
    have e : 2 ^ (t + 1) * o = 2 * (2 ^ t * o) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ t) 2, Nat.mul_assoc]
    rw [e] at hlt ⊢
    have hpos : 1 ≤ 2 ^ t * o := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
    cases d with
    | zero => simp at hlt; omega
    | succ d =>
      have hlt' : 2 ^ t * o < 2 ^ d := by
        have : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
      have hG := clG_lt _ _ hlt'
      rw [clG_two_pow_mul] at hG
      have hodd : clG o % 2 = 1 := by rw [clG_mod_two]; exact ho
      obtain ⟨s, h1, h2⟩ := ih (clG o) (d + 1) hodd hG
      refine ⟨s + 1, ?_⟩
      simp only [iterCl]
      rw [clStep_four_mul_add_one, clG_two_pow_mul]
      exact ⟨h1, h2⟩

theorem exists_two_pow_mul_odd (j : Nat) (hj : 1 ≤ j) : ∃ t o, o % 2 = 1 ∧ j = 2 ^ t * o := by
  induction j using Nat.strongRecOn with
  | _ j ih =>
    rcases Nat.mod_two_eq_zero_or_one j with h0 | h1
    · obtain ⟨t, o, ho, he⟩ := ih (j / 2) (by omega) (by omega)
      refine ⟨t + 1, o, ho, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ t) 2, Nat.mul_assoc, ← he]
      omega
    · exact ⟨0, j, h1, by simp⟩

/-- **Degree descent.** From any odd `n > 1` below `2 ^ (d + 1)`, the carry-less orbit reaches a
    positive value below `2 ^ d`. -/
theorem carryless_descent (n d : Nat) (hodd : n % 2 = 1) (hn : 1 < n) (hlt : n < 2 ^ (d + 1)) :
    ∃ s, 1 ≤ iterCl s n ∧ iterCl s n < 2 ^ d := by
  have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
  obtain ⟨t, o, ho, he⟩ := exists_two_pow_mul_odd (n / 2) (by omega)
  have hn2 : n = 2 * (2 ^ t * o) + 1 := by omega
  rw [hn2]
  exact carryless_descent_aux t o d ho (by omega)

theorem carryless_collatz_aux (d : Nat) :
    ∀ n, 1 ≤ n → n < 2 ^ d → ∃ k, iterCl k n = 1 := by
  induction d with
  | zero => intro n h1 h2; simp at h2; omega
  | succ d ih =>
    intro n h1 hlt
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
    rcases Nat.mod_two_eq_zero_or_one n with h0 | hodd
    · obtain ⟨k, hk⟩ := ih (n / 2) (by omega) (by omega)
      refine ⟨k + 1, ?_⟩
      simp only [iterCl]
      rw [clStep_even n h0]; exact hk
    · rcases Nat.eq_or_lt_of_le h1 with he | hgt
      · exact ⟨0, by simp [iterCl, ← he]⟩
      · obtain ⟨s, hs1, hs2⟩ := carryless_descent n d hodd hgt hlt
        obtain ⟨k, hk⟩ := ih _ hs1 hs2
        exact ⟨s + k, by rw [iterCl_add]; exact hk⟩

/-- Every `n ≥ 1` reaches `1` under the XOR-form shortcut map (second proof; the non-shortcut
    statement is `poly_collatz_conjecture` in `FunctionField.lean`). -/
theorem carryless_collatz (n : Nat) (hn : 1 ≤ n) : ∃ k, iterCl k n = 1 :=
  carryless_collatz_aux n n hn Nat.lt_two_pow_self

/-- The library's carry-free addition `f2Add` is the built-in XOR. -/
theorem f2Add_eq_xor (a : Nat) : ∀ b, f2Add a b = a ^^^ b := by
  induction a using Nat.strongRecOn with
  | _ a ih =>
    intro b
    rcases Nat.eq_zero_or_pos a with h0 | hpos
    · rw [h0, f2Add_zero_left, Nat.zero_xor]
    · have hi := ih (a / 2) (by omega) (b / 2)
      have h1 := f2Add_mod_two a b
      have h2 := f2Add_div_two a b
      have h3 := xor_mod_two a b
      have h4 := @Nat.xor_div_two a b
      rw [hi] at h2
      omega

/-- The XOR-form shortcut step is the library's `polyShortcut`. -/
theorem clStep_eq_polyShortcut (n : Nat) : clStep n = polyShortcut n := by
  rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
  · rw [clStep_even n h0]; simp [polyShortcut, h0]
  · have hne : ¬ n % 2 = 0 := by omega
    rw [clStep_odd n h1]
    simp only [polyShortcut, hne, ↓reduceIte]
    rw [f2Add_eq_xor, Nat.xor_comm]

theorem iterCl_eq_iterPolyShortcut (k : Nat) : ∀ n, iterCl k n = iterPolyShortcut k n := by
  induction k with
  | zero => intro n; rfl
  | succ k ih => intro n; simp only [iterCl, iterPolyShortcut]; rw [clStep_eq_polyShortcut, ih]

/-- Public shortcut form of the function-field theorem for the library's `polyShortcut`. -/
theorem poly_shortcut_reaches_one (P : Nat) (hP : 1 ≤ P) : ∃ m, iterPolyShortcut m P = 1 := by
  obtain ⟨k, hk⟩ := carryless_collatz P hP
  exact ⟨k, by rw [← iterCl_eq_iterPolyShortcut]; exact hk⟩

/-- Addition is XOR plus twice the carry mask. -/
theorem add_eq_xor_add_two_mul_and (a : Nat) : ∀ b, a + b = (a ^^^ b) + 2 * (a &&& b) := by
  induction a using Nat.strongRecOn with
  | _ a ih =>
    intro b
    rcases Nat.eq_zero_or_pos a with h0 | hpos
    · rw [h0]; simp
    · have hi := ih (a / 2) (by omega) (b / 2)
      have hx := @Nat.xor_div_two a b
      have hxm := xor_mod_two a b
      have ha := @Nat.and_div_two a b
      have ham := @Nat.and_mod_two_eq_one a b
      omega

/-- **The integer map is the carry-less map plus carries.** For odd `n`, the carries of
    `n + 2 n` contribute `2 * (n &&& 2 n)` and the carry of the final `+ 1` contributes `2`. -/
theorem three_mul_add_one_eq_carryless_add_carries (n : Nat) (hodd : n % 2 = 1) :
    3 * n + 1 = (n ^^^ (2 * n) ^^^ 1) + 2 * ((n &&& (2 * n)) + 1) := by
  have h := add_eq_xor_add_two_mul_and n (2 * n)
  have hpar : (n ^^^ 2 * n) % 2 = 1 := by rw [xor_mod_two]; omega
  have h1 := add_eq_xor_add_two_mul_and (n ^^^ 2 * n) 1
  have hand : (n ^^^ 2 * n) &&& 1 = 1 := by
    rw [Nat.and_one_is_mod]; exact hpar
  omega

example : iterCl 5 7 = 1 := by decide
example : iterCl 12 27 = 1 := by decide

end CollatzLean
