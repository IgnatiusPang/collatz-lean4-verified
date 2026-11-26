import CollatzLean.BakerSteiner

/-!
# Phase 36A: Sign Laws for Circuit Words of Any Length

Each circuit `(a, b)` (`a` odd shortcut steps, then `b` halvings) either expands or contracts.
The statements below hold for circuit lists of arbitrary length `m`.

1. `expanding_circuit_increases`: if `2^(a+b) ≤ 3^a`, the circuit strictly increases its start.
2. `all_expanding_increases`, `all_expanding_no_cycle`: a word made only of expanding circuits
   strictly increases, so it never closes.
3. `closing_word_has_contracting_circuit`: any nonempty valid word that does not end above its
   start contains a circuit with `3^a < 2^(a+b)`.
4. `rise_one_circuit_le`, `all_rise_one_cycle_trivial`: a circuit with `a = 1` never increases its
   start and strictly decreases it unless the start is `1`; so a cycle whose circuits all have
   `a = 1` (any `b_i`, any `m`) is the trivial cycle.
5. `nontrivial_cycle_has_long_rise`: every cycle through `x > 1` contains a circuit with `a ≥ 2`.
-/

namespace CollatzLean

/-- Every circuit in the list is expanding: `2^(a+b) ≤ 3^a`. -/
def AllExpanding : List (Nat × Nat) → Prop
  | [] => True
  | (a, b) :: rest => 2 ^ (a + b) ≤ 3 ^ a ∧ AllExpanding rest

/-- Every circuit in the list has exactly one odd step. -/
def AllRiseOne : List (Nat × Nat) → Prop
  | [] => True
  | (a, _) :: rest => a = 1 ∧ AllRiseOne rest

/-- Exact one-circuit relation: `2^(a+b) * z + 2^a = 3^a * (x + 1)` with `z` the circuit's end. -/
theorem one_circuit_exact (a b x : Nat)
    (hodd : AllOddSteps a x) (heven : AllEvenSteps b (iterShortcut a x)) :
    2 ^ (a + b) * iterShortcut (a + b) x + 2 ^ a = 3 ^ a * (x + 1) := by
  have hrise := steiner_rising_chain a x hodd
  have hfall := steiner_falling_chain b (iterShortcut a x) heven
  rw [← iterShortcut_add a b x] at hfall
  rw [← hfall] at hrise
  rw [Nat.pow_add, Nat.mul_assoc]
  have e : 2 ^ a * (2 ^ b * iterShortcut (a + b) x + 1)
      = 2 ^ a * (2 ^ b * iterShortcut (a + b) x) + 2 ^ a := by
    rw [Nat.mul_add, Nat.mul_one]
  omega

theorem two_pow_lt_three_pow_36 (a : Nat) (ha : 1 ≤ a) : 2 ^ a < 3 ^ a := by
  induction a with
  | zero => omega
  | succ a ih =>
    rcases Nat.eq_zero_or_pos a with h0 | hpos
    · rw [h0]; decide
    · have := ih hpos
      rw [Nat.pow_succ, Nat.pow_succ]; omega

/-- **An expanding circuit strictly increases its start.** -/
theorem expanding_circuit_increases (a b x : Nat) (ha : 1 ≤ a)
    (hodd : AllOddSteps a x) (heven : AllEvenSteps b (iterShortcut a x))
    (hexp : 2 ^ (a + b) ≤ 3 ^ a) :
    x < iterShortcut (a + b) x := by
  have h := one_circuit_exact a b x hodd heven
  have h23 := two_pow_lt_three_pow_36 a ha
  have hx : 2 ^ (a + b) * x ≤ 3 ^ a * x := Nat.mul_le_mul_right x hexp
  have e : 3 ^ a * (x + 1) = 3 ^ a * x + 3 ^ a := by rw [Nat.mul_add, Nat.mul_one]
  have hlt : 2 ^ (a + b) * x < 2 ^ (a + b) * iterShortcut (a + b) x := by omega
  exact Nat.lt_of_mul_lt_mul_left hlt

/-- A word of expanding circuits never ends below its start, and ends strictly above it when
    nonempty. -/
theorem all_expanding_increases (cs : List (Nat × Nat)) :
    ∀ x, ValidCircuits cs x → AllExpanding cs →
      x ≤ iterShortcut (totalStepsCircuits cs) x ∧
        (cs ≠ [] → x < iterShortcut (totalStepsCircuits cs) x) := by
  induction cs with
  | nil => intro x _ _; exact ⟨Nat.le_refl _, fun h => absurd rfl h⟩
  | cons c cs ih =>
    obtain ⟨a, b⟩ := c
    intro x hv hexp
    simp only [ValidCircuits] at hv
    obtain ⟨ha, _, hodd, heven, hrest⟩ := hv
    simp only [AllExpanding] at hexp
    have h1 := expanding_circuit_increases a b x ha hodd heven hexp.1
    have h2 := (ih _ hrest hexp.2).1
    simp only [totalStepsCircuits]
    rw [iterShortcut_add]
    exact ⟨by omega, fun _ => by omega⟩

/-- **No cycle consists of expanding circuits only**, for any number of circuits. -/
theorem all_expanding_no_cycle (cs : List (Nat × Nat)) (x : Nat) (hne : cs ≠ [])
    (hv : ValidCircuits cs x) (hexp : AllExpanding cs) :
    iterShortcut (totalStepsCircuits cs) x ≠ x := by
  have := (all_expanding_increases cs x hv hexp).2 hne
  omega

/-- **Any word that does not end above its start contains a contracting circuit.** -/
theorem closing_word_has_contracting_circuit (cs : List (Nat × Nat)) :
    ∀ x, cs ≠ [] → ValidCircuits cs x → iterShortcut (totalStepsCircuits cs) x ≤ x →
      ∃ c, c ∈ cs ∧ 3 ^ c.1 < 2 ^ (c.1 + c.2) := by
  induction cs with
  | nil => intro x h; exact absurd rfl h
  | cons c cs ih =>
    obtain ⟨a, b⟩ := c
    intro x _ hv hle
    rcases Nat.lt_or_ge (3 ^ a) (2 ^ (a + b)) with hcontr | hexp
    · exact ⟨(a, b), by simp, hcontr⟩
    · simp only [ValidCircuits] at hv
      obtain ⟨ha, _, hodd, heven, hrest⟩ := hv
      have h1 := expanding_circuit_increases a b x ha hodd heven hexp
      simp only [totalStepsCircuits] at hle
      rw [iterShortcut_add] at hle
      have hne' : cs ≠ [] := by
        intro hnil
        rw [hnil] at hle
        simp only [totalStepsCircuits, iterShortcut] at hle
        omega
      obtain ⟨c, hc, hlt⟩ := ih _ hne' hrest (by omega)
      exact ⟨c, by simp [hc], hlt⟩

/-- A circuit with a single odd step never increases its start; it is strictly decreasing unless
    the start is `1`, and its end is positive. -/
theorem rise_one_circuit_le (b x : Nat) (hb : 1 ≤ b)
    (hodd : AllOddSteps 1 x) (heven : AllEvenSteps b (iterShortcut 1 x)) :
    1 ≤ iterShortcut (1 + b) x ∧ iterShortcut (1 + b) x ≤ x ∧
      (1 < x → iterShortcut (1 + b) x < x) := by
  have h := one_circuit_exact 1 b x hodd heven
  have h4 : 4 ≤ 2 ^ (1 + b) := by
    have : 2 ^ (1 + 1) ≤ 2 ^ (1 + b) := Nat.pow_le_pow_right (by omega) (by omega)
    simpa using this
  have hz := Nat.mul_le_mul_right (iterShortcut (1 + b) x) h4
  simp only [Nat.pow_one] at h
  refine ⟨?_, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos (iterShortcut (1 + b) x) with h0 | hpos
    · rw [h0] at h; omega
    · exact hpos
  · omega
  · intro _; omega

/-- A word whose circuits all have one odd step never ends above its start, ends positive, and
    ends strictly below unless the start is `1` or the word is empty. -/
theorem all_rise_one_le (cs : List (Nat × Nat)) :
    ∀ x, 1 ≤ x → ValidCircuits cs x → AllRiseOne cs →
      1 ≤ iterShortcut (totalStepsCircuits cs) x ∧
        iterShortcut (totalStepsCircuits cs) x ≤ x ∧
        (cs ≠ [] → 1 < x → iterShortcut (totalStepsCircuits cs) x < x) := by
  induction cs with
  | nil => intro x hx _ _; exact ⟨hx, Nat.le_refl _, fun h => absurd rfl h⟩
  | cons c cs ih =>
    obtain ⟨a, b⟩ := c
    intro x hx hv hr
    simp only [AllRiseOne] at hr
    obtain ⟨rfl, hr'⟩ := hr
    simp only [ValidCircuits] at hv
    obtain ⟨_, hb, hodd, heven, hrest⟩ := hv
    obtain ⟨h1, h2, h3⟩ := rise_one_circuit_le b x hb hodd heven
    obtain ⟨g1, g2, _⟩ := ih _ h1 hrest hr'
    simp only [totalStepsCircuits]
    rw [iterShortcut_add]
    exact ⟨g1, by omega, fun _ hx1 => by have := h3 hx1; omega⟩

/-- **Family "all `a_i = 1`".** For any number of circuits and any `b_i`, a cycle whose circuits
    all have a single odd step is the trivial cycle through `1`. -/
theorem all_rise_one_cycle_trivial (cs : List (Nat × Nat)) (x : Nat) (hne : cs ≠ [])
    (hx : 1 ≤ x) (hv : ValidCircuits cs x) (hr : AllRiseOne cs)
    (hcyc : iterShortcut (totalStepsCircuits cs) x = x) : x = 1 := by
  rcases Nat.eq_or_lt_of_le hx with h1 | hgt
  · exact h1.symm
  · have := (all_rise_one_le cs x hx hv hr).2.2 hne hgt
    omega

/-- A valid word either has one odd step in every circuit or contains a circuit with `a ≥ 2`. -/
theorem rise_dichotomy (cs : List (Nat × Nat)) :
    ∀ x, ValidCircuits cs x → AllRiseOne cs ∨ ∃ c, c ∈ cs ∧ 2 ≤ c.1 := by
  induction cs with
  | nil => intro _ _; left; trivial
  | cons c cs ih =>
    obtain ⟨a, b⟩ := c
    intro x hv
    simp only [ValidCircuits] at hv
    obtain ⟨ha, _, _, _, hrest⟩ := hv
    rcases Nat.lt_or_ge a 2 with hsmall | hbig
    · rcases ih _ hrest with hall | ⟨c, hc, hc2⟩
      · left; exact ⟨by omega, hall⟩
      · right; exact ⟨c, by simp [hc], hc2⟩
    · right; exact ⟨(a, b), by simp, hbig⟩

/-- **Every nonempty word from `x > 1` that does not end below its start contains a circuit
    with at least two odd steps.** In particular every cycle through `x > 1` does. -/
theorem nontrivial_cycle_has_long_rise (cs : List (Nat × Nat)) (x : Nat) (hne : cs ≠ [])
    (hx : 1 < x) (hv : ValidCircuits cs x)
    (hge : x ≤ iterShortcut (totalStepsCircuits cs) x) :
    ∃ c, c ∈ cs ∧ 2 ≤ c.1 := by
  rcases rise_dichotomy cs x hv with hall | hex
  · have := (all_rise_one_le cs x (by omega) hv hall).2.2 hne hx
    omega
  · exact hex

end CollatzLean
