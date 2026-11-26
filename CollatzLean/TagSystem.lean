import CollatzLean.Steiner

/-!
# Phase 35D: Collatz as a Three-Symbol 2-Tag System (De Mol)

The 2-tag system over `{a, b, c}` with productions `a → bc`, `b → a`, `c → aaa` deletes two
symbols from the front of a word and appends the production of the first deleted symbol.
On the unary word `a^n` it computes the shortcut Collatz map:

* `tag_simulates_shortcut`: for `n ≥ 2`, `a^n` rewrites to `a^{T(n)}` in a positive number of steps.
* `collatz_iff_tag_system_halts`: the Collatz conjecture holds iff the tag system halts
  (reaches a word of length `< 2`) from `a^n` for every `n ≥ 1`.

This places the conjecture as a halting statement for one of the smallest tag systems known,
complementing the Conway/FRACTRAN universality barrier in `ConwayFractran.lean`.
-/

namespace CollatzLean

inductive TagSym
  | a | b | c
  deriving DecidableEq, Repr

open TagSym

/-- Productions `a → bc`, `b → a`, `c → aaa`. -/
def tagProd : TagSym → List TagSym
  | a => [b, c]
  | b => [a]
  | c => [a, a, a]

/-- One step of the 2-tag system; words of length `< 2` are halted and stay put. -/
def tagStep : List TagSym → List TagSym
  | s :: _ :: rest => rest ++ tagProd s
  | w => w

def tagRun : Nat → List TagSym → List TagSym
  | 0, w => w
  | t + 1, w => tagRun t (tagStep w)

/-- The tag system halts from `w`: some iterate has length `< 2`. -/
def TagHalts (w : List TagSym) : Prop :=
  ∃ t, (tagRun t w).length < 2

/-- The unary word `a^n`. -/
def unaryA (n : Nat) : List TagSym := List.replicate n a

/-- The word `(bc)^m`. -/
def bcWord : Nat → List TagSym
  | 0 => []
  | m + 1 => b :: c :: bcWord m

theorem tagRun_add (s t : Nat) (w : List TagSym) :
    tagRun (s + t) w = tagRun t (tagRun s w) := by
  induction s generalizing w with
  | zero => simp [tagRun]
  | succ s ih => rw [Nat.succ_add]; simp only [tagRun]; exact ih _

theorem tagStep_halted (w : List TagSym) (h : w.length < 2) : tagStep w = w := by
  match w, h with
  | [], _ => rfl
  | [_], _ => rfl

theorem tagRun_halted (t : Nat) (w : List TagSym) (h : w.length < 2) : tagRun t w = w := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [tagRun]; rw [tagStep_halted w h]; exact ih

theorem bcWord_append (m : Nat) : bcWord m ++ [b, c] = bcWord (m + 1) := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [bcWord, List.cons_append, ih]

/-- Reading `a^{2m}` writes `(bc)^m` behind the rest of the word. -/
theorem tagRun_read_as (m : Nat) (u : List TagSym) :
    tagRun m (unaryA (2 * m) ++ u) = u ++ bcWord m := by
  induction m generalizing u with
  | zero => simp [tagRun, unaryA, bcWord]
  | succ m ih =>
    have e : unaryA (2 * (m + 1)) ++ u = a :: a :: (unaryA (2 * m) ++ u) := by
      have : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
      simp only [unaryA, this, List.replicate_succ, List.cons_append]
    rw [e]
    simp only [tagRun, tagStep, tagProd]
    rw [List.append_assoc, ih, List.append_assoc]
    rfl

/-- Reading `(bc)^m` writes `a^m` behind the rest of the word. -/
theorem tagRun_read_bcs (m : Nat) (u : List TagSym) :
    tagRun m (bcWord m ++ u) = u ++ unaryA m := by
  induction m generalizing u with
  | zero => simp [tagRun, unaryA, bcWord]
  | succ m ih =>
    simp only [bcWord, List.cons_append, tagRun, tagStep, tagProd]
    rw [List.append_assoc, ih, List.append_assoc]
    simp only [unaryA, List.replicate_succ, List.cons_append, List.nil_append]

/-- Reading `c (bc)^j` (phase-shifted) writes `a^{3j}` and keeps a leading `c`. -/
theorem tagRun_read_cbs (j : Nat) (u : List TagSym) :
    tagRun j (c :: (bcWord j ++ u)) = c :: (u ++ unaryA (3 * j)) := by
  induction j generalizing u with
  | zero => simp [tagRun, unaryA, bcWord]
  | succ j ih =>
    simp only [bcWord, List.cons_append, tagRun, tagStep, tagProd]
    rw [List.append_assoc, ih]
    have e3 : 3 * (j + 1) = 3 * j + 1 + 1 + 1 := by omega
    simp only [unaryA, e3, List.replicate_succ, List.append_assoc, List.cons_append,
      List.nil_append]

theorem tag_even (m : Nat) : tagRun (m + m) (unaryA (2 * m)) = unaryA m := by
  rw [tagRun_add]
  have h1 := tagRun_read_as m []
  rw [List.append_nil] at h1
  rw [h1]
  have h2 := tagRun_read_bcs m []
  rw [List.append_nil] at h2
  simpa using h2

theorem tag_odd (m : Nat) :
    tagRun (m + 1 + 1 + (m + 1) + 1) (unaryA (2 * (m + 1) + 1)) = unaryA (3 * (m + 1) + 2) := by
  have e0 : unaryA (2 * (m + 1) + 1) = unaryA (2 * (m + 1)) ++ [a] := by
    simp only [unaryA]
    exact List.replicate_succ'
  rw [tagRun_add (m + 1 + 1 + (m + 1)) 1, tagRun_add (m + 1 + 1) (m + 1), tagRun_add (m + 1) 1,
    e0, tagRun_read_as (m + 1) [a]]
  have e1 : tagRun 1 ([a] ++ bcWord (m + 1)) = c :: (bcWord (m + 1) ++ []) := by
    simp only [bcWord, tagRun, tagStep, tagProd, List.cons_append, List.nil_append,
      List.append_nil]
    rw [bcWord_append]; rfl
  rw [e1, tagRun_read_cbs (m + 1) []]
  have e3 : 3 * (m + 1) = (3 * m + 2) + 1 := by omega
  have e5 : unaryA (3 * (m + 1)) = a :: unaryA (3 * m + 2) := by
    simp only [unaryA, e3, List.replicate_succ]
  rw [List.nil_append, e5]
  simp only [tagRun, tagStep, tagProd]
  show unaryA (3 * m + 2) ++ unaryA 3 = _
  have e6 : 3 * m + 2 + 3 = 3 * (m + 1) + 2 := by omega
  simp only [unaryA, List.replicate_append_replicate, e6]

/-- **Tag simulation.** For `n ≥ 2` the tag system rewrites `a^n` into `a^{T(n)}` after a positive
    number of steps. -/
theorem tag_simulates_shortcut (n : Nat) (hn : 2 ≤ n) :
    ∃ τ, 1 ≤ τ ∧ tagRun τ (unaryA n) = unaryA (shortcutStep n) := by
  rcases Nat.mod_two_eq_zero_or_one n with hpar | hpar
  · refine ⟨n / 2 + n / 2, by omega, ?_⟩
    have e : n = 2 * (n / 2) := by omega
    have hs : shortcutStep n = n / 2 := by simp [shortcutStep, hpar]
    rw [hs]
    have := tag_even (n / 2)
    rw [← e] at this
    exact this
  · obtain ⟨m, hm⟩ : ∃ m, n = 2 * (m + 1) + 1 := ⟨(n - 3) / 2, by omega⟩
    refine ⟨m + 1 + 1 + (m + 1) + 1, by omega, ?_⟩
    have hs : shortcutStep n = 3 * (m + 1) + 2 := by
      have hne : n % 2 ≠ 0 := by omega
      simp only [shortcutStep, hne, ↓reduceIte]
      omega
    rw [hs, hm]
    exact tag_odd m

theorem shortcutStep_pos (n : Nat) (hn : 1 ≤ n) : 1 ≤ shortcutStep n := by
  unfold shortcutStep
  split <;> omega

theorem unaryA_length (n : Nat) : (unaryA n).length = n := by
  simp [unaryA]

theorem shortcut_reaches_one_implies_tag_halts (m : Nat) :
    ∀ n, 1 ≤ n → iterShortcut m n = 1 → TagHalts (unaryA n) := by
  induction m with
  | zero =>
    intro n _ h
    simp only [iterShortcut] at h
    exact ⟨0, by simp [tagRun, unaryA, h]⟩
  | succ m ih =>
    intro n hn h
    rcases Nat.lt_or_ge n 2 with h1 | h2
    · exact ⟨0, by simp only [tagRun, unaryA_length]; exact h1⟩
    · obtain ⟨τ, _, hτ⟩ := tag_simulates_shortcut n h2
      obtain ⟨t, ht⟩ := ih (shortcutStep n) (shortcutStep_pos n hn) h
      exact ⟨τ + t, by rw [tagRun_add, hτ]; exact ht⟩

theorem tag_halts_implies_shortcut_reaches_one (t : Nat) :
    ∀ n, 1 ≤ n → (tagRun t (unaryA n)).length < 2 → ∃ m, iterShortcut m n = 1 := by
  induction t using Nat.strongRecOn with
  | _ t ih =>
    intro n hn hhalt
    rcases Nat.lt_or_ge n 2 with h1 | h2
    · exact ⟨0, by simp only [iterShortcut]; omega⟩
    · obtain ⟨τ, hτ1, hτ⟩ := tag_simulates_shortcut n h2
      have hpos := shortcutStep_pos n hn
      rcases Nat.lt_or_ge t τ with hlt | hge
      · have e : τ = t + (τ - t) := by omega
        have hstuck : tagRun τ (unaryA n) = tagRun t (unaryA n) := by
          rw [e, tagRun_add, tagRun_halted _ _ hhalt]
        rw [hτ] at hstuck
        rw [← hstuck, unaryA_length] at hhalt
        exact ⟨1, by simp only [iterShortcut]; omega⟩
      · have e : t = τ + (t - τ) := by omega
        rw [e, tagRun_add, hτ] at hhalt
        obtain ⟨m, hm⟩ := ih (t - τ) (by omega) (shortcutStep n) hpos hhalt
        exact ⟨m + 1, by simp only [iterShortcut]; exact hm⟩

theorem collatz_reaches_one_implies_shortcut (k : Nat) :
    ∀ n, 1 ≤ n → iterCollatz k n = 1 → ∃ m, iterShortcut m n = 1 := by
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro n hn h
    rcases Nat.lt_or_ge n 2 with h1 | h2
    · exact ⟨0, by simp only [iterShortcut]; omega⟩
    · rcases Nat.mod_two_eq_zero_or_one n with hpar | hpar
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := by
          cases k with
          | zero => simp only [iterCollatz] at h; omega
          | succ k' => exact ⟨k', rfl⟩
        simp only [iterCollatz] at h
        have hs : collatzStep n = shortcutStep n := by simp [collatzStep, shortcutStep, hpar]
        rw [hs] at h
        obtain ⟨m, hm⟩ := ih k' (by omega) _ (shortcutStep_pos n hn) h
        exact ⟨m + 1, by simp only [iterShortcut]; exact hm⟩
      · have hne : n % 2 ≠ 0 := by omega
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := by
          match k, h with
          | 0, h => simp only [iterCollatz] at h; omega
          | 1, h => simp only [iterCollatz, collatzStep, hne, ↓reduceIte] at h; omega
          | k' + 2, _ => exact ⟨k', rfl⟩
        have hs : collatzStep (collatzStep n) = shortcutStep n := by
          have h3 : (3 * n + 1) % 2 = 0 := by omega
          simp [collatzStep, shortcutStep, hne, h3]
        simp only [iterCollatz] at h
        rw [hs] at h
        obtain ⟨m, hm⟩ := ih k' (by omega) _ (shortcutStep_pos n hn) h
        exact ⟨m + 1, by simp only [iterShortcut]; exact hm⟩

/-- **Collatz as a tag-system halting problem.** -/
theorem collatz_iff_tag_system_halts :
    CollatzConjecture ↔ ∀ n, 1 ≤ n → TagHalts (unaryA n) := by
  constructor
  · intro h n hn
    obtain ⟨k, hk⟩ := h n hn
    obtain ⟨m, hm⟩ := collatz_reaches_one_implies_shortcut k n hn hk
    exact shortcut_reaches_one_implies_tag_halts m n hn hm
  · intro h n hn
    obtain ⟨t, ht⟩ := h n hn
    obtain ⟨m, hm⟩ := tag_halts_implies_shortcut_reaches_one t n hn ht
    obtain ⟨k, hk⟩ := iterShortcut_embeds m n
    exact ⟨k, by rw [hk, hm]⟩

end CollatzLean
