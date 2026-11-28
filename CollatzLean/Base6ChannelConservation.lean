import CollatzLean.WangTileDuality
import CollatzLean.ModThreeMarkov

/-!
# Phase 57 (Frontier 1): Base-6 CRT `(2, 3)` Channel Conservation & Parametric Anagram Family

Explores the carry-free radius-1 base-6 cellular automaton (`WangTileDuality.lean`) through its
Chinese Remainder `(ZMod 2, ZMod 3)` digit channels `d = p₂ + 2 * q₃`:

1. **Canonical Base-6 Decomposition & Fuel Bridge (`base6Digits`, `base6DigitsFuel`,
   `sixVal_base6Digits`, `base6Sum_norm`, `base6ParitySum_norm`, `base6TritSum_norm`):**
   Proves exact evaluation `sixVal (base6Digits n) = n`, channel decomposition
   `base6Sum ds = base6ParitySum ds + 2 * base6TritSum ds`, and pure-kernel fuel equivalence
   `base6DigitsFuel k n = base6Digits n` for `n < 6^k`.
2. **Exact Channel Transfer Laws (`two_mul_base6Sum_three_mul_add`, `two_mul_base6Sum_half`,
   `four_mul_base6Sum_odd_shortcut`, `stepChannelLHS_sub_RHS`):**
   Every multiplication `3n + c` (`c < 3`) and halving `m / 2` satisfies an exact linear channel
   conservation law coupling the `2`-parity channel `P₂` and `3`-trit channel `Q₃` without carries.
3. **Closed Shortcut-Cycle Channel Balance & 4-Foil Separation
   (`shortcut_orbit_base6_channel_balance`, `base6_channel_breaks_minus_cycle_5`,
   `base6_channel_breaks_five_cycle_13`):**
   Any `k`-step periodic shortcut orbit obeys exact `(P₂, Q₃)` conservation around the cycle,
   verified on `[1, 2]` while breaking on both `3n - 1` (`5`) and `5n + 1` (`13`).
4. **Parametric Base-6 Anagram Wall (`base6AnagramSeed`, `syracuseStep_base6AnagramSeed`,
   `base6AnagramSeed_digit_count_eq`):**
   Constructs `base6AnagramSeed k := 2 * 6^(k + 3) - 113` (`> 2^27` for `k ≥ 8`) whose single
   Syracuse step `3 * 6^(k + 3) - 169` strictly grows while permuting the base-6 digits
   identically (`[1, 5, 2, 5^k, 1] ↦ [5, 1, 1, 5^k, 2]`), defeating every permutation-invariant
   base-6 potential above every threshold `M`.
-/

namespace CollatzLean

/-- Canonical LSB-first base-6 digit list for `n : Nat`. -/
def base6Digits (n : Nat) : List Nat :=
  if _h : n = 0 then []
  else (n % 6) :: base6Digits (n / 6)
termination_by n
decreasing_by omega

@[simp]
theorem base6Digits_zero : base6Digits 0 = [] := by
  rw [base6Digits]
  simp

theorem base6Digits_step {n : Nat} (hn : 0 < n) :
    base6Digits n = (n % 6) :: base6Digits (n / 6) := by
  have hne : n ≠ 0 := by omega
  rw [base6Digits]
  simp [hne]

/-- Fuel-bounded structural base-6 digit decoder for fast pure-kernel `decide`. -/
def base6DigitsFuel : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, n => if n = 0 then [] else (n % 6) :: base6DigitsFuel k (n / 6)

theorem base6DigitsFuel_eq_base6Digits :
    ∀ k n : Nat, n < 6 ^ k → base6DigitsFuel k n = base6Digits n
  | 0, n, hn => by
    have hz : n = 0 := by
      have : 6 ^ 0 = 1 := rfl
      omega
    subst hz
    simp [base6DigitsFuel]
  | k + 1, n, hn => by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp [base6DigitsFuel]
    · have hne : n ≠ 0 := by omega
      have hdiv : n / 6 < 6 ^ k := by
        rw [Nat.pow_succ] at hn
        omega
      rw [base6DigitsFuel]
      simp only [hne, ↓reduceIte, base6Digits_step hpos]
      exact congrArg ((n % 6) :: ·) (base6DigitsFuel_eq_base6Digits k (n / 6) hdiv)

theorem base6Digits_lt_six (n : Nat) : ∀ d ∈ base6Digits n, d < 6 := by
  refine Nat.strongRecOn (motive := fun x => ∀ d ∈ base6Digits x, d < 6) n ?_
  intro x ih d hd
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp at hd
  · rw [base6Digits_step hx, List.mem_cons] at hd
    rcases hd with rfl | hd
    · omega
    · exact ih (x / 6) (by omega) d hd

theorem sixVal_base6Digits (n : Nat) : sixVal (base6Digits n) = n := by
  refine Nat.strongRecOn (motive := fun x => sixVal (base6Digits x) = x) n ?_
  intro x ih
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp [sixVal]
  · rw [base6Digits_step hx, sixVal, ih (x / 6) (by omega)]
    omega

/-- Sum of base-6 digits (`S₆`). -/
def base6Sum : List Nat → Nat
  | [] => 0
  | d :: ds => d + base6Sum ds

/-- Base-6 mod-2 parity channel sum (`P₂(n) = ∑ (d_i % 2)`). -/
def base6ParitySum : List Nat → Nat
  | [] => 0
  | d :: ds => (d % 2) + base6ParitySum ds

/-- Base-6 mod-3 quotient channel sum (`Q₃(n) = ∑ (d_i / 2)`). -/
def base6TritSum : List Nat → Nat
  | [] => 0
  | d :: ds => (d / 2) + base6TritSum ds

@[simp] theorem base6Sum_nil : base6Sum [] = 0 := rfl
@[simp] theorem base6Sum_cons (d : Nat) (ds : List Nat) :
    base6Sum (d :: ds) = d + base6Sum ds := rfl
@[simp] theorem base6ParitySum_nil : base6ParitySum [] = 0 := rfl
@[simp] theorem base6ParitySum_cons (d : Nat) (ds : List Nat) :
    base6ParitySum (d :: ds) = (d % 2) + base6ParitySum ds := rfl
@[simp] theorem base6TritSum_nil : base6TritSum [] = 0 := rfl
@[simp] theorem base6TritSum_cons (d : Nat) (ds : List Nat) :
    base6TritSum (d :: ds) = (d / 2) + base6TritSum ds := rfl

theorem base6Sum_eq_parity_add_two_trit (ds : List Nat) :
    base6Sum ds = base6ParitySum ds + 2 * base6TritSum ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [base6Sum_cons, base6ParitySum_cons, base6TritSum_cons, ih]
    omega

private theorem all_zero_of_sixVal_zero (ds : List Nat) (hz : sixVal ds = 0) :
    ∀ d ∈ ds, d = 0 := by
  induction ds with
  | nil => intro d hd; simp at hd
  | cons d ds ih =>
    simp only [sixVal] at hz
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · omega
    · exact ih (by omega) x hx

private theorem base6Sum_eq_zero_of_all_zero (ds : List Nat) (h : ∀ d ∈ ds, d = 0) :
    base6Sum ds = 0 := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [base6Sum_cons, h d (by simp), ih (fun x hx => h x (by simp [hx]))]

private theorem base6ParitySum_eq_zero_of_all_zero (ds : List Nat) (h : ∀ d ∈ ds, d = 0) :
    base6ParitySum ds = 0 := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [base6ParitySum_cons, h d (by simp), ih (fun x hx => h x (by simp [hx]))]

private theorem base6TritSum_eq_zero_of_all_zero (ds : List Nat) (h : ∀ d ∈ ds, d = 0) :
    base6TritSum ds = 0 := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [base6TritSum_cons, h d (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem base6Sum_norm (ds : List Nat) (hd : ∀ d ∈ ds, d < 6) :
    base6Sum (base6Digits (sixVal ds)) = base6Sum ds := by
  induction ds with
  | nil => simp [sixVal]
  | cons d ds ih =>
    have hd0 : d < 6 := hd d (by simp)
    have hrest : ∀ x ∈ ds, x < 6 := fun x hx => hd x (by simp [hx])
    rcases Nat.eq_zero_or_pos (sixVal (d :: ds)) with hz | hpos
    · rw [hz, base6Digits_zero, base6Sum_nil]
      exact (base6Sum_eq_zero_of_all_zero (d :: ds) (all_zero_of_sixVal_zero (d :: ds) hz)).symm
    · rw [base6Digits_step hpos, base6Sum_cons, sixVal]
      have hmod : (d + 6 * sixVal ds) % 6 = d := by omega
      have hdiv : (d + 6 * sixVal ds) / 6 = sixVal ds := by omega
      rw [hmod, hdiv, ih hrest]
      rfl

theorem base6ParitySum_norm (ds : List Nat) (hd : ∀ d ∈ ds, d < 6) :
    base6ParitySum (base6Digits (sixVal ds)) = base6ParitySum ds := by
  induction ds with
  | nil => simp [sixVal]
  | cons d ds ih =>
    have hd0 : d < 6 := hd d (by simp)
    have hrest : ∀ x ∈ ds, x < 6 := fun x hx => hd x (by simp [hx])
    rcases Nat.eq_zero_or_pos (sixVal (d :: ds)) with hz | hpos
    · rw [hz, base6Digits_zero, base6ParitySum_nil]
      exact (base6ParitySum_eq_zero_of_all_zero (d :: ds)
        (all_zero_of_sixVal_zero (d :: ds) hz)).symm
    · rw [base6Digits_step hpos, base6ParitySum_cons, sixVal]
      have hmod : (d + 6 * sixVal ds) % 6 = d := by omega
      have hdiv : (d + 6 * sixVal ds) / 6 = sixVal ds := by omega
      rw [hmod, hdiv, ih hrest]
      rfl

theorem base6TritSum_norm (ds : List Nat) (hd : ∀ d ∈ ds, d < 6) :
    base6TritSum (base6Digits (sixVal ds)) = base6TritSum ds := by
  induction ds with
  | nil => simp [sixVal]
  | cons d ds ih =>
    have hd0 : d < 6 := hd d (by simp)
    have hrest : ∀ x ∈ ds, x < 6 := fun x hx => hd x (by simp [hx])
    rcases Nat.eq_zero_or_pos (sixVal (d :: ds)) with hz | hpos
    · rw [hz, base6Digits_zero, base6TritSum_nil]
      exact (base6TritSum_eq_zero_of_all_zero (d :: ds)
        (all_zero_of_sixVal_zero (d :: ds) hz)).symm
    · rw [base6Digits_step hpos, base6TritSum_cons, sixVal]
      have hmod : (d + 6 * sixVal ds) % 6 = d := by omega
      have hdiv : (d + 6 * sixVal ds) / 6 = sixVal ds := by omega
      rw [hmod, hdiv, ih hrest]
      rfl

theorem base6Sum_mul3Base6 (c : Nat) (ds : List Nat) :
    base6Sum (mul3Base6 c ds) = 3 * base6ParitySum ds + base6TritSum ds + c := by
  induction ds generalizing c with
  | nil => simp [mul3Base6, base6Sum, base6ParitySum, base6TritSum]
  | cons d ds ih =>
    simp only [mul3Base6, base6Sum_cons, base6ParitySum_cons, base6TritSum_cons, ih]
    omega

/-- **Exact Base-6 CRT Linear Transfer for `3n + c` (`c < 3`):**
    `2 * S₆(3n + c) = S₆(n) + 5 * P₂(n) + 2c`. -/
theorem two_mul_base6Sum_three_mul_add (n c : Nat) (hc : c < 3) :
    2 * base6Sum (base6Digits (3 * n + c)) =
      base6Sum (base6Digits n) + 5 * base6ParitySum (base6Digits n) + 2 * c := by
  have hm := mul3Base6_spec c (base6Digits n)
  rw [sixVal_base6Digits] at hm
  have hdigits := mul3Base6_digits c (base6Digits n) hc (base6Digits_lt_six n)
  have hnorm := base6Sum_norm (mul3Base6 c (base6Digits n)) hdigits
  rw [hm] at hnorm
  rw [hnorm, base6Sum_mul3Base6, base6Sum_eq_parity_add_two_trit (base6Digits n)]
  omega

/-- **Exact Base-6 CRT Linear Transfer for Halving (`m / 2`):**
    `2 * S₆(m / 2) = S₆(m) + 5 * P₂(m)` for every even `m`. -/
theorem two_mul_base6Sum_half {m : Nat} (hm : m % 2 = 0) :
    2 * base6Sum (base6Digits (m / 2)) =
      base6Sum (base6Digits m) + 5 * base6ParitySum (base6Digits m) := by
  have htail_val : sixVal (mul3Base6 0 (base6Digits m)).tail = m / 2 := by
    apply sixVal_tail_of_mul3 0 (base6Digits m) (by omega)
    rw [sixVal_base6Digits]
    omega
  have hdigits_full := mul3Base6_digits 0 (base6Digits m) (by omega) (base6Digits_lt_six m)
  have hhd_lt : ∃ x xs, mul3Base6 0 (base6Digits m) = x :: xs := by
    cases hd : mul3Base6 0 (base6Digits m) with
    | nil =>
      exfalso
      cases hds : base6Digits m with
      | nil => simp [hds, mul3Base6] at hd
      | cons d ds => simp [hds, mul3Base6] at hd
    | cons x xs => exact ⟨x, xs, rfl⟩
  obtain ⟨x, xs, hx⟩ := hhd_lt
  have hx0 : x = 0 := by
    have hsp := mul3Base6_spec 0 (base6Digits m)
    rw [sixVal_base6Digits, hx, sixVal] at hsp
    have hxlt : x < 6 := hdigits_full x (by rw [hx]; simp)
    omega
  have hxs_digits : ∀ y ∈ xs, y < 6 := fun y hy => hdigits_full y (by rw [hx]; simp [hy])
  have hnorm_tail : base6Sum (base6Digits (m / 2)) = base6Sum xs := by
    rw [← htail_val, hx, List.tail_cons]
    exact base6Sum_norm xs hxs_digits
  have hsum_full : base6Sum (mul3Base6 0 (base6Digits m)) = base6Sum xs := by
    rw [hx, hx0, base6Sum_cons, Nat.zero_add]
  rw [hnorm_tail, ← hsum_full, base6Sum_mul3Base6, base6Sum_eq_parity_add_two_trit (base6Digits m)]
  omega

/-- **Odd Shortcut Step Channel Transfer Law:**
    `4 * S₆(T(n)) = S₆(n) + 5 * P₂(n) + 10 * P₂(3n + 1) + 2` for every odd `n`. -/
theorem four_mul_base6Sum_odd_shortcut {n : Nat} (hn : n % 2 = 1) :
    4 * base6Sum (base6Digits (shortcutStep n)) =
      base6Sum (base6Digits n) + 5 * base6ParitySum (base6Digits n) +
        10 * base6ParitySum (base6Digits (3 * n + 1)) + 2 := by
  have hne : n % 2 ≠ 0 := by omega
  have hs : shortcutStep n = (3 * n + 1) / 2 := by unfold shortcutStep; simp [hne]
  have heven : (3 * n + 1) % 2 = 0 := by omega
  have h1 := two_mul_base6Sum_half heven
  have h2 := two_mul_base6Sum_three_mul_add n 1 (by omega)
  rw [← hs] at h1
  omega

/-- Signed channel transfer contribution on a single `shortcutStep` edge from `n`. -/
def stepChannelLHS (n : Nat) : Int :=
  if n % 2 = 0 then 2 * (base6TritSum (base6Digits n) : Int)
  else 3 * (base6TritSum (base6Digits n) : Int)

def stepChannelRHS (n : Nat) : Int :=
  if n % 2 = 0 then 4 * (base6ParitySum (base6Digits n) : Int)
  else (base6ParitySum (base6Digits n) : Int) + 5 * (base6ParitySum (base6Digits (3 * n + 1)) : Int) + 1

/-- **Per-Step Shortcut `(P₂, Q₃)` Channel Law:**
    `stepChannelLHS n - stepChannelRHS n = 2 * (S₆(n) - S₆(T(n)))`. -/
theorem stepChannelLHS_sub_RHS (n : Nat) :
    stepChannelLHS n - stepChannelRHS n =
      2 * (base6Sum (base6Digits n) : Int) - 2 * (base6Sum (base6Digits (shortcutStep n)) : Int) := by
  unfold stepChannelLHS stepChannelRHS
  rcases Nat.mod_two_eq_zero_or_one n with hpar | hpar
  · simp only [hpar, ↓reduceIte]
    have hs : shortcutStep n = n / 2 := by unfold shortcutStep; simp [hpar]
    have hh := two_mul_base6Sum_half hpar
    have hdec := base6Sum_eq_parity_add_two_trit (base6Digits n)
    rw [← hs] at hh
    omega
  · have hne : n % 2 ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    have hs := four_mul_base6Sum_odd_shortcut hpar
    have hdec := base6Sum_eq_parity_add_two_trit (base6Digits n)
    omega

/-- Orbit sums of `stepChannelLHS` and `stepChannelRHS` along `k` shortcut steps starting at `x`. -/
def orbitChannelLHS : Nat → Nat → Int
  | 0, _ => 0
  | k + 1, x => stepChannelLHS x + orbitChannelLHS k (shortcutStep x)

def orbitChannelRHS : Nat → Nat → Int
  | 0, _ => 0
  | k + 1, x => stepChannelRHS x + orbitChannelRHS k (shortcutStep x)

theorem orbitChannelLHS_sub_RHS (k x : Nat) :
    orbitChannelLHS k x - orbitChannelRHS k x =
      2 * (base6Sum (base6Digits x) : Int) -
        2 * (base6Sum (base6Digits (iterShortcut k x)) : Int) := by
  induction k generalizing x with
  | zero => simp [orbitChannelLHS, orbitChannelRHS, iterShortcut]
  | succ k ih =>
    simp only [orbitChannelLHS, orbitChannelRHS, iterShortcut]
    have h1 := stepChannelLHS_sub_RHS x
    have h2 := ih (shortcutStep x)
    omega

/-- **Closed Shortcut-Cycle Base-6 `(P₂, Q₃)` Channel Conservation:**
    around any `k`-step periodic shortcut orbit (`iterShortcut k x₀ = x₀`), the weighted `3`-trit
    channel `orbitChannelLHS k x₀` equals the `2`-parity channel `orbitChannelRHS k x₀`. -/
theorem shortcut_orbit_base6_channel_balance (k x₀ : Nat) (hcyc : iterShortcut k x₀ = x₀) :
    orbitChannelLHS k x₀ = orbitChannelRHS k x₀ := by
  have h := orbitChannelLHS_sub_RHS k x₀
  rw [hcyc] at h
  omega

private def base6Digits8 (n : Nat) : List Nat := base6DigitsFuel 8 n

private theorem base6Digits8_eq {n : Nat} (hn : n < 6 ^ 8) :
    base6Digits8 n = base6Digits n :=
  base6DigitsFuel_eq_base6Digits 8 n hn

private def stepChannelLHS8 (n : Nat) : Int :=
  if n % 2 = 0 then 2 * (base6TritSum (base6Digits8 n) : Int)
  else 3 * (base6TritSum (base6Digits8 n) : Int)

private def stepChannelRHS8 (n : Nat) : Int :=
  if n % 2 = 0 then 4 * (base6ParitySum (base6Digits8 n) : Int)
  else (base6ParitySum (base6Digits8 n) : Int) + 5 * (base6ParitySum (base6Digits8 (3 * n + 1)) : Int) + 1

private theorem stepChannelLHS8_eq {n : Nat} (hn : n < 6 ^ 8) :
    stepChannelLHS8 n = stepChannelLHS n := by
  simp only [stepChannelLHS8, stepChannelLHS, base6Digits8_eq hn]

private theorem stepChannelRHS8_eq {n : Nat} (hn : 3 * n + 1 < 6 ^ 8) :
    stepChannelRHS8 n = stepChannelRHS n := by
  simp only [stepChannelRHS8, stepChannelRHS, base6Digits8_eq (by omega : n < 6 ^ 8),
    base6Digits8_eq hn]

/-- Explicit Non-Vacuity Witness on the trivial shortcut cycle `[1, 2]`: both channels equal `2`. -/
example :
    orbitChannelLHS 2 1 = 2 ∧ orbitChannelRHS 2 1 = 2 ∧
      orbitChannelLHS 2 1 = orbitChannelRHS 2 1 := by
  have hs1 : shortcutStep 1 = 2 := by decide
  have hL : orbitChannelLHS 2 1 = stepChannelLHS8 1 + stepChannelLHS8 2 := by
    simp only [orbitChannelLHS, hs1]
    rw [← stepChannelLHS8_eq (n := 1) (by decide), ← stepChannelLHS8_eq (n := 2) (by decide)]
    omega
  have hR : orbitChannelRHS 2 1 = stepChannelRHS8 1 + stepChannelRHS8 2 := by
    simp only [orbitChannelRHS, hs1]
    rw [← stepChannelRHS8_eq (n := 1) (by decide), ← stepChannelRHS8_eq (n := 2) (by decide)]
    omega
  rw [hL, hR]
  decide

/-- Generalized linear orbit step for 4-foil separation (`3n - 1` or `5n + 1`). -/
private def genShortcutStep (a b : Int) (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else Int.toNat ((a * n + b) / 2)

private def orbitGenChannelLHS (a b : Int) : Nat → Nat → Int
  | 0, _ => 0
  | k + 1, x => stepChannelLHS x + orbitGenChannelLHS a b k (genShortcutStep a b x)

private def orbitGenChannelRHS (a b : Int) : Nat → Nat → Int
  | 0, _ => 0
  | k + 1, x => stepChannelRHS x + orbitGenChannelRHS a b k (genShortcutStep a b x)

private def orbitGenChannelLHS8 (a b : Int) : Nat → Nat → Int
  | 0, _ => 0
  | k + 1, x => stepChannelLHS8 x + orbitGenChannelLHS8 a b k (genShortcutStep a b x)

private def orbitGenChannelRHS8 (a b : Int) : Nat → Nat → Int
  | 0, _ => 0
  | k + 1, x => stepChannelRHS8 x + orbitGenChannelRHS8 a b k (genShortcutStep a b x)

/-- **Foil 1 Separation (`3n - 1` at `n = 5`, period `3`):**
    exact Base-6 `(P₂, Q₃)` conservation breaks (`10 ≠ 14`) when `+1` becomes `-1`. -/
theorem base6_channel_breaks_minus_cycle_5 :
    orbitGenChannelLHS 3 (-1) 3 5 = 10 ∧
    orbitGenChannelRHS 3 (-1) 3 5 = 14 ∧
    orbitGenChannelLHS 3 (-1) 3 5 ≠ orbitGenChannelRHS 3 (-1) 3 5 := by
  have hL : orbitGenChannelLHS 3 (-1) 3 5 = orbitGenChannelLHS8 3 (-1) 3 5 := by
    simp only [orbitGenChannelLHS, orbitGenChannelLHS8]
    rw [stepChannelLHS8_eq (by decide), stepChannelLHS8_eq (by decide),
      stepChannelLHS8_eq (by decide)]
  have hR : orbitGenChannelRHS 3 (-1) 3 5 = orbitGenChannelRHS8 3 (-1) 3 5 := by
    simp only [orbitGenChannelRHS, orbitGenChannelRHS8]
    rw [stepChannelRHS8_eq (by decide), stepChannelRHS8_eq (by decide),
      stepChannelRHS8_eq (by decide)]
  rw [hL, hR]
  decide

/-- **Foil 3 Separation (`5n + 1` at `n = 13`, period `7`):**
    exact Base-6 `(P₂, Q₃)` conservation breaks (`53 ≠ 35`) when `×3` becomes `×5`. -/
theorem base6_channel_breaks_five_cycle_13 :
    orbitGenChannelLHS 5 1 7 13 = 53 ∧
    orbitGenChannelRHS 5 1 7 13 = 35 ∧
    orbitGenChannelLHS 5 1 7 13 ≠ orbitGenChannelRHS 5 1 7 13 := by
  have hL : orbitGenChannelLHS 5 1 7 13 = orbitGenChannelLHS8 5 1 7 13 := by
    simp only [orbitGenChannelLHS, orbitGenChannelLHS8]
    rw [stepChannelLHS8_eq (by decide), stepChannelLHS8_eq (by decide),
      stepChannelLHS8_eq (by decide), stepChannelLHS8_eq (by decide),
      stepChannelLHS8_eq (by decide), stepChannelLHS8_eq (by decide),
      stepChannelLHS8_eq (by decide)]
  have hR : orbitGenChannelRHS 5 1 7 13 = orbitGenChannelRHS8 5 1 7 13 := by
    simp only [orbitGenChannelRHS, orbitGenChannelRHS8]
    rw [stepChannelRHS8_eq (by decide), stepChannelRHS8_eq (by decide),
      stepChannelRHS8_eq (by decide), stepChannelRHS8_eq (by decide),
      stepChannelRHS8_eq (by decide), stepChannelRHS8_eq (by decide),
      stepChannelRHS8_eq (by decide)]
  rw [hL, hR]
  decide

/-! ### 4. Parametric Infinite Base-6 Anagram Family (`base6AnagramSeed k`) -/

/-- Canonical list check ensuring no trailing MSB zeros so `base6Digits (sixVal ds) = ds`. -/
def IsCanonicalBase6 : List Nat → Prop
  | [] => True
  | [d] => 1 ≤ d ∧ d < 6
  | d :: d' :: ds => d < 6 ∧ IsCanonicalBase6 (d' :: ds)

private theorem isCanonicalBase6_cons_of_ne_nil {d : Nat} {ds : List Nat}
    (hd : d < 6) (hne : ds ≠ []) (hds : IsCanonicalBase6 ds) :
    IsCanonicalBase6 (d :: ds) := by
  cases ds with
  | nil => exact False.elim (hne rfl)
  | cons d' ds' => exact ⟨hd, hds⟩

private theorem sixVal_pos_of_canonical {d : Nat} {ds : List Nat}
    (h : IsCanonicalBase6 (d :: ds)) : 0 < sixVal (d :: ds) := by
  induction ds generalizing d with
  | nil =>
    simp only [IsCanonicalBase6] at h
    simp only [sixVal]
    omega
  | cons d' ds' ih =>
    simp only [IsCanonicalBase6] at h
    have hpos := ih h.2
    simp only [sixVal] at hpos ⊢
    omega

theorem base6Digits_of_sixVal_canonical (ds : List Nat) (h : IsCanonicalBase6 ds) :
    base6Digits (sixVal ds) = ds := by
  induction ds with
  | nil => simp [sixVal]
  | cons d ds ih =>
    have hpos := sixVal_pos_of_canonical h
    rw [base6Digits_step hpos]
    cases ds with
    | nil =>
      simp only [IsCanonicalBase6] at h
      simp only [sixVal]
      have hmod : (d + 6 * 0) % 6 = d := by omega
      have hdiv : (d + 6 * 0) / 6 = 0 := by omega
      rw [hmod, hdiv, base6Digits_zero]
    | cons d' ds' =>
      simp only [IsCanonicalBase6] at h
      have ih' := ih h.2
      simp only [sixVal]
      have hmod : (d + 6 * (d' + 6 * sixVal ds')) % 6 = d := by omega
      have hdiv : (d + 6 * (d' + 6 * sixVal ds')) / 6 = d' + 6 * sixVal ds' := by omega
      rw [hmod, hdiv]
      exact congrArg (d :: ·) ih'

private theorem sixVal_append (xs ys : List Nat) :
    sixVal (xs ++ ys) = sixVal xs + 6 ^ xs.length * sixVal ys := by
  induction xs with
  | nil => simp [sixVal]
  | cons x xs ih =>
    simp only [List.cons_append, sixVal, List.length_cons, Nat.pow_succ, ih]
    rw [Nat.mul_add, ← Nat.mul_assoc 6 (6 ^ xs.length), Nat.mul_comm 6 (6 ^ xs.length)]
    omega

private theorem sixVal_rep5_one (k : Nat) :
    sixVal (List.replicate k 5 ++ [1]) + 1 = 2 * 6 ^ k := by
  induction k with
  | zero => simp [sixVal]
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, sixVal, Nat.pow_succ] at ih ⊢
    omega

private theorem sixVal_rep5_two (k : Nat) :
    sixVal (List.replicate k 5 ++ [2]) + 1 = 3 * 6 ^ k := by
  induction k with
  | zero => simp [sixVal]
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, sixVal, Nat.pow_succ] at ih ⊢
    omega

private theorem rep5_tail_ne_nil (k z : Nat) : List.replicate k 5 ++ [z] ≠ [] := by
  intro h
  have hlen : (List.replicate k 5 ++ [z]).length = k + 1 := by simp
  rw [h] at hlen
  simp at hlen

private theorem isCanonical_rep5_tail {z : Nat} (hz : 1 ≤ z ∧ z < 6) (k : Nat) :
    IsCanonicalBase6 (List.replicate k 5 ++ [z]) := by
  induction k with
  | zero => simp [IsCanonicalBase6, hz]
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append]
    exact isCanonicalBase6_cons_of_ne_nil (by decide) (rep5_tail_ne_nil k z) ih

/-- Infinite parametric base-6 anagram family `2 * 6^(k + 3) - 113`. -/
def base6AnagramSeed (k : Nat) : Nat :=
  2 * 6 ^ (k + 3) - 113

theorem six_pow_ge_one (e : Nat) : 1 ≤ 6 ^ e := by
  induction e with
  | zero => decide
  | succ e ih => rw [Nat.pow_succ]; omega

private theorem six_pow_three_add_ge (k : Nat) : 216 ≤ 6 ^ (k + 3) := by
  have h1 : 1 ≤ 6 ^ k := six_pow_ge_one k
  rw [Nat.pow_add]
  have h216 : 6 ^ 3 = 216 := by decide
  rw [h216]
  exact Nat.le_trans (by decide : 216 ≤ 1 * 216) (Nat.mul_le_mul_right 216 h1)

private theorem six_pow_mod_two (e : Nat) (he : 1 ≤ e) : 6 ^ e % 2 = 0 := by
  have hsp : e = (e - 1) + 1 := by omega
  rw [hsp, Nat.pow_succ]
  omega

theorem base6AnagramSeed_odd (k : Nat) : base6AnagramSeed k % 2 = 1 := by
  unfold base6AnagramSeed
  have hge := six_pow_three_add_ge k
  omega

theorem base6AnagramSeed_strictMono (k : Nat) :
    base6AnagramSeed k < base6AnagramSeed (k + 1) := by
  unfold base6AnagramSeed
  have hge := six_pow_three_add_ge k
  have hp : 6 ^ (k + 1 + 3) = 6 ^ (k + 3) * 6 := by
    rw [show k + 1 + 3 = (k + 3) + 1 by omega, Nat.pow_succ]
  omega

theorem lt_base6AnagramSeed (k : Nat) : k < base6AnagramSeed k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hstep := base6AnagramSeed_strictMono k
    omega

theorem base6AnagramSeed_eight_gt_134m : 134217728 < base6AnagramSeed 8 := by
  decide

private theorem oddPart_two_mul_odd (m : Nat) (hm : m % 2 = 1) : oddPart (2 * m) = m := by
  have hpos : 0 < 2 * m ∧ (2 * m) % 2 = 0 := by omega
  have h1 : oddPart (2 * m) = oddPart ((2 * m) / 2) := by
    rw [oddPart]
    simp [hpos]
  have hdiv : (2 * m) / 2 = m := by omega
  have hno : ¬ (0 < m ∧ m % 2 = 0) := by omega
  have h2 : oddPart m = m := by
    rw [oddPart]
    simp [hno]
  rw [h1, hdiv, h2]

theorem syracuseStep_base6AnagramSeed (k : Nat) :
    syracuseStep (base6AnagramSeed k) = 3 * 6 ^ (k + 3) - 169 := by
  unfold syracuseStep base6AnagramSeed
  have hge := six_pow_three_add_ge k
  have heven : 6 ^ (k + 3) % 2 = 0 := six_pow_mod_two (k + 3) (by omega)
  have hmul : 3 * (2 * 6 ^ (k + 3) - 113) + 1 = 2 * (3 * 6 ^ (k + 3) - 169) := by omega
  have hodd : (3 * 6 ^ (k + 3) - 169) % 2 = 1 := by omega
  rw [hmul]
  exact oddPart_two_mul_odd _ hodd

theorem base6AnagramSeed_lt_syracuse (k : Nat) :
    base6AnagramSeed k < syracuseStep (base6AnagramSeed k) := by
  rw [syracuseStep_base6AnagramSeed]
  unfold base6AnagramSeed
  have hge := six_pow_three_add_ge k
  omega

theorem base6Digits_base6AnagramSeed (k : Nat) :
    base6Digits (base6AnagramSeed k) = [1, 5, 2] ++ List.replicate k 5 ++ [1] := by
  have hrep := isCanonical_rep5_tail (z := 1) (by decide) k
  have hne := rep5_tail_ne_nil k 1
  have hcan : IsCanonicalBase6 ([1, 5, 2] ++ List.replicate k 5 ++ [1]) := by
    rw [List.append_assoc]
    exact isCanonicalBase6_cons_of_ne_nil (by decide) (by simp)
      (isCanonicalBase6_cons_of_ne_nil (by decide) (by simp)
        (isCanonicalBase6_cons_of_ne_nil (by decide) hne hrep))
  have hval : sixVal ([1, 5, 2] ++ List.replicate k 5 ++ [1]) = base6AnagramSeed k := by
    rw [List.append_assoc, sixVal_append]
    have hpre : sixVal [1, 5, 2] = 103 := by decide
    have hlen : ([1, 5, 2] : List Nat).length = 3 := by decide
    have hrepVal := sixVal_rep5_one k
    have hge := six_pow_three_add_ge k
    have hp : 6 ^ (k + 3) = 216 * 6 ^ k := by
      rw [Nat.pow_add, Nat.mul_comm]
    unfold base6AnagramSeed
    rw [hpre, hlen]
    omega
  rw [← hval]
  exact base6Digits_of_sixVal_canonical _ hcan

theorem base6Digits_syracuseStep_base6AnagramSeed (k : Nat) :
    base6Digits (syracuseStep (base6AnagramSeed k)) = [5, 1, 1] ++ List.replicate k 5 ++ [2] := by
  have hrep := isCanonical_rep5_tail (z := 2) (by decide) k
  have hne := rep5_tail_ne_nil k 2
  have hcan : IsCanonicalBase6 ([5, 1, 1] ++ List.replicate k 5 ++ [2]) := by
    rw [List.append_assoc]
    exact isCanonicalBase6_cons_of_ne_nil (by decide) (by simp)
      (isCanonicalBase6_cons_of_ne_nil (by decide) (by simp)
        (isCanonicalBase6_cons_of_ne_nil (by decide) hne hrep))
  have hval : sixVal ([5, 1, 1] ++ List.replicate k 5 ++ [2]) = syracuseStep (base6AnagramSeed k) := by
    rw [List.append_assoc, sixVal_append, syracuseStep_base6AnagramSeed]
    have hpre : sixVal [5, 1, 1] = 47 := by decide
    have hlen : ([5, 1, 1] : List Nat).length = 3 := by decide
    have hrepVal := sixVal_rep5_two k
    have hge := six_pow_three_add_ge k
    have hp : 6 ^ (k + 3) = 216 * 6 ^ k := by
      rw [Nat.pow_add, Nat.mul_comm]
    rw [hpre, hlen]
    omega
  rw [← hval]
  exact base6Digits_of_sixVal_canonical _ hcan

/-- Exact multiset digit-count conservation along the infinite rising family `base6AnagramSeed k`. -/
theorem base6AnagramSeed_digit_count_eq (k d : Nat) :
    (base6Digits (syracuseStep (base6AnagramSeed k))).count d =
      (base6Digits (base6AnagramSeed k)).count d := by
  rw [base6Digits_syracuseStep_base6AnagramSeed, base6Digits_base6AnagramSeed]
  simp only [List.count_append, List.count_cons, List.count_nil, List.count_replicate]
  by_cases h1 : d = 1 <;> by_cases h2 : d = 2 <;> by_cases h5 : d = 5 <;>
    simp [h1, h2, h5] <;> omega

end CollatzLean
