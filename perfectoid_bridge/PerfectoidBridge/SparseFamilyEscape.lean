import PerfectoidBridge.Stage4ConditionalClosure
import CollatzLean.PopcountFour
import CollatzLean.CircuitTelescoping

namespace PerfectoidBridge

open CollatzLean

/-!
# Infinite-Family Sparsity Escape & Parametric Cycle Bit-Density Bounds

Upgrades fixed Hamming-weight exclusions (`popcount ≤ 9`) into infinite parametric theorems:

1. **Infinite Arbitrary-Popcount Well-Separated Family (`wellSeparated_syracuse_strict_drop_and_popcount_double`,
   `no_cycle_min_is_wellSeparated`):**
   Every well-separated sparse integer `sparseSum (a :: rest)` (arbitrarily many `1`-bits with
   gaps `≥ 2` and lowest gap `≥ 3`) satisfies `syracuseVal = 2`, strictly drops in 3 Collatz steps
   (`syracuseStep x < x`), never increases `(binPoly _).natDegree`, nearly doubles its Hamming
   weight (`2 * popcount x - 1`), and can never be the minimum of any Collatz cycle.
2. **Parametric Trough Bit-Density & Linear 1-Circuit Law (`trough_rising_chain_popcount_ge`,
   `one_circuit_linear_bit_density`):**
   Every rising chain `AllOddSteps a x` enforces `a ≤ popcount x`. On any nontrivial 1-circuit
   cycle `(a, b, n)`, this forces at least **`50%` binary bit density** (`bitLen n ≤ 2 * popcount n`,
   `(binPoly n).natDegree + 1 ≤ 2 * popcount n`) and **`111,203 ≤ popcount n`**.
3. **Parametric `m`-Circuit Pigeonhole Trough Obstruction (`m_circuit_exists_trough_popcount_ge_avg`,
   `m_le_15_exists_trough_popcount_12703`):**
   Any valid `m`-circuit cycle visits an odd trough vertex `y` with
   `totalOddCircuits cs ≤ m * popcount y`, jumping for all `m ≤ 15` to **`12,703 ≤ popcount y`**.
-/

/-- Exact halving invariance of Hamming weight under `oddPart`. -/
theorem popcount_oddPart_eq (z : ℕ) : popcount (oddPart z) = popcount z := by
  refine Nat.strongRecOn (motive := fun m => popcount (oddPart m) = popcount m) z ?_
  intro m ih
  rw [oddPart]
  split
  · rename_i hm
    have hrec := ih (m / 2) (by omega)
    have hm_eq : m = 2 * (m / 2) := by omega
    calc
      popcount (oddPart (m / 2)) = popcount (m / 2) := hrec
      _ = popcount (2 * (m / 2)) := (popcount_mul_two (m / 2)).symm
      _ = popcount m := congrArg popcount hm_eq.symm
  · rfl

/-- Invariance of Hamming weight across a full Syracuse step:
    `popcount (syracuseStep x) = popcount (3 * x + 1)`. -/
theorem popcount_syracuseStep_eq (x : ℕ) :
    popcount (syracuseStep x) = popcount (3 * x + 1) :=
  popcount_oddPart_eq (3 * x + 1)

private theorem wellSeparated_head_ge_three :
    ∀ (tail : List ℕ) (c : ℕ), WellSeparatedExps (c :: tail) → 3 ≤ c
  | [], _, h => h
  | d :: tail', _, h =>
    have hd : 3 ≤ d := wellSeparated_head_ge_three tail' d h.2
    by have := h.1; omega

private theorem sparseSum_mod_eight (exps : List ℕ) (hsep : WellSeparatedExps exps) :
    sparseSum exps % 8 = 1 := by
  induction exps with
  | nil => rfl
  | cons c tail ih =>
    have hc3 : 3 ≤ c := wellSeparated_head_ge_three tail c hsep
    have hsep_tail : WellSeparatedExps tail := by
      cases tail with
      | nil => trivial
      | cons d rest => exact hsep.2
    have hih := ih hsep_tail
    have h8_dvd : 8 ∣ 2 ^ c := by
      have hsplit : c = 3 + (c - 3) := by omega
      rw [hsplit, Nat.pow_add]
      exact ⟨2 ^ (c - 3), by norm_num⟩
    rcases h8_dvd with ⟨q, hq⟩
    change (2 ^ c + sparseSum tail) % 8 = 1
    rw [hq]
    omega

/-- Every nonempty well-separated sparse integer `x = sparseSum (a :: rest)` (`x ≡ 1 (mod 8)`)
    has exact `2`-adic valuation `syracuseVal x = 2` and `4 * syracuseStep x = 3 * x + 1`. -/
theorem wellSeparated_syracuse_val_and_bound (a : ℕ) (rest : List ℕ)
    (hsep : WellSeparatedExps (a :: rest)) :
    syracuseVal (sparseSum (a :: rest)) = 2 ∧
    4 * syracuseStep (sparseSum (a :: rest)) = 3 * sparseSum (a :: rest) + 1 := by
  set x := sparseSum (a :: rest)
  have hmod8 : x % 8 = 1 := sparseSum_mod_eight (a :: rest) hsep
  let q := x / 8
  have hx_eq : x = 8 * q + 1 := by omega
  have h3x : 3 * x + 1 = 4 * (6 * q + 1) := by omega
  have h6q_odd : (6 * q + 1) % 2 = 1 := by omega
  have hv0 : val2 (6 * q + 1) = 0 := by
    rw [val2]
    split <;> omega
  have hv1 : val2 (2 * (6 * q + 1)) = 1 := by
    rw [val2]
    split
    · have hdiv : (2 * (6 * q + 1)) / 2 = 6 * q + 1 := by omega
      rw [hdiv, hv0]
    · omega
  have hv2 : val2 (4 * (6 * q + 1)) = 2 := by
    rw [val2]
    split
    · have hdiv : (4 * (6 * q + 1)) / 2 = 2 * (6 * q + 1) := by omega
      rw [hdiv, hv1]
    · omega
  have hsval : syracuseVal x = 2 := by
    unfold syracuseVal
    rw [h3x, hv2]
  have hfac := two_pow_val2_mul_oddPart (3 * x + 1) (by omega)
  change 2 ^ syracuseVal x * syracuseStep x = 3 * x + 1 at hfac
  rw [hsval] at hfac
  exact ⟨hsval, by norm_num at hfac; omega⟩

private theorem bitLen_mono_sf {u v : ℕ} (h : u ≤ v) : bitLen u ≤ bitLen v := by
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · rw [bitLen]; simp
  · have hv : 1 ≤ v := by omega
    have hlow : 2 ^ (bitLen u - 1) ≤ u := two_pow_bitLen_sub_one_le u hu
    have hup : v < 2 ^ bitLen v := lt_two_pow_bitLen v
    have hp : 2 ^ (bitLen u - 1) < 2 ^ bitLen v := by omega
    have hexp : bitLen u - 1 < bitLen v := by
      by_contra hge
      have hle : bitLen v ≤ bitLen u - 1 := by omega
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hle
      omega
    omega

/-- Parametric Infinite-Family Escape Law:
    for every `k = rest.length + 2` bits, any well-separated sparse integer `x = sparseSum (a :: rest)`
    nearly doubles its Hamming weight (`popcount (syracuseStep x) = 2 * k - 1`) while strictly
    dropping in value (`syracuseStep x < x`) and never increasing its Breuil–Kisin polynomial degree. -/
theorem wellSeparated_syracuse_strict_drop_and_popcount_double (a : ℕ) (rest : List ℕ)
    (hsep : WellSeparatedExps (a :: rest)) :
    popcount (sparseSum (a :: rest)) = rest.length + 2 ∧
    popcount (syracuseStep (sparseSum (a :: rest))) = 2 * (rest.length + 2) - 1 ∧
    syracuseStep (sparseSum (a :: rest)) < sparseSum (a :: rest) ∧
    (binPoly (syracuseStep (sparseSum (a :: rest)))).natDegree ≤
      (binPoly (sparseSum (a :: rest))).natDegree := by
  set x := sparseSum (a :: rest)
  obtain ⟨hodd, hpop, hstep_pop⟩ := sparse_bits_jump_popcount (a :: rest) hsep
  have hc1 : iterCollatz 1 x = 3 * x + 1 := by
    simp only [iterCollatz, collatzStep]
    have hne : x % 2 ≠ 0 := by omega
    simp [hne]
  rw [hc1, ← popcount_syracuseStep_eq x] at hstep_pop
  have ha3 : 3 ≤ a := wellSeparated_head_ge_three rest a hsep
  have hrest_pos : 1 ≤ sparseSum rest := by
    cases rest with
    | nil => simp [sparseSum]
    | cons hd _ =>
      simp only [sparseSum]
      have : 1 ≤ 2 ^ hd := Nat.one_le_pow hd 2 (by omega)
      omega
  have hx_ge : 8 ≤ x := by
    have h23 : 2 ^ 3 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide : 0 < 2) ha3
    have hsum : x = 2 ^ a + sparseSum rest := rfl
    omega
  obtain ⟨_, h4eq⟩ := wellSeparated_syracuse_val_and_bound a rest hsep
  have h4eq' : 4 * syracuseStep x = 3 * x + 1 := h4eq
  have hlt : syracuseStep x < x := by omega
  have hs_pos : 1 ≤ syracuseStep x := oddPart_pos (3 * x + 1) (by omega)
  have hb_s := natDegree_binPoly_add_one_eq_bitLen hs_pos
  have hb_x := natDegree_binPoly_add_one_eq_bitLen (by omega : 1 ≤ x)
  have hmono := bitLen_mono_sf (Nat.le_of_lt hlt)
  simp only [List.length_cons] at hpop hstep_pop
  refine ⟨hpop, by omega, hlt, by omega⟩

private theorem iterCollatz_three_of_mod8_one (x : ℕ) (hmod8 : x % 8 = 1)
    (h4 : 4 * syracuseStep x = 3 * x + 1) : iterCollatz 3 x = syracuseStep x := by
  have hx_odd : x % 2 ≠ 0 := by omega
  have h1 : collatzStep x = 3 * x + 1 := by unfold collatzStep; simp [hx_odd]
  have hev1 : (3 * x + 1) % 2 = 0 := by omega
  have h2 : collatzStep (3 * x + 1) = (3 * x + 1) / 2 := by unfold collatzStep; simp [hev1]
  have hev2 : ((3 * x + 1) / 2) % 2 = 0 := by omega
  have h3 : collatzStep ((3 * x + 1) / 2) = ((3 * x + 1) / 2) / 2 := by
    unfold collatzStep; simp [hev2]
  change collatzStep (collatzStep (collatzStep x)) = syracuseStep x
  rw [h1, h2, h3]
  omega

/-- No element of the infinite well-separated sparse family `sparseSum (a :: rest)` (for any
    arbitrarily large Hamming weight) can ever be the minimum of any Collatz cycle. -/
theorem no_cycle_min_is_wellSeparated (a : ℕ) (rest : List ℕ)
    (hsep : WellSeparatedExps (a :: rest)) (p : ℕ) (_hp : 1 ≤ p)
    (_hcyc : iterCollatz p (sparseSum (a :: rest)) = sparseSum (a :: rest)) :
    ∃ j, 1 ≤ j ∧ iterCollatz j (sparseSum (a :: rest)) < sparseSum (a :: rest) := by
  set x := sparseSum (a :: rest)
  have hmod8 : x % 8 = 1 := sparseSum_mod_eight (a :: rest) hsep
  obtain ⟨_, h4eq⟩ := wellSeparated_syracuse_val_and_bound a rest hsep
  have hlt := (wellSeparated_syracuse_strict_drop_and_popcount_double a rest hsep).2.2.1
  exact ⟨3, by decide, by rw [iterCollatz_three_of_mod8_one x hmod8 h4eq]; exact hlt⟩

private theorem three_pow_mod_two_sf (t : ℕ) : (3 ^ t) % 2 = 1 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Nat.pow_succ]; omega

private theorem two_pow_dvd_of_mul_three_pow_sf (a : ℕ) :
    ∀ (t m k : ℕ), 2 ^ a * k = 3 ^ t * m → ∃ q, m = 2 ^ a * q := by
  induction a with
  | zero =>
    intro _ m _ _
    exact ⟨m, by simp⟩
  | succ a ih =>
    intro t m k h
    have hpow2 : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow2, Nat.mul_assoc] at h
    have h3 : (3 ^ t) % 2 = 1 := three_pow_mod_two_sf t
    have hm_even : m % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
      · exact hm0
      · have hodd_rhs : (3 ^ t * m) % 2 = 1 := by
          rw [Nat.mul_mod, h3, hm1]
        omega
    have hm_eq : m = 2 * (m / 2) := by omega
    have hdiv : 2 ^ a * k = 3 ^ t * (m / 2) := by
      have h' : 2 * (2 ^ a * k) = 2 * (3 ^ t * (m / 2)) := by
        calc
          2 * (2 ^ a * k) = 3 ^ t * (2 * (m / 2)) := by rw [← hm_eq]; exact h
          _ = 2 * (3 ^ t * (m / 2)) := Nat.mul_left_comm (3 ^ t) 2 (m / 2)
      omega
    obtain ⟨q, hq⟩ := ih t (m / 2) k hdiv
    refine ⟨q, ?_⟩
    calc
      m = 2 * (m / 2) := hm_eq
      _ = 2 * (2 ^ a * q) := by rw [hq]
      _ = 2 ^ (a + 1) * q := by rw [hpow2, Nat.mul_assoc]

private theorem popcount_two_pow_sub_one_sf (L : ℕ) : popcount (2 ^ L - 1) = L := by
  induction L with
  | zero => simp [popcount_zero]
  | succ L ih =>
    have hpow : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by omega)
    have hpos : 0 < 2 ^ (L + 1) - 1 := by rw [Nat.pow_succ]; omega
    rw [popcount_step (2 ^ (L + 1) - 1) hpos]
    have hd : (2 ^ (L + 1) - 1) / 2 = 2 ^ L - 1 := by rw [Nat.pow_succ]; omega
    have hm : (2 ^ (L + 1) - 1) % 2 = 1 := by rw [Nat.pow_succ]; omega
    rw [hd, hm, ih]

/-- Parametric Trough Trailing-Ones Popcount Law:
    any rising chain `AllOddSteps a x` forces `a ≤ popcount x`. -/
theorem trough_rising_chain_popcount_ge (a x : ℕ) (hodd : AllOddSteps a x) :
    a ≤ popcount x := by
  have hrise := steiner_rising_chain a x hodd
  obtain ⟨q, hq⟩ := two_pow_dvd_of_mul_three_pow_sf a a (x + 1) (iterShortcut a x + 1) hrise
  have hq_pos : 1 ≤ q := by
    by_cases hq0 : q = 0
    · rw [hq0, Nat.mul_zero] at hq
      omega
    · omega
  have h2a_pos : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by omega)
  have hx_decomp : x = 2 ^ a * (q - 1) + (2 ^ a - 1) := by
    have hmul : 2 ^ a * q = 2 ^ a * (q - 1) + 2 ^ a := by
      have : q = (q - 1) + 1 := by omega
      conv_lhs => rw [this, Nat.mul_add, Nat.mul_one]
    omega
  have hr_lt : 2 ^ a - 1 < 2 ^ a := by omega
  rw [hx_decomp, popcount_add_mul_two_pow a (q - 1) (2 ^ a - 1) hr_lt,
    popcount_two_pow_sub_one_sf a]
  omega

/-- Linear `50%` Bit-Density & `111,203`-Popcount Theorem on 1-Circuit Cycles:
    every nontrivial 1-circuit Collatz cycle `(a, b, n)` satisfies
    `bitLen n ≤ 2 * popcount n`, `(binPoly n).natDegree + 1 ≤ 2 * popcount n`,
    and `111,203 ≤ popcount n`. -/
theorem one_circuit_linear_bit_density (a b n : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hn : 1 ≤ n)
    (hodd : AllOddSteps a n) (heven : AllEvenSteps b (iterShortcut a n))
    (hcyc : iterShortcut (a + b) n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    bitLen n ≤ 2 * popcount n ∧
    (binPoly n).natDegree + 1 ≤ 2 * popcount n ∧
    111203 ≤ popcount n := by
  have hpop_ge : a ≤ popcount n := trough_rising_chain_popcount_ge a n hodd
  have ha111 : 111203 ≤ a :=
    (steiner_one_circuit_high_bound a b n ha hb hn hodd heven hcyc hnontriv).1
  have hratio : 3 ^ a < 2 ^ (a + b) :=
    (steiner_one_circuit_exponential_squeeze a b n ha hb hn hodd heven hcyc hnontriv).2.1
  have h1c := steiner_one_circuit_eq a b n hodd heven hcyc
  have hdiff : (2 ^ (a + b) - 3 ^ a) * n = 3 ^ a - 2 ^ a := by
    rw [Nat.sub_mul]
    have hle_mul : 3 ^ a * n ≤ 2 ^ (a + b) * n := Nat.mul_le_mul_right n (Nat.le_of_lt hratio)
    omega
  have hn_le_mul : n ≤ (2 ^ (a + b) - 3 ^ a) * n :=
    Nat.le_mul_of_pos_left n (by omega : 1 ≤ 2 ^ (a + b) - 3 ^ a)
  have h3lt4 : 3 ^ a < 4 ^ a := Nat.pow_lt_pow_left (by decide : 3 < 4) (by omega)
  have h4eq2 : 4 ^ a = 2 ^ (2 * a) := by
    calc
      4 ^ a = (2 ^ 2) ^ a := by norm_num
      _ = 2 ^ (2 * a) := (Nat.pow_mul 2 2 a).symm
  have hn_lt : n < 2 ^ (2 * a) := by
    rw [← h4eq2]
    have h2a_pos : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by omega)
    calc
      n ≤ (2 ^ (a + b) - 3 ^ a) * n := hn_le_mul
      _ = 3 ^ a - 2 ^ a := hdiff
      _ < 3 ^ a := by omega
      _ < 4 ^ a := h3lt4
  have hbl_low : 2 ^ (bitLen n - 1) ≤ n := two_pow_bitLen_sub_one_le n hn
  have hpow_lt : 2 ^ (bitLen n - 1) < 2 ^ (2 * a) := by omega
  have hexp_lt : bitLen n - 1 < 2 * a := by
    by_contra hge
    have hle : 2 * a ≤ bitLen n - 1 := by omega
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hle
    omega
  have hdeg_eq : (binPoly n).natDegree + 1 = bitLen n := natDegree_binPoly_add_one_eq_bitLen hn
  exact ⟨by omega, by omega, by omega⟩

/-- Parametric `m`-Circuit Pigeonhole Trough Popcount Theorem:
    any valid nonempty `m`-circuit cycle visits an odd trough vertex `y = iterShortcut d x₀`
    whose Hamming weight obeys `totalOddCircuits cs ≤ cs.length * popcount y`. -/
theorem m_circuit_exists_trough_popcount_ge_avg (cs : List (ℕ × ℕ)) (x₀ : ℕ)
    (hne : cs ≠ []) (hv : ValidCircuits cs x₀) :
    ∃ d, (iterShortcut d x₀) % 2 = 1 ∧
      totalOddCircuits cs ≤ cs.length * popcount (iterShortcut d x₀) := by
  induction cs generalizing x₀ with
  | nil => contradiction
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    obtain ⟨ha, _, hodd, _, hrest⟩ := hv
    have hx₀_odd : x₀ % 2 = 1 := by
      have ha1 : a = (a - 1) + 1 := by omega
      rw [ha1, AllOddSteps] at hodd
      exact hodd.1
    have hpop_a : a ≤ popcount x₀ := trough_rising_chain_popcount_ge a x₀ hodd
    cases rest with
    | nil =>
      refine ⟨0, ?_, ?_⟩
      · simpa [iterShortcut] using hx₀_odd
      · simp only [totalOddCircuits, List.length_singleton, Nat.add_zero, Nat.one_mul,
          iterShortcut]
        exact hpop_a
    | cons ab2 rest2 =>
      have hne' : ab2 :: rest2 ≠ [] := by simp
      obtain ⟨d', hd'_odd, hd'_le⟩ := ih (iterShortcut (a + b) x₀) hne' hrest
      rcases Nat.le_total (popcount x₀) (popcount (iterShortcut d' (iterShortcut (a + b) x₀))) with
          hle | hge
      · refine ⟨(a + b) + d', ?_, ?_⟩
        · rw [iterShortcut_add]
          exact hd'_odd
        · rw [iterShortcut_add]
          change a + totalOddCircuits (ab2 :: rest2) ≤
            ((ab2 :: rest2).length + 1) * popcount (iterShortcut d' (iterShortcut (a + b) x₀))
          rw [Nat.add_mul, Nat.one_mul]
          omega
      · refine ⟨0, ?_, ?_⟩
        · simpa [iterShortcut] using hx₀_odd
        · simp only [iterShortcut]
          change a + totalOddCircuits (ab2 :: rest2) ≤ ((ab2 :: rest2).length + 1) * popcount x₀
          have hmul : (ab2 :: rest2).length * popcount (iterShortcut d' (iterShortcut (a + b) x₀)) ≤
              (ab2 :: rest2).length * popcount x₀ := Nat.mul_le_mul_left _ hge
          rw [Nat.add_mul, Nat.one_mul]
          omega

/-- Corollary (`m ≤ 15`): combining `m_circuit_exists_trough_popcount_ge_avg` with
    `simons_de_weger_15_circuits_492k_bound` (`190,537 ≤ totalOddCircuits cs`) proves every
    nontrivial Collatz cycle with at most `15` circuits visits an odd trough vertex `y` with
    **`12,703 ≤ popcount y`** (`1,270×` stronger than the global `10 ≤ popcount` floor). -/
theorem m_le_15_exists_trough_popcount_12703 (cs : List (ℕ × ℕ)) (n : ℕ)
    (hne : cs ≠ []) (hm15 : cs.length ≤ 15) (hn : 1 ≤ n) (hv : ValidCircuits cs n)
    (hcyc : iterShortcut (totalStepsCircuits cs) n = n)
    (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    ∃ d, (iterShortcut d n) % 2 = 1 ∧ 12703 ≤ popcount (iterShortcut d n) := by
  have ho_ge := (simons_de_weger_15_circuits_492k_bound cs n hne hm15 hn hv hcyc hnontriv).1
  obtain ⟨d, hd_odd, hd_avg⟩ := m_circuit_exists_trough_popcount_ge_avg cs n hne hv
  have hmul : cs.length * popcount (iterShortcut d n) ≤ 15 * popcount (iterShortcut d n) :=
    Nat.mul_le_mul_right _ hm15
  exact ⟨d, hd_odd, by omega⟩

end PerfectoidBridge
