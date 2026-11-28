import PerfectoidBridge.Stage6ExperimentalValidation
import Mathlib.Algebra.Polynomial.HasseDeriv

namespace PerfectoidBridge

open scoped BigOperators
open Polynomial CollatzLean

noncomputable section

/-!
# Stage 7: Machine-Verified Outcomes of Generation-2 Ideas 6–9 (`Stage7Gen2Validation`)

Formalizes the surviving theorems and refutation witnesses from testing Generation-2 candidate
ideas in `notes/EXPERIMENTAL_RESULTS_GEN2_IDEAS.md`:

1. **Experiment 6 Refutation (`one_circuit_trough_134217771_witness`, `no_one_circuit_trough_linear_lyapunov_above_134m`, `two_circuit_trough_134224735_witness`):**
   Proves that evaluating at variable-horizon circuit troughs `K(n) = a(n) + b(n)` still fails to
   give a linear `(g(n), popcount, onesRuns)` Lyapunov function above `2^27`:
   `n₁ = 134,217,771` rises across `[(2, 1)]` to `150,994,993` with unchanged `(popcount = 5, onesRuns = 4)`,
   and `n₂ = 134,224,735` rises across `[(5, 5), (7, 1)]` to `272,112,007` with unchanged `(popcount = 11, onesRuns = 5)`.
2. **Experiment 7 Survivors (`three_pow_add_one_not_dvd_eight`, `mersenne_single_fall_not_allOddSteps_two`, `nontrivial_cycle_exists_multi_halving_fall_le_9125`):**
   Proves `¬ (8 ∣ 3^a + 1)` for all `a`, preventing any pure Mersenne chain `x₀ = 2^a - 1` (`q = 1`)
   from taking `b₁ = 1` into `a₂ ≥ 2`, and proves that every nontrivial Collatz cycle with
   `m ≤ 9,125` circuits has `9,126 ≤ evenFallSumCircuits cs` and at least one circuit with `2 ≤ bᵢ`.
3. **Experiment 8 Survivor (`periodic_syracuse_bk_higher_hasse_conservation`):**
   Extends Stage 6's `k = 1` bit-moment law to the **all-`k ≥ 2` Hasse-derivative moment tower**
   around any closed Syracuse orbit (`iterSyracuse o x = x`).
4. **Experiment 9 Survivor (`syracuseStep_binPoly_eval_neg_one_not_dvd_three`, `ghost_plus_one_loop_breaks_eval_neg_one`, `ghost_minus_one_loop_breaks_eval_neg_one`):**
   Proves `3 ∤ (binPoly (syracuseStep z)).eval (-1)` universally and proves that tracking integer-valued
   `(binPoly n).eval (-1)` breaks **both** Stage-6 `2`-adic ghost self-loops (`2^(L+2) + 1` and `2^(L+1) - 1`).
-/

/-! ### 1. Experiment 6: Refutation of Circuit-Trough Variable-Horizon Lyapunov Potentials -/

private theorem one_circuit_step_134217771 :
    ValidCircuits [(2, 1)] 134217771 ∧ iterShortcut 3 134217771 = 150994993 := by
  have hs0 : shortcutStep 134217771 = 201326657 := by decide
  have hs1 : shortcutStep 201326657 = 301989986 := by decide
  have hs2 : shortcutStep 301989986 = 150994993 := by decide
  have hit2 : iterShortcut 2 134217771 = 301989986 := by
    simp only [iterShortcut, hs0, hs1]
  have hit3 : iterShortcut 3 134217771 = 150994993 := by
    simp only [iterShortcut, hs0, hs1, hs2]
  have hodd : AllOddSteps 2 134217771 := by
    refine ⟨by decide, ?_⟩
    rw [hs0]
    exact ⟨by decide, trivial⟩
  have heven : AllEvenSteps 1 (iterShortcut 2 134217771) := by
    rw [hit2]
    exact ⟨by decide, trivial⟩
  exact ⟨⟨by decide, by decide, hodd, heven, trivial⟩, hit3⟩

/-- Explicit 1-circuit trough witness above `2^27`: `n₁ = 134,217,771` executes one canonical
    `(2, 1)` circuit to `150,994,993 > n₁` with identical `popcount = 5` and `onesRuns = 4`. -/
theorem one_circuit_trough_134217771_witness :
    134217728 < 134217771 ∧
    ValidCircuits [(2, 1)] 134217771 ∧
    iterShortcut 3 134217771 = 150994993 ∧
    popcount 150994993 = popcount 134217771 ∧
    onesRuns 150994993 = onesRuns 134217771 := by
  have hpr : popcount 150994993 = popcount 134217771 ∧
      onesRuns 150994993 = onesRuns 134217771 := by
    decide
  exact ⟨by decide, one_circuit_step_134217771.1, one_circuit_step_134217771.2, hpr.1, hpr.2⟩

/-- Even evaluating strictly at variable-horizon 1-circuit troughs `K(n) = a + b`, no linear
    potential `g n + α * popcount n + β * onesRuns n` (`StrictMono g`) drops for all `n > 2^27`. -/
theorem no_one_circuit_trough_linear_lyapunov_above_134m
    (g : ℕ → ℝ) (hg : StrictMono g) (α β : ℝ) :
    ∃ n a b : ℕ, 134217728 < n ∧ 1 ≤ a ∧ 1 ≤ b ∧ ValidCircuits [(a, b)] n ∧
      g n + α * (popcount n : ℝ) + β * (onesRuns n : ℝ) <
        g (iterShortcut (a + b) n) + α * (popcount (iterShortcut (a + b) n) : ℝ) +
          β * (onesRuns (iterShortcut (a + b) n) : ℝ) := by
  refine ⟨134217771, 2, 1, by decide, by decide, by decide, one_circuit_step_134217771.1, ?_⟩
  rw [show (2 + 1 : ℕ) = 3 by rfl, one_circuit_step_134217771.2,
    one_circuit_trough_134217771_witness.2.2.2.1,
    one_circuit_trough_134217771_witness.2.2.2.2]
  have hlt := hg (by decide : 134217771 < 150994993)
  linarith

/-- Explicit 2-circuit trough witness above `2^27`: `n₂ = 134,224,735` rises across `[(5, 5), (7, 1)]`
    to `272,112,007 > n₂` with `popcount = 11` and `onesRuns = 5` both unchanged. -/
theorem two_circuit_trough_134224735_witness :
    134217728 < 134224735 ∧
    ValidCircuits [(5, 5), (7, 1)] 134224735 ∧
    iterShortcut 18 134224735 = 272112007 ∧
    popcount 272112007 = popcount 134224735 ∧
    onesRuns 272112007 = onesRuns 134224735 := by
  have h0 : shortcutStep 134224735 = 201337103 := by decide
  have h1 : shortcutStep 201337103 = 302005655 := by decide
  have h2 : shortcutStep 302005655 = 453008483 := by decide
  have h3 : shortcutStep 453008483 = 679512725 := by decide
  have h4 : shortcutStep 679512725 = 1019269088 := by decide
  have h5 : shortcutStep 1019269088 = 509634544 := by decide
  have h6 : shortcutStep 509634544 = 254817272 := by decide
  have h7 : shortcutStep 254817272 = 127408636 := by decide
  have h8 : shortcutStep 127408636 = 63704318 := by decide
  have h9 : shortcutStep 63704318 = 31852159 := by decide
  have h10 : shortcutStep 31852159 = 47778239 := by decide
  have h11 : shortcutStep 47778239 = 71667359 := by decide
  have h12 : shortcutStep 71667359 = 107501039 := by decide
  have h13 : shortcutStep 107501039 = 161251559 := by decide
  have h14 : shortcutStep 161251559 = 241877339 := by decide
  have h15 : shortcutStep 241877339 = 362816009 := by decide
  have h16 : shortcutStep 362816009 = 544224014 := by decide
  have h17 : shortcutStep 544224014 = 272112007 := by decide
  have hit5 : iterShortcut 5 134224735 = 1019269088 := by
    simp only [iterShortcut, h0, h1, h2, h3, h4]
  have hit10 : iterShortcut 10 134224735 = 31852159 := by
    rw [show (10 : ℕ) = 5 + 5 by rfl, iterShortcut_add, hit5]
    simp only [iterShortcut, h5, h6, h7, h8, h9]
  have hit17 : iterShortcut 7 31852159 = 544224014 := by
    simp only [iterShortcut, h10, h11, h12, h13, h14, h15, h16]
  have hit18 : iterShortcut 18 134224735 = 272112007 := by
    rw [show (18 : ℕ) = 10 + 8 by rfl, iterShortcut_add, hit10]
    simp only [iterShortcut, h10, h11, h12, h13, h14, h15, h16, h17]
  have hall_odd1 : AllOddSteps 5 134224735 := by
    refine ⟨by decide, ?_⟩
    rw [h0]
    refine ⟨by decide, ?_⟩
    rw [h1]
    refine ⟨by decide, ?_⟩
    rw [h2]
    refine ⟨by decide, ?_⟩
    rw [h3]
    exact ⟨by decide, trivial⟩
  have hall_even1 : AllEvenSteps 5 (iterShortcut 5 134224735) := by
    rw [hit5]
    refine ⟨by decide, ?_⟩
    rw [h5]
    refine ⟨by decide, ?_⟩
    rw [h6]
    refine ⟨by decide, ?_⟩
    rw [h7]
    refine ⟨by decide, ?_⟩
    rw [h8]
    exact ⟨by decide, trivial⟩
  have hall_odd2 : AllOddSteps 7 31852159 := by
    refine ⟨by decide, ?_⟩
    rw [h10]
    refine ⟨by decide, ?_⟩
    rw [h11]
    refine ⟨by decide, ?_⟩
    rw [h12]
    refine ⟨by decide, ?_⟩
    rw [h13]
    refine ⟨by decide, ?_⟩
    rw [h14]
    refine ⟨by decide, ?_⟩
    rw [h15]
    exact ⟨by decide, trivial⟩
  have hall_even2 : AllEvenSteps 1 (iterShortcut 7 31852159) := by
    rw [hit17]
    exact ⟨by decide, trivial⟩
  have hv2 : ValidCircuits [(7, 1)] (iterShortcut 10 134224735) := by
    rw [hit10]
    exact ⟨by decide, by decide, hall_odd2, hall_even2, trivial⟩
  have hv : ValidCircuits [(5, 5), (7, 1)] 134224735 :=
    ⟨by decide, by decide, hall_odd1, hall_even1, hv2⟩
  have hpr : popcount 272112007 = popcount 134224735 ∧
      onesRuns 272112007 = onesRuns 134224735 := by
    decide
  exact ⟨by decide, hv, hit18, hpr.1, hpr.2⟩

/-- Even evaluating strictly at variable-horizon 2-circuit troughs `K(n) = a₁ + b₁ + a₂ + b₂`,
    no linear potential `g n + α * popcount n + β * onesRuns n` (`StrictMono g`) drops for all
    `n > 2^27`. -/
theorem no_two_circuit_trough_linear_lyapunov_above_134m
    (g : ℕ → ℝ) (hg : StrictMono g) (α β : ℝ) :
    ∃ n a₁ b₁ a₂ b₂ : ℕ, 134217728 < n ∧
      1 ≤ a₁ ∧ 1 ≤ b₁ ∧ 1 ≤ a₂ ∧ 1 ≤ b₂ ∧
      ValidCircuits [(a₁, b₁), (a₂, b₂)] n ∧
      g n + α * (popcount n : ℝ) + β * (onesRuns n : ℝ) <
        g (iterShortcut (a₁ + b₁ + a₂ + b₂) n) +
          α * (popcount (iterShortcut (a₁ + b₁ + a₂ + b₂) n) : ℝ) +
          β * (onesRuns (iterShortcut (a₁ + b₁ + a₂ + b₂) n) : ℝ) := by
  obtain ⟨hgt, hv, hit, hpop, hruns⟩ := two_circuit_trough_134224735_witness
  refine ⟨134224735, 5, 5, 7, 1, hgt, by decide, by decide, by decide, by decide, hv, ?_⟩
  rw [show (5 + 5 + 7 + 1 : ℕ) = 18 by rfl, hit, hpop, hruns]
  have hlt := hg (by decide : 134224735 < 272112007)
  linarith

/-! ### 2. Experiment 7: Mersenne Minimal-Fall Anti-Chaining & Closed-Cycle Fall Pigeonhole -/

/-- For every `a : ℕ`, `(3^a + 1) % 8` is either `2` (even `a`) or `4` (odd `a`), hence `8 ∤ 3^a + 1`. -/
theorem three_pow_add_one_not_dvd_eight (a : ℕ) :
    ((3 ^ a + 1) % 8 = 2 ∨ (3 ^ a + 1) % 8 = 4) ∧ ¬ (8 ∣ 3 ^ a + 1) := by
  have hmod : 3 ^ a % 8 = 1 ∨ 3 ^ a % 8 = 3 := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Nat.pow_succ]
      rcases ih with h1 | h3
      · right; omega
      · left; omega
  rcases hmod with h1 | h3
  · exact ⟨Or.inl (by omega), by omega⟩
  · exact ⟨Or.inr (by omega), by omega⟩

private theorem three_pow_mod_two_s7 (a : ℕ) : 3 ^ a % 2 = 1 := by
  induction a with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

/-- Pure Mersenne (`q = 1`) Anti-Chaining Theorem: starting from `x₀ = 2^a - 1` (`1 ≤ a`),
    after `a` rising odd steps `iterShortcut a x₀ = 3^a - 1` and `1` halving to `(3^a - 1) / 2`,
    it is impossible to enter `AllOddSteps 2` (since even `a` leaves an even integer and odd `a`
    forces `(3^a - 1)/2 + 1 ≡ 2 (mod 4)`). -/
theorem mersenne_single_fall_not_allOddSteps_two (a : ℕ) (_ha : 1 ≤ a) :
    let x₀ := 2 ^ a - 1
    iterShortcut a x₀ = 3 ^ a - 1 ∧
    shortcutStep (iterShortcut a x₀) = (3 ^ a - 1) / 2 ∧
    ¬ (shortcutStep (iterShortcut a x₀) % 2 = 1 ∧
        AllOddSteps 2 (shortcutStep (iterShortcut a x₀))) := by
  intro x₀
  have h2a_pos : 1 ≤ 2 ^ a := Nat.pow_pos (by decide)
  have h3a_pos : 1 ≤ 3 ^ a := Nat.pow_pos (by decide)
  have hsucc : x₀ + 1 = 2 ^ a * 1 := by dsimp [x₀]; omega
  have hall : AllOddSteps a x₀ := allOddSteps_of_two_pow_dvd_succ a x₀ ⟨1, hsucc⟩
  have hrise := steiner_rising_chain a x₀ hall
  rw [hsucc, Nat.mul_one] at hrise
  have hit_eq : iterShortcut a x₀ = 3 ^ a - 1 := by
    have hmul : 2 ^ a * (iterShortcut a x₀ + 1) = 2 ^ a * 3 ^ a := by
      rw [hrise, Nat.mul_comm]
    have hc := Nat.eq_of_mul_eq_mul_left h2a_pos hmul
    omega
  have heven : (3 ^ a - 1) % 2 = 0 := by
    have h3odd := three_pow_mod_two_s7 a
    omega
  have hsh : shortcutStep (iterShortcut a x₀) = (3 ^ a - 1) / 2 := by
    rw [hit_eq]
    unfold shortcutStep
    simp [heven]
  refine ⟨hit_eq, hsh, ?_⟩
  rintro ⟨hodd, h2⟩
  rcases h2 with ⟨_, hnext, _⟩
  rw [hsh] at hodd hnext
  have hstep1 : shortcutStep ((3 ^ a - 1) / 2) = (3 * ((3 ^ a - 1) / 2) + 1) / 2 := by
    unfold shortcutStep
    have hne0 : ((3 ^ a - 1) / 2) % 2 ≠ 0 := by omega
    simp [hne0]
  rw [hstep1] at hnext
  have hdvd8 : 8 ∣ 3 ^ a + 1 := by omega
  exact (three_pow_add_one_not_dvd_eight a).2 hdvd8

private theorem collatz_oddSteps_add_s7 (a b n : ℕ) :
    oddSteps (a + b) n = oddSteps a n + oddSteps b (iterCollatz a n) := by
  induction b with
  | zero => simp [oddSteps]
  | succ b ih =>
    rw [← Nat.add_assoc]
    simp only [oddSteps]
    rw [iterCollatz_add]
    split <;> omega

private theorem collatz_evenSteps_add_s7 (a b n : ℕ) :
    evenSteps (a + b) n = evenSteps a n + evenSteps b (iterCollatz a n) := by
  induction b with
  | zero => simp [evenSteps]
  | succ b ih =>
    rw [← Nat.add_assoc]
    simp only [evenSteps]
    rw [iterCollatz_add]
    split <;> omega

private theorem rising_chain_embeds_s7 (a x : ℕ) (hodd : AllOddSteps a x) :
    iterCollatz (2 * a) x = iterShortcut a x ∧
    oddSteps (2 * a) x = a ∧
    evenSteps (2 * a) x = a := by
  induction a generalizing x with
  | zero => simp [iterCollatz, iterShortcut, oddSteps, evenSteps]
  | succ a ih =>
    obtain ⟨hxodd, hrest⟩ := hodd
    have h1 : collatzStep x = 3 * x + 1 := by unfold collatzStep; split <;> omega
    have hev1 : (3 * x + 1) % 2 = 0 := by omega
    have hxne : x % 2 ≠ 0 := by omega
    have h2 : collatzStep (3 * x + 1) = (3 * x + 1) / 2 := by unfold collatzStep; split <;> omega
    have hsx : shortcutStep x = (3 * x + 1) / 2 := by unfold shortcutStep; split <;> omega
    have htwo_iter : iterCollatz 2 x = shortcutStep x := by simp only [iterCollatz, h1, h2, hsx]
    have htwo_odd : oddSteps 2 x = 1 := by simp [oddSteps, iterCollatz, h1, hxne, hev1]
    have htwo_ev : evenSteps 2 x = 1 := by simp [evenSteps, iterCollatz, h1, hxne, hev1]
    obtain ⟨hi, ho, he⟩ := ih (shortcutStep x) hrest
    have h2a : 2 * (a + 1) = 2 + 2 * a := by omega
    rw [h2a, iterCollatz_add, collatz_oddSteps_add_s7, collatz_evenSteps_add_s7,
      htwo_iter, htwo_odd, htwo_ev, hi, ho, he]
    exact ⟨rfl, by omega, by omega⟩

private theorem falling_chain_embeds_s7 (b y : ℕ) (heven : AllEvenSteps b y) :
    iterCollatz b y = iterShortcut b y ∧
    oddSteps b y = 0 ∧
    evenSteps b y = b := by
  induction b generalizing y with
  | zero => simp [iterCollatz, iterShortcut, oddSteps, evenSteps]
  | succ b ih =>
    obtain ⟨hyeven, hrest⟩ := heven
    have h1 : collatzStep y = y / 2 := by unfold collatzStep; split <;> omega
    have hsx : shortcutStep y = y / 2 := by unfold shortcutStep; split <;> omega
    have hone_iter : iterCollatz 1 y = shortcutStep y := by simp only [iterCollatz, h1, hsx]
    have hone_odd : oddSteps 1 y = 0 := by simp [oddSteps, iterCollatz, hyeven]
    have hone_ev : evenSteps 1 y = 1 := by simp [evenSteps, iterCollatz, hyeven]
    obtain ⟨hi, ho, he⟩ := ih (shortcutStep y) hrest
    have h1b : b + 1 = 1 + b := by omega
    rw [h1b, iterCollatz_add, collatz_oddSteps_add_s7, collatz_evenSteps_add_s7,
      hone_iter, hone_odd, hone_ev, hi, ho, he, iterShortcut_add 1 b y]
    exact ⟨rfl, by omega, by omega⟩

private theorem circuits_embed_collatz_s7 (cs : List (ℕ × ℕ)) (x : ℕ) (hv : ValidCircuits cs x) :
    iterCollatz (totalCollatzPeriodCircuits cs) x = iterShortcut (totalStepsCircuits cs) x ∧
    oddSteps (totalCollatzPeriodCircuits cs) x = totalOddCircuits cs ∧
    evenSteps (totalCollatzPeriodCircuits cs) x = totalStepsCircuits cs := by
  induction cs generalizing x with
  | nil =>
    simp [totalCollatzPeriodCircuits, totalStepsCircuits, totalOddCircuits, iterCollatz, iterShortcut,
      oddSteps, evenSteps]
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    obtain ⟨_, _, hodd, heven, hrest⟩ := hv
    obtain ⟨hr1, hr2, hr3⟩ := rising_chain_embeds_s7 a x hodd
    obtain ⟨hf1, hf2, hf3⟩ := falling_chain_embeds_s7 b (iterShortcut a x) heven
    obtain ⟨ih1, ih2, ih3⟩ := ih (iterShortcut (a + b) x) hrest
    have hstep_it : iterCollatz (2 * a + b) x = iterShortcut (a + b) x := by
      rw [iterCollatz_add, hr1, hf1, ← iterShortcut_add]
    have hstep_o : oddSteps (2 * a + b) x = a := by
      rw [collatz_oddSteps_add_s7, hr1, hr2, hf2, Nat.add_zero]
    have hstep_e : evenSteps (2 * a + b) x = a + b := by
      rw [collatz_evenSteps_add_s7, hr1, hr3, hf3]
    simp only [totalCollatzPeriodCircuits, totalStepsCircuits, totalOddCircuits]
    rw [iterCollatz_add, collatz_oddSteps_add_s7, collatz_evenSteps_add_s7,
      hstep_it, hstep_o, hstep_e, ih1, ih2, ih3, ← iterShortcut_add]
    exact ⟨rfl, rfl, rfl⟩

private theorem evenFallSumCircuits_le_length_of_lt_two (cs : List (ℕ × ℕ))
    (h : ∀ p ∈ cs, p.2 < 2) : evenFallSumCircuits cs ≤ cs.length := by
  induction cs with
  | nil => simp [evenFallSumCircuits]
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    have hb : b < 2 := h (a, b) (by simp)
    have hrest := ih (fun p hp => h p (by simp [hp]))
    simp only [evenFallSumCircuits, List.length_cons]
    omega

/-- Closed-Cycle Minimal-Fall Obstruction: every nontrivial `m`-circuit Collatz cycle satisfies
    `9,126 ≤ evenFallSumCircuits cs` (`e - o`), so whenever `cs.length ≤ 9,125`, at least one
    circuit must have a multi-halving fall `2 ≤ bᵢ`. -/
theorem nontrivial_cycle_exists_multi_halving_fall_le_9125
    (cs : List (ℕ × ℕ)) (x₀ : ℕ)
    (hne : cs ≠ []) (hm : cs.length ≤ 9125) (hx₀ : 1 ≤ x₀)
    (hv : ValidCircuits cs x₀) (hcyc : iterShortcut (totalStepsCircuits cs) x₀ = x₀)
    (hnontriv : ¬ (x₀ = 1 ∨ x₀ = 2 ∨ x₀ = 4)) :
    9126 ≤ evenFallSumCircuits cs ∧ ∃ p ∈ cs, 2 ≤ p.2 := by
  obtain ⟨hratio, _⟩ := simons_de_weger_m_circuit_sandwich cs x₀ hne hx₀ hv hcyc hnontriv
  obtain ⟨hcol, hodd_eq, _⟩ := circuits_embed_collatz_s7 cs x₀ hv
  rw [hcyc] at hcol
  have hp_pos : 1 ≤ totalCollatzPeriodCircuits cs := by
    cases cs with
    | nil => exact absurd rfl hne
    | cons ab rest =>
      rcases ab with ⟨a, b⟩
      obtain ⟨ha, hb, _⟩ := hv
      simp only [totalCollatzPeriodCircuits]
      omega
  have hmin := nontrivial_cycle_min_period_40328 x₀ (totalCollatzPeriodCircuits cs)
    hx₀ hp_pos hcol hnontriv
  have ho_ge : 15601 ≤ totalOddCircuits cs := by
    rw [← hodd_eq]
    exact hmin.1
  have h284 : 2 ^ 84 < 3 ^ 53 := by decide
  have hpow_chain : (2 ^ 84) ^ totalOddCircuits cs < (2 ^ totalStepsCircuits cs) ^ 53 := by
    have h1 : (2 ^ 84) ^ totalOddCircuits cs < (3 ^ 53) ^ totalOddCircuits cs :=
      Nat.pow_lt_pow_left h284 (by omega)
    have h2 : (3 ^ 53) ^ totalOddCircuits cs = (3 ^ totalOddCircuits cs) ^ 53 := by
      rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
    have h3 : (3 ^ totalOddCircuits cs) ^ 53 < (2 ^ totalStepsCircuits cs) ^ 53 :=
      Nat.pow_lt_pow_left hratio (by decide)
    exact lt_of_lt_of_eq (lt_trans (lt_of_lt_of_eq h1 h2) h3) rfl
  rw [← Nat.pow_mul, ← Nat.pow_mul] at hpow_chain
  have hexp_lt : 84 * totalOddCircuits cs < totalStepsCircuits cs * 53 := by
    by_contra hge
    push Not at hge
    have hp := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hge
    omega
  have hsum := totalStepsCircuits_eq_odd_add_evenFall cs
  have heven_ge : 9126 ≤ evenFallSumCircuits cs := by omega
  refine ⟨heven_ge, ?_⟩
  by_contra hno
  push Not at hno
  have hle := evenFallSumCircuits_le_length_of_lt_two cs hno
  omega

/-! ### 3. Experiment 8: All-k ≥ 2 Hasse-Derivative Moment Conservation Tower -/

/-- Cumulative Hasse-derivative binomial valuation sum
    `∑_{i=0}^{o-1} ∑_{j=1}^k C(vᵢ, j) * (D^(k - j) P_{x_{i+1}})(1)` along `o` Syracuse steps. -/
def bkOrbitHasseValSum (k : ℕ) : ℕ → ℕ → ℤ
  | 0, _ => 0
  | o + 1, x =>
    bkOrbitHasseValSum k o x +
      ∑ j ∈ Finset.range k,
        (((syracuseVal (iterSyracuse o x)).choose (j + 1) : ℕ) : ℤ) *
          (Polynomial.hasseDeriv (k - (j + 1)) (binPoly (iterSyracuse (o + 1) x))).eval 1

private theorem eval_one_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ) :
    (∑ i ∈ s, f i).eval 1 = ∑ i ∈ s, (f i).eval 1 := by
  change Polynomial.evalRingHom 1 (∑ i ∈ s, f i) = ∑ i ∈ s, Polynomial.evalRingHom 1 (f i)
  exact map_sum (Polynomial.evalRingHom 1) f s

private theorem eval_hasseDeriv_X_pow_mul (k v : ℕ) (p : Polynomial ℤ) :
    (Polynomial.hasseDeriv k (Polynomial.X ^ v * p)).eval 1 =
      ∑ j ∈ Finset.range (k + 1),
        ((v.choose j : ℕ) : ℤ) * (Polynomial.hasseDeriv (k - j) p).eval 1 := by
  rw [Polynomial.hasseDeriv_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => Polynomial.hasseDeriv a (Polynomial.X ^ v) * Polynomial.hasseDeriv b p),
    eval_one_finset_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hXv : (Polynomial.X ^ v : Polynomial ℤ) = Polynomial.monomial v 1 := by
    rw [Polynomial.monomial_one_right_eq_X_pow]
  rw [Polynomial.eval_mul, hXv, Polynomial.hasseDeriv_monomial, Polynomial.eval_monomial,
    one_pow, mul_one, mul_one]

private theorem hasseDeriv_X_add_one_eq_zero {k : ℕ} (hk : 2 ≤ k) :
    Polynomial.hasseDeriv k (Polynomial.X + 1 : Polynomial ℤ) = 0 := by
  refine Polynomial.hasseDeriv_eq_zero_of_lt_natDegree _ _ ?_
  have hdeg : (Polynomial.X + 1 : Polynomial ℤ).natDegree ≤ 1 := by
    refine le_trans (Polynomial.natDegree_add_le _ _) ?_
    simp
  omega

private theorem hasseDeriv_two_sub_X_eq_zero {k : ℕ} (hk : 2 ≤ k) :
    Polynomial.hasseDeriv k (2 - Polynomial.X : Polynomial ℤ) = 0 := by
  refine Polynomial.hasseDeriv_eq_zero_of_lt_natDegree _ _ ?_
  have hdeg : (2 - Polynomial.X : Polynomial ℤ).natDegree ≤ 1 := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
    simp
  omega

private theorem eval_one_hasseDeriv_two_sub_X_mul {k : ℕ} (hk : 1 ≤ k) (p : Polynomial ℤ) :
    (Polynomial.hasseDeriv k ((2 - Polynomial.X) * p)).eval 1 =
      (Polynomial.hasseDeriv k p).eval 1 - (Polynomial.hasseDeriv (k - 1) p).eval 1 := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨m, rfl⟩
  rw [Polynomial.hasseDeriv_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => Polynomial.hasseDeriv a (2 - Polynomial.X) * Polynomial.hasseDeriv b p),
    eval_one_finset_sum]
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have hrest :
      ∑ j ∈ Finset.range m,
        (Polynomial.hasseDeriv (j + 1 + 1) (2 - Polynomial.X) *
          Polynomial.hasseDeriv (m + 1 - (j + 1 + 1)) p).eval 1 = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [hasseDeriv_two_sub_X_eq_zero (by omega), zero_mul, Polynomial.eval_zero]
  rw [hrest, zero_add]
  have h0 : Polynomial.hasseDeriv 0 (2 - Polynomial.X : Polynomial ℤ) = 2 - Polynomial.X := by simp
  have h1 : Polynomial.hasseDeriv 1 (2 - Polynomial.X : Polynomial ℤ) = -1 := by
    rw [Polynomial.hasseDeriv_one', show (2 : Polynomial ℤ) = Polynomial.C 2 from rfl,
      Polynomial.derivative_sub, Polynomial.derivative_C, Polynomial.derivative_X, zero_sub]
  simp only [Polynomial.eval_mul, h0, h1, Polynomial.eval_sub, Polynomial.eval_ofNat,
    Polynomial.eval_X, Polynomial.eval_neg, Polynomial.eval_one, Nat.sub_zero,
    Nat.add_sub_cancel]
  ring

private theorem eval_one_hasseDeriv_bkOddRaw {k : ℕ} (hk : 2 ≤ k) (P : Polynomial ℤ) :
    (Polynomial.hasseDeriv k (bkOddRaw P)).eval 1 =
      2 * (Polynomial.hasseDeriv k P).eval 1 + (Polynomial.hasseDeriv (k - 1) P).eval 1 := by
  unfold bkOddRaw
  rw [map_add, Polynomial.hasseDeriv_apply_one k (by omega), add_zero]
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨m, rfl⟩
  rw [Polynomial.hasseDeriv_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => Polynomial.hasseDeriv a (Polynomial.X + 1) * Polynomial.hasseDeriv b P),
    eval_one_finset_sum]
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have hrest :
      ∑ j ∈ Finset.range m,
        (Polynomial.hasseDeriv (j + 1 + 1) (Polynomial.X + 1) *
          Polynomial.hasseDeriv (m + 1 - (j + 1 + 1)) P).eval 1 = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [hasseDeriv_X_add_one_eq_zero (by omega), zero_mul, Polynomial.eval_zero]
  rw [hrest, zero_add]
  have h0 : Polynomial.hasseDeriv 0 (Polynomial.X + 1 : Polynomial ℤ) = Polynomial.X + 1 := by simp
  have h1 : Polynomial.hasseDeriv 1 (Polynomial.X + 1 : Polynomial ℤ) = 1 := by
    rw [Polynomial.hasseDeriv_one', Polynomial.derivative_add, Polynomial.derivative_X,
      Polynomial.derivative_one, add_zero]
  simp only [Polynomial.eval_mul, h0, h1, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one, Nat.sub_zero, Nat.add_sub_cancel]
  ring

private theorem iterSyracuse_succ_right_s7 (o x : ℕ) :
    iterSyracuse (o + 1) x = syracuseStep (iterSyracuse o x) := by
  induction o generalizing x with
  | zero => rfl
  | succ o ih =>
    simp only [iterSyracuse] at ih ⊢
    exact ih (syracuseStep x)

private theorem eval_one_hasseDeriv_bkOrbitStepDiffPoly {k : ℕ} (hk : 2 ≤ k) (o x : ℕ) :
    (Polynomial.hasseDeriv k (bkOrbitStepDiffPoly o x)).eval 1 =
      (Polynomial.hasseDeriv k (bkOrbitPolySum o x)).eval 1 +
        (Polynomial.hasseDeriv (k - 1) (bkOrbitPolySum o x)).eval 1 +
        (Polynomial.hasseDeriv k (binPoly x)).eval 1 -
        (Polynomial.hasseDeriv k (binPoly (iterSyracuse o x))).eval 1 -
        bkOrbitHasseValSum k o x := by
  induction o with
  | zero =>
    simp [bkOrbitStepDiffPoly, bkOrbitPolySum, bkOrbitHasseValSum, iterSyracuse]
  | succ o ih =>
    simp only [bkOrbitStepDiffPoly, bkOrbitPolySum, bkOrbitHasseValSum,
      iterSyracuse_succ_right_s7]
    rw [map_add (Polynomial.hasseDeriv k), map_sub (Polynomial.hasseDeriv k),
      Polynomial.eval_add, Polynomial.eval_sub,
      eval_one_hasseDeriv_bkOddRaw hk, eval_hasseDeriv_X_pow_mul,
      Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
      map_add (Polynomial.hasseDeriv k), map_add (Polynomial.hasseDeriv (k - 1)),
      Polynomial.eval_add, Polynomial.eval_add, ih]
    ring

/-- **All-`k ≥ 2` Closed-Orbit Hasse-Derivative Conservation Tower:**
    around any periodic Syracuse orbit `iterSyracuse o x = x`,
    `(D^k C_loop)(1) - (D^(k-1) C_loop)(1) + ∑_i ∑_{j=1}^k C(v_i, j) (D^(k-j) P_{x_{i+1}})(1) =
      (D^k P_loop)(1) + (D^(k-1) P_loop)(1)`. -/
theorem periodic_syracuse_bk_higher_hasse_conservation {k : ℕ} (hk : 2 ≤ k) (o x : ℕ)
    (hcyc : iterSyracuse o x = x) :
    ((Polynomial.hasseDeriv k (bkOrbitCarryPoly o x)).eval 1 -
        (Polynomial.hasseDeriv (k - 1) (bkOrbitCarryPoly o x)).eval 1) +
      bkOrbitHasseValSum k o x =
      (Polynomial.hasseDeriv k (bkOrbitPolySum o x)).eval 1 +
        (Polynomial.hasseDeriv (k - 1) (bkOrbitPolySum o x)).eval 1 := by
  have heis := congrArg (fun p => (Polynomial.hasseDeriv k p).eval 1)
    (bkOrbitStepDiffPoly_eq_eisenstein o x)
  rw [eval_one_hasseDeriv_bkOrbitStepDiffPoly hk o x, hcyc,
    eval_one_hasseDeriv_two_sub_X_mul (by omega)] at heis
  linarith

/-! ### 4. Experiment 9: Mod-3 Alternation Law & Elimination of Both 2-Adic Ghost Self-Loops -/

/-- Universal Mod-3 Alternation Invariant: for every `z : ℕ`, `(binPoly (syracuseStep z)).eval (-1)`
    satisfies `(-1)^v * P_{S(z)}(-1) ≡ 1 (mod 3)`, so `3` never divides `P_{S(z)}(-1)`. -/
theorem syracuseStep_binPoly_eval_neg_one_not_dvd_three (z : ℕ) :
    ¬ ((3 : ℤ) ∣ (binPoly (syracuseStep z)).eval (-1)) := by
  rintro ⟨q, hq⟩
  have h := syracuseStep_bk_eval_neg_one z
  have hmul : (-1 : ℤ) ^ syracuseVal z * (3 * q) = 3 * ((-1 : ℤ) ^ syracuseVal z * q) := by ring
  rw [hq, hmul] at h
  omega

private theorem binPoly_two_pow_mul_add_lt (k u r : ℕ) (hr : r < 2 ^ k) :
    binPoly (2 ^ k * u + r) = binPoly r + Polynomial.X ^ k * binPoly u := by
  induction k generalizing r with
  | zero =>
    rw [Nat.pow_zero] at hr
    have hr0 : r = 0 := by omega
    subst hr0
    simp
  | succ k ih =>
    have hsplit : 2 ^ (k + 1) * u + r = 2 * (2 ^ k * u + r / 2) + r % 2 := by
      rw [Nat.pow_succ', Nat.mul_assoc]
      omega
    have hr2 : r / 2 < 2 ^ k := by
      rw [Nat.pow_succ'] at hr
      omega
    rcases Nat.mod_two_eq_zero_or_one r with hpar | hpar
    · have hr_eq : r = 2 * (r / 2) := by omega
      rw [hsplit, hpar, Nat.add_zero, binPoly_two_mul, ih (r / 2) hr2]
      conv_rhs => rw [hr_eq, binPoly_two_mul]
      rw [pow_succ']
      ring
    · have hr_eq : r = 2 * (r / 2) + 1 := by omega
      rw [hsplit, hpar, binPoly_two_mul_add_one, ih (r / 2) hr2]
      conv_rhs => rw [hr_eq, binPoly_two_mul_add_one]
      rw [pow_succ']
      ring

/-- Evaluating `binPoly (2^k * u + r)` at `X = -1` when `r < 2^k` flips sign by `(-1)^k`. -/
theorem eval_neg_one_binPoly_two_pow_mul_add_lt (k u r : ℕ) (hr : r < 2 ^ k) :
    (binPoly (2 ^ k * u + r)).eval (-1) =
      (binPoly r).eval (-1) + (-1 : ℤ) ^ k * (binPoly u).eval (-1) := by
  rw [binPoly_two_pow_mul_add_lt k u r hr, eval_add, eval_mul, eval_pow, eval_X]

/-- Ghost Self-Loop #1 (`1 mod 2^L`) Broken by `X = -1`:
    for every `L ≥ 1`, `n = 2^(L+2) + 1` has `P_n(-1) = 1 + (-1)^L`, while `S(n) = 3 * 2^L + 1`
    has `P_{S(n)}(-1) = 1`, so `P_{S(n)}(-1) ≠ P_n(-1)`. -/
theorem ghost_plus_one_loop_breaks_eval_neg_one (L : ℕ) (hL : 1 ≤ L) :
    let n := 2 ^ (L + 2) + 1
    (binPoly n).eval (-1) = 1 + (-1 : ℤ) ^ L ∧
    (binPoly (syracuseStep n)).eval (-1) = 1 ∧
    (binPoly (syracuseStep n)).eval (-1) ≠ (binPoly n).eval (-1) := by
  intro n
  have h2L : 2 ≤ 2 ^ L := by
    have hsp : L = (L - 1) + 1 := by omega
    rw [hsp, Nat.pow_succ']
    have hp := Nat.pow_pos (a := 2) (n := L - 1) (by decide)
    omega
  have h2_dvd : ∃ w, 2 ^ L = 2 * w := by
    have hsp : L = (L - 1) + 1 := by omega
    rw [hsp, Nat.pow_succ']
    exact ⟨2 ^ (L - 1), rfl⟩
  have hn_eq : n = 2 ^ (L + 2) * 1 + 1 := by dsimp [n]; ring
  have h1_lt_L2 : 1 < 2 ^ (L + 2) := by
    rw [Nat.pow_add]
    omega
  have hPn : (binPoly n).eval (-1) = 1 + (-1 : ℤ) ^ L := by
    rw [hn_eq, eval_neg_one_binPoly_two_pow_mul_add_lt (L + 2) 1 1 h1_lt_L2,
      binPoly_one, Polynomial.eval_one, pow_add]
    norm_num
  have hodd_3L1 : (3 * 2 ^ L + 1) % 2 = 1 := by
    rcases h2_dvd with ⟨w, hw⟩
    rw [hw]
    omega
  have h3n1 : 3 * n + 1 = 2 ^ 2 * (3 * 2 ^ L + 1) := by
    dsimp [n]
    rw [Nat.pow_add]
    ring
  have hsyr_eq : syracuseStep n = 2 ^ L * 3 + 1 := by
    unfold syracuseStep
    rw [h3n1]
    have hs1 : oddPart (2 ^ 2 * (3 * 2 ^ L + 1)) = 3 * 2 ^ L + 1 := by
      have hc0 : 0 < 2 * (2 * (3 * 2 ^ L + 1)) ∧ (2 * (2 * (3 * 2 ^ L + 1))) % 2 = 0 := by omega
      have hc1 : 0 < 2 * (3 * 2 ^ L + 1) ∧ (2 * (3 * 2 ^ L + 1)) % 2 = 0 := by omega
      have hpow4 : 2 ^ 2 * (3 * 2 ^ L + 1) = 2 * (2 * (3 * 2 ^ L + 1)) := by ring
      rw [hpow4, oddPart]
      simp only [hc0, and_self, ↓reduceDIte, Nat.mul_div_right _ (by decide : 0 < 2)]
      rw [oddPart]
      simp only [hc1, and_self, ↓reduceDIte, Nat.mul_div_right _ (by decide : 0 < 2)]
      rw [oddPart]
      split <;> omega
    rw [hs1]
    ring
  have hP3 : (binPoly 3).eval (-1) = 0 := by
    rw [show (3 : ℕ) = 2 * 1 + 1 by rfl, binPoly_two_mul_add_one, binPoly_one]
    simp
  have hPs : (binPoly (syracuseStep n)).eval (-1) = 1 := by
    rw [hsyr_eq, eval_neg_one_binPoly_two_pow_mul_add_lt L 3 1 (by omega),
      binPoly_one, Polynomial.eval_one, hP3, mul_zero, add_zero]
  have hpow_ne0 : (-1 : ℤ) ^ L ≠ 0 := pow_ne_zero L (by norm_num)
  refine ⟨hPn, hPs, ?_⟩
  rw [hPn, hPs]
  omega

/-- Ghost Self-Loop #2 (`-1 mod 2^L`) Broken by `X = -1`:
    for every `L ≥ 1`, `m = 2^(L+1) - 1` satisfies `(binPoly (syracuseStep m)).eval (-1) - (binPoly m).eval (-1) = -2 * (-1)^L`,
    so `P_{S(m)}(-1) ≠ P_m(-1)`. -/
theorem ghost_minus_one_loop_breaks_eval_neg_one (L : ℕ) (hL : 1 ≤ L) :
    let m := 2 ^ (L + 1) - 1
    (binPoly (syracuseStep m)).eval (-1) - (binPoly m).eval (-1) = -2 * (-1 : ℤ) ^ L ∧
    (binPoly (syracuseStep m)).eval (-1) ≠ (binPoly m).eval (-1) := by
  intro m
  have h2L_pos : 1 ≤ 2 ^ L := Nat.pow_pos (by decide)
  have h2_dvd_ex : ∃ w, 2 ^ L = 2 * w := by
    have hsp : L = (L - 1) + 1 := by omega
    rw [hsp, Nat.pow_succ']
    exact ⟨2 ^ (L - 1), rfl⟩
  have h2_dvd : (2 ^ L) % 2 = 0 := by
    rcases h2_dvd_ex with ⟨w, hw⟩
    rw [hw]
    omega
  have hm_eq : m = 2 ^ L * 1 + (2 ^ L - 1) := by
    dsimp [m]
    rw [Nat.pow_succ']
    omega
  have h3m_odd : (3 * 2 ^ L - 1) % 2 = 1 := by omega
  have h3m1 : 3 * m + 1 = 2 * (3 * 2 ^ L - 1) := by
    dsimp [m]
    rw [Nat.pow_succ']
    omega
  have hsyr_eq : syracuseStep m = 2 ^ (L + 1) * 1 + (2 ^ L - 1) := by
    unfold syracuseStep
    rw [h3m1, oddPart]
    have hc : 0 < 2 * (3 * 2 ^ L - 1) ∧ (2 * (3 * 2 ^ L - 1)) % 2 = 0 := by omega
    simp only [hc, and_self, ↓reduceDIte, Nat.mul_div_right _ (by decide : 0 < 2)]
    have hodd : oddPart (3 * 2 ^ L - 1) = 3 * 2 ^ L - 1 := by
      rw [oddPart]
      split <;> omega
    rw [hodd, Nat.pow_succ']
    omega
  have hPm : (binPoly m).eval (-1) = (binPoly (2 ^ L - 1)).eval (-1) + (-1 : ℤ) ^ L := by
    rw [hm_eq, eval_neg_one_binPoly_two_pow_mul_add_lt L 1 (2 ^ L - 1) (by omega),
      binPoly_one, Polynomial.eval_one, mul_one]
  have hPs : (binPoly (syracuseStep m)).eval (-1) =
      (binPoly (2 ^ L - 1)).eval (-1) + (-1 : ℤ) ^ (L + 1) := by
    have hr_lt : 2 ^ L - 1 < 2 ^ (L + 1) := by rw [Nat.pow_succ']; omega
    rw [hsyr_eq, eval_neg_one_binPoly_two_pow_mul_add_lt (L + 1) 1 (2 ^ L - 1) hr_lt,
      binPoly_one, Polynomial.eval_one, mul_one]
  have hdiff : (binPoly (syracuseStep m)).eval (-1) - (binPoly m).eval (-1) =
      -2 * (-1 : ℤ) ^ L := by
    rw [hPs, hPm, pow_succ]
    ring
  have hpow_ne0 : (-1 : ℤ) ^ L ≠ 0 := pow_ne_zero L (by norm_num)
  refine ⟨hdiff, ?_⟩
  intro heq
  rw [heq, sub_self] at hdiff
  omega

end

end PerfectoidBridge
