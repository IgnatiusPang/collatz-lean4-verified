import CollatzLean.HigherConvergentC28C33
import CollatzLean.CircuitTroughPopcount
import CollatzLean.PopcountFourFourLag
import CollatzLean.NineHalfPopcountElevenHalfCarry

namespace CollatzLean

/-!
# Phase 29E: Integer **`5*o + 1`** Popcount & **`6*o + 1`** Carry Cycle Laws + `85.6k` / `1.147e304` Carries

Unifies Phases 29A–29D with Phase 28E via a `5`-lag `(1, 2, 3, 9, 11)` amortized potential argument:

1. **Integer `5*o + 1` Popcount & `6*o + 1` Carry Cycle Laws (`nontrivial_cycle_five_popcount_six_carry_c32`):**
   every nontrivial cycle `(n, p)` rotates to an odd vertex `x ≥ 33,554,433` satisfying:
   * **`5 * oddSteps p n + 1 ≤ sumPopcountSyracuse (oddSteps p n) x`**
   * **`3,646,977,916,310,361 * oddSteps p n + 1 ≤ 6,234,549,927,241,963 * sumOnesRuns (oddSteps p n) x`**
   * **`6 * oddSteps p n + 1 ≤ sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x`**.
2. **Global Unconditional `85.6k` Carry Floor (`syracuse_cycle_runs_and_carries_85k_floor`):**
   every nontrivial Collatz cycle in `ℕ` requires **`71,356`** total Syracuse odd-step bits,
   **`8,348`** maximal `1`-bit runs, and **`85,627`** combined Kummer multiplication carries
   plus halvings!
3. **`m ≤ 18` Centillion `6×` Carry Floor & Single-Vertex `1.062 × 10³⁰²` Popcount
   (`m_le_18_cycle_runs_and_carries_6x_centillion_floor`):**
   for every `m ≤ 18` circuit cycle:
   * `sumPopcountSyracuse ≥ 9.560 × 10³⁰³`
   * `sumOnesRuns ≥ 1.118 × 10³⁰³` (`c[32]` runs ratio)
   * `sumMul3Carries + sumSyracuseVal ≥ 1.1472 × 10³⁰⁴` (`6×` carry law)
   * at least one odd trough vertex satisfies `popcount (iterShortcut d n) ≥ 1.0622 × 10³⁰²`.
4. **Master Synthesis (`master_phase29_cycle_obstructions`):**
   combines Phases 1–29 into one master unconditional cycle theorem.
-/

private theorem oddPart_of_odd_29e (y : Nat) (hy : y % 2 = 1) : oddPart y = y := by
  rw [oddPart]
  split <;> omega

private theorem iterSyracuse_mod_period_29e (o x : Nat) (_ho : 1 ≤ o) (hcyc : iterSyracuse o x = x) :
    ∀ k, iterSyracuse (k + o) x = iterSyracuse k x ∧
      iterSyracuse k x = iterSyracuse (k % o) x := by
  have hmul : ∀ q, iterSyracuse (o * q) x = x := by
    intro q
    induction q with
    | zero => rfl
    | succ q ih =>
      rw [Nat.mul_succ, Nat.add_comm (o * q) o, iterSyracuse_add, hcyc, ih]
  intro k
  constructor
  · rw [Nat.add_comm k o, iterSyracuse_add, hcyc]
  · calc
      iterSyracuse k x = iterSyracuse (o * (k / o) + k % o) x :=
        congrArg (fun t => iterSyracuse t x) (Nat.div_add_mod k o).symm
      _ = iterSyracuse (k % o) (iterSyracuse (o * (k / o)) x) := iterSyracuse_add _ _ x
      _ = iterSyracuse (k % o) x := by rw [hmul]

private theorem val2_halving_iterCollatz_29e :
    ∀ (z : Nat), 1 ≤ z → iterCollatz (val2 z) z = oddPart z := by
  intro z hz
  refine Nat.strongRecOn (motive := fun m => 1 ≤ m → iterCollatz (val2 m) m = oddPart m) z ?_ hz
  intro m ihm hm
  rw [val2, oddPart]
  split
  · rename_i hc
    have hstep : collatzStep m = m / 2 := by unfold collatzStep; simp [hc.2]
    have hrec := ihm (m / 2) (by omega) (by omega)
    calc
      iterCollatz (val2 (m / 2) + 1) m
          = iterCollatz (val2 (m / 2)) (collatzStep m) := by
              rw [Nat.add_comm, iterCollatz_add]
              rfl
      _ = iterCollatz (val2 (m / 2)) (m / 2) := by rw [hstep]
      _ = oddPart (m / 2) := hrec
  · rfl

private theorem syracuseStep_iterCollatz_29e (y : Nat) (hy : y % 2 = 1) :
    iterCollatz (1 + val2 (3 * y + 1)) y = syracuseStep y := by
  have hstep : collatzStep y = 3 * y + 1 := by unfold collatzStep; simp [hy]
  rw [iterCollatz_add]
  change iterCollatz (val2 (3 * y + 1)) (collatzStep y) = oddPart (3 * y + 1)
  rw [hstep]
  exact val2_halving_iterCollatz_29e (3 * y + 1) (by omega)

private theorem iterSyracuse_embeds_collatz_29e (i x : Nat) (_hx_pos : 1 ≤ x) (hx_odd : x % 2 = 1) :
    ∃ d, iterCollatz d x = iterSyracuse i x := by
  induction i with
  | zero => exact ⟨0, rfl⟩
  | succ i ih =>
    obtain ⟨d, hd⟩ := ih
    have hstep := syracuseStep_iterCollatz_29e (iterSyracuse i x) (iterSyracuse_odd i x hx_odd)
    refine ⟨d + (1 + val2 (3 * iterSyracuse i x + 1)), ?_⟩
    rw [iterCollatz_add, hd, hstep]
    exact (iterSyracuse_add i 1 x).symm

private theorem odd_gt_one_popcount_ge_two_29e (z : Nat) (hodd : z % 2 = 1) (hz : 3 ≤ z) :
    2 ≤ popcount z := by
  have h0 : z ≠ 0 := by omega
  have hpos : popcount (z / 2) ≠ 0 := by
    intro hp
    have hzd : z / 2 = 0 := (popcount_eq_zero_iff (z / 2)).mp hp
    omega
  rw [popcount_step z (by omega), hodd]
  omega

private theorem sumBelow_mono_29e (f g : Nat → Nat) (n : Nat) (h : ∀ i, i < n → f i ≤ g i) :
    sumBelow f n ≤ sumBelow g n := by
  induction n with
  | zero => simp [sumBelow]
  | succ n ih =>
    simp only [sumBelow]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h n (Nat.lt_succ_self n)
    omega

private theorem sumBelow_add_29e (f g : Nat → Nat) (n : Nat) :
    sumBelow (fun i => f i + g i) n = sumBelow f n + sumBelow g n := by
  induction n with
  | zero => simp [sumBelow]
  | succ n ih =>
    simp only [sumBelow]
    rw [ih]
    omega

private theorem sumBelow_const_29e (c n : Nat) :
    sumBelow (fun _ => c) n = c * n := by
  induction n with
  | zero => simp [sumBelow]
  | succ n ih =>
    simp only [sumBelow]
    rw [ih, Nat.mul_succ, Nat.add_comm]

private theorem sumBelow_le_add_bump_29e (f g : Nat → Nat) (n i0 B : Nat)
    (hi0 : i0 < n) (hle : ∀ i, i < n → f i ≤ g i) (hbump : f i0 + B ≤ g i0) :
    sumBelow f n + B ≤ sumBelow g n := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumBelow]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi0) with heq | hlt
    · subst heq
      have h1 := sumBelow_mono_29e f g _ (fun i hi => hle i (Nat.lt_succ_of_lt hi))
      omega
    · have h1 := ih hlt (fun i hi => hle i (Nat.lt_succ_of_lt hi))
      have h2 := hle n (Nat.lt_succ_self n)
      omega

private theorem sumBelow_shift1_periodic_29e (f : Nat → Nat) (o : Nat) (hper : f o = f 0) :
    sumBelow (fun i => f (i + 1)) o = sumBelow f o := by
  cases o with
  | zero => simp [sumBelow]
  | succ o =>
    have htail : ∀ m, sumBelow (fun i => f (i + 1)) m + f 0 = f m + sumBelow f m := by
      intro m
      induction m with
      | zero => simp [sumBelow]
      | succ m ih =>
        simp only [sumBelow]
        omega
    have ht := htail (o + 1)
    omega

private theorem sumBelow_shift_k_periodic_29e (f : Nat → Nat) (o k : Nat)
    (hper : ∀ i, f (i + o) = f i) :
    sumBelow (fun i => f (i + k)) o = sumBelow f o := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hper' : f (o + k) = f (0 + k) := by
      rw [Nat.add_comm o k, Nat.zero_add]
      exact hper k
    have hs := sumBelow_shift1_periodic_29e (fun i => f (i + k)) o hper'
    have hfun : (fun i => f (i + (k + 1))) = (fun i => f (i + 1 + k)) := by
      funext i
      congr 1
      omega
    rw [hfun, hs, ih]

private def d1_29e (z : Nat) : Nat :=
  if popcount z == 4 && decide (6 ≤ popcount (syracuseStep z)) then 1 else 0

private def d2_29e (z : Nat) : Nat :=
  if popcount z == 4 && !decide (6 ≤ popcount (syracuseStep z)) &&
      decide (7 ≤ popcount (iterSyracuse 2 z) ∧ popcount (iterSyracuse 2 z) ≤ 8) then 1 else 0

private def d3_29e (z : Nat) : Nat :=
  if popcount z == 3 && decide (popcount (iterSyracuse 3 z) == 9) then 2
  else if popcount z == 4 && !decide (6 ≤ popcount (syracuseStep z)) &&
      !decide (7 ≤ popcount (iterSyracuse 2 z) ∧ popcount (iterSyracuse 2 z) ≤ 8) &&
      decide (8 ≤ popcount (iterSyracuse 3 z) ∧ popcount (iterSyracuse 3 z) ≤ 9) then 1
  else 0

private def d9_29e (z : Nat) : Nat :=
  if popcount z == 4 && !decide (6 ≤ popcount (syracuseStep z)) &&
      !decide (7 ≤ popcount (iterSyracuse 2 z) ∧ popcount (iterSyracuse 2 z) ≤ 8) &&
      !decide (8 ≤ popcount (iterSyracuse 3 z) ∧ popcount (iterSyracuse 3 z) ≤ 9) then 1 else 0

private def d11_29e (z : Nat) : Nat :=
  if popcount z == 2 then 3
  else if popcount z == 3 && !decide (popcount (iterSyracuse 3 z) == 9) then 2
  else 0

private def c1_29e (w : Nat) : Nat :=
  if 6 ≤ popcount w then 1 else 0

private def c2_29e (w : Nat) : Nat :=
  if 7 ≤ popcount w ∧ popcount w ≤ 8 then 1 else 0

private def c3_29e (w : Nat) : Nat :=
  if popcount w == 9 then 2 else if popcount w == 8 then 1 else 0

private def c9_29e (w : Nat) : Nat :=
  if 9 ≤ popcount w then 1 else 0

private def c11_29e (w : Nat) : Nat :=
  if 14 ≤ popcount w then 3 else if 10 ≤ popcount w then 2 else 0

private theorem d1_le_c1_step1_29e (z : Nat) :
    d1_29e z ≤ c1_29e (iterSyracuse 1 z) := by
  dsimp [d1_29e, c1_29e]
  have h1 : iterSyracuse 1 z = syracuseStep z := rfl
  rw [h1]
  by_cases hp4 : popcount z = 4 <;> by_cases h6 : 6 ≤ popcount (syracuseStep z) <;> simp [hp4, h6]

private theorem d2_le_c2_step2_29e (z : Nat) :
    d2_29e z ≤ c2_29e (iterSyracuse 2 z) := by
  dsimp [d2_29e, c2_29e]
  by_cases hp4 : popcount z = 4
  · by_cases h6 : 6 ≤ popcount (syracuseStep z)
    · simp [hp4, h6]
    · by_cases h78 : 7 ≤ popcount (iterSyracuse 2 z) ∧ popcount (iterSyracuse 2 z) ≤ 8
      · simp [hp4, h6, h78]
      · simp [hp4, h6, h78]
  · simp [hp4]

private theorem d3_le_c3_step3_29e (z : Nat) :
    d3_29e z ≤ c3_29e (iterSyracuse 3 z) := by
  dsimp [d3_29e, c3_29e]
  by_cases hp3 : popcount z = 3
  · by_cases h9 : popcount (iterSyracuse 3 z) = 9
    · simp [hp3, h9]
    · simp [hp3, h9]
  · by_cases hp4 : popcount z = 4
    · by_cases h6 : 6 ≤ popcount (syracuseStep z)
      · simp [hp4, h6]
      · by_cases h78 : 7 ≤ popcount (iterSyracuse 2 z) ∧ popcount (iterSyracuse 2 z) ≤ 8
        · simp [hp4, h6, h78]
        · by_cases h89 : 8 ≤ popcount (iterSyracuse 3 z) ∧ popcount (iterSyracuse 3 z) ≤ 9
          · have hcases : popcount (iterSyracuse 3 z) = 8 ∨ popcount (iterSyracuse 3 z) = 9 := by omega
            rcases hcases with h8 | h9 <;> simp [*]
          · simp [hp4, h6, h78, h89]
    · simp [hp3, hp4]

private theorem d9_le_c9_step9_29e (z : Nat) (hz : 33554433 ≤ z) (hodd : z % 2 = 1) :
    d9_29e z ≤ c9_29e (iterSyracuse 9 z) := by
  by_cases hp4 : popcount z = 4
  · by_cases h6 : 6 ≤ popcount (syracuseStep z)
    · have hf : d9_29e z = 0 := by simp [d9_29e, hp4, h6]
      omega
    · by_cases h78 : 7 ≤ popcount (iterSyracuse 2 z) ∧ popcount (iterSyracuse 2 z) ≤ 8
      · have hf : d9_29e z = 0 := by simp [d9_29e, hp4, h6, h78]
        omega
      · by_cases h89 : 8 ≤ popcount (iterSyracuse 3 z) ∧ popcount (iterSyracuse 3 z) ≤ 9
        · have hf : d9_29e z = 0 := by simp [d9_29e, hp4, h6, h78, h89]
          omega
        · have hd1 : d9_29e z = 1 := by simp [d9_29e, hp4, h6, h78, h89]
          rcases odd_popcount_four_four_lag_classification z hz hodd hp4 with
            h_s1 | h_s2 | h_s3 | h_s9
          · exact absurd h_s1 h6
          · exact absurd h_s2 h78
          · exact absurd h_s3 h89
          · have hc : c9_29e (iterSyracuse 9 z) = 1 := by simp [c9_29e, h_s9]
            omega
  · have hf : d9_29e z = 0 := by simp [d9_29e, hp4]
    omega

private theorem d11_le_c11_step11_29e (z : Nat) (hz : 33554433 ≤ z) (hodd : z % 2 = 1) :
    d11_29e z ≤ c11_29e (iterSyracuse 11 z) := by
  by_cases hp2 : popcount z = 2
  · have hd3 : d11_29e z = 3 := by simp [d11_29e, hp2]
    have h14 := popcount_two_step11_eq_14 z hz hodd hp2
    have hc3 : c11_29e (iterSyracuse 11 z) = 3 := by simp [c11_29e, h14]
    omega
  · by_cases hp3 : popcount z = 3
    · by_cases h9 : popcount (iterSyracuse 3 z) = 9
      · have hf : d11_29e z = 0 := by simp [d11_29e, hp3, h9]
        omega
      · have hd2 : d11_29e z = 2 := by simp [d11_29e, hp3, h9]
        rcases odd_popcount_three_nine_or_ten_eleven_step z hz hodd hp3 with hbad | h10
        · exact absurd hbad h9
        · dsimp [c11_29e]
          by_cases h14 : 14 ≤ popcount (iterSyracuse 11 z) <;> simp [h14, h10] <;> omega
    · have hf : d11_29e z = 0 := by simp [d11_29e, hp2, hp3]
      omega

private theorem pointwise_potential_29e (z : Nat) (hz : 3 ≤ z) (hodd : z % 2 = 1) :
    5 + c1_29e z + c2_29e z + c3_29e z + c9_29e z + c11_29e z ≤
      popcount z + d1_29e z + d2_29e z + d3_29e z + d9_29e z + d11_29e z := by
  have hp_ge2 : 2 ≤ popcount z := odd_gt_one_popcount_ge_two_29e z hodd hz
  dsimp [c1_29e, c2_29e, c3_29e, c9_29e, c11_29e, d1_29e, d2_29e, d3_29e, d9_29e, d11_29e]
  rcases Nat.lt_or_ge (popcount z) 14 with hlt14 | hge14
  · rcases (show popcount z = 2 ∨ popcount z = 3 ∨ popcount z = 4 ∨ popcount z = 5 ∨
        popcount z = 6 ∨ popcount z = 7 ∨ popcount z = 8 ∨ popcount z = 9 ∨
        popcount z = 10 ∨ popcount z = 11 ∨ popcount z = 12 ∨ popcount z = 13 by omega) with
      hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp <;>
    · rw [hp]
      simp
      repeat (first | split | omega)
  · have h2 : popcount z ≠ 2 := by omega
    have h3 : popcount z ≠ 3 := by omega
    have h4 : popcount z ≠ 4 := by omega
    have h6 : 6 ≤ popcount z := by omega
    have h8 : popcount z ≠ 8 := by omega
    have h9 : popcount z ≠ 9 := by omega
    have hle8 : ¬ (7 ≤ popcount z ∧ popcount z ≤ 8) := by omega
    have hge9 : 9 ≤ popcount z := by omega
    simp [h2, h3, h4, h6, h8, h9, hle8, hge9, hge14]
    omega

private theorem bonus_at_ten_29e (z : Nat) (hp : 10 ≤ popcount z) :
    5 + c1_29e z + c2_29e z + c3_29e z + c9_29e z + c11_29e z + 1 ≤
      popcount z + d1_29e z + d2_29e z + d3_29e z + d9_29e z + d11_29e z := by
  dsimp [c1_29e, c2_29e, c3_29e, c9_29e, c11_29e, d1_29e, d2_29e, d3_29e, d9_29e, d11_29e]
  have h2 : popcount z ≠ 2 := by omega
  have h3 : popcount z ≠ 3 := by omega
  have h4 : popcount z ≠ 4 := by omega
  have h6 : 6 ≤ popcount z := by omega
  have h8 : popcount z ≠ 8 := by omega
  have h9 : popcount z ≠ 9 := by omega
  have hle8 : ¬ (7 ≤ popcount z ∧ popcount z ≤ 8) := by omega
  have hge9 : 9 ≤ popcount z := by omega
  by_cases h14 : 14 ≤ popcount z
  · simp [h2, h3, h4, h6, h8, h9, hle8, hge9, h14]
    omega
  · simp [h2, h3, h4, h6, h8, h9, hle8, hge9, h14, hp]

private theorem amortized_five_popcount_29e (o x p : Nat) (ho : 1 ≤ o) (hp : 1 ≤ p)
    (hx_pos : 1 ≤ x) (hx_odd : x % 2 = 1)
    (hcyc_syr : iterSyracuse o x = x)
    (hcyc_col : iterCollatz p x = x)
    (hx_nontriv : ¬ (x = 1 ∨ x = 2 ∨ x = 4)) :
    5 * o + 1 ≤ sumPopcountSyracuse o x := by
  have hall_33m : ∀ i, 33554433 ≤ iterSyracuse i x := by
    intro i
    obtain ⟨d, hd⟩ := iterSyracuse_embeds_collatz_29e i x hx_pos hx_odd
    rw [← hd]
    exact nontrivial_cycle_all_ge_33554433 x p hx_pos hp hcyc_col hx_nontriv d
  obtain ⟨k0, hk0_odd, hk0_pop⟩ :=
    (master_phase24_cycle_obstructions x p hx_pos hp hcyc_col hx_nontriv).2.2.1
  have hmod_i0 : ∃ i0, i0 < o ∧ 10 ≤ popcount (iterSyracuse i0 x) := by
    have hcomm := oddPart_iterCollatz_eq_iterSyracuse k0 x hx_pos
    rw [oddPart_of_odd_29e _ hk0_odd, oddPart_of_odd_29e x hx_odd] at hcomm
    let m0 := oddSteps k0 x
    have hm_eq := (iterSyracuse_mod_period_29e o x ho hcyc_syr m0).2
    refine ⟨m0 % o, Nat.mod_lt m0 ho, ?_⟩
    rw [← hm_eq, ← hcomm]
    exact hk0_pop
  obtain ⟨i0, hi0_lt, hi0_pop⟩ := hmod_i0
  let g : Nat → Nat := fun i =>
    5 + c1_29e (iterSyracuse i x) + c2_29e (iterSyracuse i x) +
      c3_29e (iterSyracuse i x) + c9_29e (iterSyracuse i x) + c11_29e (iterSyracuse i x)
  let h : Nat → Nat := fun i =>
    popcount (iterSyracuse i x) + d1_29e (iterSyracuse i x) + d2_29e (iterSyracuse i x) +
      d3_29e (iterSyracuse i x) + d9_29e (iterSyracuse i x) + d11_29e (iterSyracuse i x)
  have hle : ∀ i, i < o → g i ≤ h i := fun i _ =>
    pointwise_potential_29e (iterSyracuse i x) (by have := hall_33m i; omega)
      (iterSyracuse_odd i x hx_odd)
  have hbump : g i0 + 1 ≤ h i0 := bonus_at_ten_29e (iterSyracuse i0 x) hi0_pop
  have hsum := sumBelow_le_add_bump_29e g h o i0 1 hi0_lt hle hbump
  have hper_1 : ∀ i, c1_29e (iterSyracuse (i + o) x) = c1_29e (iterSyracuse i x) := fun i => by
    rw [(iterSyracuse_mod_period_29e o x ho hcyc_syr i).1]
  have hper_2 : ∀ i, c2_29e (iterSyracuse (i + o) x) = c2_29e (iterSyracuse i x) := fun i => by
    rw [(iterSyracuse_mod_period_29e o x ho hcyc_syr i).1]
  have hper_3 : ∀ i, c3_29e (iterSyracuse (i + o) x) = c3_29e (iterSyracuse i x) := fun i => by
    rw [(iterSyracuse_mod_period_29e o x ho hcyc_syr i).1]
  have hper_9 : ∀ i, c9_29e (iterSyracuse (i + o) x) = c9_29e (iterSyracuse i x) := fun i => by
    rw [(iterSyracuse_mod_period_29e o x ho hcyc_syr i).1]
  have hper_11 : ∀ i, c11_29e (iterSyracuse (i + o) x) = c11_29e (iterSyracuse i x) := fun i => by
    rw [(iterSyracuse_mod_period_29e o x ho hcyc_syr i).1]
  have hd1_sum : sumBelow (fun i => d1_29e (iterSyracuse i x)) o ≤
      sumBelow (fun i => c1_29e (iterSyracuse i x)) o := by
    calc
      sumBelow (fun i => d1_29e (iterSyracuse i x)) o
          ≤ sumBelow (fun i => c1_29e (iterSyracuse (i + 1) x)) o := by
              apply sumBelow_mono_29e
              intro i _
              rw [iterSyracuse_add i 1 x]
              exact d1_le_c1_step1_29e (iterSyracuse i x)
      _ = sumBelow (fun i => c1_29e (iterSyracuse i x)) o :=
            sumBelow_shift_k_periodic_29e (fun i => c1_29e (iterSyracuse i x)) o 1 hper_1
  have hd2_sum : sumBelow (fun i => d2_29e (iterSyracuse i x)) o ≤
      sumBelow (fun i => c2_29e (iterSyracuse i x)) o := by
    calc
      sumBelow (fun i => d2_29e (iterSyracuse i x)) o
          ≤ sumBelow (fun i => c2_29e (iterSyracuse (i + 2) x)) o := by
              apply sumBelow_mono_29e
              intro i _
              rw [iterSyracuse_add i 2 x]
              exact d2_le_c2_step2_29e (iterSyracuse i x)
      _ = sumBelow (fun i => c2_29e (iterSyracuse i x)) o :=
            sumBelow_shift_k_periodic_29e (fun i => c2_29e (iterSyracuse i x)) o 2 hper_2
  have hd3_sum : sumBelow (fun i => d3_29e (iterSyracuse i x)) o ≤
      sumBelow (fun i => c3_29e (iterSyracuse i x)) o := by
    calc
      sumBelow (fun i => d3_29e (iterSyracuse i x)) o
          ≤ sumBelow (fun i => c3_29e (iterSyracuse (i + 3) x)) o := by
              apply sumBelow_mono_29e
              intro i _
              rw [iterSyracuse_add i 3 x]
              exact d3_le_c3_step3_29e (iterSyracuse i x)
      _ = sumBelow (fun i => c3_29e (iterSyracuse i x)) o :=
            sumBelow_shift_k_periodic_29e (fun i => c3_29e (iterSyracuse i x)) o 3 hper_3
  have hd9_sum : sumBelow (fun i => d9_29e (iterSyracuse i x)) o ≤
      sumBelow (fun i => c9_29e (iterSyracuse i x)) o := by
    calc
      sumBelow (fun i => d9_29e (iterSyracuse i x)) o
          ≤ sumBelow (fun i => c9_29e (iterSyracuse (i + 9) x)) o := by
              apply sumBelow_mono_29e
              intro i _
              rw [iterSyracuse_add i 9 x]
              exact d9_le_c9_step9_29e (iterSyracuse i x) (hall_33m i) (iterSyracuse_odd i x hx_odd)
      _ = sumBelow (fun i => c9_29e (iterSyracuse i x)) o :=
            sumBelow_shift_k_periodic_29e (fun i => c9_29e (iterSyracuse i x)) o 9 hper_9
  have hd11_sum : sumBelow (fun i => d11_29e (iterSyracuse i x)) o ≤
      sumBelow (fun i => c11_29e (iterSyracuse i x)) o := by
    calc
      sumBelow (fun i => d11_29e (iterSyracuse i x)) o
          ≤ sumBelow (fun i => c11_29e (iterSyracuse (i + 11) x)) o := by
              apply sumBelow_mono_29e
              intro i _
              rw [iterSyracuse_add i 11 x]
              exact d11_le_c11_step11_29e (iterSyracuse i x) (hall_33m i) (iterSyracuse_odd i x hx_odd)
      _ = sumBelow (fun i => c11_29e (iterSyracuse i x)) o :=
            sumBelow_shift_k_periodic_29e (fun i => c11_29e (iterSyracuse i x)) o 11 hper_11
  dsimp [g, h] at hsum
  simp only [sumBelow_add_29e, sumBelow_const_29e] at hsum
  change 5 * o + sumBelow (fun i => c1_29e (iterSyracuse i x)) o +
      sumBelow (fun i => c2_29e (iterSyracuse i x)) o +
      sumBelow (fun i => c3_29e (iterSyracuse i x)) o +
      sumBelow (fun i => c9_29e (iterSyracuse i x)) o +
      sumBelow (fun i => c11_29e (iterSyracuse i x)) o + 1 ≤
    sumPopcountSyracuse o x + sumBelow (fun i => d1_29e (iterSyracuse i x)) o +
      sumBelow (fun i => d2_29e (iterSyracuse i x)) o +
      sumBelow (fun i => d3_29e (iterSyracuse i x)) o +
      sumBelow (fun i => d9_29e (iterSyracuse i x)) o +
      sumBelow (fun i => d11_29e (iterSyracuse i x)) o at hsum
  omega

/-- Integer **`5*o + 1`** Popcount, **`c[32]`** Runs, & **`6*o + 1`** Carry Cycle Law Above `2^25`:
    every nontrivial cycle `(n, p)` rotates to an odd vertex `x ≥ 33,554,433` satisfying:
    1. **`5 * oddSteps p n + 1 ≤ sumPopcountSyracuse (oddSteps p n) x`**
    2. **`3,646,977,916,310,361 * oddSteps p n + 1 ≤ 6,234,549,927,241,963 * sumOnesRuns (oddSteps p n) x`**
    3. **`6 * oddSteps p n + 1 ≤ sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x`**. -/
theorem nontrivial_cycle_five_popcount_six_carry_c32 (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    ∃ x, x % 2 = 1 ∧ 33554433 ≤ x ∧
      iterSyracuse (oddSteps p n) x = x ∧
      sumSyracuseVal (oddSteps p n) x = evenSteps p n ∧
      5 * oddSteps p n + 1 ≤ sumPopcountSyracuse (oddSteps p n) x ∧
      3646977916310361 * oddSteps p n + 1 ≤
        6234549927241963 * sumOnesRuns (oddSteps p n) x ∧
      6 * oddSteps p n + 1 ≤
        sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x := by
  obtain ⟨x, hxodd, hx33, hsy_eq, hval_eq, hruns_c32, _⟩ :=
    nontrivial_cycle_runs_c32_bound n p hn hp hcyc hnontriv
  have hodd_pos : 1 ≤ oddSteps p n := cycle_has_odd_step n p hn hp hcyc
  have hc_emb : ∃ d, 1 ≤ d ∧ iterCollatz d x = iterSyracuse (oddSteps p n) x := by
    have h1 := syracuseStep_iterCollatz_29e x hxodd
    have hs_pos : 1 ≤ syracuseStep x := oddPart_pos (3 * x + 1) (by omega)
    have hs_odd : syracuseStep x % 2 = 1 := oddPart_odd (3 * x + 1) (by omega)
    obtain ⟨d2, hd2⟩ := iterSyracuse_embeds_collatz_29e (oddSteps p n - 1) (syracuseStep x) hs_pos hs_odd
    refine ⟨1 + val2 (3 * x + 1) + d2, by omega, ?_⟩
    rw [iterCollatz_add, h1, hd2]
    have hsp : oddSteps p n = 1 + (oddSteps p n - 1) := by omega
    calc
      iterSyracuse (oddSteps p n - 1) (syracuseStep x)
          = iterSyracuse (oddSteps p n - 1) (iterSyracuse 1 x) := rfl
      _ = iterSyracuse (1 + (oddSteps p n - 1)) x := (iterSyracuse_add 1 (oddSteps p n - 1) x).symm
      _ = iterSyracuse (oddSteps p n) x := congrArg (fun k => iterSyracuse k x) hsp.symm
  obtain ⟨d_emb, hd_pos, hcol_emb⟩ := hc_emb
  have hcol_cyc : iterCollatz d_emb x = x := by rw [hcol_emb, hsy_eq]
  have hx_nontriv : ¬ (x = 1 ∨ x = 2 ∨ x = 4) := by omega
  have hpop5 : 5 * oddSteps p n + 1 ≤ sumPopcountSyracuse (oddSteps p n) x :=
    amortized_five_popcount_29e (oddSteps p n) x d_emb
      hodd_pos hd_pos (by omega) hxodd hsy_eq hcol_cyc hx_nontriv
  have hcar6 : 6 * oddSteps p n + 1 ≤
      sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x := by
    have hcons := syracuse_cycle_carry_conservation (oddSteps p n) x hsy_eq
    omega
  exact ⟨x, hxodd, hx33, hsy_eq, hval_eq, hpop5, hruns_c32, hcar6⟩

/-- Global (`2^25 = 33,554,432`) Syracuse Cycle Popcount (`71,356`), Ones-Runs (`8,348`),
    and **`85,627`**-Carry Floor (`5×` & `6×` at `14,271 ≤ oddSteps`). -/
theorem syracuse_cycle_runs_and_carries_85k_floor (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    ∃ x, x % 2 = 1 ∧ 33554433 ≤ x ∧
      iterSyracuse (oddSteps p n) x = x ∧
      71356 ≤ sumPopcountSyracuse (oddSteps p n) x ∧
      8348 ≤ sumOnesRuns (oddSteps p n) x ∧
      85627 ≤ sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x := by
  have ho_ge : 14271 ≤ oddSteps p n :=
    (nontrivial_cycle_min_period_36890 n p hn hp hcyc hnontriv).1
  obtain ⟨x, hxodd, hx33, hsy_eq, _, hpop, hruns, hcar⟩ :=
    nontrivial_cycle_five_popcount_six_carry_c32 n p hn hp hcyc hnontriv
  refine ⟨x, hxodd, hx33, hsy_eq, by omega, by omega, by omega⟩

/-- Simons–de Weger `m ≤ 18` **`6×` Centillion** (`1.1472 × 10³⁰⁴`) Carry, `5×` Popcount,
    & Single-Trough **`1.062 × 10³⁰²`** Popcount Floor:
    every closed `m ≤ 18`-circuit cycle `(n, p)` rotates to an odd vertex `x ≥ 33,554,433` with:
    * **`sumPopcountSyracuse ≥ 9.560 × 10³⁰³`** (`5×` law)
    * **`sumOnesRuns ≥ 1.118 × 10³⁰³`** (`c[32]` runs ratio)
    * **`sumMul3Carries + sumSyracuseVal ≥ 1.1472 × 10³⁰⁴`** (`6×` carry law)
    * an odd trough vertex satisfying **`popcount (iterShortcut d n) ≥ 1.0622 × 10³⁰²`**. -/
theorem m_le_18_cycle_runs_and_carries_6x_centillion_floor
    (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4))
    (cs : List (Nat × Nat)) (hne : cs ≠ []) (hm18 : cs.length ≤ 18)
    (hv : ValidCircuits cs n) (hsc : iterShortcut (totalStepsCircuits cs) n = n)
    (hodd_eq : totalOddCircuits cs = oddSteps p n) :
    (∃ x, x % 2 = 1 ∧ 33554433 ≤ x ∧
      iterSyracuse (oddSteps p n) x = x ∧
      9560396169351331027639355786997085444932033028390373668229241070915517140314089144273166337254410996997793899730602713473852863402824047578734108019300829920667775656707670661904256992273398381389892044611080459942933615632294002742288997513251129797814246720662728534634056636177689126774145564734876496 ≤
        sumPopcountSyracuse (oddSteps p n) x ∧
      1118494650221743354185969146723621877452258428786680948162707688361375732673276023476250003659990405948878515234524021210718214356016312749754841250850481306365780314192292001934302552172913948188103776495304092722584180229840413082606268282327356721713878164602964648298767038374071653935129263320039206 ≤
        sumOnesRuns (oddSteps p n) x ∧
      11472475403221597233167226944396502533918439634068448401875089285098620568376906973127799604705293196397352679676723256168623436083388857094480929623160995904801330788049204794285108390728078057667870453533296551931520338758752803290746797015901355757377096064795274241560867963413226952128974677681851795 ≤
        sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x) ∧
    (∃ d, (iterShortcut d n) % 2 = 1 ∧
      106226624103903678084881730966634282721467033648781929646991567454616857114600990491924070413937899966642154441451141260820587371142489417541490089103342554674086396185640785132269522136371093126554356051234227332699262395914377808247655527925012553309047185785141428162600629290863212519712728497054184 ≤
        popcount (iterShortcut d n)) := by
  obtain ⟨hA_c, _, _⟩ :=
    simons_de_weger_18_circuits_centillion_bound cs n hne hm18 hn hv hsc hnontriv
  rw [hodd_eq] at hA_c
  obtain ⟨x, hxodd, hx33, hsy_eq, _, hpop, hruns, hcar⟩ :=
    nontrivial_cycle_five_popcount_six_carry_c32 n p hn hp hcyc hnontriv
  have hpop_lo :
      9560396169351331027639355786997085444932033028390373668229241070915517140314089144273166337254410996997793899730602713473852863402824047578734108019300829920667775656707670661904256992273398381389892044611080459942933615632294002742288997513251129797814246720662728534634056636177689126774145564734876496 ≤
        sumPopcountSyracuse (oddSteps p n) x := by
    have hmul5 := Nat.add_le_add_right (Nat.mul_le_mul_left 5 hA_c) 1
    exact Nat.le_trans hmul5 hpop
  have h32_runs :
      6234549927241963 * 1118494650221743354185969146723621877452258428786680948162707688361375732673276023476250003659990405948878515234524021210718214356016312749754841250850481306365780314192292001934302552172913948188103776495304092722584180229840413082606268282327356721713878164602964648298767038374071653935129263320039205 <
        6234549927241963 * sumOnesRuns (oddSteps p n) x := by
    have hnum :
        6234549927241963 * 1118494650221743354185969146723621877452258428786680948162707688361375732673276023476250003659990405948878515234524021210718214356016312749754841250850481306365780314192292001934302552172913948188103776495304092722584180229840413082606268282327356721713878164602964648298767038374071653935129263320039205 <
          3646977916310361 * 1912079233870266205527871157399417088986406605678074733645848214183103428062817828854633267450882199399558779946120542694770572680564809515746821603860165984133555131341534132380851398454679676277978408922216091988586723126458800548457799502650225959562849344132545706926811327235537825354829112946975299 + 1 := by
      decide
    have hm := Nat.add_le_add_right (Nat.mul_le_mul_left 3646977916310361 hA_c) 1
    exact Nat.lt_of_lt_of_le hnum (Nat.le_trans hm hruns)
  have hruns_lo :
      1118494650221743354185969146723621877452258428786680948162707688361375732673276023476250003659990405948878515234524021210718214356016312749754841250850481306365780314192292001934302552172913948188103776495304092722584180229840413082606268282327356721713878164602964648298767038374071653935129263320039206 ≤
        sumOnesRuns (oddSteps p n) x :=
    Nat.lt_of_mul_lt_mul_left h32_runs
  have hcar_lo :
      11472475403221597233167226944396502533918439634068448401875089285098620568376906973127799604705293196397352679676723256168623436083388857094480929623160995904801330788049204794285108390728078057667870453533296551931520338758752803290746797015901355757377096064795274241560867963413226952128974677681851795 ≤
        sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x := by
    have hmul6 := Nat.add_le_add_right (Nat.mul_le_mul_left 6 hA_c) 1
    exact Nat.le_trans hmul6 hcar
  have hvtx := m_le_18_exists_vertex_centillion_popcount cs n hne hm18 hn hv hsc hnontriv
  exact ⟨⟨x, hxodd, hx33, hsy_eq, hpop_lo, hruns_lo, hcar_lo⟩, hvtx⟩

/-- Master Phase 29 Unconditional Cycle Obstruction Synthesis:
    upgrades `master_phase28_cycle_obstructions` across Phases 1–29:
    1. Every iterate obeys **`33,554,433 ≤ T^j(n)`**, **`3 ∤ T^j(n)`**, and exact
       `{2, 3, 6^⊥}` drift splitting;
    2. Global period **`36,890 ≤ p`** (`14,271 ≤ oddSteps ∧ 22,619 ≤ evenSteps`),
       `c[32]` slope **`9,881,527,843,552,324 * oddSteps p n + 1 ≤ 6,234,549,927,241,963 * evenSteps p n`**,
       Hamming weight **`10 ≤ popcount`**, and **`71,356` / `8,348` / `85,627`**
       integer `5×` popcount / `c[32]` runs / `6×` carry cycle floors;
    3. Doubled Phase 26–29 circuit bounds **`m ≤ 2,075`** (`40,328`), **`m ≤ 610`** (`122,703`),
       **`m ≤ 366`** (`205,078`), **`m ≤ 122`** (`492,531`), and **`m ≤ 18`** Centillion (`4.942e303`);
    4. Universal `m`-circuit trough `v_2` locking (`AllTroughsExactVal2 cs n`). -/
theorem master_phase29_cycle_obstructions (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    (∀ j, 33554433 ≤ iterCollatz j n ∧ (iterCollatz j n) % 3 ≠ 0 ∧
      val2 (collatzDrift p (iterCollatz j n)) = val2 (iterCollatz j n) ∧
      val3 (collatzDrift p (iterCollatz j n)) = 0 ∧
      coprime6Part (collatzDrift p (iterCollatz j n)) =
        oddPart (collatzDrift p (iterCollatz j n))) ∧
    (14271 ≤ oddSteps p n ∧ 22619 ≤ evenSteps p n ∧ 36890 ≤ p ∧
      9881527843552324 * oddSteps p n + 1 ≤ 6234549927241963 * evenSteps p n) ∧
    (∃ k, (iterCollatz k n) % 2 = 1 ∧ 10 ≤ popcount (iterCollatz k n)) ∧
    (∃ x, x % 2 = 1 ∧ 33554433 ≤ x ∧
      iterSyracuse (oddSteps p n) x = x ∧
      71356 ≤ sumPopcountSyracuse (oddSteps p n) x ∧
      8348 ≤ sumOnesRuns (oddSteps p n) x ∧
      85627 ≤ sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x) ∧
    (∀ cs : List (Nat × Nat), cs ≠ [] → cs.length ≤ 2075 → ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n → 40328 ≤ totalCollatzPeriodCircuits cs) ∧
    (∀ cs : List (Nat × Nat), cs ≠ [] → cs.length ≤ 610 → ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n → 122703 ≤ totalCollatzPeriodCircuits cs) ∧
    (∀ cs : List (Nat × Nat), cs ≠ [] → cs.length ≤ 366 → ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n → 205078 ≤ totalCollatzPeriodCircuits cs) ∧
    (∀ cs : List (Nat × Nat), cs ≠ [] → cs.length ≤ 122 → ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n → 492531 ≤ totalCollatzPeriodCircuits cs) ∧
    (∀ cs : List (Nat × Nat), cs ≠ [] → cs.length ≤ 18 → ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n →
      4942653117962275765241711485261776000963131011446348970620246722298374232129868715827014927319107623466971779640430513630119912302610675199139948682790643828701175884383203181267369340747300328591200116016946798764693762254541474928580706160433782646074760391833426360320641741225051150431435404229644894 ≤
        totalCollatzPeriodCircuits cs) ∧
    (∀ cs : List (Nat × Nat), ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n → AllTroughsExactVal2 cs n) := by
  have h28 := master_phase28_cycle_obstructions n p hn hp hcyc hnontriv
  have hslope32 := cycle_c32_even_odd_slope n p hn hp hcyc
  have h85k := syracuse_cycle_runs_and_carries_85k_floor n p hn hp hcyc hnontriv
  exact ⟨h28.1, ⟨h28.2.1.1, h28.2.1.2.1, h28.2.1.2.2.1, hslope32⟩, h28.2.2.1, h85k,
    h28.2.2.2.2.1, h28.2.2.2.2.2.1, h28.2.2.2.2.2.2.1, h28.2.2.2.2.2.2.2.1,
    h28.2.2.2.2.2.2.2.2.1, h28.2.2.2.2.2.2.2.2.2⟩

end CollatzLean
