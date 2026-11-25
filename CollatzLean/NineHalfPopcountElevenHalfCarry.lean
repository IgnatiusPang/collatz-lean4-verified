import CollatzLean.HigherConvergentC22C27
import CollatzLean.SixAdicBorelMonoid
import CollatzLean.SyracuseRisingRail
import CollatzLean.PopcountFourClassification
import CollatzLean.FourPopcountFiveCarrySynthesis

namespace CollatzLean

/-!
# Phase 28E: `9/2` Popcount Law, `11/2` (`10`-Centillion) Carry Synthesis, & Master Phase 28 Obstructions

Synthesizes Phases 28A–28D with Phases 1–27 above `2^25 = 33,554,432`:

1. **4-Lag `(9/2)` Cycle Popcount & `(11/2)` Carry Potential (`nontrivial_cycle_nine_half_popcount_eleven_half_carry_c26`):**
   Every nontrivial Collatz cycle `(n, p)` rotates to an odd vertex `x ≥ 33,554,433` satisfying:
   * **`9 * oddSteps p n + 5 ≤ 2 * sumPopcountSyracuse (oddSteps p n) x`**
   * **`3,604,781,551,041 * oddSteps p n + 1 ≤ 6,162,414,764,360 * sumOnesRuns (oddSteps p n) x`** (`c[26]`)
   * **`11 * oddSteps p n + 5 ≤ 2 * (sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x)`**.
2. **Global `78,493`-Carry Cycle Floor (`syracuse_cycle_runs_and_carries_78k_floor`):**
   At `14,271 ≤ oddSteps p n` (`StreamSieve33M.lean`):
   `64,222 ≤ sumPopcountSyracuse`, `8,348 ≤ sumOnesRuns`, and **`78,493 ≤ sumMul3Carries + sumSyracuseVal`**.
3. **Simons–de Weger `m ≤ 18` `10`-Centillion `11/2` Carry Upgrade (`m_le_18_cycle_runs_and_carries_ten_centillion_floor`):**
   `8.604 × 10³⁰³ ≤ sumPopcountSyracuse`, `1.118 × 10³⁰³ ≤ sumOnesRuns` (`c[26]`), and
   **`1.0516 × 10³⁰⁴ ≤ sumMul3Carries + sumSyracuseVal`**.
4. **`master_phase28_cycle_obstructions`:** unified global obstruction theorem across Phases 1–28.
-/

private theorem pow_le_pow_exp_28e {b e1 e2 : Nat} (hb : 1 ≤ b) (h : e1 ≤ e2) : b ^ e1 ≤ b ^ e2 := by
  have hsplit : e2 = e1 + (e2 - e1) := by omega
  rw [hsplit, Nat.pow_add]
  have hpos : 1 ≤ b ^ (e2 - e1) := one_le_pow_pos b _ hb
  have hm := Nat.mul_le_mul_left (b ^ e1) hpos
  omega

private theorem oddPart_of_odd_28e (y : Nat) (hy : y % 2 = 1) : oddPart y = y := by
  rw [oddPart]
  split <;> omega

private theorem iterSyracuse_mod_period_28e (o x : Nat) (_ho : 1 ≤ o) (hcyc : iterSyracuse o x = x) :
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

private theorem val2_halving_iterCollatz_28e :
    ∀ (z : Nat), 1 ≤ z → iterCollatz (val2 z) z = oddPart z := by
  intro z hz
  refine Nat.strongRecOn (motive := fun m => 1 ≤ m → iterCollatz (val2 m) m = oddPart m) z ?_ hz
  intro m ihm hm
  rw [val2, oddPart]
  split
  · rename_i hc
    have hstep : collatzStep m = m / 2 := by unfold collatzStep; simp [hc.2]
    have ih' := ihm (m / 2) (by omega) (by omega)
    change iterCollatz (val2 (m / 2) + 1) m = oddPart (m / 2)
    rw [Nat.add_comm (val2 (m / 2)) 1, iterCollatz_add]
    change iterCollatz (val2 (m / 2)) (collatzStep m) = oddPart (m / 2)
    rw [hstep]
    exact ih'
  · rfl

private theorem syracuseStep_embeds_collatz_28e (n : Nat) (hn : 1 ≤ n) (_hodd : n % 2 = 1) :
    iterCollatz (1 + val2 (3 * n + 1)) n = syracuseStep n := by
  have hc1 : collatzStep n = 3 * n + 1 := by unfold collatzStep; split <;> omega
  rw [iterCollatz_add]
  change iterCollatz (val2 (3 * n + 1)) (collatzStep n) = syracuseStep n
  rw [hc1]
  exact val2_halving_iterCollatz_28e (3 * n + 1) (by omega)

private theorem iterSyracuse_embeds_collatz_28e :
    ∀ (k n : Nat), 1 ≤ n → n % 2 = 1 →
      ∃ d, iterCollatz d n = iterSyracuse k n := by
  intro k
  induction k with
  | zero => intro _ _ _; exact ⟨0, rfl⟩
  | succ k ih =>
    intro n hn hodd
    have hs_pos : 1 ≤ syracuseStep n := oddPart_pos (3 * n + 1) (by omega)
    have hs_odd : syracuseStep n % 2 = 1 := oddPart_odd (3 * n + 1) (by omega)
    obtain ⟨d2, hd2⟩ := ih (syracuseStep n) hs_pos hs_odd
    exact ⟨1 + val2 (3 * n + 1) + d2,
      by rw [iterCollatz_add, syracuseStep_embeds_collatz_28e n hn hodd]; exact hd2⟩

private theorem odd_gt_one_popcount_ge_two_28e (z : Nat) (hodd : z % 2 = 1) (hz : 3 ≤ z) :
    2 ≤ popcount z := by
  have hz2_pos : 1 ≤ z / 2 := by omega
  have hpop2 : 1 ≤ popcount (z / 2) := by
    refine Nat.strongRecOn (motive := fun m => 1 ≤ m → 1 ≤ popcount m) (z / 2) ?_ hz2_pos
    intro m ih hm
    rw [popcount_step m (by omega)]
    rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
    · have := ih (m / 2) (by omega) (by omega)
      omega
    · omega
  rw [popcount_step z (by omega)]
  omega

private theorem sumBelow_mono_28e (g h : Nat → Nat) (o : Nat)
    (hle : ∀ i, i < o → g i ≤ h i) : sumBelow g o ≤ sumBelow h o := by
  induction o with
  | zero => simp [sumBelow]
  | succ o ih =>
    simp only [sumBelow]
    have h1 := ih (fun i hi => hle i (by omega))
    have h2 := hle o (by omega)
    omega

private theorem sumBelow_le_add_bump_28e (g h : Nat → Nat) (o i0 B : Nat)
    (hi0 : i0 < o) (hle : ∀ i, i < o → g i ≤ h i) (hbump : g i0 + B ≤ h i0) :
    sumBelow g o + B ≤ sumBelow h o := by
  induction o with
  | zero => omega
  | succ o ih =>
    simp only [sumBelow]
    rcases Nat.lt_or_ge i0 o with hlt | hge
    · have ih' := ih hlt (fun i hi => hle i (by omega))
      have hlast := hle o (by omega)
      omega
    · have hi_eq : i0 = o := by omega
      rw [hi_eq] at hbump
      have hsub := sumBelow_mono_28e g h o (fun i hi => hle i (by omega))
      omega

private theorem sumBelow_shift1_periodic_28e (f : Nat → Nat) (o : Nat) (hper : ∀ i, f (i + o) = f i) :
    sumBelow (fun i => f (i + 1)) o = sumBelow f o := by
  have aux : ∀ k, sumBelow (fun i => f (i + 1)) k + f 0 = sumBelow f k + f k := by
    intro k
    induction k with
    | zero => simp [sumBelow]
    | succ k ih =>
      simp only [sumBelow]
      omega
  have h := aux o
  have h0 : f o = f 0 := by simpa [Nat.zero_add] using hper 0
  rw [h0] at h
  omega

private theorem sumBelow_shift_k_periodic_28e (f : Nat → Nat) (o k : Nat)
    (hper : ∀ i, f (i + o) = f i) :
    sumBelow (fun i => f (i + k)) o = sumBelow f o := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hper' : ∀ i, f (i + o + k) = f (i + k) := by
      intro i
      rw [Nat.add_right_comm i o k]
      exact hper (i + k)
    have hs := sumBelow_shift1_periodic_28e (fun i => f (i + k)) o hper'
    have hfun : (fun i => f (i + (k + 1))) = (fun i => f (i + 1 + k)) := by
      funext i
      congr 1
      omega
    rw [hfun, hs, ih]

private def d1_28e (z : Nat) : Nat :=
  if popcount z == 4 && decide (5 ≤ popcount (syracuseStep z)) then 1 else 0

private def d9_28e (z : Nat) : Nat :=
  if popcount z == 4 && !decide (5 ≤ popcount (syracuseStep z)) then 1 else 0

private def d3_28e (z : Nat) : Nat :=
  if popcount z == 3 && decide (7 ≤ popcount (iterSyracuse 3 z)) then 3 else 0

private def d11_28e (z : Nat) : Nat :=
  if popcount z == 2 then 5
  else if popcount z == 3 && !decide (7 ≤ popcount (iterSyracuse 3 z)) then 3
  else 0

private def c1_28e (w : Nat) : Nat :=
  if 5 ≤ popcount w then 1 else 0

private def c3_28e (w : Nat) : Nat :=
  if 7 ≤ popcount w ∧ popcount w ≤ 9 then 3 else 0

private def c9_28e (w : Nat) : Nat :=
  if 9 ≤ popcount w ∧ popcount w ≤ 10 then 4 else 0

private def c11_28e (w : Nat) : Nat :=
  if 11 ≤ popcount w then 5 else 0

private theorem d1_le_c1_step1_28e (z : Nat) :
    d1_28e z ≤ c1_28e (iterSyracuse 1 z) := by
  dsimp [d1_28e, c1_28e]
  have h1 : iterSyracuse 1 z = syracuseStep z := rfl
  rw [h1]
  by_cases hp4 : popcount z = 4
  · by_cases h5 : 5 ≤ popcount (syracuseStep z)
    · simp [hp4, h5]
    · simp [hp4, h5]
  · have hb4 : (popcount z == 4) = false := beq_false_of_ne hp4
    simp [hb4]

private theorem d9_le_c9_step9_28e (z : Nat) (hz : 33554433 ≤ z) (hodd : z % 2 = 1) :
    d9_28e z ≤ c9_28e (iterSyracuse 9 z) := by
  by_cases hp4 : popcount z = 4
  · by_cases h5 : 5 ≤ popcount (syracuseStep z)
    · have hf : d9_28e z = 0 := by simp [d9_28e, hp4, h5]
      omega
    · have hd1 : d9_28e z = 1 := by simp [d9_28e, hp4, h5]
      rcases odd_popcount_four_one_or_nine_step z hz hodd hp4 with h_step1 | ⟨h9_lo, h9_hi⟩
      · exact absurd h_step1 h5
      · have hc : c9_28e (iterSyracuse 9 z) = 4 := by simp [c9_28e, h9_lo, h9_hi]
        omega
  · have hf : d9_28e z = 0 := by
      dsimp [d9_28e]
      have hb4 : (popcount z == 4) = false := beq_false_of_ne hp4
      simp [hb4]
    omega

private theorem d3_le_c3_step3_28e (z : Nat) (hz : 33554433 ≤ z) (hodd : z % 2 = 1) :
    d3_28e z ≤ c3_28e (iterSyracuse 3 z) := by
  by_cases hp3 : popcount z = 3
  · by_cases h7 : 7 ≤ popcount (iterSyracuse 3 z)
    · have hd3 : d3_28e z = 3 := by simp [d3_28e, hp3, h7]
      have hup := (odd_popcount_three_three_step_bounds z (by omega) hodd hp3).2
      have hc3 : c3_28e (iterSyracuse 3 z) = 3 := by simp [c3_28e, h7, hup]
      omega
    · have hf : d3_28e z = 0 := by simp [d3_28e, hp3, h7]
      omega
  · have hf : d3_28e z = 0 := by
      dsimp [d3_28e]
      have hb3 : (popcount z == 3) = false := beq_false_of_ne hp3
      simp [hb3]
    omega

private theorem d11_le_c11_step11_28e (z : Nat) (hz : 33554433 ≤ z) (hodd : z % 2 = 1) :
    d11_28e z ≤ c11_28e (iterSyracuse 11 z) := by
  by_cases hp2 : popcount z = 2
  · have hd5 : d11_28e z = 5 := by simp [d11_28e, hp2]
    have h14 := popcount_two_step11_eq_14 z hz hodd hp2
    have hc5 : c11_28e (iterSyracuse 11 z) = 5 := by simp [c11_28e]; omega
    omega
  · by_cases hp3 : popcount z = 3
    · by_cases h7 : 7 ≤ popcount (iterSyracuse 3 z)
      · have hf : d11_28e z = 0 := by simp [d11_28e, hp3, h7]
        omega
      · have hd3 : d11_28e z = 3 := by simp [d11_28e, hp3, h7]
        rcases odd_popcount_three_three_or_eleven_step z hz hodd hp3 with hbad | h11
        · exact absurd hbad h7
        · have hc5 : c11_28e (iterSyracuse 11 z) = 5 := by simp [c11_28e, h11]
          omega
    · have hf : d11_28e z = 0 := by
        dsimp [d11_28e]
        have hb2 : (popcount z == 2) = false := beq_false_of_ne hp2
        have hb3 : (popcount z == 3) = false := beq_false_of_ne hp3
        simp [hb2, hb3]
      omega

private theorem pointwise_potential_28e (z : Nat) (hz : 3 ≤ z) (hodd : z % 2 = 1) :
    9 + c1_28e z + c3_28e z + c9_28e z + c11_28e z ≤
      2 * popcount z + d1_28e z + d3_28e z + d9_28e z + d11_28e z := by
  have hp_ge2 : 2 ≤ popcount z := odd_gt_one_popcount_ge_two_28e z hodd hz
  have hc_bnd : ∀ n,
      (5 ≤ n → c1_28e z ≤ 1) → True := fun _ _ => trivial
  dsimp [c1_28e, c3_28e, c9_28e, c11_28e, d1_28e, d3_28e, d9_28e, d11_28e]
  rcases Nat.lt_or_ge (popcount z) 11 with hlt11 | hge11
  · rcases (show popcount z = 2 ∨ popcount z = 3 ∨ popcount z = 4 ∨ popcount z = 5 ∨
        popcount z = 6 ∨ popcount z = 7 ∨ popcount z = 8 ∨ popcount z = 9 ∨
        popcount z = 10 by omega) with hp | hp | hp | hp | hp | hp | hp | hp | hp <;>
    · rw [hp]
      simp
      repeat (first | split | omega)
  · have h2 : popcount z ≠ 2 := by omega
    have h3 : popcount z ≠ 3 := by omega
    have h4 : popcount z ≠ 4 := by omega
    have h5 : 5 ≤ popcount z := by omega
    have hle9 : ¬ (7 ≤ popcount z ∧ popcount z ≤ 9) := by omega
    have hle10 : ¬ (9 ≤ popcount z ∧ popcount z ≤ 10) := by omega
    simp [h2, h3, h4, h5, hle9, hle10, hge11]
    omega

private theorem bonus_at_ten_28e (z : Nat) (hp : 10 ≤ popcount z) :
    9 + c1_28e z + c3_28e z + c9_28e z + c11_28e z + 5 ≤
      2 * popcount z + d1_28e z + d3_28e z + d9_28e z + d11_28e z := by
  dsimp [c1_28e, c3_28e, c9_28e, c11_28e, d1_28e, d3_28e, d9_28e, d11_28e]
  by_cases hp10 : popcount z = 10
  · simp [hp10]
  · have hp11 : 11 ≤ popcount z := by omega
    have hle9 : ¬ (7 ≤ popcount z ∧ popcount z ≤ 9) := by omega
    have hle10 : ¬ (9 ≤ popcount z ∧ popcount z ≤ 10) := by omega
    have h5 : 5 ≤ popcount z := by omega
    simp [h5, hle9, hle10, hp11]
    omega

private theorem amortized_nine_half_popcount_28e (o x p : Nat) (ho : 1 ≤ o) (hp : 1 ≤ p)
    (hx_pos : 1 ≤ x) (hx_odd : x % 2 = 1)
    (hcyc_syr : iterSyracuse o x = x)
    (hcyc_col : iterCollatz p x = x)
    (hx_nontriv : ¬ (x = 1 ∨ x = 2 ∨ x = 4)) :
    9 * o + 5 ≤ 2 * sumPopcountSyracuse o x := by
  have hall_33m : ∀ i, 33554433 ≤ iterSyracuse i x := by
    intro i
    obtain ⟨d, hd⟩ := iterSyracuse_embeds_collatz_28e i x hx_pos hx_odd
    rw [← hd]
    exact nontrivial_cycle_all_ge_33554433 x p hx_pos hp hcyc_col hx_nontriv d
  obtain ⟨k0, hk0_odd, hk0_pop⟩ := (master_phase24_cycle_obstructions x p hx_pos hp hcyc_col hx_nontriv).2.2.1
  have hmod_i0 : ∃ i0, i0 < o ∧ 10 ≤ popcount (iterSyracuse i0 x) := by
    have hcomm := oddPart_iterCollatz_eq_iterSyracuse k0 x hx_pos
    rw [oddPart_of_odd_28e _ hk0_odd, oddPart_of_odd_28e x hx_odd] at hcomm
    let m0 := oddSteps k0 x
    have hm_eq := (iterSyracuse_mod_period_28e o x ho hcyc_syr m0).2
    refine ⟨m0 % o, Nat.mod_lt m0 ho, ?_⟩
    rw [← hm_eq, ← hcomm]
    exact hk0_pop
  obtain ⟨i0, hi0_lt, hi0_pop⟩ := hmod_i0
  let g : Nat → Nat := fun i =>
    9 + c1_28e (iterSyracuse i x) + c3_28e (iterSyracuse i x) +
      c9_28e (iterSyracuse i x) + c11_28e (iterSyracuse i x)
  let h : Nat → Nat := fun i =>
    2 * popcount (iterSyracuse i x) + d1_28e (iterSyracuse i x) + d3_28e (iterSyracuse i x) +
      d9_28e (iterSyracuse i x) + d11_28e (iterSyracuse i x)
  have hle : ∀ i, i < o → g i ≤ h i := fun i _ =>
    pointwise_potential_28e (iterSyracuse i x) (by have := hall_33m i; omega) (iterSyracuse_odd i x hx_odd)
  have hbump : g i0 + 5 ≤ h i0 := bonus_at_ten_28e (iterSyracuse i0 x) hi0_pop
  have hsum := sumBelow_le_add_bump_28e g h o i0 5 hi0_lt hle hbump
  have hper_1 : ∀ i, c1_28e (iterSyracuse (i + o) x) = c1_28e (iterSyracuse i x) := fun i => by
    rw [(iterSyracuse_mod_period_28e o x ho hcyc_syr i).1]
  have hper_3 : ∀ i, c3_28e (iterSyracuse (i + o) x) = c3_28e (iterSyracuse i x) := fun i => by
    rw [(iterSyracuse_mod_period_28e o x ho hcyc_syr i).1]
  have hper_9 : ∀ i, c9_28e (iterSyracuse (i + o) x) = c9_28e (iterSyracuse i x) := fun i => by
    rw [(iterSyracuse_mod_period_28e o x ho hcyc_syr i).1]
  have hper_11 : ∀ i, c11_28e (iterSyracuse (i + o) x) = c11_28e (iterSyracuse i x) := fun i => by
    rw [(iterSyracuse_mod_period_28e o x ho hcyc_syr i).1]
  have hd1_sum : sumBelow (fun i => d1_28e (iterSyracuse i x)) o ≤
      sumBelow (fun i => c1_28e (iterSyracuse i x)) o := by
    calc
      sumBelow (fun i => d1_28e (iterSyracuse i x)) o
          ≤ sumBelow (fun i => c1_28e (iterSyracuse (i + 1) x)) o := by
              apply sumBelow_mono_28e
              intro i _
              rw [iterSyracuse_add i 1 x]
              exact d1_le_c1_step1_28e (iterSyracuse i x)
      _ = sumBelow (fun i => c1_28e (iterSyracuse i x)) o :=
            sumBelow_shift_k_periodic_28e (fun i => c1_28e (iterSyracuse i x)) o 1 hper_1
  have hd3_sum : sumBelow (fun i => d3_28e (iterSyracuse i x)) o ≤
      sumBelow (fun i => c3_28e (iterSyracuse i x)) o := by
    calc
      sumBelow (fun i => d3_28e (iterSyracuse i x)) o
          ≤ sumBelow (fun i => c3_28e (iterSyracuse (i + 3) x)) o := by
              apply sumBelow_mono_28e
              intro i _
              rw [iterSyracuse_add i 3 x]
              exact d3_le_c3_step3_28e (iterSyracuse i x) (hall_33m i) (iterSyracuse_odd i x hx_odd)
      _ = sumBelow (fun i => c3_28e (iterSyracuse i x)) o :=
            sumBelow_shift_k_periodic_28e (fun i => c3_28e (iterSyracuse i x)) o 3 hper_3
  have hd9_sum : sumBelow (fun i => d9_28e (iterSyracuse i x)) o ≤
      sumBelow (fun i => c9_28e (iterSyracuse i x)) o := by
    calc
      sumBelow (fun i => d9_28e (iterSyracuse i x)) o
          ≤ sumBelow (fun i => c9_28e (iterSyracuse (i + 9) x)) o := by
              apply sumBelow_mono_28e
              intro i _
              rw [iterSyracuse_add i 9 x]
              exact d9_le_c9_step9_28e (iterSyracuse i x) (hall_33m i) (iterSyracuse_odd i x hx_odd)
      _ = sumBelow (fun i => c9_28e (iterSyracuse i x)) o :=
            sumBelow_shift_k_periodic_28e (fun i => c9_28e (iterSyracuse i x)) o 9 hper_9
  have hd11_sum : sumBelow (fun i => d11_28e (iterSyracuse i x)) o ≤
      sumBelow (fun i => c11_28e (iterSyracuse i x)) o := by
    calc
      sumBelow (fun i => d11_28e (iterSyracuse i x)) o
          ≤ sumBelow (fun i => c11_28e (iterSyracuse (i + 11) x)) o := by
              apply sumBelow_mono_28e
              intro i _
              rw [iterSyracuse_add i 11 x]
              exact d11_le_c11_step11_28e (iterSyracuse i x) (hall_33m i) (iterSyracuse_odd i x hx_odd)
      _ = sumBelow (fun i => c11_28e (iterSyracuse i x)) o :=
            sumBelow_shift_k_periodic_28e (fun i => c11_28e (iterSyracuse i x)) o 11 hper_11
  have hg_sum : sumBelow g o = 9 * o +
      sumBelow (fun i => c1_28e (iterSyracuse i x)) o +
      sumBelow (fun i => c3_28e (iterSyracuse i x)) o +
      sumBelow (fun i => c9_28e (iterSyracuse i x)) o +
      sumBelow (fun i => c11_28e (iterSyracuse i x)) o := by
    have aux : ∀ k, sumBelow g k = 9 * k +
        sumBelow (fun i => c1_28e (iterSyracuse i x)) k +
        sumBelow (fun i => c3_28e (iterSyracuse i x)) k +
        sumBelow (fun i => c9_28e (iterSyracuse i x)) k +
        sumBelow (fun i => c11_28e (iterSyracuse i x)) k := by
      intro k
      induction k with
      | zero => simp [sumBelow]
      | succ k ih =>
        change sumBelow g k + g k = 9 * (k + 1) +
          (sumBelow (fun i => c1_28e (iterSyracuse i x)) k + c1_28e (iterSyracuse k x)) +
          (sumBelow (fun i => c3_28e (iterSyracuse i x)) k + c3_28e (iterSyracuse k x)) +
          (sumBelow (fun i => c9_28e (iterSyracuse i x)) k + c9_28e (iterSyracuse k x)) +
          (sumBelow (fun i => c11_28e (iterSyracuse i x)) k + c11_28e (iterSyracuse k x))
        rw [ih]
        dsimp [g]
        omega
    exact aux o
  have hh_sum : sumBelow h o = 2 * sumPopcountSyracuse o x +
      sumBelow (fun i => d1_28e (iterSyracuse i x)) o +
      sumBelow (fun i => d3_28e (iterSyracuse i x)) o +
      sumBelow (fun i => d9_28e (iterSyracuse i x)) o +
      sumBelow (fun i => d11_28e (iterSyracuse i x)) o := by
    have aux : ∀ k, sumBelow h k = 2 * sumBelow (fun i => popcount (iterSyracuse i x)) k +
        sumBelow (fun i => d1_28e (iterSyracuse i x)) k +
        sumBelow (fun i => d3_28e (iterSyracuse i x)) k +
        sumBelow (fun i => d9_28e (iterSyracuse i x)) k +
        sumBelow (fun i => d11_28e (iterSyracuse i x)) k := by
      intro k
      induction k with
      | zero => simp [sumBelow]
      | succ k ih =>
        change sumBelow h k + h k =
          2 * (sumBelow (fun i => popcount (iterSyracuse i x)) k + popcount (iterSyracuse k x)) +
          (sumBelow (fun i => d1_28e (iterSyracuse i x)) k + d1_28e (iterSyracuse k x)) +
          (sumBelow (fun i => d3_28e (iterSyracuse i x)) k + d3_28e (iterSyracuse k x)) +
          (sumBelow (fun i => d9_28e (iterSyracuse i x)) k + d9_28e (iterSyracuse k x)) +
          (sumBelow (fun i => d11_28e (iterSyracuse i x)) k + d11_28e (iterSyracuse k x))
        rw [ih]
        dsimp [h]
        omega
    exact aux o
  rw [hg_sum, hh_sum] at hsum
  omega

/-- Half-Integer `(9/2)` Popcount, `c[26]` Runs, & `(11/2)` Carry Cycle Theorem Above `2^25`:
    every nontrivial Collatz cycle `(n, p)` rotates to an odd vertex `x ≥ 33,554,433` whose
    `oddSteps p n`-step Syracuse orbit simultaneously obeys:
    * **`9 * oddSteps p n + 5 ≤ 2 * sumPopcountSyracuse (oddSteps p n) x`**
    * **`3,604,781,551,041 * oddSteps p n + 1 ≤ 6,162,414,764,360 * sumOnesRuns (oddSteps p n) x`**
    * **`11 * oddSteps p n + 5 ≤ 2 * (sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x)`**. -/
theorem nontrivial_cycle_nine_half_popcount_eleven_half_carry_c26 (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    ∃ x, x % 2 = 1 ∧ 33554433 ≤ x ∧
      iterSyracuse (oddSteps p n) x = x ∧
      sumSyracuseVal (oddSteps p n) x = evenSteps p n ∧
      9 * oddSteps p n + 5 ≤ 2 * sumPopcountSyracuse (oddSteps p n) x ∧
      3604781551041 * oddSteps p n + 1 ≤ 6162414764360 * sumOnesRuns (oddSteps p n) x ∧
      11 * oddSteps p n + 5 ≤ 2 * (sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x) := by
  obtain ⟨x, hxodd, hx33, hsy_eq, hval_eq, hruns_c26, _⟩ :=
    nontrivial_cycle_runs_c26_bound n p hn hp hcyc hnontriv
  have hodd_pos : 1 ≤ oddSteps p n := cycle_has_odd_step n p hn hp hcyc
  have hc_emb : ∃ d, 1 ≤ d ∧ iterCollatz d x = iterSyracuse (oddSteps p n) x := by
    have h1 := syracuseStep_embeds_collatz_28e x (by omega) hxodd
    have hs_pos : 1 ≤ syracuseStep x := oddPart_pos (3 * x + 1) (by omega)
    have hs_odd : syracuseStep x % 2 = 1 := oddPart_odd (3 * x + 1) (by omega)
    obtain ⟨d2, hd2⟩ := iterSyracuse_embeds_collatz_28e (oddSteps p n - 1) (syracuseStep x) hs_pos hs_odd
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
  have hpop92 : 9 * oddSteps p n + 5 ≤ 2 * sumPopcountSyracuse (oddSteps p n) x :=
    amortized_nine_half_popcount_28e (oddSteps p n) x d_emb
      hodd_pos hd_pos (by omega) hxodd hsy_eq hcol_cyc hx_nontriv
  have hcar112 : 11 * oddSteps p n + 5 ≤
      2 * (sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x) := by
    have hcons := syracuse_cycle_carry_conservation (oddSteps p n) x hsy_eq
    omega
  exact ⟨x, hxodd, hx33, hsy_eq, hval_eq, hpop92, hruns_c26, hcar112⟩

/-- Global (`2^25 = 33,554,432`) Syracuse Cycle Popcount (`64,222`), Ones-Runs (`8,348`),
    and **`78,493`**-Carry Floor (`9/2` & `11/2` at `14,271 ≤ oddSteps`). -/
theorem syracuse_cycle_runs_and_carries_78k_floor (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    ∃ x, x % 2 = 1 ∧ 33554433 ≤ x ∧
      iterSyracuse (oddSteps p n) x = x ∧
      64222 ≤ sumPopcountSyracuse (oddSteps p n) x ∧
      8348 ≤ sumOnesRuns (oddSteps p n) x ∧
      78493 ≤ sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x := by
  have ho_ge : 14271 ≤ oddSteps p n :=
    (nontrivial_cycle_min_period_36890 n p hn hp hcyc hnontriv).1
  obtain ⟨x, hxodd, hx33, hsy_eq, _, hpop, hruns, hcar⟩ :=
    nontrivial_cycle_nine_half_popcount_eleven_half_carry_c26 n p hn hp hcyc hnontriv
  refine ⟨x, hxodd, hx33, hsy_eq, by omega, by omega, by omega⟩

/-- Simons–de Weger `m ≤ 18` **`10`-Centillion** (`1.0516 × 10³⁰⁴`) Carry & `9/2` Popcount Upgrade:
    every closed `m ≤ 18`-circuit cycle `(n, p)` rotates to an odd vertex `x ≥ 33,554,433` with:
    * **`sumPopcountSyracuse ≥ 8.604 × 10³⁰³`** (`9/2` law)
    * **`sumOnesRuns ≥ 1.118 × 10³⁰³`** (`c[26]` runs ratio)
    * **`sumMul3Carries + sumSyracuseVal ≥ 1.0516 × 10³⁰⁴`** (`11/2` law — crossing `10`-Centillion!). -/
theorem m_le_18_cycle_runs_and_carries_ten_centillion_floor
    (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4))
    (cs : List (Nat × Nat)) (hne : cs ≠ []) (hm18 : cs.length ≤ 18)
    (hv : ValidCircuits cs n) (hsc : iterShortcut (totalStepsCircuits cs) n = n)
    (hodd_eq : totalOddCircuits cs = oddSteps p n) :
    ∃ x, x % 2 = 1 ∧ 33554433 ≤ x ∧
      iterSyracuse (oddSteps p n) x = x ∧
      8604356552416197924875420208297376900438829725551336301406316963823965426282680229845849703528969897298014509757542442126467577062541642820860697217370746928600998091036903595713831293046058543250902840149972413948640254069064602468060097761926016818032822048596455681170650972559920214096731008261388848 ≤
        sumPopcountSyracuse (oddSteps p n) x ∧
      1118494650221743354185969146723621877452258428786680948162707688361375732673276023476250003659990405948878515234524021210718214356016312749754841250850481306365780314192292001934302552172913948188103776495304092722584180229840413082606268282327356721713878164602964648298767038374071653935129263320039206 ≤
        sumOnesRuns (oddSteps p n) x ∧
      10516435786286464130403291365696793989425236331229411035052165178007068854345498058700482970979852096697573289703662984821238149743106452336607518821230912912734553222378437728094682691500738219528881249072188505937226977195523403016517897264576242777595671392729001388097462299795458039451560121208364147 ≤
        sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x := by
  obtain ⟨hA_c, _, _⟩ :=
    simons_de_weger_18_circuits_centillion_bound cs n hne hm18 hn hv hsc hnontriv
  rw [hodd_eq] at hA_c
  obtain ⟨x, hxodd, hx33, hsy_eq, _, hpop, hruns, hcar⟩ :=
    nontrivial_cycle_nine_half_popcount_eleven_half_carry_c26 n p hn hp hcyc hnontriv
  have hpop_eq :
      2 * 8604356552416197924875420208297376900438829725551336301406316963823965426282680229845849703528969897298014509757542442126467577062541642820860697217370746928600998091036903595713831293046058543250902840149972413948640254069064602468060097761926016818032822048596455681170650972559920214096731008261388848 =
        9 * 1912079233870266205527871157399417088986406605678074733645848214183103428062817828854633267450882199399558779946120542694770572680564809515746821603860165984133555131341534132380851398454679676277978408922216091988586723126458800548457799502650225959562849344132545706926811327235537825354829112946975299 + 5 := by
    decide
  have hpop_lo :
      8604356552416197924875420208297376900438829725551336301406316963823965426282680229845849703528969897298014509757542442126467577062541642820860697217370746928600998091036903595713831293046058543250902840149972413948640254069064602468060097761926016818032822048596455681170650972559920214096731008261388848 ≤
        sumPopcountSyracuse (oddSteps p n) x := by
    have h2 :
        2 * 8604356552416197924875420208297376900438829725551336301406316963823965426282680229845849703528969897298014509757542442126467577062541642820860697217370746928600998091036903595713831293046058543250902840149972413948640254069064602468060097761926016818032822048596455681170650972559920214096731008261388848 ≤
          2 * sumPopcountSyracuse (oddSteps p n) x := by
      rw [hpop_eq]
      exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 9 hA_c) 5) hpop
    omega
  have h26_runs :
      6162414764360 * 1118494650221743354185969146723621877452258428786680948162707688361375732673276023476250003659990405948878515234524021210718214356016312749754841250850481306365780314192292001934302552172913948188103776495304092722584180229840413082606268282327356721713878164602964648298767038374071653935129263320039205 <
        6162414764360 * sumOnesRuns (oddSteps p n) x := by
    have hnum :
        6162414764360 * 1118494650221743354185969146723621877452258428786680948162707688361375732673276023476250003659990405948878515234524021210718214356016312749754841250850481306365780314192292001934302552172913948188103776495304092722584180229840413082606268282327356721713878164602964648298767038374071653935129263320039205 <
          3604781551041 * 1912079233870266205527871157399417088986406605678074733645848214183103428062817828854633267450882199399558779946120542694770572680564809515746821603860165984133555131341534132380851398454679676277978408922216091988586723126458800548457799502650225959562849344132545706926811327235537825354829112946975299 + 1 := by
      decide
    have hm := Nat.add_le_add_right (Nat.mul_le_mul_left 3604781551041 hA_c) 1
    exact Nat.lt_of_lt_of_le hnum (Nat.le_trans hm hruns)
  have hruns_lo :
      1118494650221743354185969146723621877452258428786680948162707688361375732673276023476250003659990405948878515234524021210718214356016312749754841250850481306365780314192292001934302552172913948188103776495304092722584180229840413082606268282327356721713878164602964648298767038374071653935129263320039206 ≤
        sumOnesRuns (oddSteps p n) x :=
    Nat.lt_of_mul_lt_mul_left h26_runs
  have hcar_eq :
      2 * 10516435786286464130403291365696793989425236331229411035052165178007068854345498058700482970979852096697573289703662984821238149743106452336607518821230912912734553222378437728094682691500738219528881249072188505937226977195523403016517897264576242777595671392729001388097462299795458039451560121208364147 =
        11 * 1912079233870266205527871157399417088986406605678074733645848214183103428062817828854633267450882199399558779946120542694770572680564809515746821603860165984133555131341534132380851398454679676277978408922216091988586723126458800548457799502650225959562849344132545706926811327235537825354829112946975299 + 5 := by
    decide
  have hcar_lo :
      10516435786286464130403291365696793989425236331229411035052165178007068854345498058700482970979852096697573289703662984821238149743106452336607518821230912912734553222378437728094682691500738219528881249072188505937226977195523403016517897264576242777595671392729001388097462299795458039451560121208364147 ≤
        sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x := by
    have h2 :
        2 * 10516435786286464130403291365696793989425236331229411035052165178007068854345498058700482970979852096697573289703662984821238149743106452336607518821230912912734553222378437728094682691500738219528881249072188505937226977195523403016517897264576242777595671392729001388097462299795458039451560121208364147 ≤
          2 * (sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x) := by
      rw [hcar_eq]
      exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 11 hA_c) 5) hcar
    omega
  exact ⟨x, hxodd, hx33, hsy_eq, hpop_lo, hruns_lo, hcar_lo⟩

/-- Master Phase 28 Unconditional Cycle Obstruction Synthesis:
    upgrades `master_phase27_cycle_obstructions` across Phases 1–28:
    1. Every iterate obeys **`33,554,433 ≤ T^j(n)`**, **`3 ∤ T^j(n)`**, and exact
       `{2, 3, 6^⊥}` drift splitting;
    2. Global period **`36,890 ≤ p`** (`14,271 ≤ oddSteps ∧ 22,619 ≤ evenSteps`),
       `c[26]` slope **`9,767,196,315,401 * oddSteps p n + 1 ≤ 6,162,414,764,360 * evenSteps p n`**,
       Hamming weight **`10 ≤ popcount`**, and **`64,222` / `8,348` / `78,493`**
       half-integer `9/2` popcount / `c[26]` runs / `11/2` carry cycle floors;
    3. Doubled Phase 26–28 circuit bounds **`m ≤ 2,075`** (`40,328`), **`m ≤ 610`** (`122,703`),
       **`m ≤ 366`** (`205,078`), **`m ≤ 122`** (`492,531`), and **`m ≤ 18`** Centillion (`4.942e303`);
    4. Universal `m`-circuit trough `v_2` locking (`AllTroughsExactVal2 cs n`). -/
theorem master_phase28_cycle_obstructions (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    (∀ j, 33554433 ≤ iterCollatz j n ∧ (iterCollatz j n) % 3 ≠ 0 ∧
      val2 (collatzDrift p (iterCollatz j n)) = val2 (iterCollatz j n) ∧
      val3 (collatzDrift p (iterCollatz j n)) = 0 ∧
      coprime6Part (collatzDrift p (iterCollatz j n)) =
        oddPart (collatzDrift p (iterCollatz j n))) ∧
    (14271 ≤ oddSteps p n ∧ 22619 ≤ evenSteps p n ∧ 36890 ≤ p ∧
      9767196315401 * oddSteps p n + 1 ≤ 6162414764360 * evenSteps p n) ∧
    (∃ k, (iterCollatz k n) % 2 = 1 ∧ 10 ≤ popcount (iterCollatz k n)) ∧
    (∃ x, x % 2 = 1 ∧ 33554433 ≤ x ∧
      iterSyracuse (oddSteps p n) x = x ∧
      64222 ≤ sumPopcountSyracuse (oddSteps p n) x ∧
      8348 ≤ sumOnesRuns (oddSteps p n) x ∧
      78493 ≤ sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x) ∧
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
  have h27 := master_phase27_cycle_obstructions n p hn hp hcyc hnontriv
  have hslope26 := cycle_c26_even_odd_slope n p hn hp hcyc
  have h78k := syracuse_cycle_runs_and_carries_78k_floor n p hn hp hcyc hnontriv
  exact ⟨h27.1, ⟨h27.2.1.1, h27.2.1.2.1, h27.2.1.2.2.1, hslope26⟩, h27.2.2.1, h78k,
    h27.2.2.2.2.1, h27.2.2.2.2.2.1, h27.2.2.2.2.2.2.1, h27.2.2.2.2.2.2.2.1,
    h27.2.2.2.2.2.2.2.2.1, h27.2.2.2.2.2.2.2.2.2⟩

end CollatzLean
