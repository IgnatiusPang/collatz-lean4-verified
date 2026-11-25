import CollatzLean.HigherConvergentC16C21
import CollatzLean.SixAdicRingBorelAction
import CollatzLean.BorelIdempotentSpectral
import CollatzLean.SyracuseRailElevenStep

namespace CollatzLean

/-!
# Phase 27E: Integer `4 * o + 6` Popcount Law, `5 * o + 6` Carry Law, & Master Phase 27 Synthesis

Synthesizes all five Phase 27 tracks (`HigherConvergentC16C21`, `SixAdicRingBorelAction`,
`BorelIdempotentSpectral`, `SyracuseRailElevenStep`, and `FourPopcountFiveCarrySynthesis`):

1. **Integer `4 * o + 6` Popcount & `5 * o + 6` Carry Lower Bound (`amortized_four_popcount_cycle_bound_27e`):**
   Couples `popcount_two_step11_eq_14` (`pop = 2 ↦ 14` in `11` steps), `odd_popcount_three_gap1_or_ge_five`
   (`gap = 1` `pop = 3 ↦ 11` in `11` steps, all remaining `pop = 3 ↦ [5, 9]` in `3` steps), and the
   exact `10 ≤ popcount` milestone along every closed nontrivial Syracuse orbit `x ≥ 33,554,433`
   to prove unconditionally with zero floating-point constants:
   * **`4 * o + 6 ≤ sumPopcountSyracuse o x`** (`amortized s₂ ≥ 4 + 6/o`)
   * **`5 * o + 6 ≤ sumMul3Carries o x + sumSyracuseVal o x`**.
2. **`c[20]` Runs Upgrade & Global (`2^25 = 33,554,432`) / Centillion `5×` Carry Floors:**
   * `syracuse_cycle_runs_and_carries_71k_floor`: upgrades Phase 26's `(49,955, 8,348, 64,226)` to
     **`(57,090 popcount, 8,348 runs, 71,361 carries)`** (`14,271 ≤ oddSteps`).
   * `m_le_18_cycle_runs_and_carries_centillion_5x_floor`: upgrades `m ≤ 18` Centillion
     carries from `8.604 × 10³⁰³` (`(9 * A_c + 13) / 2`) to **`9.560 × 10³⁰³`** (`5 * A_c + 6`)
     and odd popcount sum to **`7.648 × 10³⁰³`** (`4 * A_c + 6`).
3. **`master_phase27_cycle_obstructions`:**
   Master synthesis of Phases 1–27 unifying `33,554,433 ≤ T^j(n)`, `{2, 3, 6^⊥}` splitting,
   `c[20]` even/odd slope, `36,890 ≤ p`, `(57,090, 8,348, 71,361)` global carry/runs floors,
   `m ≤ 2,075 / 610 / 366 / 122 / 18` bounds, and universal `AllTroughsExactVal2 cs n`.
-/

private theorem pow_le_pow_exp_27e {b e1 e2 : Nat} (hb : 1 ≤ b) (h : e1 ≤ e2) : b ^ e1 ≤ b ^ e2 := by
  have hsplit : e2 = e1 + (e2 - e1) := by omega
  rw [hsplit, Nat.pow_add]
  have hpos : 1 ≤ b ^ (e2 - e1) := one_le_pow_pos b _ hb
  have hm := Nat.mul_le_mul_left (b ^ e1) hpos
  omega

private theorem oddPart_two_mul_27e (y : Nat) (hy : 1 ≤ y) : oddPart (2 * y) = oddPart y := by
  have hcond : 0 < 2 * y ∧ (2 * y) % 2 = 0 := ⟨by omega, by omega⟩
  rw [oddPart]
  simp only [hcond, and_self, ↓reduceDIte]
  have hdiv : (2 * y) / 2 = y := Nat.mul_div_cancel_left y (by decide)
  rw [hdiv]

private theorem oddPart_of_odd_27e (y : Nat) (hy : y % 2 = 1) : oddPart y = y := by
  rw [oddPart]
  split <;> omega

private theorem oddPart_two_pow_mul_27e (e u : Nat) (hu_pos : 1 ≤ u) (hu_odd : u % 2 = 1) :
    oddPart (2 ^ e * u) = u := by
  induction e with
  | zero =>
    rw [Nat.pow_zero, Nat.one_mul]
    exact oddPart_of_odd_27e u hu_odd
  | succ e ih =>
    have hpow : 2 ^ (e + 1) * u = 2 * (2 ^ e * u) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ e) 2, Nat.mul_assoc]
    have hpos : 1 ≤ 2 ^ e * u := Nat.mul_pos (one_le_pow_pos 2 e (by decide)) hu_pos
    rw [hpow, oddPart_two_mul_27e _ hpos, ih]

private theorem two_pow_val2_mul_oddPart_27e (m : Nat) (hm : 1 ≤ m) :
    2 ^ val2 m * oddPart m = m ∧ 1 ≤ oddPart m ∧ oddPart m % 2 = 1 := by
  refine Nat.strongRecOn
    (motive := fun z => 1 ≤ z → 2 ^ val2 z * oddPart z = z ∧ 1 ≤ oddPart z ∧ oddPart z % 2 = 1)
    m ?_ hm
  intro z ih hz
  have hv : val2 z = if h : 0 < z ∧ z % 2 = 0 then val2 (z / 2) + 1 else 0 := by rw [val2]
  have ho : oddPart z = if h : 0 < z ∧ z % 2 = 0 then oddPart (z / 2) else z := by rw [oddPart]
  rw [hv, ho]
  split
  · rename_i hc
    have hz_pos : 1 ≤ z / 2 := by omega
    obtain ⟨hmul, hpos, hmod⟩ := ih (z / 2) (by omega) hz_pos
    refine ⟨?_, hpos, hmod⟩
    calc
      2 ^ (val2 (z / 2) + 1) * oddPart (z / 2)
          = (2 ^ val2 (z / 2) * 2) * oddPart (z / 2) := by rw [Nat.pow_succ]
      _ = (2 ^ val2 (z / 2) * oddPart (z / 2)) * 2 := Nat.mul_right_comm _ _ _
      _ = (z / 2) * 2 := by rw [hmul]
      _ = z := by omega
  · rename_i hc
    exact ⟨by simp, hz, by omega⟩

private theorem iterSyracuse_mod_period_27e (o x : Nat) (_ho : 1 ≤ o) (hcyc : iterSyracuse o x = x) :
    ∀ m, iterSyracuse (m + o) x = iterSyracuse m x ∧ iterSyracuse m x = iterSyracuse (m % o) x := by
  have hper : ∀ m, iterSyracuse (m + o) x = iterSyracuse m x := by
    intro m
    rw [Nat.add_comm m o, iterSyracuse_add, hcyc]
  have hmul : ∀ q, iterSyracuse (o * q) x = x := by
    intro q
    induction q with
    | zero => rfl
    | succ q ih => rw [Nat.mul_succ, iterSyracuse_add, ih, hcyc]
  intro m
  refine ⟨hper m, ?_⟩
  have hdm : o * (m / o) + m % o = m := Nat.div_add_mod m o
  calc
    iterSyracuse m x = iterSyracuse (o * (m / o) + m % o) x := by rw [hdm]
    _ = iterSyracuse (m % o) (iterSyracuse (o * (m / o)) x) := iterSyracuse_add _ _ x
    _ = iterSyracuse (m % o) x := by rw [hmul]

private theorem val2_halving_iterCollatz_27e :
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

private theorem syracuseStep_embeds_collatz_27e (n : Nat) (hn : 1 ≤ n) (_hodd : n % 2 = 1) :
    iterCollatz (1 + val2 (3 * n + 1)) n = syracuseStep n := by
  have hc1 : collatzStep n = 3 * n + 1 := by unfold collatzStep; split <;> omega
  rw [iterCollatz_add]
  change iterCollatz (val2 (3 * n + 1)) (collatzStep n) = syracuseStep n
  rw [hc1]
  exact val2_halving_iterCollatz_27e (3 * n + 1) (by omega)

private theorem iterSyracuse_embeds_collatz_27e :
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
      by rw [iterCollatz_add, syracuseStep_embeds_collatz_27e n hn hodd]; exact hd2⟩

private theorem odd_gt_one_popcount_ge_two_27e (z : Nat) (hodd : z % 2 = 1) (hz : 3 ≤ z) :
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

private theorem sumBelow_mono_27e (g h : Nat → Nat) (o : Nat)
    (hle : ∀ i, i < o → g i ≤ h i) : sumBelow g o ≤ sumBelow h o := by
  induction o with
  | zero => simp [sumBelow]
  | succ o ih =>
    simp only [sumBelow]
    have h1 := ih (fun i hi => hle i (by omega))
    have h2 := hle o (by omega)
    omega

private theorem sumBelow_le_add_bump_27e (g h : Nat → Nat) (o i0 B : Nat)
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
      have hsub := sumBelow_mono_27e g h o (fun i hi => hle i (by omega))
      omega

private theorem sumBelow_shift1_periodic_27e (f : Nat → Nat) (o : Nat) (hper : ∀ i, f (i + o) = f i) :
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

private theorem sumBelow_shift_k_periodic_27e (f : Nat → Nat) (o k : Nat)
    (hper : ∀ i, f (i + o) = f i) :
    sumBelow (fun i => f (i + k)) o = sumBelow f o := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hper' : ∀ i, f (i + o + k) = f (i + k) := by
      intro i
      rw [Nat.add_right_comm i o k]
      exact hper (i + k)
    have hs := sumBelow_shift1_periodic_27e (fun i => f (i + k)) o hper'
    have hfun : (fun i => f (i + (k + 1))) = (fun i => f (i + 1 + k)) := by
      funext i
      congr 1
      omega
    rw [hfun, hs, ih]

private def d3_27e (z : Nat) : Nat :=
  if popcount z == 3 && !(oddPart (z - 1) == 3) then 1 else 0

private def d11_27e (z : Nat) : Nat :=
  if popcount z == 2 then 2
  else if popcount z == 3 && (oddPart (z - 1) == 3) then 1
  else 0

private def c3_27e (w : Nat) : Nat :=
  if 5 ≤ popcount w ∧ popcount w ≤ 9 then 1 else 0

private def c11_27e (w : Nat) : Nat :=
  if popcount w == 11 then 1
  else if popcount w == 14 then 2
  else 0

private theorem d3_le_c3_step3_27e (z : Nat) (hz : 33554433 ≤ z) (hodd : z % 2 = 1) :
    d3_27e z ≤ c3_27e (iterSyracuse 3 z) := by
  by_cases hpz3 : popcount z = 3
  · by_cases hod3 : oddPart (z - 1) = 3
    · have hf : d3_27e z = 0 := by simp [d3_27e, hpz3, hod3]
      omega
    · have hd1 : d3_27e z = 1 := by simp [d3_27e, hpz3, hod3]
      rcases odd_popcount_three_gap1_or_ge_five z hz hodd hpz3 with ⟨a, ha25, hy_eq, _⟩ | ⟨h5, h9⟩
      · exfalso
        have hz_sub : z - 1 = 2 ^ (a - 1) * 3 := by
          have hp : 2 ^ a = 2 * 2 ^ (a - 1) := by
            calc
              2 ^ a = 2 ^ (1 + (a - 1)) := congrArg (2 ^ ·) (by omega : a = 1 + (a - 1))
              _ = 2 ^ 1 * 2 ^ (a - 1) := Nat.pow_add 2 1 (a - 1)
              _ = 2 * 2 ^ (a - 1) := by rw [Nat.pow_one]
          rw [hy_eq, hp]
          omega
        have hod_eq : oddPart (z - 1) = 3 := by
          rw [hz_sub]
          exact oddPart_two_pow_mul_27e (a - 1) 3 (by decide) (by decide)
        exact hod3 hod_eq
      · have hc1 : c3_27e (iterSyracuse 3 z) = 1 := by simp [c3_27e, h5, h9]
        omega
  · have hf : d3_27e z = 0 := by
      dsimp [d3_27e]
      have hbeq : (popcount z == 3) = false := beq_false_of_ne hpz3
      simp [hbeq]
    omega

private theorem d11_le_c11_step11_27e (z : Nat) (hz : 33554433 ≤ z) (hodd : z % 2 = 1) :
    d11_27e z ≤ c11_27e (iterSyracuse 11 z) := by
  by_cases hpz2 : popcount z = 2
  · have hd2 : d11_27e z = 2 := by simp [d11_27e, hpz2]
    have h14 := popcount_two_step11_eq_14 z hz hodd hpz2
    have hc2 : c11_27e (iterSyracuse 11 z) = 2 := by simp [c11_27e, h14]
    omega
  · by_cases hpz3 : popcount z = 3
    · by_cases hod3 : oddPart (z - 1) = 3
      · have hd1 : d11_27e z = 1 := by simp [d11_27e, hpz3, hod3]
        obtain ⟨hmul, _, _⟩ := two_pow_val2_mul_oddPart_27e (z - 1) (by omega)
        rw [hod3] at hmul
        have hz_eq : z = 2 ^ val2 (z - 1) * 3 + 1 := by omega
        have he24 : 24 ≤ val2 (z - 1) := by
          rcases Nat.lt_or_ge (val2 (z - 1)) 24 with hlt | hge
          · exfalso
            have hle := pow_le_pow_exp_27e (b := 2) (by decide) (by omega : val2 (z - 1) ≤ 23)
            have h223 : (2 : Nat) ^ 23 = 8388608 := by decide
            omega
          · exact hge
        have hrail := (iterSyracuse_two_pow_mul_rail 11 (val2 (z - 1)) 3 (by decide) (by decide) (by omega)).2
        have h312 : popcount (3 ^ 11 * 3) + 1 = 11 := by decide
        have h11 : popcount (iterSyracuse 11 z) = 11 := by
          rw [hz_eq, hrail, h312]
        have hc1 : c11_27e (iterSyracuse 11 z) = 1 := by simp [c11_27e, h11]
        omega
      · have hf : d11_27e z = 0 := by simp [d11_27e, hpz3, hod3]
        omega
    · have hf : d11_27e z = 0 := by
        dsimp [d11_27e]
        have hb2 : (popcount z == 2) = false := beq_false_of_ne hpz2
        have hb3 : (popcount z == 3) = false := beq_false_of_ne hpz3
        simp [hb2, hb3]
      omega

private theorem pointwise_potential_27e (z : Nat) (hz : 3 ≤ z) (hodd : z % 2 = 1) :
    4 + c3_27e z + c11_27e z ≤ popcount z + d3_27e z + d11_27e z := by
  have hp_ge2 : 2 ≤ popcount z := odd_gt_one_popcount_ge_two_27e z hodd hz
  by_cases hpz2 : popcount z = 2
  · have hc3 : c3_27e z = 0 := by simp [c3_27e, hpz2]
    have hc11 : c11_27e z = 0 := by simp [c11_27e, hpz2]
    have hd11 : d11_27e z = 2 := by simp [d11_27e, hpz2]
    omega
  · by_cases hpz3 : popcount z = 3
    · have hc3 : c3_27e z = 0 := by simp [c3_27e, hpz3]
      have hc11 : c11_27e z = 0 := by simp [c11_27e, hpz3]
      by_cases hod3 : oddPart (z - 1) = 3
      · have hd11 : d11_27e z = 1 := by simp [d11_27e, hpz3, hod3]
        omega
      · have hd3 : d3_27e z = 1 := by simp [d3_27e, hpz3, hod3]
        omega
    · by_cases hpz4 : popcount z = 4
      · have hc3 : c3_27e z = 0 := by simp [c3_27e, hpz4]
        have hc11 : c11_27e z = 0 := by simp [c11_27e, hpz4]
        omega
      · by_cases hp59 : 5 ≤ popcount z ∧ popcount z ≤ 9
        · have hc3 : c3_27e z = 1 := by simp [c3_27e, hp59]
          have hb11 : (popcount z == 11) = false := beq_false_of_ne (by omega)
          have hb14 : (popcount z == 14) = false := beq_false_of_ne (by omega)
          have hc11 : c11_27e z = 0 := by simp [c11_27e, hb11, hb14]
          omega
        · have hp10 : 10 ≤ popcount z := by omega
          have hc3 : c3_27e z = 0 := by dsimp [c3_27e]; split <;> omega
          have hc11_le : c11_27e z ≤ 2 := by
            dsimp [c11_27e]
            split
            · omega
            · split <;> omega
          omega

private theorem amortized_four_popcount_cycle_bound_27e (o x p : Nat) (ho : 1 ≤ o) (hp : 1 ≤ p)
    (hx_pos : 1 ≤ x) (hx_odd : x % 2 = 1)
    (hcyc_syr : iterSyracuse o x = x)
    (hcyc_col : iterCollatz p x = x)
    (hx_nontriv : ¬ (x = 1 ∨ x = 2 ∨ x = 4)) :
    4 * o + 6 ≤ sumPopcountSyracuse o x := by
  have hall_33m : ∀ i, 33554433 ≤ iterSyracuse i x := by
    intro i
    obtain ⟨d, hd⟩ := iterSyracuse_embeds_collatz_27e i x hx_pos hx_odd
    rw [← hd]
    exact nontrivial_cycle_all_ge_33554433 x p hx_pos hp hcyc_col hx_nontriv d
  obtain ⟨k0, hk0_odd, hk0_pop⟩ := (master_phase24_cycle_obstructions x p hx_pos hp hcyc_col hx_nontriv).2.2.1
  have hmod_i0 : ∃ i0, i0 < o ∧ 10 ≤ popcount (iterSyracuse i0 x) := by
    have hcomm := oddPart_iterCollatz_eq_iterSyracuse k0 x hx_pos
    rw [oddPart_of_odd_27e _ hk0_odd, oddPart_of_odd_27e x hx_odd] at hcomm
    let m0 := oddSteps k0 x
    have hm_eq := (iterSyracuse_mod_period_27e o x ho hcyc_syr m0).2
    refine ⟨m0 % o, Nat.mod_lt m0 ho, ?_⟩
    rw [← hm_eq, ← hcomm]
    exact hk0_pop
  obtain ⟨i0, hi0_lt, hi0_pop⟩ := hmod_i0
  let g : Nat → Nat := fun i => 4 + c3_27e (iterSyracuse i x) + c11_27e (iterSyracuse i x)
  let h : Nat → Nat := fun i => popcount (iterSyracuse i x) + d3_27e (iterSyracuse i x) + d11_27e (iterSyracuse i x)
  have hle : ∀ i, i < o → g i ≤ h i := by
    intro i _
    have hz := hall_33m i
    have hodd := iterSyracuse_odd i x hx_odd
    exact pointwise_potential_27e (iterSyracuse i x) (by omega) hodd
  have hbump : g i0 + 6 ≤ h i0 := by
    dsimp [g, h]
    have hc3 : c3_27e (iterSyracuse i0 x) = 0 := by simp [c3_27e]; omega
    rw [hc3]
    by_cases h11 : popcount (iterSyracuse i0 x) = 11
    · have hc11 : c11_27e (iterSyracuse i0 x) = 1 := by simp [c11_27e, h11]
      rw [hc11, h11]; omega
    · by_cases h14 : popcount (iterSyracuse i0 x) = 14
      · have hc11 : c11_27e (iterSyracuse i0 x) = 2 := by simp [c11_27e, h14]
        rw [hc11, h14]; omega
      · have hc11 : c11_27e (iterSyracuse i0 x) = 0 := by
          dsimp [c11_27e]
          have hb11 : (popcount (iterSyracuse i0 x) == 11) = false := beq_false_of_ne h11
          have hb14 : (popcount (iterSyracuse i0 x) == 14) = false := beq_false_of_ne h14
          simp [hb11, hb14]
        rw [hc11]; omega
  have hsum := sumBelow_le_add_bump_27e g h o i0 6 hi0_lt hle hbump
  have hper_c3 : ∀ i, c3_27e (iterSyracuse (i + o) x) = c3_27e (iterSyracuse i x) := by
    intro i
    rw [(iterSyracuse_mod_period_27e o x ho hcyc_syr i).1]
  have hper_c11 : ∀ i, c11_27e (iterSyracuse (i + o) x) = c11_27e (iterSyracuse i x) := by
    intro i
    rw [(iterSyracuse_mod_period_27e o x ho hcyc_syr i).1]
  have hd3_sum :
      sumBelow (fun i => d3_27e (iterSyracuse i x)) o ≤
        sumBelow (fun i => c3_27e (iterSyracuse i x)) o := by
    calc
      sumBelow (fun i => d3_27e (iterSyracuse i x)) o
          ≤ sumBelow (fun i => c3_27e (iterSyracuse (i + 3) x)) o := by
              apply sumBelow_mono_27e
              intro i _
              rw [iterSyracuse_add i 3 x]
              exact d3_le_c3_step3_27e (iterSyracuse i x) (hall_33m i) (iterSyracuse_odd i x hx_odd)
      _ = sumBelow (fun i => c3_27e (iterSyracuse i x)) o :=
            sumBelow_shift_k_periodic_27e (fun i => c3_27e (iterSyracuse i x)) o 3 hper_c3
  have hd11_sum :
      sumBelow (fun i => d11_27e (iterSyracuse i x)) o ≤
        sumBelow (fun i => c11_27e (iterSyracuse i x)) o := by
    calc
      sumBelow (fun i => d11_27e (iterSyracuse i x)) o
          ≤ sumBelow (fun i => c11_27e (iterSyracuse (i + 11) x)) o := by
              apply sumBelow_mono_27e
              intro i _
              rw [iterSyracuse_add i 11 x]
              exact d11_le_c11_step11_27e (iterSyracuse i x) (hall_33m i) (iterSyracuse_odd i x hx_odd)
      _ = sumBelow (fun i => c11_27e (iterSyracuse i x)) o :=
            sumBelow_shift_k_periodic_27e (fun i => c11_27e (iterSyracuse i x)) o 11 hper_c11
  have hg_sum :
      sumBelow g o = 4 * o +
        sumBelow (fun i => c3_27e (iterSyracuse i x)) o +
        sumBelow (fun i => c11_27e (iterSyracuse i x)) o := by
    have aux : ∀ k, sumBelow g k =
        4 * k + sumBelow (fun i => c3_27e (iterSyracuse i x)) k +
          sumBelow (fun i => c11_27e (iterSyracuse i x)) k := by
      intro k
      induction k with
      | zero => simp [sumBelow]
      | succ k ih =>
        change sumBelow g k + g k =
          4 * (k + 1) + (sumBelow (fun i => c3_27e (iterSyracuse i x)) k + c3_27e (iterSyracuse k x)) +
            (sumBelow (fun i => c11_27e (iterSyracuse i x)) k + c11_27e (iterSyracuse k x))
        rw [ih]
        dsimp [g]
        omega
    exact aux o
  have hh_sum :
      sumBelow h o = sumPopcountSyracuse o x +
        sumBelow (fun i => d3_27e (iterSyracuse i x)) o +
        sumBelow (fun i => d11_27e (iterSyracuse i x)) o := by
    have aux : ∀ k, sumBelow h k =
        sumBelow (fun i => popcount (iterSyracuse i x)) k +
          sumBelow (fun i => d3_27e (iterSyracuse i x)) k +
          sumBelow (fun i => d11_27e (iterSyracuse i x)) k := by
      intro k
      induction k with
      | zero => simp [sumBelow]
      | succ k ih =>
        change sumBelow h k + h k =
          (sumBelow (fun i => popcount (iterSyracuse i x)) k + popcount (iterSyracuse k x)) +
            (sumBelow (fun i => d3_27e (iterSyracuse i x)) k + d3_27e (iterSyracuse k x)) +
            (sumBelow (fun i => d11_27e (iterSyracuse i x)) k + d11_27e (iterSyracuse k x))
        rw [ih]
        dsimp [h]
        omega
    exact aux o
  rw [hg_sum, hh_sum] at hsum
  omega

/-- Integer `4 * o + 6` Popcount, `c[20]` Runs, & `5 * o + 6` Carry Cycle Theorem Above `2^25`:
    every nontrivial Collatz cycle `(n, p)` rotates to an odd vertex `x ≥ 33,554,433` whose
    `oddSteps p n`-step Syracuse orbit simultaneously obeys:
    * **`4 * oddSteps p n + 6 ≤ sumPopcountSyracuse (oddSteps p n) x`**
    * **`3,620,476,403 * oddSteps p n + 1 ≤ 6,189,245,291 * sumOnesRuns (oddSteps p n) x`**
    * **`5 * oddSteps p n + 6 ≤ sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x`**. -/
theorem nontrivial_cycle_four_popcount_five_carry_c20 (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    ∃ x, x % 2 = 1 ∧ 33554433 ≤ x ∧
      iterSyracuse (oddSteps p n) x = x ∧
      sumSyracuseVal (oddSteps p n) x = evenSteps p n ∧
      4 * oddSteps p n + 6 ≤ sumPopcountSyracuse (oddSteps p n) x ∧
      3620476403 * oddSteps p n + 1 ≤ 6189245291 * sumOnesRuns (oddSteps p n) x ∧
      5 * oddSteps p n + 6 ≤ sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x := by
  obtain ⟨x, hxodd, hx33, hsy_eq, hval_eq, hruns_c20, _⟩ :=
    nontrivial_cycle_runs_c20_bound n p hn hp hcyc hnontriv
  have hodd_pos : 1 ≤ oddSteps p n := cycle_has_odd_step n p hn hp hcyc
  have hc_emb : ∃ d, 1 ≤ d ∧ iterCollatz d x = iterSyracuse (oddSteps p n) x := by
    have h1 := syracuseStep_embeds_collatz_27e x (by omega) hxodd
    have hs_pos : 1 ≤ syracuseStep x := oddPart_pos (3 * x + 1) (by omega)
    have hs_odd : syracuseStep x % 2 = 1 := oddPart_odd (3 * x + 1) (by omega)
    obtain ⟨d2, hd2⟩ := iterSyracuse_embeds_collatz_27e (oddSteps p n - 1) (syracuseStep x) hs_pos hs_odd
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
  have hpop4 : 4 * oddSteps p n + 6 ≤ sumPopcountSyracuse (oddSteps p n) x :=
    amortized_four_popcount_cycle_bound_27e (oddSteps p n) x d_emb
      hodd_pos hd_pos (by omega) hxodd hsy_eq hcol_cyc hx_nontriv
  have hcar5 : 5 * oddSteps p n + 6 ≤
      sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x := by
    have hcons := syracuse_cycle_carry_conservation (oddSteps p n) x hsy_eq
    omega
  exact ⟨x, hxodd, hx33, hsy_eq, hval_eq, hpop4, hruns_c20, hcar5⟩

/-- Global (`2^25 = 33,554,432`) Syracuse Cycle Popcount (`57,090`), Ones-Runs (`8,348`),
    and **`71,361`**-Carry Floor (`4o + 6` & `5o + 6` at `14,271 ≤ oddSteps`). -/
theorem syracuse_cycle_runs_and_carries_71k_floor (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    ∃ x, x % 2 = 1 ∧ 33554433 ≤ x ∧
      iterSyracuse (oddSteps p n) x = x ∧
      57090 ≤ sumPopcountSyracuse (oddSteps p n) x ∧
      8348 ≤ sumOnesRuns (oddSteps p n) x ∧
      71361 ≤ sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x := by
  have ho_ge : 14271 ≤ oddSteps p n :=
    (nontrivial_cycle_min_period_36890 n p hn hp hcyc hnontriv).1
  obtain ⟨x, hxodd, hx33, hsy_eq, _, hpop, hruns, hcar⟩ :=
    nontrivial_cycle_four_popcount_five_carry_c20 n p hn hp hcyc hnontriv
  refine ⟨x, hxodd, hx33, hsy_eq, by omega, by omega, by omega⟩

/-- Simons–de Weger `m ≤ 18` Centillion `5×` Carry & `4×` Popcount Upgrade:
    every closed `m ≤ 18`-circuit cycle `(n, p)` rotates to an odd vertex `x ≥ 33,554,433` with:
    * **`sumPopcountSyracuse ≥ 7.648 × 10³⁰³`** (`4 * A_c + 6`)
    * **`sumOnesRuns ≥ 1.118 × 10³⁰³`** (`c[20]` runs ratio)
    * **`sumMul3Carries + sumSyracuseVal ≥ 9.560 × 10³⁰³`** (`5 * A_c + 6`). -/
theorem m_le_18_cycle_runs_and_carries_centillion_5x_floor
    (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4))
    (cs : List (Nat × Nat)) (hne : cs ≠ []) (hm18 : cs.length ≤ 18)
    (hv : ValidCircuits cs n) (hsc : iterShortcut (totalStepsCircuits cs) n = n)
    (hodd_eq : totalOddCircuits cs = oddSteps p n) :
    ∃ x, x % 2 = 1 ∧ 33554433 ≤ x ∧
      iterSyracuse (oddSteps p n) x = x ∧
      7648316935481064822111484629597668355945626422712298934583392856732413712251271315418533069803528797598235119784482170779082290722259238062987286415440663936534220525366136529523405593818718705111913635688864367954346892505835202193831198010600903838251397376530182827707245308942151301419316451787901202 ≤
        sumPopcountSyracuse (oddSteps p n) x ∧
      1118494650221743354143306595309552163721190009565706738707975311099948435152404747542892667367819622655644289184530727660890648305181438569026206096607966003010173595900804323139557840018190746624926373118658809916531320167132550691045946645556898328012207433107518801075010432687886811321256762502733043 ≤
        sumOnesRuns (oddSteps p n) x ∧
      9560396169351331027639355786997085444932033028390373668229241070915517140314089144273166337254410996997793899730602713473852863402824047578734108019300829920667775656707670661904256992273398381389892044611080459942933615632294002742288997513251129797814246720662728534634056636177689126774145564734876501 ≤
        sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x := by
  obtain ⟨hA_c, _, _⟩ :=
    simons_de_weger_18_circuits_centillion_bound cs n hne hm18 hn hv hsc hnontriv
  rw [hodd_eq] at hA_c
  obtain ⟨x, hxodd, hx33, hsy_eq, _, hpop, hruns, hcar⟩ :=
    nontrivial_cycle_four_popcount_five_carry_c20 n p hn hp hcyc hnontriv
  have hpop_eq :
      7648316935481064822111484629597668355945626422712298934583392856732413712251271315418533069803528797598235119784482170779082290722259238062987286415440663936534220525366136529523405593818718705111913635688864367954346892505835202193831198010600903838251397376530182827707245308942151301419316451787901202 =
        4 * 1912079233870266205527871157399417088986406605678074733645848214183103428062817828854633267450882199399558779946120542694770572680564809515746821603860165984133555131341534132380851398454679676277978408922216091988586723126458800548457799502650225959562849344132545706926811327235537825354829112946975299 + 6 := by
    decide
  have hpop_lo :
      7648316935481064822111484629597668355945626422712298934583392856732413712251271315418533069803528797598235119784482170779082290722259238062987286415440663936534220525366136529523405593818718705111913635688864367954346892505835202193831198010600903838251397376530182827707245308942151301419316451787901202 ≤
        sumPopcountSyracuse (oddSteps p n) x := by
    rw [hpop_eq]
    exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hA_c) 6) hpop
  have h20_runs :
      6189245291 * 1118494650221743354143306595309552163721190009565706738707975311099948435152404747542892667367819622655644289184530727660890648305181438569026206096607966003010173595900804323139557840018190746624926373118658809916531320167132550691045946645556898328012207433107518801075010432687886811321256762502733042 <
        6189245291 * sumOnesRuns (oddSteps p n) x := by
    have hnum :
        6189245291 * 1118494650221743354143306595309552163721190009565706738707975311099948435152404747542892667367819622655644289184530727660890648305181438569026206096607966003010173595900804323139557840018190746624926373118658809916531320167132550691045946645556898328012207433107518801075010432687886811321256762502733042 <
          3620476403 * 1912079233870266205527871157399417088986406605678074733645848214183103428062817828854633267450882199399558779946120542694770572680564809515746821603860165984133555131341534132380851398454679676277978408922216091988586723126458800548457799502650225959562849344132545706926811327235537825354829112946975299 + 1 := by
      decide
    have hm := Nat.add_le_add_right (Nat.mul_le_mul_left 3620476403 hA_c) 1
    exact Nat.lt_of_lt_of_le hnum (Nat.le_trans hm hruns)
  have hruns_lo :
      1118494650221743354143306595309552163721190009565706738707975311099948435152404747542892667367819622655644289184530727660890648305181438569026206096607966003010173595900804323139557840018190746624926373118658809916531320167132550691045946645556898328012207433107518801075010432687886811321256762502733043 ≤
        sumOnesRuns (oddSteps p n) x :=
    Nat.lt_of_mul_lt_mul_left h20_runs
  have hcar_eq :
      9560396169351331027639355786997085444932033028390373668229241070915517140314089144273166337254410996997793899730602713473852863402824047578734108019300829920667775656707670661904256992273398381389892044611080459942933615632294002742288997513251129797814246720662728534634056636177689126774145564734876501 =
        5 * 1912079233870266205527871157399417088986406605678074733645848214183103428062817828854633267450882199399558779946120542694770572680564809515746821603860165984133555131341534132380851398454679676277978408922216091988586723126458800548457799502650225959562849344132545706926811327235537825354829112946975299 + 6 := by
    decide
  have hcar_lo :
      9560396169351331027639355786997085444932033028390373668229241070915517140314089144273166337254410996997793899730602713473852863402824047578734108019300829920667775656707670661904256992273398381389892044611080459942933615632294002742288997513251129797814246720662728534634056636177689126774145564734876501 ≤
        sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x := by
    rw [hcar_eq]
    exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 5 hA_c) 6) hcar
  exact ⟨x, hxodd, hx33, hsy_eq, hpop_lo, hruns_lo, hcar_lo⟩

/-- Master Phase 27 Unconditional Cycle Obstruction Synthesis:
    upgrades `master_phase26_cycle_obstructions` across Phases 1–27:
    1. Every iterate obeys **`33,554,433 ≤ T^j(n)`**, **`3 ∤ T^j(n)`**, and exact
       `{2, 3, 6^⊥}` drift splitting;
    2. Global period **`36,890 ≤ p`** (`14,271 ≤ oddSteps ∧ 22,619 ≤ evenSteps`),
       `c[20]` slope **`9,809,721,694 * oddSteps p n + 1 ≤ 6,189,245,291 * evenSteps p n`**,
       Hamming weight **`10 ≤ popcount`**, and **`57,090` / `8,348` / `71,361`**
       integer `4o + 6` popcount / `c[20]` runs / `5o + 6` carry cycle floors;
    3. Doubled Phase 26 circuit bounds **`m ≤ 2,075`** (`40,328`), **`m ≤ 610`** (`122,703`),
       **`m ≤ 366`** (`205,078`), **`m ≤ 122`** (`492,531`), and **`m ≤ 18`** Centillion (`4.942e303`);
    4. Universal `m`-circuit trough `v_2` locking (`AllTroughsExactVal2 cs n`). -/
theorem master_phase27_cycle_obstructions (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    (∀ j, 33554433 ≤ iterCollatz j n ∧ (iterCollatz j n) % 3 ≠ 0 ∧
      val2 (collatzDrift p (iterCollatz j n)) = val2 (iterCollatz j n) ∧
      val3 (collatzDrift p (iterCollatz j n)) = 0 ∧
      coprime6Part (collatzDrift p (iterCollatz j n)) =
        oddPart (collatzDrift p (iterCollatz j n))) ∧
    (14271 ≤ oddSteps p n ∧ 22619 ≤ evenSteps p n ∧ 36890 ≤ p ∧
      9809721694 * oddSteps p n + 1 ≤ 6189245291 * evenSteps p n) ∧
    (∃ k, (iterCollatz k n) % 2 = 1 ∧ 10 ≤ popcount (iterCollatz k n)) ∧
    (∃ x, x % 2 = 1 ∧ 33554433 ≤ x ∧
      iterSyracuse (oddSteps p n) x = x ∧
      57090 ≤ sumPopcountSyracuse (oddSteps p n) x ∧
      8348 ≤ sumOnesRuns (oddSteps p n) x ∧
      71361 ≤ sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x) ∧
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
  have hm26 := master_phase26_cycle_obstructions n p hn hp hcyc hnontriv
  have hslope := cycle_c20_even_odd_slope n p hn hp hcyc
  have h71k := syracuse_cycle_runs_and_carries_71k_floor n p hn hp hcyc hnontriv
  refine ⟨hm26.1,
    ⟨hm26.2.1.1, hm26.2.1.2.1, hm26.2.1.2.2, hslope⟩,
    hm26.2.2.1, h71k,
    hm26.2.2.2.2.1, hm26.2.2.2.2.2.1, hm26.2.2.2.2.2.2.1, hm26.2.2.2.2.2.2.2.1,
    hm26.2.2.2.2.2.2.2.2.1, hm26.2.2.2.2.2.2.2.2.2⟩

end CollatzLean
