import CollatzLean.Convergent134M2442
import CollatzLean.SixAdicBorelGroup
import CollatzLean.ThirtyFiveSixthPopcountSynthesis

namespace CollatzLean

/-!
# Phase 33E: `2^27 = 134,217,728` & `p ≥ 40,328` Synthesis, **`806×`**-Tighter Upper Slope `(14936, 23673)`, `c[56]`, Doubled Tiers, & `> 91k / 9.1k / 106.6k / 81.8k` Floors

Unifies Phases 33A–33D with Phase 32E (`ThirtyFiveSixthPopcountSynthesis.lean`) via the
`100M+` (`2^27 = 134,217,728`) streaming verification, the unconditional global period floor
**`40,328 ≤ p`** (`15,601 ≤ oddSteps p n`), the **`806×`-tighter** upper halving-slope bound
**`14,936 * evenSteps p n + 1 ≤ 23,673 * oddSteps p n`** (`e / o < 1.5849625067`), and the
`320`-bit continued fraction **`c[56]`**:

1. **Two-Sided `(c[56], 23673/14936)` Pinch & Upper Slope (`nontrivial_cycle_134m_upper_even_odd_slope`):**
   compresses `evenSteps / oddSteps` for every nontrivial cycle to an interval of width `< 5.98 × 10⁻⁹`.
2. **Global **`2^27`** `(35/6)` Popcount, `c[56]` Runs, `(41/6)` Total Carries, & **`235169/44808`**
   Pure Internal `×3`-Carry Law (`nontrivial_cycle_134m_35_6_popcount_41_6_carry_c56`):**
   every nontrivial cycle `(n, p)` rotates to an odd vertex **`x ≥ 134,217,729`** obeying:
   * **`91,006 ≤ sumPopcountSyracuse (oddSteps p n) x`** (`> 91,000`!)
   * **`9,126 ≤ sumOnesRuns (oddSteps p n) x`** (**breaks `9,000` global runs!**)
   * **`106,607 ≤ sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x`**
   * **`81,880 ≤ sumMul3Carries (oddSteps p n) x`** (**breaks `80,000` global pure `×3` carries!**).
3. **Doubled `2^27` Circuit Tiers (`doubled_134m_circuit_tiers_carry_and_pure_mul3_floors`):**
   * `m ≤ 2,442`: **`276,897`** pop / **`27,767`** runs / **`324,365`** total / **`249,130`** pure `×3`
   * `m ≤ 1,466`: **`462,788`** pop / **`46,408`** runs / **`542,123`** total / **`416,380`** pure `×3`
   * `m ≤ 491`: **`1,111,466`** pop / **`111,457`** runs / **`1,302,003`** total / **`1,000,009`** pure `×3`!
4. **Centillion `m ≤ 18` (`m_le_18_cycle_c56_centillion_and_pure_mul3_floor`) & `master_phase33_cycle_obstructions`.**
-/

private theorem oddPart_of_odd_33e (y : Nat) (hy : y % 2 = 1) : oddPart y = y := by
  rw [oddPart]
  split <;> omega

private theorem iterSyracuse_mod_period_33e (o x : Nat) (_ho : 1 ≤ o) (hcyc : iterSyracuse o x = x) :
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

private theorem val2_halving_iterCollatz_33e :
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

private theorem syracuseStep_iterCollatz_33e (y : Nat) (hy : y % 2 = 1) :
    iterCollatz (1 + val2 (3 * y + 1)) y = syracuseStep y := by
  have hstep : collatzStep y = 3 * y + 1 := by unfold collatzStep; simp [hy]
  rw [iterCollatz_add]
  change iterCollatz (val2 (3 * y + 1)) (collatzStep y) = oddPart (3 * y + 1)
  rw [hstep]
  exact val2_halving_iterCollatz_33e (3 * y + 1) (by omega)

private theorem iterSyracuse_embeds_collatz_33e (i x : Nat) (_hx_pos : 1 ≤ x) (hx_odd : x % 2 = 1) :
    ∃ d, iterCollatz d x = iterSyracuse i x := by
  induction i with
  | zero => exact ⟨0, rfl⟩
  | succ i ih =>
    obtain ⟨d, hd⟩ := ih
    have hstep := syracuseStep_iterCollatz_33e (iterSyracuse i x) (iterSyracuse_odd i x hx_odd)
    refine ⟨d + (1 + val2 (3 * iterSyracuse i x + 1)), ?_⟩
    rw [iterCollatz_add, hd, hstep]
    exact (iterSyracuse_add i 1 x).symm

private theorem sumBelow_mono_33e (f g : Nat → Nat) (n : Nat) (h : ∀ i, i < n → f i ≤ g i) :
    sumBelow f n ≤ sumBelow g n := by
  induction n with
  | zero => simp [sumBelow]
  | succ n ih =>
    simp only [sumBelow]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h n (Nat.lt_succ_self n)
    omega

private theorem sumBelow_add_33e (f g : Nat → Nat) (n : Nat) :
    sumBelow (fun i => f i + g i) n = sumBelow f n + sumBelow g n := by
  induction n with
  | zero => simp [sumBelow]
  | succ n ih =>
    simp only [sumBelow]
    rw [ih]
    omega

private theorem sumBelow_const_33e (c n : Nat) :
    sumBelow (fun _ => c) n = c * n := by
  induction n with
  | zero => simp [sumBelow]
  | succ n ih =>
    simp only [sumBelow]
    rw [ih, Nat.mul_succ, Nat.add_comm]

private theorem sumBelow_le_add_bump_33e (f g : Nat → Nat) (n i0 B : Nat)
    (hi0 : i0 < n) (hle : ∀ i, i < n → f i ≤ g i) (hbump : f i0 + B ≤ g i0) :
    sumBelow f n + B ≤ sumBelow g n := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumBelow]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi0) with heq | hlt
    · subst heq
      have h1 := sumBelow_mono_33e f g _ (fun i hi => hle i (Nat.lt_succ_of_lt hi))
      omega
    · have h1 := ih hlt (fun i hi => hle i (Nat.lt_succ_of_lt hi))
      have h2 := hle n (Nat.lt_succ_self n)
      omega

private theorem sumBelow_shift1_periodic_33e (f : Nat → Nat) (o : Nat) (hper : f o = f 0) :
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

private theorem sumBelow_shift_k_periodic_33e (f : Nat → Nat) (o k : Nat)
    (hper : ∀ i, f (i + o) = f i) :
    sumBelow (fun i => f (i + k)) o = sumBelow f o := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hper' : f (o + k) = f (0 + k) := by
      rw [Nat.add_comm o k, Nat.zero_add]
      exact hper k
    have hs := sumBelow_shift1_periodic_33e (fun i => f (i + k)) o hper'
    have hfun : (fun i => f (i + (k + 1))) = (fun i => f (i + 1 + k)) := by
      funext i
      congr 1
      omega
    rw [hfun, hs, ih]

private theorem sumSyracuseCredits35_6_eq_nine_lags_33e (z : Nat) :
    sumSyracuseCredits35_6 z =
      creditLag35_6 1 (popcount (iterSyracuse 1 z)) +
      creditLag35_6 3 (popcount (iterSyracuse 3 z)) +
      creditLag35_6 5 (popcount (iterSyracuse 5 z)) +
      creditLag35_6 6 (popcount (iterSyracuse 6 z)) +
      creditLag35_6 7 (popcount (iterSyracuse 7 z)) +
      creditLag35_6 8 (popcount (iterSyracuse 8 z)) +
      creditLag35_6 9 (popcount (iterSyracuse 9 z)) +
      creditLag35_6 10 (popcount (iterSyracuse 10 z)) +
      creditLag35_6 11 (popcount (iterSyracuse 11 z)) := by
  have h2 : creditLag35_6 2 (popcount (iterSyracuse 2 z)) = 0 := rfl
  have h4 : creditLag35_6 4 (popcount (iterSyracuse 4 z)) = 0 := rfl
  change (((((((((((0 + 0) + creditLag35_6 1 (popcount (iterSyracuse 1 z))) +
      creditLag35_6 2 (popcount (iterSyracuse 2 z))) +
      creditLag35_6 3 (popcount (iterSyracuse 3 z))) +
      creditLag35_6 4 (popcount (iterSyracuse 4 z))) +
      creditLag35_6 5 (popcount (iterSyracuse 5 z))) +
      creditLag35_6 6 (popcount (iterSyracuse 6 z))) +
      creditLag35_6 7 (popcount (iterSyracuse 7 z))) +
      creditLag35_6 8 (popcount (iterSyracuse 8 z))) +
      creditLag35_6 9 (popcount (iterSyracuse 9 z))) +
      creditLag35_6 10 (popcount (iterSyracuse 10 z))) +
      creditLag35_6 11 (popcount (iterSyracuse 11 z)) = _
  rw [h2, h4]
  omega

private theorem odd_ge3_popcount_ge2_33e (z : Nat) (hodd : z % 2 = 1) (hz : 3 ≤ z) :
    2 ≤ popcount z := by
  have hne : z / 2 ≠ 0 := by omega
  have hp_nz : popcount (z / 2) ≠ 0 := by
    intro hp
    have := (popcount_eq_zero_iff (z / 2)).mp hp
    exact hne this
  rw [popcount_step z (by omega), hodd]
  omega

private theorem issuedCredit35_6_eq_of_ge16_33e (p : Nat) (hp : 16 ≤ p) :
    issuedCredit35_6 p = 35 := by
  have hif : (if 16 ≤ p then 16 else p) = 16 := by split <;> omega
  have heq : issuedCredit35_6 p = issuedCredit35_6 16 := by
    unfold issuedCredit35_6 creditLag35_6
    rw [hif]
    rfl
  have h16 : issuedCredit35_6 16 = 35 := by decide
  omega

private theorem issuedCredit35_6_le_surplus_33e (p : Nat) (hp2 : 2 ≤ p) :
    35 + issuedCredit35_6 p ≤ 6 * p + (35 - 6 * p) := by
  rcases Nat.lt_or_ge p 16 with hlt16 | hge16
  · rcases (show p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨
        p = 9 ∨ p = 10 ∨ p = 11 ∨ p = 12 ∨ p = 13 ∨ p = 14 ∨ p = 15 by omega) with
      h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    · subst h
      decide
  · have h35 := issuedCredit35_6_eq_of_ge16_33e p hge16
    omega

private theorem bonus_at_ten_35_6_33e (z : Nat) (hp10 : 10 ≤ popcount z) :
    35 + issuedCredit35_6 (popcount z) + 1 ≤ 6 * popcount z + sumSyracuseCredits35_6 z := by
  have hsurp : 35 + issuedCredit35_6 (popcount z) + 1 ≤ 6 * popcount z := by
    rcases Nat.lt_or_ge (popcount z) 16 with hlt16 | hge16
    · rcases (show popcount z = 10 ∨ popcount z = 11 ∨ popcount z = 12 ∨
          popcount z = 13 ∨ popcount z = 14 ∨ popcount z = 15 by omega) with
        hp | hp | hp | hp | hp | hp <;>
      · rw [hp]
        decide
    · have h35 := issuedCredit35_6_eq_of_ge16_33e (popcount z) hge16
      omega
  omega

private theorem pointwise_thirty_five_sixth_33e (z : Nat) (hz : 67108865 ≤ z) (hodd : z % 2 = 1) :
    35 + issuedCredit35_6 (popcount z) ≤ 6 * popcount z + sumSyracuseCredits35_6 z := by
  have hcov := odd_ge_67m_syracuse_35_6_credit_cover z hodd hz
  have hsurp := issuedCredit35_6_le_surplus_33e (popcount z)
    (odd_ge3_popcount_ge2_33e z hodd (by omega))
  omega

private theorem amortized_thirty_five_sixth_popcount_33e (o x p : Nat) (ho : 1 ≤ o) (hp : 1 ≤ p)
    (hx_pos : 1 ≤ x) (hx_odd : x % 2 = 1)
    (hcyc_syr : iterSyracuse o x = x)
    (hcyc_col : iterCollatz p x = x)
    (hx_nontriv : ¬ (x = 1 ∨ x = 2 ∨ x = 4)) :
    35 * o + 1 ≤ 6 * sumPopcountSyracuse o x := by
  have hall_67m : ∀ i, 67108865 ≤ iterSyracuse i x := by
    intro i
    obtain ⟨d, hd⟩ := iterSyracuse_embeds_collatz_33e i x hx_pos hx_odd
    rw [← hd]
    exact nontrivial_cycle_all_ge_67108865 x p hx_pos hp hcyc_col hx_nontriv d
  obtain ⟨k0, hk0_odd, hk0_pop⟩ :=
    (master_phase31_cycle_obstructions x p hx_pos hp hcyc_col hx_nontriv).2.2.1
  have hmod_i0 : ∃ i0, i0 < o ∧ 10 ≤ popcount (iterSyracuse i0 x) := by
    have hcomm := oddPart_iterCollatz_eq_iterSyracuse k0 x hx_pos
    rw [oddPart_of_odd_33e _ hk0_odd, oddPart_of_odd_33e x hx_odd] at hcomm
    let m0 := oddSteps k0 x
    have hm_eq := (iterSyracuse_mod_period_33e o x ho hcyc_syr m0).2
    refine ⟨m0 % o, Nat.mod_lt m0 ho, ?_⟩
    rw [← hm_eq, ← hcomm]
    exact hk0_pop
  obtain ⟨i0, hi0_lt, hi0_pop⟩ := hmod_i0
  let g : Nat → Nat := fun i => 35 + issuedCredit35_6 (popcount (iterSyracuse i x))
  let h : Nat → Nat := fun i => 6 * popcount (iterSyracuse i x) + sumSyracuseCredits35_6 (iterSyracuse i x)
  have hle : ∀ i, i < o → g i ≤ h i := fun i _ =>
    pointwise_thirty_five_sixth_33e (iterSyracuse i x) (hall_67m i) (iterSyracuse_odd i x hx_odd)
  have hbump : g i0 + 1 ≤ h i0 := bonus_at_ten_35_6_33e (iterSyracuse i0 x) hi0_pop
  have hsum := sumBelow_le_add_bump_33e g h o i0 1 hi0_lt hle hbump
  have hshift_k : ∀ k,
      sumBelow (fun i => creditLag35_6 k (popcount (iterSyracuse k (iterSyracuse i x)))) o =
        sumBelow (fun i => creditLag35_6 k (popcount (iterSyracuse i x))) o := by
    intro k
    have hfun :
        (fun i => creditLag35_6 k (popcount (iterSyracuse k (iterSyracuse i x)))) =
          (fun i => creditLag35_6 k (popcount (iterSyracuse (i + k) x))) := by
      funext i
      rw [iterSyracuse_add i k x]
    rw [hfun]
    apply sumBelow_shift_k_periodic_33e (fun i => creditLag35_6 k (popcount (iterSyracuse i x))) o k
    intro i
    rw [(iterSyracuse_mod_period_33e o x ho hcyc_syr i).1]
  have hcred_eq :
      sumBelow (fun i => sumSyracuseCredits35_6 (iterSyracuse i x)) o =
        sumBelow (fun i => issuedCredit35_6 (popcount (iterSyracuse i x))) o := by
    have h1 :
        sumBelow (fun i => sumSyracuseCredits35_6 (iterSyracuse i x)) o =
          sumBelow (fun i => creditLag35_6 1 (popcount (iterSyracuse 1 (iterSyracuse i x)))) o +
          sumBelow (fun i => creditLag35_6 3 (popcount (iterSyracuse 3 (iterSyracuse i x)))) o +
          sumBelow (fun i => creditLag35_6 5 (popcount (iterSyracuse 5 (iterSyracuse i x)))) o +
          sumBelow (fun i => creditLag35_6 6 (popcount (iterSyracuse 6 (iterSyracuse i x)))) o +
          sumBelow (fun i => creditLag35_6 7 (popcount (iterSyracuse 7 (iterSyracuse i x)))) o +
          sumBelow (fun i => creditLag35_6 8 (popcount (iterSyracuse 8 (iterSyracuse i x)))) o +
          sumBelow (fun i => creditLag35_6 9 (popcount (iterSyracuse 9 (iterSyracuse i x)))) o +
          sumBelow (fun i => creditLag35_6 10 (popcount (iterSyracuse 10 (iterSyracuse i x)))) o +
          sumBelow (fun i => creditLag35_6 11 (popcount (iterSyracuse 11 (iterSyracuse i x)))) o := by
      have hfn :
          (fun i => sumSyracuseCredits35_6 (iterSyracuse i x)) =
            (fun i =>
              creditLag35_6 1 (popcount (iterSyracuse 1 (iterSyracuse i x))) +
              creditLag35_6 3 (popcount (iterSyracuse 3 (iterSyracuse i x))) +
              creditLag35_6 5 (popcount (iterSyracuse 5 (iterSyracuse i x))) +
              creditLag35_6 6 (popcount (iterSyracuse 6 (iterSyracuse i x))) +
              creditLag35_6 7 (popcount (iterSyracuse 7 (iterSyracuse i x))) +
              creditLag35_6 8 (popcount (iterSyracuse 8 (iterSyracuse i x))) +
              creditLag35_6 9 (popcount (iterSyracuse 9 (iterSyracuse i x))) +
              creditLag35_6 10 (popcount (iterSyracuse 10 (iterSyracuse i x))) +
              creditLag35_6 11 (popcount (iterSyracuse 11 (iterSyracuse i x)))) := by
        funext i
        exact sumSyracuseCredits35_6_eq_nine_lags_33e (iterSyracuse i x)
      rw [hfn]
      simp only [sumBelow_add_33e]
    rw [h1, hshift_k 1, hshift_k 3, hshift_k 5, hshift_k 6, hshift_k 7, hshift_k 8, hshift_k 9,
        hshift_k 10, hshift_k 11]
    have hfn2 :
        (fun i => issuedCredit35_6 (popcount (iterSyracuse i x))) =
          (fun i =>
            creditLag35_6 1 (popcount (iterSyracuse i x)) +
            creditLag35_6 3 (popcount (iterSyracuse i x)) +
            creditLag35_6 5 (popcount (iterSyracuse i x)) +
            creditLag35_6 6 (popcount (iterSyracuse i x)) +
            creditLag35_6 7 (popcount (iterSyracuse i x)) +
            creditLag35_6 8 (popcount (iterSyracuse i x)) +
            creditLag35_6 9 (popcount (iterSyracuse i x)) +
            creditLag35_6 10 (popcount (iterSyracuse i x)) +
            creditLag35_6 11 (popcount (iterSyracuse i x))) := rfl
    rw [hfn2]
    simp only [sumBelow_add_33e]
  have hsix_pop :
      sumBelow (fun i => 6 * popcount (iterSyracuse i x)) o = 6 * sumPopcountSyracuse o x := by
    have aux : ∀ m,
        sumBelow (fun i => 6 * popcount (iterSyracuse i x)) m = 6 * sumPopcountSyracuse m x := by
      intro m
      induction m with
      | zero => simp [sumPopcountSyracuse, sumBelow]
      | succ k ihk =>
        change sumBelow (fun i => 6 * popcount (iterSyracuse i x)) k +
            6 * popcount (iterSyracuse k x) =
          6 * (sumPopcountSyracuse k x + popcount (iterSyracuse k x))
        rw [ihk, Nat.mul_add]
    exact aux o
  dsimp [g, h] at hsum
  simp only [sumBelow_add_33e, sumBelow_const_33e] at hsum
  rw [hsix_pop, hcred_eq] at hsum
  omega

set_option exponentiation.threshold 65536 in
/-- **`806×`-Tighter Global Upper Halving-Slope Bound at `2^27` (`(14936, 23673)`):**
    every nontrivial Collatz cycle `(n, p)` obeys
    **`14,936 * evenSteps p n + 1 ≤ 23,673 * oddSteps p n`** (`evenSteps / oddSteps < 1.5849625067`),
    pinching the cycle slope between `c[56]` and `23673 / 14936` inside an interval of width `< 5.98 × 10⁻⁹`! -/
theorem nontrivial_cycle_134m_upper_even_odd_slope (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    14936 * evenSteps p n + 1 ≤ 23673 * oddSteps p n := by
  have hge := nontrivial_cycle_all_ge_134217729 n p hn hp hcyc hnontriv
  have ⟨_, hsand⟩ := eliahou_cycle_sandwich 134217729 n p hn hp hcyc (fun j _ _ => hge j)
  have hconv : (3 * 134217729 + 1) ^ 14936 < 2 ^ 23673 * 134217729 ^ 14936 := by decide
  have ho : 1 ≤ oddSteps p n := cycle_has_odd_step n p hn hp hcyc
  rcases Nat.lt_or_ge (14936 * evenSteps p n) (23673 * oddSteps p n) with hlt | hbad
  · exact hlt
  · exfalso
    have hpow_sand : (2 ^ (14936 * evenSteps p n)) * 134217729 ^ (14936 * oddSteps p n) ≤
        (3 * 134217729 + 1) ^ (14936 * oddSteps p n) := by
      have hp14 := Nat.pow_le_pow_left hsand 14936
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul,
          Nat.mul_comm (evenSteps p n) 14936, Nat.mul_comm (oddSteps p n) 14936] at hp14
      exact hp14
    have hpow_conv : ((3 * 134217729 + 1) ^ 14936) ^ (oddSteps p n) <
        (2 ^ 23673 * 134217729 ^ 14936) ^ (oddSteps p n) :=
      Nat.pow_lt_pow_left hconv (by omega)
    rw [← Nat.pow_mul, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hpow_conv
    have hpow_2 : 2 ^ (23673 * oddSteps p n) ≤ 2 ^ (14936 * evenSteps p n) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) hbad
    have hpow_mid : 2 ^ (23673 * oddSteps p n) * 134217729 ^ (14936 * oddSteps p n) ≤
        2 ^ (14936 * evenSteps p n) * 134217729 ^ (14936 * oddSteps p n) :=
      Nat.mul_le_mul_right _ hpow_2
    exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_trans hpow_mid hpow_sand) hpow_conv)

/-- Rational **`(35/6)`** Popcount, **`c[56]`** Runs, **`(41/6)`** Total Carries, &
    **`(235169/44808)`** Pure `×3`-Carry Cycle Law Above `2^27`:
    every nontrivial cycle `(n, p)` rotates to an odd vertex `x ≥ 134,217,729` satisfying:
    1. **`35 * oddSteps p n + 1 ≤ 6 * sumPopcountSyracuse (oddSteps p n) x`**
    2. **`14,978,081,622,482,374,161,296,469,047 * oddSteps p n + 1 ≤ 25,605,199,656,417,336,413,383,685,835 * sumOnesRuns (oddSteps p n) x`**
    3. **`41 * oddSteps p n + 1 ≤ 6 * (sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x)`**
    4. **`235,169 * oddSteps p n + 7,471 ≤ 44,808 * sumMul3Carries (oddSteps p n) x`**. -/
theorem nontrivial_cycle_134m_35_6_popcount_41_6_carry_c56 (n p : Nat)
    (hn : 1 ≤ n) (hp : 1 ≤ p) (hcyc : iterCollatz p n = n)
    (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    ∃ x, x % 2 = 1 ∧ 134217729 ≤ x ∧
      iterSyracuse (oddSteps p n) x = x ∧
      sumSyracuseVal (oddSteps p n) x = evenSteps p n ∧
      35 * oddSteps p n + 1 ≤ 6 * sumPopcountSyracuse (oddSteps p n) x ∧
      14978081622482374161296469047 * oddSteps p n + 1 ≤
        25605199656417336413383685835 * sumOnesRuns (oddSteps p n) x ∧
      41 * oddSteps p n + 1 ≤
        6 * (sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x) ∧
      235169 * oddSteps p n + 7471 ≤ 44808 * sumMul3Carries (oddSteps p n) x := by
  obtain ⟨x, hxodd, hx134, hsy_eq, hval_eq, hruns_c56, _⟩ :=
    nontrivial_cycle_runs_c56_bound n p hn hp hcyc hnontriv
  have hodd_pos : 1 ≤ oddSteps p n := cycle_has_odd_step n p hn hp hcyc
  have hc_emb : ∃ d, 1 ≤ d ∧ iterCollatz d x = iterSyracuse (oddSteps p n) x := by
    have h1 := syracuseStep_iterCollatz_33e x hxodd
    have hs_pos : 1 ≤ syracuseStep x := oddPart_pos (3 * x + 1) (by omega)
    have hs_odd : syracuseStep x % 2 = 1 := oddPart_odd (3 * x + 1) (by omega)
    obtain ⟨d2, hd2⟩ :=
      iterSyracuse_embeds_collatz_33e (oddSteps p n - 1) (syracuseStep x) hs_pos hs_odd
    refine ⟨1 + val2 (3 * x + 1) + d2, by omega, ?_⟩
    rw [iterCollatz_add, h1, hd2]
    have hsp : oddSteps p n = 1 + (oddSteps p n - 1) := by omega
    calc
      iterSyracuse (oddSteps p n - 1) (syracuseStep x)
          = iterSyracuse (oddSteps p n - 1) (iterSyracuse 1 x) := rfl
      _ = iterSyracuse (1 + (oddSteps p n - 1)) x :=
            (iterSyracuse_add 1 (oddSteps p n - 1) x).symm
      _ = iterSyracuse (oddSteps p n) x := congrArg (fun k => iterSyracuse k x) hsp.symm
  obtain ⟨d_emb, hd_pos, hcol_emb⟩ := hc_emb
  have hcol_cyc : iterCollatz d_emb x = x := by rw [hcol_emb, hsy_eq]
  have hx_nontriv : ¬ (x = 1 ∨ x = 2 ∨ x = 4) := by omega
  have hpop35 := amortized_thirty_five_sixth_popcount_33e (oddSteps p n) x d_emb
    hodd_pos hd_pos (by omega) hxodd hsy_eq hcol_cyc hx_nontriv
  have hcons := syracuse_cycle_carry_conservation (oddSteps p n) x hsy_eq
  have hcar41 :
      41 * oddSteps p n + 1 ≤
        6 * (sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x) := by
    omega
  have hupper := nontrivial_cycle_134m_upper_even_odd_slope n p hn hp hcyc hnontriv
  have hmul3 : 235169 * oddSteps p n + 7471 ≤ 44808 * sumMul3Carries (oddSteps p n) x := by
    omega
  exact ⟨x, hxodd, hx134, hsy_eq, hval_eq, hpop35, hruns_c56, hcar41, hmul3⟩

/-- Global Unconditional `2^27` Carry Floors (`15,601 ≤ oddSteps p n`):
    every nontrivial Collatz cycle in `ℕ` requires at least **`91,006`** Syracuse odd-step bits,
    **`9,126`** maximal `1`-bit runs (**breaks `9,000`!**), **`106,607`** combined carries plus
    halvings, and **`81,880`** pure internal `×3` multiplication carries alone (**breaks `80,000`!**). -/
theorem syracuse_cycle_134m_global_carry_and_pure_mul3_floors (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    ∃ x, x % 2 = 1 ∧ 134217729 ≤ x ∧
      iterSyracuse (oddSteps p n) x = x ∧
      91006 ≤ sumPopcountSyracuse (oddSteps p n) x ∧
      9126 ≤ sumOnesRuns (oddSteps p n) x ∧
      106607 ≤ sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x ∧
      81880 ≤ sumMul3Carries (oddSteps p n) x := by
  have ho_ge : 15601 ≤ oddSteps p n :=
    (nontrivial_cycle_min_period_40328 n p hn hp hcyc hnontriv).1
  obtain ⟨x, hxodd, hx134, hsy_eq, _, hpop, hruns, hcar, hmul3⟩ :=
    nontrivial_cycle_134m_35_6_popcount_41_6_carry_c56 n p hn hp hcyc hnontriv
  have hruns_num :
      25605199656417336413383685835 * 9125 <
        14978081622482374161296469047 * 15601 + 1 := by
    decide
  have hruns_lo : 9126 ≤ sumOnesRuns (oddSteps p n) x := by
    have hm := Nat.add_le_add_right (Nat.mul_le_mul_left 14978081622482374161296469047 ho_ge) 1
    have hlt := Nat.lt_of_lt_of_le hruns_num (Nat.le_trans hm hruns)
    exact Nat.lt_of_mul_lt_mul_left hlt
  exact ⟨x, hxodd, hx134, hsy_eq, by omega, hruns_lo, by omega, by omega⟩

/-- Doubled `2^27` Simons–de Weger Circuit Tiers (`2,442 / 1,466 / 491`) `(35/6)`, `(41/6)` & Pure `×3` Floors:
    * `m ≤ 2,442`: **`276,897`** pop / **`27,767`** runs / **`324,365`** total / **`249,130`** pure `×3`
    * `m ≤ 1,466`: **`462,788`** pop / **`46,408`** runs / **`542,123`** total / **`416,380`** pure `×3`
    * `m ≤ 491`: **`1,111,466`** pop / **`111,457`** runs / **`1,302,003`** total / **`1,000,009`** pure `×3`! -/
theorem doubled_134m_circuit_tiers_carry_and_pure_mul3_floors
    (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4))
    (cs : List (Nat × Nat)) (hne : cs ≠ [])
    (hv : ValidCircuits cs n) (hsc : iterShortcut (totalStepsCircuits cs) n = n)
    (hodd_eq : totalOddCircuits cs = oddSteps p n) :
    (cs.length ≤ 2442 → ∃ x, x % 2 = 1 ∧ 134217729 ≤ x ∧ iterSyracuse (oddSteps p n) x = x ∧
      276897 ≤ sumPopcountSyracuse (oddSteps p n) x ∧
      27767 ≤ sumOnesRuns (oddSteps p n) x ∧
      324365 ≤ sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x ∧
      249130 ≤ sumMul3Carries (oddSteps p n) x) ∧
    (cs.length ≤ 1466 → ∃ x, x % 2 = 1 ∧ 134217729 ≤ x ∧ iterSyracuse (oddSteps p n) x = x ∧
      462788 ≤ sumPopcountSyracuse (oddSteps p n) x ∧
      46408 ≤ sumOnesRuns (oddSteps p n) x ∧
      542123 ≤ sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x ∧
      416380 ≤ sumMul3Carries (oddSteps p n) x) ∧
    (cs.length ≤ 491 → ∃ x, x % 2 = 1 ∧ 134217729 ≤ x ∧ iterSyracuse (oddSteps p n) x = x ∧
      1111466 ≤ sumPopcountSyracuse (oddSteps p n) x ∧
      111457 ≤ sumOnesRuns (oddSteps p n) x ∧
      1302003 ≤ sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x ∧
      1000009 ≤ sumMul3Carries (oddSteps p n) x) := by
  obtain ⟨x, hxodd, hx134, hsy_eq, _, hpop, hruns, hcar, hmul3⟩ :=
    nontrivial_cycle_134m_35_6_popcount_41_6_carry_c56 n p hn hp hcyc hnontriv
  refine ⟨?_, ?_, ?_⟩
  · intro hm
    have ho := (simons_de_weger_2442_circuits_122k_bound cs n hne hm hn hv hsc hnontriv).1
    rw [hodd_eq] at ho
    have hr_num :
        25605199656417336413383685835 * 27766 <
          14978081622482374161296469047 * 47468 + 1 := by decide
    have hm_r := Nat.add_le_add_right (Nat.mul_le_mul_left 14978081622482374161296469047 ho) 1
    have hruns_lo : 27767 ≤ sumOnesRuns (oddSteps p n) x :=
      Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le hr_num (Nat.le_trans hm_r hruns))
    exact ⟨x, hxodd, hx134, hsy_eq, by omega, hruns_lo, by omega, by omega⟩
  · intro hm
    have ho := (simons_de_weger_1466_circuits_205k_bound cs n hne hm hn hv hsc hnontriv).1
    rw [hodd_eq] at ho
    have hr_num :
        25605199656417336413383685835 * 46407 <
          14978081622482374161296469047 * 79335 + 1 := by decide
    have hm_r := Nat.add_le_add_right (Nat.mul_le_mul_left 14978081622482374161296469047 ho) 1
    have hruns_lo : 46408 ≤ sumOnesRuns (oddSteps p n) x :=
      Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le hr_num (Nat.le_trans hm_r hruns))
    exact ⟨x, hxodd, hx134, hsy_eq, by omega, hruns_lo, by omega, by omega⟩
  · intro hm
    have ho := (simons_de_weger_491_circuits_492k_bound cs n hne hm hn hv hsc hnontriv).1
    rw [hodd_eq] at ho
    have hr_num :
        25605199656417336413383685835 * 111456 <
          14978081622482374161296469047 * 190537 + 1 := by decide
    have hm_r := Nat.add_le_add_right (Nat.mul_le_mul_left 14978081622482374161296469047 ho) 1
    have hruns_lo : 111457 ≤ sumOnesRuns (oddSteps p n) x :=
      Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le hr_num (Nat.le_trans hm_r hruns))
    exact ⟨x, hxodd, hx134, hsy_eq, by omega, hruns_lo, by omega, by omega⟩

/-- Simons–de Weger `m ≤ 18` **`41/6`-Centillion (`1.306587 × 10³⁰⁴`)** Combined Carry,
    **`1.003530 × 10³⁰⁴`** Pure `×3` Carry (`235169/44808`), **`35/6`** Popcount, `c[56]` Runs, &
    Single-Crest `6.213859 × 10³⁰¹` `+1`-Carry Avalanche Floor Above `2^27`. -/
theorem m_le_18_cycle_c56_centillion_and_pure_mul3_floor
    (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4))
    (cs : List (Nat × Nat)) (hne : cs ≠ []) (hm18 : cs.length ≤ 18)
    (hv : ValidCircuits cs n) (hsc : iterShortcut (totalStepsCircuits cs) n = n)
    (hodd_eq : totalOddCircuits cs = oddSteps p n) :
    (∃ x, x % 2 = 1 ∧ 134217729 ≤ x ∧
      iterSyracuse (oddSteps p n) x = x ∧
      11153795530909886198912581751496599685754038533122102612934114582734769997033104001652027393463479496497426216352369832386161673969961388841856459355850968240779071599492282438888299824318964778288207385379593869933422551571009669866003830432126318097449954507439849957073066075540637314569836492190689245 ≤
        sumPopcountSyracuse (oddSteps p n) x ∧
      1118494650221743354185969170462941822990317800090199503327762697306377839718323134371519867032367159857198735330391778287715621619212062389699038178226824496992082772076549177386385817607078963270475046379293683505889405772593121695000243722482058662818336760881633413799312017731471740301619511775155451 ≤
        sumOnesRuns (oddSteps p n) x ∧
      13065874764780152404440452908896016774740445138800177346579962796917873425095921830506660660914361695896984996298490375080932246650526198357603280959711134224912626730833816571269151222773644454566185794301809961922009274697468470414461629934776544057012803851572395663999877402776175139924665605137664544 ≤
        sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x ∧
      10035300869265234629704158458633804619707290105577288810854322412989337843110712506559436950391816549513364549213292758100930655390013963778982866670197093695828959709928076244819506394465018853566682388141149708464201729399352563519466886521129061522148627865789739362441333980866233593350959821072737773 ≤
        sumMul3Carries (oddSteps p n) x) ∧
    (circuitMul3CarriesSum cs n + evenFallSumCircuits cs = circuitPopcountSum cs n) ∧
    (∃ d a, 1 ≤ a ∧ (iterShortcut d n) % 2 = 1 ∧
      62138591678985741899220509470163434610573211116122193399489948397967313198710083812645121388255623809391776547956053213763992577291936122355909087110443756376690060005592186764068124682539533462185055729406644587436155434435321147068680762439050645088470227734837789841663080650400912510561692578437322 ≤
        addCarries (3 * iterSyracuse (a - 1) (iterShortcut d n)) 1) := by
  obtain ⟨hA_c, _, _⟩ :=
    simons_de_weger_18_circuits_centillion_bound cs n hne hm18 hn hv hsc hnontriv
  rw [hodd_eq] at hA_c
  obtain ⟨x, hxodd, hx134, hsy_eq, _, hpop, hruns, hcar, hmul3⟩ :=
    nontrivial_cycle_134m_35_6_popcount_41_6_carry_c56 n p hn hp hcyc hnontriv
  let A_cent : Nat :=
    1912079233870266205527871157399417088986406605678074733645848214183103428062817828854633267450882199399558779946120542694770572680564809515746821603860165984133555131341534132380851398454679676277978408922216091988586723126458800548457799502650225959562849344132545706926811327235537825354829112946975299
  let P_cent : Nat :=
    11153795530909886198912581751496599685754038533122102612934114582734769997033104001652027393463479496497426216352369832386161673969961388841856459355850968240779071599492282438888299824318964778288207385379593869933422551571009669866003830432126318097449954507439849957073066075540637314569836492190689245
  let R_cent : Nat :=
    1118494650221743354185969170462941822990317800090199503327762697306377839718323134371519867032367159857198735330391778287715621619212062389699038178226824496992082772076549177386385817607078963270475046379293683505889405772593121695000243722482058662818336760881633413799312017731471740301619511775155451
  let C_cent : Nat :=
    13065874764780152404440452908896016774740445138800177346579962796917873425095921830506660660914361695896984996298490375080932246650526198357603280959711134224912626730833816571269151222773644454566185794301809961922009274697468470414461629934776544057012803851572395663999877402776175139924665605137664544
  let M_cent : Nat :=
    10035300869265234629704158458633804619707290105577288810854322412989337843110712506559436950391816549513364549213292758100930655390013963778982866670197093695828959709928076244819506394465018853566682388141149708464201729399352563519466886521129061522148627865789739362441333980866233593350959821072737773
  have hpop_num : 6 * (P_cent - 1) < 35 * A_cent + 1 := by decide
  have hpop_lo : P_cent ≤ sumPopcountSyracuse (oddSteps p n) x := by
    have hm := Nat.add_le_add_right (Nat.mul_le_mul_left 35 hA_c) 1
    have hlt := Nat.lt_of_lt_of_le hpop_num (Nat.le_trans hm hpop)
    exact Nat.lt_of_mul_lt_mul_left hlt |> Nat.le_of_pred_lt
  have hruns_num :
      25605199656417336413383685835 * (R_cent - 1) <
        14978081622482374161296469047 * A_cent + 1 := by
    decide
  have hruns_lo : R_cent ≤ sumOnesRuns (oddSteps p n) x := by
    have hm := Nat.add_le_add_right (Nat.mul_le_mul_left 14978081622482374161296469047 hA_c) 1
    have hlt := Nat.lt_of_lt_of_le hruns_num (Nat.le_trans hm hruns)
    exact Nat.lt_of_mul_lt_mul_left hlt |> Nat.le_of_pred_lt
  have hcar_num : 6 * (C_cent - 1) < 41 * A_cent + 1 := by decide
  have hcar_lo : C_cent ≤ sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x := by
    have hm := Nat.add_le_add_right (Nat.mul_le_mul_left 41 hA_c) 1
    have hlt := Nat.lt_of_lt_of_le hcar_num (Nat.le_trans hm hcar)
    exact Nat.lt_of_mul_lt_mul_left hlt |> Nat.le_of_pred_lt
  have hmul3_num : 44808 * (M_cent - 1) < 235169 * A_cent + 7471 := by decide
  have hmul3_lo : M_cent ≤ sumMul3Carries (oddSteps p n) x := by
    have hm := Nat.add_le_add_right (Nat.mul_le_mul_left 235169 hA_c) 7471
    have hlt := Nat.lt_of_lt_of_le hmul3_num (Nat.le_trans hm hmul3)
    exact Nat.lt_of_mul_lt_mul_left hlt |> Nat.le_of_pred_lt
  have hmul3_sum := m_circuit_cycle_mul3_carry_sum_eq cs n hv hsc
  have hcrest_vtx := m_le_18_exists_crest_c50_centillion_avalanche cs n hne hm18 hn hv hsc hnontriv
  exact ⟨⟨x, hxodd, hx134, hsy_eq, hpop_lo, hruns_lo, hcar_lo, hmul3_lo⟩, hmul3_sum, hcrest_vtx⟩

/-- Master Phase 33 Unconditional Cycle Obstruction Synthesis:
    upgrades `master_phase32_cycle_obstructions` across Phases 1–33 (`133` modules):
    1. Every iterate obeys **`134,217,729 ≤ T^j(n)`** (`> 100,000,000`!), **`3 ∤ T^j(n)`**, and exact
       `{2, 3, 6^⊥}` drift splitting;
    2. Global period **`40,328 ≤ p`** (`15,601 ≤ oddSteps ∧ 24,727 ≤ evenSteps` — breaks `40,000`!),
       **`806×`-tighter two-sided `(c[56], 23673/14936)` convergent pinch** (`width < 5.98 × 10⁻⁹`),
       Hamming weight `10 ≤ popcount`, and **`> 91k / 9.1k / 106.6k / 81.8k`** Syracuse floors:
       **`91,006` pop / `9,126` runs / `106,607` total carries / `81,880` pure `×3` carries**;
    3. Doubled Simons–de Weger `2^27` circuit bounds `m ≤ 8,300` (`40,328`), `m ≤ 2,442` (`122,703`),
       `m ≤ 1,466` (`205,078`), `m ≤ 491` (`492,531`), `m ≤ 18` Centillion (`4.942e303`);
    4. Universal `m`-circuit trough `v₂` locking, peak popcount conservation,
       crest `+1` carry conservation, and closed-orbit pure `×3`-carry conservation. -/
theorem master_phase33_cycle_obstructions (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    (∀ j, 134217729 ≤ iterCollatz j n ∧ (iterCollatz j n) % 3 ≠ 0 ∧
      val2 (collatzDrift p (iterCollatz j n)) = val2 (iterCollatz j n) ∧
      val3 (collatzDrift p (iterCollatz j n)) = 0 ∧
      coprime6Part (collatzDrift p (iterCollatz j n)) =
        oddPart (collatzDrift p (iterCollatz j n))) ∧
    (15601 ≤ oddSteps p n ∧ 24727 ≤ evenSteps p n ∧ 40328 ≤ p ∧
      40583281278899710574680154882 * oddSteps p n + 1 ≤
        25605199656417336413383685835 * evenSteps p n ∧
      14936 * evenSteps p n + 1 ≤ 23673 * oddSteps p n) ∧
    (∃ k, (iterCollatz k n) % 2 = 1 ∧ 10 ≤ popcount (iterCollatz k n)) ∧
    (∃ x, x % 2 = 1 ∧ 134217729 ≤ x ∧
      iterSyracuse (oddSteps p n) x = x ∧
      91006 ≤ sumPopcountSyracuse (oddSteps p n) x ∧
      9126 ≤ sumOnesRuns (oddSteps p n) x ∧
      106607 ≤ sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x ∧
      81880 ≤ sumMul3Carries (oddSteps p n) x) ∧
    (∀ cs : List (Nat × Nat), cs ≠ [] → cs.length ≤ 8300 → ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n → 40328 ≤ totalCollatzPeriodCircuits cs) ∧
    (∀ cs : List (Nat × Nat), cs ≠ [] → cs.length ≤ 2442 → ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n → 122703 ≤ totalCollatzPeriodCircuits cs) ∧
    (∀ cs : List (Nat × Nat), cs ≠ [] → cs.length ≤ 1466 → ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n → 205078 ≤ totalCollatzPeriodCircuits cs) ∧
    (∀ cs : List (Nat × Nat), cs ≠ [] → cs.length ≤ 491 → ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n → 492531 ≤ totalCollatzPeriodCircuits cs) ∧
    (∀ cs : List (Nat × Nat), cs ≠ [] → cs.length ≤ 18 → ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n →
      4942653117962275765241711485261776000963131011446348970620246722298374232129868715827014927319107623466971779640430513630119912302610675199139948682790643828701175884383203181267369340747300328591200116016946798764693762254541474928580706160433782646074760391833426360320641741225051150431435404229644894 ≤
        totalCollatzPeriodCircuits cs) ∧
    (∀ cs : List (Nat × Nat), ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n →
      AllTroughsExactVal2 cs n ∧
      peakPopcountSum cs n = troughPopcountSum cs n + cs.length ∧
      crestAvalancheSum cs n = evenFallSumCircuits cs + cs.length ∧
      circuitMul3CarriesSum cs n + evenFallSumCircuits cs = circuitPopcountSum cs n) := by
  have h32 := master_phase32_cycle_obstructions n p hn hp hcyc hnontriv
  have hge := nontrivial_cycle_all_ge_134217729 n p hn hp hcyc hnontriv
  have hper := nontrivial_cycle_min_period_40328 n p hn hp hcyc hnontriv
  have hslope56 := cycle_c56_even_odd_slope n p hn hp hcyc
  have hupper := nontrivial_cycle_134m_upper_even_odd_slope n p hn hp hcyc hnontriv
  have h91k := syracuse_cycle_134m_global_carry_and_pure_mul3_floors n p hn hp hcyc hnontriv
  refine ⟨?_, ⟨hper.1, hper.2.1, hper.2.2, hslope56, hupper⟩, h32.2.2.1, h91k,
    ?_, ?_, ?_, ?_, h32.2.2.2.2.2.2.2.2.1, h32.2.2.2.2.2.2.2.2.2⟩
  · intro j
    have h32j := h32.1 j
    exact ⟨hge j, h32j.2.1, h32j.2.2.1, h32j.2.2.2.1, h32j.2.2.2.2⟩
  · intro cs hne hm hv hsc
    exact (simons_de_weger_8300_circuits_bound cs n hne hm hn hv hsc hnontriv).2.2
  · intro cs hne hm hv hsc
    exact (simons_de_weger_2442_circuits_122k_bound cs n hne hm hn hv hsc hnontriv).2.2
  · intro cs hne hm hv hsc
    exact (simons_de_weger_1466_circuits_205k_bound cs n hne hm hn hv hsc hnontriv).2.2
  · intro cs hne hm hv hsc
    exact (simons_de_weger_491_circuits_492k_bound cs n hne hm hn hv hsc hnontriv).2.2

end CollatzLean
