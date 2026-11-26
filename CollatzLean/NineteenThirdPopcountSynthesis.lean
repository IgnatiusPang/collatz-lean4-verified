import CollatzLean.CircuitSlopePinch30537
import CollatzLean.SixAdicBorelAffineAction
import CollatzLean.SyracuseNineteenThirdAutomaton
import CollatzLean.HundredThirtyFourMillionSynthesis

namespace CollatzLean

/-!
# Phase 34E: **`19/3`** Popcount, **`c[62]`** Runs, **`22/3`** Carry, & **`175538/30537`** Pure `×3` Synthesis

Unifies Phases 34A–34D with Phase 33E (`HundredThirtyFourMillionSynthesis.lean`) via periodic
12-lag `{1..12}` cancellation AND our `(30537, 48400)` mediant upper halving-slope theorem
`nontrivial_cycle_30537_48400_upper_slope`:

1. **Cycle-Averaged **`19/3`** Popcount, **`c[62]`** Runs, **`22/3`** Total Carries, & **`175538/30537`**
   Pure `×3` Carries (`nontrivial_cycle_19_3_popcount_22_3_carry_c62`):**
   every nontrivial Collatz cycle `(n, p)` rotates to an odd vertex `x ≥ 134,217,729` satisfying:
   * **`19 * oddSteps p n + 1 ≤ 3 * sumPopcountSyracuse (oddSteps p n) x`** (`6.3333×`!)
   * **`42,539,982,824,686,363,684,718,967,392,189 * oddSteps p n + 1 ≤ 72,722,580,972,698,292,428,980,549,124,384 * sumOnesRuns (oddSteps p n) x`**
   * **`22 * oddSteps p n + 1 ≤ 3 * (sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x)`** (`7.3333×`!)
   * **`175538 * oddSteps p n + 10180 ≤ 30537 * sumMul3Carries (oddSteps p n) x`** (`5.74837×` pure `×3`!).
2. **Global Unconditional `2^27` Cycle Carry Floors (`syracuse_cycle_19_3_global_carry_and_pure_mul3_floors`):**
   every nontrivial Collatz cycle (`15,601 ≤ oddSteps p n`) requires at least **`98,807`** Syracuse
   bits, **`9,126`** `1`-bit runs, **`114,408`** combined carries plus halvings (`> 114k`!), and
   **`89,681`** pure internal `×3` multiplication carries alone!
3. **Doubled `2^27` Simons–de Weger Circuit Tiers (`circuit_tiers_19_3_carry_and_pure_mul3_floors`):**
   * `m ≤ 2,442`: **`300,631`** pop (`> 300k`!) / **`27,767`** runs / **`348,099`** total / **`272,864`** pure `×3`
   * `m ≤ 1,466`: **`502,456`** pop (`> 500k`!) / **`46,408`** runs / **`581,791`** total / **`456,048`** pure `×3`
   * `m ≤ 491`: **`1,206,735`** pop (`> 1.2M`!) / **`111,457`** runs / **`1,397,272`** total / **`1,095,278`** pure `×3` (`> 1.095M` pure `×3`!).
4. **`m ≤ 18` Centillion (`1.402191 × 10³⁰⁴` total & `1.099134 × 10³⁰⁴` pure `×3`) & Single-Crest `c[62]` Floor
   (`m_le_18_cycle_c62_centillion_and_pure_mul3_floor`) and Master Phase 34 Theorem (`master_phase34_cycle_obstructions`).**
-/

private theorem oddPart_of_odd_34e (y : Nat) (hy : y % 2 = 1) : oddPart y = y := by
  rw [oddPart]
  split <;> omega

private theorem iterSyracuse_mod_period_34e (o x : Nat) (_ho : 1 ≤ o) (hcyc : iterSyracuse o x = x) :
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

private theorem val2_halving_iterCollatz_34e :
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

private theorem syracuseStep_iterCollatz_34e (y : Nat) (hy : y % 2 = 1) :
    iterCollatz (1 + val2 (3 * y + 1)) y = syracuseStep y := by
  have hstep : collatzStep y = 3 * y + 1 := by unfold collatzStep; simp [hy]
  rw [iterCollatz_add]
  change iterCollatz (val2 (3 * y + 1)) (collatzStep y) = oddPart (3 * y + 1)
  rw [hstep]
  exact val2_halving_iterCollatz_34e (3 * y + 1) (by omega)

private theorem iterSyracuse_embeds_collatz_34e (i x : Nat) (_hx_pos : 1 ≤ x) (hx_odd : x % 2 = 1) :
    ∃ d, iterCollatz d x = iterSyracuse i x := by
  induction i with
  | zero => exact ⟨0, rfl⟩
  | succ i ih =>
    obtain ⟨d, hd⟩ := ih
    have hstep := syracuseStep_iterCollatz_34e (iterSyracuse i x) (iterSyracuse_odd i x hx_odd)
    refine ⟨d + (1 + val2 (3 * iterSyracuse i x + 1)), ?_⟩
    rw [iterCollatz_add, hd, hstep]
    exact (iterSyracuse_add i 1 x).symm

private theorem sumBelow_mono_34e (f g : Nat → Nat) (n : Nat) (h : ∀ i, i < n → f i ≤ g i) :
    sumBelow f n ≤ sumBelow g n := by
  induction n with
  | zero => simp [sumBelow]
  | succ n ih =>
    simp only [sumBelow]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h n (Nat.lt_succ_self n)
    omega

private theorem sumBelow_add_34e (f g : Nat → Nat) (n : Nat) :
    sumBelow (fun i => f i + g i) n = sumBelow f n + sumBelow g n := by
  induction n with
  | zero => simp [sumBelow]
  | succ n ih =>
    simp only [sumBelow]
    rw [ih]
    omega

private theorem sumBelow_const_34e (c n : Nat) :
    sumBelow (fun _ => c) n = c * n := by
  induction n with
  | zero => simp [sumBelow]
  | succ n ih =>
    simp only [sumBelow]
    rw [ih, Nat.mul_succ, Nat.add_comm]

private theorem sumBelow_le_add_bump_34e (f g : Nat → Nat) (n i0 B : Nat)
    (hi0 : i0 < n) (hle : ∀ i, i < n → f i ≤ g i) (hbump : f i0 + B ≤ g i0) :
    sumBelow f n + B ≤ sumBelow g n := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumBelow]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi0) with heq | hlt
    · subst heq
      have h1 := sumBelow_mono_34e f g _ (fun i hi => hle i (Nat.lt_succ_of_lt hi))
      omega
    · have h1 := ih hlt (fun i hi => hle i (Nat.lt_succ_of_lt hi))
      have h2 := hle n (Nat.lt_succ_self n)
      omega

private theorem sumBelow_shift1_periodic_34e (f : Nat → Nat) (o : Nat) (hper : f o = f 0) :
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

private theorem sumBelow_shift_k_periodic_34e (f : Nat → Nat) (o k : Nat)
    (hper : ∀ i, f (i + o) = f i) :
    sumBelow (fun i => f (i + k)) o = sumBelow f o := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hper' : f (o + k) = f (0 + k) := by
      rw [Nat.add_comm o k, Nat.zero_add]
      exact hper k
    have hs := sumBelow_shift1_periodic_34e (fun i => f (i + k)) o hper'
    have hfun : (fun i => f (i + (k + 1))) = (fun i => f (i + 1 + k)) := by
      funext i
      congr 1
      omega
    rw [hfun, hs, ih]

/-- Total 12-lag `(19/3 = 76/12)` credits issued backward from a Syracuse vertex of Hamming weight `p`. -/
def issuedCredit76_12 (p : Nat) : Nat :=
  creditLag76_12 1 p + creditLag76_12 2 p + creditLag76_12 3 p + creditLag76_12 4 p +
    creditLag76_12 5 p + creditLag76_12 6 p + creditLag76_12 7 p + creditLag76_12 8 p +
    creditLag76_12 9 p + creditLag76_12 10 p + creditLag76_12 11 p + creditLag76_12 12 p

private theorem sumSyracuseCredits76_12_eq_twelve_lags_34e (z : Nat) :
    sumSyracuseCredits76_12 z =
      creditLag76_12 1 (popcount (iterSyracuse 1 z)) +
      creditLag76_12 2 (popcount (iterSyracuse 2 z)) +
      creditLag76_12 3 (popcount (iterSyracuse 3 z)) +
      creditLag76_12 4 (popcount (iterSyracuse 4 z)) +
      creditLag76_12 5 (popcount (iterSyracuse 5 z)) +
      creditLag76_12 6 (popcount (iterSyracuse 6 z)) +
      creditLag76_12 7 (popcount (iterSyracuse 7 z)) +
      creditLag76_12 8 (popcount (iterSyracuse 8 z)) +
      creditLag76_12 9 (popcount (iterSyracuse 9 z)) +
      creditLag76_12 10 (popcount (iterSyracuse 10 z)) +
      creditLag76_12 11 (popcount (iterSyracuse 11 z)) +
      creditLag76_12 12 (popcount (iterSyracuse 12 z)) := by
  change ((((((((((((0 + 0) +
      creditLag76_12 1 (popcount (iterSyracuse 1 z))) +
      creditLag76_12 2 (popcount (iterSyracuse 2 z))) +
      creditLag76_12 3 (popcount (iterSyracuse 3 z))) +
      creditLag76_12 4 (popcount (iterSyracuse 4 z))) +
      creditLag76_12 5 (popcount (iterSyracuse 5 z))) +
      creditLag76_12 6 (popcount (iterSyracuse 6 z))) +
      creditLag76_12 7 (popcount (iterSyracuse 7 z))) +
      creditLag76_12 8 (popcount (iterSyracuse 8 z))) +
      creditLag76_12 9 (popcount (iterSyracuse 9 z))) +
      creditLag76_12 10 (popcount (iterSyracuse 10 z))) +
      creditLag76_12 11 (popcount (iterSyracuse 11 z))) +
      creditLag76_12 12 (popcount (iterSyracuse 12 z)) = _
  omega

private theorem odd_ge3_popcount_ge2_34e (z : Nat) (hodd : z % 2 = 1) (hz : 3 ≤ z) :
    2 ≤ popcount z := by
  have hne : z / 2 ≠ 0 := by omega
  have hp_nz : popcount (z / 2) ≠ 0 := by
    intro hp
    have := (popcount_eq_zero_iff (z / 2)).mp hp
    exact hne this
  rw [popcount_step z (by omega), hodd]
  omega

private theorem issuedCredit76_12_eq_of_ge18_34e (p : Nat) (hp : 18 ≤ p) :
    issuedCredit76_12 p = 139 := by
  have hif : (if 18 ≤ p then 18 else p) = 18 := by split <;> omega
  have heq : issuedCredit76_12 p = issuedCredit76_12 18 := by
    unfold issuedCredit76_12 creditLag76_12
    rw [hif]
    rfl
  have h18 : issuedCredit76_12 18 = 139 := by decide
  omega

private theorem issuedCredit76_12_le_surplus_34e (p : Nat) (hp2 : 2 ≤ p) :
    76 + issuedCredit76_12 p ≤ 12 * p + (76 - 12 * p) := by
  rcases Nat.lt_or_ge p 18 with hlt18 | hge18
  · rcases (show p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨
        p = 10 ∨ p = 11 ∨ p = 12 ∨ p = 13 ∨ p = 14 ∨ p = 15 ∨ p = 16 ∨ p = 17 by omega) with
      h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    · subst h
      decide
  · have h139 := issuedCredit76_12_eq_of_ge18_34e p hge18
    omega

private theorem bonus_at_ten_76_12_34e (z : Nat) (hp10 : 10 ≤ popcount z) :
    76 + issuedCredit76_12 (popcount z) + 1 ≤ 12 * popcount z + sumSyracuseCredits76_12 z := by
  have hsurp : 76 + issuedCredit76_12 (popcount z) + 1 ≤ 12 * popcount z := by
    rcases Nat.lt_or_ge (popcount z) 18 with hlt18 | hge18
    · rcases (show popcount z = 10 ∨ popcount z = 11 ∨ popcount z = 12 ∨ popcount z = 13 ∨
          popcount z = 14 ∨ popcount z = 15 ∨ popcount z = 16 ∨ popcount z = 17 by omega) with
        hp | hp | hp | hp | hp | hp | hp | hp <;>
      · rw [hp]
        decide
    · have h139 := issuedCredit76_12_eq_of_ge18_34e (popcount z) hge18
      omega
  omega

private theorem pointwise_nineteen_third_34e (z : Nat) (hz : 134217729 ≤ z) (hodd : z % 2 = 1) :
    76 + issuedCredit76_12 (popcount z) ≤ 12 * popcount z + sumSyracuseCredits76_12 z := by
  have hcov := odd_ge_134m_syracuse_76_12_credit_cover z hodd hz
  have hsurp := issuedCredit76_12_le_surplus_34e (popcount z)
    (odd_ge3_popcount_ge2_34e z hodd (by omega))
  omega

private theorem amortized_nineteen_third_popcount_34e (o x p : Nat) (ho : 1 ≤ o) (hp : 1 ≤ p)
    (hx_pos : 1 ≤ x) (hx_odd : x % 2 = 1)
    (hcyc_syr : iterSyracuse o x = x)
    (hcyc_col : iterCollatz p x = x)
    (hx_nontriv : ¬ (x = 1 ∨ x = 2 ∨ x = 4)) :
    76 * o + 1 ≤ 12 * sumPopcountSyracuse o x := by
  have hall_134m : ∀ i, 134217729 ≤ iterSyracuse i x := by
    intro i
    obtain ⟨d, hd⟩ := iterSyracuse_embeds_collatz_34e i x hx_pos hx_odd
    rw [← hd]
    exact nontrivial_cycle_all_ge_134217729 x p hx_pos hp hcyc_col hx_nontriv d
  obtain ⟨k0, hk0_odd, hk0_pop⟩ :=
    (master_phase31_cycle_obstructions x p hx_pos hp hcyc_col hx_nontriv).2.2.1
  have hmod_i0 : ∃ i0, i0 < o ∧ 10 ≤ popcount (iterSyracuse i0 x) := by
    have hcomm := oddPart_iterCollatz_eq_iterSyracuse k0 x hx_pos
    rw [oddPart_of_odd_34e _ hk0_odd, oddPart_of_odd_34e x hx_odd] at hcomm
    let m0 := oddSteps k0 x
    have hm_eq := (iterSyracuse_mod_period_34e o x ho hcyc_syr m0).2
    refine ⟨m0 % o, Nat.mod_lt m0 ho, ?_⟩
    rw [← hm_eq, ← hcomm]
    exact hk0_pop
  obtain ⟨i0, hi0_lt, hi0_pop⟩ := hmod_i0
  let g : Nat → Nat := fun i => 76 + issuedCredit76_12 (popcount (iterSyracuse i x))
  let h : Nat → Nat := fun i => 12 * popcount (iterSyracuse i x) + sumSyracuseCredits76_12 (iterSyracuse i x)
  have hle : ∀ i, i < o → g i ≤ h i := fun i _ =>
    pointwise_nineteen_third_34e (iterSyracuse i x) (hall_134m i) (iterSyracuse_odd i x hx_odd)
  have hbump : g i0 + 1 ≤ h i0 := bonus_at_ten_76_12_34e (iterSyracuse i0 x) hi0_pop
  have hsum := sumBelow_le_add_bump_34e g h o i0 1 hi0_lt hle hbump
  have hshift_k : ∀ k,
      sumBelow (fun i => creditLag76_12 k (popcount (iterSyracuse k (iterSyracuse i x)))) o =
        sumBelow (fun i => creditLag76_12 k (popcount (iterSyracuse i x))) o := by
    intro k
    have hfun :
        (fun i => creditLag76_12 k (popcount (iterSyracuse k (iterSyracuse i x)))) =
          (fun i => creditLag76_12 k (popcount (iterSyracuse (i + k) x))) := by
      funext i
      rw [iterSyracuse_add i k x]
    rw [hfun]
    apply sumBelow_shift_k_periodic_34e (fun i => creditLag76_12 k (popcount (iterSyracuse i x))) o k
    intro i
    rw [(iterSyracuse_mod_period_34e o x ho hcyc_syr i).1]
  have hcred_eq :
      sumBelow (fun i => sumSyracuseCredits76_12 (iterSyracuse i x)) o =
        sumBelow (fun i => issuedCredit76_12 (popcount (iterSyracuse i x))) o := by
    have hfn :
        (fun i => sumSyracuseCredits76_12 (iterSyracuse i x)) =
          (fun i =>
            creditLag76_12 1 (popcount (iterSyracuse 1 (iterSyracuse i x))) +
            creditLag76_12 2 (popcount (iterSyracuse 2 (iterSyracuse i x))) +
            creditLag76_12 3 (popcount (iterSyracuse 3 (iterSyracuse i x))) +
            creditLag76_12 4 (popcount (iterSyracuse 4 (iterSyracuse i x))) +
            creditLag76_12 5 (popcount (iterSyracuse 5 (iterSyracuse i x))) +
            creditLag76_12 6 (popcount (iterSyracuse 6 (iterSyracuse i x))) +
            creditLag76_12 7 (popcount (iterSyracuse 7 (iterSyracuse i x))) +
            creditLag76_12 8 (popcount (iterSyracuse 8 (iterSyracuse i x))) +
            creditLag76_12 9 (popcount (iterSyracuse 9 (iterSyracuse i x))) +
            creditLag76_12 10 (popcount (iterSyracuse 10 (iterSyracuse i x))) +
            creditLag76_12 11 (popcount (iterSyracuse 11 (iterSyracuse i x))) +
            creditLag76_12 12 (popcount (iterSyracuse 12 (iterSyracuse i x)))) := by
      funext i
      exact sumSyracuseCredits76_12_eq_twelve_lags_34e (iterSyracuse i x)
    have h1 :
        sumBelow (fun i => sumSyracuseCredits76_12 (iterSyracuse i x)) o =
          sumBelow (fun i => creditLag76_12 1 (popcount (iterSyracuse 1 (iterSyracuse i x)))) o +
          sumBelow (fun i => creditLag76_12 2 (popcount (iterSyracuse 2 (iterSyracuse i x)))) o +
          sumBelow (fun i => creditLag76_12 3 (popcount (iterSyracuse 3 (iterSyracuse i x)))) o +
          sumBelow (fun i => creditLag76_12 4 (popcount (iterSyracuse 4 (iterSyracuse i x)))) o +
          sumBelow (fun i => creditLag76_12 5 (popcount (iterSyracuse 5 (iterSyracuse i x)))) o +
          sumBelow (fun i => creditLag76_12 6 (popcount (iterSyracuse 6 (iterSyracuse i x)))) o +
          sumBelow (fun i => creditLag76_12 7 (popcount (iterSyracuse 7 (iterSyracuse i x)))) o +
          sumBelow (fun i => creditLag76_12 8 (popcount (iterSyracuse 8 (iterSyracuse i x)))) o +
          sumBelow (fun i => creditLag76_12 9 (popcount (iterSyracuse 9 (iterSyracuse i x)))) o +
          sumBelow (fun i => creditLag76_12 10 (popcount (iterSyracuse 10 (iterSyracuse i x)))) o +
          sumBelow (fun i => creditLag76_12 11 (popcount (iterSyracuse 11 (iterSyracuse i x)))) o +
          sumBelow (fun i => creditLag76_12 12 (popcount (iterSyracuse 12 (iterSyracuse i x)))) o := by
      rw [hfn]
      simp only [sumBelow_add_34e]
    rw [h1, hshift_k 1, hshift_k 2, hshift_k 3, hshift_k 4, hshift_k 5, hshift_k 6,
        hshift_k 7, hshift_k 8, hshift_k 9, hshift_k 10, hshift_k 11, hshift_k 12]
    have hfn2 :
        (fun i => issuedCredit76_12 (popcount (iterSyracuse i x))) =
          (fun i =>
            creditLag76_12 1 (popcount (iterSyracuse i x)) +
            creditLag76_12 2 (popcount (iterSyracuse i x)) +
            creditLag76_12 3 (popcount (iterSyracuse i x)) +
            creditLag76_12 4 (popcount (iterSyracuse i x)) +
            creditLag76_12 5 (popcount (iterSyracuse i x)) +
            creditLag76_12 6 (popcount (iterSyracuse i x)) +
            creditLag76_12 7 (popcount (iterSyracuse i x)) +
            creditLag76_12 8 (popcount (iterSyracuse i x)) +
            creditLag76_12 9 (popcount (iterSyracuse i x)) +
            creditLag76_12 10 (popcount (iterSyracuse i x)) +
            creditLag76_12 11 (popcount (iterSyracuse i x)) +
            creditLag76_12 12 (popcount (iterSyracuse i x))) := rfl
    rw [hfn2]
    simp only [sumBelow_add_34e]
  have htwelve_pop :
      sumBelow (fun i => 12 * popcount (iterSyracuse i x)) o = 12 * sumPopcountSyracuse o x := by
    have aux : ∀ m,
        sumBelow (fun i => 12 * popcount (iterSyracuse i x)) m = 12 * sumPopcountSyracuse m x := by
      intro m
      induction m with
      | zero => simp [sumPopcountSyracuse, sumBelow]
      | succ k ihk =>
        change sumBelow (fun i => 12 * popcount (iterSyracuse i x)) k +
            12 * popcount (iterSyracuse k x) =
          12 * (sumPopcountSyracuse k x + popcount (iterSyracuse k x))
        rw [ihk, Nat.mul_add]
    exact aux o
  dsimp [g, h] at hsum
  simp only [sumBelow_add_34e, sumBelow_const_34e] at hsum
  rw [htwelve_pop, hcred_eq] at hsum
  omega

/-- Rational **`(19/3)`** Popcount, **`c[62]`** Runs, **`(22/3)`** Total Carries, &
    **`(175538/30537)`** Pure `×3`-Carry Cycle Law Above `2^27`:
    every nontrivial cycle `(n, p)` rotates to an odd vertex `x ≥ 134,217,729` satisfying:
    1. **`19 * oddSteps p n + 1 ≤ 3 * sumPopcountSyracuse (oddSteps p n) x`**
    2. **`42,539,982,824,686,363,684,718,967,392,189 * oddSteps p n + 1 ≤ 72,722,580,972,698,292,428,980,549,124,384 * sumOnesRuns (oddSteps p n) x`**
    3. **`22 * oddSteps p n + 1 ≤ 3 * (sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x)`**
    4. **`175538 * oddSteps p n + 10180 ≤ 30537 * sumMul3Carries (oddSteps p n) x`**. -/
theorem nontrivial_cycle_19_3_popcount_22_3_carry_c62 (n p : Nat)
    (hn : 1 ≤ n) (hp : 1 ≤ p) (hcyc : iterCollatz p n = n)
    (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    ∃ x, x % 2 = 1 ∧ 134217729 ≤ x ∧
      iterSyracuse (oddSteps p n) x = x ∧
      sumSyracuseVal (oddSteps p n) x = evenSteps p n ∧
      19 * oddSteps p n + 1 ≤ 3 * sumPopcountSyracuse (oddSteps p n) x ∧
      42539982824686363684718967392189 * oddSteps p n + 1 ≤
        72722580972698292428980549124384 * sumOnesRuns (oddSteps p n) x ∧
      22 * oddSteps p n + 1 ≤
        3 * (sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x) ∧
      175538 * oddSteps p n + 10180 ≤ 30537 * sumMul3Carries (oddSteps p n) x := by
  obtain ⟨x, hxodd, hx134, hsy_eq, hval_eq, hruns_c62, _⟩ :=
    nontrivial_cycle_runs_c62_bound n p hn hp hcyc hnontriv
  have hodd_pos : 1 ≤ oddSteps p n := cycle_has_odd_step n p hn hp hcyc
  have hc_emb : ∃ d, 1 ≤ d ∧ iterCollatz d x = iterSyracuse (oddSteps p n) x := by
    have hsp : 1 + (oddSteps p n - 1) = oddSteps p n := by omega
    have hs1_odd : (syracuseStep x) % 2 = 1 := iterSyracuse_odd 1 x hxodd
    obtain ⟨d1, hd1⟩ := iterSyracuse_embeds_collatz_34e (oddSteps p n - 1) (syracuseStep x)
      (by omega) hs1_odd
    have hstep1 := syracuseStep_iterCollatz_34e x hxodd
    refine ⟨(1 + val2 (3 * x + 1)) + d1, by omega, ?_⟩
    rw [iterCollatz_add, hstep1, hd1]
    calc
      iterSyracuse (oddSteps p n - 1) (syracuseStep x)
          = iterSyracuse (oddSteps p n - 1) (iterSyracuse 1 x) := rfl
      _ = iterSyracuse (1 + (oddSteps p n - 1)) x :=
            (iterSyracuse_add 1 (oddSteps p n - 1) x).symm
      _ = iterSyracuse (oddSteps p n) x := congrArg (fun k => iterSyracuse k x) hsp
  obtain ⟨d_emb, hd_pos, hcol_emb⟩ := hc_emb
  have hcol_cyc : iterCollatz d_emb x = x := by rw [hcol_emb, hsy_eq]
  have hx_nontriv : ¬ (x = 1 ∨ x = 2 ∨ x = 4) := by omega
  have hpop76 := amortized_nineteen_third_popcount_34e (oddSteps p n) x d_emb
    hodd_pos hd_pos (by omega) hxodd hsy_eq hcol_cyc hx_nontriv
  have hpop19 : 19 * oddSteps p n + 1 ≤ 3 * sumPopcountSyracuse (oddSteps p n) x := by omega
  have hcons := syracuse_cycle_carry_conservation (oddSteps p n) x hsy_eq
  have hcar22 :
      22 * oddSteps p n + 1 ≤
        3 * (sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x) := by
    omega
  have hupper := nontrivial_cycle_30537_48400_upper_slope n p hn hp hcyc hnontriv
  have hmul3 : 175538 * oddSteps p n + 10180 ≤ 30537 * sumMul3Carries (oddSteps p n) x := by
    omega
  exact ⟨x, hxodd, hx134, hsy_eq, hval_eq, hpop19, hruns_c62, hcar22, hmul3⟩

/-- Cycle-Averaged **`6` Popcount & `7` Carry** Integer Milestone:
    since `6 < 19/3` and `15,601 ≤ oddSteps p n`, every nontrivial Collatz cycle `(n, p)` rotates to
    an odd vertex `x ≥ 134,217,729` satisfying **`6 * o + 1 ≤ sumPopcountSyracuse o x`** and
    **`7 * o + 1 ≤ sumMul3Carries o x + sumSyracuseVal o x`**! -/
theorem nontrivial_cycle_six_popcount_seven_carry (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    ∃ x, x % 2 = 1 ∧ 134217729 ≤ x ∧
      iterSyracuse (oddSteps p n) x = x ∧
      6 * oddSteps p n + 1 ≤ sumPopcountSyracuse (oddSteps p n) x ∧
      7 * oddSteps p n + 1 ≤ sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x := by
  have ho_ge : 15601 ≤ oddSteps p n :=
    (nontrivial_cycle_min_period_40328 n p hn hp hcyc hnontriv).1
  obtain ⟨x, hxodd, hx134, hsy_eq, _, hpop19, _, hcar22, _⟩ :=
    nontrivial_cycle_19_3_popcount_22_3_carry_c62 n p hn hp hcyc hnontriv
  exact ⟨x, hxodd, hx134, hsy_eq, by omega, by omega⟩

/-- Global Unconditional `2^27` Cycle Carry Floors (`15,601 ≤ oddSteps p n`):
    every nontrivial Collatz cycle in `ℕ` requires at least **`98,807`** Syracuse odd-step bits,
    **`9,126`** maximal `1`-bit runs, **`114,408`** combined carries plus halvings (`> 114k`!), and
    **`89,681`** pure internal `×3` multiplication carries alone! -/
theorem syracuse_cycle_19_3_global_carry_and_pure_mul3_floors (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    ∃ x, x % 2 = 1 ∧ 134217729 ≤ x ∧
      iterSyracuse (oddSteps p n) x = x ∧
      98807 ≤ sumPopcountSyracuse (oddSteps p n) x ∧
      9126 ≤ sumOnesRuns (oddSteps p n) x ∧
      114408 ≤ sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x ∧
      89681 ≤ sumMul3Carries (oddSteps p n) x := by
  have ho_ge : 15601 ≤ oddSteps p n :=
    (nontrivial_cycle_min_period_40328 n p hn hp hcyc hnontriv).1
  obtain ⟨x, hxodd, hx134, hsy_eq, _, hpop, hruns, hcar, hmul3⟩ :=
    nontrivial_cycle_19_3_popcount_22_3_carry_c62 n p hn hp hcyc hnontriv
  have hruns_num :
      72722580972698292428980549124384 * 9125 <
        42539982824686363684718967392189 * 15601 + 1 := by
    decide
  have hruns_lo : 9126 ≤ sumOnesRuns (oddSteps p n) x := by
    have hm := Nat.add_le_add_right (Nat.mul_le_mul_left 42539982824686363684718967392189 ho_ge) 1
    have hlt := Nat.lt_of_lt_of_le hruns_num (Nat.le_trans hm hruns)
    exact Nat.lt_of_mul_lt_mul_left hlt
  exact ⟨x, hxodd, hx134, hsy_eq, by omega, hruns_lo, by omega, by omega⟩

/-- Doubled `2^27` Simons–de Weger Circuit Tiers (`2,442 / 1,466 / 491`) `(19/3)`, `(22/3)` & Pure `×3` Floors:
    * `m ≤ 2,442`: **`300,631`** pop / **`27,767`** runs / **`348,099`** total / **`272,864`** pure `×3`
    * `m ≤ 1,466`: **`502,456`** pop / **`46,408`** runs / **`581,791`** total / **`456,048`** pure `×3`
    * `m ≤ 491`: **`1,206,735`** pop / **`111,457`** runs / **`1,397,272`** total / **`1,095,278`** pure `×3`! -/
theorem circuit_tiers_19_3_carry_and_pure_mul3_floors
    (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4))
    (cs : List (Nat × Nat)) (hne : cs ≠ [])
    (hv : ValidCircuits cs n) (hsc : iterShortcut (totalStepsCircuits cs) n = n)
    (hodd_eq : totalOddCircuits cs = oddSteps p n) :
    (cs.length ≤ 2442 → ∃ x, x % 2 = 1 ∧ 134217729 ≤ x ∧ iterSyracuse (oddSteps p n) x = x ∧
      300631 ≤ sumPopcountSyracuse (oddSteps p n) x ∧
      27767 ≤ sumOnesRuns (oddSteps p n) x ∧
      348099 ≤ sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x ∧
      272864 ≤ sumMul3Carries (oddSteps p n) x) ∧
    (cs.length ≤ 1466 → ∃ x, x % 2 = 1 ∧ 134217729 ≤ x ∧ iterSyracuse (oddSteps p n) x = x ∧
      502456 ≤ sumPopcountSyracuse (oddSteps p n) x ∧
      46408 ≤ sumOnesRuns (oddSteps p n) x ∧
      581791 ≤ sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x ∧
      456048 ≤ sumMul3Carries (oddSteps p n) x) ∧
    (cs.length ≤ 491 → ∃ x, x % 2 = 1 ∧ 134217729 ≤ x ∧ iterSyracuse (oddSteps p n) x = x ∧
      1206735 ≤ sumPopcountSyracuse (oddSteps p n) x ∧
      111457 ≤ sumOnesRuns (oddSteps p n) x ∧
      1397272 ≤ sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x ∧
      1095278 ≤ sumMul3Carries (oddSteps p n) x) := by
  obtain ⟨x, hxodd, hx134, hsy_eq, _, hpop, hruns, hcar, hmul3⟩ :=
    nontrivial_cycle_19_3_popcount_22_3_carry_c62 n p hn hp hcyc hnontriv
  refine ⟨?_, ?_, ?_⟩
  · intro hm
    have ho := (simons_de_weger_2442_circuits_122k_bound cs n hne hm hn hv hsc hnontriv).1
    rw [hodd_eq] at ho
    have hr_num :
        72722580972698292428980549124384 * 27766 <
          42539982824686363684718967392189 * 47468 + 1 := by
      decide
    have hm_r := Nat.add_le_add_right (Nat.mul_le_mul_left 42539982824686363684718967392189 ho) 1
    have hruns_lo : 27767 ≤ sumOnesRuns (oddSteps p n) x :=
      Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le hr_num (Nat.le_trans hm_r hruns))
    exact ⟨x, hxodd, hx134, hsy_eq, by omega, hruns_lo, by omega, by omega⟩
  · intro hm
    have ho := (simons_de_weger_1466_circuits_205k_bound cs n hne hm hn hv hsc hnontriv).1
    rw [hodd_eq] at ho
    have hr_num :
        72722580972698292428980549124384 * 46407 <
          42539982824686363684718967392189 * 79335 + 1 := by
      decide
    have hm_r := Nat.add_le_add_right (Nat.mul_le_mul_left 42539982824686363684718967392189 ho) 1
    have hruns_lo : 46408 ≤ sumOnesRuns (oddSteps p n) x :=
      Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le hr_num (Nat.le_trans hm_r hruns))
    exact ⟨x, hxodd, hx134, hsy_eq, by omega, hruns_lo, by omega, by omega⟩
  · intro hm
    have ho := (simons_de_weger_491_circuits_492k_bound cs n hne hm hn hv hsc hnontriv).1
    rw [hodd_eq] at ho
    have hr_num :
        72722580972698292428980549124384 * 111456 <
          42539982824686363684718967392189 * 190537 + 1 := by
      decide
    have hm_r := Nat.add_le_add_right (Nat.mul_le_mul_left 42539982824686363684718967392189 ho) 1
    have hruns_lo : 111457 ≤ sumOnesRuns (oddSteps p n) x :=
      Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le hr_num (Nat.le_trans hm_r hruns))
    exact ⟨x, hxodd, hx134, hsy_eq, by omega, hruns_lo, by omega, by omega⟩

/-- Simons–de Weger `m ≤ 18` **`22/3`-Centillion (`1.402191 × 10³⁰⁴`)** Combined Carry,
    **`1.099134 × 10³⁰⁴`** Pure `×3` Carry (`175538/30537`), **`19/3`** Popcount, `c[62]` Runs,
    Closed-Orbit `onesRuns` Conservation, & Single-Crest `c[62]` `+1`-Carry Avalanche Above `2^27`. -/
theorem m_le_18_cycle_c62_centillion_and_pure_mul3_floor
    (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4))
    (cs : List (Nat × Nat)) (hne : cs ≠ []) (hm18 : cs.length ≤ 18)
    (hv : ValidCircuits cs n) (hsc : iterShortcut (totalStepsCircuits cs) n = n)
    (hodd_eq : totalOddCircuits cs = oddSteps p n) :
    (∃ x, x % 2 = 1 ∧ 134217729 ≤ x ∧
      iterSyracuse (oddSteps p n) x = x ∧
      12109835147845019301676517330196308230247241835961139979757038689826321711064512916079344027188920596197205606325430103733546960310243793599729870157781051232845849165163049505078725523546304616427196589840701915927715913134239070140232730183451431077231379179506122810536471739158406227247251048664176894 ≤
        sumPopcountSyracuse (oddSteps p n) x ∧
      1118494650221743354185969170462941822990317800090199503328550293844143557909773990248458868429524596722263588763906119231428659945608235621148993580261522330142206560962163323470958722296941723117574611248066634924995223093611655180767897852587718699178818384657704882685420057597081009919390857631864397 ≤
        sumOnesRuns (oddSteps p n) x ∧
      14021914381715285507204388487595725319233648441639214713402886904009425139127330744933977294639802795596764386271550646428317532990808603115476691761641217216979404296504583637459576922000984292705174998762918007916302636260697870688690529686101657036794228523638668517463283066393944052602080161611152193 ≤
        sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x ∧
      10991340490392598787895060000248186690457341675590853148466611121631909144817464585305845842806855929469160333830504234979029923934930920940995041120555582294358843391473629319509771515929448243589212232550282226659217873536114383556838759835485324835109652165253260251580659749165662599048236330631239155 ≤
        sumMul3Carries (oddSteps p n) x) ∧
    (evenFallSumCircuits cs ≤ circuitOnesRunsSum cs n) ∧
    (∃ d a, 1 ≤ a ∧ (iterShortcut d n) % 2 = 1 ∧
      62138591678985741899220509470163434610573211116122194629363905213563530994987443902692159357195810929014643820217006623968258885867124201174944087792306796119011475609009073526164373460941206839865256180448146384721956838533980843375994325143762149954378799147650271260301114310948944995521714312881356 ≤
        addCarries (3 * iterSyracuse (a - 1) (iterShortcut d n)) 1) := by
  obtain ⟨hA_c, _, _⟩ :=
    simons_de_weger_18_circuits_centillion_bound cs n hne hm18 hn hv hsc hnontriv
  rw [hodd_eq] at hA_c
  obtain ⟨x, hxodd, hx134, hsy_eq, _, hpop, hruns, hcar, hmul3⟩ :=
    nontrivial_cycle_19_3_popcount_22_3_carry_c62 n p hn hp hcyc hnontriv
  let A_cent : Nat :=
    1912079233870266205527871157399417088986406605678074733645848214183103428062817828854633267450882199399558779946120542694770572680564809515746821603860165984133555131341534132380851398454679676277978408922216091988586723126458800548457799502650225959562849344132545706926811327235537825354829112946975299
  let P_cent : Nat :=
    12109835147845019301676517330196308230247241835961139979757038689826321711064512916079344027188920596197205606325430103733546960310243793599729870157781051232845849165163049505078725523546304616427196589840701915927715913134239070140232730183451431077231379179506122810536471739158406227247251048664176894
  let R_cent : Nat :=
    1118494650221743354185969170462941822990317800090199503328550293844143557909773990248458868429524596722263588763906119231428659945608235621148993580261522330142206560962163323470958722296941723117574611248066634924995223093611655180767897852587718699178818384657704882685420057597081009919390857631864397
  let C_cent : Nat :=
    14021914381715285507204388487595725319233648441639214713402886904009425139127330744933977294639802795596764386271550646428317532990808603115476691761641217216979404296504583637459576922000984292705174998762918007916302636260697870688690529686101657036794228523638668517463283066393944052602080161611152193
  let M_cent : Nat :=
    10991340490392598787895060000248186690457341675590853148466611121631909144817464585305845842806855929469160333830504234979029923934930920940995041120555582294358843391473629319509771515929448243589212232550282226659217873536114383556838759835485324835109652165253260251580659749165662599048236330631239155
  have hpop_num : 3 * (P_cent - 1) < 19 * A_cent + 1 := by decide
  have hpop_lo : P_cent ≤ sumPopcountSyracuse (oddSteps p n) x := by
    have hm := Nat.add_le_add_right (Nat.mul_le_mul_left 19 hA_c) 1
    have hlt := Nat.lt_of_lt_of_le hpop_num (Nat.le_trans hm hpop)
    exact Nat.lt_of_mul_lt_mul_left hlt |> Nat.le_of_pred_lt
  have hruns_num :
      72722580972698292428980549124384 * (R_cent - 1) <
        42539982824686363684718967392189 * A_cent + 1 := by
    decide
  have hruns_lo : R_cent ≤ sumOnesRuns (oddSteps p n) x := by
    have hm := Nat.add_le_add_right (Nat.mul_le_mul_left 42539982824686363684718967392189 hA_c) 1
    have hlt := Nat.lt_of_lt_of_le hruns_num (Nat.le_trans hm hruns)
    exact Nat.lt_of_mul_lt_mul_left hlt |> Nat.le_of_pred_lt
  have hcar_num : 3 * (C_cent - 1) < 22 * A_cent + 1 := by decide
  have hcar_lo : C_cent ≤ sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x := by
    have hm := Nat.add_le_add_right (Nat.mul_le_mul_left 22 hA_c) 1
    have hlt := Nat.lt_of_lt_of_le hcar_num (Nat.le_trans hm hcar)
    exact Nat.lt_of_mul_lt_mul_left hlt |> Nat.le_of_pred_lt
  have hmul3_num : 30537 * (M_cent - 1) < 175538 * A_cent + 10180 := by decide
  have hmul3_lo : M_cent ≤ sumMul3Carries (oddSteps p n) x := by
    have hm := Nat.add_le_add_right (Nat.mul_le_mul_left 175538 hA_c) 10180
    have hlt := Nat.lt_of_lt_of_le hmul3_num (Nat.le_trans hm hmul3)
    exact Nat.lt_of_mul_lt_mul_left hlt |> Nat.le_of_pred_lt
  have hruns_sum := m_circuit_cycle_evenFall_le_onesRuns_sum cs n hv hsc
  have hcrest_vtx := m_le_18_exists_crest_c62_centillion_avalanche cs n hne hm18 hn hv hsc hnontriv
  exact ⟨⟨x, hxodd, hx134, hsy_eq, hpop_lo, hruns_lo, hcar_lo, hmul3_lo⟩, hruns_sum, hcrest_vtx⟩

/-- Master Phase 34 Unconditional Cycle Obstruction Synthesis:
    upgrades `master_phase33_cycle_obstructions` across Phases 1–34 (`138` modules):
    1. Every iterate obeys **`134,217,729 ≤ T^j(n)`**, **`3 ∤ T^j(n)`**, and exact `{2, 3, 6^⊥}` drift splitting;
    2. Global period **`40,328 ≤ p`** (`15,601 ≤ oddSteps ∧ 24,727 ≤ evenSteps`),
       **`1,647×`-tighter two-sided `(c[62], 48400/30537)` convergent pinch** (`width < 3.782 × 10⁻⁹`),
       Hamming weight `10 ≤ popcount`, **`6*o + 1`** pop / **`7*o + 1`** carry milestones, and
       **`98,807` pop / `9,126` runs / `114,408` total carries / `89,681` pure `×3` carries** globally;
    3. Doubled Simons–de Weger `2^27` circuit bounds `m ≤ 8,300` (`40,328`), `m ≤ 2,442` (`122,703`),
       `m ≤ 1,466` (`205,078`), `m ≤ 491` (`492,531`), `m ≤ 18` Centillion (`4.942e303`);
    4. Universal `m`-circuit trough `v₂` locking, peak popcount conservation,
       crest `+1` carry conservation, closed-orbit pure `×3`-carry conservation, and
       closed-orbit **`evenFallSumCircuits cs ≤ circuitOnesRunsSum cs n`** conservation. -/
theorem master_phase34_cycle_obstructions (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    (∀ j, 134217729 ≤ iterCollatz j n ∧ (iterCollatz j n) % 3 ≠ 0 ∧
      val2 (collatzDrift p (iterCollatz j n)) = val2 (iterCollatz j n) ∧
      val3 (collatzDrift p (iterCollatz j n)) = 0 ∧
      coprime6Part (collatzDrift p (iterCollatz j n)) =
        oddPart (collatzDrift p (iterCollatz j n))) ∧
    (15601 ≤ oddSteps p n ∧ 24727 ≤ evenSteps p n ∧ 40328 ≤ p ∧
      115262563797384656113699516516573 * oddSteps p n + 1 ≤
        72722580972698292428980549124384 * evenSteps p n ∧
      30537 * evenSteps p n + 1 ≤ 48400 * oddSteps p n) ∧
    (∃ k, (iterCollatz k n) % 2 = 1 ∧ 10 ≤ popcount (iterCollatz k n)) ∧
    (∃ x, x % 2 = 1 ∧ 134217729 ≤ x ∧
      iterSyracuse (oddSteps p n) x = x ∧
      98807 ≤ sumPopcountSyracuse (oddSteps p n) x ∧
      9126 ≤ sumOnesRuns (oddSteps p n) x ∧
      114408 ≤ sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x ∧
      89681 ≤ sumMul3Carries (oddSteps p n) x) ∧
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
      circuitMul3CarriesSum cs n + evenFallSumCircuits cs = circuitPopcountSum cs n ∧
      evenFallSumCircuits cs ≤ circuitOnesRunsSum cs n) := by
  have h32 := master_phase32_cycle_obstructions n p hn hp hcyc hnontriv
  have h33 := master_phase33_cycle_obstructions n p hn hp hcyc hnontriv
  have hper := nontrivial_cycle_min_period_40328 n p hn hp hcyc hnontriv
  have hslope62 := cycle_c62_even_odd_slope n p hn hp hcyc
  have hupper := nontrivial_cycle_30537_48400_upper_slope n p hn hp hcyc hnontriv
  have h19 := syracuse_cycle_19_3_global_carry_and_pure_mul3_floors n p hn hp hcyc hnontriv
  refine ⟨h33.1, ⟨hper.1, hper.2.1, hper.2.2, hslope62, hupper⟩, h32.2.2.1, h19,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro cs hne hm hv hsc
    exact (simons_de_weger_8300_circuits_bound cs n hne hm hn hv hsc hnontriv).2.2
  · intro cs hne hm hv hsc
    exact (simons_de_weger_2442_circuits_122k_bound cs n hne hm hn hv hsc hnontriv).2.2
  · intro cs hne hm hv hsc
    exact (simons_de_weger_1466_circuits_205k_bound cs n hne hm hn hv hsc hnontriv).2.2
  · intro cs hne hm hv hsc
    exact (simons_de_weger_491_circuits_492k_bound cs n hne hm hn hv hsc hnontriv).2.2
  · intro cs hne hm hv hsc
    exact (simons_de_weger_18_circuits_centillion_bound cs n hne hm hn hv hsc hnontriv).2.2
  · intro cs hv hsc
    have h32_c := h32.2.2.2.2.2.2.2.2.2 cs hv hsc
    exact ⟨h32_c.1, h32_c.2.1, h32_c.2.2.1, h32_c.2.2.2,
      m_circuit_cycle_evenFall_le_onesRuns_sum cs n hv hsc⟩

end CollatzLean
