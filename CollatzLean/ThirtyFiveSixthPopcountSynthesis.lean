import CollatzLean.HigherConvergentC46C51
import CollatzLean.SixAdicBorelEigenbasis
import CollatzLean.CircuitInternalCarries
import CollatzLean.SyracuseThirtyFiveSixthAutomaton
import CollatzLean.ElevenHalfPopcountThirteenHalfCarry

namespace CollatzLean

/-!
# Phase 32E: **`35/6`** Popcount, **`c[50]`** Runs, **`41/6`** (`102k` / `1.302M` / `1.3065e304`) Carry, & Pure **`×3`**-Carry Synthesis

Unifies Phases 32A–32D with Phase 31E (`ElevenHalfPopcountThirteenHalfCarry.lean`) via periodic
9-lag `{1, 3, 5, 6, 7, 8, 9, 10, 11}` cancellation AND our unconditional upper halving-slope
theorem `nontrivial_cycle_upper_even_odd_slope` (`306 * e + 1 ≤ 485 * o`):

1. **Cycle-Averaged **`35/6`** Popcount, **`c[50]`** Runs, **`41/6`** Total Carries, & **`803/153`** Pure `×3` Carries
   (`nontrivial_cycle_35_6_popcount_41_6_carry_c50`):**
   every nontrivial Collatz cycle `(n, p)` rotates to an odd vertex `x ≥ 67,108,865` satisfying:
   * **`35 * oddSteps p n + 1 ≤ 6 * sumPopcountSyracuse (oddSteps p n) x`** (`5.8333×`!)
   * **`102,610,411,471,154,366,327,377,529 * oddSteps p n + 1 ≤ 175,413,657,020,157,229,319,631,761 * sumOnesRuns (oddSteps p n) x`**
   * **`41 * oddSteps p n + 1 ≤ 6 * (sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x)`** (`6.8333×`!)
   * **`803 * oddSteps p n + 26 ≤ 153 * sumMul3Carries (oddSteps p n) x`** (**first-ever pure `×3`-carry floor alone!**).
2. **Breaking the `100,000` Global Carry Barrier (`syracuse_cycle_over_100k_carries_and_pure_mul3_floor`):**
   every nontrivial Collatz cycle (`14,936 ≤ oddSteps p n`) requires at least **`87,127`** Syracuse
   bits, **`8,737`** `1`-bit runs, **`102,063`** combined carries plus halvings (`> 100k`!), and
   **`78,390`** pure internal `×3` multiplication carries alone!
3. **Simons–de Weger Circuit Tiers (`circuit_tiers_35_6_carry_and_pure_mul3_floors`):**
   * `m ≤ 4,150`: **`91,006`** pop / **`9,126`** runs / **`106,607`** total carries / **`81,880`** pure `×3`
   * `m ≤ 1,221`: **`276,897`** pop / **`27,767`** runs / **`324,365`** total carries / **`249,130`** pure `×3`
   * `m ≤ 733`: **`462,788`** pop / **`46,408`** runs / **`542,123`** total carries / **`416,380`** pure `×3`
   * `m ≤ 245`: **`1,111,466`** pop / **`111,457`** runs / **`1,302,003`** total carries / **`1,000,009`** pure `×3` (`> 1.30M` total & `> 1.00M` pure `×3`!).
4. **`m ≤ 18` Centillion (`1.306587 × 10³⁰⁴` total & `1.003529 × 10³⁰⁴` pure `×3`) & Single-Crest `c[50]` Floor
   (`m_le_18_cycle_c50_centillion_and_pure_mul3_floor`) and Master Phase 32 Theorem (`master_phase32_cycle_obstructions`).**
-/

private theorem oddPart_of_odd_32e (y : Nat) (hy : y % 2 = 1) : oddPart y = y := by
  rw [oddPart]
  split <;> omega

private theorem iterSyracuse_mod_period_32e (o x : Nat) (_ho : 1 ≤ o) (hcyc : iterSyracuse o x = x) :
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

private theorem val2_halving_iterCollatz_32e :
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

private theorem syracuseStep_iterCollatz_32e (y : Nat) (hy : y % 2 = 1) :
    iterCollatz (1 + val2 (3 * y + 1)) y = syracuseStep y := by
  have hstep : collatzStep y = 3 * y + 1 := by unfold collatzStep; simp [hy]
  rw [iterCollatz_add]
  change iterCollatz (val2 (3 * y + 1)) (collatzStep y) = oddPart (3 * y + 1)
  rw [hstep]
  exact val2_halving_iterCollatz_32e (3 * y + 1) (by omega)

private theorem iterSyracuse_embeds_collatz_32e (i x : Nat) (_hx_pos : 1 ≤ x) (hx_odd : x % 2 = 1) :
    ∃ d, iterCollatz d x = iterSyracuse i x := by
  induction i with
  | zero => exact ⟨0, rfl⟩
  | succ i ih =>
    obtain ⟨d, hd⟩ := ih
    have hstep := syracuseStep_iterCollatz_32e (iterSyracuse i x) (iterSyracuse_odd i x hx_odd)
    refine ⟨d + (1 + val2 (3 * iterSyracuse i x + 1)), ?_⟩
    rw [iterCollatz_add, hd, hstep]
    exact (iterSyracuse_add i 1 x).symm

private theorem sumBelow_mono_32e (f g : Nat → Nat) (n : Nat) (h : ∀ i, i < n → f i ≤ g i) :
    sumBelow f n ≤ sumBelow g n := by
  induction n with
  | zero => simp [sumBelow]
  | succ n ih =>
    simp only [sumBelow]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h n (Nat.lt_succ_self n)
    omega

private theorem sumBelow_add_32e (f g : Nat → Nat) (n : Nat) :
    sumBelow (fun i => f i + g i) n = sumBelow f n + sumBelow g n := by
  induction n with
  | zero => simp [sumBelow]
  | succ n ih =>
    simp only [sumBelow]
    rw [ih]
    omega

private theorem sumBelow_const_32e (c n : Nat) :
    sumBelow (fun _ => c) n = c * n := by
  induction n with
  | zero => simp [sumBelow]
  | succ n ih =>
    simp only [sumBelow]
    rw [ih, Nat.mul_succ, Nat.add_comm]

private theorem sumBelow_le_add_bump_32e (f g : Nat → Nat) (n i0 B : Nat)
    (hi0 : i0 < n) (hle : ∀ i, i < n → f i ≤ g i) (hbump : f i0 + B ≤ g i0) :
    sumBelow f n + B ≤ sumBelow g n := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumBelow]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi0) with heq | hlt
    · subst heq
      have h1 := sumBelow_mono_32e f g _ (fun i hi => hle i (Nat.lt_succ_of_lt hi))
      omega
    · have h1 := ih hlt (fun i hi => hle i (Nat.lt_succ_of_lt hi))
      have h2 := hle n (Nat.lt_succ_self n)
      omega

private theorem sumBelow_shift1_periodic_32e (f : Nat → Nat) (o : Nat) (hper : f o = f 0) :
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

private theorem sumBelow_shift_k_periodic_32e (f : Nat → Nat) (o k : Nat)
    (hper : ∀ i, f (i + o) = f i) :
    sumBelow (fun i => f (i + k)) o = sumBelow f o := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hper' : f (o + k) = f (0 + k) := by
      rw [Nat.add_comm o k, Nat.zero_add]
      exact hper k
    have hs := sumBelow_shift1_periodic_32e (fun i => f (i + k)) o hper'
    have hfun : (fun i => f (i + (k + 1))) = (fun i => f (i + 1 + k)) := by
      funext i
      congr 1
      omega
    rw [hfun, hs, ih]

/-- Total 9-lag `(35/6)` credits issued backward from a Syracuse vertex of Hamming weight `p`. -/
def issuedCredit35_6 (p : Nat) : Nat :=
  creditLag35_6 1 p + creditLag35_6 3 p + creditLag35_6 5 p + creditLag35_6 6 p +
    creditLag35_6 7 p + creditLag35_6 8 p + creditLag35_6 9 p + creditLag35_6 10 p +
    creditLag35_6 11 p

private theorem sumSyracuseCredits35_6_eq_nine_lags_32e (z : Nat) :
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

private theorem odd_ge3_popcount_ge2_32e (z : Nat) (hodd : z % 2 = 1) (hz : 3 ≤ z) :
    2 ≤ popcount z := by
  have hne : z / 2 ≠ 0 := by omega
  have hp_nz : popcount (z / 2) ≠ 0 := by
    intro hp
    have := (popcount_eq_zero_iff (z / 2)).mp hp
    exact hne this
  rw [popcount_step z (by omega), hodd]
  omega

private theorem issuedCredit35_6_eq_of_ge16_32e (p : Nat) (hp : 16 ≤ p) :
    issuedCredit35_6 p = 35 := by
  have hif : (if 16 ≤ p then 16 else p) = 16 := by split <;> omega
  have heq : issuedCredit35_6 p = issuedCredit35_6 16 := by
    unfold issuedCredit35_6 creditLag35_6
    rw [hif]
    rfl
  have h16 : issuedCredit35_6 16 = 35 := by decide
  omega

private theorem issuedCredit35_6_le_surplus_32e (p : Nat) (hp2 : 2 ≤ p) :
    35 + issuedCredit35_6 p ≤ 6 * p + (35 - 6 * p) := by
  rcases Nat.lt_or_ge p 16 with hlt16 | hge16
  · rcases (show p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨
        p = 9 ∨ p = 10 ∨ p = 11 ∨ p = 12 ∨ p = 13 ∨ p = 14 ∨ p = 15 by omega) with
      h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    · subst h
      decide
  · have h35 := issuedCredit35_6_eq_of_ge16_32e p hge16
    omega

private theorem bonus_at_ten_35_6_32e (z : Nat) (hp10 : 10 ≤ popcount z) :
    35 + issuedCredit35_6 (popcount z) + 1 ≤ 6 * popcount z + sumSyracuseCredits35_6 z := by
  have hsurp : 35 + issuedCredit35_6 (popcount z) + 1 ≤ 6 * popcount z := by
    rcases Nat.lt_or_ge (popcount z) 16 with hlt16 | hge16
    · rcases (show popcount z = 10 ∨ popcount z = 11 ∨ popcount z = 12 ∨
          popcount z = 13 ∨ popcount z = 14 ∨ popcount z = 15 by omega) with
        hp | hp | hp | hp | hp | hp <;>
      · rw [hp]
        decide
    · have h35 := issuedCredit35_6_eq_of_ge16_32e (popcount z) hge16
      omega
  omega

private theorem pointwise_thirty_five_sixth_32e (z : Nat) (hz : 67108865 ≤ z) (hodd : z % 2 = 1) :
    35 + issuedCredit35_6 (popcount z) ≤ 6 * popcount z + sumSyracuseCredits35_6 z := by
  have hcov := odd_ge_67m_syracuse_35_6_credit_cover z hodd hz
  have hsurp := issuedCredit35_6_le_surplus_32e (popcount z)
    (odd_ge3_popcount_ge2_32e z hodd (by omega))
  omega

private theorem amortized_thirty_five_sixth_popcount_32e (o x p : Nat) (ho : 1 ≤ o) (hp : 1 ≤ p)
    (hx_pos : 1 ≤ x) (hx_odd : x % 2 = 1)
    (hcyc_syr : iterSyracuse o x = x)
    (hcyc_col : iterCollatz p x = x)
    (hx_nontriv : ¬ (x = 1 ∨ x = 2 ∨ x = 4)) :
    35 * o + 1 ≤ 6 * sumPopcountSyracuse o x := by
  have hall_67m : ∀ i, 67108865 ≤ iterSyracuse i x := by
    intro i
    obtain ⟨d, hd⟩ := iterSyracuse_embeds_collatz_32e i x hx_pos hx_odd
    rw [← hd]
    exact nontrivial_cycle_all_ge_67108865 x p hx_pos hp hcyc_col hx_nontriv d
  obtain ⟨k0, hk0_odd, hk0_pop⟩ :=
    (master_phase31_cycle_obstructions x p hx_pos hp hcyc_col hx_nontriv).2.2.1
  have hmod_i0 : ∃ i0, i0 < o ∧ 10 ≤ popcount (iterSyracuse i0 x) := by
    have hcomm := oddPart_iterCollatz_eq_iterSyracuse k0 x hx_pos
    rw [oddPart_of_odd_32e _ hk0_odd, oddPart_of_odd_32e x hx_odd] at hcomm
    let m0 := oddSteps k0 x
    have hm_eq := (iterSyracuse_mod_period_32e o x ho hcyc_syr m0).2
    refine ⟨m0 % o, Nat.mod_lt m0 ho, ?_⟩
    rw [← hm_eq, ← hcomm]
    exact hk0_pop
  obtain ⟨i0, hi0_lt, hi0_pop⟩ := hmod_i0
  let g : Nat → Nat := fun i => 35 + issuedCredit35_6 (popcount (iterSyracuse i x))
  let h : Nat → Nat := fun i => 6 * popcount (iterSyracuse i x) + sumSyracuseCredits35_6 (iterSyracuse i x)
  have hle : ∀ i, i < o → g i ≤ h i := fun i _ =>
    pointwise_thirty_five_sixth_32e (iterSyracuse i x) (hall_67m i) (iterSyracuse_odd i x hx_odd)
  have hbump : g i0 + 1 ≤ h i0 := bonus_at_ten_35_6_32e (iterSyracuse i0 x) hi0_pop
  have hsum := sumBelow_le_add_bump_32e g h o i0 1 hi0_lt hle hbump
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
    apply sumBelow_shift_k_periodic_32e (fun i => creditLag35_6 k (popcount (iterSyracuse i x))) o k
    intro i
    rw [(iterSyracuse_mod_period_32e o x ho hcyc_syr i).1]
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
        exact sumSyracuseCredits35_6_eq_nine_lags_32e (iterSyracuse i x)
      rw [hfn]
      simp only [sumBelow_add_32e]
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
    simp only [sumBelow_add_32e]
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
  simp only [sumBelow_add_32e, sumBelow_const_32e] at hsum
  rw [hsix_pop, hcred_eq] at hsum
  omega

/-- Rational **`(35/6)`** Popcount, **`c[50]`** Runs, **`(41/6)`** Total Carries, &
    **`(803/153)`** Pure `×3`-Carry Cycle Law Above `2^26`:
    every nontrivial cycle `(n, p)` rotates to an odd vertex `x ≥ 67,108,865` satisfying:
    1. **`35 * oddSteps p n + 1 ≤ 6 * sumPopcountSyracuse (oddSteps p n) x`**
    2. **`102,610,411,471,154,366,327,377,529 * oddSteps p n + 1 ≤ 175,413,657,020,157,229,319,631,761 * sumOnesRuns (oddSteps p n) x`**
    3. **`41 * oddSteps p n + 1 ≤ 6 * (sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x)`**
    4. **`803 * oddSteps p n + 26 ≤ 153 * sumMul3Carries (oddSteps p n) x`**. -/
theorem nontrivial_cycle_35_6_popcount_41_6_carry_c50 (n p : Nat)
    (hn : 1 ≤ n) (hp : 1 ≤ p) (hcyc : iterCollatz p n = n)
    (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    ∃ x, x % 2 = 1 ∧ 67108865 ≤ x ∧
      iterSyracuse (oddSteps p n) x = x ∧
      sumSyracuseVal (oddSteps p n) x = evenSteps p n ∧
      35 * oddSteps p n + 1 ≤ 6 * sumPopcountSyracuse (oddSteps p n) x ∧
      102610411471154366327377529 * oddSteps p n + 1 ≤
        175413657020157229319631761 * sumOnesRuns (oddSteps p n) x ∧
      41 * oddSteps p n + 1 ≤
        6 * (sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x) ∧
      803 * oddSteps p n + 26 ≤ 153 * sumMul3Carries (oddSteps p n) x := by
  obtain ⟨x, hxodd, hx67, hsy_eq, hval_eq, hruns_c50, _⟩ :=
    nontrivial_cycle_runs_c50_bound n p hn hp hcyc hnontriv
  have hodd_pos : 1 ≤ oddSteps p n := cycle_has_odd_step n p hn hp hcyc
  have hc_emb : ∃ d, 1 ≤ d ∧ iterCollatz d x = iterSyracuse (oddSteps p n) x := by
    have h1 := syracuseStep_iterCollatz_32e x hxodd
    have hs_pos : 1 ≤ syracuseStep x := oddPart_pos (3 * x + 1) (by omega)
    have hs_odd : syracuseStep x % 2 = 1 := oddPart_odd (3 * x + 1) (by omega)
    obtain ⟨d2, hd2⟩ :=
      iterSyracuse_embeds_collatz_32e (oddSteps p n - 1) (syracuseStep x) hs_pos hs_odd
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
  have hpop35 := amortized_thirty_five_sixth_popcount_32e (oddSteps p n) x d_emb
    hodd_pos hd_pos (by omega) hxodd hsy_eq hcol_cyc hx_nontriv
  have hcons := syracuse_cycle_carry_conservation (oddSteps p n) x hsy_eq
  have hcar41 :
      41 * oddSteps p n + 1 ≤
        6 * (sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x) := by
    omega
  have hupper := nontrivial_cycle_upper_even_odd_slope n p hn hp hcyc hnontriv
  have hmul3 : 803 * oddSteps p n + 26 ≤ 153 * sumMul3Carries (oddSteps p n) x := by
    omega
  exact ⟨x, hxodd, hx67, hsy_eq, hval_eq, hpop35, hruns_c50, hcar41, hmul3⟩

/-- Global Unconditional **`> 100,000`** Carry Barrier Break (`14,936 ≤ oddSteps p n`):
    every nontrivial Collatz cycle in `ℕ` requires at least **`87,127`** Syracuse odd-step bits,
    **`8,737`** maximal `1`-bit runs, **`102,063`** combined carries plus halvings (`> 100,000`!),
    and **`78,390`** pure internal `×3` multiplication carries alone! -/
theorem syracuse_cycle_over_100k_carries_and_pure_mul3_floor (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    ∃ x, x % 2 = 1 ∧ 67108865 ≤ x ∧
      iterSyracuse (oddSteps p n) x = x ∧
      87127 ≤ sumPopcountSyracuse (oddSteps p n) x ∧
      8737 ≤ sumOnesRuns (oddSteps p n) x ∧
      102063 ≤ sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x ∧
      78390 ≤ sumMul3Carries (oddSteps p n) x := by
  have ho_ge : 14936 ≤ oddSteps p n :=
    (nontrivial_cycle_min_period_38609 n p hn hp hcyc hnontriv).1
  obtain ⟨x, hxodd, hx67, hsy_eq, _, hpop, hruns, hcar, hmul3⟩ :=
    nontrivial_cycle_35_6_popcount_41_6_carry_c50 n p hn hp hcyc hnontriv
  have hruns_num :
      175413657020157229319631761 * 8736 < 102610411471154366327377529 * 14936 + 1 := by
    decide
  have hruns_lo : 8737 ≤ sumOnesRuns (oddSteps p n) x := by
    have hm := Nat.add_le_add_right (Nat.mul_le_mul_left 102610411471154366327377529 ho_ge) 1
    have hlt := Nat.lt_of_lt_of_le hruns_num (Nat.le_trans hm hruns)
    exact Nat.lt_of_mul_lt_mul_left hlt
  exact ⟨x, hxodd, hx67, hsy_eq, by omega, hruns_lo, by omega, by omega⟩

/-- Simons–de Weger Circuit Tiers (`4,150 / 1,221 / 733 / 245`) `(35/6)`, `(41/6)` & Pure `×3` Floors:
    * `m ≤ 4,150`: **`91,006`** pop / **`9,126`** runs / **`106,607`** total / **`81,880`** pure `×3`
    * `m ≤ 1,221`: **`276,897`** pop / **`27,767`** runs / **`324,365`** total / **`249,130`** pure `×3`
    * `m ≤ 733`: **`462,788`** pop / **`46,408`** runs / **`542,123`** total / **`416,380`** pure `×3`
    * `m ≤ 245`: **`1,111,466`** pop / **`111,457`** runs / **`1,302,003`** total / **`1,000,009`** pure `×3`! -/
theorem circuit_tiers_35_6_carry_and_pure_mul3_floors
    (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4))
    (cs : List (Nat × Nat)) (hne : cs ≠ [])
    (hv : ValidCircuits cs n) (hsc : iterShortcut (totalStepsCircuits cs) n = n)
    (hodd_eq : totalOddCircuits cs = oddSteps p n) :
    (cs.length ≤ 4150 → ∃ x, x % 2 = 1 ∧ 67108865 ≤ x ∧ iterSyracuse (oddSteps p n) x = x ∧
      91006 ≤ sumPopcountSyracuse (oddSteps p n) x ∧
      9126 ≤ sumOnesRuns (oddSteps p n) x ∧
      106607 ≤ sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x ∧
      81880 ≤ sumMul3Carries (oddSteps p n) x) ∧
    (cs.length ≤ 1221 → ∃ x, x % 2 = 1 ∧ 67108865 ≤ x ∧ iterSyracuse (oddSteps p n) x = x ∧
      276897 ≤ sumPopcountSyracuse (oddSteps p n) x ∧
      27767 ≤ sumOnesRuns (oddSteps p n) x ∧
      324365 ≤ sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x ∧
      249130 ≤ sumMul3Carries (oddSteps p n) x) ∧
    (cs.length ≤ 733 → ∃ x, x % 2 = 1 ∧ 67108865 ≤ x ∧ iterSyracuse (oddSteps p n) x = x ∧
      462788 ≤ sumPopcountSyracuse (oddSteps p n) x ∧
      46408 ≤ sumOnesRuns (oddSteps p n) x ∧
      542123 ≤ sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x ∧
      416380 ≤ sumMul3Carries (oddSteps p n) x) ∧
    (cs.length ≤ 245 → ∃ x, x % 2 = 1 ∧ 67108865 ≤ x ∧ iterSyracuse (oddSteps p n) x = x ∧
      1111466 ≤ sumPopcountSyracuse (oddSteps p n) x ∧
      111457 ≤ sumOnesRuns (oddSteps p n) x ∧
      1302003 ≤ sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x ∧
      1000009 ≤ sumMul3Carries (oddSteps p n) x) := by
  obtain ⟨x, hxodd, hx67, hsy_eq, _, hpop, hruns, hcar, hmul3⟩ :=
    nontrivial_cycle_35_6_popcount_41_6_carry_c50 n p hn hp hcyc hnontriv
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hm
    have ho := (simons_de_weger_4150_circuits_bound cs n hne hm hn hv hsc hnontriv).1
    rw [hodd_eq] at ho
    have hr_num :
        175413657020157229319631761 * 9125 < 102610411471154366327377529 * 15601 + 1 := by decide
    have hm_r := Nat.add_le_add_right (Nat.mul_le_mul_left 102610411471154366327377529 ho) 1
    have hruns_lo : 9126 ≤ sumOnesRuns (oddSteps p n) x :=
      Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le hr_num (Nat.le_trans hm_r hruns))
    exact ⟨x, hxodd, hx67, hsy_eq, by omega, hruns_lo, by omega, by omega⟩
  · intro hm
    have ho := (simons_de_weger_1221_circuits_122k_bound cs n hne hm hn hv hsc hnontriv).1
    rw [hodd_eq] at ho
    have hr_num :
        175413657020157229319631761 * 27766 < 102610411471154366327377529 * 47468 + 1 := by decide
    have hm_r := Nat.add_le_add_right (Nat.mul_le_mul_left 102610411471154366327377529 ho) 1
    have hruns_lo : 27767 ≤ sumOnesRuns (oddSteps p n) x :=
      Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le hr_num (Nat.le_trans hm_r hruns))
    exact ⟨x, hxodd, hx67, hsy_eq, by omega, hruns_lo, by omega, by omega⟩
  · intro hm
    have ho := (simons_de_weger_733_circuits_205k_bound cs n hne hm hn hv hsc hnontriv).1
    rw [hodd_eq] at ho
    have hr_num :
        175413657020157229319631761 * 46407 < 102610411471154366327377529 * 79335 + 1 := by decide
    have hm_r := Nat.add_le_add_right (Nat.mul_le_mul_left 102610411471154366327377529 ho) 1
    have hruns_lo : 46408 ≤ sumOnesRuns (oddSteps p n) x :=
      Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le hr_num (Nat.le_trans hm_r hruns))
    exact ⟨x, hxodd, hx67, hsy_eq, by omega, hruns_lo, by omega, by omega⟩
  · intro hm
    have ho := (simons_de_weger_245_circuits_492k_bound cs n hne hm hn hv hsc hnontriv).1
    rw [hodd_eq] at ho
    have hr_num :
        175413657020157229319631761 * 111456 < 102610411471154366327377529 * 190537 + 1 := by decide
    have hm_r := Nat.add_le_add_right (Nat.mul_le_mul_left 102610411471154366327377529 ho) 1
    have hruns_lo : 111457 ≤ sumOnesRuns (oddSteps p n) x :=
      Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le hr_num (Nat.le_trans hm_r hruns))
    exact ⟨x, hxodd, hx67, hsy_eq, by omega, hruns_lo, by omega, by omega⟩

/-- Simons–de Weger `m ≤ 18` **`41/6`-Centillion (`1.306587 × 10³⁰⁴`)** Combined Carry,
    **`1.003529 × 10³⁰⁴`** Pure `×3` Carry, **`35/6`** Popcount, `c[50]` Runs, &
    Single-Crest **`c[50]` `6.213859 × 10³⁰¹`** `+1`-Carry Avalanche Floor. -/
theorem m_le_18_cycle_c50_centillion_and_pure_mul3_floor
    (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4))
    (cs : List (Nat × Nat)) (hne : cs ≠ []) (hm18 : cs.length ≤ 18)
    (hv : ValidCircuits cs n) (hsc : iterShortcut (totalStepsCircuits cs) n = n)
    (hodd_eq : totalOddCircuits cs = oddSteps p n) :
    (∃ x, x % 2 = 1 ∧ 67108865 ≤ x ∧
      iterSyracuse (oddSteps p n) x = x ∧
      11153795530909886198912581751496599685754038533122102612934114582734769997033104001652027393463479496497426216352369832386161673969961388841856459355850968240779071599492282438888299824318964778288207385379593869933422551571009669866003830432126318097449954507439849957073066075540637314569836492190689245 ≤
        sumPopcountSyracuse (oddSteps p n) x ∧
      1118494650221743354185969170462941822990317800090199481190819071163411637576781508627612184988601228569051977863208957847751866391254850202406363567987987614780421080100659361753226244285711602319331003129319602573850797819835780647236253723902911611592464099227080217149935451707216425190110466411871791 ≤
        sumOnesRuns (oddSteps p n) x ∧
      13065874764780152404440452908896016774740445138800177346579962796917873425095921830506660660914361695896984996298490375080932246650526198357603280959711134224912626730833816571269151222773644454566185794301809961922009274697468470414461629934776544057012803851572395663999877402776175139924665605137664544 ≤
        sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x ∧
      10035291665345253353195297643083215179451532708231987000768732784242039560355834748825297475575545138025135296057090168522227254003225764974801946064704008400387220722008182407201461914765410327132135048134245240959706788696381809414454986932210009447901751786525713742890388861242724665097567174486412844 ≤
        sumMul3Carries (oddSteps p n) x) ∧
    (circuitMul3CarriesSum cs n + evenFallSumCircuits cs = circuitPopcountSum cs n) ∧
    (∃ d a, 1 ≤ a ∧ (iterShortcut d n) % 2 = 1 ∧
      62138591678985741899220509470163434610573211116122193399489948397967313198710083812645121388255623809391776547956053213763992577291936122355909087110443756376690060005592186764068124682539533462185055729406644587436155434435321147068680762439050645088470227734837789841663080650400912510561692578437322 ≤
        addCarries (3 * iterSyracuse (a - 1) (iterShortcut d n)) 1) := by
  obtain ⟨hA_c, _, _⟩ :=
    simons_de_weger_18_circuits_centillion_bound cs n hne hm18 hn hv hsc hnontriv
  rw [hodd_eq] at hA_c
  obtain ⟨x, hxodd, hx67, hsy_eq, _, hpop, hruns, hcar, hmul3⟩ :=
    nontrivial_cycle_35_6_popcount_41_6_carry_c50 n p hn hp hcyc hnontriv
  let A_cent : Nat :=
    1912079233870266205527871157399417088986406605678074733645848214183103428062817828854633267450882199399558779946120542694770572680564809515746821603860165984133555131341534132380851398454679676277978408922216091988586723126458800548457799502650225959562849344132545706926811327235537825354829112946975299
  let P_cent : Nat :=
    11153795530909886198912581751496599685754038533122102612934114582734769997033104001652027393463479496497426216352369832386161673969961388841856459355850968240779071599492282438888299824318964778288207385379593869933422551571009669866003830432126318097449954507439849957073066075540637314569836492190689245
  let R_cent : Nat :=
    1118494650221743354185969170462941822990317800090199481190819071163411637576781508627612184988601228569051977863208957847751866391254850202406363567987987614780421080100659361753226244285711602319331003129319602573850797819835780647236253723902911611592464099227080217149935451707216425190110466411871791
  let C_cent : Nat :=
    13065874764780152404440452908896016774740445138800177346579962796917873425095921830506660660914361695896984996298490375080932246650526198357603280959711134224912626730833816571269151222773644454566185794301809961922009274697468470414461629934776544057012803851572395663999877402776175139924665605137664544
  let M_cent : Nat :=
    10035291665345253353195297643083215179451532708231987000768732784242039560355834748825297475575545138025135296057090168522227254003225764974801946064704008400387220722008182407201461914765410327132135048134245240959706788696381809414454986932210009447901751786525713742890388861242724665097567174486412844
  have hpop_num : 6 * (P_cent - 1) < 35 * A_cent + 1 := by decide
  have hpop_lo : P_cent ≤ sumPopcountSyracuse (oddSteps p n) x := by
    have hm := Nat.add_le_add_right (Nat.mul_le_mul_left 35 hA_c) 1
    have hlt := Nat.lt_of_lt_of_le hpop_num (Nat.le_trans hm hpop)
    exact Nat.lt_of_mul_lt_mul_left hlt |> Nat.le_of_pred_lt
  have hruns_num :
      175413657020157229319631761 * (R_cent - 1) < 102610411471154366327377529 * A_cent + 1 := by
    decide
  have hruns_lo : R_cent ≤ sumOnesRuns (oddSteps p n) x := by
    have hm := Nat.add_le_add_right (Nat.mul_le_mul_left 102610411471154366327377529 hA_c) 1
    have hlt := Nat.lt_of_lt_of_le hruns_num (Nat.le_trans hm hruns)
    exact Nat.lt_of_mul_lt_mul_left hlt |> Nat.le_of_pred_lt
  have hcar_num : 6 * (C_cent - 1) < 41 * A_cent + 1 := by decide
  have hcar_lo : C_cent ≤ sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x := by
    have hm := Nat.add_le_add_right (Nat.mul_le_mul_left 41 hA_c) 1
    have hlt := Nat.lt_of_lt_of_le hcar_num (Nat.le_trans hm hcar)
    exact Nat.lt_of_mul_lt_mul_left hlt |> Nat.le_of_pred_lt
  have hmul3_num : 153 * (M_cent - 1) < 803 * A_cent + 26 := by decide
  have hmul3_lo : M_cent ≤ sumMul3Carries (oddSteps p n) x := by
    have hm := Nat.add_le_add_right (Nat.mul_le_mul_left 803 hA_c) 26
    have hlt := Nat.lt_of_lt_of_le hmul3_num (Nat.le_trans hm hmul3)
    exact Nat.lt_of_mul_lt_mul_left hlt |> Nat.le_of_pred_lt
  have hmul3_sum := m_circuit_cycle_mul3_carry_sum_eq cs n hv hsc
  have hcrest_vtx := m_le_18_exists_crest_c50_centillion_avalanche cs n hne hm18 hn hv hsc hnontriv
  exact ⟨⟨x, hxodd, hx67, hsy_eq, hpop_lo, hruns_lo, hcar_lo, hmul3_lo⟩, hmul3_sum, hcrest_vtx⟩

/-- Master Phase 32 Unconditional Cycle Obstruction Synthesis:
    upgrades `master_phase31_cycle_obstructions` across Phases 1–32 (`128` modules):
    1. Every iterate obeys **`67,108,865 ≤ T^j(n)`**, **`3 ∤ T^j(n)`**, and exact `{2, 3, 6^⊥}` drift splitting;
    2. Global period **`38,609 ≤ p`** (`14,936 ≤ oddSteps ∧ 23,673 ≤ evenSteps`),
       **two-sided `(c[50], 485/306)` convergent pinch** (`278...290 * o + 1 ≤ 175...761 * e` & `306 * e + 1 ≤ 485 * o`),
       Hamming weight `10 ≤ popcount`, and 9-lag **`(35/6)`** popcount / **`c[50]`** runs / **`(41/6)`**
       combined carries / **`(803/153)`** pure `×3` carries:
       **`87,127` pop / `8,737` runs / `102,063` total carries (`> 100k`!) / `78,390` pure `×3` carries**;
    3. Simons–de Weger `2^26` circuit bounds `m ≤ 4,150` (`40,328`), `m ≤ 1,221` (`122,703`),
       `m ≤ 733` (`205,078`), `m ≤ 245` (`492,531`), `m ≤ 18` Centillion (`4.942e303`);
    4. Universal `m`-circuit trough `v₂` locking, peak popcount conservation,
       crest `+1` carry conservation, and closed-orbit pure `×3`-carry conservation
       (`circuitMul3CarriesSum cs n + evenFallSumCircuits cs = circuitPopcountSum cs n`). -/
theorem master_phase32_cycle_obstructions (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    (∀ j, 67108865 ≤ iterCollatz j n ∧ (iterCollatz j n) % 3 ≠ 0 ∧
      val2 (collatzDrift p (iterCollatz j n)) = val2 (iterCollatz j n) ∧
      val3 (collatzDrift p (iterCollatz j n)) = 0 ∧
      coprime6Part (collatzDrift p (iterCollatz j n)) =
        oddPart (collatzDrift p (iterCollatz j n))) ∧
    (14936 ≤ oddSteps p n ∧ 23673 ≤ evenSteps p n ∧ 38609 ≤ p ∧
      278024068491311595647009290 * oddSteps p n + 1 ≤ 175413657020157229319631761 * evenSteps p n ∧
      306 * evenSteps p n + 1 ≤ 485 * oddSteps p n) ∧
    (∃ k, (iterCollatz k n) % 2 = 1 ∧ 10 ≤ popcount (iterCollatz k n)) ∧
    (∃ x, x % 2 = 1 ∧ 67108865 ≤ x ∧
      iterSyracuse (oddSteps p n) x = x ∧
      87127 ≤ sumPopcountSyracuse (oddSteps p n) x ∧
      8737 ≤ sumOnesRuns (oddSteps p n) x ∧
      102063 ≤ sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x ∧
      78390 ≤ sumMul3Carries (oddSteps p n) x) ∧
    (∀ cs : List (Nat × Nat), cs ≠ [] → cs.length ≤ 4150 → ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n → 40328 ≤ totalCollatzPeriodCircuits cs) ∧
    (∀ cs : List (Nat × Nat), cs ≠ [] → cs.length ≤ 1221 → ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n → 122703 ≤ totalCollatzPeriodCircuits cs) ∧
    (∀ cs : List (Nat × Nat), cs ≠ [] → cs.length ≤ 733 → ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n → 205078 ≤ totalCollatzPeriodCircuits cs) ∧
    (∀ cs : List (Nat × Nat), cs ≠ [] → cs.length ≤ 245 → ValidCircuits cs n →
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
  have h31 := master_phase31_cycle_obstructions n p hn hp hcyc hnontriv
  have hslope50 := cycle_c50_even_odd_slope n p hn hp hcyc
  have hupper := nontrivial_cycle_upper_even_odd_slope n p hn hp hcyc hnontriv
  have h100k := syracuse_cycle_over_100k_carries_and_pure_mul3_floor n p hn hp hcyc hnontriv
  refine ⟨h31.1, ⟨h31.2.1.1, h31.2.1.2.1, h31.2.1.2.2.1, hslope50, hupper⟩, h31.2.2.1, h100k,
    h31.2.2.2.2.1, h31.2.2.2.2.2.1, h31.2.2.2.2.2.2.1, h31.2.2.2.2.2.2.2.1,
    h31.2.2.2.2.2.2.2.2.1, ?_⟩
  intro cs hv hsc
  have h31_c := h31.2.2.2.2.2.2.2.2.2 cs hv hsc
  exact ⟨h31_c.1, h31_c.2.1, h31_c.2.2, m_circuit_cycle_mul3_carry_sum_eq cs n hv hsc⟩

end CollatzLean
