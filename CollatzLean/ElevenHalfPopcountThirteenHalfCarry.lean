import CollatzLean.HigherConvergentC40C45
import CollatzLean.SixAdicBorelLucas
import CollatzLean.CircuitCarryConservation
import CollatzLean.SyracuseLagAutomaton
import CollatzLean.SixtySevenMillionCarrySynthesis

namespace CollatzLean

/-!
# Phase 31E: **`11/2`** Popcount, **`c[44]`** Runs, **`13/2`** (`97k` / `1.238M` / `1.2428e304`) Carry Synthesis & Master Theorem

Unifies Phases 31A–31D with Phase 30E (`SixtySevenMillionCarrySynthesis.lean`) via periodic
7-lag `{1, 2, 3, 5, 8, 9, 11}` cancellation:

1. **Cycle-Averaged **`11/2`** Popcount, **`c[44]`** Runs, & **`13/2`** Carry Law Above `2^26`
   (`nontrivial_cycle_eleven_half_popcount_thirteen_half_carry_c44`):**
   every nontrivial Collatz cycle `(n, p)` rotates to an odd vertex `x ≥ 67,108,865` satisfying:
   * **`11 * oddSteps p n + 1 ≤ 2 * sumPopcountSyracuse (oddSteps p n) x`**
   * **`4,525,464,230,021,698,082,279 * oddSteps p n + 1 ≤ 7,736,332,199,829,210,068,325 * sumOnesRuns (oddSteps p n) x`**
   * **`13 * oddSteps p n + 1 ≤ 2 * (sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x)`**.
2. **Global Unconditional `97k` Carry Floor (`syracuse_cycle_runs_and_carries_97k_floor`):**
   every nontrivial Collatz cycle (`14,936 ≤ oddSteps p n`) requires at least **`82,149`** Syracuse
   bits, **`8,737`** `1`-bit runs, and **`97,085`** combined multiplication carries plus halvings.
3. **Simons–de Weger Circuit Tiers (`circuit_tiers_eleven_half_carry_floors`):**
   * `m ≤ 4,150`: **`85,806`** popcount / **`9,126`** runs / **`101,407`** carries
   * `m ≤ 1,221`: **`261,075`** popcount / **`27,767`** runs / **`308,543`** carries
   * `m ≤ 733`: **`436,343`** popcount / **`46,408`** runs / **`515,678`** carries
   * `m ≤ 245`: **`1,047,954`** popcount / **`111,457`** runs / **`1,238,491`** carries!
4. **`m ≤ 18` **`13/2`**-Centillion (`1.24285 × 10³⁰⁴`) Carry & Single-Crest **`6.2138 × 10³⁰¹`** Floor
   (`m_le_18_cycle_c44_centillion_and_crest_floor`) and Master Phase 31 Theorem
   (`master_phase31_cycle_obstructions`).**
-/

private theorem oddPart_of_odd_31e (y : Nat) (hy : y % 2 = 1) : oddPart y = y := by
  rw [oddPart]
  split <;> omega

private theorem iterSyracuse_mod_period_31e (o x : Nat) (_ho : 1 ≤ o) (hcyc : iterSyracuse o x = x) :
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

private theorem val2_halving_iterCollatz_31e :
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

private theorem syracuseStep_iterCollatz_31e (y : Nat) (hy : y % 2 = 1) :
    iterCollatz (1 + val2 (3 * y + 1)) y = syracuseStep y := by
  have hstep : collatzStep y = 3 * y + 1 := by unfold collatzStep; simp [hy]
  rw [iterCollatz_add]
  change iterCollatz (val2 (3 * y + 1)) (collatzStep y) = oddPart (3 * y + 1)
  rw [hstep]
  exact val2_halving_iterCollatz_31e (3 * y + 1) (by omega)

private theorem iterSyracuse_embeds_collatz_31e (i x : Nat) (_hx_pos : 1 ≤ x) (hx_odd : x % 2 = 1) :
    ∃ d, iterCollatz d x = iterSyracuse i x := by
  induction i with
  | zero => exact ⟨0, rfl⟩
  | succ i ih =>
    obtain ⟨d, hd⟩ := ih
    have hstep := syracuseStep_iterCollatz_31e (iterSyracuse i x) (iterSyracuse_odd i x hx_odd)
    refine ⟨d + (1 + val2 (3 * iterSyracuse i x + 1)), ?_⟩
    rw [iterCollatz_add, hd, hstep]
    exact (iterSyracuse_add i 1 x).symm

private theorem sumBelow_mono_31e (f g : Nat → Nat) (n : Nat) (h : ∀ i, i < n → f i ≤ g i) :
    sumBelow f n ≤ sumBelow g n := by
  induction n with
  | zero => simp [sumBelow]
  | succ n ih =>
    simp only [sumBelow]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h n (Nat.lt_succ_self n)
    omega

private theorem sumBelow_add_31e (f g : Nat → Nat) (n : Nat) :
    sumBelow (fun i => f i + g i) n = sumBelow f n + sumBelow g n := by
  induction n with
  | zero => simp [sumBelow]
  | succ n ih =>
    simp only [sumBelow]
    rw [ih]
    omega

private theorem sumBelow_const_31e (c n : Nat) :
    sumBelow (fun _ => c) n = c * n := by
  induction n with
  | zero => simp [sumBelow]
  | succ n ih =>
    simp only [sumBelow]
    rw [ih, Nat.mul_succ, Nat.add_comm]

private theorem sumBelow_le_add_bump_31e (f g : Nat → Nat) (n i0 B : Nat)
    (hi0 : i0 < n) (hle : ∀ i, i < n → f i ≤ g i) (hbump : f i0 + B ≤ g i0) :
    sumBelow f n + B ≤ sumBelow g n := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumBelow]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi0) with heq | hlt
    · subst heq
      have h1 := sumBelow_mono_31e f g _ (fun i hi => hle i (Nat.lt_succ_of_lt hi))
      omega
    · have h1 := ih hlt (fun i hi => hle i (Nat.lt_succ_of_lt hi))
      have h2 := hle n (Nat.lt_succ_self n)
      omega

private theorem sumBelow_shift1_periodic_31e (f : Nat → Nat) (o : Nat) (hper : f o = f 0) :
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

private theorem sumBelow_shift_k_periodic_31e (f : Nat → Nat) (o k : Nat)
    (hper : ∀ i, f (i + o) = f i) :
    sumBelow (fun i => f (i + k)) o = sumBelow f o := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hper' : f (o + k) = f (0 + k) := by
      rw [Nat.add_comm o k, Nat.zero_add]
      exact hper k
    have hs := sumBelow_shift1_periodic_31e (fun i => f (i + k)) o hper'
    have hfun : (fun i => f (i + (k + 1))) = (fun i => f (i + 1 + k)) := by
      funext i
      congr 1
      omega
    rw [hfun, hs, ih]

/-- Total 7-lag credits issued backward from a Syracuse vertex of Hamming weight `p`. -/
def issuedCredit (p : Nat) : Nat :=
  creditLag 1 p + creditLag 2 p + creditLag 3 p + creditLag 5 p +
    creditLag 8 p + creditLag 9 p + creditLag 11 p

private theorem sumSyracuseCredits_eq_seven_lags_31e (z : Nat) :
    sumSyracuseCredits z =
      creditLag 1 (popcount (iterSyracuse 1 z)) +
      creditLag 2 (popcount (iterSyracuse 2 z)) +
      creditLag 3 (popcount (iterSyracuse 3 z)) +
      creditLag 5 (popcount (iterSyracuse 5 z)) +
      creditLag 8 (popcount (iterSyracuse 8 z)) +
      creditLag 9 (popcount (iterSyracuse 9 z)) +
      creditLag 11 (popcount (iterSyracuse 11 z)) := by
  have h4 : creditLag 4 (popcount (iterSyracuse 4 z)) = 0 := rfl
  have h6 : creditLag 6 (popcount (iterSyracuse 6 z)) = 0 := rfl
  have h7 : creditLag 7 (popcount (iterSyracuse 7 z)) = 0 := rfl
  have h10 : creditLag 10 (popcount (iterSyracuse 10 z)) = 0 := rfl
  change (((((((((((0 + 0) + creditLag 1 (popcount (iterSyracuse 1 z))) +
      creditLag 2 (popcount (iterSyracuse 2 z))) +
      creditLag 3 (popcount (iterSyracuse 3 z))) +
      creditLag 4 (popcount (iterSyracuse 4 z))) +
      creditLag 5 (popcount (iterSyracuse 5 z))) +
      creditLag 6 (popcount (iterSyracuse 6 z))) +
      creditLag 7 (popcount (iterSyracuse 7 z))) +
      creditLag 8 (popcount (iterSyracuse 8 z))) +
      creditLag 9 (popcount (iterSyracuse 9 z))) +
      creditLag 10 (popcount (iterSyracuse 10 z))) +
      creditLag 11 (popcount (iterSyracuse 11 z)) = _
  rw [h4, h6, h7, h10]
  omega

private theorem odd_ge3_popcount_ge2_31e (z : Nat) (hodd : z % 2 = 1) (hz : 3 ≤ z) :
    2 ≤ popcount z := by
  have hne : z / 2 ≠ 0 := by omega
  have hp_nz : popcount (z / 2) ≠ 0 := by
    intro hp
    have := (popcount_eq_zero_iff (z / 2)).mp hp
    exact hne this
  rw [popcount_step z (by omega), hodd]
  omega

private theorem issuedCredit_le_surplus_31e (p : Nat) (hp2 : 2 ≤ p) :
    11 + issuedCredit p ≤ 2 * p + (11 - 2 * p) := by
  dsimp [issuedCredit, creditLag]
  rcases Nat.lt_or_ge p 14 with hlt14 | hge14
  · rcases (show p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨
        p = 9 ∨ p = 10 ∨ p = 11 ∨ p = 12 ∨ p = 13 by omega) with
      h | h | h | h | h | h | h | h | h | h | h | h <;>
    · subst h
      decide
  · have h6 : ¬ (p = 6) := by omega
    have h7 : ¬ (p = 7) := by omega
    have h8 : ¬ (p = 8) := by omega
    have h9 : ¬ (p = 9) := by omega
    have h10 : ¬ (p = 10) := by omega
    have h11 : 11 ≤ p := by omega
    have h12 : 12 ≤ p := by omega
    have h13 : ¬ (p ≤ 13) := by omega
    have h10l : 10 ≤ p := by omega
    simp [h6, h7, h8, h9, h10, h11, h12, h13, h10l, hge14]
    omega

private theorem bonus_at_ten_31e (z : Nat) (hp10 : 10 ≤ popcount z) :
    11 + issuedCredit (popcount z) + 1 ≤ 2 * popcount z + sumSyracuseCredits z := by
  have hsurp : 11 + issuedCredit (popcount z) + 1 ≤ 2 * popcount z := by
    dsimp [issuedCredit, creditLag]
    rcases Nat.lt_or_ge (popcount z) 14 with hlt14 | hge14
    · rcases (show popcount z = 10 ∨ popcount z = 11 ∨ popcount z = 12 ∨ popcount z = 13 by omega) with
        hp | hp | hp | hp <;>
      · rw [hp]
        decide
    · have h6 : ¬ (popcount z = 6) := by omega
      have h7 : ¬ (popcount z = 7) := by omega
      have h8 : ¬ (popcount z = 8) := by omega
      have h9 : ¬ (popcount z = 9) := by omega
      have h10 : ¬ (popcount z = 10) := by omega
      have h11 : 11 ≤ popcount z := by omega
      have h12 : 12 ≤ popcount z := by omega
      have h13 : ¬ (popcount z ≤ 13) := by omega
      simp [h6, h7, h8, h9, h10, h11, h12, h13, hp10, hge14]
      omega
  omega

private theorem pointwise_eleven_half_31e (z : Nat) (hz : 67108865 ≤ z) (hodd : z % 2 = 1) :
    11 + issuedCredit (popcount z) ≤ 2 * popcount z + sumSyracuseCredits z := by
  have hcov := odd_ge_67m_syracuse_credit_cover z hodd hz
  have hsurp := issuedCredit_le_surplus_31e (popcount z) (odd_ge3_popcount_ge2_31e z hodd (by omega))
  omega

private theorem amortized_eleven_half_popcount_31e (o x p : Nat) (ho : 1 ≤ o) (hp : 1 ≤ p)
    (hx_pos : 1 ≤ x) (hx_odd : x % 2 = 1)
    (hcyc_syr : iterSyracuse o x = x)
    (hcyc_col : iterCollatz p x = x)
    (hx_nontriv : ¬ (x = 1 ∨ x = 2 ∨ x = 4)) :
    11 * o + 1 ≤ 2 * sumPopcountSyracuse o x := by
  have hall_67m : ∀ i, 67108865 ≤ iterSyracuse i x := by
    intro i
    obtain ⟨d, hd⟩ := iterSyracuse_embeds_collatz_31e i x hx_pos hx_odd
    rw [← hd]
    exact nontrivial_cycle_all_ge_67108865 x p hx_pos hp hcyc_col hx_nontriv d
  obtain ⟨k0, hk0_odd, hk0_pop⟩ :=
    (master_phase30_cycle_obstructions x p hx_pos hp hcyc_col hx_nontriv).2.2.1
  have hmod_i0 : ∃ i0, i0 < o ∧ 10 ≤ popcount (iterSyracuse i0 x) := by
    have hcomm := oddPart_iterCollatz_eq_iterSyracuse k0 x hx_pos
    rw [oddPart_of_odd_31e _ hk0_odd, oddPart_of_odd_31e x hx_odd] at hcomm
    let m0 := oddSteps k0 x
    have hm_eq := (iterSyracuse_mod_period_31e o x ho hcyc_syr m0).2
    refine ⟨m0 % o, Nat.mod_lt m0 ho, ?_⟩
    rw [← hm_eq, ← hcomm]
    exact hk0_pop
  obtain ⟨i0, hi0_lt, hi0_pop⟩ := hmod_i0
  let g : Nat → Nat := fun i => 11 + issuedCredit (popcount (iterSyracuse i x))
  let h : Nat → Nat := fun i => 2 * popcount (iterSyracuse i x) + sumSyracuseCredits (iterSyracuse i x)
  have hle : ∀ i, i < o → g i ≤ h i := fun i _ =>
    pointwise_eleven_half_31e (iterSyracuse i x) (hall_67m i) (iterSyracuse_odd i x hx_odd)
  have hbump : g i0 + 1 ≤ h i0 := bonus_at_ten_31e (iterSyracuse i0 x) hi0_pop
  have hsum := sumBelow_le_add_bump_31e g h o i0 1 hi0_lt hle hbump
  have hshift_k : ∀ k,
      sumBelow (fun i => creditLag k (popcount (iterSyracuse k (iterSyracuse i x)))) o =
        sumBelow (fun i => creditLag k (popcount (iterSyracuse i x))) o := by
    intro k
    have hfun :
        (fun i => creditLag k (popcount (iterSyracuse k (iterSyracuse i x)))) =
          (fun i => creditLag k (popcount (iterSyracuse (i + k) x))) := by
      funext i
      rw [iterSyracuse_add i k x]
    rw [hfun]
    apply sumBelow_shift_k_periodic_31e (fun i => creditLag k (popcount (iterSyracuse i x))) o k
    intro i
    rw [(iterSyracuse_mod_period_31e o x ho hcyc_syr i).1]
  have hcred_eq :
      sumBelow (fun i => sumSyracuseCredits (iterSyracuse i x)) o =
        sumBelow (fun i => issuedCredit (popcount (iterSyracuse i x))) o := by
    have h1 :
        sumBelow (fun i => sumSyracuseCredits (iterSyracuse i x)) o =
          sumBelow (fun i => creditLag 1 (popcount (iterSyracuse 1 (iterSyracuse i x)))) o +
          sumBelow (fun i => creditLag 2 (popcount (iterSyracuse 2 (iterSyracuse i x)))) o +
          sumBelow (fun i => creditLag 3 (popcount (iterSyracuse 3 (iterSyracuse i x)))) o +
          sumBelow (fun i => creditLag 5 (popcount (iterSyracuse 5 (iterSyracuse i x)))) o +
          sumBelow (fun i => creditLag 8 (popcount (iterSyracuse 8 (iterSyracuse i x)))) o +
          sumBelow (fun i => creditLag 9 (popcount (iterSyracuse 9 (iterSyracuse i x)))) o +
          sumBelow (fun i => creditLag 11 (popcount (iterSyracuse 11 (iterSyracuse i x)))) o := by
      have hfn :
          (fun i => sumSyracuseCredits (iterSyracuse i x)) =
            (fun i =>
              creditLag 1 (popcount (iterSyracuse 1 (iterSyracuse i x))) +
              creditLag 2 (popcount (iterSyracuse 2 (iterSyracuse i x))) +
              creditLag 3 (popcount (iterSyracuse 3 (iterSyracuse i x))) +
              creditLag 5 (popcount (iterSyracuse 5 (iterSyracuse i x))) +
              creditLag 8 (popcount (iterSyracuse 8 (iterSyracuse i x))) +
              creditLag 9 (popcount (iterSyracuse 9 (iterSyracuse i x))) +
              creditLag 11 (popcount (iterSyracuse 11 (iterSyracuse i x)))) := by
        funext i
        exact sumSyracuseCredits_eq_seven_lags_31e (iterSyracuse i x)
      rw [hfn]
      simp only [sumBelow_add_31e]
    rw [h1, hshift_k 1, hshift_k 2, hshift_k 3, hshift_k 5, hshift_k 8, hshift_k 9, hshift_k 11]
    have hfn2 :
        (fun i => issuedCredit (popcount (iterSyracuse i x))) =
          (fun i =>
            creditLag 1 (popcount (iterSyracuse i x)) +
            creditLag 2 (popcount (iterSyracuse i x)) +
            creditLag 3 (popcount (iterSyracuse i x)) +
            creditLag 5 (popcount (iterSyracuse i x)) +
            creditLag 8 (popcount (iterSyracuse i x)) +
            creditLag 9 (popcount (iterSyracuse i x)) +
            creditLag 11 (popcount (iterSyracuse i x))) := rfl
    rw [hfn2]
    simp only [sumBelow_add_31e]
  have htwo_pop :
      sumBelow (fun i => 2 * popcount (iterSyracuse i x)) o = 2 * sumPopcountSyracuse o x := by
    have aux : ∀ m,
        sumBelow (fun i => 2 * popcount (iterSyracuse i x)) m = 2 * sumPopcountSyracuse m x := by
      intro m
      induction m with
      | zero => simp [sumPopcountSyracuse, sumBelow]
      | succ k ihk =>
        change sumBelow (fun i => 2 * popcount (iterSyracuse i x)) k +
            2 * popcount (iterSyracuse k x) =
          2 * (sumPopcountSyracuse k x + popcount (iterSyracuse k x))
        rw [ihk, Nat.mul_add]
    exact aux o
  dsimp [g, h] at hsum
  simp only [sumBelow_add_31e, sumBelow_const_31e] at hsum
  rw [htwo_pop, hcred_eq] at hsum
  omega

/-- Half-Integer **`(11/2)`** Popcount, **`c[44]`** Runs, & **`(13/2)`** Carry Cycle Law Above `2^26`:
    every nontrivial cycle `(n, p)` rotates to an odd vertex `x ≥ 67,108,865` satisfying:
    1. **`11 * oddSteps p n + 1 ≤ 2 * sumPopcountSyracuse (oddSteps p n) x`**
    2. **`4,525,464,230,021,698,082,279 * oddSteps p n + 1 ≤ 7,736,332,199,829,210,068,325 * sumOnesRuns (oddSteps p n) x`**
    3. **`13 * oddSteps p n + 1 ≤ 2 * (sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x)`**. -/
theorem nontrivial_cycle_eleven_half_popcount_thirteen_half_carry_c44 (n p : Nat)
    (hn : 1 ≤ n) (hp : 1 ≤ p) (hcyc : iterCollatz p n = n)
    (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    ∃ x, x % 2 = 1 ∧ 67108865 ≤ x ∧
      iterSyracuse (oddSteps p n) x = x ∧
      sumSyracuseVal (oddSteps p n) x = evenSteps p n ∧
      11 * oddSteps p n + 1 ≤ 2 * sumPopcountSyracuse (oddSteps p n) x ∧
      4525464230021698082279 * oddSteps p n + 1 ≤
        7736332199829210068325 * sumOnesRuns (oddSteps p n) x ∧
      13 * oddSteps p n + 1 ≤
        2 * (sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x) := by
  obtain ⟨x, hxodd, hx67, hsy_eq, hval_eq, hruns_c44, _⟩ :=
    nontrivial_cycle_runs_c44_bound n p hn hp hcyc hnontriv
  have hodd_pos : 1 ≤ oddSteps p n := cycle_has_odd_step n p hn hp hcyc
  have hc_emb : ∃ d, 1 ≤ d ∧ iterCollatz d x = iterSyracuse (oddSteps p n) x := by
    have h1 := syracuseStep_iterCollatz_31e x hxodd
    have hs_pos : 1 ≤ syracuseStep x := oddPart_pos (3 * x + 1) (by omega)
    have hs_odd : syracuseStep x % 2 = 1 := oddPart_odd (3 * x + 1) (by omega)
    obtain ⟨d2, hd2⟩ :=
      iterSyracuse_embeds_collatz_31e (oddSteps p n - 1) (syracuseStep x) hs_pos hs_odd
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
  have hpop11 := amortized_eleven_half_popcount_31e (oddSteps p n) x d_emb
    hodd_pos hd_pos (by omega) hxodd hsy_eq hcol_cyc hx_nontriv
  have hcons := syracuse_cycle_carry_conservation (oddSteps p n) x hsy_eq
  have hcar13 :
      13 * oddSteps p n + 1 ≤
        2 * (sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x) := by
    omega
  exact ⟨x, hxodd, hx67, hsy_eq, hval_eq, hpop11, hruns_c44, hcar13⟩

/-- Global Unconditional `97k` Carry Floor (`14,936 ≤ oddSteps p n`):
    every nontrivial Collatz cycle in `ℕ` requires at least **`82,149`** Syracuse odd-step bits,
    **`8,737`** maximal `1`-bit runs, and **`97,085`** combined multiplication carries plus halvings! -/
theorem syracuse_cycle_runs_and_carries_97k_floor (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    ∃ x, x % 2 = 1 ∧ 67108865 ≤ x ∧
      iterSyracuse (oddSteps p n) x = x ∧
      82149 ≤ sumPopcountSyracuse (oddSteps p n) x ∧
      8737 ≤ sumOnesRuns (oddSteps p n) x ∧
      97085 ≤ sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x := by
  have ho_ge : 14936 ≤ oddSteps p n :=
    (nontrivial_cycle_min_period_38609 n p hn hp hcyc hnontriv).1
  obtain ⟨x, hxodd, hx67, hsy_eq, _, hpop, hruns, hcar⟩ :=
    nontrivial_cycle_eleven_half_popcount_thirteen_half_carry_c44 n p hn hp hcyc hnontriv
  have hruns_num :
      7736332199829210068325 * 8736 < 4525464230021698082279 * 14936 + 1 := by
    decide
  have hruns_lo : 8737 ≤ sumOnesRuns (oddSteps p n) x := by
    have hm := Nat.add_le_add_right (Nat.mul_le_mul_left 4525464230021698082279 ho_ge) 1
    have hlt := Nat.lt_of_lt_of_le hruns_num (Nat.le_trans hm hruns)
    exact Nat.lt_of_mul_lt_mul_left hlt
  exact ⟨x, hxodd, hx67, hsy_eq, by omega, hruns_lo, by omega⟩

/-- Simons–de Weger Circuit Tiers (`4,150 / 1,221 / 733 / 245`) `(11/2)` & `(13/2)` Carry Floors:
    * `m ≤ 4,150`: `85,806` pop / `9,126` runs / `101,407` carries
    * `m ≤ 1,221`: `261,075` pop / `27,767` runs / `308,543` carries
    * `m ≤ 733`: `436,343` pop / `46,408` runs / `515,678` carries
    * `m ≤ 245`: `1,047,954` pop / `111,457` runs / **`1,238,491`** carries. -/
theorem circuit_tiers_eleven_half_carry_floors
    (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4))
    (cs : List (Nat × Nat)) (hne : cs ≠ [])
    (hv : ValidCircuits cs n) (hsc : iterShortcut (totalStepsCircuits cs) n = n)
    (hodd_eq : totalOddCircuits cs = oddSteps p n) :
    (cs.length ≤ 4150 → ∃ x, x % 2 = 1 ∧ 67108865 ≤ x ∧ iterSyracuse (oddSteps p n) x = x ∧
      85806 ≤ sumPopcountSyracuse (oddSteps p n) x ∧
      9126 ≤ sumOnesRuns (oddSteps p n) x ∧
      101407 ≤ sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x) ∧
    (cs.length ≤ 1221 → ∃ x, x % 2 = 1 ∧ 67108865 ≤ x ∧ iterSyracuse (oddSteps p n) x = x ∧
      261075 ≤ sumPopcountSyracuse (oddSteps p n) x ∧
      27767 ≤ sumOnesRuns (oddSteps p n) x ∧
      308543 ≤ sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x) ∧
    (cs.length ≤ 733 → ∃ x, x % 2 = 1 ∧ 67108865 ≤ x ∧ iterSyracuse (oddSteps p n) x = x ∧
      436343 ≤ sumPopcountSyracuse (oddSteps p n) x ∧
      46408 ≤ sumOnesRuns (oddSteps p n) x ∧
      515678 ≤ sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x) ∧
    (cs.length ≤ 245 → ∃ x, x % 2 = 1 ∧ 67108865 ≤ x ∧ iterSyracuse (oddSteps p n) x = x ∧
      1047954 ≤ sumPopcountSyracuse (oddSteps p n) x ∧
      111457 ≤ sumOnesRuns (oddSteps p n) x ∧
      1238491 ≤ sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x) := by
  obtain ⟨x, hxodd, hx67, hsy_eq, _, hpop, hruns, hcar⟩ :=
    nontrivial_cycle_eleven_half_popcount_thirteen_half_carry_c44 n p hn hp hcyc hnontriv
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hm
    have ho := (simons_de_weger_4150_circuits_bound cs n hne hm hn hv hsc hnontriv).1
    rw [hodd_eq] at ho
    have hr_num :
        7736332199829210068325 * 9125 < 4525464230021698082279 * 15601 + 1 := by decide
    have hm_r := Nat.add_le_add_right (Nat.mul_le_mul_left 4525464230021698082279 ho) 1
    have hruns_lo : 9126 ≤ sumOnesRuns (oddSteps p n) x :=
      Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le hr_num (Nat.le_trans hm_r hruns))
    exact ⟨x, hxodd, hx67, hsy_eq, by omega, hruns_lo, by omega⟩
  · intro hm
    have ho := (simons_de_weger_1221_circuits_122k_bound cs n hne hm hn hv hsc hnontriv).1
    rw [hodd_eq] at ho
    have hr_num :
        7736332199829210068325 * 27766 < 4525464230021698082279 * 47468 + 1 := by decide
    have hm_r := Nat.add_le_add_right (Nat.mul_le_mul_left 4525464230021698082279 ho) 1
    have hruns_lo : 27767 ≤ sumOnesRuns (oddSteps p n) x :=
      Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le hr_num (Nat.le_trans hm_r hruns))
    exact ⟨x, hxodd, hx67, hsy_eq, by omega, hruns_lo, by omega⟩
  · intro hm
    have ho := (simons_de_weger_733_circuits_205k_bound cs n hne hm hn hv hsc hnontriv).1
    rw [hodd_eq] at ho
    have hr_num :
        7736332199829210068325 * 46407 < 4525464230021698082279 * 79335 + 1 := by decide
    have hm_r := Nat.add_le_add_right (Nat.mul_le_mul_left 4525464230021698082279 ho) 1
    have hruns_lo : 46408 ≤ sumOnesRuns (oddSteps p n) x :=
      Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le hr_num (Nat.le_trans hm_r hruns))
    exact ⟨x, hxodd, hx67, hsy_eq, by omega, hruns_lo, by omega⟩
  · intro hm
    have ho := (simons_de_weger_245_circuits_492k_bound cs n hne hm hn hv hsc hnontriv).1
    rw [hodd_eq] at ho
    have hr_num :
        7736332199829210068325 * 111456 < 4525464230021698082279 * 190537 + 1 := by decide
    have hm_r := Nat.add_le_add_right (Nat.mul_le_mul_left 4525464230021698082279 ho) 1
    have hruns_lo : 111457 ≤ sumOnesRuns (oddSteps p n) x :=
      Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le hr_num (Nat.le_trans hm_r hruns))
    exact ⟨x, hxodd, hx67, hsy_eq, by omega, hruns_lo, by omega⟩

/-- Simons–de Weger `m ≤ 18` **`13/2`-Centillion (`1.24285 × 10³⁰⁴`)** Carry, `(11/2)` Popcount,
    `c[44]` Runs, & Single-Crest **`6.213859 × 10³⁰¹`** `+1`-Carry Avalanche Floor. -/
theorem m_le_18_cycle_c44_centillion_and_crest_floor
    (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4))
    (cs : List (Nat × Nat)) (hne : cs ≠ []) (hm18 : cs.length ≤ 18)
    (hv : ValidCircuits cs n) (hsc : iterShortcut (totalStepsCircuits cs) n = n)
    (hodd_eq : totalOddCircuits cs = oddSteps p n) :
    (∃ x, x % 2 = 1 ∧ 67108865 ≤ x ∧
      iterSyracuse (oddSteps p n) x = x ∧
      10516435786286464130403291365696793989425236331229411035052165178007068854345498058700482970979852096697573289703662984821238149743106452336607518821230912912734553222378437728094682691500738219528881249072188505937226977195523403016517897264576242777595671392729001388097462299795458039451560121208364145 ≤
        sumPopcountSyracuse (oddSteps p n) x ∧
      1118494650221743354185969170462941822990317792191411343160590175700080334314915204395079392549885709077196306961155473468861366066668341088028789300805242030515434978868534228953110497203948570293801542573231632523408233482956026104044699045537210260014445718755110926634872105571021514620012084420759400 ≤
        sumOnesRuns (oddSteps p n) x ∧
      12428515020156730335931162523096211078411642936907485768698013392190172282408315887555116238430734296097132069649783527516008722423671261852354340425091078896868108353719971860475534089955417895806859657994404597925813700321982203564975696767226468737158520736861547095024273627030995864806389234155339444 ≤
        sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x) ∧
    (crestAvalancheSum cs n = evenFallSumCircuits cs + cs.length) ∧
    (∃ d a, 1 ≤ a ∧ (iterShortcut d n) % 2 = 1 ∧
      62138591678985741899220509470163434610573210677300630175588343094448907461939733577504410697215872726510905942286415192714520337037130060446043850044735668361968609937140790497395027622441587238544530142957312917967124082386445894669149946974289458889691428819728384813048450309501195256667338023375523 ≤
        addCarries (3 * iterSyracuse (a - 1) (iterShortcut d n)) 1) := by
  obtain ⟨hA_c, _, _⟩ :=
    simons_de_weger_18_circuits_centillion_bound cs n hne hm18 hn hv hsc hnontriv
  rw [hodd_eq] at hA_c
  obtain ⟨x, hxodd, hx67, hsy_eq, _, hpop, hruns, hcar⟩ :=
    nontrivial_cycle_eleven_half_popcount_thirteen_half_carry_c44 n p hn hp hcyc hnontriv
  have hpop_num :
      2 * (10516435786286464130403291365696793989425236331229411035052165178007068854345498058700482970979852096697573289703662984821238149743106452336607518821230912912734553222378437728094682691500738219528881249072188505937226977195523403016517897264576242777595671392729001388097462299795458039451560121208364145 - 1) <
        11 * 1912079233870266205527871157399417088986406605678074733645848214183103428062817828854633267450882199399558779946120542694770572680564809515746821603860165984133555131341534132380851398454679676277978408922216091988586723126458800548457799502650225959562849344132545706926811327235537825354829112946975299 + 1 := by
    decide
  have hpop_lo :
      10516435786286464130403291365696793989425236331229411035052165178007068854345498058700482970979852096697573289703662984821238149743106452336607518821230912912734553222378437728094682691500738219528881249072188505937226977195523403016517897264576242777595671392729001388097462299795458039451560121208364145 ≤
        sumPopcountSyracuse (oddSteps p n) x := by
    have hm := Nat.add_le_add_right (Nat.mul_le_mul_left 11 hA_c) 1
    have hlt := Nat.lt_of_lt_of_le hpop_num (Nat.le_trans hm hpop)
    exact Nat.lt_of_mul_lt_mul_left hlt |> Nat.le_of_pred_lt
  have hruns_num :
      7736332199829210068325 * (1118494650221743354185969170462941822990317792191411343160590175700080334314915204395079392549885709077196306961155473468861366066668341088028789300805242030515434978868534228953110497203948570293801542573231632523408233482956026104044699045537210260014445718755110926634872105571021514620012084420759400 - 1) <
        4525464230021698082279 * 1912079233870266205527871157399417088986406605678074733645848214183103428062817828854633267450882199399558779946120542694770572680564809515746821603860165984133555131341534132380851398454679676277978408922216091988586723126458800548457799502650225959562849344132545706926811327235537825354829112946975299 + 1 := by
    decide
  have hruns_lo :
      1118494650221743354185969170462941822990317792191411343160590175700080334314915204395079392549885709077196306961155473468861366066668341088028789300805242030515434978868534228953110497203948570293801542573231632523408233482956026104044699045537210260014445718755110926634872105571021514620012084420759400 ≤
        sumOnesRuns (oddSteps p n) x := by
    have hm := Nat.add_le_add_right (Nat.mul_le_mul_left 4525464230021698082279 hA_c) 1
    have hlt := Nat.lt_of_lt_of_le hruns_num (Nat.le_trans hm hruns)
    exact Nat.lt_of_mul_lt_mul_left hlt |> Nat.le_of_pred_lt
  have hcar_num :
      2 * (12428515020156730335931162523096211078411642936907485768698013392190172282408315887555116238430734296097132069649783527516008722423671261852354340425091078896868108353719971860475534089955417895806859657994404597925813700321982203564975696767226468737158520736861547095024273627030995864806389234155339444 - 1) <
        13 * 1912079233870266205527871157399417088986406605678074733645848214183103428062817828854633267450882199399558779946120542694770572680564809515746821603860165984133555131341534132380851398454679676277978408922216091988586723126458800548457799502650225959562849344132545706926811327235537825354829112946975299 + 1 := by
    decide
  have hcar_lo :
      12428515020156730335931162523096211078411642936907485768698013392190172282408315887555116238430734296097132069649783527516008722423671261852354340425091078896868108353719971860475534089955417895806859657994404597925813700321982203564975696767226468737158520736861547095024273627030995864806389234155339444 ≤
        sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x := by
    have hm := Nat.add_le_add_right (Nat.mul_le_mul_left 13 hA_c) 1
    have hlt := Nat.lt_of_lt_of_le hcar_num (Nat.le_trans hm hcar)
    exact Nat.lt_of_mul_lt_mul_left hlt |> Nat.le_of_pred_lt
  have hcrest_sum := m_circuit_cycle_crest_avalanche_sum_eq cs n hv hsc
  have hcrest_vtx := m_le_18_exists_crest_centillion_avalanche cs n hne hm18 hn hv hsc hnontriv
  exact ⟨⟨x, hxodd, hx67, hsy_eq, hpop_lo, hruns_lo, hcar_lo⟩, hcrest_sum, hcrest_vtx⟩

/-- Master Phase 31 Unconditional Cycle Obstruction Synthesis:
    upgrades `master_phase30_cycle_obstructions` across Phases 1–31 (`123` modules):
    1. Every iterate obeys **`67,108,865 ≤ T^j(n)`**, **`3 ∤ T^j(n)`**, and exact `{2, 3, 6^⊥}` drift splitting;
    2. Global period **`38,609 ≤ p`** (`14,936 ≤ oddSteps ∧ 23,673 ≤ evenSteps`),
       **`c[44]` slope** (`12,261,796,429,850,908,150,604 * o + 1 ≤ 7,736,332,199,829,210,068,325 * e`),
       Hamming weight `10 ≤ popcount`, and 7-lag `(11/2)` popcount / `c[44]` runs / `(13/2)` carry
       floors **`82,149` / `8,737` / `97,085`**;
    3. Simons–de Weger `2^26` circuit bounds `m ≤ 4,150` (`40,328`), `m ≤ 1,221` (`122,703`),
       `m ≤ 733` (`205,078`), `m ≤ 245` (`492,531`), `m ≤ 18` Centillion (`4.942e303`);
    4. Universal `m`-circuit trough `v₂` locking, peak popcount conservation, &
       crest `+1` carry conservation (`crestAvalancheSum cs n = evenFallSumCircuits cs + cs.length`). -/
theorem master_phase31_cycle_obstructions (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    (∀ j, 67108865 ≤ iterCollatz j n ∧ (iterCollatz j n) % 3 ≠ 0 ∧
      val2 (collatzDrift p (iterCollatz j n)) = val2 (iterCollatz j n) ∧
      val3 (collatzDrift p (iterCollatz j n)) = 0 ∧
      coprime6Part (collatzDrift p (iterCollatz j n)) =
        oddPart (collatzDrift p (iterCollatz j n))) ∧
    (14936 ≤ oddSteps p n ∧ 23673 ≤ evenSteps p n ∧ 38609 ≤ p ∧
      12261796429850908150604 * oddSteps p n + 1 ≤ 7736332199829210068325 * evenSteps p n) ∧
    (∃ k, (iterCollatz k n) % 2 = 1 ∧ 10 ≤ popcount (iterCollatz k n)) ∧
    (∃ x, x % 2 = 1 ∧ 67108865 ≤ x ∧
      iterSyracuse (oddSteps p n) x = x ∧
      82149 ≤ sumPopcountSyracuse (oddSteps p n) x ∧
      8737 ≤ sumOnesRuns (oddSteps p n) x ∧
      97085 ≤ sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x) ∧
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
      crestAvalancheSum cs n = evenFallSumCircuits cs + cs.length) := by
  have h30 := master_phase30_cycle_obstructions n p hn hp hcyc hnontriv
  have hslope44 := cycle_c44_even_odd_slope n p hn hp hcyc
  have h97k := syracuse_cycle_runs_and_carries_97k_floor n p hn hp hcyc hnontriv
  refine ⟨h30.1, ⟨h30.2.1.1, h30.2.1.2.1, h30.2.1.2.2.1, hslope44⟩, h30.2.2.1, h97k,
    h30.2.2.2.2.1, h30.2.2.2.2.2.1, h30.2.2.2.2.2.2.1, h30.2.2.2.2.2.2.2.1,
    h30.2.2.2.2.2.2.2.2.1, ?_⟩
  intro cs hv hsc
  have h30_c := h30.2.2.2.2.2.2.2.2.2 cs hv hsc
  exact ⟨h30_c.1, h30_c.2, m_circuit_cycle_crest_avalanche_sum_eq cs n hv hsc⟩

end CollatzLean
