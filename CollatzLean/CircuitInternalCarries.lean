import CollatzLean.CircuitCarryConservation
import CollatzLean.HigherConvergentC46C51
import CollatzLean.ElevenHalfPopcountThirteenHalfCarry

namespace CollatzLean

/-!
# Phase 32C: Unconditional Upper Halving-Slope (`306, 485`), Closed-Circuit `×3`-Carry Conservation, & `c[50]` Crest Avalanche

Extends Phase 31C (`CircuitCarryConservation.lean`) and Phase 32A (`HigherConvergentC46C51.lean`):

1. **Global Unconditional Upper Halving-Slope Law (`nontrivial_cycle_upper_even_odd_slope`):**
   for EVERY nontrivial Collatz cycle `(n, p)` (with **zero** circuit-count restriction!),
   all Syracuse vertices obey `67,108,865 ≤ z`, forcing
   `2 ^ syracuseVal z * 67,108,865 * syracuseStep z ≤ 201,326,596 * z` and hence
   **`306 * evenSteps p n + 1 ≤ 485 * oddSteps p n`**!
   Combined with `cycle_c50_even_odd_slope`, this pinches the global halving ratio `evenSteps / oddSteps`
   strictly inside `(log₂ 3, 485 / 306)` of width `< 4.82 × 10⁻⁶`.
2. **Closed-Orbit `m`-Circuit Pure `×3`-Carry Conservation (`m_circuit_mul3_carry_telescope`,
   `m_circuit_cycle_mul3_carry_sum_eq`):**
   sums `steiner_circuit_mul3_carry_balance` over any closed valid `m`-circuit chain `(cs, n)`:
   **`circuitMul3CarriesSum cs n + evenFallSumCircuits cs = circuitPopcountSum cs n`**.
3. **Upgraded `c[50]` Centillion-Scale Single-Crest `+1` Carry Avalanche
   (`m_le_18_exists_crest_c50_centillion_avalanche`):**
   sharpens the `c[44]` single-crest avalanche floor via `c[50]` to **`≥ 6.213859167898574... × 10³⁰¹`**.
-/

private theorem pow_le_pow_exp_32c {b e1 e2 : Nat} (hb : 1 ≤ b) (h : e1 ≤ e2) :
    b ^ e1 ≤ b ^ e2 := by
  have hsp : e2 = e1 + (e2 - e1) := by omega
  rw [hsp, Nat.pow_add]
  have hpos : 1 ≤ b ^ (e2 - e1) := one_le_pow_pos b _ hb
  exact Nat.le_mul_of_pos_right _ hpos

private theorem pow_lt_pow_base_32c {a b e : Nat} (ha : a < b) (he : 1 ≤ e) :
    a ^ e < b ^ e := by
  induction e with
  | zero => omega
  | succ e ih =>
    cases e with
    | zero => simpa using ha
    | succ e' =>
      have ih' := ih (by omega)
      rw [Nat.pow_succ, Nat.pow_succ]
      have h1 : a ^ (e' + 1) * a ≤ b ^ (e' + 1) * a := Nat.mul_le_mul_right a (Nat.le_of_lt ih')
      have hpos : 0 < b ^ (e' + 1) := one_le_pow_pos b _ (by omega)
      have h2 : b ^ (e' + 1) * a < b ^ (e' + 1) * b := Nat.mul_lt_mul_of_pos_left ha hpos
      exact Nat.lt_of_le_of_lt h1 h2

private theorem stern_brocot_pos_gap_32c (p q A S : Nat)
    (_hp : 1 ≤ p) (hA : 1 ≤ A) (hconv : 2 ^ q < 3 ^ p) (hratio : 3 ^ A < 2 ^ S) :
    q * A + 1 ≤ p * S := by
  rcases Nat.lt_or_ge (p * S) (q * A + 1) with hbad | hgood
  · exfalso
    have hle : p * S ≤ q * A := by omega
    have h1 : (3 ^ p) ^ A < (2 ^ q) ^ A := by
      calc
        (3 ^ p) ^ A = 3 ^ (p * A) := (Nat.pow_mul 3 p A).symm
        _ = (3 ^ A) ^ p := by rw [Nat.mul_comm p A, Nat.pow_mul]
        _ < (2 ^ S) ^ p := pow_lt_pow_base_32c hratio _hp
        _ = 2 ^ (p * S) := by rw [← Nat.pow_mul, Nat.mul_comm S p]
        _ ≤ 2 ^ (q * A) := pow_le_pow_exp_32c (b := 2) (by decide) hle
        _ = (2 ^ q) ^ A := Nat.pow_mul 2 q A
    have h2 : (2 ^ q) ^ A < (3 ^ p) ^ A := pow_lt_pow_base_32c hconv hA
    omega
  · exact hgood

private theorem totalStepsCircuits_eq_add_32c :
    ∀ cs : List (Nat × Nat),
      totalStepsCircuits cs = totalOddCircuits cs + evenFallSumCircuits cs
  | [] => rfl
  | (a, b) :: rest => by
    have ih := totalStepsCircuits_eq_add_32c rest
    simp only [totalStepsCircuits, totalOddCircuits, evenFallSumCircuits]
    omega

private theorem val2_halving_iterCollatz_32c :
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

private theorem syracuseStep_iterCollatz_32c (y : Nat) (hy : y % 2 = 1) :
    iterCollatz (1 + val2 (3 * y + 1)) y = syracuseStep y := by
  have hstep : collatzStep y = 3 * y + 1 := by unfold collatzStep; simp [hy]
  rw [iterCollatz_add]
  change iterCollatz (val2 (3 * y + 1)) (collatzStep y) = oddPart (3 * y + 1)
  rw [hstep]
  exact val2_halving_iterCollatz_32c (3 * y + 1) (by omega)

private theorem iterSyracuse_embeds_collatz_32c (i x : Nat) (_hx_pos : 1 ≤ x) (hx_odd : x % 2 = 1) :
    ∃ d, iterCollatz d x = iterSyracuse i x := by
  induction i with
  | zero => exact ⟨0, rfl⟩
  | succ i ih =>
    obtain ⟨d, hd⟩ := ih
    have hstep := syracuseStep_iterCollatz_32c (iterSyracuse i x) (iterSyracuse_odd i x hx_odd)
    refine ⟨d + (1 + val2 (3 * iterSyracuse i x + 1)), ?_⟩
    rw [iterCollatz_add, hd, hstep]
    exact (iterSyracuse_add i 1 x).symm

private theorem syracuseStep_upper_67m_32c (z : Nat) (_hz_odd : z % 2 = 1) (hz67 : 67108865 ≤ z) :
    2 ^ syracuseVal z * 67108865 * syracuseStep z ≤ 201326596 * z := by
  have hfac := two_pow_val2_mul_oddPart (3 * z + 1) (by omega)
  change 2 ^ syracuseVal z * syracuseStep z = 3 * z + 1 at hfac
  have hmul : 67108865 * (2 ^ syracuseVal z * syracuseStep z) = 67108865 * (3 * z + 1) :=
    congrArg (67108865 * ·) hfac
  have hle : 67108865 * (3 * z + 1) ≤ 201326596 * z := by omega
  have hre : 2 ^ syracuseVal z * 67108865 * syracuseStep z =
      67108865 * (2 ^ syracuseVal z * syracuseStep z) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm (2 ^ syracuseVal z) 67108865 (syracuseStep z)]
  rw [hre, hmul]
  exact hle

private theorem iterSyracuse_upper_telescope_67m_32c (x o : Nat) (hx_odd : x % 2 = 1)
    (hall : ∀ j, j < o → 67108865 ≤ iterSyracuse j x) :
    2 ^ sumSyracuseVal o x * 67108865 ^ o * iterSyracuse o x ≤ 201326596 ^ o * x := by
  have aux : ∀ m, (∀ j, j < m → 67108865 ≤ iterSyracuse j x) →
      2 ^ sumSyracuseVal m x * 67108865 ^ m * iterSyracuse m x ≤ 201326596 ^ m * x := by
    intro m hm
    induction m with
    | zero => simp [sumSyracuseVal, sumBelow, iterSyracuse]
    | succ m ih =>
      have hm_sub : ∀ j, j < m → 67108865 ≤ iterSyracuse j x := fun j hj => hm j (Nat.lt_succ_of_lt hj)
      have ihm := ih hm_sub
      have hstep := syracuseStep_upper_67m_32c (iterSyracuse m x) (iterSyracuse_odd m x hx_odd)
        (hm m (Nat.lt_succ_self m))
      have hnxt : iterSyracuse (m + 1) x = syracuseStep (iterSyracuse m x) := by
        rw [iterSyracuse_add m 1 x]
        rfl
      have hval_sp : sumSyracuseVal (m + 1) x = sumSyracuseVal m x + syracuseVal (iterSyracuse m x) :=
        rfl
      rw [hval_sp, hnxt, Nat.pow_add, Nat.pow_succ, Nat.pow_succ]
      have hL :
          (2 ^ sumSyracuseVal m x * 2 ^ syracuseVal (iterSyracuse m x)) * (67108865 ^ m * 67108865) *
              syracuseStep (iterSyracuse m x) =
            (2 ^ sumSyracuseVal m x * 67108865 ^ m) *
              (2 ^ syracuseVal (iterSyracuse m x) * 67108865 * syracuseStep (iterSyracuse m x)) := by
        rw [Nat.mul_mul_mul_comm (2 ^ sumSyracuseVal m x) (2 ^ syracuseVal (iterSyracuse m x))
              (67108865 ^ m) 67108865,
            Nat.mul_assoc (2 ^ sumSyracuseVal m x * 67108865 ^ m)
              (2 ^ syracuseVal (iterSyracuse m x) * 67108865) (syracuseStep (iterSyracuse m x))]
      have hm1 := Nat.mul_le_mul_left (2 ^ sumSyracuseVal m x * 67108865 ^ m) hstep
      have hm2 := Nat.mul_le_mul_left 201326596 ihm
      have hR1 :
          (2 ^ sumSyracuseVal m x * 67108865 ^ m) * (201326596 * iterSyracuse m x) =
            201326596 * (2 ^ sumSyracuseVal m x * 67108865 ^ m * iterSyracuse m x) := by
        rw [Nat.mul_left_comm (2 ^ sumSyracuseVal m x * 67108865 ^ m) 201326596 (iterSyracuse m x),
            Nat.mul_assoc]
      have hR2 : 201326596 * (201326596 ^ m * x) = 201326596 ^ m * 201326596 * x := by
        rw [← Nat.mul_assoc, Nat.mul_comm 201326596 (201326596 ^ m)]
      rw [hL]
      rw [hR1] at hm1
      rw [hR2] at hm2
      exact Nat.le_trans hm1 hm2
  exact aux o hall

private theorem syracuse_cycle_upper_exp_bound_32c (x o : Nat) (hx_pos : 1 ≤ x)
    (hx_odd : x % 2 = 1) (hcyc : iterSyracuse o x = x)
    (hall : ∀ j, j < o → 67108865 ≤ iterSyracuse j x) :
    2 ^ sumSyracuseVal o x * 67108865 ^ o ≤ 201326596 ^ o := by
  have htel := iterSyracuse_upper_telescope_67m_32c x o hx_odd hall
  rw [hcyc] at htel
  exact Nat.le_of_mul_le_mul_right htel (by omega)

set_option exponentiation.threshold 1000 in
private theorem upper_ratio_306_485_32c :
    (201326596 : Nat) ^ 306 < 2 ^ 485 * 67108865 ^ 306 := by
  decide

set_option exponentiation.threshold 1000 in
/-- First-Ever Unconditional Global Upper Halving-Slope Bound (`(306, 485)`):
    for **every** nontrivial Collatz cycle `(n, p)` (with **zero** circuit-count restriction),
    `306 * evenSteps p n + 1 ≤ 485 * oddSteps p n`.
    Together with `cycle_c50_even_odd_slope`, this pinches `evenSteps / oddSteps` globally inside
    `(log₂ 3, 485 / 306)` of width `< 4.82 × 10⁻⁶`! -/
theorem nontrivial_cycle_upper_even_odd_slope (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    306 * evenSteps p n + 1 ≤ 485 * oddSteps p n := by
  obtain ⟨x, hx_odd, hx67, hsy_eq, hval_eq, _, _⟩ :=
    nontrivial_cycle_runs_c50_bound n p hn hp hcyc hnontriv
  have hodd_pos : 1 ≤ oddSteps p n := cycle_has_odd_step n p hn hp hcyc
  have hc_emb : ∃ d, 1 ≤ d ∧ iterCollatz d x = iterSyracuse (oddSteps p n) x := by
    have h1 := syracuseStep_iterCollatz_32c x hx_odd
    have hs_pos : 1 ≤ syracuseStep x := oddPart_pos (3 * x + 1) (by omega)
    have hs_odd : syracuseStep x % 2 = 1 := oddPart_odd (3 * x + 1) (by omega)
    obtain ⟨d2, hd2⟩ := iterSyracuse_embeds_collatz_32c (oddSteps p n - 1) (syracuseStep x) hs_pos hs_odd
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
  have hall67 : ∀ j, j < oddSteps p n → 67108865 ≤ iterSyracuse j x := by
    intro j _
    obtain ⟨d, hd⟩ := iterSyracuse_embeds_collatz_32c j x (by omega) hx_odd
    rw [← hd]
    exact nontrivial_cycle_all_ge_67108865 x d_emb (by omega) hd_pos hcol_cyc hx_nontriv d
  have hupper := syracuse_cycle_upper_exp_bound_32c x (oddSteps p n) (by omega) hx_odd hsy_eq hall67
  rw [hval_eq] at hupper
  let o := oddSteps p n
  let e := evenSteps p n
  rcases Nat.lt_or_ge (306 * e) (485 * o) with hlt | hge
  · exact hlt
  · exfalso
    have hle : 485 * o ≤ 306 * e := hge
    have hp1 : 2 ^ (485 * o) ≤ 2 ^ (306 * e) := pow_le_pow_exp_32c (by decide) hle
    have hp2 :
        2 ^ (485 * o) * 67108865 ^ (306 * o) ≤
          2 ^ (306 * e) * 67108865 ^ (306 * o) := Nat.mul_le_mul_right _ hp1
    have hpow306 : (2 ^ e * 67108865 ^ o) ^ 306 ≤ (201326596 ^ o) ^ 306 := by
      have aux : ∀ k {a b : Nat}, a ≤ b → a ^ k ≤ b ^ k := by
        intro k a b hab
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [Nat.pow_succ, Nat.pow_succ]
          exact Nat.mul_le_mul ihk hab
      exact aux 306 hupper
    have hL_pow : 2 ^ (306 * e) * 67108865 ^ (306 * o) = (2 ^ e * 67108865 ^ o) ^ 306 := by
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm e 306, Nat.mul_comm o 306]
    have hR_pow : (201326596 ^ o) ^ 306 = (201326596 ^ 306) ^ o := by
      rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm o 306]
    have hstrict : (201326596 ^ 306) ^ o < (2 ^ 485 * 67108865 ^ 306) ^ o :=
      pow_lt_pow_base_32c upper_ratio_306_485_32c hodd_pos
    have hR2 : (2 ^ 485 * 67108865 ^ 306) ^ o = 2 ^ (485 * o) * 67108865 ^ (306 * o) := by
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
    rw [hL_pow] at hp2
    have hchain := Nat.le_trans hp2 hpow306
    rw [hR_pow] at hchain
    have hbad_lt := Nat.lt_of_le_of_lt hchain hstrict
    rw [hR2] at hbad_lt
    exact Nat.lt_irrefl _ hbad_lt

/-- Total internal `×3` multiplication carries along a circuit chain `cs` starting at `x`. -/
def circuitMul3CarriesSum : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | (a, b) :: rest, x => sumMul3Carries a x + circuitMul3CarriesSum rest (iterShortcut (a + b) x)

/-- Total Syracuse rising-step Hamming weights along a circuit chain `cs` starting at `x`. -/
def circuitPopcountSum : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | (a, b) :: rest, x => sumPopcountSyracuse a x + circuitPopcountSum rest (iterShortcut (a + b) x)

/-- Exact Open-Chain `×3`-Carry Telescope along any valid circuit chain `cs`:
    `popcount (iterShortcut (totalStepsCircuits cs) x) + circuitMul3CarriesSum cs x + evenFallSumCircuits cs =
      popcount x + circuitPopcountSum cs x`. -/
theorem m_circuit_mul3_carry_telescope :
    ∀ (cs : List (Nat × Nat)) (x : Nat),
      ValidCircuits cs x →
      (iterShortcut (totalStepsCircuits cs) x) % 2 = 1 →
      popcount (iterShortcut (totalStepsCircuits cs) x) +
        circuitMul3CarriesSum cs x + evenFallSumCircuits cs =
        popcount x + circuitPopcountSum cs x
  | [], x, _, _ => by
    simp [totalStepsCircuits, iterShortcut, circuitMul3CarriesSum, evenFallSumCircuits, circuitPopcountSum]
  | (a, b) :: rest, x, hv, hlast => by
    obtain ⟨ha, hb, hodd, heven, hrest⟩ := hv
    have hlast_rest : (iterShortcut (totalStepsCircuits rest) (iterShortcut (a + b) x)) % 2 = 1 := by
      rw [← iterShortcut_add (a + b) (totalStepsCircuits rest) x]
      exact hlast
    have hnext_odd : (iterShortcut (a + b) x) % 2 = 1 := by
      cases rest with
      | nil =>
        simpa [totalStepsCircuits, iterShortcut] using hlast_rest
      | cons cd rest2 =>
        rcases cd with ⟨a', b'⟩
        obtain ⟨ha', _, hodd', _, _⟩ := hrest
        cases a' with
        | zero => omega
        | succ _ => exact hodd'.1
    have hstep := steiner_circuit_mul3_carry_balance a b x ha hb hodd heven hnext_odd
    have ih := m_circuit_mul3_carry_telescope rest (iterShortcut (a + b) x) hrest hlast_rest
    have htot :
        iterShortcut (totalStepsCircuits ((a, b) :: rest)) x =
          iterShortcut (totalStepsCircuits rest) (iterShortcut (a + b) x) := by
      simp only [totalStepsCircuits]
      rw [iterShortcut_add]
    simp only [circuitMul3CarriesSum, evenFallSumCircuits, circuitPopcountSum]
    rw [htot]
    omega

/-- Global Closed-Orbit `m`-Circuit Pure `×3`-Carry Conservation:
    on any closed valid circuit chain `(cs, n)`,
    `circuitMul3CarriesSum cs n + evenFallSumCircuits cs = circuitPopcountSum cs n`. -/
theorem m_circuit_cycle_mul3_carry_sum_eq (cs : List (Nat × Nat)) (n : Nat)
    (hv : ValidCircuits cs n) (hcyc : iterShortcut (totalStepsCircuits cs) n = n) :
    circuitMul3CarriesSum cs n + evenFallSumCircuits cs = circuitPopcountSum cs n := by
  cases cs with
  | nil => simp [circuitMul3CarriesSum, evenFallSumCircuits, circuitPopcountSum]
  | cons ab rest =>
    rcases ab with ⟨a, b⟩
    obtain ⟨ha, hb, hodd, heven, hrest⟩ := hv
    have hn_odd : n % 2 = 1 := by
      cases a with
      | zero => omega
      | succ _ => exact hodd.1
    have hlast : (iterShortcut (totalStepsCircuits ((a, b) :: rest)) n) % 2 = 1 := by
      rw [hcyc]
      exact hn_odd
    have htel := m_circuit_mul3_carry_telescope ((a, b) :: rest) n ⟨ha, hb, hodd, heven, hrest⟩ hlast
    rw [hcyc] at htel
    omega

/-- Upgraded `c[50]` Centillion-Scale Single-Crest `+1` Carry Avalanche (`m ≤ 18`):
    combining `conv_175413657020157229319631761_278024068491311595647009290` (`c[50]`) with
    `simons_de_weger_18_circuits_centillion_bound`, every nontrivial `m ≤ 18` circuit cycle visits
    at least one circuit crest whose single `+1` addition triggers
    `≥ 621,385,916,789,857,418,992,205,094,701,...` (`> 6.21385916789857 × 10³⁰¹`) carries! -/
theorem m_le_18_exists_crest_c50_centillion_avalanche (cs : List (Nat × Nat)) (n : Nat)
    (hne : cs ≠ []) (hm18 : cs.length ≤ 18) (hn : 1 ≤ n) (hv : ValidCircuits cs n)
    (hcyc : iterShortcut (totalStepsCircuits cs) n = n)
    (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    ∃ d a, 1 ≤ a ∧ (iterShortcut d n) % 2 = 1 ∧
      62138591678985741899220509470163434610573211116122193399489948397967313198710083812645121388255623809391776547956053213763992577291936122355909087110443756376690060005592186764068124682539533462185055729406644587436155434435321147068680762439050645088470227734837789841663080650400912510561692578437322 ≤
        addCarries (3 * iterSyracuse (a - 1) (iterShortcut d n)) 1 := by
  obtain ⟨hA_c, _⟩ :=
    simons_de_weger_18_circuits_centillion_bound cs n hne hm18 hn hv hcyc hnontriv
  have hA_pos : 1 ≤ totalOddCircuits cs := by
    cases cs with
    | nil => exact absurd rfl hne
    | cons ab _ =>
      rcases ab with ⟨a, _⟩
      obtain ⟨ha, _⟩ := hv
      simp only [totalOddCircuits]
      omega
  have hratio : 3 ^ totalOddCircuits cs < 2 ^ totalStepsCircuits cs :=
    (simons_de_weger_m_circuit_sandwich cs n hne hn hv hcyc hnontriv).1
  have hslope50 :=
    stern_brocot_pos_gap_32c 175413657020157229319631761 278024068491311595647009290
      (totalOddCircuits cs) (totalStepsCircuits cs) (by decide) hA_pos
      conv_175413657020157229319631761_278024068491311595647009290 hratio
  have hsplit := totalStepsCircuits_eq_add_32c cs
  have heven_slope :
      102610411471154366327377529 * totalOddCircuits cs + 1 ≤
        175413657020157229319631761 * evenFallSumCircuits cs := by
    rw [hsplit] at hslope50
    omega
  let A_cent : Nat :=
    1912079233870266205527871157399417088986406605678074733645848214183103428062817828854633267450882199399558779946120542694770572680564809515746821603860165984133555131341534132380851398454679676277978408922216091988586723126458800548457799502650225959562849344132545706926811327235537825354829112946975299
  let B_lo : Nat :=
    1118494650221743354185969170462941822990317800090199481190819071163411637576781508627612184988601228569051977863208957847751866391254850202406363567987987614780421080100659361753226244285711602319331003129319602573850797819835780647236253723902911611592464099227080217149935451707216425190110466411871791
  have hB_gap : 175413657020157229319631761 * (B_lo - 1) < 102610411471154366327377529 * A_cent + 1 := by
    decide
  have hA_mul : 102610411471154366327377529 * A_cent ≤ 102610411471154366327377529 * totalOddCircuits cs :=
    Nat.mul_le_mul_left _ hA_c
  have hB_le : B_lo ≤ evenFallSumCircuits cs := by
    rcases Nat.lt_or_ge (evenFallSumCircuits cs) B_lo with hlt | hge
    · exfalso
      have h1 : evenFallSumCircuits cs ≤ B_lo - 1 := Nat.le_pred_of_lt hlt
      have h2 := Nat.mul_le_mul_left 175413657020157229319631761 h1
      have h3 : 175413657020157229319631761 * evenFallSumCircuits cs <
          102610411471154366327377529 * A_cent + 1 := Nat.lt_of_le_of_lt h2 hB_gap
      have h4 : 102610411471154366327377529 * A_cent + 1 ≤
          102610411471154366327377529 * totalOddCircuits cs + 1 := Nat.add_le_add_right hA_mul 1
      have h5 : 102610411471154366327377529 * totalOddCircuits cs + 1 ≤
          175413657020157229319631761 * evenFallSumCircuits cs := heven_slope
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h3 (Nat.le_trans h4 h5))
    · exact hge
  have hcrest_eq := m_circuit_cycle_crest_avalanche_sum_eq cs n hv hcyc
  obtain ⟨d, a, ha, hd_odd, hmul⟩ := m_circuit_exists_crest_avalanche_mul_ge cs n hne hv
  refine ⟨d, a, ha, hd_odd, ?_⟩
  let K_aval : Nat :=
    62138591678985741899220509470163434610573211116122193399489948397967313198710083812645121388255623809391776547956053213763992577291936122355909087110443756376690060005592186764068124682539533462185055729406644587436155434435321147068680762439050645088470227734837789841663080650400912510561692578437321
  have h18_lt : 18 * K_aval < B_lo := by decide
  have hm_K : cs.length * K_aval ≤ 18 * K_aval := Nat.mul_le_mul_right K_aval hm18
  have hcrest_gt : cs.length * K_aval + cs.length < crestAvalancheSum cs n := by
    rw [hcrest_eq]
    have hm18_lt : cs.length * K_aval < B_lo := Nat.lt_of_le_of_lt hm_K h18_lt
    have h1 := Nat.add_lt_add_right hm18_lt cs.length
    have h2 : B_lo + cs.length ≤ evenFallSumCircuits cs + cs.length :=
      Nat.add_le_add_right hB_le cs.length
    exact Nat.lt_of_lt_of_le h1 h2
  let K_aval1 : Nat :=
    62138591678985741899220509470163434610573211116122193399489948397967313198710083812645121388255623809391776547956053213763992577291936122355909087110443756376690060005592186764068124682539533462185055729406644587436155434435321147068680762439050645088470227734837789841663080650400912510561692578437322
  have hK1 : K_aval + 1 = K_aval1 := by decide
  have hprod :
      cs.length * K_aval1 ≤
        cs.length * addCarries (3 * iterSyracuse (a - 1) (iterShortcut d n)) 1 := by
    have hmul_add : cs.length * K_aval1 = cs.length * K_aval + cs.length := by
      rw [← hK1, Nat.mul_add, Nat.mul_one]
    rw [hmul_add]
    exact Nat.le_trans (Nat.le_of_lt hcrest_gt) hmul
  have hlen_pos : 0 < cs.length := by
    cases cs with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  exact Nat.le_of_mul_le_mul_left hprod hlen_pos

end CollatzLean
