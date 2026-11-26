import CollatzLean.HigherConvergentC58C63
import CollatzLean.CircuitInternalCarries

namespace CollatzLean

/-!
# Phase 34C: Sharp `(30537, 48400)` Upper Slope Pinch, Circuit `onesRuns` Law, & `c[62]` Crest Avalanche

Tightens Phase 33E (`(14936, 23673)`) and Phase 32C (`CircuitInternalCarries.lean`) at `2^27`:

1. **Global Mediant `(30537, 48400)` Upper Halving Slope (`nontrivial_cycle_30537_48400_upper_slope`):**
   using `134,217,729 ≤ x_j` along any nontrivial Collatz cycle `(n, p)` and the pure-kernel
   decision `(3 * 134217729 + 1) ^ 30537 < 2 ^ 48400 * 134217729 ^ 30537`, proves unconditionally:
   **`30,537 * evenSteps p n + 1 ≤ 48,400 * oddSteps p n`** (`evenSteps / oddSteps < 1.5849625045`).
   Together with `c[62]` (`cycle_c62_even_odd_slope`), this pinches `e/o` to width **`< 3.782 × 10⁻⁹`**!
2. **Closed-Orbit `m`-Circuit `onesRuns` Conservation (`circuitOnesRunsSum`,
   `steiner_circuit_evenFall_le_onesRuns_balance`, `m_circuit_cycle_evenFall_le_onesRuns_sum`):**
   for every valid closed `m`-circuit cycle `(cs, n)`, total even-fall steps never exceed total
   binary `1`-runs across the rising Syracuse legs: **`evenFallSumCircuits cs ≤ circuitOnesRunsSum cs n`**.
3. **Upgraded `c[62]` Centillion-Scale Single-Crest `+1` Carry Avalanche (`m ≤ 18`):**
   proves `m_le_18_exists_crest_c62_centillion_avalanche` with `c[62]` precision!
-/

set_option exponentiation.threshold 131072 in
/-- Unconditional Global `(30537, 48400)` Upper Halving-Slope Bound Above `2^27 = 134,217,728`:
    for **every** nontrivial Collatz cycle `(n, p)` (with zero circuit-count restriction),
    `30,537 * evenSteps p n + 1 ≤ 48,400 * oddSteps p n`. -/
theorem nontrivial_cycle_30537_48400_upper_slope (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    30537 * evenSteps p n + 1 ≤ 48400 * oddSteps p n := by
  have hge := nontrivial_cycle_all_ge_134217729 n p hn hp hcyc hnontriv
  have ⟨_, hsand⟩ := eliahou_cycle_sandwich 134217729 n p hn hp hcyc (fun j _ _ => hge j)
  have hconv : (3 * 134217729 + 1) ^ 30537 < 2 ^ 48400 * 134217729 ^ 30537 := by decide
  have ho : 1 ≤ oddSteps p n := cycle_has_odd_step n p hn hp hcyc
  rcases Nat.lt_or_ge (30537 * evenSteps p n) (48400 * oddSteps p n) with hlt | hbad
  · exact hlt
  · exfalso
    have hpow_sand : (2 ^ (30537 * evenSteps p n)) * 134217729 ^ (30537 * oddSteps p n) ≤
        (3 * 134217729 + 1) ^ (30537 * oddSteps p n) := by
      have hp30 := Nat.pow_le_pow_left hsand 30537
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul,
          Nat.mul_comm (evenSteps p n) 30537, Nat.mul_comm (oddSteps p n) 30537] at hp30
      exact hp30
    have hpow_conv : ((3 * 134217729 + 1) ^ 30537) ^ (oddSteps p n) <
        (2 ^ 48400 * 134217729 ^ 30537) ^ (oddSteps p n) :=
      Nat.pow_lt_pow_left hconv (by omega)
    rw [← Nat.pow_mul, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hpow_conv
    have hpow_2 : 2 ^ (48400 * oddSteps p n) ≤ 2 ^ (30537 * evenSteps p n) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) hbad
    have hpow_mid : 2 ^ (48400 * oddSteps p n) * 134217729 ^ (30537 * oddSteps p n) ≤
        2 ^ (30537 * evenSteps p n) * 134217729 ^ (30537 * oddSteps p n) :=
      Nat.mul_le_mul_right _ hpow_2
    exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_trans hpow_mid hpow_sand) hpow_conv)

/-- Cumulative binary `1`-runs `∑ onesRuns` along all rising Syracuse steps in circuit chain `cs`. -/
def circuitOnesRunsSum : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | (a, b) :: rest, x => sumOnesRuns a x + circuitOnesRunsSum rest (iterShortcut (a + b) x)

private theorem sumPopcountSyracuse_le_mul3Carries_add_onesRuns_34c (a x : Nat) :
    sumPopcountSyracuse a x ≤ sumMul3Carries a x + sumOnesRuns a x := by
  induction a with
  | zero => simp [sumPopcountSyracuse, sumMul3Carries, sumOnesRuns, sumBelow]
  | succ a ih =>
    have hk := kummer_popcount_add_carries (2 * iterSyracuse a x) (iterSyracuse a x)
    have h3 : 2 * iterSyracuse a x + iterSyracuse a x = 3 * iterSyracuse a x := by omega
    rw [h3, popcount_mul_two] at hk
    have hr := popcount_mul3_le_add_onesRuns (iterSyracuse a x)
    simp only [sumPopcountSyracuse, sumMul3Carries, sumOnesRuns, sumBelow] at ih ⊢
    omega

/-- Single-Circuit Even-Fall vs `onesRuns` Balance:
    on any valid circuit `(a, b, x)`, `popcount (iterShortcut (a + b) x) + b ≤ popcount x + sumOnesRuns a x`. -/
theorem steiner_circuit_evenFall_le_onesRuns_balance (a b x : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hodd : AllOddSteps a x) (heven : AllEvenSteps b (iterShortcut a x))
    (hnext : (iterShortcut (a + b) x) % 2 = 1) :
    popcount (iterShortcut (a + b) x) + b ≤ popcount x + sumOnesRuns a x := by
  have hbal := steiner_circuit_mul3_carry_balance a b x ha hb hodd heven hnext
  have hstep := sumPopcountSyracuse_le_mul3Carries_add_onesRuns_34c a x
  omega

private theorem m_circuit_evenFall_onesRuns_telescope_34c :
    ∀ (cs : List (Nat × Nat)) (x : Nat),
      ValidCircuits cs x →
      (iterShortcut (totalStepsCircuits cs) x) % 2 = 1 →
      popcount (iterShortcut (totalStepsCircuits cs) x) + evenFallSumCircuits cs ≤
        popcount x + circuitOnesRunsSum cs x
  | [], x, _, _ => by
    simp [totalStepsCircuits, iterShortcut, evenFallSumCircuits, circuitOnesRunsSum]
  | (a, b) :: rest, x, hv, hlast => by
    obtain ⟨ha, hb, hodd, heven, hrest⟩ := hv
    have hlast_rest : (iterShortcut (totalStepsCircuits rest) (iterShortcut (a + b) x)) % 2 = 1 := by
      rw [← iterShortcut_add (a + b) (totalStepsCircuits rest) x]
      exact hlast
    have hnext_odd : (iterShortcut (a + b) x) % 2 = 1 := by
      cases rest with
      | nil => simpa [totalStepsCircuits, iterShortcut] using hlast_rest
      | cons cd rest2 =>
        rcases cd with ⟨a', b'⟩
        obtain ⟨ha', _, hodd', _, _⟩ := hrest
        cases a' with
        | zero => omega
        | succ _ => exact hodd'.1
    have hstep := steiner_circuit_evenFall_le_onesRuns_balance a b x ha hb hodd heven hnext_odd
    have ih := m_circuit_evenFall_onesRuns_telescope_34c rest (iterShortcut (a + b) x) hrest hlast_rest
    have htot :
        iterShortcut (totalStepsCircuits ((a, b) :: rest)) x =
          iterShortcut (totalStepsCircuits rest) (iterShortcut (a + b) x) := by
      simp only [totalStepsCircuits]
      rw [iterShortcut_add]
    simp only [evenFallSumCircuits, circuitOnesRunsSum]
    rw [htot]
    omega

/-- Global Closed-Orbit `m`-Circuit `onesRuns` Law:
    along any closed valid circuit chain `(cs, n)`,
    `evenFallSumCircuits cs ≤ circuitOnesRunsSum cs n`. -/
theorem m_circuit_cycle_evenFall_le_onesRuns_sum (cs : List (Nat × Nat)) (n : Nat)
    (hv : ValidCircuits cs n) (hcyc : iterShortcut (totalStepsCircuits cs) n = n) :
    evenFallSumCircuits cs ≤ circuitOnesRunsSum cs n := by
  cases cs with
  | nil => simp [evenFallSumCircuits, circuitOnesRunsSum]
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
    have htel := m_circuit_evenFall_onesRuns_telescope_34c ((a, b) :: rest) n
      ⟨ha, hb, hodd, heven, hrest⟩ hlast
    rw [hcyc] at htel
    omega

private theorem pow_le_pow_exp_34c {b e1 e2 : Nat} (hb : 1 ≤ b) (h : e1 ≤ e2) :
    b ^ e1 ≤ b ^ e2 := by
  have hsp : e2 = e1 + (e2 - e1) := by omega
  rw [hsp, Nat.pow_add]
  have hpos : 1 ≤ b ^ (e2 - e1) := one_le_pow_pos b _ hb
  exact Nat.le_mul_of_pos_right _ hpos

private theorem pow_lt_pow_base_34c {a b e : Nat} (ha : a < b) (he : 1 ≤ e) :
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

private theorem stern_brocot_pos_gap_34c (p q A S : Nat)
    (_hp : 1 ≤ p) (hA : 1 ≤ A) (hconv : 2 ^ q < 3 ^ p) (hratio : 3 ^ A < 2 ^ S) :
    q * A + 1 ≤ p * S := by
  rcases Nat.lt_or_ge (p * S) (q * A + 1) with hbad | hgood
  · exfalso
    have hle : p * S ≤ q * A := by omega
    have h1 : (3 ^ p) ^ A < (2 ^ q) ^ A := by
      calc
        (3 ^ p) ^ A = 3 ^ (p * A) := (Nat.pow_mul 3 p A).symm
        _ = (3 ^ A) ^ p := by rw [Nat.mul_comm p A, Nat.pow_mul]
        _ < (2 ^ S) ^ p := pow_lt_pow_base_34c hratio _hp
        _ = 2 ^ (p * S) := by rw [← Nat.pow_mul, Nat.mul_comm S p]
        _ ≤ 2 ^ (q * A) := pow_le_pow_exp_34c (b := 2) (by decide) hle
        _ = (2 ^ q) ^ A := Nat.pow_mul 2 q A
    have h2 : (2 ^ q) ^ A < (3 ^ p) ^ A := pow_lt_pow_base_34c hconv hA
    omega
  · exact hgood

private theorem totalStepsCircuits_eq_add_34c :
    ∀ cs : List (Nat × Nat),
      totalStepsCircuits cs = totalOddCircuits cs + evenFallSumCircuits cs
  | [] => rfl
  | (a, b) :: rest => by
    have ih := totalStepsCircuits_eq_add_34c rest
    simp only [totalStepsCircuits, totalOddCircuits, evenFallSumCircuits]
    omega

/-- Upgraded `c[62]` Centillion-Scale Single-Crest `+1` Carry Avalanche (`m ≤ 18`):
    combining `conv_72722580972698292428980549124384_115262563797384656113699516516573` (`c[62]`)
    with `simons_de_weger_18_circuits_centillion_bound`, every nontrivial `m ≤ 18` circuit cycle visits
    at least one circuit crest whose single `+1` addition triggers
    `≥ 621,385,916,789,857,418,992,205,094,701,634,346,105,732,...` (`> 6.2138591678985741899 × 10³⁰¹`) carries! -/
theorem m_le_18_exists_crest_c62_centillion_avalanche (cs : List (Nat × Nat)) (n : Nat)
    (hne : cs ≠ []) (hm18 : cs.length ≤ 18) (hn : 1 ≤ n) (hv : ValidCircuits cs n)
    (hcyc : iterShortcut (totalStepsCircuits cs) n = n)
    (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    ∃ d a, 1 ≤ a ∧ (iterShortcut d n) % 2 = 1 ∧
      62138591678985741899220509470163434610573211116122194629363905213563530994987443902692159357195810929014643820217006623968258885867124201174944087792306796119011475609009073526164373460941206839865256180448146384721956838533980843375994325143762149954378799147650271260301114310948944995521714312881356 ≤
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
  have hslope62 :=
    stern_brocot_pos_gap_34c 72722580972698292428980549124384 115262563797384656113699516516573
      (totalOddCircuits cs) (totalStepsCircuits cs) (by decide) hA_pos
      conv_72722580972698292428980549124384_115262563797384656113699516516573 hratio
  have hsplit := totalStepsCircuits_eq_add_34c cs
  have heven_slope :
      42539982824686363684718967392189 * totalOddCircuits cs + 1 ≤
        72722580972698292428980549124384 * evenFallSumCircuits cs := by
    rw [hsplit] at hslope62
    omega
  let A_cent : Nat :=
    1912079233870266205527871157399417088986406605678074733645848214183103428062817828854633267450882199399558779946120542694770572680564809515746821603860165984133555131341534132380851398454679676277978408922216091988586723126458800548457799502650225959562849344132545706926811327235537825354829112946975299
  let B_lo : Nat :=
    1118494650221743354185969170462941822990317800090199503328550293844143557909773990248458868429524596722263588763906119231428659945608235621148993580261522330142206560962163323470958722296941723117574611248066634924995223093611655180767897852587718699178818384657704882685420057597081009919390857631864397
  have hB_gap : 72722580972698292428980549124384 * (B_lo - 1) <
      42539982824686363684718967392189 * A_cent + 1 := by
    decide
  have hA_mul : 42539982824686363684718967392189 * A_cent ≤
      42539982824686363684718967392189 * totalOddCircuits cs :=
    Nat.mul_le_mul_left _ hA_c
  have hB_le : B_lo ≤ evenFallSumCircuits cs := by
    rcases Nat.lt_or_ge (evenFallSumCircuits cs) B_lo with hlt | hge
    · exfalso
      have h1 : evenFallSumCircuits cs ≤ B_lo - 1 := Nat.le_pred_of_lt hlt
      have h2 := Nat.mul_le_mul_left 72722580972698292428980549124384 h1
      have h3 : 72722580972698292428980549124384 * evenFallSumCircuits cs <
          42539982824686363684718967392189 * A_cent + 1 := Nat.lt_of_le_of_lt h2 hB_gap
      have h4 : 42539982824686363684718967392189 * A_cent + 1 ≤
          42539982824686363684718967392189 * totalOddCircuits cs + 1 := Nat.add_le_add_right hA_mul 1
      have h5 : 42539982824686363684718967392189 * totalOddCircuits cs + 1 ≤
          72722580972698292428980549124384 * evenFallSumCircuits cs := heven_slope
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h3 (Nat.le_trans h4 h5))
    · exact hge
  have hcrest_eq := m_circuit_cycle_crest_avalanche_sum_eq cs n hv hcyc
  obtain ⟨d, a, ha, hd_odd, hmul⟩ := m_circuit_exists_crest_avalanche_mul_ge cs n hne hv
  refine ⟨d, a, ha, hd_odd, ?_⟩
  let K_aval : Nat :=
    62138591678985741899220509470163434610573211116122194629363905213563530994987443902692159357195810929014643820217006623968258885867124201174944087792306796119011475609009073526164373460941206839865256180448146384721956838533980843375994325143762149954378799147650271260301114310948944995521714312881355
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
    62138591678985741899220509470163434610573211116122194629363905213563530994987443902692159357195810929014643820217006623968258885867124201174944087792306796119011475609009073526164373460941206839865256180448146384721956838533980843375994325143762149954378799147650271260301114310948944995521714312881356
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
