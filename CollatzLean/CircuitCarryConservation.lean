import CollatzLean.CircuitPeakAvalanche
import CollatzLean.HigherConvergentC40C45

namespace CollatzLean

/-!
# Phase 31C: Steiner Circuit Carry Conservation & Crest `6.2138 × 10³⁰¹` Avalanche Floor

Extends Phase 30D (`CircuitPeakAvalanche.lean`) and Phase 31A (`HigherConvergentC40C45.lean`):

1. **Interior `+1` Carry Law (`steiner_circuit_interior_addOneCarry_eq_one`):**
   along every strictly interior rising step `j + 1 < a` of a valid circuit `(a, b, x)`,
   both `val2 (3 * iterSyracuse j x + 1) = 1` and `addCarries (3 * iterSyracuse j x) 1 = 1`.
2. **Circuit `v₂`-Sum & Kummer `×3`-Carry Balance (`steiner_circuit_sumSyracuseVal_eq`,
   `steiner_circuit_mul3_carry_balance`):**
   for any valid circuit `(a, b, x)` whose exit is odd,
   `sumSyracuseVal a x = a + b` and
   `popcount (iterShortcut (a + b) x) + sumMul3Carries a x + b = popcount x + sumPopcountSyracuse a x`.
3. **Closed-Orbit Crest Avalanche Sum (`m_circuit_cycle_crest_avalanche_sum_eq`):**
   on any closed valid circuit chain `(cs, n)`,
   `crestAvalancheSum cs n = evenFallSumCircuits cs + cs.length`.
4. **Centillion-Scale Single-Crest `+1` Carry Avalanche (`m_le_18_exists_crest_centillion_avalanche`):**
   via `conv_7736332199829210068325_12261796429850908150604` (`c[44]`) and
   `simons_de_weger_18_circuits_centillion_bound`, every nontrivial `m ≤ 18` circuit cycle visits
   at least one circuit crest whose single `+1` addition triggers
   **`≥ 6.213859 × 10³⁰¹`** binary carries!
-/

private theorem pow_pos_31c (b e : Nat) (hb : 1 ≤ b) : 1 ≤ b ^ e :=
  one_le_pow_pos b e hb

private theorem stern_brocot_pos_gap_31c (p q A S : Nat)
    (_hp : 1 ≤ p) (hA : 1 ≤ A) (hconv : 2 ^ q < 3 ^ p) (hratio : 3 ^ A < 2 ^ S) :
    q * A + 1 ≤ p * S := by
  rcases Nat.lt_or_ge (p * S) (q * A + 1) with hbad | hgood
  · exfalso
    have hle : p * S ≤ q * A := by omega
    have pow_lt : ∀ {u v e : Nat}, u < v → 1 ≤ e → u ^ e < v ^ e := by
      intro u v e hu he
      induction e with
      | zero => omega
      | succ e ih =>
        cases e with
        | zero => simpa using hu
        | succ e' =>
          have ih' := ih (by omega)
          rw [Nat.pow_succ, Nat.pow_succ]
          have h1 : u ^ (e' + 1) * u ≤ v ^ (e' + 1) * u := Nat.mul_le_mul_right u (Nat.le_of_lt ih')
          have hpos : 0 < v ^ (e' + 1) := one_le_pow_pos v _ (by omega)
          have h2 : v ^ (e' + 1) * u < v ^ (e' + 1) * v := Nat.mul_lt_mul_of_pos_left hu hpos
          exact Nat.lt_of_le_of_lt h1 h2
    have pow_exp : ∀ {b e1 e2 : Nat}, 1 ≤ b → e1 ≤ e2 → b ^ e1 ≤ b ^ e2 := by
      intro b e1 e2 hb' h12
      have hsp : e2 = e1 + (e2 - e1) := by omega
      rw [hsp, Nat.pow_add]
      have hp' : 1 ≤ b ^ (e2 - e1) := one_le_pow_pos b _ hb'
      exact Nat.le_mul_of_pos_right _ hp'
    have h1 : (3 ^ p) ^ A < (2 ^ q) ^ A := by
      calc
        (3 ^ p) ^ A = 3 ^ (p * A) := (Nat.pow_mul 3 p A).symm
        _ = (3 ^ A) ^ p := by rw [Nat.mul_comm p A, Nat.pow_mul]
        _ < (2 ^ S) ^ p := pow_lt hratio _hp
        _ = 2 ^ (p * S) := by rw [← Nat.pow_mul, Nat.mul_comm S p]
        _ ≤ 2 ^ (q * A) := pow_exp (by decide) hle
        _ = (2 ^ q) ^ A := Nat.pow_mul 2 q A
    have h2 : (2 ^ q) ^ A < (3 ^ p) ^ A := pow_lt hconv hA
    omega
  · exact hgood

/-- Interior `+1` Carry Law along every strictly interior rising step `j + 1 < a` of a circuit:
    `val2 (3 * iterSyracuse j x + 1) = 1` and `addCarries (3 * iterSyracuse j x) 1 = 1`. -/
theorem steiner_circuit_interior_addOneCarry_eq_one (a b x j : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hodd : AllOddSteps a x) (heven : AllEvenSteps b (iterShortcut a x)) (hj : j + 1 < a) :
    val2 (3 * iterSyracuse j x + 1) = 1 ∧ addCarries (3 * iterSyracuse j x) 1 = 1 := by
  have htrough := (one_circuit_trough_exact_val2 a b x ha hb hodd heven).1
  have hfac := two_pow_val2_mul_oddPart (x + 1) (by omega)
  rw [htrough] at hfac
  let w := oddPart (x + 1)
  have hw_pos : 1 ≤ w := oddPart_pos (x + 1) (by omega)
  have hx_eq : x = 2 ^ a * w - 1 := by
    dsimp [w]
    omega
  have hrail := iterSyracuse_two_pow_mul_sub_one_rail j a w hw_pos (by omega)
  have hstep := syracuseStep_two_pow_mul_sub_one_rail (a - j) (3 ^ j * w)
    (Nat.mul_pos (pow_pos_31c 3 j (by decide)) hw_pos) (by omega)
  have hv1 : val2 (3 * iterSyracuse j x + 1) = 1 := by
    rw [hx_eq, hrail.1]
    exact hstep.1
  have hcar1 : addCarries (3 * iterSyracuse j x) 1 = 1 := by
    rw [addCarries_plus_one_eq_val2]
    exact hv1
  exact ⟨hv1, hcar1⟩

/-- Exact Circuit `v₂`-Sum Identity:
    for every valid circuit `(a, b, x)` (`1 ≤ a`, `1 ≤ b`) whose exit `iterShortcut (a + b) x`
    is odd, `sumSyracuseVal a x = a + b`. -/
theorem steiner_circuit_sumSyracuseVal_eq (a b x : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hodd : AllOddSteps a x) (heven : AllEvenSteps b (iterShortcut a x))
    (hnext_odd : (iterShortcut (a + b) x) % 2 = 1) :
    sumSyracuseVal a x = a + b := by
  have htrough := (one_circuit_trough_exact_val2 a b x ha hb hodd heven).1
  have hfac := two_pow_val2_mul_oddPart (x + 1) (by omega)
  rw [htrough] at hfac
  let w := oddPart (x + 1)
  have hw_pos : 1 ≤ w := oddPart_pos (x + 1) (by omega)
  have hx_eq : x = 2 ^ a * w - 1 := by
    dsimp [w]
    omega
  have hrail := iterSyracuse_two_pow_mul_sub_one_rail (a - 1) a w hw_pos (by omega)
  have hcrest := (steiner_circuit_crest_avalanche_eq a b x ha hb hodd heven hnext_odd).2.2.1
  have ha_sp : a = (a - 1) + 1 := by omega
  have hval_split : sumSyracuseVal a x =
      sumSyracuseVal (a - 1) x + val2 (3 * iterSyracuse (a - 1) x + 1) := by
    calc
      sumSyracuseVal a x = sumSyracuseVal ((a - 1) + 1) x := congrArg (fun k => sumSyracuseVal k x) ha_sp
      _ = sumSyracuseVal (a - 1) x + val2 (3 * iterSyracuse (a - 1) x + 1) := rfl
  rw [hval_split, hx_eq, hrail.2, ← hx_eq, hcrest]
  omega

/-- Exact Circuit `×3`-Carry Balance Identity:
    for any valid circuit `(a, b, x)` with odd exit,
    `popcount (iterShortcut (a + b) x) + sumMul3Carries a x + b = popcount x + sumPopcountSyracuse a x`. -/
theorem steiner_circuit_mul3_carry_balance (a b x : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hodd : AllOddSteps a x) (heven : AllEvenSteps b (iterShortcut a x))
    (hnext_odd : (iterShortcut (a + b) x) % 2 = 1) :
    popcount (iterShortcut (a + b) x) + sumMul3Carries a x + b =
      popcount x + sumPopcountSyracuse a x := by
  have hbal := syracuse_telescope_balance a x
  have hval := steiner_circuit_sumSyracuseVal_eq a b x ha hb hodd heven hnext_odd
  have heq := (steiner_circuit_eq_syracuse_steps a b x ha hb hodd heven hnext_odd).1
  rw [← heq, hval] at hbal
  omega

/-- Total even falling steps `∑ b_i` along a circuit chain `cs`. -/
def evenFallSumCircuits : List (Nat × Nat) → Nat
  | [] => 0
  | (_, b) :: rest => b + evenFallSumCircuits rest

/-- Total crest `+1` carry avalanches along a circuit chain `cs` starting at `x`. -/
def crestAvalancheSum : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | (a, b) :: rest, x =>
      addCarries (3 * iterSyracuse (a - 1) x) 1 + crestAvalancheSum rest (iterShortcut (a + b) x)

/-- Exact splitting of total shortcut steps into rising odd steps plus falling even steps:
    `totalStepsCircuits cs = totalOddCircuits cs + evenFallSumCircuits cs`. -/
theorem totalStepsCircuits_eq_odd_add_evenFall (cs : List (Nat × Nat)) :
    totalStepsCircuits cs = totalOddCircuits cs + evenFallSumCircuits cs := by
  induction cs with
  | nil => simp [totalStepsCircuits, totalOddCircuits, evenFallSumCircuits]
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    simp only [totalStepsCircuits, totalOddCircuits, evenFallSumCircuits] at ih ⊢
    omega

private theorem crestAvalancheSum_eq_aux :
    ∀ (cs : List (Nat × Nat)) (x : Nat),
      ValidCircuits cs x →
      (iterShortcut (totalStepsCircuits cs) x) % 2 = 1 →
      crestAvalancheSum cs x = evenFallSumCircuits cs + cs.length := by
  intro cs
  induction cs with
  | nil =>
    intro x _ _
    simp [crestAvalancheSum, evenFallSumCircuits]
  | cons ab rest ih =>
    intro x hv hlast
    rcases ab with ⟨a, b⟩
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
    have hcrest := (steiner_circuit_crest_avalanche_eq a b x ha hb hodd heven hnext_odd).2.2.2
    have ih' := ih (iterShortcut (a + b) x) hrest hlast_rest
    simp only [crestAvalancheSum, evenFallSumCircuits, List.length_cons]
    omega

/-- Global Closed-Orbit Crest Avalanche Conservation:
    on any closed valid circuit chain `(cs, n)`,
    `crestAvalancheSum cs n = evenFallSumCircuits cs + cs.length`. -/
theorem m_circuit_cycle_crest_avalanche_sum_eq (cs : List (Nat × Nat)) (n : Nat)
    (hv : ValidCircuits cs n) (hcyc : iterShortcut (totalStepsCircuits cs) n = n) :
    crestAvalancheSum cs n = evenFallSumCircuits cs + cs.length := by
  cases cs with
  | nil => simp [crestAvalancheSum, evenFallSumCircuits]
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
    exact crestAvalancheSum_eq_aux ((a, b) :: rest) n ⟨ha, hb, hodd, heven, hrest⟩ hlast

private theorem crestAvalancheSum_exists_ge_aux :
    ∀ (cs : List (Nat × Nat)) (x : Nat),
      cs ≠ [] → ValidCircuits cs x →
      ∃ d a, 1 ≤ a ∧ (iterShortcut d x) % 2 = 1 ∧
        crestAvalancheSum cs x ≤
          cs.length * addCarries (3 * iterSyracuse (a - 1) (iterShortcut d x)) 1 := by
  intro cs
  induction cs with
  | nil =>
    intro _ hne _
    exact absurd rfl hne
  | cons ab rest ih =>
    intro x _ hv
    rcases ab with ⟨a, b⟩
    obtain ⟨ha, hb, hodd, heven, hrest⟩ := hv
    have hx_odd : x % 2 = 1 := by
      cases a with
      | zero => omega
      | succ _ => exact hodd.1
    let c0 := addCarries (3 * iterSyracuse (a - 1) x) 1
    cases rest with
    | nil =>
      refine ⟨0, a, ha, ?_, ?_⟩
      · simpa [iterShortcut] using hx_odd
      · simp [crestAvalancheSum, iterShortcut]
    | cons cd rest2 =>
      obtain ⟨d', a', ha', hd'_odd, hd'_le⟩ := ih (iterShortcut (a + b) x) (by simp) hrest
      let cr := addCarries (3 * iterSyracuse (a' - 1) (iterShortcut d' (iterShortcut (a + b) x))) 1
      by_cases hcmp : cr ≤ c0
      · refine ⟨0, a, ha, ?_, ?_⟩
        · simpa [iterShortcut] using hx_odd
        · have hmul : (cd :: rest2).length * cr ≤ (cd :: rest2).length * c0 :=
            Nat.mul_le_mul_left _ hcmp
          have htot : crestAvalancheSum (cd :: rest2) (iterShortcut (a + b) x) ≤
              (cd :: rest2).length * c0 := Nat.le_trans hd'_le hmul
          have hlen : ((a, b) :: cd :: rest2).length = (cd :: rest2).length + 1 := rfl
          rw [hlen, Nat.add_mul, Nat.one_mul]
          simp only [crestAvalancheSum, iterShortcut]
          change c0 + crestAvalancheSum (cd :: rest2) (iterShortcut (a + b) x) ≤
              (cd :: rest2).length * c0 + c0
          omega
      · refine ⟨(a + b) + d', a', ha', ?_, ?_⟩
        · rw [iterShortcut_add]
          exact hd'_odd
        · have hlt : c0 ≤ cr := by omega
          have hlen : ((a, b) :: cd :: rest2).length = (cd :: rest2).length + 1 := rfl
          rw [iterShortcut_add, hlen, Nat.add_mul, Nat.one_mul]
          simp only [crestAvalancheSum]
          change c0 + crestAvalancheSum (cd :: rest2) (iterShortcut (a + b) x) ≤
              (cd :: rest2).length * cr + cr
          change crestAvalancheSum (cd :: rest2) (iterShortcut (a + b) x) ≤
              (cd :: rest2).length * cr at hd'_le
          omega

/-- Pigeonhole Crest Avalanche Bound along any nonempty valid `m`-circuit chain:
    there exists a circuit trough iterate `iterShortcut d n` with rise `a ≥ 1` whose crest
    `+1`-carry avalanche satisfies `crestAvalancheSum cs n ≤ cs.length * addCarries (3 * x_top) 1`. -/
theorem m_circuit_exists_crest_avalanche_mul_ge (cs : List (Nat × Nat)) (n : Nat)
    (hne : cs ≠ []) (hv : ValidCircuits cs n) :
    ∃ d a, 1 ≤ a ∧ (iterShortcut d n) % 2 = 1 ∧
      crestAvalancheSum cs n ≤
        cs.length * addCarries (3 * iterSyracuse (a - 1) (iterShortcut d n)) 1 :=
  crestAvalancheSum_exists_ge_aux cs n hne hv

private theorem totalStepsCircuits_eq_add_31c :
    ∀ cs : List (Nat × Nat),
      totalStepsCircuits cs = totalOddCircuits cs + evenFallSumCircuits cs
  | [] => rfl
  | (a, b) :: rest => by
    have ih := totalStepsCircuits_eq_add_31c rest
    simp only [totalStepsCircuits, totalOddCircuits, evenFallSumCircuits]
    omega

/-- Centillion-Scale Single-Crest `+1` Carry Avalanche (`m ≤ 18`):
    combining `conv_7736332199829210068325_12261796429850908150604` (`c[44]`) with
    `simons_de_weger_18_circuits_centillion_bound`, every nontrivial `m ≤ 18` circuit cycle visits
    at least one circuit crest whose single `+1` carry cascade triggers
    **`62,138,591,678,985,741,899,220,509,470,163,434,610,573,210,677,300,630,175,588,343,094,448,907,461,939,733,577,504,410,697,215,872,726,510,905,942,286,415,192,714,520,337,037,130,060,446,043,850,044,735,668,361,968,609,937,140,790,497,395,027,622,441,587,238,544,530,142,957,312,917,967,124,082,386,445,894,669,149,946,974,289,458,889,691,428,819,728,384,813,048,450,309,501,195,256,667,338,023,375,523`**
    (`> 6.2138 × 10³⁰¹`) binary carries! -/
theorem m_le_18_exists_crest_centillion_avalanche (cs : List (Nat × Nat)) (n : Nat)
    (hne : cs ≠ []) (hm18 : cs.length ≤ 18) (hn : 1 ≤ n) (hv : ValidCircuits cs n)
    (hcyc : iterShortcut (totalStepsCircuits cs) n = n)
    (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    ∃ d a, 1 ≤ a ∧ (iterShortcut d n) % 2 = 1 ∧
      62138591678985741899220509470163434610573210677300630175588343094448907461939733577504410697215872726510905942286415192714520337037130060446043850044735668361968609937140790497395027622441587238544530142957312917967124082386445894669149946974289458889691428819728384813048450309501195256667338023375523 ≤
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
  have hslope44 :=
    stern_brocot_pos_gap_31c 7736332199829210068325 12261796429850908150604
      (totalOddCircuits cs) (totalStepsCircuits cs) (by decide) hA_pos
      conv_7736332199829210068325_12261796429850908150604 hratio
  have hsplit := totalStepsCircuits_eq_add_31c cs
  have heven_slope :
      4525464230021698082279 * totalOddCircuits cs + 1 ≤
        7736332199829210068325 * evenFallSumCircuits cs := by
    rw [hsplit] at hslope44
    omega
  let A_cent : Nat :=
    1912079233870266205527871157399417088986406605678074733645848214183103428062817828854633267450882199399558779946120542694770572680564809515746821603860165984133555131341534132380851398454679676277978408922216091988586723126458800548457799502650225959562849344132545706926811327235537825354829112946975299
  let B_lo : Nat :=
    1118494650221743354185969170462941822990317792191411343160590175700080334314915204395079392549885709077196306961155473468861366066668341088028789300805242030515434978868534228953110497203948570293801542573231632523408233482956026104044699045537210260014445718755110926634872105571021514620012084420759400
  have hB_gap : 7736332199829210068325 * (B_lo - 1) < 4525464230021698082279 * A_cent + 1 := by
    decide
  have hA_mul : 4525464230021698082279 * A_cent ≤ 4525464230021698082279 * totalOddCircuits cs :=
    Nat.mul_le_mul_left _ hA_c
  have hB_le : B_lo ≤ evenFallSumCircuits cs := by
    rcases Nat.lt_or_ge (evenFallSumCircuits cs) B_lo with hlt | hge
    · exfalso
      have h1 : evenFallSumCircuits cs ≤ B_lo - 1 := Nat.le_pred_of_lt hlt
      have h2 := Nat.mul_le_mul_left 7736332199829210068325 h1
      have h3 : 7736332199829210068325 * evenFallSumCircuits cs <
          4525464230021698082279 * A_cent + 1 := Nat.lt_of_le_of_lt h2 hB_gap
      have h4 : 4525464230021698082279 * A_cent + 1 ≤
          4525464230021698082279 * totalOddCircuits cs + 1 := Nat.add_le_add_right hA_mul 1
      have h5 : 4525464230021698082279 * totalOddCircuits cs + 1 ≤
          7736332199829210068325 * evenFallSumCircuits cs := heven_slope
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h3 (Nat.le_trans h4 h5))
    · exact hge
  have hcrest_eq := m_circuit_cycle_crest_avalanche_sum_eq cs n hv hcyc
  obtain ⟨d, a, ha, hd_odd, hmul⟩ := m_circuit_exists_crest_avalanche_mul_ge cs n hne hv
  refine ⟨d, a, ha, hd_odd, ?_⟩
  let K_aval : Nat :=
    62138591678985741899220509470163434610573210677300630175588343094448907461939733577504410697215872726510905942286415192714520337037130060446043850044735668361968609937140790497395027622441587238544530142957312917967124082386445894669149946974289458889691428819728384813048450309501195256667338023375522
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
    62138591678985741899220509470163434610573210677300630175588343094448907461939733577504410697215872726510905942286415192714520337037130060446043850044735668361968609937140790497395027622441587238544530142957312917967124082386445894669149946974289458889691428819728384813048450309501195256667338023375523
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
