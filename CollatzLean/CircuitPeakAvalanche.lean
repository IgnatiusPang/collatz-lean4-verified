import CollatzLean.CircuitTroughPopcount

namespace CollatzLean

/-!
# Phase 30D: Steiner Circuit Peak Popcounts, Crest `(b + 1)`-Avalanches, & `m ≤ 18` Peak Floor

Dualizes Phase 29C (`CircuitTroughPopcount.lean`: entry troughs `val2 (x + 1) = a`) to circuit
**crests** and **exits** (`3 ^ a * oddPart (x + 1) = 2 ^ b * iterShortcut (a + b) x + 1`):

1. **Exact Peak Popcount Identity (`steiner_circuit_peak_popcount_eq`):**
   for every valid circuit `(a, b, x)` (`1 ≤ a, b`),
   `popcount (3 ^ a * oddPart (x + 1)) = popcount (iterShortcut (a + b) x) + 1` and
   `popcount (iterShortcut a x) = popcount (iterShortcut (a + b) x)`.
2. **Exact Crest `(b + 1)`-Avalanche Conservation (`steiner_circuit_crest_avalanche_eq`):**
   at the top Syracuse vertex `x_top := iterSyracuse (a - 1) x`, the exit step triggers a
   binary `+1`-carry avalanche of exact length `b + 1`:
   `val2 (3 * x_top + 1) = b + 1` and `addCarries (3 * x_top) 1 = b + 1`.
3. **Peak-to-Next-Rise Coupling & Global Cycle Sum Law:**
   * `steiner_two_circuit_next_rise_le_peak_popcount`: `a₂ + 1 ≤ popcount (3 ^ a₁ * oddPart (x + 1))`
   * `m_circuit_cycle_peak_popcount_sum_eq`: for any closed circuit chain `(cs, n)`,
     `peakPopcountSum cs n = troughPopcountSum cs n + cs.length` and
     `totalOddCircuits cs + cs.length ≤ peakPopcountSum cs n`.
4. **Single-Peak `1.0622 × 10^302` Popcount Floor (`m_le_18_exists_peak_centillion_popcount`):**
   upgrades Phase 29C by `+1` to circuit peaks along every closed `m ≤ 18` circuit cycle.
-/

private theorem pow_pos_30d (b e : Nat) (hb : 1 ≤ b) : 1 ≤ b ^ e :=
  one_le_pow_pos b e hb

private theorem allEvenSteps_iterShortcut_eq_30d :
    ∀ (b y : Nat), AllEvenSteps b y → y = 2 ^ b * iterShortcut b y := by
  intro b
  induction b with
  | zero =>
    intro y _
    simp [iterShortcut]
  | succ b ih =>
    intro y heven
    obtain ⟨hy0, hrest⟩ := heven
    have hs : shortcutStep y = y / 2 := by
      unfold shortcutStep
      split <;> omega
    have hb1 : b + 1 = 1 + b := by omega
    have hrec := ih (shortcutStep y) hrest
    rw [hs] at hrec
    have hit : iterShortcut (b + 1) y = iterShortcut b (y / 2) := by
      rw [hb1, iterShortcut_add, ← hs]
      rfl
    have hy_eq : y = 2 * (y / 2) := by omega
    rw [hit, Nat.pow_succ, Nat.mul_comm (2 ^ b) 2, Nat.mul_assoc, ← hrec]
    exact hy_eq

private theorem popcount_two_pow_mul_30d (b y : Nat) :
    popcount (2 ^ b * y) = popcount y := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ b) 2, Nat.mul_assoc, popcount_mul_two, ih]

private theorem two_pow_ge_two_30d (b : Nat) (hb : 1 ≤ b) : 2 ≤ 2 ^ b := by
  have hsp : b = (b - 1) + 1 := by omega
  rw [hsp, Nat.pow_succ]
  have hp := pow_pos_30d 2 (b - 1) (by decide)
  omega

/-- Exact Circuit Peak Hamming Weight Theorem:
    for EVERY valid circuit `(a, b, x)` (`1 ≤ a`, `1 ≤ b`),
    `popcount (3 ^ a * oddPart (x + 1)) = popcount (iterShortcut (a + b) x) + 1` and
    `popcount (iterShortcut a x) = popcount (iterShortcut (a + b) x)`. -/
theorem steiner_circuit_peak_popcount_eq (a b x : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hodd : AllOddSteps a x) (heven : AllEvenSteps b (iterShortcut a x)) :
    popcount (3 ^ a * oddPart (x + 1)) = popcount (iterShortcut (a + b) x) + 1 ∧
    popcount (iterShortcut a x) = popcount (iterShortcut (a + b) x) := by
  have hred := one_circuit_reduced_oddPart_eq a b x ha hb hodd heven
  have h2b : 2 ≤ 2 ^ b := two_pow_ge_two_30d b hb
  have hpop_pk : popcount (3 ^ a * oddPart (x + 1)) = popcount (iterShortcut (a + b) x) + 1 := by
    rw [← hred, popcount_add_mul_two_pow b (iterShortcut (a + b) x) 1 (by omega), popcount_one]
  have hfall := allEvenSteps_iterShortcut_eq_30d b (iterShortcut a x) heven
  rw [← iterShortcut_add] at hfall
  have hpop_top : popcount (iterShortcut a x) = popcount (iterShortcut (a + b) x) := by
    rw [hfall, popcount_two_pow_mul_30d]
  exact ⟨hpop_pk, hpop_top⟩

private theorem oddPart_two_pow_mul_odd_30d (e u : Nat) (hu : u % 2 = 1) (hu_pos : 1 ≤ u) :
    oddPart (2 ^ e * u) = u := by
  induction e with
  | zero =>
    rw [Nat.pow_zero, Nat.one_mul, oddPart]
    split <;> omega
  | succ e ih =>
    have hpow : 2 ^ (e + 1) * u = 2 * (2 ^ e * u) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ e) 2, Nat.mul_assoc]
    have hc : 0 < 2 * (2 ^ e * u) ∧ (2 * (2 ^ e * u)) % 2 = 0 :=
      ⟨Nat.mul_pos (by decide) (Nat.mul_pos (pow_pos_30d 2 e (by decide)) hu_pos), by omega⟩
    rw [hpow, oddPart]
    simp only [hc, and_self, ↓reduceDIte]
    have hd : (2 * (2 ^ e * u)) / 2 = 2 ^ e * u := Nat.mul_div_cancel_left _ (by decide)
    rw [hd, ih]

private theorem val2_two_mul_30d (y : Nat) (hy : 1 ≤ y) : val2 (2 * y) = val2 y + 1 := by
  have hc : 0 < 2 * y ∧ (2 * y) % 2 = 0 := ⟨by omega, by omega⟩
  rw [val2]
  simp only [hc, and_self, ↓reduceDIte]
  have hd : (2 * y) / 2 = y := Nat.mul_div_cancel_left y (by decide)
  rw [hd]

private theorem val2_of_odd_30d (y : Nat) (hy : y % 2 = 1) : val2 y = 0 := by
  rw [val2]
  split <;> omega

private theorem val2_two_pow_mul_odd_30d (e u : Nat) (hu : u % 2 = 1) (hu_pos : 1 ≤ u) :
    val2 (2 ^ e * u) = e := by
  induction e with
  | zero =>
    rw [Nat.pow_zero, Nat.one_mul]
    exact val2_of_odd_30d u hu
  | succ e ih =>
    have hpow : 2 ^ (e + 1) * u = 2 * (2 ^ e * u) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ e) 2, Nat.mul_assoc]
    have hp : 1 ≤ 2 ^ e * u := Nat.mul_pos (pow_pos_30d 2 e (by decide)) hu_pos
    rw [hpow, val2_two_mul_30d _ hp, ih]

/-- Exact Crest `+1`-Carry Avalanche Theorem:
    at the top Syracuse vertex `x_top := iterSyracuse (a - 1) x` of any circuit `(a, b, x)`
    with odd exit `iterShortcut (a + b) x`:
    1. `x_top = 2 * (3 ^ (a - 1) * oddPart (x + 1)) - 1`
    2. `popcount x_top = 1 + popcount (3 ^ (a - 1) * oddPart (x + 1) - 1)`
    3. `val2 (3 * x_top + 1) = b + 1`
    4. `addCarries (3 * x_top) 1 = b + 1`. -/
theorem steiner_circuit_crest_avalanche_eq (a b x : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hodd : AllOddSteps a x) (heven : AllEvenSteps b (iterShortcut a x))
    (hnext_odd : (iterShortcut (a + b) x) % 2 = 1) :
    let x_top := iterSyracuse (a - 1) x
    x_top = 2 * (3 ^ (a - 1) * oddPart (x + 1)) - 1 ∧
    popcount x_top = 1 + popcount (3 ^ (a - 1) * oddPart (x + 1) - 1) ∧
    val2 (3 * x_top + 1) = b + 1 ∧
    addCarries (3 * x_top) 1 = b + 1 := by
  intro x_top
  have htrough := (one_circuit_trough_exact_val2 a b x ha hb hodd heven).1
  have hfac := two_pow_val2_mul_oddPart (x + 1) (by omega)
  rw [htrough] at hfac
  let w := oddPart (x + 1)
  have hw_pos : 1 ≤ w := oddPart_pos (x + 1) (by omega)
  have hx_eq : x = 2 ^ a * w - 1 := by
    dsimp [w]
    omega
  have ha_sub : a - (a - 1) = 1 := by omega
  have hrail := iterSyracuse_two_pow_mul_sub_one_rail (a - 1) a w hw_pos (by omega)
  have hxtop_eq : x_top = 2 * (3 ^ (a - 1) * w) - 1 := by
    dsimp [x_top]
    rw [hx_eq, hrail.1, ha_sub, Nat.pow_one]
  have hpop_eq : popcount x_top = 1 + popcount (3 ^ (a - 1) * w - 1) := by
    dsimp [x_top]
    have h0 := rising_rail_step_popcount (a - 1) a w hw_pos (by omega)
    rw [← hx_eq, ha_sub] at h0
    exact h0
  have hred := one_circuit_reduced_oddPart_eq a b x ha hb hodd heven
  let y := iterShortcut (a + b) x
  have hy_pos : 1 ≤ y := by
    dsimp [y]
    have h3pos : 1 ≤ 3 ^ a * w := Nat.mul_pos (pow_pos_30d 3 a (by decide)) hw_pos
    have h2b_pos : 1 ≤ 2 ^ b := pow_pos_30d 2 b (by decide)
    omega
  have h3a : 3 ^ a = 3 * 3 ^ (a - 1) := by
    have hsp : a = (a - 1) + 1 := by omega
    calc
      3 ^ a = 3 ^ ((a - 1) + 1) := congrArg (3 ^ ·) hsp
      _ = 3 ^ (a - 1) * 3 := Nat.pow_succ 3 (a - 1)
      _ = 3 * 3 ^ (a - 1) := Nat.mul_comm _ 3
  have hpos_m1 : 1 ≤ 3 ^ (a - 1) * w := Nat.mul_pos (pow_pos_30d 3 (a - 1) (by decide)) hw_pos
  have h3xtop_plus1 : 3 * x_top + 1 = 2 ^ (b + 1) * y := by
    have h1 : 3 * x_top + 1 = 2 * (3 ^ a * w - 1) := by
      have hmul3 : 3 * (2 * (3 ^ (a - 1) * w)) = 2 * (3 ^ a * w) := by
        rw [h3a, Nat.mul_left_comm 3 2, ← Nat.mul_assoc 3 (3 ^ (a - 1)) w]
      have hpos_a : 1 ≤ 3 ^ a * w := Nat.mul_pos (pow_pos_30d 3 a (by decide)) hw_pos
      rw [hxtop_eq]
      omega
    have h2 : 3 ^ a * w - 1 = 2 ^ b * y := by
      dsimp [w, y]
      omega
    rw [h1, h2, Nat.pow_succ, Nat.mul_comm (2 ^ b) 2, Nat.mul_assoc]
  have hval_eq : val2 (3 * x_top + 1) = b + 1 := by
    rw [h3xtop_plus1]
    exact val2_two_pow_mul_odd_30d (b + 1) y hnext_odd hy_pos
  have hcar_eq : addCarries (3 * x_top) 1 = b + 1 := by
    have h3x_sub : 3 * x_top = 2 ^ (b + 1) * y - 1 := by omega
    have hk := kummer_popcount_add_carries (3 * x_top) 1
    rw [h3xtop_plus1, popcount_one] at hk
    have hp1 : popcount (2 ^ (b + 1) * y) = popcount y := popcount_two_pow_mul_30d (b + 1) y
    have hp2 : popcount (3 * x_top) = (b + 1) + popcount (y - 1) := by
      rw [h3x_sub, popcount_two_pow_mul_sub_one (b + 1) y hy_pos]
    have hy_pop : popcount y = popcount (y - 1) + 1 := by
      have hy_eq : y = 2 * (y / 2) + 1 := by omega
      have hym1_eq : y - 1 = 2 * (y / 2) := by omega
      have hpa : popcount y = 1 + popcount (y / 2) := by
        calc
          popcount y = popcount (2 * (y / 2) + 1) := congrArg popcount hy_eq
          _ = 1 + popcount (y / 2) := popcount_two_mul_add_one (y / 2)
      have hpb : popcount (y - 1) = popcount (y / 2) := by
        calc
          popcount (y - 1) = popcount (2 * (y / 2)) := congrArg popcount hym1_eq
          _ = popcount (y / 2) := popcount_mul_two (y / 2)
      omega
    omega
  exact ⟨hxtop_eq, hpop_eq, hval_eq, hcar_eq⟩

/-- Peak-to-Next-Rise Coupling:
    along any valid `2`-circuit prefix `[(a₁, b₁), (a₂, b₂)]`, the peak Hamming weight of the
    first circuit strictly bounds the entry rise length `a₂` of the second circuit:
    `a₂ + 1 ≤ popcount (3 ^ a₁ * oddPart (x + 1))`. -/
theorem steiner_two_circuit_next_rise_le_peak_popcount (a1 b1 a2 b2 x : Nat)
    (hv : ValidCircuits [(a1, b1), (a2, b2)] x) :
    a2 + 1 ≤ popcount (3 ^ a1 * oddPart (x + 1)) := by
  simp only [ValidCircuits] at hv
  obtain ⟨ha1, hb1, hodd1, heven1, ha2, hb2, hodd2, heven2, _⟩ := hv
  have h1 := (steiner_circuit_peak_popcount_eq a1 b1 x ha1 hb1 hodd1 heven1).1
  have h2 := (steiner_circuit_trough_popcount_eq a2 b2 (iterShortcut (a1 + b1) x) ha2 hb2 hodd2 heven2).2
  omega

/-- Sum of peak Hamming weights `s₂(3^a · oddPart (x + 1))` across circuit chain `cs`. -/
def peakPopcountSum : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | (a, b) :: rest, x =>
      popcount (3 ^ a * oddPart (x + 1)) + peakPopcountSum rest (iterShortcut (a + b) x)

/-- Telescoping Peak vs. Trough Popcount Balance Along Any Valid `m`-Circuit Chain:
    `peakPopcountSum cs x + popcount x = troughPopcountSum cs x + popcount (iterShortcut (totalStepsCircuits cs) x) + cs.length`. -/
theorem m_circuit_peak_popcount_sum_eq_shifted_troughs (cs : List (Nat × Nat)) (x : Nat)
    (hv : ValidCircuits cs x) :
    peakPopcountSum cs x + popcount x =
      troughPopcountSum cs x + popcount (iterShortcut (totalStepsCircuits cs) x) + cs.length := by
  induction cs generalizing x with
  | nil => simp [peakPopcountSum, troughPopcountSum, totalStepsCircuits, iterShortcut]
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    obtain ⟨ha, hb, hodd, heven, hrest⟩ := hv
    have hpk := (steiner_circuit_peak_popcount_eq a b x ha hb hodd heven).1
    have hrec := ih (iterShortcut (a + b) x) hrest
    simp only [peakPopcountSum, troughPopcountSum, totalStepsCircuits, List.length_cons]
    rw [iterShortcut_add (a + b) (totalStepsCircuits rest) x]
    omega

/-- Global Cycle Peak-Sum Law:
    on any closed circuit cycle `(cs, n)`,
    `peakPopcountSum cs n = troughPopcountSum cs n + cs.length` and
    `totalOddCircuits cs + cs.length ≤ peakPopcountSum cs n`. -/
theorem m_circuit_cycle_peak_popcount_sum_eq (cs : List (Nat × Nat)) (n : Nat)
    (hv : ValidCircuits cs n) (hcyc : iterShortcut (totalStepsCircuits cs) n = n) :
    peakPopcountSum cs n = troughPopcountSum cs n + cs.length ∧
    totalOddCircuits cs + cs.length ≤ peakPopcountSum cs n := by
  have hshift := m_circuit_peak_popcount_sum_eq_shifted_troughs cs n hv
  rw [hcyc] at hshift
  have hpk : peakPopcountSum cs n = troughPopcountSum cs n + cs.length := by omega
  have htrough := m_circuit_trough_popcount_sum_ge_odd cs n hv
  exact ⟨hpk, by omega⟩

/-- Pigeonhole Peak Popcount Bound along any nonempty valid `m`-circuit chain:
    there exists a circuit trough iterate `iterShortcut d x` with rise `a ≥ 1` satisfying
    `peakPopcountSum cs x ≤ cs.length * popcount (3 ^ a * oddPart (iterShortcut d x + 1))`. -/
theorem m_circuit_exists_peak_popcount_mul_ge (cs : List (Nat × Nat)) (x : Nat)
    (hne : cs ≠ []) (hv : ValidCircuits cs x) :
    ∃ d a, 1 ≤ a ∧ (iterShortcut d x) % 2 = 1 ∧
      peakPopcountSum cs x ≤ cs.length * popcount (3 ^ a * oddPart (iterShortcut d x + 1)) := by
  induction cs generalizing x with
  | nil => exact absurd rfl hne
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    obtain ⟨ha, hb, hodd, heven, hrest⟩ := hv
    have hx_odd : x % 2 = 1 := by
      cases a with
      | zero => omega
      | succ _ => exact hodd.1
    let p0 := popcount (3 ^ a * oddPart (x + 1))
    cases rest with
    | nil =>
      refine ⟨0, a, ha, ?_, ?_⟩
      · simpa [iterShortcut] using hx_odd
      · simp [peakPopcountSum, iterShortcut]
    | cons cd rest2 =>
      obtain ⟨d', a', ha', hd'_odd, hd'_le⟩ := ih (iterShortcut (a + b) x) (by simp) hrest
      let y := iterShortcut d' (iterShortcut (a + b) x)
      let pr := popcount (3 ^ a' * oddPart (y + 1))
      by_cases hcmp : pr ≤ p0
      · refine ⟨0, a, ha, ?_, ?_⟩
        · simpa [iterShortcut] using hx_odd
        · have hmul : (cd :: rest2).length * pr ≤ (cd :: rest2).length * p0 :=
            Nat.mul_le_mul_left _ hcmp
          have htot : peakPopcountSum (cd :: rest2) (iterShortcut (a + b) x) ≤
              (cd :: rest2).length * p0 := Nat.le_trans hd'_le hmul
          have hlen : ((a, b) :: cd :: rest2).length = (cd :: rest2).length + 1 := rfl
          rw [hlen, Nat.add_mul, Nat.one_mul]
          simp only [peakPopcountSum, iterShortcut]
          change p0 + peakPopcountSum (cd :: rest2) (iterShortcut (a + b) x) ≤
              (cd :: rest2).length * p0 + p0
          omega
      · refine ⟨(a + b) + d', a', ha', ?_, ?_⟩
        · rw [iterShortcut_add]
          exact hd'_odd
        · have hlt : p0 ≤ pr := by omega
          have hlen : ((a, b) :: cd :: rest2).length = (cd :: rest2).length + 1 := rfl
          rw [iterShortcut_add, hlen, Nat.add_mul, Nat.one_mul]
          simp only [peakPopcountSum]
          change p0 + peakPopcountSum (cd :: rest2) (iterShortcut (a + b) x) ≤
              (cd :: rest2).length * pr + pr
          change peakPopcountSum (cd :: rest2) (iterShortcut (a + b) x) ≤
              (cd :: rest2).length * pr at hd'_le
          omega

/-- Single-Peak `1.0622662... × 10^302` Popcount Floor for Every `m ≤ 18` Cycle:
    every nontrivial cycle represented as an `m ≤ 18` circuit chain reaches a circuit peak
    `3 ^ a * oddPart (iterShortcut d n + 1)` whose Hamming weight is at least one higher than
    the `m ≤ 18` trough floor. -/
theorem m_le_18_exists_peak_centillion_popcount (cs : List (Nat × Nat)) (n : Nat)
    (hne : cs ≠ []) (hm18 : cs.length ≤ 18) (hn : 1 ≤ n) (hv : ValidCircuits cs n)
    (hcyc : iterShortcut (totalStepsCircuits cs) n = n)
    (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    ∃ d a, 1 ≤ a ∧ (iterShortcut d n) % 2 = 1 ∧
      106226624103903678084881730966634282721467033648781929646991567454616857114600990491924070413937899966642154441451141260820587371142489417541490089103342554674086396185640785132269522136371093126554356051234227332699262395914377808247655527925012553309047185785141428162600629290863212519712728497054185 ≤
        popcount (3 ^ a * oddPart (iterShortcut d n + 1)) := by
  obtain ⟨hA_c, _, _⟩ :=
    simons_de_weger_18_circuits_centillion_bound cs n hne hm18 hn hv hcyc hnontriv
  have hpk_sum := (m_circuit_cycle_peak_popcount_sum_eq cs n hv hcyc).2
  obtain ⟨d, a, ha, hd_odd, hmul⟩ := m_circuit_exists_peak_popcount_mul_ge cs n hne hv
  refine ⟨d, a, ha, hd_odd, ?_⟩
  let K : Nat :=
    106226624103903678084881730966634282721467033648781929646991567454616857114600990491924070413937899966642154441451141260820587371142489417541490089103342554674086396185640785132269522136371093126554356051234227332699262395914377808247655527925012553309047185785141428162600629290863212519712728497054183
  have h18_lt :
      18 * K <
        1912079233870266205527871157399417088986406605678074733645848214183103428062817828854633267450882199399558779946120542694770572680564809515746821603860165984133555131341534132380851398454679676277978408922216091988586723126458800548457799502650225959562849344132545706926811327235537825354829112946975299 := by
    decide
  have hm_K : cs.length * K ≤ 18 * K := Nat.mul_le_mul_right K hm18
  have hm_lt : cs.length * (K + 1) < totalOddCircuits cs + cs.length := by
    calc
      cs.length * (K + 1) = cs.length * K + cs.length := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ 18 * K + cs.length := Nat.add_le_add_right hm_K cs.length
      _ < totalOddCircuits cs + cs.length := Nat.add_lt_add_right (Nat.lt_of_lt_of_le h18_lt hA_c) cs.length
  have hprod :
      cs.length * (K + 1) < cs.length * popcount (3 ^ a * oddPart (iterShortcut d n + 1)) :=
    Nat.lt_of_lt_of_le hm_lt (Nat.le_trans hpk_sum hmul)
  have hres : K + 1 < popcount (3 ^ a * oddPart (iterShortcut d n + 1)) :=
    Nat.lt_of_mul_lt_mul_left hprod
  exact hres

end CollatzLean
