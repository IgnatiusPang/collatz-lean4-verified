import CollatzLean.SyracuseRisingRail
import CollatzLean.CarryObstruction

namespace CollatzLean

/-!
# Phase 29C: Rising-Rail Bit-Weight & `m`-Circuit Centillion Trough Popcount Lower Bound

Combines Phase 28C (`SyracuseRisingRail.lean`: rising `v₂ = 1` rails `2^e * w - 1` and exact
Steiner `m`-circuit Syracuse orbit correspondence) with Phase 9 (`CarryObstruction.lean`:
zero-carry block decomposition `popcount_add_mul_two_pow`) to prove:

1. **Exact Rising-Rail Hamming Weight (`popcount_two_pow_sub_one`, `popcount_two_pow_mul_sub_one`,
   `rising_rail_step_popcount`):**
   every rising-rail state `2^a * w - 1` (`w ≥ 1`) has `popcount (2^a * w - 1) = a + popcount (w - 1)`,
   and after `k` rising Syracuse steps (`k + 1 ≤ a`),
   `popcount (iterSyracuse k (2^a * w - 1)) = (a - k) + popcount (3^k * w - 1)`.
2. **Circuit Trough Weight & `m`-Circuit Sum (`steiner_circuit_trough_popcount_eq`,
   `m_circuit_trough_popcount_sum_ge_odd`):**
   every circuit trough `(a, b, x)` satisfies `popcount x = a + popcount (oddPart (x + 1) - 1)`,
   so `a ≤ popcount x` and across every valid `m`-circuit chain `cs`,
   `totalOddCircuits cs ≤ troughPopcountSum cs x`.
3. **Pigeonhole Max-Trough Popcount (`m_circuit_exists_trough_popcount_mul_ge_odd`) &
   Single-Vertex `1.062 × 10^302` Popcount Floor (`m_le_18_exists_vertex_centillion_popcount`):**
   any valid `m`-circuit cycle with `m ≤ 18` must visit a single odd trough vertex `x_j` whose
   individual Hamming weight exceeds **`1.0622 × 10^302`**!
-/

private theorem pow_pos_29c (b e : Nat) (hb : 1 ≤ b) : 1 ≤ b ^ e :=
  one_le_pow_pos b e hb

/-- Exact Hamming weight of a Mersenne number `2^a - 1`: `popcount (2^a - 1) = a`. -/
theorem popcount_two_pow_sub_one (a : Nat) :
    popcount (2 ^ a - 1) = a := by
  induction a with
  | zero => simp [popcount_zero]
  | succ a ih =>
    have hpos : 1 ≤ 2 ^ a := pow_pos_29c 2 a (by decide)
    have hsplit : 2 ^ (a + 1) - 1 = 2 * (2 ^ a - 1) + 1 := by
      rw [Nat.pow_succ]
      omega
    rw [hsplit, popcount_two_mul_add_one, ih]
    omega

/-- Exact Hamming weight of a rising-rail state `2^a * w - 1`:
    `popcount (2^a * w - 1) = a + popcount (w - 1)` for every `w ≥ 1`. -/
theorem popcount_two_pow_mul_sub_one (a w : Nat) (hw : 1 ≤ w) :
    popcount (2 ^ a * w - 1) = a + popcount (w - 1) := by
  have h2a : 1 ≤ 2 ^ a := pow_pos_29c 2 a (by decide)
  have hsplit : 2 ^ a * w - 1 = 2 ^ a * (w - 1) + (2 ^ a - 1) := by
    have hmul : 2 ^ a * w = 2 ^ a * ((w - 1) + 1) := congrArg (2 ^ a * ·) (by omega)
    rw [hmul, Nat.mul_add, Nat.mul_one]
    omega
  have hlt : 2 ^ a - 1 < 2 ^ a := by omega
  rw [hsplit, popcount_add_mul_two_pow a (w - 1) (2 ^ a - 1) hlt, popcount_two_pow_sub_one a]
  omega

/-- Exact Hamming-Weight Evolution Along a `v₂ = 1` Rising Syracuse Rail:
    for `w ≥ 1` and `k + 1 ≤ a`,
    `popcount (iterSyracuse k (2^a * w - 1)) = (a - k) + popcount (3^k * w - 1)`. -/
theorem rising_rail_step_popcount (k a w : Nat) (hw : 1 ≤ w) (hka : k + 1 ≤ a) :
    popcount (iterSyracuse k (2 ^ a * w - 1)) = (a - k) + popcount (3 ^ k * w - 1) := by
  have hrail := (iterSyracuse_two_pow_mul_sub_one_rail k a w hw hka).1
  have hpos : 1 ≤ 3 ^ k * w := Nat.mul_pos (pow_pos_29c 3 k (by decide)) hw
  rw [hrail, popcount_two_pow_mul_sub_one (a - k) (3 ^ k * w) hpos]

/-- Circuit Trough Bit-Weight Theorem:
    for EVERY valid single circuit `(a, b, x)` (`1 ≤ a`, `1 ≤ b`),
    `popcount x = a + popcount (oddPart (x + 1) - 1)` and `a ≤ popcount x`. -/
theorem steiner_circuit_trough_popcount_eq (a b x : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hodd : AllOddSteps a x) (heven : AllEvenSteps b (iterShortcut a x)) :
    popcount x = a + popcount (oddPart (x + 1) - 1) ∧ a ≤ popcount x := by
  have htrough := (one_circuit_trough_exact_val2 a b x ha hb hodd heven).1
  have hfac := two_pow_val2_mul_oddPart (x + 1) (by omega)
  rw [htrough] at hfac
  have hw : 1 ≤ oddPart (x + 1) := oddPart_pos (x + 1) (by omega)
  have hx_eq : x = 2 ^ a * oddPart (x + 1) - 1 := by omega
  have hpop : popcount x = a + popcount (oddPart (x + 1) - 1) := by
    have h0 := popcount_two_pow_mul_sub_one a (oddPart (x + 1)) hw
    rw [← hx_eq] at h0
    exact h0
  exact ⟨hpop, by omega⟩

/-- Sum of binary popcounts at the `m` trough vertices along circuit chain `cs` starting from `x`. -/
def troughPopcountSum : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | (a, b) :: rest, x => popcount x + troughPopcountSum rest (iterShortcut (a + b) x)

/-- Total Odd Steps Across Any `m`-Circuit Chain vs. Trough Popcount Sum:
    `totalOddCircuits cs ≤ troughPopcountSum cs x`. -/
theorem m_circuit_trough_popcount_sum_ge_odd (cs : List (Nat × Nat)) (x : Nat)
    (hv : ValidCircuits cs x) :
    totalOddCircuits cs ≤ troughPopcountSum cs x := by
  induction cs generalizing x with
  | nil => simp [totalOddCircuits, troughPopcountSum]
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    obtain ⟨ha, hb, hodd, heven, hrest⟩ := hv
    have h1 := (steiner_circuit_trough_popcount_eq a b x ha hb hodd heven).2
    have h2 := ih (iterShortcut (a + b) x) hrest
    simp only [totalOddCircuits, troughPopcountSum]
    omega

/-- Pigeonhole Trough Popcount Bound along any nonempty valid `m`-circuit chain:
    there exists an odd trough iterate `iterShortcut d x` along `cs` with
    `totalOddCircuits cs ≤ cs.length * popcount (iterShortcut d x)`. -/
theorem m_circuit_exists_trough_popcount_mul_ge_odd (cs : List (Nat × Nat)) (x : Nat)
    (hne : cs ≠ []) (hv : ValidCircuits cs x) :
    ∃ d, (iterShortcut d x) % 2 = 1 ∧
      totalOddCircuits cs ≤ cs.length * popcount (iterShortcut d x) := by
  induction cs generalizing x with
  | nil => exact absurd rfl hne
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    obtain ⟨ha, hb, hodd, heven, hrest⟩ := hv
    have hx_odd : x % 2 = 1 := by
      cases a with
      | zero => omega
      | succ _ => exact hodd.1
    have h1 := (steiner_circuit_trough_popcount_eq a b x ha hb hodd heven).2
    cases rest with
    | nil =>
      refine ⟨0, ?_, ?_⟩
      · simpa [iterShortcut] using hx_odd
      · simp [totalOddCircuits, iterShortcut]
        exact h1
    | cons cd rest2 =>
      obtain ⟨d', hd'_odd, hd'_le⟩ := ih (iterShortcut (a + b) x) (by simp) hrest
      let y := iterShortcut d' (iterShortcut (a + b) x)
      by_cases hcmp : popcount y ≤ popcount x
      · refine ⟨0, ?_, ?_⟩
        · simpa [iterShortcut] using hx_odd
        · have hmul : (cd :: rest2).length * popcount y ≤
              (cd :: rest2).length * popcount x := Nat.mul_le_mul_left _ hcmp
          have htot : totalOddCircuits (cd :: rest2) ≤ (cd :: rest2).length * popcount x :=
            Nat.le_trans hd'_le hmul
          have hlen : ((a, b) :: cd :: rest2).length = (cd :: rest2).length + 1 := rfl
          rw [hlen, Nat.add_mul, Nat.one_mul]
          simp only [totalOddCircuits, iterShortcut]
          change a + totalOddCircuits (cd :: rest2) ≤ (cd :: rest2).length * popcount x + popcount x
          omega
      · refine ⟨(a + b) + d', ?_, ?_⟩
        · rw [iterShortcut_add]
          exact hd'_odd
        · have hlt : popcount x ≤ popcount y := by omega
          have hlen : ((a, b) :: cd :: rest2).length = (cd :: rest2).length + 1 := rfl
          rw [iterShortcut_add, hlen, Nat.add_mul, Nat.one_mul]
          simp only [totalOddCircuits]
          change a + totalOddCircuits (cd :: rest2) ≤ (cd :: rest2).length * popcount y + popcount y
          change totalOddCircuits (cd :: rest2) ≤ (cd :: rest2).length * popcount y at hd'_le
          omega

/-- Single-Vertex `1.0622 × 10^302` Popcount Floor for Every `m ≤ 18` Cycle:
    every nontrivial cycle represented as an `m ≤ 18` circuit chain visits an odd trough vertex
    whose individual Hamming weight is at least **`1.0622662 × 10^302`**! -/
theorem m_le_18_exists_vertex_centillion_popcount (cs : List (Nat × Nat)) (n : Nat)
    (hne : cs ≠ []) (hm18 : cs.length ≤ 18) (hn : 1 ≤ n) (hv : ValidCircuits cs n)
    (hcyc : iterShortcut (totalStepsCircuits cs) n = n)
    (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    ∃ d, (iterShortcut d n) % 2 = 1 ∧
      106226624103903678084881730966634282721467033648781929646991567454616857114600990491924070413937899966642154441451141260820587371142489417541490089103342554674086396185640785132269522136371093126554356051234227332699262395914377808247655527925012553309047185785141428162600629290863212519712728497054184 ≤
        popcount (iterShortcut d n) := by
  obtain ⟨hA_c, _, _⟩ :=
    simons_de_weger_18_circuits_centillion_bound cs n hne hm18 hn hv hcyc hnontriv
  obtain ⟨d, hd_odd, hmul⟩ := m_circuit_exists_trough_popcount_mul_ge_odd cs n hne hv
  refine ⟨d, hd_odd, ?_⟩
  have h18_mul : totalOddCircuits cs ≤ 18 * popcount (iterShortcut d n) :=
    Nat.le_trans hmul (Nat.mul_le_mul_right _ hm18)
  have h18_lt :
      18 * 106226624103903678084881730966634282721467033648781929646991567454616857114600990491924070413937899966642154441451141260820587371142489417541490089103342554674086396185640785132269522136371093126554356051234227332699262395914377808247655527925012553309047185785141428162600629290863212519712728497054183 <
        1912079233870266205527871157399417088986406605678074733645848214183103428062817828854633267450882199399558779946120542694770572680564809515746821603860165984133555131341534132380851398454679676277978408922216091988586723126458800548457799502650225959562849344132545706926811327235537825354829112946975299 := by
    decide
  have h18_prod :
      18 * 106226624103903678084881730966634282721467033648781929646991567454616857114600990491924070413937899966642154441451141260820587371142489417541490089103342554674086396185640785132269522136371093126554356051234227332699262395914377808247655527925012553309047185785141428162600629290863212519712728497054183 <
        18 * popcount (iterShortcut d n) :=
    Nat.lt_of_lt_of_le h18_lt (Nat.le_trans hA_c h18_mul)
  exact Nat.lt_of_mul_lt_mul_left h18_prod

end CollatzLean
