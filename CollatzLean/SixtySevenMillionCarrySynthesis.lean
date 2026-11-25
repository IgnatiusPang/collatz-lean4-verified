import CollatzLean.Convergent67M4150
import CollatzLean.SixAdicBorelPower
import CollatzLean.CircuitPeakAvalanche
import CollatzLean.FivePopcountSixCarrySynthesis

namespace CollatzLean

/-!
# Phase 30E: `67M` Integer `5*o + 1` Popcount & `6*o + 1` Carry Synthesis (`89.6k` / `1.143M` / `1.147e304`)

Unifies Phases 30A–30D with Phase 29E (`FivePopcountSixCarrySynthesis.lean`):

1. **Integer `5*o + 1` Popcount, `c[38]` Runs, & `6*o + 1` Carry Law Above `2^26`
   (`nontrivial_cycle_five_popcount_six_carry_c38`):**
   every nontrivial cycle `(n, p)` rotates to an odd vertex `x ≥ 67,108,865` satisfying:
   * `5 * oddSteps p n + 1 ≤ sumPopcountSyracuse (oddSteps p n) x`
   * `13,339,397,676,096,454,903 * oddSteps p n + 1 ≤ 22,803,850,947,114,245,497 * sumOnesRuns (oddSteps p n) x`
   * `6 * oddSteps p n + 1 ≤ sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x`.
2. **Global Unconditional `89.6k` Carry Floor (`syracuse_cycle_runs_and_carries_89k_floor`):**
   every nontrivial Collatz cycle in `ℕ` requires **`74,681`** total Syracuse odd-step bits,
   **`8,737`** maximal `1`-bit runs, and **`89,617`** combined Kummer multiplication carries
   plus halvings!
3. **Doubled `2^26` Simons–de Weger Circuit Carry Tiers (`doubled_circuit_tiers_carry_floors`):**
   * `m ≤ 4,150`: **`78,006`** popcount / **`9,126`** runs / **`93,607`** carries
   * `m ≤ 1,221`: **`237,341`** popcount / **`27,767`** runs / **`284,809`** carries
   * `m ≤ 733`: **`396,676`** popcount / **`46,408`** runs / **`476,011`** carries
   * `m ≤ 245`: **`952,686`** popcount / **`111,457`** runs / **`1,143,223`** carries!
4. **`m ≤ 18` Centillion `c[38]` & Peak Floor (`m_le_18_cycle_c38_centillion_and_peak_floor`) &
   Master Synthesis (`master_phase30_cycle_obstructions`).**
-/

private theorem val2_halving_iterCollatz_30e :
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

private theorem syracuseStep_iterCollatz_30e (y : Nat) (hy : y % 2 = 1) :
    iterCollatz (1 + val2 (3 * y + 1)) y = syracuseStep y := by
  have hstep : collatzStep y = 3 * y + 1 := by unfold collatzStep; simp [hy]
  rw [iterCollatz_add]
  change iterCollatz (val2 (3 * y + 1)) (collatzStep y) = oddPart (3 * y + 1)
  rw [hstep]
  exact val2_halving_iterCollatz_30e (3 * y + 1) (by omega)

private theorem iterSyracuse_embeds_collatz_30e (i x : Nat) (_hx_pos : 1 ≤ x) (hx_odd : x % 2 = 1) :
    ∃ d, iterCollatz d x = iterSyracuse i x := by
  induction i with
  | zero => exact ⟨0, rfl⟩
  | succ i ih =>
    obtain ⟨d, hd⟩ := ih
    have hstep := syracuseStep_iterCollatz_30e (iterSyracuse i x) (iterSyracuse_odd i x hx_odd)
    refine ⟨d + (1 + val2 (3 * iterSyracuse i x + 1)), ?_⟩
    rw [iterCollatz_add, hd, hstep]
    exact (iterSyracuse_add i 1 x).symm

private theorem sumPopcountMul3_le_30e (o x : Nat) :
    sumPopcountMul3 o x ≤ sumPopcountSyracuse o x + sumOnesRuns o x := by
  induction o with
  | zero => simp [sumPopcountMul3, sumPopcountSyracuse, sumOnesRuns, sumBelow]
  | succ o ih =>
    have hstep := popcount_mul3_le_add_onesRuns (iterSyracuse o x)
    simp only [sumPopcountMul3, sumPopcountSyracuse, sumOnesRuns, sumBelow] at ih ⊢
    omega

/-- Integer **`5*o + 1`** Popcount, **`c[38]`** Runs, & **`6*o + 1`** Carry Cycle Law Above `2^26`:
    every nontrivial cycle `(n, p)` rotates to an odd vertex `x ≥ 67,108,865` satisfying:
    1. **`5 * oddSteps p n + 1 ≤ sumPopcountSyracuse (oddSteps p n) x`**
    2. **`13,339,397,676,096,454,903 * oddSteps p n + 1 ≤ 22,803,850,947,114,245,497 * sumOnesRuns (oddSteps p n) x`**
    3. **`6 * oddSteps p n + 1 ≤ sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x`**. -/
theorem nontrivial_cycle_five_popcount_six_carry_c38 (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    ∃ x, x % 2 = 1 ∧ 67108865 ≤ x ∧
      iterSyracuse (oddSteps p n) x = x ∧
      sumSyracuseVal (oddSteps p n) x = evenSteps p n ∧
      5 * oddSteps p n + 1 ≤ sumPopcountSyracuse (oddSteps p n) x ∧
      13339397676096454903 * oddSteps p n + 1 ≤
        22803850947114245497 * sumOnesRuns (oddSteps p n) x ∧
      6 * oddSteps p n + 1 ≤
        sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x := by
  obtain ⟨x, hxodd, hx33, hsy_eq, hval_eq, hpop5, _, hcar6⟩ :=
    nontrivial_cycle_five_popcount_six_carry_c32 n p hn hp hcyc hnontriv
  have hodd_pos : 1 ≤ oddSteps p n := cycle_has_odd_step n p hn hp hcyc
  have hc_emb : ∃ d, 1 ≤ d ∧ iterCollatz d x = iterSyracuse (oddSteps p n) x := by
    have h1 := syracuseStep_iterCollatz_30e x hxodd
    have hs_pos : 1 ≤ syracuseStep x := oddPart_pos (3 * x + 1) (by omega)
    have hs_odd : syracuseStep x % 2 = 1 := oddPart_odd (3 * x + 1) (by omega)
    obtain ⟨d2, hd2⟩ := iterSyracuse_embeds_collatz_30e (oddSteps p n - 1) (syracuseStep x) hs_pos hs_odd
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
  have hx67 : 67108865 ≤ x :=
    nontrivial_cycle_all_ge_67108865 x d_emb (by omega) hd_pos hcol_cyc hx_nontriv 0
  have hslope := cycle_c38_even_odd_slope n p hn hp hcyc
  have hexp := syracuse_cycle_mul3_expansion_eq (oddSteps p n) x hsy_eq
  have hcons := syracuse_cycle_carry_conservation (oddSteps p n) x hsy_eq
  have hmul := sumPopcountMul3_le_30e (oddSteps p n) x
  have hruns :
      13339397676096454903 * oddSteps p n + 1 ≤
        22803850947114245497 * sumOnesRuns (oddSteps p n) x := by
    omega
  exact ⟨x, hxodd, hx67, hsy_eq, hval_eq, hpop5, hruns, hcar6⟩

/-- Global (`2^26 = 67,108,864`) Syracuse Cycle Popcount (`74,681`), Ones-Runs (`8,737`),
    and **`89,617`**-Carry Floor (`5×` & `6×` at `14,936 ≤ oddSteps`). -/
theorem syracuse_cycle_runs_and_carries_89k_floor (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    ∃ x, x % 2 = 1 ∧ 67108865 ≤ x ∧
      iterSyracuse (oddSteps p n) x = x ∧
      74681 ≤ sumPopcountSyracuse (oddSteps p n) x ∧
      8737 ≤ sumOnesRuns (oddSteps p n) x ∧
      89617 ≤ sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x := by
  have ho_ge : 14936 ≤ oddSteps p n :=
    (nontrivial_cycle_min_period_38609 n p hn hp hcyc hnontriv).1
  obtain ⟨x, hxodd, hx67, hsy_eq, _, hpop, hruns, hcar⟩ :=
    nontrivial_cycle_five_popcount_six_carry_c38 n p hn hp hcyc hnontriv
  refine ⟨x, hxodd, hx67, hsy_eq, by omega, by omega, by omega⟩

/-- Doubled `2^26` Simons–de Weger Circuit Tiers (`4,150 / 1,221 / 733 / 245`) Carry & Popcount Floors:
    * `m ≤ 4,150`: `78,006` pop / `9,126` runs / `93,607` carries
    * `m ≤ 1,221`: `237,341` pop / `27,767` runs / `284,809` carries
    * `m ≤ 733`: `396,676` pop / `46,408` runs / `476,011` carries
    * `m ≤ 245`: `952,686` pop / `111,457` runs / `1,143,223` carries. -/
theorem doubled_circuit_tiers_carry_floors
    (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4))
    (cs : List (Nat × Nat)) (hne : cs ≠ [])
    (hv : ValidCircuits cs n) (hsc : iterShortcut (totalStepsCircuits cs) n = n)
    (hodd_eq : totalOddCircuits cs = oddSteps p n) :
    (cs.length ≤ 4150 → ∃ x, x % 2 = 1 ∧ 67108865 ≤ x ∧ iterSyracuse (oddSteps p n) x = x ∧
      78006 ≤ sumPopcountSyracuse (oddSteps p n) x ∧
      9126 ≤ sumOnesRuns (oddSteps p n) x ∧
      93607 ≤ sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x) ∧
    (cs.length ≤ 1221 → ∃ x, x % 2 = 1 ∧ 67108865 ≤ x ∧ iterSyracuse (oddSteps p n) x = x ∧
      237341 ≤ sumPopcountSyracuse (oddSteps p n) x ∧
      27767 ≤ sumOnesRuns (oddSteps p n) x ∧
      284809 ≤ sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x) ∧
    (cs.length ≤ 733 → ∃ x, x % 2 = 1 ∧ 67108865 ≤ x ∧ iterSyracuse (oddSteps p n) x = x ∧
      396676 ≤ sumPopcountSyracuse (oddSteps p n) x ∧
      46408 ≤ sumOnesRuns (oddSteps p n) x ∧
      476011 ≤ sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x) ∧
    (cs.length ≤ 245 → ∃ x, x % 2 = 1 ∧ 67108865 ≤ x ∧ iterSyracuse (oddSteps p n) x = x ∧
      952686 ≤ sumPopcountSyracuse (oddSteps p n) x ∧
      111457 ≤ sumOnesRuns (oddSteps p n) x ∧
      1143223 ≤ sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x) := by
  obtain ⟨x, hxodd, hx67, hsy_eq, _, hpop, hruns, hcar⟩ :=
    nontrivial_cycle_five_popcount_six_carry_c38 n p hn hp hcyc hnontriv
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hm
    have ho := (simons_de_weger_4150_circuits_bound cs n hne hm hn hv hsc hnontriv).1
    rw [hodd_eq] at ho
    exact ⟨x, hxodd, hx67, hsy_eq, by omega, by omega, by omega⟩
  · intro hm
    have ho := (simons_de_weger_1221_circuits_122k_bound cs n hne hm hn hv hsc hnontriv).1
    rw [hodd_eq] at ho
    exact ⟨x, hxodd, hx67, hsy_eq, by omega, by omega, by omega⟩
  · intro hm
    have ho := (simons_de_weger_733_circuits_205k_bound cs n hne hm hn hv hsc hnontriv).1
    rw [hodd_eq] at ho
    exact ⟨x, hxodd, hx67, hsy_eq, by omega, by omega, by omega⟩
  · intro hm
    have ho := (simons_de_weger_245_circuits_492k_bound cs n hne hm hn hv hsc hnontriv).1
    rw [hodd_eq] at ho
    exact ⟨x, hxodd, hx67, hsy_eq, by omega, by omega, by omega⟩

/-- Simons–de Weger `m ≤ 18` **`6×` Centillion** (`1.1472 × 10³⁰⁴`) Carry, `c[38]` Runs,
    & Single-Peak **`1.0622662 × 10³⁰²`** Popcount Floor:
    combines `nontrivial_cycle_five_popcount_six_carry_c38` with `c[38]` runs precision and
    `m_le_18_exists_peak_centillion_popcount`. -/
theorem m_le_18_cycle_c38_centillion_and_peak_floor
    (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4))
    (cs : List (Nat × Nat)) (hne : cs ≠ []) (hm18 : cs.length ≤ 18)
    (hv : ValidCircuits cs n) (hsc : iterShortcut (totalStepsCircuits cs) n = n)
    (hodd_eq : totalOddCircuits cs = oddSteps p n) :
    (∃ x, x % 2 = 1 ∧ 67108865 ≤ x ∧
      iterSyracuse (oddSteps p n) x = x ∧
      9560396169351331027639355786997085444932033028390373668229241070915517140314089144273166337254410996997793899730602713473852863402824047578734108019300829920667775656707670661904256992273398381389892044611080459942933615632294002742288997513251129797814246720662728534634056636177689126774145564734876496 ≤
        sumPopcountSyracuse (oddSteps p n) x ∧
      1118494650221743354185969170462941822988280185161591892626132175705066808206559670366795843495662098895716604712369091864353414544038900404266153776222313936774263633762464376335247000570498550608875022374288290912192215833412595256193525989854846429837775873824300552281431114400983556177955673253904681 ≤
        sumOnesRuns (oddSteps p n) x ∧
      11472475403221597233167226944396502533918439634068448401875089285098620568376906973127799604705293196397352679676723256168623436083388857094480929623160995904801330788049204794285108390728078057667870453533296551931520338758752803290746797015901355757377096064795274241560867963413226952128974677681851795 ≤
        sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x) ∧
    (peakPopcountSum cs n = troughPopcountSum cs n + cs.length) ∧
    (∃ d a, 1 ≤ a ∧ (iterShortcut d n) % 2 = 1 ∧
      106226624103903678084881730966634282721467033648781929646991567454616857114600990491924070413937899966642154441451141260820587371142489417541490089103342554674086396185640785132269522136371093126554356051234227332699262395914377808247655527925012553309047185785141428162600629290863212519712728497054185 ≤
        popcount (3 ^ a * oddPart (iterShortcut d n + 1))) := by
  obtain ⟨hA_c, _, _⟩ :=
    simons_de_weger_18_circuits_centillion_bound cs n hne hm18 hn hv hsc hnontriv
  rw [hodd_eq] at hA_c
  obtain ⟨x, hxodd, hx67, hsy_eq, _, hpop, hruns, hcar⟩ :=
    nontrivial_cycle_five_popcount_six_carry_c38 n p hn hp hcyc hnontriv
  have hpop_lo :
      9560396169351331027639355786997085444932033028390373668229241070915517140314089144273166337254410996997793899730602713473852863402824047578734108019300829920667775656707670661904256992273398381389892044611080459942933615632294002742288997513251129797814246720662728534634056636177689126774145564734876496 ≤
        sumPopcountSyracuse (oddSteps p n) x := by
    have hmul5 := Nat.add_le_add_right (Nat.mul_le_mul_left 5 hA_c) 1
    exact Nat.le_trans hmul5 hpop
  have h38_runs :
      22803850947114245497 * 1118494650221743354185969170462941822988280185161591892626132175705066808206559670366795843495662098895716604712369091864353414544038900404266153776222313936774263633762464376335247000570498550608875022374288290912192215833412595256193525989854846429837775873824300552281431114400983556177955673253904680 <
        22803850947114245497 * sumOnesRuns (oddSteps p n) x := by
    have hnum :
        22803850947114245497 * 1118494650221743354185969170462941822988280185161591892626132175705066808206559670366795843495662098895716604712369091864353414544038900404266153776222313936774263633762464376335247000570498550608875022374288290912192215833412595256193525989854846429837775873824300552281431114400983556177955673253904680 <
          13339397676096454903 * 1912079233870266205527871157399417088986406605678074733645848214183103428062817828854633267450882199399558779946120542694770572680564809515746821603860165984133555131341534132380851398454679676277978408922216091988586723126458800548457799502650225959562849344132545706926811327235537825354829112946975299 + 1 := by
      decide
    have hm := Nat.add_le_add_right (Nat.mul_le_mul_left 13339397676096454903 hA_c) 1
    exact Nat.lt_of_lt_of_le hnum (Nat.le_trans hm hruns)
  have hruns_lo :
      1118494650221743354185969170462941822988280185161591892626132175705066808206559670366795843495662098895716604712369091864353414544038900404266153776222313936774263633762464376335247000570498550608875022374288290912192215833412595256193525989854846429837775873824300552281431114400983556177955673253904681 ≤
        sumOnesRuns (oddSteps p n) x :=
    Nat.lt_of_mul_lt_mul_left h38_runs
  have hcar_lo :
      11472475403221597233167226944396502533918439634068448401875089285098620568376906973127799604705293196397352679676723256168623436083388857094480929623160995904801330788049204794285108390728078057667870453533296551931520338758752803290746797015901355757377096064795274241560867963413226952128974677681851795 ≤
        sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x := by
    have hmul6 := Nat.add_le_add_right (Nat.mul_le_mul_left 6 hA_c) 1
    exact Nat.le_trans hmul6 hcar
  have hpk_sum := (m_circuit_cycle_peak_popcount_sum_eq cs n hv hsc).1
  have hpk_vtx := m_le_18_exists_peak_centillion_popcount cs n hne hm18 hn hv hsc hnontriv
  exact ⟨⟨x, hxodd, hx67, hsy_eq, hpop_lo, hruns_lo, hcar_lo⟩, hpk_sum, hpk_vtx⟩

/-- Master Phase 30 Unconditional Cycle Obstruction Synthesis:
    upgrades `master_phase29_cycle_obstructions` across Phases 1–30:
    1. Every iterate obeys **`67,108,865 ≤ T^j(n)`**, **`3 ∤ T^j(n)`**, and exact
       `{2, 3, 6^⊥}` drift splitting;
    2. Global period **`38,609 ≤ p`** (`14,936 ≤ oddSteps ∧ 23,673 ≤ evenSteps`),
       `c[38]` slope **`36,143,248,623,210,700,400 * oddSteps p n + 1 ≤ 22,803,850,947,114,245,497 * evenSteps p n`**,
       Hamming weight **`10 ≤ popcount`**, and **`74,681` / `8,737` / `89,617`**
       integer `5×` popcount / `c[38]` runs / `6×` carry cycle floors;
    3. Doubled `2^26` Simons–de Weger circuit bounds **`m ≤ 4,150`** (`40,328`),
       **`m ≤ 1,221`** (`122,703`), **`m ≤ 733`** (`205,078`), **`m ≤ 245`** (`492,531`),
       and **`m ≤ 18`** Centillion (`4.942e303`);
    4. Universal `m`-circuit trough `v_2` locking (`AllTroughsExactVal2 cs n`) & peak
       popcount conservation (`peakPopcountSum cs n = troughPopcountSum cs n + cs.length`). -/
theorem master_phase30_cycle_obstructions (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    (∀ j, 67108865 ≤ iterCollatz j n ∧ (iterCollatz j n) % 3 ≠ 0 ∧
      val2 (collatzDrift p (iterCollatz j n)) = val2 (iterCollatz j n) ∧
      val3 (collatzDrift p (iterCollatz j n)) = 0 ∧
      coprime6Part (collatzDrift p (iterCollatz j n)) =
        oddPart (collatzDrift p (iterCollatz j n))) ∧
    (14936 ≤ oddSteps p n ∧ 23673 ≤ evenSteps p n ∧ 38609 ≤ p ∧
      36143248623210700400 * oddSteps p n + 1 ≤ 22803850947114245497 * evenSteps p n) ∧
    (∃ k, (iterCollatz k n) % 2 = 1 ∧ 10 ≤ popcount (iterCollatz k n)) ∧
    (∃ x, x % 2 = 1 ∧ 67108865 ≤ x ∧
      iterSyracuse (oddSteps p n) x = x ∧
      74681 ≤ sumPopcountSyracuse (oddSteps p n) x ∧
      8737 ≤ sumOnesRuns (oddSteps p n) x ∧
      89617 ≤ sumMul3Carries (oddSteps p n) x + sumSyracuseVal (oddSteps p n) x) ∧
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
      AllTroughsExactVal2 cs n ∧ peakPopcountSum cs n = troughPopcountSum cs n + cs.length) := by
  have h29 := master_phase29_cycle_obstructions n p hn hp hcyc hnontriv
  have h67 := nontrivial_cycle_all_ge_67108865 n p hn hp hcyc hnontriv
  have hmin := nontrivial_cycle_min_period_38609 n p hn hp hcyc hnontriv
  have hslope38 := cycle_c38_even_odd_slope n p hn hp hcyc
  have h89k := syracuse_cycle_runs_and_carries_89k_floor n p hn hp hcyc hnontriv
  refine ⟨?_, ⟨hmin.1, hmin.2.1, hmin.2.2, hslope38⟩, h29.2.2.1, h89k,
    ?_, ?_, ?_, ?_, h29.2.2.2.2.2.2.2.2.1, ?_⟩
  · intro j
    have hsplit := h29.1 j
    exact ⟨h67 j, hsplit.2⟩
  · intro cs hne hm hv hsc
    exact (simons_de_weger_4150_circuits_bound cs n hne hm hn hv hsc hnontriv).2.2
  · intro cs hne hm hv hsc
    exact (simons_de_weger_1221_circuits_122k_bound cs n hne hm hn hv hsc hnontriv).2.2
  · intro cs hne hm hv hsc
    exact (simons_de_weger_733_circuits_205k_bound cs n hne hm hn hv hsc hnontriv).2.2
  · intro cs hne hm hv hsc
    exact (simons_de_weger_245_circuits_492k_bound cs n hne hm hn hv hsc hnontriv).2.2
  · intro cs hv hsc
    exact ⟨h29.2.2.2.2.2.2.2.2.2 cs hv hsc, (m_circuit_cycle_peak_popcount_sum_eq cs n hv hsc).1⟩

end CollatzLean
