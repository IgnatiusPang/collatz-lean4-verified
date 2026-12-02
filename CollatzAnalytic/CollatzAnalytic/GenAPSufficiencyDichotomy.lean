import Mathlib.Tactic
import CollatzAnalytic.MonksAPSufficiency
import CollatzAnalytic.GenSpreadAndDiscrepancy
import CollatzAnalytic.AffineCycleSharpness

/-!
# Generalised `2x` / `bx + c` Divisor-Strata Invariance and Arithmetic Progression Sufficiency Dichotomy

This module formalises the structural dichotomy separating the classical Collatz map
`T_{3,1}` (`c = 1`) from its generalised sibling `T_{b,c}` (`c > 1`) on arithmetic progressions
`A + B · ℕ`.

In [lagarias1990] (p. 40), Lagarias observed that for the `3x + k` map (`b = 3`), the residue
class sets `Z(d, k) = {n ∈ ℤ : gcd(n, k) = d}` are forward- and backward-invariant for every
divisor `d ∣ k` with `gcd(d, 6) = 1`. We generalise this invariance to arbitrary odd `b` and `c`
under `genShortcutStep b c`, prove the multiplicative lifting identity
`iterGenShortcut b c t (c * m) = c * iterGenShortcut b 1 t m`, and deduce that arithmetic
progressions fail universal sufficiency whenever `1 < gcd(B, c)` or `c > 1`.

Combining Lagarias's divisor-strata obstruction with Kenneth M. Monks's arithmetic progression
sufficiency theorem ([monks2006]) gives a sharp unconditional dichotomy for `T_{3,c}` with
`Nat.Coprime c 6`: every arithmetic progression is invariant-sufficient if and only if `c = 1`.

## Main Results
* `gen_two_b_c_divisor_strata_invariance` — single-step bi-invariance of `d ∣ ·` under
  `genShortcutStep b c` whenever `b % 2 = 1`, `c % 2 = 1`, `d ∣ c`, and `Nat.Coprime d (2 * b)`
  (generalising [lagarias1990], p. 40, `Z(d, k)`).
* `gen_two_b_c_divisor_strata_invariance_iter` — iterated `t`-step bi-invariance of `d ∣ ·`.
* `iterGenShortcut_mul_c` — multiplicative scaling lift from `T_{b,1}` to `T_{b,c}` on `c · ℕ`.
* `ap_misses_stratum_of_gcd_B_c_gt_one` — explicit `T_{b,c}`-bi-invariant failure witness
  whenever `1 < d`, `d ∣ B`, `d ∣ c`, and `Nat.Coprime d (2 * b)`.
* `three_x_plus_c_ap_sufficient_iff_eq_one` — for `1 ≤ c` and `Nat.Coprime c 6`, every
  arithmetic progression `A + B · ℕ` (`1 ≤ B`) is `T_{3,c}`-invariant-sufficient iff `c = 1`.
* `ap_not_sufficient_of_prime_dvd_gcd` — failure of `IsTcInvariantAPSufficient c A B` whenever
  `1 < Nat.gcd B c`.
* `three_x_plus_five_stratum_cycle_separation` — explicit `3x + 5` cycle and trajectory separation
  between `5 · ℕ` (`{5, 10}` and `{95, 145, 220, 110, 55}`) and `5 ∤ ·` (`{19, 31, 49, 76, 38}`
  and `{23, 37, 58, 29, 46}`), plus a concrete `> 2^27` separation witness `5 * (2^28 + 1)` vs
  `2^28 + 1`.
-/

namespace CollatzAnalytic.GenAPSufficiencyDichotomy

open CollatzAnalytic.MonksAPSufficiency
open CollatzAnalytic.GenSpreadAndDiscrepancy
open CollatzAnalytic.AffineCycleSharpness

section DivisorStrata

/--
Helper bridging `shortcutT` (`CollatzAnalytic.MonksAPSufficiency`) and `genShortcutStep 3 1`
(`CollatzAnalytic.GenSpreadAndDiscrepancy`).
-/
theorem genShortcutStep_three_one_eq_shortcutT (n : ℕ) :
    genShortcutStep 3 1 n = shortcutT n := rfl

/--
Iterated `genShortcutStep 3 1` agrees with `shortcutT^[t]`.
-/
theorem iterGenShortcut_three_one_eq_shortcutT_iter (t x : ℕ) :
    iterGenShortcut 3 1 t x = shortcutT^[t] x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [iterGenShortcut, Function.iterate_succ_apply, genShortcutStep_three_one_eq_shortcutT, ih]

/--
**Divisor-Strata Bi-Invariance (`gen_two_b_c_divisor_strata_invariance`):**
For odd `b` and `c` (`b % 2 = 1`, `c % 2 = 1`), any divisor `d ∣ c` coprime to `2 * b` defines a
forward- and backward-invariant divisibility stratum under `genShortcutStep b c`:
`d ∣ n ↔ d ∣ genShortcutStep b c n`.

This generalises Lagarias's observation in [lagarias1990] (p. 40) that for `b = 3` (`3x + k`)
and `d ∣ k` with `gcd(d, 6) = 1`, the strata `Z(d, k)` are invariant under both forward iteration
and inverse preimages.
-/
theorem gen_two_b_c_divisor_strata_invariance
    (b c d n : ℕ) (hb : b % 2 = 1) (hc : c % 2 = 1)
    (hdc : d ∣ c) (hcop : Nat.Coprime d (2 * b)) :
    d ∣ n ↔ d ∣ genShortcutStep b c n := by
  have hcop2 : Nat.Coprime d 2 := hcop.coprime_dvd_right ⟨b, rfl⟩
  have hcopb : Nat.Coprime d b := hcop.coprime_dvd_right ⟨2, Nat.mul_comm 2 b⟩
  unfold genShortcutStep
  split_ifs with hn
  · have h2n : 2 * (n / 2) = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hn)
    constructor
    · intro hdn
      rw [← h2n] at hdn
      exact hcop2.dvd_of_dvd_mul_left hdn
    · intro hdn2
      rw [← h2n]
      exact dvd_mul_of_dvd_right hdn2 2
  · have hmod : (b * n + c) % 2 = 0 := by
      have hn1 : n % 2 = 1 := by omega
      rw [Nat.add_mod, Nat.mul_mod, hb, hn1, hc]
    have h2m : 2 * ((b * n + c) / 2) = b * n + c :=
      Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
    have hdiv2 : d ∣ (b * n + c) / 2 ↔ d ∣ b * n + c := by
      constructor
      · intro hd
        rw [← h2m]
        exact dvd_mul_of_dvd_right hd 2
      · intro hd
        rw [← h2m] at hd
        exact hcop2.dvd_of_dvd_mul_left hd
    rw [hdiv2, Nat.dvd_add_left hdc]
    constructor
    · intro hdn
      exact dvd_mul_of_dvd_right hdn b
    · intro hdbn
      exact hcopb.dvd_of_dvd_mul_left hdbn

/--
Iterated `t`-step bi-invariance of the divisor stratum `d ∣ ·` under `iterGenShortcut b c t`
(following [lagarias1990], p. 40, `Z(d, k)`).
-/
theorem gen_two_b_c_divisor_strata_invariance_iter
    (b c d t n : ℕ) (hb : b % 2 = 1) (hc : c % 2 = 1)
    (hdc : d ∣ c) (hcop : Nat.Coprime d (2 * b)) :
    d ∣ iterGenShortcut b c t n ↔ d ∣ n := by
  induction t generalizing n with
  | zero => rfl
  | succ t ih =>
    rw [iterGenShortcut]
    exact (ih (genShortcutStep b c n)).trans
      (gen_two_b_c_divisor_strata_invariance b c d n hb hc hdc hcop).symm

/--
Single-step multiplicative scaling of `genShortcutStep b c` on `c · ℕ`:
for odd `b` and `c`, `genShortcutStep b c (c * m) = c * genShortcutStep b 1 m`.
-/
theorem genShortcutStep_mul_c
    (b c m : ℕ) (hb : b % 2 = 1) (hc : c % 2 = 1) :
    genShortcutStep b c (c * m) = c * genShortcutStep b 1 m := by
  have hpar : (c * m) % 2 = m % 2 := by
    rw [Nat.mul_mod, hc, one_mul, Nat.mod_mod]
  unfold genShortcutStep
  rw [hpar]
  split_ifs with hm
  · exact Nat.mul_div_assoc c (Nat.dvd_of_mod_eq_zero hm)
  · have hm1 : m % 2 = 1 := by omega
    have hbm1 : (b * m + 1) % 2 = 0 := by
      rw [Nat.add_mod, Nat.mul_mod, hb, hm1]
    have hmul : b * (c * m) + c = c * (b * m + 1) := by ring
    rw [hmul]
    exact Nat.mul_div_assoc c (Nat.dvd_of_mod_eq_zero hbm1)

/--
Iterated multiplicative lifting from `T_{b,1}` to `T_{b,c}`:
on the `c`-divisible stratum `c · ℕ`, every `t`-step orbit under `genShortcutStep b c` is the exact
`c`-multiple of the `T_{b,1}` orbit.
-/
theorem iterGenShortcut_mul_c
    (b c t m : ℕ) (hb : b % 2 = 1) (hc : c % 2 = 1) :
    iterGenShortcut b c t (c * m) = c * iterGenShortcut b 1 t m := by
  induction t generalizing m with
  | zero => rfl
  | succ t ih =>
    rw [iterGenShortcut, genShortcutStep_mul_c b c m hb hc, ih (genShortcutStep b 1 m)]
    rfl

end DivisorStrata

section APDichotomy

/--
Whenever an arithmetic progression `A + B · ℕ` shares a non-trivial divisor `d > 1` with `c`
that is coprime to `2 * b` (`b % 2 = 1`, `c % 2 = 1`), the progression is confined to either the
`d ∣ ·` stratum (if `d ∣ A`) or the `d ∤ ·` stratum (if `d ∤ A`). In both cases there exists a
`genShortcutStep b c`-bi-invariant predicate `P : ℕ → Prop` that holds on all `A + B * k` yet
fails on some positive integer `n ≥ 1`.
-/
theorem ap_misses_stratum_of_gcd_B_c_gt_one
    (b c A B d : ℕ) (hb : b % 2 = 1) (hc : c % 2 = 1)
    (_hB : 1 ≤ B) (hd : 1 < d) (hdB : d ∣ B) (hdc : d ∣ c) (hcop : Nat.Coprime d (2 * b)) :
    ∃ P : ℕ → Prop,
      (∀ n, P n ↔ P (genShortcutStep b c n)) ∧
      (∀ k, P (A + B * k)) ∧
      ¬ (∀ n, 1 ≤ n → P n) := by
  by_cases hdA : d ∣ A
  · refine ⟨fun n => d ∣ n, ?_, ?_, ?_⟩
    · intro n
      exact gen_two_b_c_divisor_strata_invariance b c d n hb hc hdc hcop
    · intro k
      exact dvd_add hdA (dvd_mul_of_dvd_left hdB k)
    · intro hAll
      have hd1 : d ∣ 1 := hAll 1 le_rfl
      have hle : d ≤ 1 := Nat.le_of_dvd Nat.one_pos hd1
      omega
  · refine ⟨fun n => ¬ (d ∣ n), ?_, ?_, ?_⟩
    · intro n
      exact not_congr (gen_two_b_c_divisor_strata_invariance b c d n hb hc hdc hcop)
    · intro k hdSum
      exact hdA ((Nat.dvd_add_left (dvd_mul_of_dvd_left hdB k)).mp hdSum)
    · intro hAll
      have hpos : 1 ≤ d := by omega
      exact hAll d hpos (dvd_refl d)

/--
An arithmetic progression `A + B · ℕ` is `T_{3,c}`-invariant-sufficient if every predicate `P`
that is forward- and backward-invariant along `genShortcutStep 3 c` on positive integers and
holds on every term `A + B * k` must hold on all positive integers `n ≥ 1`.
-/
def IsTcInvariantAPSufficient (c A B : ℕ) : Prop :=
  ∀ P : ℕ → Prop,
    (∀ n, 1 ≤ n → (P n ↔ P (genShortcutStep 3 c n))) →
    (∀ k, P (A + B * k)) →
    (∀ n, 1 ≤ n → P n)

/--
Helper: if `P` is bi-invariant on `1 ≤ n` under `shortcutT`, then `P x ↔ P (shortcutT^[t] x)` for
every `t` and every `1 ≤ x`.
-/
private theorem iter_shortcutT_biinvariant
    (P : ℕ → Prop)
    (hP : ∀ n, 1 ≤ n → (P n ↔ P (shortcutT n)))
    (t x : ℕ) (hx : 1 ≤ x) :
    P x ↔ P (shortcutT^[t] x) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    exact (hP x hx).trans (ih (shortcutT x) (shortcutT_pos hx))

private theorem odd_of_coprime_six {c : ℕ} (hcop6 : Nat.Coprime c 6) : c % 2 = 1 := by
  have hcop2 : Nat.Coprime c 2 := hcop6.coprime_dvd_right ⟨3, rfl⟩
  by_contra hne
  have hdiv2 : 2 ∣ c := by omega
  have h21 : 2 ∣ 1 := hcop2.gcd_eq_one ▸ Nat.dvd_gcd hdiv2 (dvd_refl 2)
  omega

/--
**AP Sufficiency Dichotomy (`three_x_plus_c_ap_sufficient_iff_eq_one`):**
For every `c ≥ 1` coprime to `6`, every arithmetic progression `A + B · ℕ` (`1 ≤ B`) is
`T_{3,c}`-invariant-sufficient if and only if `c = 1`.

* Forward (`c = 1 →`): by Kenneth M. Monks's merging theorem (`monks_theorem_1_1` from [monks2006]),
  every `n ≥ 1` merges with some `A + B * k` (`1 ≤ k`, so `1 ≤ A + B * k`) under `shortcutT`,
  and bi-invariance transfers `P` forward from `A + B * k` to the merge point and backward to `n`.
* Backward (`→ c = 1`): if `c > 1`, the progression `c + c · ℕ` (`A = c, B = c`) satisfies the
  `T_{3,c}`-bi-invariant predicate `P n := c ∣ n` (by `gen_two_b_c_divisor_strata_invariance`,
  since `Nat.Coprime c 6`), yet `¬ (c ∣ 1)`.
-/
theorem three_x_plus_c_ap_sufficient_iff_eq_one
    (c : ℕ) (hc : 1 ≤ c) (hcop6 : Nat.Coprime c 6) :
    (∀ A B : ℕ, 1 ≤ B → IsTcInvariantAPSufficient c A B) ↔ c = 1 := by
  constructor
  · intro hAll
    have hSuff : IsTcInvariantAPSufficient c c c := hAll c c hc
    have hc_odd : c % 2 = 1 := odd_of_coprime_six hcop6
    have hcop6' : Nat.Coprime c (2 * 3) := hcop6
    have hbi : ∀ n, 1 ≤ n → ((c ∣ n) ↔ (c ∣ genShortcutStep 3 c n)) := by
      intro n _
      exact gen_two_b_c_divisor_strata_invariance 3 c c n (by decide) hc_odd (dvd_refl c) hcop6'
    have hprog : ∀ k, c ∣ c + c * k := fun k => dvd_add (dvd_refl c) (dvd_mul_right c k)
    have hc1 : c ∣ 1 := hSuff (fun n => c ∣ n) hbi hprog 1 le_rfl
    exact Nat.eq_one_of_dvd_one hc1
  · intro hc1 A B hB P hP hAP n hn
    subst hc1
    have hP_T : ∀ m, 1 ≤ m → (P m ↔ P (shortcutT m)) := by
      intro m hm
      simpa [genShortcutStep_three_one_eq_shortcutT] using hP m hm
    obtain ⟨k, hk1, t₁, t₂, hmerge⟩ := monks_theorem_1_1 A B hB n hn
    have hABk : 1 ≤ A + B * k := by
      have hBk : 1 ≤ B * k := Nat.mul_pos hB hk1
      omega
    have h1 : P n ↔ P (shortcutT^[t₁] n) := iter_shortcutT_biinvariant P hP_T t₁ n hn
    have h2 : P (A + B * k) ↔ P (shortcutT^[t₂] (A + B * k)) :=
      iter_shortcutT_biinvariant P hP_T t₂ (A + B * k) hABk
    rw [← hmerge] at h2
    exact h1.mpr (h2.mp (hAP k))

/--
Equivalent formulation of `three_x_plus_c_ap_sufficient_iff_eq_one` for `Nat.Coprime c 6`.
-/
theorem three_x_plus_c_ap_sufficient_iff_coprime
    (c : ℕ) (hc : 1 ≤ c) (hcop6 : Nat.Coprime c 6) :
    (∀ A B : ℕ, 1 ≤ B → IsTcInvariantAPSufficient c A B) ↔ c = 1 :=
  three_x_plus_c_ap_sufficient_iff_eq_one c hc hcop6

/--
If `1 < Nat.gcd B c` (for `1 ≤ c`, `Nat.Coprime c 6`, and `1 ≤ B`), then `A + B · ℕ` is not
`T_{3,c}`-invariant-sufficient.
-/
theorem ap_not_sufficient_of_prime_dvd_gcd
    (c A B : ℕ) (_hc : 1 ≤ c) (hcop6 : Nat.Coprime c 6)
    (hB : 1 ≤ B) (hgcd : 1 < Nat.gcd B c) :
    ¬ IsTcInvariantAPSufficient c A B := by
  have hc_odd : c % 2 = 1 := odd_of_coprime_six hcop6
  have hdB : Nat.gcd B c ∣ B := Nat.gcd_dvd_left B c
  have hdc : Nat.gcd B c ∣ c := Nat.gcd_dvd_right B c
  have hcop_d : Nat.Coprime (Nat.gcd B c) (2 * 3) := hcop6.coprime_dvd_left hdc
  obtain ⟨P, hP, hAP, hFail⟩ :=
    ap_misses_stratum_of_gcd_B_c_gt_one 3 c A B (Nat.gcd B c)
      (by decide) hc_odd hB hgcd hdB hdc hcop_d
  intro hSuff
  exact hFail (hSuff P (fun n _ => hP n) hAP)

/--
Prime-divisor form of `ap_not_sufficient_of_prime_dvd_gcd`: any prime `p` dividing both `B` and
`c` (when `1 ≤ c`, `Nat.Coprime c 6`, `1 ≤ B`) blocks `T_{3,c}`-invariant sufficiency of
`A + B · ℕ`.
-/
theorem ap_not_sufficient_of_common_prime_dvd
    (c A B p : ℕ) (hc : 1 ≤ c) (hcop6 : Nat.Coprime c 6)
    (hB : 1 ≤ B) (hp : Nat.Prime p) (hpB : p ∣ B) (hpc : p ∣ c) :
    ¬ IsTcInvariantAPSufficient c A B := by
  have hpd : p ∣ Nat.gcd B c := Nat.dvd_gcd hpB hpc
  have hgcd_pos : 0 < Nat.gcd B c := Nat.gcd_pos_of_pos_right B hc
  have hple : p ≤ Nat.gcd B c := Nat.le_of_dvd hgcd_pos hpd
  have hgcd_gt : 1 < Nat.gcd B c := lt_of_lt_of_le hp.one_lt hple
  exact ap_not_sufficient_of_prime_dvd_gcd c A B hc hcop6 hB hgcd_gt

end APDichotomy

section ThreeXPlusFiveSeparation

/--
Under `3x + 5` (`genShortcutStep 3 5`), two starting values with `5 ∣ m` and `5 ∤ n` can never
merge along any number of iterations.
-/
theorem three_x_plus_five_strata_never_merge
    {m n : ℕ} (hm : 5 ∣ m) (hn : ¬ (5 ∣ n)) :
    ∀ t₁ t₂ : ℕ, iterGenShortcut 3 5 t₁ m ≠ iterGenShortcut 3 5 t₂ n := by
  intro t₁ t₂ heq
  have hm_t : 5 ∣ iterGenShortcut 3 5 t₁ m :=
    (gen_two_b_c_divisor_strata_invariance_iter 3 5 5 t₁ m
      (by decide) (by decide) (dvd_refl 5) (by decide)).mpr hm
  have hn_t : ¬ (5 ∣ iterGenShortcut 3 5 t₂ n) := by
    intro hdiv
    exact hn ((gen_two_b_c_divisor_strata_invariance_iter 3 5 5 t₂ n
      (by decide) (by decide) (dvd_refl 5) (by decide)).mp hdiv)
  rw [heq] at hm_t
  exact hn_t hm_t

/--
**Explicit `3x + 5` Stratum and Cycle Separation (`three_x_plus_five_stratum_cycle_separation`):**
For `T_{3,5}` (`genShortcutStep 3 5`):
1. `{5, 10}` is a 2-cycle inside the `5 · ℕ` stratum.
2. `{95, 145, 220, 110, 55}` is a `5 · ℕ`-stratum trajectory segment lifted via
   `95 = 5 * 19` from `3x + 1`, entering `{5, 10}` at step `t = 14`.
3. `{19, 31, 49, 76, 38}` and `{23, 37, 58, 29, 46}` are 5-cycles in the `5 ∤ ·` stratum
   (complementing `three_x_plus_five_delta2_cycle_19` and `three_x_plus_five_synchronous_sharpness`).
4. Every progression `A + 5 · ℕ` fails `IsTcInvariantAPSufficient 5 A 5`.
5. No orbit starting in `5 · ℕ` merges with any orbit starting in `5 ∤ ·`; in particular, the
   concrete `> 2^27` witnesses `5 * (2^28 + 1)` and `2^28 + 1` remain permanently separated.
-/
theorem three_x_plus_five_stratum_cycle_separation :
    (genShortcutStep 3 5 5 = 10 ∧ genShortcutStep 3 5 10 = 5 ∧
      iterGenShortcut 3 5 2 5 = 5 ∧ 5 ∣ 5 ∧ 5 ∣ 10) ∧
    (genShortcutStep 3 5 95 = 145 ∧ genShortcutStep 3 5 145 = 220 ∧
      genShortcutStep 3 5 220 = 110 ∧ genShortcutStep 3 5 110 = 55 ∧
      iterGenShortcut 3 5 14 95 = 5 ∧ 5 ∣ 95) ∧
    (genShortcutStep 3 5 19 = 31 ∧ genShortcutStep 3 5 31 = 49 ∧
      genShortcutStep 3 5 49 = 76 ∧ genShortcutStep 3 5 76 = 38 ∧
      genShortcutStep 3 5 38 = 19 ∧ iterGenShortcut 3 5 5 19 = 19 ∧ ¬ (5 ∣ 19)) ∧
    (genShortcutStep 3 5 23 = 37 ∧ genShortcutStep 3 5 37 = 58 ∧
      genShortcutStep 3 5 58 = 29 ∧ genShortcutStep 3 5 29 = 46 ∧
      genShortcutStep 3 5 46 = 23 ∧ iterGenShortcut 3 5 5 23 = 23 ∧ ¬ (5 ∣ 23)) ∧
    (∀ A : ℕ, ¬ IsTcInvariantAPSufficient 5 A 5) ∧
    (2 ^ 27 < 2 ^ 28 + 1 ∧ 2 ^ 27 < 5 * (2 ^ 28 + 1) ∧
      5 ∣ 5 * (2 ^ 28 + 1) ∧ ¬ (5 ∣ 2 ^ 28 + 1) ∧
      ∀ t₁ t₂ : ℕ, iterGenShortcut 3 5 t₁ (5 * (2 ^ 28 + 1)) ≠ iterGenShortcut 3 5 t₂ (2 ^ 28 + 1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · intro A
    exact ap_not_sufficient_of_prime_dvd_gcd 5 A 5 (by decide) (by decide) (by decide) (by decide)
  · have hlt1 : 2 ^ 27 < 2 ^ 28 + 1 := by norm_num
    have hlt2 : 2 ^ 27 < 5 * (2 ^ 28 + 1) := by norm_num
    have hdiv5 : 5 ∣ 5 * (2 ^ 28 + 1) := dvd_mul_right 5 (2 ^ 28 + 1)
    have hndiv5 : ¬ (5 ∣ 2 ^ 28 + 1) := by norm_num
    exact ⟨hlt1, hlt2, hdiv5, hndiv5, three_x_plus_five_strata_never_merge hdiv5 hndiv5⟩

end ThreeXPlusFiveSeparation

end CollatzAnalytic.GenAPSufficiencyDichotomy
