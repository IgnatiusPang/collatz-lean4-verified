import CollatzAnalytic.MultiTermSUnitCluster

/-!
# Phase 67 Track 6: Bounded Partial Moduli `M ∣ 2^S - 3^A` Carry No Cycle Information

Generalises the single-instance barrier `B-24` (`MultiTermSUnitCluster.lean`, `D = 295`) to a
structural, universally quantified statement about the local test
"`M ∣ 2^S - 3^A` and `M ∣ wordC S w`" for a fixed modulus `M`.

1. **Concatenation closure (`wordC_modular_concat_closure`, `concatWord_modular_closure`):**
   for every integer `M`, the set of words with `M ∣ 2^S - 3^A` and `M ∣ wordC` is closed under
   concatenation, because `wordC (u ++ v) = 3^(A v) * wordC u + 2^(S u) * wordC v` and
   `D (u ++ v) = 2^(S u) * D v + 3^(A v) * D u`.
2. **Uniform infinite family (`f2_family_partial_modulus_barrier`):** for every `n` the word
   `(11110000)^n ++ 1111101000100` has `S = 8n + 13`, `A = 4n + 7`, `gcd(S, A) = 1`,
   `3^A < 2^S`, `5 ∣ 2^S - 3^A`, `5 ∣ wordC`, and yet `2^S - 3^A ∤ wordC`
   (indeed `0 < wordC < 2^S - 3^A`).
3. **Weight-one local zero (`wordC_weight_one_eq_two_pow`, `not_dvd_wordC_of_weight_one`):**
   a weight-`1` word has `wordC = 2^k`, a unit modulo every odd `M > 1`; the local test does
   reject words, but only at tiny weight.
4. **Non-vacuity (`f2_family_witness_above_sieve`):** the member `n = 2` has
   `2^29 - 3^15 = 522522005 > 2^27`.

Lab: `simulations/discovery/small_order_prime_power_wordC_lab.py`.
-/

namespace CollatzAnalytic.ModularWordCValuationBarrier

open CollatzAnalytic.TwoSwapCutRotation

/-! ### 1. Append identities for `onesTotal` and `wordC` -/

private lemma onesTotal_append (S₁ S₂ : ℕ) (w : ℕ → Bool) :
    onesTotal (S₁ + S₂) w = onesTotal S₁ w + onesTotal S₂ (fun k => w (k + S₁)) := by
  induction S₂ with
  | zero => simp [onesTotal]
  | succ t ih =>
    rw [← Nat.add_assoc, onesTotal_succ, onesTotal_succ, ih, Nat.add_comm S₁ t, Nat.add_assoc]

private lemma wordC_append (S₁ S₂ : ℕ) (w : ℕ → Bool) :
    wordC (S₁ + S₂) w =
      3 ^ onesTotal S₂ (fun k => w (k + S₁)) * wordC S₁ w
        + 2 ^ S₁ * wordC S₂ (fun k => w (k + S₁)) := by
  induction S₂ with
  | zero => simp [onesTotal, wordC]
  | succ t ih =>
    rw [← Nat.add_assoc, wordC_succ, wordC_succ, onesTotal_succ, ih, Nat.add_comm S₁ t]
    cases h : w (t + S₁)
    · simp
    · simp only [↓reduceIte, pow_succ, pow_add]
      ring

/-- **Concatenation closure of the partial-modulus test (sliced form).** For every integer `M`
    and every split `S₁ + S₂` of a parity word `w`, if both pieces pass
    "`M ∣ 2^S - 3^A` and `M ∣ wordC`", so does the whole word. -/
theorem wordC_modular_concat_closure (M : ℤ) (S₁ S₂ : ℕ) (w : ℕ → Bool)
    (hD₁ : M ∣ (2 : ℤ) ^ S₁ - 3 ^ onesTotal S₁ w)
    (hC₁ : M ∣ (wordC S₁ w : ℤ))
    (hD₂ : M ∣ (2 : ℤ) ^ S₂ - 3 ^ onesTotal S₂ (fun k => w (k + S₁)))
    (hC₂ : M ∣ (wordC S₂ (fun k => w (k + S₁)) : ℤ)) :
    M ∣ (2 : ℤ) ^ (S₁ + S₂) - 3 ^ onesTotal (S₁ + S₂) w ∧
      M ∣ (wordC (S₁ + S₂) w : ℤ) := by
  constructor
  · rw [onesTotal_append]
    have h_id : (2 : ℤ) ^ (S₁ + S₂)
        - 3 ^ (onesTotal S₁ w + onesTotal S₂ (fun k => w (k + S₁))) =
        2 ^ S₁ * (2 ^ S₂ - 3 ^ onesTotal S₂ (fun k => w (k + S₁)))
          + 3 ^ onesTotal S₂ (fun k => w (k + S₁)) * (2 ^ S₁ - 3 ^ onesTotal S₁ w) := by
      ring
    rw [h_id]
    exact dvd_add (dvd_mul_of_dvd_right hD₂ _) (dvd_mul_of_dvd_right hD₁ _)
  · rw [wordC_append]
    push_cast
    exact dvd_add (dvd_mul_of_dvd_right hC₁ _) (dvd_mul_of_dvd_right hC₂ _)

/-! ### 2. Explicit concatenation of `ℕ → Bool` words -/

/-- The word `u` on `[0, S₁)` followed by `v` shifted to start at `S₁`. -/
def concatWord (S₁ : ℕ) (u v : ℕ → Bool) : ℕ → Bool :=
  fun k => if k < S₁ then u k else v (k - S₁)

private lemma onesTotal_congr {S : ℕ} {u v : ℕ → Bool} (h : ∀ k < S, u k = v k) :
    onesTotal S u = onesTotal S v := by
  induction S with
  | zero => simp [onesTotal]
  | succ t ih =>
    rw [onesTotal_succ, onesTotal_succ, ih (fun k hk => h k (Nat.lt_succ_of_lt hk)),
      h t (Nat.lt_succ_self t)]

private lemma wordC_congr {S : ℕ} {u v : ℕ → Bool} (h : ∀ k < S, u k = v k) :
    wordC S u = wordC S v := by
  induction S with
  | zero => simp [wordC]
  | succ t ih =>
    rw [wordC_succ, wordC_succ, ih (fun k hk => h k (Nat.lt_succ_of_lt hk)),
      h t (Nat.lt_succ_self t)]

private lemma concatWord_shift (S₁ : ℕ) (u v : ℕ → Bool) :
    (fun k => concatWord S₁ u v (k + S₁)) = v := by
  funext k
  simp [concatWord]

private lemma concatWord_prefix (S₁ : ℕ) (u v : ℕ → Bool) :
    ∀ k < S₁, concatWord S₁ u v k = u k := by
  intro k hk
  simp [concatWord, hk]

/-- `onesTotal` is additive under concatenation. -/
theorem onesTotal_concatWord (S₁ S₂ : ℕ) (u v : ℕ → Bool) :
    onesTotal (S₁ + S₂) (concatWord S₁ u v) = onesTotal S₁ u + onesTotal S₂ v := by
  rw [onesTotal_append, concatWord_shift, onesTotal_congr (concatWord_prefix S₁ u v)]

/-- `wordC (u ++ v) = 3^(A v) * wordC u + 2^(S u) * wordC v`. -/
theorem wordC_concatWord (S₁ S₂ : ℕ) (u v : ℕ → Bool) :
    wordC (S₁ + S₂) (concatWord S₁ u v) =
      3 ^ onesTotal S₂ v * wordC S₁ u + 2 ^ S₁ * wordC S₂ v := by
  rw [wordC_append, concatWord_shift, wordC_congr (concatWord_prefix S₁ u v)]

/-- **Concatenation closure of the partial-modulus test (two-word form).** -/
theorem concatWord_modular_closure (M : ℤ) (S₁ S₂ : ℕ) (u v : ℕ → Bool)
    (hD₁ : M ∣ (2 : ℤ) ^ S₁ - 3 ^ onesTotal S₁ u) (hC₁ : M ∣ (wordC S₁ u : ℤ))
    (hD₂ : M ∣ (2 : ℤ) ^ S₂ - 3 ^ onesTotal S₂ v) (hC₂ : M ∣ (wordC S₂ v : ℤ)) :
    M ∣ (2 : ℤ) ^ (S₁ + S₂) - 3 ^ onesTotal (S₁ + S₂) (concatWord S₁ u v) ∧
      M ∣ (wordC (S₁ + S₂) (concatWord S₁ u v) : ℤ) := by
  apply wordC_modular_concat_closure
  · rwa [onesTotal_congr (concatWord_prefix S₁ u v)]
  · rwa [wordC_congr (concatWord_prefix S₁ u v)]
  · rwa [concatWord_shift]
  · rwa [concatWord_shift]

/-! ### 3. The uniform family `(11110000)^n ++ 1111101000100` at `M = 5` -/

/-- Block `11110000` (`S = 8`, `A = 4`, `wordC = 65`, `D = 175`). -/
def blockU (k : ℕ) : Bool := decide (k < 4)

/-- Tail `1111101000100` (`S = 13`, `A = 7`, `wordC = 3115`, `D = 6005`). -/
def tailV (k : ℕ) : Bool := decide (k < 5) || k == 6 || k == 10

/-- `f2Word n = (11110000)^n ++ 1111101000100`, of length `8n + 13` and weight `4n + 7`. -/
def f2Word : ℕ → ℕ → Bool
  | 0 => tailV
  | n + 1 => concatWord 8 blockU (f2Word n)

theorem blockU_data : onesTotal 8 blockU = 4 ∧ wordC 8 blockU = 65 := by
  decide

theorem tailV_data : onesTotal 13 tailV = 7 ∧ wordC 13 tailV = 3115 := by
  decide

/-- The first `21` bits of `f2Word 1` spell `11110000 1111101000100`. -/
example : (List.range 21).map (f2Word 1) =
    [true, true, true, true, false, false, false, false,
     true, true, true, true, true, false, true, false, false, false, true, false, false] := by
  decide

theorem onesTotal_f2Word_succ (n : ℕ) :
    onesTotal (8 * (n + 1) + 13) (f2Word (n + 1)) = 4 + onesTotal (8 * n + 13) (f2Word n) := by
  have h : 8 * (n + 1) + 13 = 8 + (8 * n + 13) := by ring
  rw [h]
  show onesTotal (8 + (8 * n + 13)) (concatWord 8 blockU (f2Word n)) = _
  rw [onesTotal_concatWord, blockU_data.1]

theorem wordC_f2Word_succ (n : ℕ) :
    wordC (8 * (n + 1) + 13) (f2Word (n + 1)) =
      3 ^ onesTotal (8 * n + 13) (f2Word n) * 65 + 256 * wordC (8 * n + 13) (f2Word n) := by
  have h : 8 * (n + 1) + 13 = 8 + (8 * n + 13) := by ring
  rw [h]
  show wordC (8 + (8 * n + 13)) (concatWord 8 blockU (f2Word n)) = _
  rw [wordC_concatWord, blockU_data.2]
  norm_num

private lemma f2_invariant (n : ℕ) :
    onesTotal (8 * n + 13) (f2Word n) = 4 * n + 7 ∧
      (5 : ℤ) ∣ (2 : ℤ) ^ (8 * n + 13) - 3 ^ onesTotal (8 * n + 13) (f2Word n) ∧
      (5 : ℤ) ∣ (wordC (8 * n + 13) (f2Word n) : ℤ) ∧
      0 < wordC (8 * n + 13) (f2Word n) ∧
      wordC (8 * n + 13) (f2Word n) + 3 ^ (4 * n + 7) < 2 ^ (8 * n + 13) := by
  induction n with
  | zero =>
    have hA : onesTotal 13 (f2Word 0) = 7 := tailV_data.1
    have hC : wordC 13 (f2Word 0) = 3115 := tailV_data.2
    refine ⟨hA, ?_, ?_, ?_, ?_⟩
    · show (5 : ℤ) ∣ (2 : ℤ) ^ 13 - 3 ^ onesTotal 13 (f2Word 0)
      rw [hA]; norm_num
    · show (5 : ℤ) ∣ (wordC 13 (f2Word 0) : ℤ)
      rw [hC]; norm_num
    · show 0 < wordC 13 (f2Word 0)
      rw [hC]; norm_num
    · show wordC 13 (f2Word 0) + 3 ^ 7 < 2 ^ 13
      rw [hC]; norm_num
  | succ n ih =>
    obtain ⟨hA, hD, hC5, hpos, hlt⟩ := ih
    have hA' : onesTotal (8 * (n + 1) + 13) (f2Word (n + 1)) = 4 * (n + 1) + 7 := by
      rw [onesTotal_f2Word_succ, hA]; ring
    have hC' := wordC_f2Word_succ n
    rw [hA] at hC'
    have hsplit : 8 * (n + 1) + 13 = 8 + (8 * n + 13) := by ring
    have hclos := concatWord_modular_closure 5 8 (8 * n + 13) blockU (f2Word n)
      (by rw [blockU_data.1]; norm_num) (by rw [blockU_data.2]; norm_num) hD hC5
    rw [← hsplit] at hclos
    have h3 : 3 ^ (4 * (n + 1) + 7) = 81 * 3 ^ (4 * n + 7) := by
      rw [show 4 * (n + 1) + 7 = (4 * n + 7) + 4 by ring, pow_add]; norm_num [mul_comm]
    have h2 : 2 ^ (8 * (n + 1) + 13) = 256 * 2 ^ (8 * n + 13) := by
      rw [show 8 * (n + 1) + 13 = (8 * n + 13) + 8 by ring, pow_add]; norm_num [mul_comm]
    have h3pos : 0 < 3 ^ (4 * n + 7) := by positivity
    refine ⟨hA', hclos.1, hclos.2, ?_, ?_⟩
    · rw [hC']; omega
    · rw [hC', h3, h2]; omega

/-- **Barrier (bounded partial moduli are blind, uniformly in `n`).** For every `n` the primitive
    word `(11110000)^n ++ 1111101000100` has length `S = 8n + 13`, weight `A = 4n + 7` with
    `gcd(S, A) = 1` and `3^A < 2^S`, passes the partial-modulus test at `M = 5`
    (`5 ∣ 2^S - 3^A` and `5 ∣ wordC`), and is not a cycle word: `2^S - 3^A ∤ wordC`. -/
theorem f2_family_partial_modulus_barrier (n : ℕ) :
    onesTotal (8 * n + 13) (f2Word n) = 4 * n + 7 ∧
      Nat.Coprime (8 * n + 13) (4 * n + 7) ∧
      3 ^ (4 * n + 7) < 2 ^ (8 * n + 13) ∧
      5 ∣ 2 ^ (8 * n + 13) - 3 ^ (4 * n + 7) ∧
      5 ∣ wordC (8 * n + 13) (f2Word n) ∧
      0 < wordC (8 * n + 13) (f2Word n) ∧
      wordC (8 * n + 13) (f2Word n) < 2 ^ (8 * n + 13) - 3 ^ (4 * n + 7) ∧
      ¬ (2 ^ (8 * n + 13) - 3 ^ (4 * n + 7)) ∣ wordC (8 * n + 13) (f2Word n) := by
  obtain ⟨hA, hD, hC5, hpos, hlt⟩ := f2_invariant n
  rw [hA] at hD
  have hsign : 3 ^ (4 * n + 7) < 2 ^ (8 * n + 13) := by omega
  have hCD : wordC (8 * n + 13) (f2Word n) < 2 ^ (8 * n + 13) - 3 ^ (4 * n + 7) := by omega
  refine ⟨hA, ?_, hsign, ?_, ?_, hpos, hCD, ?_⟩
  · have hg : Nat.gcd (8 * n + 13) (4 * n + 7) ∣ 2 * (4 * n + 7) - (8 * n + 13) :=
      Nat.dvd_sub (Dvd.dvd.mul_left (Nat.gcd_dvd_right _ _) 2) (Nat.gcd_dvd_left _ _)
    have h1 : 2 * (4 * n + 7) - (8 * n + 13) = 1 := by omega
    rw [h1] at hg
    exact Nat.dvd_one.mp hg
  · have hcast : ((2 ^ (8 * n + 13) - 3 ^ (4 * n + 7) : ℕ) : ℤ) =
        (2 : ℤ) ^ (8 * n + 13) - 3 ^ (4 * n + 7) := by
      rw [Nat.cast_sub hsign.le]; push_cast; ring
    rw [← hcast] at hD
    exact_mod_cast hD
  · exact_mod_cast hC5
  · intro hdvd
    have := Nat.le_of_dvd hpos hdvd
    omega

/-! ### 4. Weight-one words: the local test does reject, but only at tiny weight -/

private lemma wordC_eq_zero_of_onesTotal_eq_zero (S : ℕ) (w : ℕ → Bool)
    (h : onesTotal S w = 0) : wordC S w = 0 := by
  induction S with
  | zero => simp [wordC]
  | succ t ih =>
    rw [onesTotal_succ] at h
    rw [wordC_succ]
    cases hw : w t
    · simp only [hw, Bool.false_eq_true, ↓reduceIte, add_zero] at h
      simpa using ih h
    · simp [hw] at h

/-- A weight-`1` word has `wordC = 2^k` for the position `k` of its single `1`. -/
theorem wordC_weight_one_eq_two_pow (S : ℕ) (w : ℕ → Bool) (h : onesTotal S w = 1) :
    ∃ k < S, wordC S w = 2 ^ k := by
  induction S with
  | zero => simp [onesTotal] at h
  | succ t ih =>
    rw [onesTotal_succ] at h
    rw [wordC_succ]
    cases hw : w t
    · simp only [hw, Bool.false_eq_true, ↓reduceIte, add_zero] at h
      obtain ⟨k, hk, hC⟩ := ih h
      exact ⟨k, Nat.lt_succ_of_lt hk, by simpa using hC⟩
    · simp only [hw, ↓reduceIte] at h
      have h0 : onesTotal t w = 0 := by omega
      exact ⟨t, Nat.lt_succ_self t, by simp [wordC_eq_zero_of_onesTotal_eq_zero t w h0]⟩

/-- **Weight-one local zero.** For odd `M > 1` no weight-`1` word passes `M ∣ wordC`
    (so the partial-modulus test does forbid `(S, 1)` for all `S`, a bounded-weight effect). -/
theorem not_dvd_wordC_of_weight_one {M : ℕ} (hM : 1 < M) (hodd : Nat.Coprime M 2)
    (S : ℕ) (w : ℕ → Bool) (h : onesTotal S w = 1) : ¬ M ∣ wordC S w := by
  obtain ⟨k, _, hC⟩ := wordC_weight_one_eq_two_pow S w h
  rw [hC]
  intro hdvd
  have := (Nat.Coprime.pow_right k hodd).eq_one_of_dvd hdvd
  omega

/-! ### 5. Non-vacuity above the `2^27` sieve -/

/-- The member `n = 2` (`S = 29`, `A = 15`): `wordC = 252050875 = 5 * 50410175`,
    `D = 2^29 - 3^15 = 522522005 = 5 * 104504401 > 2^27`, and `D ∤ wordC`. -/
theorem f2_family_witness_above_sieve :
    onesTotal 29 (f2Word 2) = 15 ∧
      wordC 29 (f2Word 2) = 252050875 ∧
      2 ^ 27 < 2 ^ 29 - 3 ^ 15 ∧
      5 ∣ 2 ^ 29 - 3 ^ 15 ∧
      5 ∣ wordC 29 (f2Word 2) ∧
      ¬ (2 ^ 29 - 3 ^ 15) ∣ wordC 29 (f2Word 2) := by
  have hA1 := onesTotal_f2Word_succ 0
  have hC1 := wordC_f2Word_succ 0
  have hA2 := onesTotal_f2Word_succ 1
  have hC2 := wordC_f2Word_succ 1
  have hA0 : onesTotal (8 * 0 + 13) (f2Word 0) = 7 := tailV_data.1
  have hC0 : wordC (8 * 0 + 13) (f2Word 0) = 3115 := tailV_data.2
  rw [hA0, hC0] at hC1
  rw [hA0] at hA1
  rw [hA1, hC1] at hC2
  rw [hA1] at hA2
  norm_num at hA2 hC2
  refine ⟨hA2, hC2, by norm_num, by norm_num, ?_, ?_⟩
  · rw [hC2]; norm_num
  · rw [hC2]; norm_num

example : ∃ n : ℕ, 2 ^ 27 < 2 ^ (8 * n + 13) - 3 ^ (4 * n + 7) ∧
    5 ∣ 2 ^ (8 * n + 13) - 3 ^ (4 * n + 7) ∧ 5 ∣ wordC (8 * n + 13) (f2Word n) ∧
    ¬ (2 ^ (8 * n + 13) - 3 ^ (4 * n + 7)) ∣ wordC (8 * n + 13) (f2Word n) :=
  ⟨2, by norm_num, (f2_family_partial_modulus_barrier 2).2.2.2.1,
    (f2_family_partial_modulus_barrier 2).2.2.2.2.1,
    (f2_family_partial_modulus_barrier 2).2.2.2.2.2.2.2⟩

end CollatzAnalytic.ModularWordCValuationBarrier

#print axioms CollatzAnalytic.ModularWordCValuationBarrier.wordC_modular_concat_closure
#print axioms CollatzAnalytic.ModularWordCValuationBarrier.concatWord_modular_closure
#print axioms CollatzAnalytic.ModularWordCValuationBarrier.f2_family_partial_modulus_barrier
#print axioms CollatzAnalytic.ModularWordCValuationBarrier.wordC_weight_one_eq_two_pow
#print axioms CollatzAnalytic.ModularWordCValuationBarrier.not_dvd_wordC_of_weight_one
#print axioms CollatzAnalytic.ModularWordCValuationBarrier.f2_family_witness_above_sieve
