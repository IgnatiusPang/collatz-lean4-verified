import CollatzLean.CrandallSixtyFourPowerLaw
import CollatzLean.Cycles
import CollatzLean.Steiner
import CollatzLean.KrasikovCertCheck0
import CollatzLean.KrasikovCertCheck1
import CollatzLean.KrasikovCertCheck2

namespace CollatzLean

/-!
## References & Attribution
- Mathematical method: I. Krasikov and J. C. Lagarias, "Bounds for the 3x+1 problem using
  difference inequalities", *Acta Arithmetica* 109 (2003), 237–258 (`krasikov-lagarias2003`).
- Lean 4 LP-certificate inspiration (`Grid50` / `Krasikov50`, exponent `0.8676`):
  M. Sharpe, `msharpe248/collatz`, licensed under the MIT License (`sharpe-collatz`).
  Independent clean-room Lean 4 formalization adapted to `CollatzLean.reachesOneCount`.
-/

/-- Canonical alias for `countReachingOne X`: count of `1 ≤ n ≤ X` whose Collatz orbit reaches `1`. -/
noncomputable abbrev reachesOneCount (X : Nat) : Nat :=
  countReachingOne X

private theorem countSetBelow_mono_pred (P Q : Nat → Prop) :
    ∀ N, (∀ n < N, P n → Q n) → countSetBelow P N ≤ countSetBelow Q N
  | 0, _ => Nat.le_refl 0
  | N + 1, hPQ => by
    simp only [countSetBelow]
    have hrec := countSetBelow_mono_pred P Q N fun n hn hp => hPQ n (by omega) hp
    by_cases hPN : P N
    · have hQN : Q N := hPQ N (by omega) hPN
      simp only [hPN, hQN, ↓reduceIte]
      omega
    · simp only [hPN, ↓reduceIte]
      by_cases hQN : Q N <;> simp only [hQN, ↓reduceIte] <;> omega

private theorem countSetBelow_mono_bound (P : Nat → Prop) :
    ∀ A B, A ≤ B → countSetBelow P A ≤ countSetBelow P B := by
  intro A B hAB
  have hstep : ∀ N, countSetBelow P N ≤ countSetBelow P (N + 1) := by
    intro N; simp only [countSetBelow]; split <;> omega
  have hadd : ∀ d N, countSetBelow P N ≤ countSetBelow P (N + d) := by
    intro d
    induction d with
    | zero => intro N; simp
    | succ d ih =>
      intro N
      exact Nat.le_trans (ih N) (by rw [← Nat.add_assoc]; exact hstep (N + d))
  have heq : B = A + (B - A) := by omega
  rw [heq]
  exact hadd (B - A) A

theorem reachesOneCount_mono {A B : Nat} (hAB : A ≤ B) :
    reachesOneCount A ≤ reachesOneCount B :=
  countSetBelow_mono_bound _ (A + 1) (B + 1) (by omega)

theorem one_le_reachesOneCount {X : Nat} (hX : 1 ≤ X) :
    1 ≤ reachesOneCount X := by
  have h1 : 1 ≤ reachesOneCount 1 := by
    have hpow := reaches_one_count_sixty_four_pow 0
    simpa [reachesOneCount] using hpow
  exact Nat.le_trans h1 (reachesOneCount_mono hX)

private theorem countSetBelow_point_add_one (P R : Nat → Prop) :
    ∀ N u, u < N → R u → ¬ P u → (∀ n < N, P n → R n) →
      1 + countSetBelow P N ≤ countSetBelow R N
  | 0, u, hu, _, _, _ => absurd hu (Nat.not_lt_zero _)
  | N + 1, u, hu, hRu, hnPu, hPR => by
    simp only [countSetBelow]
    by_cases huN : u = N
    · subst huN
      simp only [hRu, hnPu, ↓reduceIte]
      have hrec := countSetBelow_mono_pred P R u fun n hn hp => hPR n (by omega) hp
      omega
    · have hu_lt : u < N := by omega
      have hrec := countSetBelow_point_add_one P R N u hu_lt hRu hnPu fun n hn hp => hPR n (by omega) hp
      by_cases hPN : P N
      · have hRN : R N := hPR N (by omega) hPN
        simp only [hPN, hRN, ↓reduceIte]
        omega
      · simp only [hPN, ↓reduceIte]
        by_cases hRN : R N <;> simp only [hRN, ↓reduceIte] <;> omega

private theorem countSetBelow_point_add_two (P Q R : Nat → Prop) :
    ∀ N u, u < N → R u → ¬ P u → ¬ Q u →
      (∀ n < N, P n → R n) → (∀ n < N, Q n → R n) → (∀ n < N, ¬ (P n ∧ Q n)) →
      1 + countSetBelow P N + countSetBelow Q N ≤ countSetBelow R N
  | 0, u, hu, _, _, _, _, _, _ => absurd hu (Nat.not_lt_zero _)
  | N + 1, u, hu, hRu, hnPu, hnQu, hPR, hQR, hPQ => by
    simp only [countSetBelow]
    by_cases huN : u = N
    · subst huN
      simp only [hRu, hnPu, hnQu, ↓reduceIte]
      have aux : ∀ M, (∀ n < M, P n → R n) → (∀ n < M, Q n → R n) → (∀ n < M, ¬ (P n ∧ Q n)) →
          countSetBelow P M + countSetBelow Q M ≤ countSetBelow R M := by
        intro M
        induction M with
        | zero => intro _ _ _; simp [countSetBelow]
        | succ M ih =>
          intro h1 h2 h12
          simp only [countSetBelow]
          have hrec := ih (fun n hn => h1 n (by omega)) (fun n hn => h2 n (by omega))
            (fun n hn => h12 n (by omega))
          by_cases hPM : P M <;> by_cases hQM : Q M
          · exact absurd ⟨hPM, hQM⟩ (h12 M (by omega))
          · have hRM := h1 M (by omega) hPM
            simp only [hPM, hQM, hRM, ↓reduceIte]
            omega
          · have hRM := h2 M (by omega) hQM
            simp only [hPM, hQM, hRM, ↓reduceIte]
            omega
          · simp only [hPM, hQM, ↓reduceIte]
            by_cases hRM : R M <;> simp only [hRM, ↓reduceIte] <;> omega
      have hsub := aux u (fun n hn => hPR n (by omega)) (fun n hn => hQR n (by omega))
        (fun n hn => hPQ n (by omega))
      omega
    · have hu_lt : u < N := by omega
      have hrec := countSetBelow_point_add_two P Q R N u hu_lt hRu hnPu hnQu
        (fun n hn => hPR n (by omega)) (fun n hn => hQR n (by omega)) (fun n hn => hPQ n (by omega))
      by_cases hPN : P N <;> by_cases hQN : Q N
      · exact absurd ⟨hPN, hQN⟩ (hPQ N (by omega))
      · have hRN := hPR N (by omega) hPN
        simp only [hPN, hQN, hRN, ↓reduceIte]
        omega
      · have hRN := hQR N (by omega) hQN
        simp only [hPN, hQN, hRN, ↓reduceIte]
        omega
      · simp only [hPN, hQN, ↓reduceIte]
        by_cases hRN : R N <;> simp only [hRN, ↓reduceIte] <;> omega

/-! ### Part 1: `Grid65` Scale Table (`+38 / -65` Logarithmic Discretization) -/

private def grid65RemList : List Nat :=
  [ 10000000, 10107209, 10215567, 10325086, 10435780
  , 10547661, 10660741, 10775033, 10890551, 11007307
  , 11125315, 11244588, 11365139, 11486984, 11610134
  , 11734605, 11860410, 11987564, 12116081, 12245975
  , 12377263, 12509958, 12644075, 12779631, 12916639
  , 13055117, 13195079, 13336542, 13479521, 13624033
  , 13770095, 13917722, 14066932, 14217741, 14370168
  , 14524229, 14679941, 14837322, 14996391, 15157166
  , 15319664, 15483904, 15649904, 15817685, 15987264
  , 16158661, 16331896, 16506988, 16683957, 16862824
  , 17043608, 17226330, 17411011, 17597672, 17786335
  , 17977019, 18169749, 18364544, 18561428, 18760422
  , 18961550, 19164834, 19370298, 19577964, 19787857 ]

/-- Exact `Grid65` mantissa `⌊10^7 · 2^(j/65)⌉` for `j ∈ 0..64`. -/
def grid65Rem (j : Nat) : Nat :=
  grid65RemList.getD j 20000000

/-- Discretized `Grid65` capacity threshold `2^(t/65) · r_{t % 65}`. -/
def cap65 (t : Nat) : Nat :=
  2 ^ (t / 65) * grid65Rem (t % 65)

private def checkGrid65Mono : Nat → Bool
  | 0 => true
  | k + 1 => decide (grid65Rem k ≤ grid65Rem (k + 1)) && checkGrid65Mono k

private def checkGrid65Shift : Nat → Bool
  | 0 => true
  | k + 1 =>
    let ok :=
      if k < 27 then decide (2 * grid65Rem (k + 38) ≤ 3 * grid65Rem k)
      else decide (4 * grid65Rem (k - 27) ≤ 3 * grid65Rem k)
    ok && checkGrid65Shift k

private theorem checkGrid65Mono_ok :
    checkGrid65Mono 64 = true ∧ decide (grid65Rem 64 ≤ 2 * grid65Rem 0) = true := by
  decide

private theorem checkGrid65Shift_ok : checkGrid65Shift 65 = true := by
  decide

private theorem checkGrid65Mono_sound :
    ∀ N, checkGrid65Mono N = true → ∀ k < N, grid65Rem k ≤ grid65Rem (k + 1)
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | N + 1, h, k, hk => by
    simp only [checkGrid65Mono, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hklt | rfl
    · exact checkGrid65Mono_sound N h.2 k hklt
    · exact h.1

private theorem checkGrid65Shift_sound :
    ∀ N, checkGrid65Shift N = true →
      ∀ k < N,
        (k < 27 → 2 * grid65Rem (k + 38) ≤ 3 * grid65Rem k) ∧
        (27 ≤ k → 4 * grid65Rem (k - 27) ≤ 3 * grid65Rem k)
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | N + 1, h, k, hk => by
    simp only [checkGrid65Shift, Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hklt | rfl
    · exact checkGrid65Shift_sound N h.2 k hklt
    · constructor <;> intro hk'
      · have h1 := h.1
        simp only [hk', ↓reduceIte, decide_eq_true_eq] at h1
        exact h1
      · have hnot : ¬ k < 27 := by omega
        have h1 := h.1
        simp only [hnot, ↓reduceIte, decide_eq_true_eq] at h1
        exact h1

private theorem grid65Rem_ge_base :
    ∀ j < 65, 10000000 ≤ grid65Rem j := by
  have h0 : grid65Rem 0 = 10000000 := rfl
  intro j hj
  induction j with
  | zero => rw [h0]; exact Nat.le_refl _
  | succ j ih =>
    have hmono := checkGrid65Mono_sound 64 checkGrid65Mono_ok.1 j (by omega)
    exact Nat.le_trans (ih (by omega)) hmono

theorem cap65_zero : cap65 0 = 10000000 := rfl

theorem cap65_pos (t : Nat) : 10000000 ≤ cap65 t := by
  unfold cap65
  have hrem := grid65Rem_ge_base (t % 65) (Nat.mod_lt t (by decide))
  have hpow : 1 ≤ 2 ^ (t / 65) := Nat.one_le_pow _ _ (by decide)
  have hmul : 1 * 10000000 ≤ 2 ^ (t / 65) * grid65Rem (t % 65) :=
    Nat.mul_le_mul hpow hrem
  simpa using hmul

theorem cap65_add_65 (t : Nat) : cap65 (t + 65) = 2 * cap65 t := by
  unfold cap65
  have hdiv : (t + 65) / 65 = t / 65 + 1 := by omega
  have hmod : (t + 65) % 65 = t % 65 := by omega
  rw [hdiv, hmod, Nat.pow_succ', Nat.mul_assoc]

theorem cap65_mul_65 (k : Nat) : cap65 (65 * k) = 10000000 * 2 ^ k := by
  induction k with
  | zero => exact cap65_zero
  | succ k ih =>
    have heq : 65 * (k + 1) = 65 * k + 65 := by omega
    rw [heq, cap65_add_65, ih, Nat.pow_succ']
    omega

theorem cap65_mono (t : Nat) : cap65 t ≤ cap65 (t + 1) := by
  unfold cap65
  by_cases hj : t % 65 < 64
  · have hdiv : (t + 1) / 65 = t / 65 := by omega
    have hmod : (t + 1) % 65 = t % 65 + 1 := by omega
    rw [hdiv, hmod]
    have hrem := checkGrid65Mono_sound 64 checkGrid65Mono_ok.1 (t % 65) hj
    exact Nat.mul_le_mul_left (2 ^ (t / 65)) hrem
  · have hmod65 : t % 65 < 65 := Nat.mod_lt t (by decide)
    have hj64 : t % 65 = 64 := by omega
    have hdiv : (t + 1) / 65 = t / 65 + 1 := by omega
    have hmod : (t + 1) % 65 = 0 := by omega
    rw [hj64, hdiv, hmod, Nat.pow_succ']
    have hwrap : grid65Rem 64 ≤ 2 * grid65Rem 0 := of_decide_eq_true checkGrid65Mono_ok.2
    calc
      2 ^ (t / 65) * grid65Rem 64
          ≤ 2 ^ (t / 65) * (2 * grid65Rem 0) := Nat.mul_le_mul_left (2 ^ (t / 65)) hwrap
      _ = 2 * 2 ^ (t / 65) * grid65Rem 0 := by ac_rfl

theorem cap65_shift38 (t : Nat) : 2 * cap65 (t + 38) ≤ 3 * cap65 t := by
  unfold cap65
  have hspec := checkGrid65Shift_sound 65 checkGrid65Shift_ok (t % 65) (Nat.mod_lt t (by decide))
  by_cases hj : t % 65 < 27
  · have hdiv : (t + 38) / 65 = t / 65 := by omega
    have hmod : (t + 38) % 65 = t % 65 + 38 := by omega
    rw [hdiv, hmod]
    have hbase := hspec.1 hj
    calc
      2 * (2 ^ (t / 65) * grid65Rem (t % 65 + 38))
          = 2 ^ (t / 65) * (2 * grid65Rem (t % 65 + 38)) := by ac_rfl
      _ ≤ 2 ^ (t / 65) * (3 * grid65Rem (t % 65)) := Nat.mul_le_mul_left _ hbase
      _ = 3 * (2 ^ (t / 65) * grid65Rem (t % 65)) := by ac_rfl
  · have hmod65 : t % 65 < 65 := Nat.mod_lt t (by decide)
    have hj27 : 27 ≤ t % 65 := by omega
    have hdiv : (t + 38) / 65 = t / 65 + 1 := by omega
    have hmod : (t + 38) % 65 = t % 65 - 27 := by omega
    rw [hdiv, hmod, Nat.pow_succ']
    have hbase := hspec.2 hj27
    have h4 : (4 : Nat) = 2 * 2 := rfl
    calc
      2 * (2 * 2 ^ (t / 65) * grid65Rem (t % 65 - 27))
          = 2 ^ (t / 65) * (2 * 2 * grid65Rem (t % 65 - 27)) := by ac_rfl
      _ = 2 ^ (t / 65) * (4 * grid65Rem (t % 65 - 27)) := by rw [h4]
      _ ≤ 2 ^ (t / 65) * (3 * grid65Rem (t % 65)) := Nat.mul_le_mul_left _ hbase
      _ = 3 * (2 ^ (t / 65) * grid65Rem (t % 65)) := by ac_rfl

/-! ### Part 2: Bounded Shortcut Preimage Tree & Acyclicity (`piStar u X`) -/

/-- `n ∈ [1, X]` reaches `u` in `j` compressed shortcut steps staying `≤ X` at every intermediate step. -/
def ReachesBelow (X u n : Nat) : Prop :=
  1 ≤ n ∧ n ≤ X ∧ ∃ j, iterShortcut j n = u ∧ ∀ i ≤ j, iterShortcut i n ≤ X

/-- Number of integers `n ∈ [1, X]` whose bounded shortcut orbit reaches `u`. -/
noncomputable def piStar (u X : Nat) : Nat :=
  countSetBelow (ReachesBelow X u) (X + 1)

/-- Invariant for vertices `u ≥ 5` inside the inverse-Collatz tree rooted above `{1, 2, 4}`. -/
def InBackTree (u : Nat) : Prop :=
  5 ≤ u ∧ u % 3 ≠ 0 ∧ CollatzReachesOne u

private theorem iterShortcut_embeds_pos :
    ∀ m n, 1 ≤ m → ∃ k, 1 ≤ k ∧ iterCollatz k n = iterShortcut m n
  | 0, _, hm => absurd hm (Nat.not_lt_zero _)
  | 1, n, _ => by
    rcases Nat.mod_two_eq_zero_or_one n with hpar | hpar
    · refine ⟨1, Nat.le_refl 1, ?_⟩
      simp [iterCollatz, collatzStep, iterShortcut, shortcutStep, hpar]
    · refine ⟨2, by decide, ?_⟩
      have hne : n % 2 ≠ 0 := by omega
      have h1 : collatzStep n = 3 * n + 1 := by unfold collatzStep; split <;> omega
      have h2 : collatzStep (3 * n + 1) = (3 * n + 1) / 2 := by unfold collatzStep; split <;> omega
      simp [iterCollatz, h1, h2, iterShortcut, shortcutStep, hne]
  | m + 2, n, _ => by
    obtain ⟨k1, hk1, hrec1⟩ := iterShortcut_embeds_pos 1 n (Nat.le_refl 1)
    obtain ⟨k2, hk2, hrec2⟩ := iterShortcut_embeds_pos (m + 1) (shortcutStep n) (by omega)
    refine ⟨k1 + k2, by omega, ?_⟩
    rw [iterCollatz_add, hrec1]
    have h1 : iterShortcut 1 n = shortcutStep n := rfl
    rw [h1, hrec2]
    rfl

private theorem shortcutStep_reachesOne (w : Nat)
    (hreach : CollatzReachesOne (shortcutStep w)) : CollatzReachesOne w := by
  obtain ⟨k, hk⟩ := hreach
  obtain ⟨k0, _, hk0⟩ := iterShortcut_embeds_pos 1 w (Nat.le_refl 1)
  have h1 : iterShortcut 1 w = shortcutStep w := rfl
  rw [h1] at hk0
  refine ⟨k0 + k, ?_⟩
  rw [iterCollatz_add, hk0]
  exact hk

theorem inBackTree_acyclic {u : Nat} (hu : InBackTree u) :
    ∀ j, 1 ≤ j → iterShortcut j u ≠ u := by
  intro j hj hcyc
  obtain ⟨k, hk1, hk_eq⟩ := iterShortcut_embeds_pos j u hj
  rw [hcyc] at hk_eq
  have htriv := periodic_reaches_one_in_trivial_cycle u k hk1 hk_eq hu.2.2
  have h5 := hu.1
  omega

private theorem reachesBelow_self {X u : Nat} (hu1 : 1 ≤ u) (huX : u ≤ X) :
    ReachesBelow X u u :=
  ⟨hu1, huX, 0, rfl, fun i hi => by
    have hi0 : i = 0 := by omega
    subst hi0; exact huX⟩

private theorem reachesBelow_step {X u w n : Nat} (huX : u ≤ X)
    (hstep : shortcutStep w = u) (hn : ReachesBelow X w n) : ReachesBelow X u n := by
  obtain ⟨hn1, hnX, j, hj, hbd⟩ := hn
  refine ⟨hn1, hnX, j + 1, ?_, ?_⟩
  · rw [iterShortcut_add, hj]
    exact hstep
  · intro i hi
    rcases Nat.lt_or_eq_of_le hi with hilt | rfl
    · exact hbd i (by omega)
    · rw [iterShortcut_add, hj]
      show shortcutStep w ≤ X
      rw [hstep]
      exact huX

private theorem not_reachesBelow_pred_self {X u w : Nat} (hu : InBackTree u)
    (hstep : shortcutStep w = u) : ¬ ReachesBelow X w u := by
  intro h
  obtain ⟨_, _, j, hj, _⟩ := h
  have hcyc : iterShortcut (j + 1) u = u := by
    rw [iterShortcut_add, hj]
    exact hstep
  exact inBackTree_acyclic hu (j + 1) (by omega) hcyc

private theorem shortcutStep_two_mul (u : Nat) : shortcutStep (2 * u) = u := by
  unfold shortcutStep
  have hev : (2 * u) % 2 = 0 := by omega
  simp only [hev, ↓reduceIte]
  omega

private theorem inBackTree_two_mul {u : Nat} (hu : InBackTree u) : InBackTree (2 * u) := by
  refine ⟨by have := hu.1; omega, by have := hu.2.1; omega, ?_⟩
  exact shortcutStep_reachesOne (2 * u) (by rw [shortcutStep_two_mul]; exact hu.2.2)

private theorem odd_pred_props {u : Nat} (h5 : 5 ≤ u) (hmod : u % 9 = 2 ∨ u % 9 = 8) :
    8 ≤ u ∧
    5 ≤ (2 * u - 1) / 3 ∧
    (2 * u - 1) / 3 < u ∧
    ((2 * u - 1) / 3) % 2 = 1 ∧
    ((2 * u - 1) / 3) % 3 ≠ 0 ∧
    shortcutStep ((2 * u - 1) / 3) = u := by
  have h8 : 8 ≤ u := by omega
  have hw5 : 5 ≤ (2 * u - 1) / 3 := by omega
  have hwlt : (2 * u - 1) / 3 < u := by omega
  have hwodd : ((2 * u - 1) / 3) % 2 = 1 := by omega
  have hw3 : ((2 * u - 1) / 3) % 3 ≠ 0 := by omega
  have hstep : shortcutStep ((2 * u - 1) / 3) = u := by
    unfold shortcutStep
    have hne : ((2 * u - 1) / 3) % 2 ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    omega
  exact ⟨h8, hw5, hwlt, hwodd, hw3, hstep⟩

private theorem inBackTree_odd_pred {u : Nat} (hu : InBackTree u)
    (hmod : u % 9 = 2 ∨ u % 9 = 8) : InBackTree ((2 * u - 1) / 3) := by
  obtain ⟨_, hw5, _, _, hw3, hstep⟩ := odd_pred_props hu.1 hmod
  exact ⟨hw5, hw3, shortcutStep_reachesOne _ (by rw [hstep]; exact hu.2.2)⟩

private theorem reachesBelow_children_disjoint {X u n : Nat} (hu : InBackTree u)
    (hmod : u % 9 = 2 ∨ u % 9 = 8) :
    ¬ (ReachesBelow X (2 * u) n ∧ ReachesBelow X ((2 * u - 1) / 3) n) := by
  rintro ⟨⟨_, _, j0, hj0, _⟩, ⟨_, _, j1, hj1, _⟩⟩
  obtain ⟨_, _, _, hwodd, _, hstep1⟩ := odd_pred_props hu.1 hmod
  have hstep0 := shortcutStep_two_mul u
  by_cases heq : j0 = j1
  · subst heq
    rw [hj0] at hj1
    omega
  · rcases Nat.lt_or_gt_of_ne heq with hlt | hgt
    · have hsplit : j1 = (j0 + 1) + (j1 - (j0 + 1)) := by omega
      rw [hsplit, iterShortcut_add] at hj1
      have hmid : iterShortcut (j0 + 1) n = u := by
        rw [iterShortcut_add, hj0]
        exact hstep0
      rw [hmid] at hj1
      have hcyc : iterShortcut ((j1 - (j0 + 1)) + 1) u = u := by
        rw [iterShortcut_add, hj1]
        exact hstep1
      exact inBackTree_acyclic hu _ (by omega) hcyc
    · have hsplit : j0 = (j1 + 1) + (j0 - (j1 + 1)) := by omega
      rw [hsplit, iterShortcut_add] at hj0
      have hmid : iterShortcut (j1 + 1) n = u := by
        rw [iterShortcut_add, hj1]
        exact hstep1
      rw [hmid] at hj0
      have hcyc : iterShortcut ((j0 - (j1 + 1)) + 1) u = u := by
        rw [iterShortcut_add, hj0]
        exact hstep0
      exact inBackTree_acyclic hu _ (by omega) hcyc

theorem piStar_ge_one_add_even {X u : Nat} (hu : InBackTree u) (h2u : 2 * u ≤ X) :
    1 + piStar (2 * u) X ≤ piStar u X := by
  have huX : u ≤ X := by omega
  exact countSetBelow_point_add_one (ReachesBelow X (2 * u)) (ReachesBelow X u) (X + 1) u
    (by omega) (reachesBelow_self (by have := hu.1; omega) huX)
    (not_reachesBelow_pred_self hu (shortcutStep_two_mul u))
    (fun _ _ hn => reachesBelow_step huX (shortcutStep_two_mul u) hn)

theorem piStar_ge_one_add_both {X u : Nat} (hu : InBackTree u) (h2u : 2 * u ≤ X)
    (hmod : u % 9 = 2 ∨ u % 9 = 8) :
    1 + piStar (2 * u) X + piStar ((2 * u - 1) / 3) X ≤ piStar u X := by
  have huX : u ≤ X := by omega
  obtain ⟨_, _, _, _, _, hstep1⟩ := odd_pred_props hu.1 hmod
  exact countSetBelow_point_add_two (ReachesBelow X (2 * u)) (ReachesBelow X ((2 * u - 1) / 3))
    (ReachesBelow X u) (X + 1) u (by omega)
    (reachesBelow_self (by have := hu.1; omega) huX)
    (not_reachesBelow_pred_self hu (shortcutStep_two_mul u))
    (not_reachesBelow_pred_self hu hstep1)
    (fun _ _ hn => reachesBelow_step huX (shortcutStep_two_mul u) hn)
    (fun _ _ hn => reachesBelow_step huX hstep1 hn)
    (fun _ _ => reachesBelow_children_disjoint hu hmod)

theorem piStar_five_inBackTree : InBackTree 5 := by
  refine ⟨Nat.le_refl 5, by decide, ⟨5, ?_⟩⟩
  decide

theorem piStar_five_le_reachesOneCount (X : Nat) :
    piStar 5 X ≤ reachesOneCount X := by
  refine countSetBelow_mono_pred _ _ (X + 1) ?_
  intro n _ hn
  obtain ⟨hn1, _, j, hj, _⟩ := hn
  refine ⟨hn1, ?_⟩
  obtain ⟨k, hk⟩ := iterShortcut_embeds j n
  obtain ⟨m, hm⟩ := piStar_five_inBackTree.2.2
  refine ⟨k + m, ?_⟩
  rw [iterCollatz_add, hk, hj]
  exact hm

/-! ### Part 3: Certificate Weight Soundness & Exact Integer Step Multipliers -/

/-- All `354,294` unit classes modulo `3^12 = 531,441` satisfy the `Grid65` (`μ = 332/329`) certificate. -/
theorem krasikov_cert_all_valid :
    ∀ i < 354294, checkSingleState certSubT0 certSubT1 certSubT2 i = true := by
  intro i hi
  let b := i / 54
  let j := i % 54
  have hj : j < 54 := Nat.mod_lt i (by decide)
  have heq : i = 54 * b + j := by omega
  rw [heq]
  have hblk_fast : checkOneBlkFast certSubT0 certSubT1 certSubT2 b = true := by
    by_cases h1 : b < 2187
    · simpa using checkPow3_sound certSubT0 certSubT1 certSubT2 7 0 cert_blocks_0_2187 b h1
    · by_cases h2 : b < 4374
      · have hk : b - 2187 < 3 ^ 7 := by omega
        have heqb : 2187 + (b - 2187) = b := by omega
        have hc := checkPow3_sound certSubT0 certSubT1 certSubT2 7 2187 cert_blocks_2187_4374 (b - 2187) hk
        rwa [heqb] at hc
      · have hk : b - 4374 < 3 ^ 7 := by omega
        have heqb : 4374 + (b - 4374) = b := by omega
        have hc := checkPow3_sound certSubT0 certSubT1 certSubT2 7 4374 cert_blocks_4374_6561 (b - 4374) hk
        rwa [heqb] at hc
  exact checkOneBlkFast_sound certSubT0 certSubT1 certSubT2 b (by omega) hblk_fast j hj

/-- Certificate weight attached to integer `u` via `u % 3^12` (`3 ∤ u`). -/
def certW (u : Nat) : Nat :=
  getW3 certSubT0 certSubT1 certSubT2 (resToUnit (u % 531441))

private theorem resToUnit_lt_of_lt (m : Nat) (hm : m < 531441) :
    resToUnit m < 354294 := by
  unfold resToUnit
  split <;> omega

private theorem unitToRes_resToUnit (m : Nat) (h3 : m % 3 ≠ 0) :
    unitToRes (resToUnit m) = m := by
  unfold unitToRes resToUnit
  split <;> split <;> omega

private theorem resToUnit_add_177147_mul (c x : Nat) :
    resToUnit (177147 * c + x) = 118098 * c + resToUnit x := by
  unfold resToUnit
  have hmod3 : (177147 * c + x) % 3 = x % 3 := by omega
  have hdiv3 : (177147 * c + x) / 3 = 59049 * c + x / 3 := by omega
  rw [hmod3, hdiv3]
  split <;> omega

private theorem certW_spec {u : Nat} (h3 : u % 3 ≠ 0) :
    1 ≤ certW u ∧
    certW u ≤ 65000 ∧
    (¬ (u % 9 = 2 ∨ u % 9 = 8) → 1000000 * certW u ≤ 554316 * certW (2 * u)) ∧
    ((u % 9 = 2 ∨ u % 9 = 8) →
      1000000 * certW u ≤ 554316 * certW (2 * u) + 1411897 * certW ((2 * u - 1) / 3)) := by
  let r := u % 531441
  let i := resToUnit r
  have hr3 : r % 3 ≠ 0 := by
    have : r % 3 = u % 3 := by omega
    rw [this]; exact h3
  have hr_lt : r < 531441 := Nat.mod_lt u (by decide)
  have hi_lt : i < 354294 := resToUnit_lt_of_lt r hr_lt
  have hui : unitToRes i = r := unitToRes_resToUnit r hr3
  have hchk := krasikov_cert_all_valid i hi_lt
  unfold checkSingleState at hchk
  have hdbl_eq : dblIdx i = resToUnit ((2 * u) % 531441) := by
    unfold dblIdx
    rw [hui]
    have hmod : (2 * r) % 531441 = (2 * u) % 531441 := by omega
    rw [hmod]
  have hcm_eq : getW3 certSubT0 certSubT1 certSubT2 i = certW u := rfl
  have hc2_eq : getW3 certSubT0 certSubT1 certSubT2 (dblIdx i) = certW (2 * u) := by
    unfold certW; rw [hdbl_eq]
  have hhas_eq : hasOddPred i = decide (u % 9 = 2 ∨ u % 9 = 8) := by
    unfold hasOddPred
    rw [hui]
    have h9 : r % 9 = u % 9 := by omega
    rw [h9]
    have hmod9 : u % 9 < 9 := Nat.mod_lt u (by decide)
    rcases (by omega : u % 9 = 0 ∨ u % 9 = 1 ∨ u % 9 = 2 ∨ u % 9 = 3 ∨ u % 9 = 4 ∨
        u % 9 = 5 ∨ u % 9 = 6 ∨ u % 9 = 7 ∨ u % 9 = 8) with
      h | h | h | h | h | h | h | h | h <;> simp [h]
  by_cases hodd : u % 9 = 2 ∨ u % 9 = 8
  · have htrue : hasOddPred i = true := by rw [hhas_eq, decide_eq_true hodd]
    simp only [htrue, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨h1, h65⟩, hineq⟩ := hchk
    change 1 ≤ certW u at h1
    change certW u ≤ 65000 at h65
    change 1000000 * certW u ≤
        554316 * getW3 certSubT0 certSubT1 certSubT2 (dblIdx i) +
          1411897 * min (getW3 certSubT0 certSubT1 certSubT2 (oddIdx0 i))
            (min (getW3 certSubT0 certSubT1 certSubT2 (oddIdx0 i + 118098))
              (getW3 certSubT0 certSubT1 certSubT2 (oddIdx0 i + 236196))) at hineq
    rw [hc2_eq] at hineq
    refine ⟨h1, h65, fun hno => absurd hodd hno, fun _ => ?_⟩
    let u1 := (2 * u - 1) / 3
    let q := u / 531441
    have hr2 : 2 ≤ r := by omega
    have hu_eq : u = 531441 * q + r := (Nat.div_add_mod u 531441).symm
    have hu1_eq : u1 = 354294 * q + (2 * r - 1) / 3 := by
      dsimp [u1]; omega
    have hu1_mod177 : u1 % 177147 = ((2 * r - 1) / 3) % 177147 := by
      rw [hu1_eq]; omega
    let m1 := u1 % 531441
    let c := m1 / 177147
    have hm1_decomp : m1 = 177147 * c + ((2 * r - 1) / 3) % 177147 := by
      have hm1_mod177 : m1 % 177147 = u1 % 177147 := by dsimp [m1]; omega
      rw [← hu1_mod177, ← hm1_mod177]
      exact (Nat.div_add_mod m1 177147).symm
    have hc3 : c = 0 ∨ c = 1 ∨ c = 2 := by
      have hm1_lt : m1 < 531441 := Nat.mod_lt u1 (by decide)
      omega
    have hodd0_eq : oddIdx0 i = resToUnit (((2 * r - 1) / 3) % 177147) := by
      unfold oddIdx0; rw [hui]
    have hfib :
        resToUnit m1 = oddIdx0 i ∨
        resToUnit m1 = oddIdx0 i + 118098 ∨
        resToUnit m1 = oddIdx0 i + 236196 := by
      rw [hm1_decomp, resToUnit_add_177147_mul, ← hodd0_eq]
      rcases hc3 with hc0 | hc1 | hc2
      · exact Or.inl (by rw [hc0]; omega)
      · exact Or.inr (Or.inl (by rw [hc1]; omega))
      · exact Or.inr (Or.inr (by rw [hc2]; omega))
    have hcmin :
        min (getW3 certSubT0 certSubT1 certSubT2 (oddIdx0 i))
          (min (getW3 certSubT0 certSubT1 certSubT2 (oddIdx0 i + 118098))
            (getW3 certSubT0 certSubT1 certSubT2 (oddIdx0 i + 236196))) ≤ certW u1 := by
      unfold certW
      change _ ≤ getW3 certSubT0 certSubT1 certSubT2 (resToUnit m1)
      rcases hfib with h | h | h <;> rw [h] <;> omega
    exact Nat.le_trans hineq (Nat.add_le_add_left (Nat.mul_le_mul_left 1411897 hcmin) _)
  · have hfalse : hasOddPred i = false := by rw [hhas_eq, decide_eq_false hodd]
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨h1, h65⟩, hineq⟩ := hchk
    change 1 ≤ certW u at h1
    change certW u ≤ 65000 at h65
    change 1000000 * certW u ≤ 554316 * getW3 certSubT0 certSubT1 certSubT2 (dblIdx i) at hineq
    rw [hc2_eq] at hineq
    exact ⟨h1, h65, fun _ => hineq, fun hyes => absurd hyes hodd⟩

set_option exponentiation.threshold 2048 in
private theorem mult_65_le : 554316 * 332 ^ 65 ≤ 1000000 * 329 ^ 65 := by
  decide

set_option exponentiation.threshold 2048 in
private theorem mult_38_le : 1411897 * 329 ^ 38 ≤ 1000000 * 332 ^ 38 := by
  decide

set_option exponentiation.threshold 2048 in
private theorem exp_17_20_lt : 2 ^ 17 * 329 ^ 1300 ≤ 332 ^ 1300 := by
  decide

/-! ### Part 4: Strong-Induction Root Theorem & `X^(17/20)` Power Law -/

/-- Base multiplier constant `65000 * 332 ^ 64` for the Krasikov–Lagarias `Grid65` induction. -/
def krasikovBaseConst : Nat :=
  65000 * 332 ^ 64

/-- Master Krasikov–Lagarias difference-inequality strong-induction theorem on `piStar u X`. -/
theorem krasikov_root_induction (X : Nat) :
    ∀ s u t : Nat,
      piStar u X = s → InBackTree u → u ≤ X → u * cap65 t ≤ 10000000 * X →
      certW u * 332 ^ t ≤ krasikovBaseConst * 329 ^ t * piStar u X := by
  intro s
  refine Nat.strongRecOn (motive := fun s =>
    ∀ u t : Nat,
      piStar u X = s → InBackTree u → u ≤ X → u * cap65 t ≤ 10000000 * X →
      certW u * 332 ^ t ≤ krasikovBaseConst * 329 ^ t * piStar u X) s ?_
  intro s ih u t hs hu huX hcap
  obtain ⟨_, hw65, hno, hyes⟩ := certW_spec hu.2.1
  by_cases ht : t < 65
  · have hpi1 : 1 ≤ piStar u X := by
      have hself := reachesBelow_self (by have := hu.1; omega) huX
      have hsub := countSetBelow_point_add_one (fun _ => False) (ReachesBelow X u) (X + 1) u
        (by omega) hself (fun h => h) (fun _ _ hf => False.elim hf)
      dsimp [piStar]
      omega
    have hpow332 : 332 ^ t ≤ 332 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
    have hpow329 : 1 ≤ 329 ^ t := Nat.one_le_pow _ _ (by decide)
    calc
      certW u * 332 ^ t ≤ 65000 * 332 ^ 64 := Nat.mul_le_mul hw65 hpow332
      _ = krasikovBaseConst * 1 * 1 := by simp [krasikovBaseConst]
      _ ≤ krasikovBaseConst * 329 ^ t * piStar u X :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hpow329) hpi1
  · have ht65 : 65 ≤ t := by omega
    have hteq : t = (t - 65) + 65 := by omega
    have hcap2 : (2 * u) * cap65 (t - 65) ≤ 10000000 * X := by
      calc
        (2 * u) * cap65 (t - 65) = u * (2 * cap65 (t - 65)) := by ac_rfl
        _ = u * cap65 t := by rw [← cap65_add_65, ← hteq]
        _ ≤ 10000000 * X := hcap
    have h2u_le : 2 * u ≤ X := by
      have hpos := cap65_pos (t - 65)
      have hmul : (2 * u) * 10000000 ≤ (2 * u) * cap65 (t - 65) :=
        Nat.mul_le_mul_left _ hpos
      have htot := Nat.le_trans hmul hcap2
      omega
    have hpi_even := piStar_ge_one_add_even hu h2u_le
    have hs_even : piStar (2 * u) X < s := by rw [← hs]; omega
    have ih_even := ih (piStar (2 * u) X) hs_even (2 * u) (t - 65) rfl
      (inBackTree_two_mul hu) h2u_le hcap2
    have h332_split : 332 ^ t = 332 ^ (t - 65) * 332 ^ 65 := by
      rw [← Nat.pow_add, ← hteq]
    have h329_split : 329 ^ t = 329 ^ (t - 65) * 329 ^ 65 := by
      rw [← Nat.pow_add, ← hteq]
    have hterm_even :
        554316 * certW (2 * u) * 332 ^ t ≤
          1000000 * (krasikovBaseConst * 329 ^ t * piStar (2 * u) X) := by
      calc
        554316 * certW (2 * u) * 332 ^ t
            = (554316 * 332 ^ 65) * (certW (2 * u) * 332 ^ (t - 65)) := by
              rw [h332_split]; ac_rfl
        _ ≤ (1000000 * 329 ^ 65) * (krasikovBaseConst * 329 ^ (t - 65) * piStar (2 * u) X) :=
            Nat.mul_le_mul mult_65_le ih_even
        _ = 1000000 * (krasikovBaseConst * 329 ^ t * piStar (2 * u) X) := by
            rw [h329_split]; ac_rfl
    by_cases hodd : u % 9 = 2 ∨ u % 9 = 8
    · let u1 := (2 * u - 1) / 3
      obtain ⟨_, hw5, hwlt, _, _, _⟩ := odd_pred_props hu.1 hodd
      have hwX : u1 ≤ X := by omega
      have hcap_odd : u1 * cap65 (t + 38) ≤ 10000000 * X := by
        have h3u1 : 3 * u1 ≤ 2 * u := by dsimp [u1]; omega
        have h3 : 3 * (u1 * cap65 (t + 38)) ≤ 3 * (10000000 * X) := calc
          3 * (u1 * cap65 (t + 38)) = (3 * u1) * cap65 (t + 38) := by ac_rfl
          _ ≤ (2 * u) * cap65 (t + 38) := Nat.mul_le_mul_right _ h3u1
          _ = u * (2 * cap65 (t + 38)) := by ac_rfl
          _ ≤ u * (3 * cap65 t) := Nat.mul_le_mul_left _ (cap65_shift38 t)
          _ = 3 * (u * cap65 t) := by ac_rfl
          _ ≤ 3 * (10000000 * X) := Nat.mul_le_mul_left _ hcap
        exact Nat.le_of_mul_le_mul_left h3 (by decide)
      have hpi_both := piStar_ge_one_add_both hu h2u_le hodd
      have hs_odd : piStar u1 X < s := by
        change piStar ((2 * u - 1) / 3) X < s
        rw [← hs]
        omega
      have ih_odd := ih (piStar u1 X) hs_odd u1 (t + 38) rfl
        (inBackTree_odd_pred hu hodd) hwX hcap_odd
      have h332_add : 332 ^ (t + 38) = 332 ^ t * 332 ^ 38 := Nat.pow_add 332 t 38
      have h329_add : 329 ^ (t + 38) = 329 ^ t * 329 ^ 38 := Nat.pow_add 329 t 38
      have hterm_odd_scaled :
          332 ^ 38 * (1411897 * certW u1 * 332 ^ t) ≤
            332 ^ 38 * (1000000 * (krasikovBaseConst * 329 ^ t * piStar u1 X)) := by
        calc
          332 ^ 38 * (1411897 * certW u1 * 332 ^ t)
              = 1411897 * (certW u1 * 332 ^ (t + 38)) := by rw [h332_add]; ac_rfl
          _ ≤ 1411897 * (krasikovBaseConst * 329 ^ (t + 38) * piStar u1 X) :=
              Nat.mul_le_mul_left _ ih_odd
          _ = (1411897 * 329 ^ 38) * (krasikovBaseConst * 329 ^ t * piStar u1 X) := by
              rw [h329_add]; ac_rfl
          _ ≤ (1000000 * 332 ^ 38) * (krasikovBaseConst * 329 ^ t * piStar u1 X) :=
              Nat.mul_le_mul_right _ mult_38_le
          _ = 332 ^ 38 * (1000000 * (krasikovBaseConst * 329 ^ t * piStar u1 X)) := by ac_rfl
      have hterm_odd :
          1411897 * certW u1 * 332 ^ t ≤
            1000000 * (krasikovBaseConst * 329 ^ t * piStar u1 X) :=
        Nat.le_of_mul_le_mul_left hterm_odd_scaled (Nat.pow_pos (by decide))
      have hw_yes := hyes hodd
      have hpi_sum : piStar (2 * u) X + piStar u1 X ≤ piStar u X := by
        change piStar (2 * u) X + piStar ((2 * u - 1) / 3) X ≤ piStar u X
        omega
      have htot :
          1000000 * (certW u * 332 ^ t) ≤
            1000000 * (krasikovBaseConst * 329 ^ t * piStar u X) := by
        calc
          1000000 * (certW u * 332 ^ t)
              = (1000000 * certW u) * 332 ^ t := by ac_rfl
          _ ≤ (554316 * certW (2 * u) + 1411897 * certW u1) * 332 ^ t :=
              Nat.mul_le_mul_right _ hw_yes
          _ = 554316 * certW (2 * u) * 332 ^ t + 1411897 * certW u1 * 332 ^ t := by
              rw [Nat.add_mul]
          _ ≤ 1000000 * (krasikovBaseConst * 329 ^ t * piStar (2 * u) X) +
                1000000 * (krasikovBaseConst * 329 ^ t * piStar u1 X) :=
              Nat.add_le_add hterm_even hterm_odd
          _ = 1000000 * (krasikovBaseConst * 329 ^ t * (piStar (2 * u) X + piStar u1 X)) := by
              rw [← Nat.mul_add, ← Nat.mul_add]
          _ ≤ 1000000 * (krasikovBaseConst * 329 ^ t * piStar u X) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpi_sum)
      exact Nat.le_of_mul_le_mul_left htot (by decide)
    · have hw_no := hno hodd
      have htot :
          1000000 * (certW u * 332 ^ t) ≤
            1000000 * (krasikovBaseConst * 329 ^ t * piStar u X) := by
        calc
          1000000 * (certW u * 332 ^ t)
              = (1000000 * certW u) * 332 ^ t := by ac_rfl
          _ ≤ (554316 * certW (2 * u)) * 332 ^ t := Nat.mul_le_mul_right _ hw_no
          _ = 554316 * certW (2 * u) * 332 ^ t := by ac_rfl
          _ ≤ 1000000 * (krasikovBaseConst * 329 ^ t * piStar (2 * u) X) := hterm_even
          _ ≤ 1000000 * (krasikovBaseConst * 329 ^ t * piStar u X) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      exact Nat.le_of_mul_le_mul_left htot (by decide)

/-- Integer `⌊log₂ Y⌋` via structural recursion (`Y / 2`). -/
def base2Log : Nat → Nat
  | 0 => 0
  | n + 1 => if n + 1 < 2 then 0 else base2Log ((n + 1) / 2) + 1
termination_by n => n

theorem base2Log_bounds (Y : Nat) (hY : 1 ≤ Y) :
    2 ^ base2Log Y ≤ Y ∧ Y < 2 * 2 ^ base2Log Y := by
  refine Nat.strongRecOn
    (motive := fun n => 1 ≤ n → 2 ^ base2Log n ≤ n ∧ n < 2 * 2 ^ base2Log n) Y ?_ hY
  intro n ih hn1
  cases n with
  | zero => omega
  | succ m =>
    rw [base2Log]
    split
    · rename_i hlt
      simp only [Nat.pow_zero, Nat.mul_one]
      exact ⟨hn1, hlt⟩
    · have hdiv_pos : 1 ≤ (m + 1) / 2 := by omega
      have hdiv_lt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (by omega) (by decide)
      obtain ⟨hlo, hhi⟩ := ih ((m + 1) / 2) hdiv_lt hdiv_pos
      rw [Nat.pow_succ']
      omega

/-- Explicit positive constant `10 ^ 17 * (65000 * 332 ^ 64) ^ 20` for `X ^ 17 ≤ krasikovConst * (reachesOneCount X) ^ 20`. -/
def krasikovConst : Nat :=
  10 ^ 17 * krasikovBaseConst ^ 20

theorem krasikovConst_pos : 0 < krasikovConst := by
  unfold krasikovConst krasikovBaseConst
  exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))))

theorem krasikovBaseConst_ge_four : 4 ≤ krasikovBaseConst := by
  unfold krasikovBaseConst
  have h1 : 1 ≤ 332 ^ 64 := Nat.one_le_pow _ _ (by decide)
  exact Nat.le_trans (by decide : 4 ≤ 65000 * 1) (Nat.mul_le_mul_left 65000 h1)

set_option exponentiation.threshold 2048 in
/-- **Krasikov–Lagarias Power-Law Theorem (`krasikov-lagarias2003`, Pure Kernel Core Lean):**
    for every `X : Nat`, `X ^ 17 ≤ krasikovConst * (reachesOneCount X) ^ 20`
    (equivalently `reachesOneCount X ≥ c · X^(0.85)`, strictly exceeding the classical `0.84` threshold). -/
theorem krasikov_lagarias_power_law_17_20 (X : Nat) :
    X ^ 17 ≤ krasikovConst * (reachesOneCount X) ^ 20 := by
  by_cases hX0 : X = 0
  · subst hX0
    simp
  · by_cases hX5 : X < 5
    · have hX4 : X ≤ 4 := by omega
      have h1 : 1 ≤ reachesOneCount X := one_le_reachesOneCount (by omega)
      have hpow20 : 1 ≤ (reachesOneCount X) ^ 20 := Nat.one_le_pow _ _ h1
      have hbase_ge_X : X ≤ krasikovBaseConst := Nat.le_trans hX4 krasikovBaseConst_ge_four
      have hpow17 : X ^ 17 ≤ krasikovBaseConst ^ 17 := Nat.pow_le_pow_left hbase_ge_X 17
      have hpow20_ge : krasikovBaseConst ^ 17 ≤ krasikovBaseConst ^ 20 := by
        have h1b : 1 ≤ krasikovBaseConst := Nat.le_trans (by decide) krasikovBaseConst_ge_four
        have h3 : 1 ≤ krasikovBaseConst ^ 3 := Nat.one_le_pow _ _ h1b
        have hsplit : krasikovBaseConst ^ 20 = krasikovBaseConst ^ 17 * krasikovBaseConst ^ 3 :=
          Nat.pow_add _ 17 3
        rw [hsplit]
        simpa using Nat.mul_le_mul_left (krasikovBaseConst ^ 17) h3
      have h10 : 1 ≤ 10 ^ 17 := Nat.one_le_pow _ _ (by decide)
      calc
        X ^ 17 ≤ krasikovBaseConst ^ 17 := hpow17
        _ ≤ krasikovBaseConst ^ 20 := hpow20_ge
        _ = 1 * krasikovBaseConst ^ 20 * 1 := by simp
        _ ≤ 10 ^ 17 * krasikovBaseConst ^ 20 * (reachesOneCount X) ^ 20 :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ h10) hpow20
        _ = krasikovConst * (reachesOneCount X) ^ 20 := rfl
    · have h5X : 5 ≤ X := by omega
      let k := base2Log (X / 5)
      have hY1 : 1 ≤ X / 5 := by omega
      obtain ⟨hY_lo, hY_hi⟩ := base2Log_bounds (X / 5) hY1
      change 2 ^ k ≤ X / 5 at hY_lo
      change X / 5 < 2 * 2 ^ k at hY_hi
      have h5k_le : 5 * 2 ^ k ≤ X := by omega
      have hX_le_10k : X ≤ 10 * 2 ^ k := by omega
      have hcap5 : 5 * cap65 (65 * k) ≤ 10000000 * X := by
        rw [cap65_mul_65]
        calc
          5 * (10000000 * 2 ^ k) = 10000000 * (5 * 2 ^ k) := by ac_rfl
          _ ≤ 10000000 * X := Nat.mul_le_mul_left _ h5k_le
      have hroot := krasikov_root_induction X (piStar 5 X) 5 (65 * k) rfl
        piStar_five_inBackTree h5X hcap5
      have hw5_1 : 1 ≤ certW 5 := (certW_spec (u := 5) (by decide)).1
      have hpi_le : piStar 5 X ≤ reachesOneCount X := piStar_five_le_reachesOneCount X
      have h332_k : (332 ^ 65) ^ k ≤ krasikovBaseConst * (329 ^ 65) ^ k * reachesOneCount X := by
        have h332_eq : 332 ^ (65 * k) = (332 ^ 65) ^ k := Nat.pow_mul 332 65 k
        have h329_eq : 329 ^ (65 * k) = (329 ^ 65) ^ k := Nat.pow_mul 329 65 k
        calc
          (332 ^ 65) ^ k = 1 * 332 ^ (65 * k) := by rw [h332_eq, Nat.one_mul]
          _ ≤ certW 5 * 332 ^ (65 * k) := Nat.mul_le_mul_right _ hw5_1
          _ ≤ krasikovBaseConst * 329 ^ (65 * k) * piStar 5 X := hroot
          _ ≤ krasikovBaseConst * (329 ^ 65) ^ k * reachesOneCount X := by
              rw [h329_eq]
              exact Nat.mul_le_mul_left _ hpi_le
      have hpow20 :
          ((332 ^ 65) ^ k) ^ 20 ≤
            (krasikovBaseConst * (329 ^ 65) ^ k * reachesOneCount X) ^ 20 :=
        Nat.pow_le_pow_left h332_k 20
      have hlhs_pow : ((332 ^ 65) ^ k) ^ 20 = (332 ^ 1300) ^ k := by
        rw [← Nat.pow_mul, ← Nat.pow_mul 332 65 (k * 20), ← Nat.pow_mul 332 1300 k]
        exact congrArg (332 ^ ·) (by omega)
      have hrhs_pow :
          (krasikovBaseConst * (329 ^ 65) ^ k * reachesOneCount X) ^ 20 =
            (329 ^ 1300) ^ k * (krasikovBaseConst ^ 20 * (reachesOneCount X) ^ 20) := by
        rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul ((329 ^ 65)) k 20,
            ← Nat.pow_mul 329 65 (k * 20), ← Nat.pow_mul 329 1300 k]
        have h329_exp : 65 * (k * 20) = 1300 * k := by omega
        rw [h329_exp]
        ac_rfl
      have hstep_pow :
          (2 ^ 17 * 329 ^ 1300) ^ k ≤
            (329 ^ 1300) ^ k * (krasikovBaseConst ^ 20 * (reachesOneCount X) ^ 20) := by
        have hk_mono := Nat.pow_le_pow_left exp_17_20_lt k
        rw [hlhs_pow, hrhs_pow] at hpow20
        exact Nat.le_trans hk_mono hpow20
      have hcancel :
          (329 ^ 1300) ^ k * (2 ^ k) ^ 17 ≤
            (329 ^ 1300) ^ k * (krasikovBaseConst ^ 20 * (reachesOneCount X) ^ 20) := by
        have hl : (329 ^ 1300) ^ k * (2 ^ k) ^ 17 = (2 ^ 17 * 329 ^ 1300) ^ k := by
          rw [Nat.mul_pow, ← Nat.pow_mul 2 k 17, ← Nat.pow_mul 2 17 k, Nat.mul_comm k 17, Nat.mul_comm]
        rw [hl]
        exact hstep_pow
      have h2k17 : (2 ^ k) ^ 17 ≤ krasikovBaseConst ^ 20 * (reachesOneCount X) ^ 20 :=
        Nat.le_of_mul_le_mul_left hcancel (Nat.pow_pos (Nat.pow_pos (by decide)))
      calc
        X ^ 17 ≤ (10 * 2 ^ k) ^ 17 := Nat.pow_le_pow_left hX_le_10k 17
        _ = 10 ^ 17 * (2 ^ k) ^ 17 := Nat.mul_pow 10 (2 ^ k) 17
        _ ≤ 10 ^ 17 * (krasikovBaseConst ^ 20 * (reachesOneCount X) ^ 20) :=
            Nat.mul_le_mul_left _ h2k17
        _ = krasikovConst * (reachesOneCount X) ^ 20 := by
            unfold krasikovConst
            ac_rfl

end CollatzLean
