import CollatzLean.MultiplierBarrier
import CollatzLean.TerrasDensity

namespace CollatzLean

/-!
# Phase 16D: Odd-Multiplier Phase Transition (`q = 1` vs `q = 3` vs `q ≥ 5` Density-1 Explosion)

Establishes why `q = 3` sits at the unique critical boundary among all odd generalized Collatz
maps `T_q(n) = (q·n + 1)/2` (`n` odd), `n/2` (`n` even):

1. **`collatz_one_reaches_one` (`q = 1`):** every `n ≥ 1` converges unconditionally to `1`.
2. **`mgf_mult_identity` (arbitrary odd `q`):** exact binomial parity MGF
   `∑_{n < 2^k} u^{O_k^{(q)}(n)} v^{k - O_k^{(q)}(n)} = (u + v)^k` via `2^k`-periodicity and
   opposite-parity shift flip `iterShortcutMult q k (n + 2^k) ≡ 1 - iterShortcutMult q k n (mod 2)`.
3. **`supercritical_multiplier_expands_density_one` (every odd `q ≥ 5`):**
   using tilted Chernoff weights `(u, v) = (7, 9)` over `16m`-step blocks (`8^16 < 7^7 * 9^9` and
   `2^16 < 5^7`), proves that for **every** odd `q ≥ 5` (`5n + 1`, `7n + 1`, ...), asymptotic
   natural density `1` of positive integers strictly expands (`n < iterShortcutMult q (256 N) n`).
-/

/-- Shortcut step for generalized `q·n + 1` dynamics (`n / 2` if even, `(q·n + 1) / 2` if odd). -/
def shortcutMult (q n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else (q * n + 1) / 2

/-- `k`-fold iterate of `shortcutMult q`. -/
def iterShortcutMult (q : Nat) : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => iterShortcutMult q k (shortcutMult q n)

/-- Count of odd steps visited during the first `k` `shortcutMult q` transitions. -/
def multOddCount (q : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => (n % 2) + multOddCount q k (shortcutMult q n)

theorem iterShortcutMult_add (q a b n : Nat) :
    iterShortcutMult q (a + b) n = iterShortcutMult q b (iterShortcutMult q a n) := by
  induction a generalizing n with
  | zero => simp [iterShortcutMult]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [iterShortcutMult]
    exact ih (shortcutMult q n)

theorem multOddCount_le (q k n : Nat) : multOddCount q k n ≤ k := by
  induction k generalizing n with
  | zero => simp [multOddCount]
  | succ k ih =>
    simp only [multOddCount]
    have hih := ih (shortcutMult q n)
    omega

/-- Unconditional Convergence at `q = 1`: every positive integer reaches `1` under `shortcutMult 1`. -/
theorem collatz_one_reaches_one (n : Nat) (hn : 1 ≤ n) :
    ∃ k, iterShortcutMult 1 k n = 1 := by
  refine Nat.strongRecOn (motive := fun m => 1 ≤ m → ∃ k, iterShortcutMult 1 k m = 1) n ?_ hn
  intro m ih hm1
  rcases Nat.eq_or_lt_of_le hm1 with rfl | hm2
  · exact ⟨0, rfl⟩
  · have hlt : shortcutMult 1 m < m := by
      unfold shortcutMult
      split <;> omega
    have hpos : 1 ≤ shortcutMult 1 m := by
      unfold shortcutMult
      split <;> omega
    obtain ⟨k, hk⟩ := ih (shortcutMult 1 m) hlt hpos
    exact ⟨k + 1, by simp only [iterShortcutMult]; exact hk⟩

private theorem odd_mul_odd_add_one_mod_two (a b : Nat) (ha : a % 2 = 1) (hb : b % 2 = 1) :
    (a * b + 1) % 2 = 0 := by
  have ha_sp : a = 2 * (a / 2) + 1 := by omega
  have hb_sp : b = 2 * (b / 2) + 1 := by omega
  have hmul : a * b = 2 * ((a / 2) * b + b / 2) + 1 := by
    calc
      a * b = (2 * (a / 2) + 1) * b := by rw [← ha_sp]
      _ = (2 * (a / 2)) * b + 1 * b := Nat.add_mul _ 1 b
      _ = 2 * ((a / 2) * b) + b := by rw [Nat.mul_assoc, Nat.one_mul]
      _ = 2 * ((a / 2) * b) + (2 * (b / 2) + 1) := by rw [← hb_sp]
      _ = 2 * ((a / 2) * b + b / 2) + 1 := by rw [Nat.mul_add]; omega
  omega

/-- Universal Multiplicative Drift Lower Bound for Odd `q` (`q % 2 = 1`):
    `q ^ multOddCount q k n * n ≤ 2 ^ k * iterShortcutMult q k n`. -/
theorem iterShortcutMult_lower_bound (q k n : Nat) (hq : q % 2 = 1) :
    q ^ multOddCount q k n * n ≤ 2 ^ k * iterShortcutMult q k n := by
  induction k generalizing n with
  | zero => simp [multOddCount, iterShortcutMult]
  | succ k ih =>
    have ih' := ih (shortcutMult q n)
    have hstep : q ^ (n % 2) * n ≤ 2 * shortcutMult q n := by
      rcases Nat.mod_two_eq_zero_or_one n with hev | hodd
      · unfold shortcutMult
        simp only [hev, ↓reduceIte, Nat.pow_zero, Nat.one_mul]
        omega
      · have hne : n % 2 ≠ 0 := by omega
        have hqn_even := odd_mul_odd_add_one_mod_two q n hq hodd
        unfold shortcutMult
        simp only [hne, ↓reduceIte]
        rw [hodd, Nat.pow_one]
        omega
    simp only [multOddCount, iterShortcutMult]
    rw [Nat.pow_add, Nat.pow_succ]
    calc
      q ^ (n % 2) * q ^ multOddCount q k (shortcutMult q n) * n
          = q ^ multOddCount q k (shortcutMult q n) * (q ^ (n % 2) * n) := by
              rw [Nat.mul_comm (q ^ (n % 2)), Nat.mul_assoc]
      _ ≤ q ^ multOddCount q k (shortcutMult q n) * (2 * shortcutMult q n) :=
            Nat.mul_le_mul_left _ hstep
      _ = 2 * (q ^ multOddCount q k (shortcutMult q n) * shortcutMult q n) :=
            Nat.mul_left_comm _ 2 _
      _ ≤ 2 * (2 ^ k * iterShortcutMult q k (shortcutMult q n)) := Nat.mul_le_mul_left 2 ih'
      _ = 2 ^ k * 2 * iterShortcutMult q k (shortcutMult q n) := by
            rw [← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ k)]

private theorem shortcutMult_congr_mod_pow (q k m n : Nat) (hq : q % 2 = 1)
    (h : m % 2 ^ (k + 1) = n % 2 ^ (k + 1)) :
    m % 2 = n % 2 ∧ (shortcutMult q m) % 2 ^ k = (shortcutMult q n) % 2 ^ k := by
  have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
  let r := m % 2 ^ (k + 1)
  have hm_eq : m = (m / 2 ^ (k + 1)) * 2 ^ (k + 1) + r := by
    have hdm := Nat.div_add_mod m (2 ^ (k + 1))
    rw [Nat.mul_comm] at hdm
    exact hdm.symm
  have hn_eq : n = (n / 2 ^ (k + 1)) * 2 ^ (k + 1) + r := by
    have hdn := Nat.div_add_mod n (2 ^ (k + 1))
    rw [Nat.mul_comm, ← h] at hdn
    exact hdn.symm
  have hr_m : m % 2 = r % 2 := by
    have : m = r + (m / 2 ^ (k + 1) * 2 ^ k) * 2 := by
      calc
        m = (m / 2 ^ (k + 1)) * (2 ^ k * 2) + r := by rw [← hpow]; exact hm_eq
        _ = r + (m / 2 ^ (k + 1) * 2 ^ k) * 2 := by rw [← Nat.mul_assoc, Nat.add_comm]
    omega
  have hr_n : n % 2 = r % 2 := by
    have : n = r + (n / 2 ^ (k + 1) * 2 ^ k) * 2 := by
      calc
        n = (n / 2 ^ (k + 1)) * (2 ^ k * 2) + r := by rw [← hpow]; exact hn_eq
        _ = r + (n / 2 ^ (k + 1) * 2 ^ k) * 2 := by rw [← Nat.mul_assoc, Nat.add_comm]
    omega
  refine ⟨by omega, ?_⟩
  rcases Nat.mod_two_eq_zero_or_one r with hrev | hrodd
  · have hm_ev : m % 2 = 0 := by omega
    have hn_ev : n % 2 = 0 := by omega
    unfold shortcutMult
    simp only [hm_ev, hn_ev, ↓reduceIte]
    have hm2 : m / 2 = r / 2 + (m / 2 ^ (k + 1)) * 2 ^ k := by
      have : m = (r / 2 + (m / 2 ^ (k + 1)) * 2 ^ k) * 2 := by
        calc
          m = (m / 2 ^ (k + 1)) * (2 ^ k * 2) + r := by rw [← hpow]; exact hm_eq
          _ = (m / 2 ^ (k + 1) * 2 ^ k) * 2 + (r / 2) * 2 := by
                rw [← Nat.mul_assoc]; omega
          _ = (r / 2 + (m / 2 ^ (k + 1)) * 2 ^ k) * 2 := by rw [← Nat.add_mul, Nat.add_comm]
      omega
    have hn2 : n / 2 = r / 2 + (n / 2 ^ (k + 1)) * 2 ^ k := by
      have : n = (r / 2 + (n / 2 ^ (k + 1)) * 2 ^ k) * 2 := by
        calc
          n = (n / 2 ^ (k + 1)) * (2 ^ k * 2) + r := by rw [← hpow]; exact hn_eq
          _ = (n / 2 ^ (k + 1) * 2 ^ k) * 2 + (r / 2) * 2 := by
                rw [← Nat.mul_assoc]; omega
          _ = (r / 2 + (n / 2 ^ (k + 1)) * 2 ^ k) * 2 := by rw [← Nat.add_mul, Nat.add_comm]
      omega
    rw [hm2, hn2, Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right]
  · have hm_ne : m % 2 ≠ 0 := by omega
    have hn_ne : n % 2 ≠ 0 := by omega
    unfold shortcutMult
    simp only [hm_ne, hn_ne, ↓reduceIte]
    have hqr := odd_mul_odd_add_one_mod_two q r hq hrodd
    have hqm : (q * m + 1) / 2 = (q * r + 1) / 2 + (q * (m / 2 ^ (k + 1))) * 2 ^ k := by
      have heq : q * m + 1 = ((q * r + 1) / 2 + (q * (m / 2 ^ (k + 1))) * 2 ^ k) * 2 := by
        calc
          q * m + 1 = q * ((m / 2 ^ (k + 1)) * (2 ^ k * 2) + r) + 1 := by rw [← hpow, ← hm_eq]
          _ = (q * (m / 2 ^ (k + 1)) * 2 ^ k) * 2 + (q * r + 1) := by
                rw [Nat.mul_add, ← Nat.mul_assoc q, ← Nat.mul_assoc (q * (m / 2 ^ (k + 1)))]; omega
          _ = (q * (m / 2 ^ (k + 1)) * 2 ^ k) * 2 + ((q * r + 1) / 2) * 2 := by omega
          _ = ((q * r + 1) / 2 + (q * (m / 2 ^ (k + 1))) * 2 ^ k) * 2 := by
                rw [← Nat.add_mul, Nat.add_comm]
      omega
    have hqn : (q * n + 1) / 2 = (q * r + 1) / 2 + (q * (n / 2 ^ (k + 1))) * 2 ^ k := by
      have heq : q * n + 1 = ((q * r + 1) / 2 + (q * (n / 2 ^ (k + 1))) * 2 ^ k) * 2 := by
        calc
          q * n + 1 = q * ((n / 2 ^ (k + 1)) * (2 ^ k * 2) + r) + 1 := by rw [← hpow, ← hn_eq]
          _ = (q * (n / 2 ^ (k + 1)) * 2 ^ k) * 2 + (q * r + 1) := by
                rw [Nat.mul_add, ← Nat.mul_assoc q, ← Nat.mul_assoc (q * (n / 2 ^ (k + 1)))]; omega
          _ = (q * (n / 2 ^ (k + 1)) * 2 ^ k) * 2 + ((q * r + 1) / 2) * 2 := by omega
          _ = ((q * r + 1) / 2 + (q * (n / 2 ^ (k + 1))) * 2 ^ k) * 2 := by
                rw [← Nat.add_mul, Nat.add_comm]
      omega
    rw [hqm, hqn, Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right]

private theorem iterShortcutMult_mod_two_periodic (q k m n : Nat) (hq : q % 2 = 1)
    (h : m % 2 ^ (k + 1) = n % 2 ^ (k + 1)) :
    (iterShortcutMult q k m) % 2 = (iterShortcutMult q k n) % 2 := by
  induction k generalizing m n with
  | zero =>
    have h2 : 2 ^ (0 + 1) = 2 := rfl
    rw [h2] at h
    simp only [iterShortcutMult]
    exact h
  | succ k ih =>
    obtain ⟨_, hstep⟩ := shortcutMult_congr_mod_pow q (k + 1) m n hq h
    simp only [iterShortcutMult]
    exact ih (shortcutMult q m) (shortcutMult q n) hstep

private theorem multOddCount_periodic (q k m n : Nat) (hq : q % 2 = 1)
    (h : m % 2 ^ k = n % 2 ^ k) :
    multOddCount q k m = multOddCount q k n := by
  induction k generalizing m n with
  | zero => simp [multOddCount]
  | succ k ih =>
    obtain ⟨hpar, hstep⟩ := shortcutMult_congr_mod_pow q k m n hq h
    simp only [multOddCount, hpar, ih (shortcutMult q m) (shortcutMult q n) hstep]

private theorem iterShortcutMult_shift_pow_mod_two (q k n : Nat) (hq : q % 2 = 1) :
    (iterShortcutMult q k (n + 2 ^ k)) % 2 = 1 - (iterShortcutMult q k n) % 2 := by
  induction k generalizing n with
  | zero =>
    simp only [iterShortcutMult, Nat.pow_zero]
    omega
  | succ k ih =>
    simp only [iterShortcutMult]
    have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
    rcases Nat.mod_two_eq_zero_or_one n with hpar | hpar
    · have hstep : shortcutMult q (n + 2 ^ (k + 1)) = shortcutMult q n + 2 ^ k := by
        unfold shortcutMult
        have hpar2 : (n + 2 ^ (k + 1)) % 2 = 0 := by rw [hpow]; omega
        simp only [hpar, hpar2, ↓reduceIte]
        rw [hpow]
        omega
      rw [hstep]
      exact ih (shortcutMult q n)
    · have hstep :
          shortcutMult q (n + 2 ^ (k + 1)) =
            (shortcutMult q n + 2 ^ k) + (q / 2) * 2 ^ (k + 1) := by
        unfold shortcutMult
        have hne1 : n % 2 ≠ 0 := by omega
        have hne2 : (n + 2 ^ (k + 1)) % 2 ≠ 0 := by rw [hpow]; omega
        simp only [hne1, hne2, ↓reduceIte]
        have hq_sp : q = 2 * (q / 2) + 1 := by omega
        have hqn_even := odd_mul_odd_add_one_mod_two q n hq hpar
        have hqm_ev : (q * (n + 2 ^ (k + 1)) + 1) =
            ((q * n + 1) / 2 + 2 ^ k + (q / 2) * 2 ^ (k + 1)) * 2 := by
          calc
            q * (n + 2 ^ (k + 1)) + 1
                = q * n + 1 + q * (2 ^ k * 2) := by rw [Nat.mul_add, ← hpow]; omega
            _ = ((q * n + 1) / 2) * 2 + (2 * (q / 2) + 1) * (2 ^ k * 2) := by rw [← hq_sp]; omega
            _ = ((q * n + 1) / 2) * 2 + (2 ^ k) * 2 + ((q / 2) * 2 ^ (k + 1)) * 2 := by
                  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc 2 (q / 2) (2 ^ k * 2),
                      Nat.mul_comm 2 ((q / 2) * (2 ^ k * 2)), ← hpow]
                  omega
            _ = ((q * n + 1) / 2 + 2 ^ k + (q / 2) * 2 ^ (k + 1)) * 2 := by
                  rw [← Nat.add_mul, ← Nat.add_mul]
        omega
      rw [hstep]
      have hmod :
          ((shortcutMult q n + 2 ^ k) + (q / 2) * 2 ^ (k + 1)) % 2 ^ (k + 1) =
            (shortcutMult q n + 2 ^ k) % 2 ^ (k + 1) :=
        Nat.add_mul_mod_self_right _ _ _
      rw [iterShortcutMult_mod_two_periodic q k _ (shortcutMult q n + 2 ^ k) hq hmod]
      exact ih (shortcutMult q n)

private theorem multOddCount_succ_right (q k n : Nat) :
    multOddCount q (k + 1) n = multOddCount q k n + (iterShortcutMult q k n) % 2 := by
  induction k generalizing n with
  | zero => simp [multOddCount, iterShortcutMult]
  | succ k ih =>
    change n % 2 + multOddCount q (k + 1) (shortcutMult q n) =
      n % 2 + multOddCount q k (shortcutMult q n) + iterShortcutMult q k (shortcutMult q n) % 2
    rw [ih (shortcutMult q n), Nat.add_assoc]

private theorem sumBelow_split_add (f : Nat → Nat) (a b : Nat) :
    sumBelow f (a + b) = sumBelow f a + sumBelow (fun i => f (a + i)) b := by
  induction b with
  | zero => simp [sumBelow]
  | succ b ih =>
    have hs : a + (b + 1) = (a + b) + 1 := by omega
    rw [hs]
    simp only [sumBelow]
    rw [ih, Nat.add_assoc]

private theorem sumBelow_add_pair (f g : Nat → Nat) (N : Nat) :
    sumBelow f N + sumBelow g N = sumBelow (fun i => f i + g i) N := by
  induction N with
  | zero => simp [sumBelow]
  | succ N ih =>
    simp only [sumBelow]
    omega

private theorem sumBelow_mul_right_16d (f : Nat → Nat) (c N : Nat) :
    sumBelow (fun i => f i * c) N = sumBelow f N * c := by
  induction N with
  | zero => simp [sumBelow]
  | succ N ih =>
    simp only [sumBelow]
    rw [ih, Nat.add_mul]

/-- Exact Binomial MGF for Arbitrary Odd Multipliers (`q % 2 = 1`):
    `∑_{n < 2^k} u^{O_k^{(q)}(n)} v^{k - O_k^{(q)}(n)} = (u + v)^k`. -/
theorem mgf_mult_identity (q u v k : Nat) (hq : q % 2 = 1) :
    sumBelow (fun n => u ^ multOddCount q k n * v ^ (k - multOddCount q k n)) (2 ^ k) =
      (u + v) ^ k := by
  induction k with
  | zero =>
    simp [Nat.pow_zero, sumBelow, multOddCount]
  | succ k ih =>
    have h2k : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    rw [h2k, sumBelow_split_add]
    have hsum_pair :
        sumBelow (fun n => u ^ multOddCount q (k + 1) n * v ^ (k + 1 - multOddCount q (k + 1) n)) (2 ^ k) +
          sumBelow (fun i => u ^ multOddCount q (k + 1) (2 ^ k + i) *
              v ^ (k + 1 - multOddCount q (k + 1) (2 ^ k + i))) (2 ^ k) =
          sumBelow (fun n =>
            (u ^ multOddCount q k n * v ^ (k - multOddCount q k n)) * (u + v)) (2 ^ k) := by
      rw [sumBelow_add_pair]
      congr 1
      funext n
      have hmo_le := multOddCount_le q k n
      have heq_right := multOddCount_succ_right q k n
      have heq_shift : multOddCount q k (2 ^ k + n) = multOddCount q k n :=
        multOddCount_periodic q k (2 ^ k + n) n hq (Nat.add_mod_left (2 ^ k) n)
      have heq_right2 :
          multOddCount q (k + 1) (2 ^ k + n) =
            multOddCount q k n + (1 - (iterShortcutMult q k n) % 2) := by
        rw [multOddCount_succ_right, heq_shift, Nat.add_comm (2 ^ k) n,
            iterShortcutMult_shift_pow_mod_two q k n hq]
      rcases Nat.mod_two_eq_zero_or_one (iterShortcutMult q k n) with h0 | h1
      · have hmo1 : multOddCount q (k + 1) n = multOddCount q k n := by omega
        have hmo2 : multOddCount q (k + 1) (2 ^ k + n) = multOddCount q k n + 1 := by omega
        have hsub1 : k + 1 - multOddCount q k n = (k - multOddCount q k n) + 1 := by omega
        have hsub2 : k + 1 - (multOddCount q k n + 1) = k - multOddCount q k n := by omega
        rw [hmo1, hmo2, hsub1, hsub2, Nat.pow_succ v (k - multOddCount q k n),
            Nat.pow_succ u (multOddCount q k n)]
        have t1 :
            u ^ multOddCount q k n * (v ^ (k - multOddCount q k n) * v) =
              (u ^ multOddCount q k n * v ^ (k - multOddCount q k n)) * v :=
          (Nat.mul_assoc _ _ _).symm
        have t2 :
            (u ^ multOddCount q k n * u) * v ^ (k - multOddCount q k n) =
              (u ^ multOddCount q k n * v ^ (k - multOddCount q k n)) * u := by
          rw [Nat.mul_right_comm]
        rw [t1, t2, ← Nat.mul_add, Nat.add_comm v u]
      · have hmo1 : multOddCount q (k + 1) n = multOddCount q k n + 1 := by omega
        have hmo2 : multOddCount q (k + 1) (2 ^ k + n) = multOddCount q k n := by omega
        have hsub1 : k + 1 - (multOddCount q k n + 1) = k - multOddCount q k n := by omega
        have hsub2 : k + 1 - multOddCount q k n = (k - multOddCount q k n) + 1 := by omega
        rw [hmo1, hmo2, hsub1, hsub2, Nat.pow_succ u (multOddCount q k n),
            Nat.pow_succ v (k - multOddCount q k n)]
        have t1 :
            (u ^ multOddCount q k n * u) * v ^ (k - multOddCount q k n) =
              (u ^ multOddCount q k n * v ^ (k - multOddCount q k n)) * u := by
          rw [Nat.mul_right_comm]
        have t2 :
            u ^ multOddCount q k n * (v ^ (k - multOddCount q k n) * v) =
              (u ^ multOddCount q k n * v ^ (k - multOddCount q k n)) * v :=
          (Nat.mul_assoc _ _ _).symm
        rw [t1, t2, ← Nat.mul_add]
    rw [hsum_pair, sumBelow_mul_right_16d, ih, ← Nat.pow_succ]

private def lowOddMult (q m n : Nat) : Bool :=
  decide (multOddCount q (16 * m) n < 7 * m)

private theorem mult5_chernoff_consts :
    2 ^ 16 < 5 ^ 7 ∧
    8 ^ 16 < 7 ^ 7 * 9 ^ 9 ∧
    2 * 8 ^ 16 ≤ 16 * (7 ^ 7 * 9 ^ 9 - 8 ^ 16) := by
  decide

private theorem tilted_mgf_mult_decay (q m : Nat) (hq : q % 2 = 1) :
    (7 ^ 7 * 9 ^ 9) ^ m * countBelow (lowOddMult q m) (2 ^ (16 * m)) ≤
      (8 ^ 16) ^ m * 2 ^ (16 * m) := by
  have hmarkov :
      (7 ^ 7 * 9 ^ 9) ^ m * countBelow (lowOddMult q m) (2 ^ (16 * m)) ≤
        sumBelow (fun n => 7 ^ multOddCount q (16 * m) n *
          9 ^ (16 * m - multOddCount q (16 * m) n)) (2 ^ (16 * m)) := by
    apply markov_sumBelow
    intro n _ hlow
    simp only [lowOddMult, decide_eq_true_eq] at hlow
    let o := multOddCount q (16 * m) n
    let d := 7 * m - o
    have ho_split : 7 * m = o + d := by omega
    have hrem_split : 16 * m - o = 9 * m + d := by omega
    have h7_le_9 : 7 ^ d ≤ 9 ^ d := by
      induction d with
      | zero => simp
      | succ d ihd =>
        rw [Nat.pow_succ, Nat.pow_succ]
        exact Nat.mul_le_mul ihd (by omega)
    calc
      (7 ^ 7 * 9 ^ 9) ^ m
          = (7 ^ 7) ^ m * (9 ^ 9) ^ m := Nat.mul_pow _ _ m
      _ = 7 ^ (7 * m) * 9 ^ (9 * m) := by rw [← Nat.pow_mul, ← Nat.pow_mul]
      _ = (7 ^ o * 7 ^ d) * 9 ^ (9 * m) := by rw [ho_split, Nat.pow_add]
      _ ≤ (7 ^ o * 9 ^ d) * 9 ^ (9 * m) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h7_le_9)
      _ = 7 ^ o * (9 ^ d * 9 ^ (9 * m)) := Nat.mul_assoc _ _ _
      _ = 7 ^ o * 9 ^ (16 * m - o) := by rw [← Nat.pow_add, Nat.add_comm d (9 * m), ← hrem_split]
  have hmgf := mgf_mult_identity q 7 9 (16 * m) hq
  have h16 : (7 + 9 : Nat) = 16 := rfl
  have hpow16 : 16 ^ (16 * m) = (8 ^ 16) ^ m * 2 ^ (16 * m) := by
    calc
      16 ^ (16 * m) = (16 ^ 16) ^ m := Nat.pow_mul 16 16 m
      _ = (8 ^ 16 * 2 ^ 16) ^ m := by rw [← Nat.mul_pow 8 2 16]
      _ = (8 ^ 16) ^ m * (2 ^ 16) ^ m := Nat.mul_pow _ _ m
      _ = (8 ^ 16) ^ m * 2 ^ (16 * m) := by rw [← Nat.pow_mul 2 16 m]
  rw [h16, hpow16] at hmgf
  exact Nat.le_trans hmarkov (Nat.le_of_eq hmgf)

private theorem pow_le_pow_left_16d {a b e : Nat} (h : a ≤ b) : a ^ e ≤ b ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul ih h

private theorem pow_le_pow_exp_16d {b e1 e2 : Nat} (hb : 1 ≤ b) (h : e1 ≤ e2) : b ^ e1 ≤ b ^ e2 := by
  have hsplit : e2 = e1 + (e2 - e1) := by omega
  rw [hsplit, Nat.pow_add]
  have hpos : 1 ≤ b ^ (e2 - e1) := one_le_pow_pos b _ hb
  have hm := Nat.mul_le_mul_left (b ^ e1) hpos
  omega

private theorem pow_lt_pow_base_16d {a b e : Nat} (ha : a < b) (he : 1 ≤ e) : a ^ e < b ^ e := by
  induction e with
  | zero => omega
  | succ e ih =>
    cases e with
    | zero =>
      rw [Nat.pow_one, Nat.pow_one]
      exact ha
    | succ e' =>
      have ih' := ih (by omega)
      rw [Nat.pow_succ, Nat.pow_succ]
      have h1 : a ^ (e' + 1) * a ≤ b ^ (e' + 1) * a := Nat.mul_le_mul_right a (Nat.le_of_lt ih')
      have hpos : 0 < b ^ (e' + 1) := one_le_pow_pos b (e' + 1) (by omega)
      have h2 : b ^ (e' + 1) * a < b ^ (e' + 1) * b := Nat.mul_lt_mul_of_pos_left ha hpos
      exact Nat.lt_of_le_of_lt h1 h2

private theorem binom_first_order_16d (a d m : Nat) (hm : 1 ≤ m) :
    a ^ m + m * d * a ^ (m - 1) ≤ (a + d) ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m' =>
      have ih' := ih (by omega)
      have hm_sub : m' + 1 - 1 = m' := by omega
      have hsucc_sub : m' + 2 - 1 = m' + 1 := by omega
      rw [hm_sub] at ih'
      rw [hsucc_sub, Nat.pow_succ (a + d) (m' + 1)]
      have hmul := Nat.mul_le_mul_right (a + d) ih'
      have hp1 : a ^ (m' + 1) * a = a ^ (m' + 2) := (Nat.pow_succ a (m' + 1)).symm
      have hp2 : a ^ m' * a = a ^ (m' + 1) := (Nat.pow_succ a m').symm
      have hterm : ((m' + 1) * d * a ^ m') * a = (m' + 1) * d * a ^ (m' + 1) := by
        rw [Nat.mul_assoc ((m' + 1) * d) (a ^ m') a, hp2]
      have hsum_d :
          a ^ (m' + 1) * d + (m' + 1) * d * a ^ (m' + 1) = (m' + 2) * d * a ^ (m' + 1) := by
        calc
          a ^ (m' + 1) * d + (m' + 1) * d * a ^ (m' + 1)
              = d * a ^ (m' + 1) + (m' + 1) * d * a ^ (m' + 1) := by rw [Nat.mul_comm _ d]
          _ = (d + (m' + 1) * d) * a ^ (m' + 1) := (Nat.add_mul d ((m' + 1) * d) _).symm
          _ = (1 * d + (m' + 1) * d) * a ^ (m' + 1) := by rw [Nat.one_mul]
          _ = ((1 + (m' + 1)) * d) * a ^ (m' + 1) := by rw [← Nat.add_mul]
          _ = (m' + 2) * d * a ^ (m' + 1) := by rw [Nat.add_comm 1 (m' + 1)]
      have hdist :
          (a ^ (m' + 1) + (m' + 1) * d * a ^ m') * (a + d) =
            a ^ (m' + 2) + (m' + 2) * d * a ^ (m' + 1) + ((m' + 1) * d * a ^ m') * d := by
        calc
          (a ^ (m' + 1) + (m' + 1) * d * a ^ m') * (a + d)
              = (a ^ (m' + 1) + (m' + 1) * d * a ^ m') * a +
                  (a ^ (m' + 1) + (m' + 1) * d * a ^ m') * d := Nat.mul_add _ a d
          _ = (a ^ (m' + 1) * a + ((m' + 1) * d * a ^ m') * a) +
                  (a ^ (m' + 1) * d + ((m' + 1) * d * a ^ m') * d) := by
                rw [Nat.add_mul (a ^ (m' + 1)) ((m' + 1) * d * a ^ m') a,
                    Nat.add_mul (a ^ (m' + 1)) ((m' + 1) * d * a ^ m') d]
          _ = a ^ (m' + 2) + (a ^ (m' + 1) * d + (m' + 1) * d * a ^ (m' + 1)) +
                  ((m' + 1) * d * a ^ m') * d := by
                rw [hp1, hterm]; omega
          _ = a ^ (m' + 2) + (m' + 2) * d * a ^ (m' + 1) + ((m' + 1) * d * a ^ m') * d := by
                rw [hsum_d]
      have hm_eq : m' + 1 + 1 = m' + 2 := rfl
      rw [hm_eq]
      rw [hdist] at hmul
      exact Nat.le_trans (Nat.le_add_right _ (((m' + 1) * d * a ^ m') * d)) hmul

private theorem two_mul_le_pow2_add1_16d : ∀ k, 2 * k ≤ 2 ^ k + 1 := by
  intro k
  induction k with
  | zero => decide
  | succ k ih =>
    cases k with
    | zero => decide
    | succ k' =>
      have hk1 : 1 ≤ 2 ^ (k' + 1) := one_le_pow_pos 2 _ (by omega)
      rw [Nat.pow_succ]
      omega

private theorem countBelow_mono_16d (P Q : Nat → Bool) (N : Nat)
    (himp : ∀ n, n < N → P n = true → Q n = true) :
    countBelow P N ≤ countBelow Q N := by
  induction N with
  | zero => simp [countBelow]
  | succ N ih =>
    simp only [countBelow]
    have hih := ih (fun n hn => himp n (by omega))
    by_cases hP : P N = true
    · have hQ := himp N (by omega) hP
      simp only [hP, hQ, ↓reduceIte]
      omega
    · have hPf : P N = false := Bool.eq_false_iff.mpr hP
      simp only [hPf]
      by_cases hQ : Q N = true
      · simp [hQ]; omega
      · have hQf : Q N = false := Bool.eq_false_iff.mpr hQ
        simp [hQf]; omega

private theorem countBelow_or_le_16d (P Q : Nat → Bool) (N : Nat) :
    countBelow (fun n => P n || Q n) N ≤ countBelow P N + countBelow Q N := by
  induction N with
  | zero => simp [countBelow]
  | succ N ih =>
    simp only [countBelow]
    by_cases hP : P N = true <;> by_cases hQ : Q N = true <;>
      simp only [hP, hQ, Bool.true_or, Bool.false_or, Bool.or_true, ↓reduceIte] <;> omega

private theorem countBelow_one_lt_16d (N : Nat) (hN : 1 ≤ N) :
    countBelow (fun n => decide (n = 0)) N = 1 := by
  induction N with
  | zero => omega
  | succ N ih =>
    cases N with
    | zero => rfl
    | succ N' =>
      simp only [countBelow]
      have hne : N' + 1 ≠ 0 := by omega
      have ih' := ih (by omega)
      simp only [hne, decide_false]
      exact ih'

/-- Universal Supercritical Odd-Multiplier Expansion Theorem (`q ≥ 5`, `q % 2 = 1`):
    for EVERY odd multiplier `q ≥ 5` (`5n + 1`, `7n + 1`, `9n + 1`, ...) and accuracy `N ≥ 1`,
    taking `m = 16 * N`, fewer than `1 / N` of all integers `< 2^(16m)` fail to strictly EXPAND
    over `16m = 256 * N` shortcut steps (`n < iterShortcutMult q (16m) n`).
    Combined with `terras_asymptotic_density_one` (`q = 3`) and `collatz_one_reaches_one` (`q = 1`),
    `q = 3` is the unique critical boundary between universal descent and density-1 explosion. -/
theorem supercritical_multiplier_expands_density_one (q N : Nat)
    (hq_odd : q % 2 = 1) (hq5 : 5 ≤ q) (hN : 1 ≤ N) :
    let m := 16 * N
    N * countBelow (fun n => decide (n = 0 ∨ iterShortcutMult q (16 * m) n ≤ n)) (2 ^ (16 * m)) ≤
      2 ^ (16 * m) ∧
    ∀ n, 1 ≤ n → n < 2 ^ (16 * m) → lowOddMult q m n = false →
      n < iterShortcutMult q (16 * m) n := by
  let m := 16 * N
  have hm_pos : 1 ≤ m := by dsimp [m]; omega
  have hexpand :
      ∀ n, 1 ≤ n → lowOddMult q m n = false → n < iterShortcutMult q (16 * m) n := by
    intro n hn hgood
    simp only [lowOddMult, decide_eq_false_iff_not] at hgood
    have ho_ge : 7 * m ≤ multOddCount q (16 * m) n := by omega
    have hlow := iterShortcutMult_lower_bound q (16 * m) n hq_odd
    have h5_le_q : 5 ^ (7 * m) ≤ q ^ (7 * m) := pow_le_pow_left_16d hq5
    have hq_le_o : q ^ (7 * m) ≤ q ^ multOddCount q (16 * m) n :=
      pow_le_pow_exp_16d (by omega) ho_ge
    have h2_lt_5 : 2 ^ (16 * m) < 5 ^ (7 * m) := by
      have h16 := pow_lt_pow_base_16d mult5_chernoff_consts.1 hm_pos
      rw [← Nat.pow_mul, ← Nat.pow_mul] at h16
      exact h16
    have hstrict : 2 ^ (16 * m) * n < 2 ^ (16 * m) * iterShortcutMult q (16 * m) n :=
      Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h2_lt_5 hn)
        (Nat.le_trans (Nat.mul_le_mul_right n (Nat.le_trans h5_le_q hq_le_o)) hlow)
    exact Nat.lt_of_mul_lt_mul_left hstrict
  let A0 := 8 ^ 16
  let T0 := 7 ^ 7 * 9 ^ 9
  let D0 := T0 - A0
  have hsum_AD : A0 + D0 = T0 :=
    Nat.add_sub_of_le (Nat.le_of_lt mult5_chernoff_consts.2.1)
  have hbin := binom_first_order_16d A0 D0 m hm_pos
  rw [hsum_AD] at hbin
  have hN_coeff : (2 * N) * A0 ≤ m * D0 := by
    have hmg := mult5_chernoff_consts.2.2
    have hmul := Nat.mul_le_mul_left N hmg
    calc
      (2 * N) * A0 = N * (2 * 8 ^ 16) := by dsimp [A0]; rw [Nat.mul_comm 2 N, Nat.mul_assoc]
      _ ≤ N * (16 * D0) := hmul
      _ = m * D0 := by dsimp [m]; rw [← Nat.mul_assoc, Nat.mul_comm N 16, Nat.mul_assoc]
  have hm_split : m = (m - 1) + 1 := by omega
  have hpowA_split : A0 ^ m = A0 * A0 ^ (m - 1) := by
    calc
      A0 ^ m = A0 ^ ((m - 1) + 1) := by rw [← hm_split]
      _ = A0 ^ (m - 1) * A0 := Nat.pow_succ A0 (m - 1)
      _ = A0 * A0 ^ (m - 1) := Nat.mul_comm _ A0
  have hNA_pow : (2 * N) * A0 ^ m ≤ T0 ^ m := by
    calc
      (2 * N) * A0 ^ m = ((2 * N) * A0) * A0 ^ (m - 1) := by
            rw [hpowA_split, Nat.mul_assoc (2 * N) A0 (A0 ^ (m - 1))]
      _ ≤ (m * D0) * A0 ^ (m - 1) := Nat.mul_le_mul_right _ hN_coeff
      _ ≤ A0 ^ m + m * D0 * A0 ^ (m - 1) := Nat.le_add_left _ (A0 ^ m)
      _ ≤ T0 ^ m := hbin
  have hchern := tilted_mgf_mult_decay q m hq_odd
  have hpart2 : (2 * N) * countBelow (lowOddMult q m) (2 ^ (16 * m)) ≤ 2 ^ (16 * m) := by
    have hm1 := Nat.mul_le_mul_right (countBelow (lowOddMult q m) (2 ^ (16 * m))) hNA_pow
    have htot := Nat.le_trans hm1 hchern
    have hreord :
        ((2 * N) * A0 ^ m) * countBelow (lowOddMult q m) (2 ^ (16 * m)) =
          A0 ^ m * ((2 * N) * countBelow (lowOddMult q m) (2 ^ (16 * m))) := by
      calc
        ((2 * N) * A0 ^ m) * countBelow (lowOddMult q m) (2 ^ (16 * m))
            = (A0 ^ m * (2 * N)) * countBelow (lowOddMult q m) (2 ^ (16 * m)) := by
                rw [Nat.mul_comm (2 * N) (A0 ^ m)]
        _ = A0 ^ m * ((2 * N) * countBelow (lowOddMult q m) (2 ^ (16 * m))) := Nat.mul_assoc _ _ _
    rw [hreord] at htot
    have hposA : 0 < A0 ^ m := one_le_pow_pos A0 m (by dsimp [A0]; omega)
    exact Nat.le_of_mul_le_mul_left htot hposA
  have hpart1 : (2 * N) * 1 ≤ 2 ^ (16 * m) := by
    have h1 : 2 * N ≤ 2 ^ N + 1 := two_mul_le_pow2_add1_16d N
    have hpow : 2 ^ N + 1 ≤ 2 ^ (16 * m) := by
      have hm16 : N + 1 ≤ 16 * m := by dsimp [m]; omega
      have hp := pow_le_pow_exp_16d (by omega : 1 ≤ 2) hm16
      have hp2 : 2 ^ (N + 1) = 2 * 2 ^ N := by rw [Nat.pow_succ, Nat.mul_comm]
      have hpos2 : 1 ≤ 2 ^ N := one_le_pow_pos 2 N (by omega)
      omega
    omega
  have hcnt_or :
      countBelow (fun n => decide (n = 0 ∨ iterShortcutMult q (16 * m) n ≤ n)) (2 ^ (16 * m)) ≤
        1 + countBelow (lowOddMult q m) (2 ^ (16 * m)) := by
    have hmono2 :
        countBelow (fun n => decide (n = 0 ∨ iterShortcutMult q (16 * m) n ≤ n)) (2 ^ (16 * m)) ≤
          countBelow (fun n => decide (n = 0) || lowOddMult q m n) (2 ^ (16 * m)) := by
      apply countBelow_mono_16d
      intro n _ hn
      simp only [decide_eq_true_eq] at hn
      rcases hn with rfl | hle
      · simp
      · rcases Nat.eq_zero_or_pos n with rfl | hpos
        · simp
        · cases hlow : lowOddMult q m n with
          | true => simp
          | false =>
            exfalso
            exact Nat.not_le_of_lt (hexpand n hpos hlow) hle
    have hor := countBelow_or_le_16d (fun n => decide (n = 0)) (lowOddMult q m) (2 ^ (16 * m))
    have h0 := countBelow_one_lt_16d (2 ^ (16 * m)) (one_le_pow_pos 2 _ (by omega))
    omega
  have htot2 :
      2 * (N * countBelow (fun n => decide (n = 0 ∨ iterShortcutMult q (16 * m) n ≤ n)) (2 ^ (16 * m))) ≤
        2 * 2 ^ (16 * m) := by
    have hmul := Nat.mul_le_mul_left (2 * N) hcnt_or
    calc
      2 * (N * countBelow (fun n => decide (n = 0 ∨ iterShortcutMult q (16 * m) n ≤ n)) (2 ^ (16 * m)))
          = (2 * N) * countBelow (fun n => decide (n = 0 ∨ iterShortcutMult q (16 * m) n ≤ n))
              (2 ^ (16 * m)) := (Nat.mul_assoc 2 N _).symm
      _ ≤ (2 * N) * (1 + countBelow (lowOddMult q m) (2 ^ (16 * m))) := hmul
      _ = (2 * N) * 1 + (2 * N) * countBelow (lowOddMult q m) (2 ^ (16 * m)) := Nat.mul_add _ _ _
      _ ≤ 2 ^ (16 * m) + 2 ^ (16 * m) := Nat.add_le_add hpart1 hpart2
      _ = 2 * 2 ^ (16 * m) := by omega
  have hdens := Nat.le_of_mul_le_mul_left htot2 (by omega)
  exact ⟨hdens, fun n hn _ hgood => hexpand n hn hgood⟩

end CollatzLean
