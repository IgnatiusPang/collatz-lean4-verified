/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Fintype.Pigeonhole
import CollatzLean.ConwayFractran

/-!
# Natural-Valued Total Affine Collatz Maps: Subcritical Decidability vs. Minsky Undecidability

Establishes the sharp structural boundary for **total natural-valued periodic piecewise-affine
Collatz maps** `NaturalAffineCollatz P` (`P ≥ 2`, `eval n = (a (n % P) * n + b (n % P)) / P`
with exact integer division `P ∣ a r * r + b r` for every residue `r : Fin P`):

1. **Exact Natural-Arithmetic Evaluation (`NaturalAffineCollatz.eval_exact_mul`):**
   Every residue class `r : Fin P` enforces `P ∣ a r * r + b r`, yielding the exact identity
   `P * F.eval n = F.a (F.residue n) * n + F.b (F.residue n)` purely over `ℕ`.
2. **Subcritical `K`-Step Contraction Decidability (`decideTotalReachesOne_iff_reaches_one`):**
   Whenever there exists `K ≥ 1` such that every length-`K` branch `r < P^K` has combined
   numerator multiplier `iterMul F K r < P^K`, there is an explicit threshold `N_max` above
   which `F.eval^[K] n < n`, reducing `∃ t, F.eval^[t] n = 1` to the decidable boolean
   procedure `decideTotalReachesOne F K N_max n`. Verified on a concrete non-trivial (`b ≠ 0`,
   mixed expanding/contracting slopes) `P = 4, K = 2` map at `n₀ = 2^28 + 3 = 268,435,459`.
3. **Total Natural-Valued Minsky Simulation & Undecidability Boundary
   (`totalAffineCollatz_reaches_one_iff_minsky_halts`):**
   Unlike Kurtz–Simon (2007), which relies on negative/partial outputs or non-1 halting, any
   valid 2-counter Minsky machine (`ValidStateTags`) compiles into a **total** natural-valued
   `NaturalAffineCollatz P` map `F_M` (reusing `ConwayFractran.compileRange`, appending a
   halting-state draining gadget `drainRange` to `(0, 0) ↦ 1`, and completing unused residues
   by the identity `n ↦ (P * n) / P = n`) such that:
   `MinskyHalts prog (0, c₀, c₁) ↔ ∃ t, F_M.eval^[t] (2^c₀ * 3^c₁ * statePrime 0) = 1`.
   Verified at `> 2^27` via `(0, 28, 0)` with Gödel code `2^28 * 5 = 1,342,177,280`.
-/

namespace CollatzAnalytic

/-! ## Part 1: Total Periodic Piecewise-Affine Maps `NaturalAffineCollatz` -/

/-- A single affine branch `n ↦ (a * n + b) / P`. -/
structure AffineRule where
  a : ℕ
  b : ℕ
  deriving DecidableEq, Repr

/-- Total periodic piecewise-affine Collatz map over `ℕ` with modulus `P ≥ 2`. -/
structure NaturalAffineCollatz (P : ℕ) where
  hP : 2 ≤ P
  rules : Fin P → AffineRule
  dvd : ∀ r : Fin P, P ∣ (rules r).a * r.1 + (rules r).b

namespace NaturalAffineCollatz

def a {P : ℕ} (F : NaturalAffineCollatz P) (r : Fin P) : ℕ :=
  (F.rules r).a

def b {P : ℕ} (F : NaturalAffineCollatz P) (r : Fin P) : ℕ :=
  (F.rules r).b

theorem pos_P {P : ℕ} (F : NaturalAffineCollatz P) : 0 < P := by
  have := F.hP
  omega

def residue {P : ℕ} (F : NaturalAffineCollatz P) (n : ℕ) : Fin P :=
  ⟨n % P, Nat.mod_lt n F.pos_P⟩

def eval {P : ℕ} (F : NaturalAffineCollatz P) (n : ℕ) : ℕ :=
  let r := F.residue n
  (F.a r * n + F.b r) / P

def reachesOne {P : ℕ} (F : NaturalAffineCollatz P) (n : ℕ) : Prop :=
  ∃ t : ℕ, F.eval^[t] n = 1

theorem dvd_eval_num {P : ℕ} (F : NaturalAffineCollatz P) (n : ℕ) :
    P ∣ F.a (F.residue n) * n + F.b (F.residue n) := by
  let r := F.residue n
  have hr : r.1 = n % P := rfl
  have hdiv : n = P * (n / P) + r.1 := (Nat.div_add_mod n P).symm
  have hrewrite :
      F.a r * n + F.b r = P * (F.a r * (n / P)) + (F.a r * r.1 + F.b r) := by
    conv_lhs => rw [hdiv]
    ring
  rw [hrewrite]
  exact Nat.dvd_add (dvd_mul_right P _) (F.dvd r)

theorem eval_exact_mul {P : ℕ} (F : NaturalAffineCollatz P) (n : ℕ) :
    P * F.eval n = F.a (F.residue n) * n + F.b (F.residue n) := by
  unfold eval
  exact Nat.mul_div_cancel' (F.dvd_eval_num n)

/-! ## Part 2: `K`-Step Iterated Multiplier & Subcritical Contraction Decidability -/

def iterMul {P : ℕ} (F : NaturalAffineCollatz P) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, n => F.a (F.residue n) * iterMul F k (F.eval n)

def iterAdd {P : ℕ} (F : NaturalAffineCollatz P) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => P * iterAdd F k (F.eval n) + F.b (F.residue n) * iterMul F k (F.eval n)

theorem iter_exact_mul {P : ℕ} (F : NaturalAffineCollatz P) (k n : ℕ) :
    P ^ k * F.eval^[k] n = iterMul F k n * n + iterAdd F k n := by
  induction k generalizing n with
  | zero => simp [iterMul, iterAdd]
  | succ k ih =>
    rw [Function.iterate_succ_apply, pow_succ]
    have hih := ih (F.eval n)
    have hev := F.eval_exact_mul n
    calc
      P ^ k * P * F.eval^[k] (F.eval n)
          = P * (P ^ k * F.eval^[k] (F.eval n)) := by ring
      _ = P * (iterMul F k (F.eval n) * F.eval n + iterAdd F k (F.eval n)) := by rw [hih]
      _ = iterMul F k (F.eval n) * (P * F.eval n) + P * iterAdd F k (F.eval n) := by ring
      _ = iterMul F k (F.eval n) * (F.a (F.residue n) * n + F.b (F.residue n)) +
            P * iterAdd F k (F.eval n) := by rw [hev]
      _ = iterMul F (k + 1) n * n + iterAdd F (k + 1) n := by
            simp only [iterMul, iterAdd]
            ring

private theorem mod_eq_of_mod_pow_succ {P k m n : ℕ} (h : m % P ^ (k + 1) = n % P ^ (k + 1)) :
    m % P = n % P := by
  have hdvd : P ∣ P ^ (k + 1) := ⟨P ^ k, by rw [pow_succ']⟩
  calc
    m % P = (m % P ^ (k + 1)) % P := (Nat.mod_mod_of_dvd m hdvd).symm
    _ = (n % P ^ (k + 1)) % P := by rw [h]
    _ = n % P := Nat.mod_mod_of_dvd n hdvd

private theorem eval_mod_pow_of_mod_pow_succ {P : ℕ} (F : NaturalAffineCollatz P)
    (k m n : ℕ) (h : m % P ^ (k + 1) = n % P ^ (k + 1)) :
    F.eval m % P ^ k = F.eval n % P ^ k := by
  have hmodP : m % P = n % P := mod_eq_of_mod_pow_succ h
  have hres : F.residue m = F.residue n := Fin.ext hmodP
  have hdm : m = P ^ (k + 1) * (m / P ^ (k + 1)) + m % P ^ (k + 1) :=
    (Nat.div_add_mod m (P ^ (k + 1))).symm
  have hdn : n = P ^ (k + 1) * (n / P ^ (k + 1)) + n % P ^ (k + 1) :=
    (Nat.div_add_mod n (P ^ (k + 1))).symm
  have hP_pos : 0 < P := F.pos_P
  have hdvd_rem : P ∣ F.a (F.residue m) * (m % P ^ (k + 1)) + F.b (F.residue m) := by
    have h1 := F.dvd_eval_num (m % P ^ (k + 1))
    have hres_rem : F.residue (m % P ^ (k + 1)) = F.residue m := by
      apply Fin.ext
      exact Nat.mod_mod_of_dvd m ⟨P ^ k, by rw [pow_succ']⟩
    rwa [hres_rem] at h1
  have hm_eq :
      F.eval m =
        P ^ k * (F.a (F.residue m) * (m / P ^ (k + 1))) +
          (F.a (F.residue m) * (m % P ^ (k + 1)) + F.b (F.residue m)) / P := by
    have hmul_m :
        F.a (F.residue m) * m + F.b (F.residue m) =
          P * (P ^ k * (F.a (F.residue m) * (m / P ^ (k + 1)))) +
            (F.a (F.residue m) * (m % P ^ (k + 1)) + F.b (F.residue m)) := by
      calc
        F.a (F.residue m) * m + F.b (F.residue m)
            = F.a (F.residue m) * (P ^ (k + 1) * (m / P ^ (k + 1)) + m % P ^ (k + 1)) +
                F.b (F.residue m) := by
              conv_lhs => arg 1; arg 2; rw [hdm]
        _ = P * (P ^ k * (F.a (F.residue m) * (m / P ^ (k + 1)))) +
              (F.a (F.residue m) * (m % P ^ (k + 1)) + F.b (F.residue m)) := by
              rw [pow_succ']
              ring
    apply Nat.eq_of_mul_eq_mul_left hP_pos
    rw [F.eval_exact_mul m, hmul_m, Nat.mul_add, Nat.mul_div_cancel' hdvd_rem]
  have hn_eq :
      F.eval n =
        P ^ k * (F.a (F.residue m) * (n / P ^ (k + 1))) +
          (F.a (F.residue m) * (n % P ^ (k + 1)) + F.b (F.residue m)) / P := by
    have hmul_n :
        F.a (F.residue m) * n + F.b (F.residue m) =
          P * (P ^ k * (F.a (F.residue m) * (n / P ^ (k + 1)))) +
            (F.a (F.residue m) * (n % P ^ (k + 1)) + F.b (F.residue m)) := by
      calc
        F.a (F.residue m) * n + F.b (F.residue m)
            = F.a (F.residue m) * (P ^ (k + 1) * (n / P ^ (k + 1)) + n % P ^ (k + 1)) +
                F.b (F.residue m) := by
              conv_lhs => arg 1; arg 2; rw [hdn]
        _ = P * (P ^ k * (F.a (F.residue m) * (n / P ^ (k + 1)))) +
              (F.a (F.residue m) * (n % P ^ (k + 1)) + F.b (F.residue m)) := by
              rw [pow_succ']
              ring
    apply Nat.eq_of_mul_eq_mul_left hP_pos
    rw [F.eval_exact_mul n, ← hres, hmul_n, Nat.mul_add, Nat.mul_div_cancel' (by rwa [← h])]
  rw [hm_eq, hn_eq, h, Nat.mul_add_mod_self_left, Nat.mul_add_mod_self_left]

theorem iterMul_add_mod_pow {P : ℕ} (F : NaturalAffineCollatz P) (k m n : ℕ)
    (h : m % P ^ k = n % P ^ k) :
    iterMul F k m = iterMul F k n ∧ iterAdd F k m = iterAdd F k n := by
  induction k generalizing m n with
  | zero => simp [iterMul, iterAdd]
  | succ k ih =>
    have hmodP : m % P = n % P := mod_eq_of_mod_pow_succ h
    have hres : F.residue m = F.residue n := Fin.ext hmodP
    have hev : F.eval m % P ^ k = F.eval n % P ^ k :=
      eval_mod_pow_of_mod_pow_succ F k m n h
    obtain ⟨hmul, hadd⟩ := ih (F.eval m) (F.eval n) hev
    simp only [iterMul, iterAdd, hres, hmul, hadd, and_self]

theorem iterMul_eq_mod {P : ℕ} (F : NaturalAffineCollatz P) (k n : ℕ) :
    iterMul F k n = iterMul F k (n % P ^ k) :=
  (iterMul_add_mod_pow F k n (n % P ^ k) (Nat.mod_mod n (P ^ k)).symm).1

theorem iterAdd_eq_mod {P : ℕ} (F : NaturalAffineCollatz P) (k n : ℕ) :
    iterAdd F k n = iterAdd F k (n % P ^ k) :=
  (iterMul_add_mod_pow F k n (n % P ^ k) (Nat.mod_mod n (P ^ k)).symm).2

def IsSubcritical {P : ℕ} (F : NaturalAffineCollatz P) (K : ℕ) : Prop :=
  1 ≤ K ∧ ∀ r : ℕ, r < P ^ K → iterMul F K r < P ^ K

def contractionThreshold {P : ℕ} (F : NaturalAffineCollatz P) (K : ℕ) : ℕ :=
  (Finset.range (P ^ K)).sup (iterAdd F K)

theorem iter_lt_self_of_bound {P : ℕ} (F : NaturalAffineCollatz P) {K N_max : ℕ}
    (hSub : F.IsSubcritical K)
    (hBound : ∀ r : ℕ, r < P ^ K → iterAdd F K r ≤ N_max) :
    ∀ n : ℕ, N_max < n → F.eval^[K] n < n := by
  intro n hn
  have hPK_pos : 0 < P ^ K := pow_pos F.pos_P K
  have hmod_lt : n % P ^ K < P ^ K := Nat.mod_lt n hPK_pos
  have hmul_lt : iterMul F K n < P ^ K := by
    rw [iterMul_eq_mod]
    exact hSub.2 (n % P ^ K) hmod_lt
  have hadd_le : iterAdd F K n ≤ N_max := by
    rw [iterAdd_eq_mod]
    exact hBound (n % P ^ K) hmod_lt
  have hmul_le : iterMul F K n ≤ P ^ K - 1 := Nat.le_pred_of_lt hmul_lt
  have hexact := F.iter_exact_mul K n
  have hstep1 : iterMul F K n * n + iterAdd F K n < (P ^ K - 1) * n + n := by
    have h1 : iterMul F K n * n ≤ (P ^ K - 1) * n := Nat.mul_le_mul_right n hmul_le
    have h2 : iterAdd F K n < n := lt_of_le_of_lt hadd_le hn
    omega
  have hstep2 : (P ^ K - 1) * n + n = P ^ K * n := by
    rw [Nat.sub_mul, Nat.one_mul]
    have hle : n ≤ P ^ K * n := Nat.le_mul_of_pos_left n hPK_pos
    omega
  have hprod : P ^ K * F.eval^[K] n < P ^ K * n := by
    rw [hexact]
    omega
  exact Nat.lt_of_mul_lt_mul_left hprod

theorem subcritical_threshold_exists {P : ℕ} (F : NaturalAffineCollatz P) {K : ℕ}
    (hSub : F.IsSubcritical K) :
    ∀ n : ℕ, contractionThreshold F K < n → F.eval^[K] n < n := by
  apply iter_lt_self_of_bound F hSub
  intro r hr
  exact Finset.le_sup (f := iterAdd F K) (Finset.mem_range.mpr hr)

/-- Fuel-based descent from `n` into `{0, ..., N_max}` via `K`-step jumps, returning
    `(hitOneAlongDescent, terminalSmallNode)`. -/
def runToSmallFuel {P : ℕ} (F : NaturalAffineCollatz P) (K N_max : ℕ) :
    ℕ → ℕ → Bool × ℕ
  | 0, n => (n == 1, n)
  | fuel + 1, n =>
    if n ≤ N_max then (n == 1, n)
    else
      let hit := (List.range K).any (fun j => F.eval^[j] n == 1)
      let res := runToSmallFuel F K N_max fuel (F.eval^[K] n)
      (hit || res.1, res.2)

/-- Macro-step inside `{0, ..., N_max}`: take 1 step then descend back into `{0, ..., N_max}`. -/
def macroStep {P : ℕ} (F : NaturalAffineCollatz P) (K N_max y : ℕ) : ℕ :=
  (runToSmallFuel F K N_max (F.eval y) (F.eval y)).2

def macroHit {P : ℕ} (F : NaturalAffineCollatz P) (K N_max y : ℕ) : Bool :=
  (y == 1) || (runToSmallFuel F K N_max (F.eval y) (F.eval y)).1

def decideSmallLoop {P : ℕ} (F : NaturalAffineCollatz P) (K N_max : ℕ) :
    ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, y =>
    if y == 1 then true
    else
      let res := runToSmallFuel F K N_max (F.eval y) (F.eval y)
      if res.1 then true
      else decideSmallLoop F K N_max fuel res.2

/-- Decidable procedure for `reachesOne F n` under `K`-step subcritical contraction. -/
def decideTotalReachesOne {P : ℕ} (F : NaturalAffineCollatz P) (K N_max n : ℕ) : Bool :=
  let res := runToSmallFuel F K N_max n n
  if res.1 then true
  else decideSmallLoop F K N_max (N_max + 1) res.2

private theorem runToSmallFuel_spec {P : ℕ} (F : NaturalAffineCollatz P) {K N_max : ℕ}
    (hDesc : ∀ m, N_max < m → F.eval^[K] m < m) :
    ∀ fuel n, n ≤ fuel →
      ∃ t : ℕ,
        (runToSmallFuel F K N_max fuel n).2 ≤ N_max ∧
        F.eval^[t] n = (runToSmallFuel F K N_max fuel n).2 ∧
        ((runToSmallFuel F K N_max fuel n).1 = true ↔ ∃ r ≤ t, F.eval^[r] n = 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro n hn
    have hn0 : n = 0 := by omega
    subst hn0
    refine ⟨0, by simp [runToSmallFuel], by simp [runToSmallFuel], ?_⟩
    simp [runToSmallFuel]
  | succ fuel ih =>
    intro n hn
    simp only [runToSmallFuel]
    split_ifs with hle
    · refine ⟨0, hle, rfl, ?_⟩
      simp only [beq_iff_eq]
      constructor
      · intro h; exact ⟨0, le_rfl, h⟩
      · rintro ⟨r, hr, h1⟩
        have hr0 : r = 0 := by omega
        subst hr0
        exact h1
    · have hgt : N_max < n := Nat.lt_of_not_le hle
      have hlt : F.eval^[K] n < n := hDesc n hgt
      have hle_fuel : F.eval^[K] n ≤ fuel := by omega
      obtain ⟨t', ht'_le, ht'_eq, ht'_hit⟩ := ih (F.eval^[K] n) hle_fuel
      refine ⟨K + t', ht'_le, ?_, ?_⟩
      · rw [Nat.add_comm K t', Function.iterate_add_apply, ht'_eq]
      · simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, beq_iff_eq]
        constructor
        · rintro (⟨j, hj, h1⟩ | hres)
          · exact ⟨j, by omega, h1⟩
          · obtain ⟨r', hr', h1⟩ := ht'_hit.mp hres
            refine ⟨K + r', by omega, ?_⟩
            rw [Nat.add_comm K r', Function.iterate_add_apply]
            exact h1
        · rintro ⟨r, hr, h1⟩
          rcases Nat.lt_or_ge r K with hrK | hKr
          · exact Or.inl ⟨r, hrK, h1⟩
          · refine Or.inr (ht'_hit.mpr ⟨r - K, by omega, ?_⟩)
            have hadd : r = (r - K) + K := by omega
            rw [hadd, Function.iterate_add_apply] at h1
            exact h1

private theorem macroStep_spec {P : ℕ} (F : NaturalAffineCollatz P) {K N_max : ℕ}
    (hDesc : ∀ m, N_max < m → F.eval^[K] m < m) (y : ℕ) :
    ∃ s : ℕ, 1 ≤ s ∧
      macroStep F K N_max y ≤ N_max ∧
      F.eval^[s] y = macroStep F K N_max y ∧
      (macroHit F K N_max y = true ↔ ∃ r ≤ s, F.eval^[r] y = 1) := by
  obtain ⟨t, ht_le, ht_eq, ht_hit⟩ :=
    runToSmallFuel_spec F hDesc (F.eval y) (F.eval y) le_rfl
  refine ⟨1 + t, by omega, ht_le, ?_, ?_⟩
  · rw [Nat.add_comm 1 t, Function.iterate_add_apply, Function.iterate_one]
    exact ht_eq
  · simp only [macroHit, Bool.or_eq_true, beq_iff_eq]
    constructor
    · rintro (hy1 | hres)
      · exact ⟨0, Nat.zero_le _, by simpa using hy1⟩
      · obtain ⟨r', hr', h1⟩ := ht_hit.mp hres
        refine ⟨1 + r', by omega, ?_⟩
        rw [Nat.add_comm 1 r', Function.iterate_add_apply, Function.iterate_one]
        exact h1
    · rintro ⟨r, hr, h1⟩
      cases r with
      | zero => exact Or.inl (by simpa using h1)
      | succ r' =>
        refine Or.inr (ht_hit.mpr ⟨r', by omega, ?_⟩)
        rw [Function.iterate_succ_apply] at h1
        exact h1

private theorem decideSmallLoop_iff {P : ℕ} (F : NaturalAffineCollatz P) (K N_max : ℕ) :
    ∀ fuel y, decideSmallLoop F K N_max fuel y = true ↔
      ∃ i < fuel, macroHit F K N_max ((macroStep F K N_max)^[i] y) = true := by
  intro fuel
  induction fuel with
  | zero => intro y; simp [decideSmallLoop]
  | succ fuel ih =>
    intro y
    simp only [decideSmallLoop]
    split_ifs with hy1 hres
    · constructor
      · intro _; exact ⟨0, Nat.zero_lt_succ fuel, by simp [macroHit, hy1]⟩
      · intro _; rfl
    · constructor
      · intro _; exact ⟨0, Nat.zero_lt_succ fuel, by simp [macroHit, hres]⟩
      · intro _; rfl
    · have hnotHit : macroHit F K N_max y = false := by
        simp [macroHit, hy1, hres]
      change F.decideSmallLoop K N_max fuel (F.macroStep K N_max y) = true ↔ _
      rw [ih (macroStep F K N_max y)]
      constructor
      · rintro ⟨i, hi, hit⟩
        refine ⟨i + 1, by omega, ?_⟩
        rw [Function.iterate_succ_apply]
        exact hit
      · rintro ⟨i, hi, hit⟩
        cases i with
        | zero =>
          simp only [Function.iterate_zero_apply] at hit
          rw [hnotHit] at hit
          contradiction
        | succ i' =>
          refine ⟨i', by omega, ?_⟩
          rw [Function.iterate_succ_apply] at hit
          exact hit

private theorem iterate_periodic_from_cycle {α : Type*} (f : α → α) (x : α) (s d : ℕ)
    (_hd : 1 ≤ d) (hcyc : f^[d] (f^[s] x) = f^[s] x) :
    ∀ u : ℕ, f^[s + u] x = f^[s + u % d] x := by
  have hmul : ∀ q : ℕ, f^[d * q] (f^[s] x) = f^[s] x := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, Nat.add_comm (d * q) d, Function.iterate_add_apply, ih, hcyc]
  intro u
  have hu : u = d * (u / d) + u % d := (Nat.div_add_mod u d).symm
  calc
    f^[s + u] x = f^[u] (f^[s] x) := by rw [Nat.add_comm s u, Function.iterate_add_apply]
    _ = f^[d * (u / d) + u % d] (f^[s] x) := by rw [← hu]
    _ = f^[u % d] (f^[d * (u / d)] (f^[s] x)) := by
        rw [Nat.add_comm (d * (u / d)) (u % d), Function.iterate_add_apply]
    _ = f^[u % d] (f^[s] x) := by rw [hmul]
    _ = f^[s + u % d] x := by rw [Nat.add_comm s (u % d), Function.iterate_add_apply]

theorem decideTotalReachesOne_iff_reaches_one_of_descent {P : ℕ} (F : NaturalAffineCollatz P)
    {K N_max : ℕ} (hDesc : ∀ m, N_max < m → F.eval^[K] m < m) (n : ℕ) :
    decideTotalReachesOne F K N_max n = true ↔ F.reachesOne n := by
  obtain ⟨t0, hy0_le, hy0_eq, hy0_hit⟩ := runToSmallFuel_spec F hDesc n n le_rfl
  let y0 := (runToSmallFuel F K N_max n n).2
  change y0 ≤ N_max at hy0_le
  change F.eval^[t0] n = y0 at hy0_eq
  -- Build macro-step sequences `seqY` and `seqS` starting from `y0`.
  let sFun : ℕ → ℕ := fun y => Classical.choose (macroStep_spec F hDesc y)
  have hsFun_spec : ∀ y,
      1 ≤ sFun y ∧
      macroStep F K N_max y ≤ N_max ∧
      F.eval^[sFun y] y = macroStep F K N_max y ∧
      (macroHit F K N_max y = true ↔ ∃ r ≤ sFun y, F.eval^[r] y = 1) :=
    fun y => Classical.choose_spec (macroStep_spec F hDesc y)
  let seqY : ℕ → ℕ := fun i => (macroStep F K N_max)^[i] y0
  let seqS : ℕ → ℕ := Nat.rec 0 (fun i acc => acc + sFun (seqY i))
  have hseq_le : ∀ i, seqY i ≤ N_max := by
    intro i
    induction i with
    | zero => exact hy0_le
    | succ i _ =>
      dsimp only [seqY]
      rw [Function.iterate_succ_apply']
      exact (hsFun_spec _).2.1
  have hseq_eval : ∀ i, F.eval^[seqS i] y0 = seqY i := by
    intro i
    induction i with
    | zero => simp [seqS, seqY]
    | succ i ih =>
      dsimp only [seqS]
      rw [Nat.add_comm (seqS i), Function.iterate_add_apply, ih]
      dsimp only [seqY]
      rw [Function.iterate_succ_apply']
      exact (hsFun_spec (seqY i)).2.2.1
  have hseqS_strict : ∀ i, seqS i < seqS (i + 1) := by
    intro i
    dsimp only [seqS]
    have h1 := (hsFun_spec (seqY i)).1
    omega
  have hseqS_mono : ∀ {i j}, i ≤ j → seqS i ≤ seqS j := by
    intro i j hij
    induction hij with
    | refl => exact le_rfl
    | step _ ih => exact le_trans ih (Nat.le_of_lt (hseqS_strict _))
  have hseqS_lt : ∀ {i j}, i < j → seqS i < seqS j := by
    intro i j hij
    exact lt_of_lt_of_le (hseqS_strict i) (hseqS_mono hij)
  constructor
  · intro hdec
    dsimp only [decideTotalReachesOne] at hdec
    cases hres : (F.runToSmallFuel K N_max n n).1
    · simp only [hres, Bool.false_eq_true, ↓reduceIte] at hdec
      obtain ⟨i, _, hi⟩ := (decideSmallLoop_iff F K N_max (N_max + 1) y0).mp hdec
      obtain ⟨r, _, hr1⟩ := ((hsFun_spec (seqY i)).2.2.2).mp hi
      refine ⟨t0 + seqS i + r, ?_⟩
      rw [Nat.add_assoc t0, Nat.add_comm t0, Function.iterate_add_apply, hy0_eq,
          Nat.add_comm (seqS i) r, Function.iterate_add_apply, hseq_eval i]
      exact hr1
    · obtain ⟨r, _, h1⟩ := hy0_hit.mp hres
      exact ⟨r, h1⟩
  · rintro ⟨T, hT⟩
    dsimp only [decideTotalReachesOne]
    cases hres : (F.runToSmallFuel K N_max n n).1
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [decideSmallLoop_iff]
      have hT_gt : t0 < T := by
        by_contra hle
        push Not at hle
        have := hy0_hit.mpr ⟨T, hle, hT⟩
        rw [this] at hres
        contradiction
      let T' := T - t0
      have hT' : F.eval^[T'] y0 = 1 := by
        have hadd : T = T' + t0 := by omega
        rw [hadd, Function.iterate_add_apply, hy0_eq] at hT
        exact hT
      -- Pigeonhole on `i ∈ Fin (N_max + 2)` mapped to `Fin (N_max + 1)` via `seqY i`.
      let g : Fin (N_max + 2) → Fin (N_max + 1) :=
        fun i => ⟨seqY i.1, Nat.lt_succ_of_le (hseq_le i.1)⟩
      have hcard : Fintype.card (Fin (N_max + 1)) < Fintype.card (Fin (N_max + 2)) := by
        simp
      obtain ⟨a, b, hab_ne, hgab⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard
      have hval_eq : seqY a.1 = seqY b.1 := congrArg Fin.val hgab
      have ha_ne_b : a.1 ≠ b.1 := Fin.val_ne_of_ne hab_ne
      -- WLOG `i < j ≤ N_max + 1`.
      obtain ⟨i, j, hij, hj_le, hy_eq⟩ :
          ∃ i j, i < j ∧ j ≤ N_max + 1 ∧ seqY i = seqY j := by
        rcases Nat.lt_or_gt_of_ne ha_ne_b with hlt | hgt
        · exact ⟨a.1, b.1, hlt, Nat.le_of_lt_succ b.2, hval_eq⟩
        · exact ⟨b.1, a.1, hgt, Nat.le_of_lt_succ a.2, hval_eq.symm⟩
      have hd_pos : 1 ≤ seqS j - seqS i := by
        have := hseqS_lt hij
        omega
      have hcyc : F.eval^[seqS j - seqS i] (F.eval^[seqS i] y0) = F.eval^[seqS i] y0 := by
        have hadd : seqS j = (seqS j - seqS i) + seqS i := by omega
        rw [← Function.iterate_add_apply, ← hadd, hseq_eval j, ← hy_eq, hseq_eval i]
      -- Find `T'' ≤ seqS (N_max + 1)` with `F.eval^[T''] y0 = 1`.
      obtain ⟨T'', hT''_le, hT''_eq⟩ :
          ∃ T'', T'' ≤ seqS (N_max + 1) ∧ F.eval^[T''] y0 = 1 := by
        rcases le_or_gt T' (seqS (N_max + 1)) with hle | hgt
        · exact ⟨T', hle, hT'⟩
        · have hSi_le_SN : seqS i ≤ seqS (N_max + 1) :=
            hseqS_mono (Nat.le_trans (Nat.le_of_lt hij) hj_le)
          have hSi_le_T' : seqS i ≤ T' := le_trans hSi_le_SN (le_of_lt hgt)
          let u := T' - seqS i
          let d := seqS j - seqS i
          have hper := iterate_periodic_from_cycle F.eval y0 (seqS i) d hd_pos hcyc u
          have hTu : seqS i + u = T' := by omega
          rw [hTu, hT'] at hper
          have hrem_lt : u % d < d := Nat.mod_lt u hd_pos
          have hbound : seqS i + u % d ≤ seqS (N_max + 1) := by
            have hSj_le : seqS j ≤ seqS (N_max + 1) := hseqS_mono hj_le
            omega
          exact ⟨seqS i + u % d, hbound, hper.symm⟩
      -- Locate `T''` in some interval `[seqS k, seqS (k + 1)]` with `k < N_max + 1`.
      have hinterval : ∀ m : ℕ, ∀ t ≤ seqS m, t = 0 ∨ ∃ k < m, seqS k ≤ t ∧ t ≤ seqS (k + 1) := by
        intro m
        induction m with
        | zero =>
          intro t ht
          have ht0 : t = 0 := by simp [seqS] at ht; omega
          exact Or.inl ht0
        | succ m ih =>
          intro t ht
          rcases le_or_gt t (seqS m) with hle | hgt
          · rcases ih t hle with rfl | ⟨k, hk, h1, h2⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨k, Nat.lt_succ_of_lt hk, h1, h2⟩
          · exact Or.inr ⟨m, Nat.lt_succ_self m, le_of_lt hgt, ht⟩
      rcases hinterval (N_max + 1) T'' hT''_le with h0 | ⟨k, hk_lt, hk_le1, hk_le2⟩
      · refine ⟨0, Nat.zero_lt_succ N_max, ?_⟩
        simp only [Function.iterate_zero_apply, macroHit, Bool.or_eq_true, beq_iff_eq]
        have hy0_one : y0 = 1 := by simpa [h0] using hT''_eq
        exact Or.inl hy0_one
      · refine ⟨k, hk_lt, ?_⟩
        apply (hsFun_spec (seqY k)).2.2.2.mpr
        have hstepS : seqS (k + 1) = seqS k + sFun (seqY k) := rfl
        rw [hstepS] at hk_le2
        refine ⟨T'' - seqS k, by omega, ?_⟩
        have hadd : T'' = (T'' - seqS k) + seqS k := by omega
        rw [← hseq_eval k, ← Function.iterate_add_apply, ← hadd]
        exact hT''_eq
    · simp

theorem decideTotalReachesOne_iff_reaches_one {P : ℕ} (F : NaturalAffineCollatz P)
    {K N_max : ℕ} (hSub : F.IsSubcritical K)
    (hBound : ∀ r : ℕ, r < P ^ K → iterAdd F K r ≤ N_max) (n : ℕ) :
    decideTotalReachesOne F K N_max n = true ↔ F.reachesOne n :=
  decideTotalReachesOne_iff_reaches_one_of_descent F (iter_lt_self_of_bound F hSub hBound) n

theorem decideTotalReachesOne_threshold_iff {P : ℕ} (F : NaturalAffineCollatz P)
    {K : ℕ} (hSub : F.IsSubcritical K) (n : ℕ) :
    decideTotalReachesOne F K (contractionThreshold F K) n = true ↔ F.reachesOne n :=
  decideTotalReachesOne_iff_reaches_one_of_descent F (subcritical_threshold_exists F hSub) n

end NaturalAffineCollatz

/-! ### Concrete Non-Trivial `P = 4, K = 2` Subcritical System & `> 2^27` Witness -/

def sampleP4Rules : Fin 4 → AffineRule
  | 0 => ⟨1, 4⟩
  | 1 => ⟨6, 2⟩
  | 2 => ⟨1, 2⟩
  | 3 => ⟨2, 2⟩

def sampleP4 : NaturalAffineCollatz 4 where
  hP := by omega
  rules := sampleP4Rules
  dvd := by
    intro r
    fin_cases r <;> decide

theorem sampleP4_nontrivial :
    (∀ r : Fin 4, sampleP4.b r ≠ 0) ∧
    (∃ r : Fin 4, 4 < sampleP4.a r) ∧
    (∃ r : Fin 4, sampleP4.a r < 4) := by
  refine ⟨?_, ⟨1, by decide⟩, ⟨0, by decide⟩⟩
  intro r
  fin_cases r <;> decide

theorem sampleP4_subcritical_K2 : sampleP4.IsSubcritical 2 := by
  refine ⟨by omega, ?_⟩
  intro r hr
  interval_cases r <;> decide

theorem sampleP4_iterAdd_le_32 :
    ∀ r : ℕ, r < 4 ^ 2 → NaturalAffineCollatz.iterAdd sampleP4 2 r ≤ 32 := by
  intro r hr
  interval_cases r <;> decide

theorem sampleP4_witness_2pow28_plus_3 :
    NaturalAffineCollatz.decideTotalReachesOne sampleP4 2 32 (2 ^ 28 + 3) = true ∧
    sampleP4.reachesOne (2 ^ 28 + 3) := by
  have hdec : NaturalAffineCollatz.decideTotalReachesOne sampleP4 2 32 (2 ^ 28 + 3) = true := by
    decide
  refine ⟨hdec, ?_⟩
  exact (NaturalAffineCollatz.decideTotalReachesOne_iff_reaches_one sampleP4
    sampleP4_subcritical_K2 sampleP4_iterAdd_le_32 (2 ^ 28 + 3)).mp hdec

/-! ## Part 3: Total Natural-Valued Minsky Simulation & Undecidability Boundary -/

/-- Prime state tags `statePrime i = p_{i+2} ≥ 5`, automatically coprime to `2`, `3`, and each other. -/
noncomputable def statePrime (i : ℕ) : ℕ :=
  Nat.nth Nat.Prime (i + 2)

theorem statePrime_prime (i : ℕ) : Nat.Prime (statePrime i) :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (i + 2)

theorem statePrime_strictMono : StrictMono statePrime :=
  fun _ _ h => Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)

theorem statePrime_zero : statePrime 0 = 5 := by
  have h2 : Nat.nth Nat.Prime 2 = 5 := Nat.nth_prime_two_eq_five
  simp [statePrime]

theorem statePrime_ge_five (i : ℕ) : 5 ≤ statePrime i := by
  rcases Nat.eq_or_lt_of_le (Nat.zero_le i) with rfl | hi
  · rw [statePrime_zero]
  · have := statePrime_strictMono hi
    rw [statePrime_zero] at this
    omega

theorem statePrime_valid (numStates : ℕ) : CollatzLean.ValidStateTags numStates statePrime := by
  constructor
  · intro s _
    have hp := statePrime_prime s
    have h5 := statePrime_ge_five s
    refine ⟨by omega, ?_, ?_⟩
    · exact (hp.coprime_iff_not_dvd).mpr (fun hdvd => by
        have hle := Nat.le_of_dvd (by decide) hdvd
        omega)
    · exact (hp.coprime_iff_not_dvd).mpr (fun hdvd => by
        have hle := Nat.le_of_dvd (by decide) hdvd
        omega)
  · intro s1 s2 _ _ hne
    have hp1 := statePrime_prime s1
    have hp2 := statePrime_prime s2
    have hne_p : statePrime s1 ≠ statePrime s2 := fun heq =>
      hne (statePrime_strictMono.injective heq)
    exact (hp1.coprime_iff_not_dvd).mpr (fun hdvd => by
      rcases (hp2.eq_one_or_self_of_dvd (statePrime s1) hdvd) with h1 | heq
      · have := hp1.two_le; omega
      · exact hne_p heq)

/-- Total modulus `P ≥ 2` accommodating every FRACTRAN denominator in `fp`. -/
def fractranMod (fp : CollatzLean.FractranProg) : ℕ :=
  max 2 (CollatzLean.denomProd fp)

theorem two_le_fractranMod (fp : CollatzLean.FractranProg) : 2 ≤ fractranMod fp :=
  le_max_left _ _

theorem denomProd_dvd_fractranMod (fp : CollatzLean.FractranProg) :
    CollatzLean.denomProd fp ∣ fractranMod fp := by
  unfold fractranMod
  rcases le_or_gt 2 (CollatzLean.denomProd fp) with h | h
  · rw [max_eq_right h]
  · have hpos := CollatzLean.denomProd_pos fp
    have h1 : CollatzLean.denomProd fp = 1 := by omega
    rw [max_eq_left (by omega), h1]
    exact one_dvd 2

private theorem matchingRule_spec :
    ∀ (fp : CollatzLean.FractranProg) (n num den : ℕ),
      CollatzLean.matchingRule fp n = some (num, den) →
      1 ≤ den ∧ den ∣ n ∧ den ∣ CollatzLean.denomProd fp := by
  intro fp
  induction fp with
  | nil =>
    intro n num den h
    simp [CollatzLean.matchingRule] at h
  | cons hd rest ih =>
    rcases hd with ⟨num', den'⟩
    intro n num den h
    simp only [CollatzLean.matchingRule] at h
    split at h
    · rename_i hcond
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩
      refine ⟨hcond.1, hcond.2, ?_⟩
      simp only [CollatzLean.denomProd, hcond.1, ↓reduceIte]
      exact dvd_mul_right den' _
    · obtain ⟨h1, hdvd_n, hdvd_rest⟩ := ih n num den h
      refine ⟨h1, hdvd_n, ?_⟩
      simp only [CollatzLean.denomProd]
      exact dvd_mul_of_dvd_right hdvd_rest _

/-- Compiles any `FractranProg` into a **total** `NaturalAffineCollatz (fractranMod fp)` map
    that agrees with `fractranStep fp n` wherever a rule matches and acts as the identity `n ↦ n`
    (`a = P, b = 0`) on all unused residue classes. -/
def fractranToTotalAffine (fp : CollatzLean.FractranProg) :
    NaturalAffineCollatz (fractranMod fp) where
  hP := two_le_fractranMod fp
  rules r :=
    match CollatzLean.matchingRule fp r.1 with
    | some (num, den) => ⟨(fractranMod fp / den) * num, 0⟩
    | none => ⟨fractranMod fp, 0⟩
  dvd r := by
    cases hmatch : CollatzLean.matchingRule fp r.1 with
    | none =>
      simp
    | some rule =>
      rcases rule with ⟨num, den⟩
      obtain ⟨_, hdvd_r, hdvd_dp⟩ := matchingRule_spec fp r.1 num den hmatch
      have hdvd_P : den ∣ fractranMod fp := dvd_trans hdvd_dp (denomProd_dvd_fractranMod fp)
      rcases hdvd_r with ⟨k, hk⟩
      rcases hdvd_P with ⟨q, hq⟩
      have hdiv_eq : fractranMod fp / den = q := by
        have hpos_den : 0 < den := (matchingRule_spec fp r.1 num den hmatch).1
        rw [hq, Nat.mul_div_cancel_left q hpos_den]
      refine ⟨num * k, ?_⟩
      simp only [Nat.add_zero, hdiv_eq, hk]
      have : q * num * (den * k) = den * q * (num * k) := by ring
      rw [this, ← hq]

theorem fractranToTotalAffine_eval (fp : CollatzLean.FractranProg) (n : ℕ) :
    (fractranToTotalAffine fp).eval n = (CollatzLean.fractranStep fp n).getD n := by
  let P := fractranMod fp
  have hP_pos : 0 < P := Nat.lt_of_lt_of_le (by omega) (two_le_fractranMod fp)
  let F := fractranToTotalAffine fp
  let r := F.residue n
  have hmod_dp : n % CollatzLean.denomProd fp = r.1 % CollatzLean.denomProd fp := by
    change n % CollatzLean.denomProd fp = (n % P) % CollatzLean.denomProd fp
    exact (Nat.mod_mod_of_dvd n (denomProd_dvd_fractranMod fp)).symm
  have hmatch_eq :
      CollatzLean.matchingRule fp n = CollatzLean.matchingRule fp r.1 :=
    CollatzLean.fractran_rule_depends_only_on_mod fp n r.1 hmod_dp
  unfold CollatzLean.fractranStep
  rw [hmatch_eq]
  apply Nat.eq_of_mul_eq_mul_left hP_pos
  rw [F.eval_exact_mul n]
  change (F.rules r).a * n + (F.rules r).b =
    P * (match CollatzLean.matchingRule fp r.1 with
         | some (num, den) => some (n / den * num)
         | none => none).getD n
  change (match CollatzLean.matchingRule fp r.1 with
          | some (num, den) => ⟨P / den * num, 0⟩
          | none => ⟨P, 0⟩ : AffineRule).a * n +
         (match CollatzLean.matchingRule fp r.1 with
          | some (num, den) => ⟨P / den * num, 0⟩
          | none => ⟨P, 0⟩ : AffineRule).b = _
  cases hmatch : CollatzLean.matchingRule fp r.1 with
  | none =>
    simp [Option.getD]
  | some rule =>
    rcases rule with ⟨num, den⟩
    obtain ⟨hden_pos, _, hdvd_dp⟩ :=
      matchingRule_spec fp r.1 num den hmatch
    have hdvd_P : den ∣ P := dvd_trans hdvd_dp (denomProd_dvd_fractranMod fp)
    have hdvd_n : den ∣ n := by
      have hmatch_n : CollatzLean.matchingRule fp n = some (num, den) := hmatch_eq.trans hmatch
      exact (matchingRule_spec fp n num den hmatch_n).2.1
    simp only [Option.getD, Nat.add_zero]
    rcases hdvd_P with ⟨q, hq⟩
    rcases hdvd_n with ⟨k, hk⟩
    have hdiv_P : P / den = q := by
      rw [hq, Nat.mul_div_cancel_left q hden_pos]
    have hdiv_n : n / den = k := by
      rw [hk, Nat.mul_div_cancel_left k hden_pos]
    rw [hdiv_P, hdiv_n, hk, hq]
    ring

/-- Draining gadget for halting state `s`: decrements `r0` via `(tag s, 2 * tag s)`,
    decrements `r1` via `(tag s, 3 * tag s)`, and maps `tag s = encodeCfg tag (s, 0, 0)` to `1`. -/
def drainInstr (tag : ℕ → ℕ) (s : ℕ) : CollatzLean.MinskyInstr → CollatzLean.FractranProg
  | .halt => [(tag s, 2 * tag s), (tag s, 3 * tag s), (1, tag s)]
  | _ => []

def drainRange (tag : ℕ → ℕ) (prog : ℕ → CollatzLean.MinskyInstr) :
    ℕ → CollatzLean.FractranProg
  | 0 => []
  | m + 1 => drainRange tag prog m ++ drainInstr tag m (prog m)

def compileMinskyTotalProg (tag : ℕ → ℕ) (prog : ℕ → CollatzLean.MinskyInstr)
    (numStates : ℕ) : CollatzLean.FractranProg :=
  CollatzLean.compileRange tag prog numStates ++ drainRange tag prog numStates

noncomputable def compileMinskyToAffine (tag : ℕ → ℕ) (prog : ℕ → CollatzLean.MinskyInstr)
    (numStates : ℕ) :
    NaturalAffineCollatz (fractranMod (compileMinskyTotalProg tag prog numStates)) :=
  fractranToTotalAffine (compileMinskyTotalProg tag prog numStates)

def MinskyHalts (prog : ℕ → CollatzLean.MinskyInstr) (cfg : ℕ × ℕ × ℕ) : Prop :=
  ∃ t : ℕ, ∃ cfg' : ℕ × ℕ × ℕ,
    CollatzLean.iterMinskyOpt t prog cfg = some cfg' ∧ prog cfg'.1 = .halt

private theorem matchingRule_append_none_local (p1 p2 : CollatzLean.FractranProg) (n : ℕ)
    (h : CollatzLean.matchingRule p1 n = none) :
    CollatzLean.matchingRule (p1 ++ p2) n = CollatzLean.matchingRule p2 n := by
  induction p1 with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨num, den⟩
    simp only [CollatzLean.matchingRule] at h
    split at h
    · contradiction
    · simp only [List.cons_append, CollatzLean.matchingRule]
      split
      · contradiction
      · exact ih h

private theorem matchingRule_append_some_local (p1 p2 : CollatzLean.FractranProg) (n : ℕ)
    (r : ℕ × ℕ) (h : CollatzLean.matchingRule p1 n = some r) :
    CollatzLean.matchingRule (p1 ++ p2) n = some r := by
  induction p1 with
  | nil => simp [CollatzLean.matchingRule] at h
  | cons hd tl ih =>
    rcases hd with ⟨num, den⟩
    simp only [CollatzLean.matchingRule] at h
    split at h
    · simp only [List.cons_append, CollatzLean.matchingRule]
      split
      · exact h
      · contradiction
    · simp only [List.cons_append, CollatzLean.matchingRule]
      split
      · contradiction
      · exact ih h

private theorem coprime_not_dvd_gt_one_local {a b : ℕ} (ha : 2 ≤ a) (hcop : a.Coprime b) :
    ¬ (a ∣ b) := by
  intro hdvd
  have hgcd : a ∣ Nat.gcd a b := Nat.dvd_gcd (dvd_refl a) hdvd
  rw [hcop] at hgcd
  have hle : a ≤ 1 := Nat.le_of_dvd (by omega) hgcd
  omega

private theorem three_pow_mod_two_local (r : ℕ) : 3 ^ r % 2 = 1 := by
  induction r with
  | zero => decide
  | succ r ih => rw [pow_succ]; omega

private theorem two_pow_mod_three_ne_zero_local (r : ℕ) : 2 ^ r % 3 ≠ 0 := by
  induction r with
  | zero => decide
  | succ r ih => rw [pow_succ]; omega

private theorem drainInstr_skips_other_state (numStates : ℕ) (tag : ℕ → ℕ)
    (hvalid : CollatzLean.ValidStateTags numStates tag) (s1 s r0 r1 : ℕ)
    (hs1 : s1 < numStates) (hs : s < numStates) (hne : s1 ≠ s)
    (instr : CollatzLean.MinskyInstr) :
    CollatzLean.matchingRule (drainInstr tag s1 instr)
      (CollatzLean.encodeCfg tag (s, r0, r1)) = none := by
  have ht1 := hvalid.1 s1 hs1
  have hcop_s : (tag s1).Coprime (tag s) := hvalid.2 s1 s hs1 hs hne
  have hcop_enc : (tag s1).Coprime (CollatzLean.encodeCfg tag (s, r0, r1)) := by
    unfold CollatzLean.encodeCfg
    dsimp only
    rw [mul_assoc]
    apply Nat.Coprime.mul_right hcop_s
    apply Nat.Coprime.mul_right
    · exact Nat.Coprime.pow_right r0 ht1.2.1
    · exact Nat.Coprime.pow_right r1 ht1.2.2
  have hnot_dvd : ¬ (tag s1 ∣ CollatzLean.encodeCfg tag (s, r0, r1)) :=
    coprime_not_dvd_gt_one_local ht1.1 hcop_enc
  have hnot_2 : ¬ (2 * tag s1 ∣ CollatzLean.encodeCfg tag (s, r0, r1)) := fun h2 =>
    hnot_dvd (dvd_trans ⟨2, by rw [mul_comm]⟩ h2)
  have hnot_3 : ¬ (3 * tag s1 ∣ CollatzLean.encodeCfg tag (s, r0, r1)) := fun h3 =>
    hnot_dvd (dvd_trans ⟨3, by rw [mul_comm]⟩ h3)
  cases instr <;> simp [drainInstr, CollatzLean.matchingRule, hnot_dvd, hnot_2, hnot_3]

private def drainStepTarget (tag : ℕ → ℕ) (s r0 r1 : ℕ) : ℕ :=
  match r0, r1 with
  | c + 1, _ => CollatzLean.encodeCfg tag (s, c, r1)
  | 0, c + 1 => CollatzLean.encodeCfg tag (s, 0, c)
  | 0, 0 => 1

private theorem drainInstr_halt_step (numStates : ℕ) (tag : ℕ → ℕ)
    (hvalid : CollatzLean.ValidStateTags numStates tag) (s r0 r1 : ℕ)
    (hs : s < numStates) :
    CollatzLean.matchingRule (drainInstr tag s .halt)
      (CollatzLean.encodeCfg tag (s, r0, r1)) =
      match r0, r1 with
      | _ + 1, _ => some (tag s, 2 * tag s)
      | 0, _ + 1 => some (tag s, 3 * tag s)
      | 0, 0 => some (1, tag s) := by
  have hts : 2 ≤ tag s := (hvalid.1 s hs).1
  have hts1 : 1 ≤ tag s := by omega
  have hdvd_ts : tag s ∣ CollatzLean.encodeCfg tag (s, r0, r1) := by
    refine ⟨2 ^ r0 * 3 ^ r1, ?_⟩
    simp [CollatzLean.encodeCfg, mul_assoc]
  cases r0 with
  | succ c =>
    have hdvd2 : 2 * tag s ∣ CollatzLean.encodeCfg tag (s, c + 1, r1) := by
      refine ⟨2 ^ c * 3 ^ r1, ?_⟩
      dsimp only [CollatzLean.encodeCfg]
      rw [pow_succ]
      ring
    simp [drainInstr, CollatzLean.matchingRule, show 1 ≤ 2 * tag s by omega, hdvd2]
  | zero =>
    have hnot2 : ¬ (2 * tag s ∣ CollatzLean.encodeCfg tag (s, 0, r1)) := by
      intro ⟨q, hq⟩
      simp only [CollatzLean.encodeCfg, pow_zero, mul_one] at hq
      have hmul : tag s * 3 ^ r1 = tag s * (2 * q) := by
        rw [hq]
        ring
      have h3 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < tag s) hmul
      have hmod := three_pow_mod_two_local r1
      omega
    cases r1 with
    | succ c =>
      have hdvd3 : 3 * tag s ∣ CollatzLean.encodeCfg tag (s, 0, c + 1) := by
        refine ⟨3 ^ c, ?_⟩
        dsimp only [CollatzLean.encodeCfg]
        rw [pow_zero, mul_one, pow_succ]
        ring
      simp [drainInstr, CollatzLean.matchingRule, show 1 ≤ 2 * tag s by omega,
        show 1 ≤ 3 * tag s by omega, hnot2, hdvd3]
    | zero =>
      have hnot3 : ¬ (3 * tag s ∣ CollatzLean.encodeCfg tag (s, 0, 0)) := by
        intro ⟨q, hq⟩
        simp only [CollatzLean.encodeCfg, pow_zero, mul_one] at hq
        have hmul : tag s * 1 = tag s * (3 * q) := by
          conv_lhs => rw [mul_one, hq]
          ring
        have h1 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < tag s) hmul
        omega
      simp [drainInstr, CollatzLean.matchingRule, show 1 ≤ 2 * tag s by omega,
        show 1 ≤ 3 * tag s by omega, hts1, hnot2, hnot3, hdvd_ts]

private theorem matchingRule_drainRange (numStates : ℕ) (tag : ℕ → ℕ)
    (prog : ℕ → CollatzLean.MinskyInstr)
    (hvalid : CollatzLean.ValidStateTags numStates tag) :
    ∀ K, K ≤ numStates → ∀ s r0 r1, s < numStates → prog s = .halt →
      CollatzLean.matchingRule (drainRange tag prog K)
        (CollatzLean.encodeCfg tag (s, r0, r1)) =
        if s < K then
          match r0, r1 with
          | _ + 1, _ => some (tag s, 2 * tag s)
          | 0, _ + 1 => some (tag s, 3 * tag s)
          | 0, 0 => some (1, tag s)
        else none := by
  intro K
  induction K with
  | zero => intro _ s r0 r1 _ _; simp [drainRange, CollatzLean.matchingRule]
  | succ K ih =>
    intro hK s r0 r1 hs hhalt
    have ih' := ih (by omega) s r0 r1 hs hhalt
    simp only [drainRange]
    rcases Nat.lt_or_ge s K with hlt | hge
    · have hlt' : s < K + 1 := by omega
      simp only [hlt, ↓reduceIte] at ih'
      simp only [hlt', ↓reduceIte]
      cases r0 with
      | succ c =>
        exact matchingRule_append_some_local _ _ _ _ ih'
      | zero =>
        cases r1 with
        | succ c => exact matchingRule_append_some_local _ _ _ _ ih'
        | zero => exact matchingRule_append_some_local _ _ _ _ ih'
    · have hs_not_lt : ¬ (s < K) := by omega
      simp only [hs_not_lt, ↓reduceIte] at ih'
      rw [matchingRule_append_none_local _ _ _ ih']
      cases Nat.eq_or_lt_of_le hge with
      | inl hKs =>
        rw [hKs, hhalt]
        simp only [← hKs, Nat.lt_succ_self, ↓reduceIte]
        exact drainInstr_halt_step numStates tag hvalid K r0 r1 (by omega)
      | inr hKlt =>
        have hnot' : ¬ (s < K + 1) := by omega
        simp only [hnot', ↓reduceIte]
        exact drainInstr_skips_other_state numStates tag hvalid K s r0 r1 (by omega) hs (by omega) (prog K)

private theorem active_step_simulates (numStates : ℕ) (tag : ℕ → ℕ)
    (prog : ℕ → CollatzLean.MinskyInstr)
    (hvalid : CollatzLean.ValidStateTags numStates tag)
    (cfg cfg' : ℕ × ℕ × ℕ) (hs : cfg.1 < numStates)
    (hstep : CollatzLean.minskyStep prog cfg = some cfg') :
    (compileMinskyToAffine tag prog numStates).eval (CollatzLean.encodeCfg tag cfg) =
      CollatzLean.encodeCfg tag cfg' := by
  unfold compileMinskyToAffine
  rw [fractranToTotalAffine_eval]
  have hsim := CollatzLean.compileMinsky_simulates_step numStates tag prog hvalid cfg hs
  rw [hstep] at hsim
  simp only [Option.map, CollatzLean.fractranStep] at hsim
  cases hmatch : CollatzLean.matchingRule (CollatzLean.compileRange tag prog numStates)
      (CollatzLean.encodeCfg tag cfg) with
  | none =>
    rw [hmatch] at hsim
    simp at hsim
  | some rule =>
    rw [hmatch] at hsim
    simp only [Option.some.injEq] at hsim
    unfold CollatzLean.fractranStep compileMinskyTotalProg
    rw [matchingRule_append_some_local _ _ _ rule hmatch]
    simp only [Option.getD_some]
    exact hsim

private theorem drain_step_simulates (numStates : ℕ) (tag : ℕ → ℕ)
    (prog : ℕ → CollatzLean.MinskyInstr)
    (hvalid : CollatzLean.ValidStateTags numStates tag)
    (s r0 r1 : ℕ) (hs : s < numStates) (hhalt : prog s = .halt) :
    (compileMinskyToAffine tag prog numStates).eval (CollatzLean.encodeCfg tag (s, r0, r1)) =
      drainStepTarget tag s r0 r1 := by
  unfold compileMinskyToAffine
  rw [fractranToTotalAffine_eval]
  have hsim := CollatzLean.compileMinsky_simulates_step numStates tag prog hvalid (s, r0, r1) hs
  have hminsky_none : CollatzLean.minskyStep prog (s, r0, r1) = none := by
    simp [CollatzLean.minskyStep, hhalt]
  rw [hminsky_none] at hsim
  simp only [Option.map, CollatzLean.fractranStep] at hsim
  have hcompile_none :
      CollatzLean.matchingRule (CollatzLean.compileRange tag prog numStates)
        (CollatzLean.encodeCfg tag (s, r0, r1)) = none := by
    cases hmatch : CollatzLean.matchingRule (CollatzLean.compileRange tag prog numStates)
        (CollatzLean.encodeCfg tag (s, r0, r1)) with
    | none => rfl
    | some _ => rw [hmatch] at hsim; simp at hsim
  unfold CollatzLean.fractranStep compileMinskyTotalProg
  rw [matchingRule_append_none_local _ _ _ hcompile_none]
  have hdrain := matchingRule_drainRange numStates tag prog hvalid numStates le_rfl s r0 r1 hs hhalt
  simp only [hs, ↓reduceIte] at hdrain
  rw [hdrain]
  have hts_pos : 0 < tag s := by have := (hvalid.1 s hs).1; omega
  cases r0 with
  | succ c =>
    simp only [Option.getD_some, drainStepTarget]
    have hnum : CollatzLean.encodeCfg tag (s, c + 1, r1) =
        (2 * tag s) * (2 ^ c * 3 ^ r1) := by
      dsimp only [CollatzLean.encodeCfg]
      rw [pow_succ]
      ring
    rw [hnum, Nat.mul_div_cancel_left _ (by omega)]
    dsimp only [CollatzLean.encodeCfg]
    ring
  | zero =>
    cases r1 with
    | succ c =>
      simp only [Option.getD_some, drainStepTarget]
      have hnum : CollatzLean.encodeCfg tag (s, 0, c + 1) =
          (3 * tag s) * (3 ^ c) := by
        dsimp only [CollatzLean.encodeCfg]
        rw [pow_zero, mul_one, pow_succ]
        ring
      rw [hnum, Nat.mul_div_cancel_left _ (by omega)]
      dsimp only [CollatzLean.encodeCfg]
      rw [pow_zero, mul_one]
      ring
    | zero =>
      simp only [Option.getD_some, drainStepTarget]
      have hnum : CollatzLean.encodeCfg tag (s, 0, 0) = tag s := by
        simp [CollatzLean.encodeCfg]
      rw [hnum, Nat.div_self hts_pos, one_mul]

private theorem drain_reaches_one (numStates : ℕ) (tag : ℕ → ℕ)
    (prog : ℕ → CollatzLean.MinskyInstr)
    (hvalid : CollatzLean.ValidStateTags numStates tag)
    (s r0 r1 : ℕ) (hs : s < numStates) (hhalt : prog s = .halt) :
    ((compileMinskyToAffine tag prog numStates).eval)^[r0 + r1 + 1]
      (CollatzLean.encodeCfg tag (s, r0, r1)) = 1 := by
  have hr0 : ∀ a,
      ((compileMinskyToAffine tag prog numStates).eval)^[a]
        (CollatzLean.encodeCfg tag (s, a, r1)) =
        CollatzLean.encodeCfg tag (s, 0, r1) := by
    intro a
    induction a with
    | zero => rfl
    | succ a ih =>
      rw [Function.iterate_succ_apply]
      rw [drain_step_simulates numStates tag prog hvalid s (a + 1) r1 hs hhalt]
      simpa [drainStepTarget] using ih
  have hr1 : ∀ b,
      ((compileMinskyToAffine tag prog numStates).eval)^[b]
        (CollatzLean.encodeCfg tag (s, 0, b)) =
        CollatzLean.encodeCfg tag (s, 0, 0) := by
    intro b
    induction b with
    | zero => rfl
    | succ b ih =>
      rw [Function.iterate_succ_apply]
      rw [drain_step_simulates numStates tag prog hvalid s 0 (b + 1) hs hhalt]
      simpa [drainStepTarget] using ih
  have hfinal :
      (compileMinskyToAffine tag prog numStates).eval
        (CollatzLean.encodeCfg tag (s, 0, 0)) = 1 := by
    rw [drain_step_simulates numStates tag prog hvalid s 0 0 hs hhalt]
    rfl
  calc
    ((compileMinskyToAffine tag prog numStates).eval)^[r0 + r1 + 1]
        (CollatzLean.encodeCfg tag (s, r0, r1))
        = ((compileMinskyToAffine tag prog numStates).eval)^[1 + (r1 + r0)]
            (CollatzLean.encodeCfg tag (s, r0, r1)) := by ring_nf
    _ = (compileMinskyToAffine tag prog numStates).eval
          (((compileMinskyToAffine tag prog numStates).eval)^[r1]
            (((compileMinskyToAffine tag prog numStates).eval)^[r0]
              (CollatzLean.encodeCfg tag (s, r0, r1)))) := by
          rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one]
    _ = 1 := by rw [hr0 r0, hr1 r1, hfinal]

private theorem minskyStep_bounded_local (numStates : ℕ) (prog : ℕ → CollatzLean.MinskyInstr)
    (hb : ∀ s, s < numStates → CollatzLean.instrBounded numStates (prog s))
    {cfg cfg' : ℕ × ℕ × ℕ} (hs : cfg.1 < numStates)
    (hstep : CollatzLean.minskyStep prog cfg = some cfg') : cfg'.1 < numStates := by
  rcases cfg with ⟨s, r0, r1⟩
  dsimp only at hs
  have hbi := hb s hs
  dsimp only [CollatzLean.minskyStep] at hstep
  cases hinst : prog s <;> rw [hinst] at hstep hbi
  · simp at hstep; subst hstep; exact hbi
  · simp at hstep; subst hstep; exact hbi
  · cases r0 with
    | zero => simp at hstep; subst hstep; exact hbi.2
    | succ _ => simp at hstep; subst hstep; exact hbi.1
  · cases r1 with
    | zero => simp at hstep; subst hstep; exact hbi.2
    | succ _ => simp at hstep; subst hstep; exact hbi.1
  · simp at hstep

private theorem iterMinskyOpt_bounded (numStates : ℕ) (prog : ℕ → CollatzLean.MinskyInstr)
    (hb : ∀ s, s < numStates → CollatzLean.instrBounded numStates (prog s)) :
    ∀ t cfg cfg', cfg.1 < numStates →
      CollatzLean.iterMinskyOpt t prog cfg = some cfg' → cfg'.1 < numStates := by
  intro t
  induction t with
  | zero =>
    intro cfg cfg' hs h
    simp [CollatzLean.iterMinskyOpt] at h
    subst h
    exact hs
  | succ t ih =>
    intro cfg cfg' hs h
    simp only [CollatzLean.iterMinskyOpt] at h
    cases hstep : CollatzLean.minskyStep prog cfg with
    | none => rw [hstep] at h; simp at h
    | some cfg1 =>
      rw [hstep] at h
      exact ih cfg1 cfg' (minskyStep_bounded_local numStates prog hb hs hstep) h

private theorem active_iter_simulates (numStates : ℕ) (tag : ℕ → ℕ)
    (prog : ℕ → CollatzLean.MinskyInstr)
    (hvalid : CollatzLean.ValidStateTags numStates tag)
    (hb : ∀ s, s < numStates → CollatzLean.instrBounded numStates (prog s)) :
    ∀ t cfg cfg', cfg.1 < numStates →
      CollatzLean.iterMinskyOpt t prog cfg = some cfg' →
      ((compileMinskyToAffine tag prog numStates).eval)^[t] (CollatzLean.encodeCfg tag cfg) =
        CollatzLean.encodeCfg tag cfg' := by
  intro t
  induction t with
  | zero =>
    intro cfg cfg' _ h
    simp [CollatzLean.iterMinskyOpt] at h
    subst h
    rfl
  | succ t ih =>
    intro cfg cfg' hs h
    simp only [CollatzLean.iterMinskyOpt] at h
    cases hstep : CollatzLean.minskyStep prog cfg with
    | none => rw [hstep] at h; simp at h
    | some cfg1 =>
      rw [hstep] at h
      rw [Function.iterate_succ_apply]
      rw [active_step_simulates numStates tag prog hvalid cfg cfg1 hs hstep]
      exact ih cfg1 cfg' (minskyStep_bounded_local numStates prog hb hs hstep) h

private theorem encodeCfg_ge_two (numStates : ℕ) (tag : ℕ → ℕ)
    (hvalid : CollatzLean.ValidStateTags numStates tag)
    (cfg : ℕ × ℕ × ℕ) (hs : cfg.1 < numStates) :
    2 ≤ CollatzLean.encodeCfg tag cfg := by
  have ht := (hvalid.1 cfg.1 hs).1
  have h2 : 1 ≤ 2 ^ cfg.2.1 := Nat.one_le_pow _ _ (by omega)
  have h3 : 1 ≤ 3 ^ cfg.2.2 := Nat.one_le_pow _ _ (by omega)
  unfold CollatzLean.encodeCfg
  have h12 : 2 * 1 ≤ tag cfg.1 * 2 ^ cfg.2.1 := Nat.mul_le_mul ht h2
  have h123 : 2 * 1 * 1 ≤ tag cfg.1 * 2 ^ cfg.2.1 * 3 ^ cfg.2.2 := Nat.mul_le_mul h12 h3
  omega

theorem totalAffineCollatz_reaches_one_iff_minsky_halts_general
    (numStates : ℕ) (hnum : 1 ≤ numStates) (tag : ℕ → ℕ)
    (prog : ℕ → CollatzLean.MinskyInstr)
    (hvalid : CollatzLean.ValidStateTags numStates tag)
    (hb : ∀ s, s < numStates → CollatzLean.instrBounded numStates (prog s))
    (c₀ c₁ : ℕ) :
    MinskyHalts prog (0, c₀, c₁) ↔
      (compileMinskyToAffine tag prog numStates).reachesOne (2 ^ c₀ * 3 ^ c₁ * tag 0) := by
  have henc_eq : 2 ^ c₀ * 3 ^ c₁ * tag 0 = CollatzLean.encodeCfg tag (0, c₀, c₁) := by
    unfold CollatzLean.encodeCfg
    dsimp only
    ring
  rw [henc_eq]
  have h0_lt : (0 : ℕ) < numStates := by omega
  constructor
  · rintro ⟨t, ⟨s, r0, r1⟩, hiter, hhalt⟩
    have hs : s < numStates :=
      iterMinskyOpt_bounded numStates prog hb t (0, c₀, c₁) (s, r0, r1) h0_lt hiter
    refine ⟨t + (r0 + r1 + 1), ?_⟩
    rw [Nat.add_comm t, Function.iterate_add_apply]
    rw [active_iter_simulates numStates tag prog hvalid hb t (0, c₀, c₁) (s, r0, r1) h0_lt hiter]
    exact drain_reaches_one numStates tag prog hvalid s r0 r1 hs hhalt
  · rintro ⟨T, hT⟩
    by_contra hnot_halt
    have hrun : ∀ t : ℕ, ∃ cfg : ℕ × ℕ × ℕ,
        cfg.1 < numStates ∧ prog cfg.1 ≠ .halt ∧
        CollatzLean.iterMinskyOpt t prog (0, c₀, c₁) = some cfg := by
      intro t
      induction t with
      | zero =>
        refine ⟨(0, c₀, c₁), h0_lt, ?_, rfl⟩
        intro h0_halt
        exact hnot_halt ⟨0, (0, c₀, c₁), rfl, h0_halt⟩
      | succ t ih =>
        obtain ⟨cfg, hcfg_lt, hcfg_ne, hiter⟩ := ih
        cases hstep : CollatzLean.minskyStep prog cfg with
        | none =>
          exfalso
          rcases cfg with ⟨s, r0, r1⟩
          cases hinst : prog s with
          | halt => exact hcfg_ne hinst
          | inc0 s' => simp [CollatzLean.minskyStep, hinst] at hstep
          | inc1 s' => simp [CollatzLean.minskyStep, hinst] at hstep
          | jzdec0 sDec sZero =>
            cases r0 <;> simp [CollatzLean.minskyStep, hinst] at hstep
          | jzdec1 sDec sZero =>
            cases r1 <;> simp [CollatzLean.minskyStep, hinst] at hstep
        | some cfg' =>
          have hiter' : CollatzLean.iterMinskyOpt (t + 1) prog (0, c₀, c₁) = some cfg' := by
            clear hT
            have hstep_append : ∀ k c c1 c2,
                CollatzLean.iterMinskyOpt k prog c = some c1 →
                CollatzLean.minskyStep prog c1 = some c2 →
                CollatzLean.iterMinskyOpt (k + 1) prog c = some c2 := by
              intro k
              induction k with
              | zero =>
                intro c c1 c2 h1 h2
                simp [CollatzLean.iterMinskyOpt] at h1
                subst h1
                simp [CollatzLean.iterMinskyOpt, h2]
              | succ k ihk =>
                intro c c1 c2 h1 h2
                simp only [CollatzLean.iterMinskyOpt] at h1 ⊢
                cases hs0 : CollatzLean.minskyStep prog c with
                | none => rw [hs0] at h1; simp at h1
                | some c_mid =>
                  rw [hs0] at h1
                  exact ihk c_mid c1 c2 h1 h2
            exact hstep_append t (0, c₀, c₁) cfg cfg' hiter hstep
          have hcfg'_lt := minskyStep_bounded_local numStates prog hb hcfg_lt hstep
          refine ⟨cfg', hcfg'_lt, ?_, hiter'⟩
          intro hhalt'
          exact hnot_halt ⟨t + 1, cfg', hiter', hhalt'⟩
    obtain ⟨cfgT, hcfgT_lt, _, hiterT⟩ := hrun T
    have hevT :=
      active_iter_simulates numStates tag prog hvalid hb T (0, c₀, c₁) cfgT h0_lt hiterT
    have hge2 := encodeCfg_ge_two numStates tag hvalid cfgT hcfgT_lt
    rw [hevT] at hT
    omega

/-- **Total Natural-Valued Minsky Simulation & Undecidability Boundary:**
    Any bounded 2-counter Minsky register machine compiles into a **total** natural-valued
    `NaturalAffineCollatz P` map `F_M` such that `MinskyHalts prog (0, c₀, c₁)` holds
    if and only if `F_M`'s orbit from `2^c₀ * 3^c₁ * statePrime 0` reaches `1`. -/
theorem totalAffineCollatz_reaches_one_iff_minsky_halts
    (numStates : ℕ) (hnum : 1 ≤ numStates)
    (prog : ℕ → CollatzLean.MinskyInstr)
    (hb : ∀ s, s < numStates → CollatzLean.instrBounded numStates (prog s))
    (c₀ c₁ : ℕ) :
    MinskyHalts prog (0, c₀, c₁) ↔
      (compileMinskyToAffine statePrime prog numStates).reachesOne
        (2 ^ c₀ * 3 ^ c₁ * statePrime 0) :=
  totalAffineCollatz_reaches_one_iff_minsky_halts_general
    numStates hnum statePrime prog (statePrime_valid numStates) hb c₀ c₁

/-! ### Concrete `> 2^27` Compiled Minsky Execution Witness (`2^28 * 5 = 1,342,177,280`) -/

def countdownProg : ℕ → CollatzLean.MinskyInstr
  | 0 => .jzdec0 0 1
  | _ => .halt

theorem countdownProg_bounded :
    ∀ s, s < 2 → CollatzLean.instrBounded 2 (countdownProg s) := by
  intro s hs
  interval_cases s <;> simp [countdownProg, CollatzLean.instrBounded]

theorem countdownProg_halts (k : ℕ) :
    CollatzLean.iterMinskyOpt (k + 1) countdownProg (0, k, 0) = some (1, 0, 0) := by
  induction k with
  | zero => simp [CollatzLean.iterMinskyOpt, CollatzLean.minskyStep, countdownProg]
  | succ k ih =>
    simpa [CollatzLean.iterMinskyOpt, CollatzLean.minskyStep, countdownProg] using ih

theorem countdown_witness_gt_2pow27 :
    1342177280 > 2 ^ 27 ∧
    (compileMinskyToAffine statePrime countdownProg 2).reachesOne 1342177280 := by
  refine ⟨by norm_num, ?_⟩
  have henc : (1342177280 : ℕ) = 2 ^ 28 * 3 ^ 0 * statePrime 0 := by
    rw [statePrime_zero]
    norm_num
  rw [henc]
  refine (totalAffineCollatz_reaches_one_iff_minsky_halts 2 (by omega) countdownProg
    countdownProg_bounded 28 0).mp ?_
  exact ⟨29, (1, 0, 0), countdownProg_halts 28, rfl⟩

#print axioms NaturalAffineCollatz.eval_exact_mul
#print axioms NaturalAffineCollatz.decideTotalReachesOne_iff_reaches_one
#print axioms sampleP4_witness_2pow28_plus_3
#print axioms totalAffineCollatz_reaches_one_iff_minsky_halts
#print axioms countdown_witness_gt_2pow27

end CollatzAnalytic
