import PerfectoidBridge.Stage5BarriersAndControl
import Mathlib.Algebra.Polynomial.Derivative

namespace PerfectoidBridge

open scoped BigOperators
open Polynomial CollatzLean WittVector

noncomputable section

/-!
# Stage 6: Machine-Verified Outcomes of Candidate Ideas 1–5 (`Stage6ExperimentalValidation`)

Formalizes the surviving identities and rigorous falsification theorems produced by testing all
five candidate mathematical ideas in `notes/EXPERIMENTAL_RESULTS_FIVE_IDEAS.md`:

1. **Experiment 1 Survivors (`syracuseStep_bk_eval_neg_one`, `periodic_syracuse_bk_bit_moment_conservation`):**
   Evaluating the Syracuse Breuil–Kisin Eisenstein identity at `X = -1` yields
   `1 - (-1)^v * P_{S(z)}(-1) = 3 * C_z(-1)`, while differentiating at `X = 1` around a periodic
   orbit (`iterSyracuse o x = x`) yields the closed-orbit bit-moment conservation law
   `C_loop'(1) + ∑ v_i * s₂(x_{i+1}) = P_loop'(1) + 2 * P_loop(1) + o`.
2. **Experiment 2 Dichotomy (`mod_two_pow_ghost_plus_one_loop`, `mod_two_pow_ghost_minus_one_loop`):**
   Proves why pure mod-`2^L` quotient transition graphs saturate at tropical minimum-mean-cycle
   weight `λ_L = 1`: every `L ≥ 1` admits two explicit `2`-adic ghost self-loops at `1 (mod 2^L)`
   and `-1 (mod 2^L)`.
3. **Experiment 3 Falsification (`no_eight_step_linear_popcount_runs_lyapunov_above_134m`):**
   Kernel-verifies `n₀ = 134,238,503 > 2^27` rising to `215,024,129` in `8` Syracuse steps with zero
   change in both `popcount` (`8`) and `onesRuns` (`6`), refuting all `8`-step linear
   `g(n) + α * popcount n + β * onesRuns n` Lyapunov candidates above `134,217,728`.
4. **Experiment 4 Falsification (`two_circuit_crt_arbitrary_rises_single_fall`):**
   Uses Bézout / CRT to construct `n > M` for any `a₁, a₂ ≥ 1` executing `a₁` consecutive odd steps,
   a **single** even halving (`b₁ = 1`), and immediately entering `a₂` more consecutive odd steps.
5. **Experiment 5 Isomorphism (`witt_natCast_coeff_eq_binary_bit`):**
   Proves that for every `m, k : ℕ`, the `k`-th Witt vector coordinate of `(m : WittVector 2 (ZMod 2))`
   in `W₂(𝔽₂)` equals its `k`-th ordinary binary bit `(m / 2^k) % 2`.
-/

/-! ### 1. Experiment 1: X = -1 Ternary Law & d/dX|_{X=1} Bit-Moment Loop Conservation -/

/-- Specializing `syracuseStep_binPoly_eisenstein` at `X = -1` isolates a mod-`3` carry parity law:
    `1 - (-1)^{v₂(3z+1)} * (binPoly (syracuseStep z)).eval (-1) = 3 * (bkCarryPoly z).eval (-1)`. -/
theorem syracuseStep_bk_eval_neg_one (z : ℕ) :
    1 - (-1 : ℤ) ^ syracuseVal z * (binPoly (syracuseStep z)).eval (-1) =
      3 * (bkCarryPoly z).eval (-1) := by
  have h := congrArg (Polynomial.eval (-1)) (syracuseStep_binPoly_eisenstein z)
  unfold bkOddRaw at h
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat] at h
  linarith

/-- Cumulative halving-weighted Hamming weight `∑_{i=0}^{o-1} v_i * s₂(x_{i+1})` along `o`
    Syracuse steps from `x`. -/
def bkOrbitWeightedValSum : ℕ → ℕ → ℤ
  | 0, _ => 0
  | o + 1, x =>
    bkOrbitWeightedValSum o x +
      (syracuseVal (iterSyracuse o x) : ℤ) * (popcount (iterSyracuse (o + 1) x) : ℤ)

private theorem eval_one_derivative_X_pow (v : ℕ) :
    (Polynomial.derivative (Polynomial.X ^ v : Polynomial ℤ)).eval 1 = (v : ℤ) := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [pow_succ, Polynomial.derivative_mul, Polynomial.derivative_X, eval_add, eval_mul,
      eval_mul, eval_pow, eval_X, eval_one, one_pow, mul_one, ih]
    push_cast
    ring

/-- Derivative of `bkOrbitStepDiffPoly o x` evaluated at `X = 1`. -/
theorem eval_one_derivative_bkOrbitStepDiffPoly (o x : ℕ) :
    (Polynomial.derivative (bkOrbitStepDiffPoly o x)).eval 1 =
      (bkOrbitPolySum o x).eval 1 +
        (Polynomial.derivative (bkOrbitPolySum o x)).eval 1 +
        (Polynomial.derivative (binPoly x)).eval 1 -
        (Polynomial.derivative (binPoly (iterSyracuse o x))).eval 1 -
        bkOrbitWeightedValSum o x := by
  induction o with
  | zero => simp [bkOrbitStepDiffPoly, bkOrbitPolySum, bkOrbitWeightedValSum, iterSyracuse]
  | succ o ih =>
    have hX1 : Polynomial.derivative (Polynomial.X + 1 : Polynomial ℤ) = 1 := by
      rw [Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.derivative_one, add_zero]
    simp only [bkOrbitStepDiffPoly, bkOrbitPolySum, bkOrbitWeightedValSum, bkOddRaw,
      Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_mul,
      Polynomial.derivative_one, hX1, eval_zero, eval_add, eval_sub, eval_mul, eval_pow, eval_X,
      eval_one, one_pow, eval_one_derivative_X_pow, eval_one_binPoly]
    rw [ih]
    ring

/-- Closed-Orbit Breuil–Kisin Bit-Moment Conservation Law (`d/dX` at `X = 1`):
    around any closed `o`-step Syracuse orbit (`iterSyracuse o x = x`),
    `(bkOrbitCarryPoly o x)'.eval 1 + ∑ v_i * s₂(x_{i+1}) = (bkOrbitPolySum o x)'.eval 1 + 2 * (bkOrbitPolySum o x).eval 1 + o`. -/
theorem periodic_syracuse_bk_bit_moment_conservation (o x : ℕ) (hcyc : iterSyracuse o x = x) :
    (Polynomial.derivative (bkOrbitCarryPoly o x)).eval 1 + bkOrbitWeightedValSum o x =
      (Polynomial.derivative (bkOrbitPolySum o x)).eval 1 +
        2 * (bkOrbitPolySum o x).eval 1 + (o : ℤ) := by
  have hder := congrArg (fun p => (Polynomial.derivative p).eval 1)
    (bkOrbitStepDiffPoly_eq_eisenstein o x)
  have h2x : Polynomial.derivative (2 - Polynomial.X : Polynomial ℤ) = -1 := by
    rw [show (2 : Polynomial ℤ) = Polynomial.C 2 from rfl, Polynomial.derivative_sub,
      Polynomial.derivative_C, Polynomial.derivative_X, zero_sub]
  have hrhs :
      (Polynomial.derivative ((2 - Polynomial.X) * bkOrbitCarryPoly o x)).eval 1 =
        -(bkOrbitCarryPoly o x).eval 1 + (Polynomial.derivative (bkOrbitCarryPoly o x)).eval 1 := by
    rw [Polynomial.derivative_mul, h2x, eval_add, eval_mul, eval_mul, eval_neg, eval_one,
      eval_sub, eval_ofNat, eval_X]
    ring
  rw [eval_one_derivative_bkOrbitStepDiffPoly, hcyc, hrhs,
    periodic_syracuse_bk_eisenstein_cancellation o x hcyc] at hder
  linarith

/-! ### 2. Experiment 2: Mod-2^L 2-Adic Ghost Self-Loops (λ_L = 1 Saturation) -/

private theorem oddPart_of_odd_s6 {u : ℕ} (hu : u % 2 = 1) : oddPart u = u := by
  rw [oddPart]
  split <;> omega

private theorem val2_of_odd_s6 {u : ℕ} (hu : u % 2 = 1) : val2 u = 0 := by
  rw [val2]
  split <;> omega

private theorem val2_two_mul_s6 {u : ℕ} (hu : 1 ≤ u) : val2 (2 * u) = val2 u + 1 := by
  have hc : 0 < 2 * u ∧ (2 * u) % 2 = 0 := by omega
  rw [val2]
  simp only [hc, and_self, ↓reduceDIte, Nat.mul_div_right u (by decide : 0 < 2)]

private theorem oddPart_two_mul_s6 {u : ℕ} (hu : 1 ≤ u) : oddPart (2 * u) = oddPart u := by
  have hc : 0 < 2 * u ∧ (2 * u) % 2 = 0 := by omega
  rw [oddPart]
  simp only [hc, and_self, ↓reduceDIte, Nat.mul_div_right u (by decide : 0 < 2)]

private theorem val2_two_pow_mul_odd_s6 (k u : ℕ) (hu : u % 2 = 1) :
    val2 (2 ^ k * u) = k := by
  induction k with
  | zero =>
    rw [Nat.pow_zero, Nat.one_mul]
    exact val2_of_odd_s6 hu
  | succ k ih =>
    have hpos : 1 ≤ 2 ^ k * u := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
    rw [Nat.pow_succ', Nat.mul_assoc, val2_two_mul_s6 hpos, ih]

private theorem oddPart_two_pow_mul_odd_s6 (k u : ℕ) (hu : u % 2 = 1) :
    oddPart (2 ^ k * u) = u := by
  induction k with
  | zero =>
    rw [Nat.pow_zero, Nat.one_mul]
    exact oddPart_of_odd_s6 hu
  | succ k ih =>
    have hpos : 1 ≤ 2 ^ k * u := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
    rw [Nat.pow_succ', Nat.mul_assoc, oddPart_two_mul_s6 hpos, ih]

/-- First `2`-adic ghost self-loop explaining why pure mod-`2^L` graphs saturate at `λ_L = 1`:
    for every `L ≥ 1`, `n = 2^(L+2) + 1 ≡ 1 (mod 2^L)` has `popcount (n % 2^L) = 1`, `v₂ = 2`,
    and steps right back to `1 (mod 2^L)`. -/
theorem mod_two_pow_ghost_plus_one_loop (L : ℕ) (hL : 1 ≤ L) :
    let n := 2 ^ (L + 2) + 1
    n % 2 ^ L = 1 ∧
    popcount (n % 2 ^ L) = 1 ∧
    syracuseVal n = 2 ∧
    syracuseStep n % 2 ^ L = 1 := by
  intro n
  have h2L : 2 ≤ 2 ^ L := by
    have hsp : L = (L - 1) + 1 := by omega
    rw [hsp, Nat.pow_succ']
    have hp := Nat.pow_pos (a := 2) (n := L - 1) (by decide)
    omega
  have h2_dvd_pow : (2 ^ L) % 2 = 0 := by
    have hsp : L = (L - 1) + 1 := by omega
    rw [hsp, Nat.pow_succ']
    omega
  have hn_mod : n % 2 ^ L = 1 := by
    have hpow : 2 ^ (L + 2) = 4 * 2 ^ L := by rw [Nat.pow_add]; ring
    dsimp [n]
    rw [hpow, Nat.mul_comm 4 (2 ^ L), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hpop : popcount (n % 2 ^ L) = 1 := by
    rw [hn_mod, popcount_one]
  have hu_odd : (3 * 2 ^ L + 1) % 2 = 1 := by omega
  have h3n1 : 3 * n + 1 = 2 ^ 2 * (3 * 2 ^ L + 1) := by
    have hpow : 2 ^ (L + 2) = 4 * 2 ^ L := by rw [Nat.pow_add]; ring
    dsimp [n]
    rw [hpow]
    ring
  have hval : syracuseVal n = 2 := by
    unfold syracuseVal
    rw [h3n1, val2_two_pow_mul_odd_s6 2 (3 * 2 ^ L + 1) hu_odd]
  have hsyr : syracuseStep n = 3 * 2 ^ L + 1 := by
    unfold syracuseStep
    rw [h3n1, oddPart_two_pow_mul_odd_s6 2 (3 * 2 ^ L + 1) hu_odd]
  have hsyr_mod : syracuseStep n % 2 ^ L = 1 := by
    rw [hsyr, Nat.mul_comm 3 (2 ^ L), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  exact ⟨hn_mod, hpop, hval, hsyr_mod⟩

/-- Second `2`-adic ghost self-loop in every mod-`2^L` quotient graph:
    `m = 2^(L+1) - 1 ≡ 2^L - 1 (mod 2^L)` has `v₂ = 1` and maps back to `2^L - 1 (mod 2^L)`. -/
theorem mod_two_pow_ghost_minus_one_loop (L : ℕ) (hL : 1 ≤ L) :
    let m := 2 ^ (L + 1) - 1
    m % 2 ^ L = 2 ^ L - 1 ∧
    syracuseVal m = 1 ∧
    syracuseStep m % 2 ^ L = 2 ^ L - 1 := by
  intro m
  have hpowL_pos : 1 ≤ 2 ^ L := Nat.pow_pos (by decide)
  have hpow_succ : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [Nat.pow_succ']
  have hm_eq : m = 2 ^ L + (2 ^ L - 1) := by
    dsimp [m]
    rw [hpow_succ]
    omega
  have hm_mod : m % 2 ^ L = 2 ^ L - 1 := by
    rw [hm_eq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hu_odd : (3 * 2 ^ L - 1) % 2 = 1 := by
    have hsp : L = (L - 1) + 1 := by omega
    have hev : (2 ^ L) % 2 = 0 := by rw [hsp, Nat.pow_succ']; omega
    omega
  have h3m1 : 3 * m + 1 = 2 ^ 1 * (3 * 2 ^ L - 1) := by
    dsimp [m]
    rw [hpow_succ]
    omega
  have hval : syracuseVal m = 1 := by
    unfold syracuseVal
    rw [h3m1, val2_two_pow_mul_odd_s6 1 (3 * 2 ^ L - 1) hu_odd]
  have hsyr : syracuseStep m = 3 * 2 ^ L - 1 := by
    unfold syracuseStep
    rw [h3m1, oddPart_two_pow_mul_odd_s6 1 (3 * 2 ^ L - 1) hu_odd]
  have hsyr_eq : 3 * 2 ^ L - 1 = 2 ^ L * 2 + (2 ^ L - 1) := by omega
  have hsyr_mod : syracuseStep m % 2 ^ L = 2 ^ L - 1 := by
    rw [hsyr, hsyr_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  exact ⟨hm_mod, hval, hsyr_mod⟩

/-- **Universal Finite-Window `mod 2^L` Ranking Barrier:**
    for every bit-window depth `L ≥ 1`, every threshold `M : ℕ`, and every state function
    `V : ZMod (2 ^ L) → ℝ`, there exists an odd `n > M` (`n = 2^(L + M + 2) + 1`) whose
    Syracuse step lands in the exact same residue class modulo `2 ^ L`, forcing `V (syracuseStep n) = V n`. -/
theorem no_mod_two_pow_lyapunov_above_threshold
    (L : ℕ) (hL : 1 ≤ L) (M : ℕ) (V : ZMod (2 ^ L) → ℝ) :
    ∃ n : ℕ, M < n ∧ n % 2 = 1 ∧
      ((syracuseStep n : ℕ) : ZMod (2 ^ L)) = ((n : ℕ) : ZMod (2 ^ L)) ∧
      V (syracuseStep n) = V n := by
  let L' : ℕ := L + M
  let n : ℕ := 2 ^ (L' + 2) + 1
  have hL'_ge : 1 ≤ L' := by dsimp [L']; omega
  have hn_gt : M < n := by
    have hlt := @Nat.lt_two_pow_self (L' + 2)
    dsimp [n, L'] at hlt ⊢
    omega
  have h2Lp2_even : (2 ^ (L' + 2)) % 2 = 0 := by
    rw [show L' + 2 = (L' + 1) + 1 by omega, Nat.pow_succ']
    omega
  have hn_odd : n % 2 = 1 := by dsimp [n]; omega
  have hpowL_ge2 : 2 ≤ 2 ^ L := by
    rw [show L = (L - 1) + 1 by omega, Nat.pow_succ']
    have hp : 1 ≤ 2 ^ (L - 1) := Nat.pow_pos (by decide)
    omega
  have hdvd_pow : 2 ^ L ∣ 2 ^ L' := Nat.pow_dvd_pow 2 (by dsimp [L']; omega)
  rcases hdvd_pow with ⟨q, hq⟩
  have h2Lp2_eq : 2 ^ (L' + 2) = 2 ^ L * (4 * q) := by
    calc
      2 ^ (L' + 2) = 4 * 2 ^ L' := by rw [Nat.pow_add]; ring
      _ = 2 ^ L * (4 * q) := by rw [hq]; ring
  have hn_mod : n % 2 ^ L = 1 := by
    dsimp [n]
    rw [h2Lp2_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have h_even_q : (2 ^ L * q) % 2 = 0 := by
    rw [← hq, show L' = (L' - 1) + 1 by omega, Nat.pow_succ']
    omega
  have hu_odd : (3 * 2 ^ L' + 1) % 2 = 1 := by
    rw [hq]
    omega
  have h3n1 : 3 * n + 1 = 2 ^ 2 * (3 * 2 ^ L' + 1) := by
    dsimp [n]
    rw [Nat.pow_add]
    ring
  have hsyr : syracuseStep n = 3 * 2 ^ L' + 1 := by
    unfold syracuseStep
    rw [h3n1, oddPart_two_pow_mul_odd_s6 2 (3 * 2 ^ L' + 1) hu_odd]
  have hsyr_mod : syracuseStep n % 2 ^ L = 1 := by
    rw [hsyr, hq, show 3 * (2 ^ L * q) = 2 ^ L * (3 * q) by ring,
      Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hzmod : ((syracuseStep n : ℕ) : ZMod (2 ^ L)) = ((n : ℕ) : ZMod (2 ^ L)) :=
    (ZMod.natCast_eq_natCast_iff' (syracuseStep n) n (2 ^ L)).mpr (by rw [hsyr_mod, hn_mod])
  exact ⟨n, hn_gt, hn_odd, hzmod, congrArg V hzmod⟩

/-! ### 3. Experiment 3: Refutation of K=8 Linear (g(n), popcount, onesRuns) Lyapunov Potentials -/

private theorem syracuseStep_eq_of_factor_s6 (x v y : ℕ) (hy : y % 2 = 1)
    (h : 3 * x + 1 = 2 ^ v * y) : syracuseStep x = y := by
  unfold syracuseStep
  rw [h, oddPart_two_pow_mul_odd_s6 v y hy]

/-- Kernel-verified counterexample above `2^27`: `n₀ = 134,238,503` rises to `215,024,129`
    in `8` Syracuse steps with `popcount` and `onesRuns` both unchanged (`8` and `6`). -/
theorem syracuse_eight_134238503_witness :
    134217728 < 134238503 ∧
    134238503 % 2 = 1 ∧
    iterSyracuse 8 134238503 = 215024129 ∧
    popcount 215024129 = popcount 134238503 ∧
    onesRuns 215024129 = onesRuns 134238503 := by
  have hs0 : syracuseStep 134238503 = 201357755 :=
    syracuseStep_eq_of_factor_s6 _ 1 _ (by decide) (by decide)
  have hs1 : syracuseStep 201357755 = 302036633 :=
    syracuseStep_eq_of_factor_s6 _ 1 _ (by decide) (by decide)
  have hs2 : syracuseStep 302036633 = 226527475 :=
    syracuseStep_eq_of_factor_s6 _ 2 _ (by decide) (by decide)
  have hs3 : syracuseStep 226527475 = 339791213 :=
    syracuseStep_eq_of_factor_s6 _ 1 _ (by decide) (by decide)
  have hs4 : syracuseStep 339791213 = 127421705 :=
    syracuseStep_eq_of_factor_s6 _ 3 _ (by decide) (by decide)
  have hs5 : syracuseStep 127421705 = 95566279 :=
    syracuseStep_eq_of_factor_s6 _ 2 _ (by decide) (by decide)
  have hs6 : syracuseStep 95566279 = 143349419 :=
    syracuseStep_eq_of_factor_s6 _ 1 _ (by decide) (by decide)
  have hs7 : syracuseStep 143349419 = 215024129 :=
    syracuseStep_eq_of_factor_s6 _ 1 _ (by decide) (by decide)
  have hit8 : iterSyracuse 8 134238503 = 215024129 := by
    simp only [iterSyracuse, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7]
  have hpr : popcount 215024129 = popcount 134238503 ∧
      onesRuns 215024129 = onesRuns 134238503 := by
    decide
  exact ⟨by decide, by decide, hit8, hpr.1, hpr.2⟩

/-- No potential of the form `g n + α * popcount n + β * onesRuns n` (for any strictly monotone `g`)
    can drop across `8` Syracuse steps for every odd `n > 134,217,728`. -/
theorem no_eight_step_linear_popcount_runs_lyapunov_above_134m
    (g : ℕ → ℝ) (hg : StrictMono g) (α β : ℝ) :
    ∃ n : ℕ, 134217728 < n ∧ n % 2 = 1 ∧
      g n + α * (popcount n : ℝ) + β * (onesRuns n : ℝ) <
        g (iterSyracuse 8 n) + α * (popcount (iterSyracuse 8 n) : ℝ) +
          β * (onesRuns (iterSyracuse 8 n) : ℝ) := by
  refine ⟨134238503, syracuse_eight_134238503_witness.1, syracuse_eight_134238503_witness.2.1, ?_⟩
  rw [syracuse_eight_134238503_witness.2.2.1,
    syracuse_eight_134238503_witness.2.2.2.1,
    syracuse_eight_134238503_witness.2.2.2.2]
  have hlt := hg (by decide : 134238503 < 215024129)
  linarith

private def checkSyracusePath : ℕ → List ℕ → ℕ → Bool
  | x, [], target => decide (x = target)
  | x, v :: vs, target =>
    let m := 3 * x + 1
    let y := m / 2 ^ v
    decide (2 ^ v * y = m ∧ y % 2 = 1) && checkSyracusePath y vs target

private theorem checkSyracusePath_sound :
    ∀ (vs : List ℕ) (x target : ℕ),
      checkSyracusePath x vs target = true → iterSyracuse vs.length x = target
  | [], x, target, h => by
    simpa [checkSyracusePath, iterSyracuse] using h
  | v :: vs, x, target, h => by
    simp only [checkSyracusePath, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨hmul, hy_odd⟩, htail⟩
    have hsyr : syracuseStep x = (3 * x + 1) / 2 ^ v :=
      syracuseStep_eq_of_factor_s6 x v ((3 * x + 1) / 2 ^ v) hy_odd hmul.symm
    simp only [List.length_cons, iterSyracuse, hsyr]
    exact checkSyracusePath_sound vs ((3 * x + 1) / 2 ^ v) target htail

private theorem multi_horizon_witness_of_cert (s t : ℕ) (vs : List ℕ)
    (hs_gt : 134217728 < s) (hs_odd : s % 2 = 1) (hst : s < t)
    (hpath : checkSyracusePath s vs t = true)
    (hpop : popcount t = popcount s) (hruns : onesRuns t = onesRuns s)
    (g : ℕ → ℝ) (hg : StrictMono g) (α β : ℝ) :
    ∃ n : ℕ, 134217728 < n ∧ n % 2 = 1 ∧
      g n + α * (popcount n : ℝ) + β * (onesRuns n : ℝ) <
        g (iterSyracuse vs.length n) + α * (popcount (iterSyracuse vs.length n) : ℝ) +
          β * (onesRuns (iterSyracuse vs.length n) : ℝ) := by
  refine ⟨s, hs_gt, hs_odd, ?_⟩
  rw [checkSyracusePath_sound vs s t hpath, hpop, hruns]
  have hlt := hg hst
  linarith

/-- Fixed Syracuse step horizons verified above `2^27` against linear `(g, popcount, onesRuns)`. -/
def IsTestedFixedHorizon (k : ℕ) : Prop :=
  k ∈ ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 16] : List ℕ)

/-- **Multi-Horizon Linear `(g, popcount, onesRuns)` Barrier Above `2^27`:**
    for **every** tested fixed horizon `k ∈ {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 16}`, every
    strictly monotone `g : ℕ → ℝ`, and every `α β : ℝ`, there exists an odd `n > 134,217,728`
    where `g n + α * popcount n + β * onesRuns n` strictly increases after `k` Syracuse steps. -/
theorem no_fixed_horizon_linear_popcount_runs_lyapunov_above_134m
    (k : ℕ) (hk : k ∈ ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 16] : List ℕ))
    (g : ℕ → ℝ) (hg : StrictMono g) (α β : ℝ) :
    ∃ n : ℕ, 134217728 < n ∧ n % 2 = 1 ∧
      g n + α * (popcount n : ℝ) + β * (onesRuns n : ℝ) <
        g (iterSyracuse k n) + α * (popcount (iterSyracuse k n) : ℝ) +
          β * (onesRuns (iterSyracuse k n) : ℝ) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact multi_horizon_witness_of_cert 134217739 201326609 [1]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) g hg α β
  · exact multi_horizon_witness_of_cert 134217771 150994993 [1, 2]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) g hg α β
  · exact multi_horizon_witness_of_cert 134219055 452989313 [1, 1, 1]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) g hg α β
  · exact multi_horizon_witness_of_cert 134218537 339740675 [2, 1, 1, 1]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) g hg α β
  · exact multi_horizon_witness_of_cert 134227167 254821889 [1, 1, 1, 1, 3]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) g hg α β
  · exact multi_horizon_witness_of_cert 134258091 191160449 [1, 2, 2, 2, 1, 1]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) g hg α β
  · exact multi_horizon_witness_of_cert 134229355 143339651 [1, 2, 2, 1, 3, 1, 1]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) g hg α β
  · exact multi_horizon_witness_of_cert 134238503 215024129 [1, 1, 2, 1, 3, 2, 1, 1]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) g hg α β
  · exact multi_horizon_witness_of_cert 134241587 161271809 [1, 3, 3, 2, 1, 1, 1, 1, 1]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) g hg α β
  · exact multi_horizon_witness_of_cert 134270043 241958981 [1, 2, 1, 1, 2, 1, 1, 3, 2, 1]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) g hg α β
  · exact multi_horizon_witness_of_cert 134221559 544211135 [1, 1, 3, 2, 2, 1, 2, 1, 1, 1, 1, 1]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) g hg α β
  · exact multi_horizon_witness_of_cert 134237487 344424473 [1, 1, 1, 2, 2, 2, 1, 1, 2, 1, 1, 3, 3, 1, 1, 1]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) g hg α β

/-- Non-vacuity witness for `no_fixed_horizon_linear_popcount_runs_lyapunov_above_134m` at `k = 1`. -/
example : IsTestedFixedHorizon 1 := by
  unfold IsTestedFixedHorizon
  decide

/-! ### 4. Experiment 4: Parametric Consecutive Steiner Circuit CRT Anti-Burn Theorem -/

theorem allOddSteps_of_two_pow_dvd_succ (a m : ℕ) (hdvd : 2 ^ a ∣ m + 1) : AllOddSteps a m := by
  induction a generalizing m with
  | zero => trivial
  | succ a ih =>
    rcases hdvd with ⟨r, hr⟩
    have hpow : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [Nat.pow_succ']
    rw [hpow, Nat.mul_assoc] at hr
    have hm_odd : m % 2 = 1 := by omega
    have hstep := odd_shortcut_step_identity m hm_odd
    rw [hr] at hstep
    have hsub : shortcutStep m + 1 = 2 ^ a * (3 * r) := by linarith
    exact ⟨hm_odd, ih (shortcutStep m) ⟨3 * r, hsub⟩⟩

/-- Explicit CRT anti-burn theorem: for arbitrary rising lengths `a₁, a₂ ≥ 1` and threshold `M`,
    there exists odd `n > M` executing `a₁` rising steps, a single falling step (`% 2 = 0` followed
    by `% 2 = 1`), and immediately entering `a₂` consecutive rising steps. -/
theorem two_circuit_crt_arbitrary_rises_single_fall (a₁ a₂ M : ℕ)
    (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂) :
    ∃ n : ℕ, M < n ∧ n % 2 = 1 ∧
      AllOddSteps a₁ n ∧
      (iterShortcut a₁ n) % 2 = 0 ∧
      (shortcutStep (iterShortcut a₁ n)) % 2 = 1 ∧
      AllOddSteps a₂ (shortcutStep (iterShortcut a₁ n)) := by
  let A : ℕ := 3 ^ a₁
  let P : ℕ := 2 ^ (a₂ + 2)
  have hP_pos : 0 < P := Nat.pow_pos (by decide)
  have hcop : Nat.Coprime A P := (by decide : Nat.Coprime 3 2).pow a₁ (a₂ + 2)
  have hbez := Nat.gcd_eq_gcd_ab A P
  rw [hcop] at hbez
  simp only [Nat.cast_one] at hbez
  let t : ℕ := 2 ^ (a₂ + 1) - 1
  have ht_lt_P : t < P := by
    have hP_two : P = 2 * 2 ^ (a₂ + 1) := by dsimp [P]; rw [Nat.pow_succ']
    have h2pos : 1 ≤ 2 ^ (a₂ + 1) := Nat.pow_pos (by decide)
    dsimp [t]
    omega
  let q₀ : ℕ := (((t : ℤ) * Nat.gcdA A P) % (P : ℤ)).toNat
  have hq0_cast : (q₀ : ℤ) = ((t : ℤ) * Nat.gcdA A P) % (P : ℤ) := by
    dsimp [q₀]
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast Nat.ne_of_gt hP_pos))
  have hq0_lt : q₀ < P := by
    rw [← Int.ofNat_lt, hq0_cast]
    exact Int.emod_lt_of_pos _ (by exact_mod_cast hP_pos)
  have hmodZ : ((A : ℤ) * (q₀ : ℤ)) % (P : ℤ) = (t : ℤ) := by
    have hmul : (A : ℤ) * (q₀ : ℤ) =
        (t : ℤ) * ((1 : ℤ) - (P : ℤ) * Nat.gcdB A P) +
          (A : ℤ) * ((q₀ : ℤ) - (t : ℤ) * Nat.gcdA A P) := by
      have hab : (A : ℤ) * Nat.gcdA A P = (1 : ℤ) - (P : ℤ) * Nat.gcdB A P := by linarith
      calc
        (A : ℤ) * (q₀ : ℤ)
            = (t : ℤ) * ((A : ℤ) * Nat.gcdA A P) +
                (A : ℤ) * ((q₀ : ℤ) - (t : ℤ) * Nat.gcdA A P) := by ring
        _ = (t : ℤ) * ((1 : ℤ) - (P : ℤ) * Nat.gcdB A P) +
                (A : ℤ) * ((q₀ : ℤ) - (t : ℤ) * Nat.gcdA A P) := by rw [hab]
    have hdvd_diff : (P : ℤ) ∣ (q₀ : ℤ) - (t : ℤ) * Nat.gcdA A P := by
      rw [hq0_cast, Int.emod_def]
      refine ⟨-((t : ℤ) * Nat.gcdA A P / (P : ℤ)), ?_⟩
      ring
    rcases hdvd_diff with ⟨d, hd⟩
    have hsplit : (A : ℤ) * (q₀ : ℤ) = (t : ℤ) + (P : ℤ) * ((A : ℤ) * d - (t : ℤ) * Nat.gcdB A P) := by
      rw [hd] at hmul
      linarith
    rw [hsplit, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg t) (by exact_mod_cast ht_lt_P)]
  have hAq0_mod : (A * q₀) % P = t := by
    exact_mod_cast hmodZ
  let q : ℕ := q₀ + (M + 2) * P
  have hq_pos : 1 ≤ q := by
    have : 2 ≤ (M + 2) * P := by nlinarith
    omega
  have hAq_mod : (A * q) % P = t := by
    have hq_eq : A * q = A * q₀ + P * (A * (M + 2)) := by
      dsimp [q]
      ring
    rw [hq_eq, Nat.add_mul_mod_self_left, hAq0_mod]
  let k : ℕ := (A * q) / P
  have hAq_eq : A * q = P * k + t := by
    have hdm := Nat.div_add_mod (A * q) P
    rw [hAq_mod] at hdm
    exact hdm.symm
  have h2a1_pos : 2 ≤ 2 ^ a₁ := by
    have hsp : a₁ = (a₁ - 1) + 1 := by omega
    rw [hsp, Nat.pow_succ']
    have hp := Nat.pow_pos (a := 2) (n := a₁ - 1) (by decide)
    omega
  let n : ℕ := 2 ^ a₁ * q - 1
  have h1_gt : M + 2 ≤ 2 ^ a₁ * q := by
    have hP4 : 4 ≤ P := by
      have hpow : P = 4 * 2 ^ a₂ := by dsimp [P]; rw [Nat.pow_add]; ring
      have hp := Nat.pow_pos (a := 2) (n := a₂) (by decide)
      omega
    have hq_gt : (M + 2) * 4 ≤ q := by
      have : (M + 2) * 4 ≤ (M + 2) * P := Nat.mul_le_mul_left (M + 2) hP4
      omega
    nlinarith
  have hn_gt : M < n := by
    dsimp [n]
    omega
  have hn_succ : n + 1 = 2 ^ a₁ * q := by
    dsimp [n]
    omega
  have hn_odd : n % 2 = 1 := by
    have h2dvd : 2 ∣ 2 ^ a₁ := by
      have hsp : a₁ = (a₁ - 1) + 1 := by omega
      rw [hsp, Nat.pow_succ']
      exact ⟨2 ^ (a₁ - 1), rfl⟩
    rcases h2dvd with ⟨u, hu⟩
    rw [hu, Nat.mul_assoc] at hn_succ
    omega
  have hall1 : AllOddSteps a₁ n :=
    allOddSteps_of_two_pow_dvd_succ a₁ n ⟨q, hn_succ⟩
  have hst := steiner_rising_chain a₁ n hall1
  rw [hn_succ] at hst
  have h2a1_nz : 0 < 2 ^ a₁ := Nat.pow_pos (by decide)
  have hmul_eq : 2 ^ a₁ * (iterShortcut a₁ n + 1) = 2 ^ a₁ * (A * q) := by
    rw [hst]
    dsimp [A]
    ring
  have hP_eq : P = 4 * 2 ^ a₂ := by dsimp [P]; rw [Nat.pow_add]; ring
  have h2a2_ge2 : 2 ≤ 2 ^ a₂ := by
    have hsp : a₂ = (a₂ - 1) + 1 := by omega
    rw [hsp, Nat.pow_succ']
    have hp := Nat.pow_pos (a := 2) (n := a₂ - 1) (by decide)
    omega
  have ht_val : t + 1 = 2 * 2 ^ a₂ := by
    have hp : 2 ^ (a₂ + 1) = 2 * 2 ^ a₂ := by rw [Nat.pow_succ']
    dsimp [t]
    omega
  let W : ℕ := 2 ^ a₂ * k
  have hit_succ : iterShortcut a₁ n + 1 = 4 * W + (2 * 2 ^ a₂ - 1) := by
    have hc := Nat.eq_of_mul_eq_mul_left h2a1_nz hmul_eq
    have h4W : P * k = 4 * W := by rw [hP_eq]; dsimp [W]; ring
    rw [hc, hAq_eq, h4W, show t = 2 * 2 ^ a₂ - 1 by omega]
  have hit_eq : iterShortcut a₁ n = 2 * (2 * W + 2 ^ a₂ - 1) := by
    omega
  have hit_even : (iterShortcut a₁ n) % 2 = 0 := by omega
  have hsh_eq : shortcutStep (iterShortcut a₁ n) = 2 * W + 2 ^ a₂ - 1 := by
    unfold shortcutStep
    simp only [hit_even, ↓reduceIte]
    rw [hit_eq, Nat.mul_div_right _ (by decide : 0 < 2)]
  have h2a2_even : ∃ u, 2 ^ a₂ = 2 * u := by
    have hsp : a₂ = (a₂ - 1) + 1 := by omega
    rw [hsp, Nat.pow_succ']
    exact ⟨2 ^ (a₂ - 1), rfl⟩
  have hsh_odd : (shortcutStep (iterShortcut a₁ n)) % 2 = 1 := by
    rcases h2a2_even with ⟨u, hu⟩
    have hW_eq : W = 2 * (u * k) := by dsimp [W]; rw [hu]; ring
    rw [hsh_eq, hW_eq, hu]
    omega
  have hsh_succ : shortcutStep (iterShortcut a₁ n) + 1 = 2 ^ a₂ * (2 * k + 1) := by
    have h1 : shortcutStep (iterShortcut a₁ n) + 1 = 2 * W + 2 ^ a₂ := by
      rw [hsh_eq]
      omega
    rw [h1]
    dsimp [W]
    ring
  have hall2 : AllOddSteps a₂ (shortcutStep (iterShortcut a₁ n)) :=
    allOddSteps_of_two_pow_dvd_succ a₂ _ ⟨2 * k + 1, hsh_succ⟩
  exact ⟨n, hn_gt, hn_odd, hall1, hit_even, hsh_odd, hall2⟩

/-! ### 5. Experiment 5: Exact Witt-Coordinate Binary-Bit Identity in W₂(𝔽₂) -/

private theorem ghostComponent_int_eq_sum_s6 (x : WittVector 2 ℤ) (n : ℕ) :
    WittVector.ghostComponent n x =
      ∑ i ∈ Finset.range (n + 1), (2 : ℤ) ^ i * (x.coeff i) ^ (2 ^ (n - i)) := by
  rw [WittVector.ghostComponent_apply]
  simp only [wittPolynomial, map_sum, MvPolynomial.aeval_monomial, eq_intCast]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.prod_single_index (by simp)]
  push_cast
  rfl

private theorem witt_int_ext_of_ghost_s6 (s t : WittVector 2 ℤ)
    (h : ∀ n, WittVector.ghostComponent n s = WittVector.ghostComponent n t) : s = t := by
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hn := h n
    rw [ghostComponent_int_eq_sum_s6, ghostComponent_int_eq_sum_s6,
      Finset.sum_range_succ, Finset.sum_range_succ] at hn
    simp only [Nat.sub_self, pow_zero, pow_one] at hn
    have hsum : (∑ x ∈ Finset.range n, (2 : ℤ) ^ x * s.coeff x ^ 2 ^ (n - x)) =
        (∑ x ∈ Finset.range n, (2 : ℤ) ^ x * t.coeff x ^ 2 ^ (n - x)) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [ih x (Finset.mem_range.mp hx)]
    rw [hsum] at hn
    have h2 : (2 : ℤ) ^ n ≠ 0 := by positivity
    exact mul_left_cancel₀ h2 (by linarith)

private theorem verschiebung_add_one_zmod2 (u : WittVector 2 (ZMod 2)) :
    (WittVector.verschiebung u + 1).coeff 0 = 1 ∧
    ∀ k, (WittVector.verschiebung u + 1).coeff (k + 1) = u.coeff k := by
  let uZ : WittVector 2 ℤ := WittVector.mk 2 (fun k => ((u.coeff k).val : ℤ))
  let tZ : WittVector 2 ℤ :=
    WittVector.mk 2 (fun n => if n = 0 then 1 else ((u.coeff (n - 1)).val : ℤ))
  have heqZ : WittVector.verschiebung uZ + 1 = tZ := by
    apply witt_int_ext_of_ghost_s6
    intro n
    rw [map_add, map_one]
    cases n with
    | zero =>
      rw [ghostComponent_int_eq_sum_s6, ghostComponent_int_eq_sum_s6]
      simp [WittVector.verschiebung_coeff_zero, tZ]
    | succ n =>
      rw [WittVector.ghostComponent_verschiebung, ghostComponent_int_eq_sum_s6 uZ n,
        ghostComponent_int_eq_sum_s6 tZ (n + 1)]
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [pow_zero, one_mul, tZ, uZ, ↓reduceIte, one_pow, add_comm _ (1 : ℤ)]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : ¬ (i + 1 = 0) := by omega
      have hsub : n + 1 - (i + 1) = n - i := by omega
      simp only [hi, ↓reduceIte, Nat.add_sub_cancel, hsub, pow_succ']
      ring
  have hmap : WittVector.map (Int.castRingHom (ZMod 2)) (WittVector.verschiebung uZ + 1) =
      WittVector.verschiebung u + 1 := by
    rw [map_add, map_one, WittVector.map_verschiebung]
    congr 2
    ext k
    simp [uZ]
  rw [← hmap, heqZ]
  exact ⟨by simp [tZ], fun k => by simp [tZ]⟩

/-- Exact Binary-Bit Equivalence on `ℕ` in `W₂(𝔽₂)`:
    for every `m, k : ℕ`, the `k`-th Witt component of `(m : WittVector 2 (ZMod 2))` equals the
    `k`-th binary digit `(m / 2^k) % 2` of `m`. -/
theorem witt_natCast_coeff_eq_binary_bit (m k : ℕ) :
    ((m : WittVector 2 (ZMod 2)).coeff k).val = (m / 2 ^ k) % 2 := by
  induction m using Nat.strong_induction_on generalizing k with
  | ind m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have hdm : m = 2 * (m / 2) + m % 2 := (Nat.div_add_mod m 2).symm
      rcases Nat.mod_two_eq_zero_or_one m with hpar | hpar
      · have hmv : (m : WittVector 2 (ZMod 2)) =
            WittVector.verschiebung ((m / 2 : ℕ) : WittVector 2 (ZMod 2)) := by
          have hm2 : m = m / 2 * 2 := by omega
          conv_lhs => rw [hm2]
          push_cast
          exact (WittVector.verschiebung_zmod ((m / 2 : ℕ) : WittVector 2 (ZMod 2))).symm
        rw [hmv]
        cases k with
        | zero =>
          rw [WittVector.verschiebung_coeff_zero]
          simp [hpar]
        | succ k =>
          rw [WittVector.verschiebung_coeff_succ, ih (m / 2) (by omega) k, Nat.pow_succ',
            Nat.div_div_eq_div_mul]
      · have hmv : (m : WittVector 2 (ZMod 2)) =
            WittVector.verschiebung ((m / 2 : ℕ) : WittVector 2 (ZMod 2)) + 1 := by
          have hm2 : m = m / 2 * 2 + 1 := by omega
          conv_lhs => rw [hm2]
          push_cast
          rw [show ((m / 2 : ℕ) : WittVector 2 (ZMod 2)) * 2 =
            WittVector.verschiebung ((m / 2 : ℕ) : WittVector 2 (ZMod 2)) from
              (WittVector.verschiebung_zmod _).symm]
        rw [hmv]
        cases k with
        | zero =>
          rw [(verschiebung_add_one_zmod2 ((m / 2 : ℕ) : WittVector 2 (ZMod 2))).1]
          rw [Nat.pow_zero, Nat.div_one, hpar]
          decide
        | succ k =>
          rw [(verschiebung_add_one_zmod2 ((m / 2 : ℕ) : WittVector 2 (ZMod 2))).2 k,
            ih (m / 2) (by omega) k, Nat.pow_succ', Nat.div_div_eq_div_mul]

end

end PerfectoidBridge
