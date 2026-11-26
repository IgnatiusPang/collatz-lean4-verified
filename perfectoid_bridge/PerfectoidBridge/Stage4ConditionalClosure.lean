import PerfectoidBridge.Stage3FontaineAinf
import CollatzLean.NineteenThirdPopcountSynthesis

namespace PerfectoidBridge

open Polynomial CollatzLean WittVector

noncomputable section

/-!
# Stage 4: Conditional Closure & Phase 33/34 Cycle Obstruction Bridge

Connects the three algebraic-geometry / $p$-adic Hodge stages (`Stage1BreuilKisin`,
`Stage2WittDeltaCarry`, `Stage3FontaineAinf`) directly to `CollatzLean`'s core verification
frontier at `2^27 = 134,217,728` (`StreamSieve134MB`) and Phase 33/34 cycle obstructions
(`NineteenThirdPopcountSynthesis`):

1. **Breuil–Kisin Degree ↔ Arakelov `bitLen` & Conditional `CollatzConjecture` Closure:**
   Proves `(binPoly n).natDegree + 1 = bitLen n` (`1 ≤ n`), reducing global `CollatzConjecture`
   equivalently to eventual Breuil–Kisin degree contraction (`BreuilKisinDegreeDropAbove 134217728`),
   to `+1` Eisenstein carry evaluation (`BreuilKisinPlusOneAvalancheAbove 134217728`), or to Joyal
   $\delta_2$-curvature (`Delta2AvalancheAbove 134217728`).
2. **Exact Syracuse Breuil–Kisin Eisenstein Equation & Orbit Carry Polynomials:**
   Lifts `syracuseStep` to `ℤ[X]` via `syracuseStep_binPoly_eisenstein` and identifies
   `eval 1` of the accumulated orbit polynomials (`bkOrbitPolySum`, `bkOrbitMul3CarryPoly`,
   `bkOrbitCarryPoly`) and $\delta_2$-curvatures with `sumPopcountSyracuse`, `sumMul3Carries`,
   and `sumSyracuseVal`.
3. **Fontaine $A_{\inf}$ Syracuse Halving & Odd-Step Defect Isolation:**
   Isolates the $2^v$-halving multiplication from the odd-step tilting defect
   `thetaAinf O (collatzTiltDefect t x)`.
4. **Phase 33/34 Nontrivial Cycle Obstructions:**
   Projects `syracuse_cycle_19_3_global_carry_and_pure_mul3_floors` and
   `circuit_tiers_19_3_carry_and_pure_mul3_floors` directly onto `bkOrbitPolySum`,
   `bkOrbitCarryPoly`, `bkOrbitMul3CarryPoly`, and Joyal $\delta_2$-curvature.
-/

/-! ### 1. Breuil–Kisin Degree ↔ Arakelov `bitLen` & Conditional `CollatzConjecture` -/

theorem lt_two_pow_natDegree_binPoly_add_one {n : ℕ} (hn : 1 ≤ n) :
    n < 2 ^ ((binPoly n).natDegree + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.lt_or_ge n 2 with hn2 | hn2
    · have hn1 : n = 1 := by omega
      subst hn1
      simp
    · have hhalf_pos : 1 ≤ n / 2 := by omega
      have hne : binPoly (n / 2) ≠ 0 := by
        intro hz
        have hev := congrArg (Polynomial.eval 2) hz
        simp only [eval_two_binPoly, eval_zero] at hev
        omega
      have hdeg_eq : (binPoly n).natDegree = (binPoly (n / 2)).natDegree + 1 := by
        rw [binPoly_step hn]
        have hlt_c : (Polynomial.C ((n % 2 : ℕ) : ℤ)).natDegree <
            (Polynomial.X * binPoly (n / 2)).natDegree := by
          rw [Polynomial.natDegree_C, Polynomial.natDegree_X_mul hne]
          omega
        rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt_c,
          Polynomial.natDegree_X_mul hne]
      rw [hdeg_eq, Nat.pow_succ]
      have ih' := ih (n / 2) (by omega) hhalf_pos
      omega

/-- Exact identification between Breuil–Kisin polynomial degree and Arakelov binary bit-length:
    `(binPoly n).natDegree + 1 = bitLen n` for every `1 ≤ n`. -/
theorem natDegree_binPoly_add_one_eq_bitLen {n : ℕ} (hn : 1 ≤ n) :
    (binPoly n).natDegree + 1 = bitLen n := by
  have h1 : 2 ^ (binPoly n).natDegree ≤ n := two_pow_natDegree_binPoly_le hn
  have h2 : n < 2 ^ bitLen n := lt_two_pow_bitLen n
  have hd1 : (binPoly n).natDegree < bitLen n :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt h1 h2)
  have h3 : 2 ^ (bitLen n - 1) ≤ n := two_pow_bitLen_sub_one_le n hn
  have h4 : n < 2 ^ ((binPoly n).natDegree + 1) := lt_two_pow_natDegree_binPoly_add_one hn
  have hd2 : bitLen n - 1 < (binPoly n).natDegree + 1 :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt h3 h4)
  omega

/-- Uniform Breuil–Kisin polynomial degree contraction criterion above threshold `M`. -/
def BreuilKisinDegreeDropAbove (M : ℕ) : Prop :=
  ∀ n, M < n → n % 2 = 1 →
    ∃ k, 1 ≤ k ∧ (binPoly (iterSyracuse k n)).natDegree < (binPoly n).natDegree

private theorem iterSyracuse_pos_s4 (k n : ℕ) (hn : 1 ≤ n) : 1 ≤ iterSyracuse k n := by
  induction k generalizing n with
  | zero => exact hn
  | succ k ih => exact ih (syracuseStep n) (oddPart_pos (3 * n + 1) (by omega))

theorem breuilKisinDegreeDrop_iff_syracuseBitLenDrop (M : ℕ) :
    BreuilKisinDegreeDropAbove M ↔ UniformSyracuseBitLenDropAbove M := by
  constructor
  · intro h n hn hodd
    obtain ⟨k, hk1, hdeg⟩ := h n hn hodd
    refine ⟨k, hk1, ?_⟩
    rw [← natDegree_binPoly_add_one_eq_bitLen (iterSyracuse_pos_s4 k n (by omega)),
      ← natDegree_binPoly_add_one_eq_bitLen (by omega : 1 ≤ n)]
    omega
  · intro h n hn hodd
    obtain ⟨k, hk1, hbl⟩ := h n hn hodd
    refine ⟨k, hk1, ?_⟩
    rw [← natDegree_binPoly_add_one_eq_bitLen (iterSyracuse_pos_s4 k n (by omega)),
      ← natDegree_binPoly_add_one_eq_bitLen (by omega : 1 ≤ n)] at hbl
    omega

/-- Conditional `CollatzConjecture` Closure via Breuil–Kisin Degree Contraction above `2^27`. -/
theorem bk_natDegree_drop_134m_implies_collatz (h : BreuilKisinDegreeDropAbove 134217728) :
    CollatzConjecture :=
  syracuse_bitLen_drop_134m_implies_collatz
    ((breuilKisinDegreeDrop_iff_syracuseBitLenDrop 134217728).mp h)

/-- Accumulated Breuil–Kisin Eisenstein `+1` carry polynomial across `k` odd Syracuse steps. -/
def bkSyracusePlusOneCarryPoly : ℕ → ℕ → Polynomial ℤ
  | 0, _ => 0
  | k + 1, n => bkAddCarry (3 * n) 1 + bkSyracusePlusOneCarryPoly k (syracuseStep n)

theorem eval_one_bkSyracusePlusOneCarryPoly (k n : ℕ) :
    (bkSyracusePlusOneCarryPoly k n).eval 1 = (syracuseCarrySum k n : ℤ) := by
  induction k generalizing n with
  | zero => simp [bkSyracusePlusOneCarryPoly, syracuseCarrySum]
  | succ k ih =>
    simp only [bkSyracusePlusOneCarryPoly, syracuseCarrySum, eval_add, eval_one_bkAddCarry, ih,
      Nat.cast_add]

/-- Uniform Breuil–Kisin `+1` carry-avalanche criterion above threshold `M`. -/
def BreuilKisinPlusOneAvalancheAbove (M : ℕ) : Prop :=
  ∀ n, M < n → n % 2 = 1 →
    ∃ k, 1 ≤ k ∧ ((2 * k : ℕ) : ℤ) < (bkSyracusePlusOneCarryPoly k n).eval 1

theorem breuilKisinPlusOneAvalanche_iff_uniformCarryAvalanche (M : ℕ) :
    BreuilKisinPlusOneAvalancheAbove M ↔ UniformCarryAvalancheAbove M := by
  constructor
  · intro h n hn hodd
    obtain ⟨k, hk1, hk_lt⟩ := h n hn hodd
    rw [eval_one_bkSyracusePlusOneCarryPoly] at hk_lt
    exact ⟨k, hk1, by exact_mod_cast hk_lt⟩
  · intro h n hn hodd
    obtain ⟨k, hk1, hk_lt⟩ := h n hn hodd
    refine ⟨k, hk1, ?_⟩
    rw [eval_one_bkSyracusePlusOneCarryPoly]
    exact_mod_cast hk_lt

/-- Conditional `CollatzConjecture` Closure via Breuil–Kisin `+1` Carry Avalanches above `2^27`. -/
theorem bk_plus_one_avalanche_134m_implies_collatz
    (h : BreuilKisinPlusOneAvalancheAbove 134217728) : CollatzConjecture :=
  uniform_carry_avalanche_134m_implies_collatz
    ((breuilKisinPlusOneAvalanche_iff_uniformCarryAvalanche 134217728).mp h)

/-- Cumulative Joyal `δ₂`-curvature of the `+1` carry steps across `k` Syracuse iterates. -/
def delta2SyracuseCarrySum : ℕ → ℕ → ℤ
  | 0, _ => 0
  | k + 1, n => delta2Carry (3 * n) 1 + delta2SyracuseCarrySum k (syracuseStep n)

theorem delta2SyracuseCarrySum_eq_syracuseCarrySum (k n : ℕ) :
    delta2SyracuseCarrySum k n = (syracuseCarrySum k n : ℤ) := by
  induction k generalizing n with
  | zero => simp [delta2SyracuseCarrySum, syracuseCarrySum]
  | succ k ih =>
    simp only [delta2SyracuseCarrySum, syracuseCarrySum, delta2Carry_eq_addCarries, ih,
      Nat.cast_add]

/-- Uniform Joyal `δ₂`-curvature avalanche criterion above threshold `M`. -/
def Delta2AvalancheAbove (M : ℕ) : Prop :=
  ∀ n, M < n → n % 2 = 1 →
    ∃ k, 1 ≤ k ∧ ((2 * k : ℕ) : ℤ) < delta2SyracuseCarrySum k n

/-- Conditional `CollatzConjecture` Closure via Joyal `δ₂`-curvature above `2^27`. -/
theorem delta2_avalanche_134m_implies_collatz (h : Delta2AvalancheAbove 134217728) :
    CollatzConjecture := by
  apply uniform_carry_avalanche_134m_implies_collatz
  intro n hn hodd
  obtain ⟨k, hk1, hk_lt⟩ := h n hn hodd
  rw [delta2SyracuseCarrySum_eq_syracuseCarrySum] at hk_lt
  exact ⟨k, hk1, by exact_mod_cast hk_lt⟩

/-! ### 2. Exact Syracuse Breuil–Kisin Eisenstein Equation & Orbit Carry Polynomials -/

theorem binPoly_two_pow_mul (v m : ℕ) :
    binPoly (2 ^ v * m) = Polynomial.X ^ v * binPoly m := by
  induction v with
  | zero => simp
  | succ v ih =>
    have hmul : 2 ^ (v + 1) * m = 2 * (2 ^ v * m) := by
      rw [Nat.pow_succ']
      ring
    rw [hmul, binPoly_two_mul, ih, pow_succ']
    ring

/-- Exact Syracuse Breuil–Kisin Eisenstein identity in `ℤ[X]`:
    `bkOddRaw (binPoly z) - X^(v₂(3z+1)) * binPoly (syracuseStep z) = (2 - X) * bkCarryPoly z`. -/
theorem syracuseStep_binPoly_eisenstein (z : ℕ) :
    bkOddRaw (binPoly z) - Polynomial.X ^ syracuseVal z * binPoly (syracuseStep z) =
      (2 - Polynomial.X) * bkCarryPoly z := by
  have hfac : 2 ^ syracuseVal z * syracuseStep z = 3 * z + 1 :=
    two_pow_val2_mul_oddPart (3 * z + 1) (by omega)
  rw [← binPoly_two_pow_mul, hfac]
  exact bkOddRaw_sub_binPoly_eq_eisenstein z

/-- Sum of canonical Breuil–Kisin lifts `binPoly` along `o` odd Syracuse steps. -/
def bkOrbitPolySum : ℕ → ℕ → Polynomial ℤ
  | 0, _ => 0
  | o + 1, x => bkOrbitPolySum o x + binPoly (iterSyracuse o x)

/-- Accumulated pure `×3` Breuil–Kisin carry polynomial along `o` odd Syracuse steps. -/
def bkOrbitMul3CarryPoly : ℕ → ℕ → Polynomial ℤ
  | 0, _ => 0
  | o + 1, x => bkOrbitMul3CarryPoly o x + bkAddCarry (2 * iterSyracuse o x) (iterSyracuse o x)

/-- Accumulated total `(×3 and +1)` Breuil–Kisin carry polynomial along `o` odd Syracuse steps. -/
def bkOrbitCarryPoly : ℕ → ℕ → Polynomial ℤ
  | 0, _ => 0
  | o + 1, x => bkOrbitCarryPoly o x + bkCarryPoly (iterSyracuse o x)

theorem eval_one_bkOrbitPolySum (o x : ℕ) :
    (bkOrbitPolySum o x).eval 1 = (sumPopcountSyracuse o x : ℤ) := by
  induction o with
  | zero => simp [bkOrbitPolySum, sumPopcountSyracuse, sumBelow]
  | succ o ih =>
    simp only [bkOrbitPolySum, sumPopcountSyracuse, sumBelow, eval_add, eval_one_binPoly, ih,
      Nat.cast_add]

theorem eval_one_bkOrbitMul3CarryPoly (o x : ℕ) :
    (bkOrbitMul3CarryPoly o x).eval 1 = (sumMul3Carries o x : ℤ) := by
  induction o with
  | zero => simp [bkOrbitMul3CarryPoly, sumMul3Carries, sumBelow]
  | succ o ih =>
    simp only [bkOrbitMul3CarryPoly, sumMul3Carries, sumBelow, eval_add, eval_one_bkAddCarry, ih,
      Nat.cast_add]

theorem eval_one_bkOrbitCarryPoly (o x : ℕ) :
    (bkOrbitCarryPoly o x).eval 1 = ((sumMul3Carries o x + sumSyracuseVal o x : ℕ) : ℤ) := by
  induction o with
  | zero => simp [bkOrbitCarryPoly, sumMul3Carries, sumSyracuseVal, sumBelow]
  | succ o ih =>
    simp only [bkOrbitCarryPoly, sumMul3Carries, sumSyracuseVal, sumBelow, eval_add,
      eval_one_bkCarryPoly, syracuseCarries, addCarries_mul3_plus_one_eq_syracuseVal, ih]
    push_cast
    ring

theorem bkOrbitMul3CarryPoly_coeff_nonneg (o x k : ℕ) :
    0 ≤ (bkOrbitMul3CarryPoly o x).coeff k := by
  induction o with
  | zero => simp [bkOrbitMul3CarryPoly]
  | succ o ih =>
    simp only [bkOrbitMul3CarryPoly, coeff_add]
    exact add_nonneg ih (bkAddCarry_coeff_nonneg _ _ k)

theorem bkOrbitCarryPoly_coeff_nonneg (o x k : ℕ) :
    0 ≤ (bkOrbitCarryPoly o x).coeff k := by
  induction o with
  | zero => simp [bkOrbitCarryPoly]
  | succ o ih =>
    simp only [bkOrbitCarryPoly, coeff_add, bkCarryPoly]
    exact add_nonneg ih (add_nonneg (bkAddCarry_coeff_nonneg _ _ k) (bkAddCarry_coeff_nonneg _ _ k))

/-- Cumulative pure `×3` Joyal `δ₂`-curvature along `o` odd Syracuse steps. -/
def delta2OrbitMul3Carries : ℕ → ℕ → ℤ
  | 0, _ => 0
  | o + 1, x => delta2OrbitMul3Carries o x + delta2Carry (2 * iterSyracuse o x) (iterSyracuse o x)

/-- Cumulative total `(×3 and +1)` Joyal `δ₂`-curvature along `o` odd Syracuse steps. -/
def delta2OrbitTotalCarries : ℕ → ℕ → ℤ
  | 0, _ => 0
  | o + 1, x =>
    delta2OrbitTotalCarries o x +
      (delta2Carry (2 * iterSyracuse o x) (iterSyracuse o x) +
        delta2Carry (3 * iterSyracuse o x) 1)

theorem delta2OrbitMul3Carries_eq (o x : ℕ) :
    delta2OrbitMul3Carries o x = (sumMul3Carries o x : ℤ) := by
  induction o with
  | zero => simp [delta2OrbitMul3Carries, sumMul3Carries, sumBelow]
  | succ o ih =>
    simp only [delta2OrbitMul3Carries, sumMul3Carries, sumBelow, delta2Carry_eq_addCarries, ih,
      Nat.cast_add]

theorem delta2OrbitTotalCarries_eq (o x : ℕ) :
    delta2OrbitTotalCarries o x = ((sumMul3Carries o x + sumSyracuseVal o x : ℕ) : ℤ) := by
  induction o with
  | zero => simp [delta2OrbitTotalCarries, sumMul3Carries, sumSyracuseVal, sumBelow]
  | succ o ih =>
    simp only [delta2OrbitTotalCarries, sumMul3Carries, sumSyracuseVal, sumBelow,
      delta2Carry_eq_addCarries, addCarries_mul3_plus_one_eq_syracuseVal, ih]
    push_cast
    ring

/-! ### 3. Fontaine `A_inf` Syracuse Halving & Odd-Step Defect Isolation -/

/-- Zero untilting defect on iterated `2^v`-halving/doubling steps in `PreTilt O 2`. -/
theorem ainf_even_pow_untilt_eq {O : Type*} [CommRing O] [Fact ¬IsUnit (2 : O)]
    [IsAdicComplete (Ideal.span {(2 : O)}) O] {t : PreTilt O 2} (ht : PreTilt.untilt t = 2)
    (v : ℕ) (y : PreTilt O 2) :
    PreTilt.untilt (t ^ v * y) = 2 ^ v * PreTilt.untilt y := by
  rw [map_mul, map_pow, ht]

/-- Whenever `2^v * y♯ = 3 * x♯ + 1`, the difference between the tilted `2^v`-step and the tilted
    odd Collatz step equals Fontaine's `θ` applied to `collatzTiltDefect t x`. -/
theorem syracuse_step_untilt_defect_eq {O : Type*} [CommRing O] [Fact ¬IsUnit (2 : O)]
    [IsAdicComplete (Ideal.span {(2 : O)}) O] {t : PreTilt O 2} (ht : PreTilt.untilt t = 2)
    (v : ℕ) (x y : PreTilt O 2) (hsyr : 2 ^ v * PreTilt.untilt y = 3 * PreTilt.untilt x + 1) :
    PreTilt.untilt (t ^ v * y) - PreTilt.untilt (tiltOddCollatz t x) =
      thetaAinf O (collatzTiltDefect t x) := by
  rw [ainf_even_pow_untilt_eq ht v y, hsyr, thetaAinf_collatzTiltDefect ht x]

/-! ### 4. Phase 33/34 Nontrivial Cycle Obstructions on Breuil–Kisin & `δ₂` Invariants -/

/-- Phase 34 global `2^27` nontrivial cycle obstruction transferred to Breuil–Kisin orbit
    polynomials and Joyal `δ₂`-curvature: every nontrivial cycle rotates to an odd `x ≥ 134,217,729`
    with `98,807 ≤ eval 1 (bkOrbitPolySum)`, `114,408 ≤ eval 1 (bkOrbitCarryPoly) = delta2OrbitTotalCarries`,
    and `89,681 ≤ eval 1 (bkOrbitMul3CarryPoly) = delta2OrbitMul3Carries` (hence both carry
    polynomials are strictly nonzero). -/
theorem nontrivial_cycle_bkCarry_phase34_obstruction (n p : ℕ)
    (hn : 1 ≤ n) (hp : 1 ≤ p) (hcyc : iterCollatz p n = n)
    (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    ∃ x, x % 2 = 1 ∧ 134217729 ≤ x ∧
      iterSyracuse (oddSteps p n) x = x ∧
      (98807 : ℤ) ≤ (bkOrbitPolySum (oddSteps p n) x).eval 1 ∧
      (114408 : ℤ) ≤ (bkOrbitCarryPoly (oddSteps p n) x).eval 1 ∧
      (89681 : ℤ) ≤ (bkOrbitMul3CarryPoly (oddSteps p n) x).eval 1 ∧
      (114408 : ℤ) ≤ delta2OrbitTotalCarries (oddSteps p n) x ∧
      (89681 : ℤ) ≤ delta2OrbitMul3Carries (oddSteps p n) x ∧
      bkOrbitCarryPoly (oddSteps p n) x ≠ 0 ∧
      bkOrbitMul3CarryPoly (oddSteps p n) x ≠ 0 := by
  obtain ⟨x, hxodd, hx134, hsy_eq, hpop, _hruns, hcar, hmul3⟩ :=
    syracuse_cycle_19_3_global_carry_and_pure_mul3_floors n p hn hp hcyc hnontriv
  have hpop_z : (98807 : ℤ) ≤ (bkOrbitPolySum (oddSteps p n) x).eval 1 := by
    rw [eval_one_bkOrbitPolySum]
    exact_mod_cast hpop
  have hcar_z : (114408 : ℤ) ≤ (bkOrbitCarryPoly (oddSteps p n) x).eval 1 := by
    rw [eval_one_bkOrbitCarryPoly]
    exact_mod_cast hcar
  have hmul3_z : (89681 : ℤ) ≤ (bkOrbitMul3CarryPoly (oddSteps p n) x).eval 1 := by
    rw [eval_one_bkOrbitMul3CarryPoly]
    exact_mod_cast hmul3
  have hd_tot : (114408 : ℤ) ≤ delta2OrbitTotalCarries (oddSteps p n) x := by
    rw [delta2OrbitTotalCarries_eq]
    exact_mod_cast hcar
  have hd_mul3 : (89681 : ℤ) ≤ delta2OrbitMul3Carries (oddSteps p n) x := by
    rw [delta2OrbitMul3Carries_eq]
    exact_mod_cast hmul3
  have hne_car : bkOrbitCarryPoly (oddSteps p n) x ≠ 0 := by
    intro hz
    rw [hz, eval_zero] at hcar_z
    omega
  have hne_mul3 : bkOrbitMul3CarryPoly (oddSteps p n) x ≠ 0 := by
    intro hz
    rw [hz, eval_zero] at hmul3_z
    omega
  exact ⟨x, hxodd, hx134, hsy_eq, hpop_z, hcar_z, hmul3_z, hd_tot, hd_mul3, hne_car, hne_mul3⟩

/-- Doubled Simons–de Weger `2^27` circuit tiers (`m ≤ 2,442 / 1,466 / 491`) expressed directly
    as lower bounds on `eval 1` of the Breuil–Kisin orbit carry polynomials. -/
theorem nontrivial_cycle_bkCarry_circuit_tiers
    (n p : ℕ) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4))
    (cs : List (ℕ × ℕ)) (hne : cs ≠ [])
    (hv : ValidCircuits cs n) (hsc : iterShortcut (totalStepsCircuits cs) n = n)
    (hodd_eq : totalOddCircuits cs = oddSteps p n) :
    (cs.length ≤ 2442 → ∃ x, x % 2 = 1 ∧ 134217729 ≤ x ∧ iterSyracuse (oddSteps p n) x = x ∧
      (348099 : ℤ) ≤ (bkOrbitCarryPoly (oddSteps p n) x).eval 1 ∧
      (272864 : ℤ) ≤ (bkOrbitMul3CarryPoly (oddSteps p n) x).eval 1) ∧
    (cs.length ≤ 1466 → ∃ x, x % 2 = 1 ∧ 134217729 ≤ x ∧ iterSyracuse (oddSteps p n) x = x ∧
      (581791 : ℤ) ≤ (bkOrbitCarryPoly (oddSteps p n) x).eval 1 ∧
      (456048 : ℤ) ≤ (bkOrbitMul3CarryPoly (oddSteps p n) x).eval 1) ∧
    (cs.length ≤ 491 → ∃ x, x % 2 = 1 ∧ 134217729 ≤ x ∧ iterSyracuse (oddSteps p n) x = x ∧
      (1397272 : ℤ) ≤ (bkOrbitCarryPoly (oddSteps p n) x).eval 1 ∧
      (1095278 : ℤ) ≤ (bkOrbitMul3CarryPoly (oddSteps p n) x).eval 1) := by
  have ht :=
    circuit_tiers_19_3_carry_and_pure_mul3_floors n p hn hp hcyc hnontriv cs hne hv hsc hodd_eq
  refine ⟨?_, ?_, ?_⟩
  · intro hm
    obtain ⟨x, hxodd, hx134, hsy_eq, _, _, hcar, hmul3⟩ := ht.1 hm
    refine ⟨x, hxodd, hx134, hsy_eq, ?_, ?_⟩
    · rw [eval_one_bkOrbitCarryPoly]; exact_mod_cast hcar
    · rw [eval_one_bkOrbitMul3CarryPoly]; exact_mod_cast hmul3
  · intro hm
    obtain ⟨x, hxodd, hx134, hsy_eq, _, _, hcar, hmul3⟩ := ht.2.1 hm
    refine ⟨x, hxodd, hx134, hsy_eq, ?_, ?_⟩
    · rw [eval_one_bkOrbitCarryPoly]; exact_mod_cast hcar
    · rw [eval_one_bkOrbitMul3CarryPoly]; exact_mod_cast hmul3
  · intro hm
    obtain ⟨x, hxodd, hx134, hsy_eq, _, _, hcar, hmul3⟩ := ht.2.2 hm
    refine ⟨x, hxodd, hx134, hsy_eq, ?_, ?_⟩
    · rw [eval_one_bkOrbitCarryPoly]; exact_mod_cast hcar
    · rw [eval_one_bkOrbitMul3CarryPoly]; exact_mod_cast hmul3

end

end PerfectoidBridge
