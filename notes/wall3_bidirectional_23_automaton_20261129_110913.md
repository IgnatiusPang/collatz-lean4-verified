# Wall 3 Guide: Bidirectional `(2, 3)` Transfer Automaton — Bridge 3 + Planned 7th Object

> **Status:** Most immediately actionable wall (`CollatzLean`, pure kernel, Phase 65 candidate).  
> **Primary bridge:** **Bridge 3** (Object #1 `OverflowCarryTransducer` + Object #6 `ClusterCollisionCalculus` + backward $3^t$-adic ancestor filter).

---

## 1. Target Statement

Closing the global divergence wall (`NoDivergentOrbits`) requires controlling trajectories *after* an odd residue overflows the `W = 20` LSB window (`93.95%` shielded by `AdaptiveCarrySieve20`) and proving that high-carry "whip" states like `B-29`'s Pre-Mersenne Whip (`715,827,881 ↦ 2^29 - 1 ↦ 805,306,367`) cannot regenerate indefinitely without dropping in a joint `(2, 3)` metric.

---

## 2. Verified Starting Points in This Repository

- **Forward Overflow Carry-Transfer Operator** (`CollatzLean/OverflowCarryTransducer.lean`):
  - `exists_first_overflow`: every odd $r_0$ overflows every window $W \ge 1$ by some step $1 \le t \le W$.
  - `overflow_carry_transfer`: for every upper block $u \in \mathbb{N}$:
    $$\operatorname{iterSyracuse}\; t\; (2^W u + r_0) = \operatorname{oddPart}\!\big(3^t u + 2^{S_t - W}\operatorname{syracuseStep}(\operatorname{iterSyracuse}\;(t - 1)\;r_0)\big).$$
- **Adaptive Stage-2 Sieve (`W = 20`)** (`CollatzLean/AdaptiveCarrySieve20.lean`):
  - `adaptive_sieve20_density`: shields `492,557 / 524,288` ($\approx 93.95\%$) odd residues mod $2^{20}$, leaving `31,731` unshielded residues (explicitly enumerable!).
- **Tape Commutation & Burnout Calculus** (`CollatzLean/ClusterCollisionCalculus.lean`, `CollatzLean/PreMersenneWhip.lean`, `CollatzSynthesis/CollatzSynthesis/PreMersenneWhipBarrier.lean`):
  - `rising_streak_burnout`, `mod3_mersenne_jump_shield`, `clusterTape_iterExact_sound`, `preMersenne_whip`, and `B-29` (`no_streak_burnout_popcount_lyapunov_above_134m`).
- **Backward $3^t$-adic & Mod-9 Ancestor Filter** (`CollatzLean/OverflowTapeAncestorBridge.lean`):
  - `overflow_transducer_commutes_iterExact`, `overflow_two_register_tape_handoff`
  - `syracuse_ancestor_mod_three`, `mersenne_ancestor_filter`
  - `iterSyracuse_affine_eq`, `iterSyracuse_ancestor_mod_three_pow`, `mersenne_ancestor_mod_three_pow`
  - `mersenne_two_step_ancestor_mod_nine`, `mersenne_v2_two_orphan_mod_six`, `mersenne_v2_two_v1_parity`

---

## 3. Core Structural Lever: The Post-Overflow $3^t$-adic Lock

Look at `overflow_carry_transfer` modulo $3^t$:
$$3^t u + q_{r_0} \equiv q_{r_0} \pmod{3^t} \qquad \text{for EVERY upper block } u \in \mathbb{N}!$$
The unknown upper part $u$ vanishes identically modulo $3^t$. Thus, the finite LSB residue $r_0 \bmod 2^W$ determines the post-overflow $3^t$-adic residue (up to the power of $2$ stripped inside `oddPart`), independent of arbitrarily huge $u$!

---

## 4. Universal 4-Step Research Loop

1. **Exact Python / Farkas LP Lab first:** Keep `simulations/` AST strictly loop-free (`map`/`filter`/`reduce`) and use `sympy`/exact `Fraction`/`HiGHS` LP via `farkas-lean-discovery`.
2. **4-Foil + Barrier Gate:** Check `BARRIER_LEDGER.md` (especially `B-01..B-29`: notably `B-28` local density/gap traps and `B-29` `preMersenneSeed`).
3. **$\mathbb{N}$-Realizability Triage:** Whenever the LP is infeasible on the coupled `(mod 2^W, mod 3^k)` graph, use CRT mod $2^W \cdot 3^k$ + `B-29` seeds to check whether the Farkas dual cycle is a coarse phantom or a genuine integer trajectory above $2^{27}$.
4. **Two-Sided Lean Closure:** Formalize either the positive drift/pruning theorem (with `> 2^27` non-vacuity witness) or a universal Barrier Theorem (`B-30+`).

---

## 5. Step-by-Step Proof & Exploration Playbook (Phase 65 Blueprint)

### Step A — Prove the Forward $3^t$-adic Overflow Output Lock (`OverflowTapeAncestorBridge.lean`)
For every odd $r_0$ and window $W \ge 1$ with first overflow $t$, let $q_{r_0} := 2^{S_t - W}\,\operatorname{syracuseStep}(\operatorname{iterSyracuse}\;(t - 1)\;r_0)$ and $e(u) := \operatorname{val}_2(3^t u + q_{r_0})$. Prove in pure Lean 4:
$$2^{e(u)} \cdot \operatorname{iterSyracuse}\; t\; (2^W u + r_0) \equiv q_{r_0} \pmod{3^t} \qquad \forall u \in \mathbb{N}.$$
Notice $2^{e(u)} \bmod 3^t$ only cycles through the finite multiplicative subgroup $\langle 2 \rangle \le (\mathbb{Z}/3^t\mathbb{Z})^\times$ (of order $2 \cdot 3^{t - 1}$), constraining the output residue mod $3^t$ to at most a tiny subset of classes!

### Step B — Build the Backward $3^k$-adic Ancestor Automaton (7th Object) in Python
1. For $k \in \{1, 2, 3, 4\}$, enumerate all pairs $(r \bmod 3^k, v \bmod \varphi(3^k))$ compatible with $2^v \cdot \operatorname{syracuseStep}(m) \equiv 1 \pmod 3$ and iterated backward steps (`iterSyracuse t m` affine congruence mod $3^t$).
2. Compute the surviving fraction modulo $3^k$ for:
   - exact Mersenne targets $2^B - 1$,
   - Pre-Mersenne Whip seeds (`preMersenneSeed m`),
   - general $3$-adic states that can feed high-carry chains.

### Step C — Intersect Forward `W = 20` Survivors with Backward $3^k$-adic Whip Filters
1. Extract the `31,731` unshielded odd residues modulo $2^{20}$ from `AdaptiveCarrySieve20`.
2. For each unshielded $r_0$, compute its first-overflow step $t(r_0) \le 20$ and forced $q_{r_0} \bmod 3^{t(r_0)}$.
3. Intersect the forced post-overflow orbit of $\langle 2 \rangle^{-1} q_{r_0} \bmod 3^{\min(t, k)}$ with the backward whip/Mersenne ancestor set mod $3^k$:
   - Classify which unshielded residues can **never** land on a whip/Mersenne state for *any* $u \in \mathbb{N}$.
   - Measure how much of the remaining `6.05%` (`31,731 / 524,288`) unshielded mass is either forced to drop within $t + 1$ steps or permanently locked out of whip regeneration.

### Step D — Coupled `(mod 2^W, mod 3^k)` Farkas LP & 4-Foil Verification
1. Construct the finite quotient Markov / transition graph over state pairs $(r \bmod 2^W,\, s \bmod 3^k)$ (using multi-step overflow edges `(2^W u + r_0) ↦ iterSyracuse t(...)`, NOT 1-step linear maps already killed by `B-27`/`B-28`/`B-29`).
2. Run a Farkas LP to search for a bounded-step contraction / ranking potential on the coupled automaton.
3. **4-Foil check:**
   - **`3n - 1` (`5, 17`):** verify mod-$3^t$ sign flips (`2^v S(m) ≡ 2 mod 3`), separating `+1` and `-1`.
   - **`5n + 1` (`13, 17`):** verify $3^t u + q \to 5^t u + q$, so the upper block $u$ does **not** vanish modulo $3^t$ — breaking the $3^t$-adic lock cleanly!
   - **`ℤ[1/6]` ghost `-5/7`:** states are finite residues in $\mathbb{N}$ ($\bmod 2^W$ and $\bmod 3^k$).
   - **Density-1 vs. pointwise:** test explicit CRT witnesses above $2^{27}$ (`B-29`'s `477,218,587` and `3,817,748,705`) on every candidate transition rule.

---

## 6. Reachable Phase 65 Milestones

- **Milestone W3.1 (`CollatzLean` Lock Lemma):** Formalize `overflow_post_state_mod_three_pow` in [OverflowTapeAncestorBridge.lean](../CollatzLean/OverflowTapeAncestorBridge.lean).
- **Milestone W3.2 (Python Coupled Automaton & LP Scan):** Quantify how many of the `31,731` unshielded `W = 20` residues are pruned or bounded when coupled to mod-$9$ / mod-$27$ / mod-$81$ ancestor sets.
- **Milestone W3.3 (Lean Automaton Certificate or Sharp Barrier `B-30`):** Either certify an improved bidirectional pruning/contraction bound modulo $2^{20} \cdot 3^k$ in `CollatzLean`, or isolate the exact CRT `> 2^27` cycle defeating the quotient state space as Barrier `B-30`.

<!-- APAF Bioinformatics | wall3_bidirectional_23_automaton_20261129_110913.md | Approved | 2026-11-29 -->
