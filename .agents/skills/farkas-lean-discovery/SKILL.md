---
name: farkas-lean-discovery
description: >-
  Tight LP/SDP Farkas-duality and Lean 4 discovery loop for Collatz Lyapunov potentials,
  lag-credit tables, transducer ranking functions, and difference-inequality density bounds.
  Use whenever searching for or testing parameterized weights instead of guessing formulas by hand.
---

<!-- APAF Metadata -->
<!-- last_verified_date: 2026-11-28 -->
<!-- apaf_approved: true -->
<!-- apaf_version: "1.0" -->
<!-- apaf_org: APAF Bioinformatics -->

# Farkas + Lean 4 Discovery Loop

Turns trial-and-error over $10^3$–$10^6$ candidate weights into an exact primal-certificate / dual-barrier machine, after passing [`collatz-kill-switches`](../collatz-kill-switches/SKILL.md).

```text
  [Pass 4 Kill Switches + BARRIER_LEDGER.md] ──▶ [Scale-Free LP/SDP: A w ≤ b]
                                                           │
            ┌──────────────────────────────────────────────┴──────────────────────────────────────────────┐
            ▼ (Primal Feasible)                                                                           ▼ (LP Infeasible)
  Quantize & polish exact `ℤ` (`simulations/`)                                                  Extract `sympy.Rational` Farkas ray (`y ≥ 0, Aᵀy = 0, bᵀy < 0`)
  Emit `T3`/`DropTree`/Horner + `rfl`/`decide`                                                            │
  Prove `*_sound` + Non-Vacuity `∃ n > N₀, H n`                                          ┌────────────────┴────────────────┐
                                                                                         ▼ (Unrealizable Phantom)           ▼ (`ℕ`-Realized `n : ℕ`)
                                                                               Split conflicting state `mod 2^{M+1}`   Prove `∀ params, ∃ n` Barrier on `iterSyracuse`
                                                                               & re-solve (NOT a barrier!)             Record in `BARRIER_LEDGER.md` -> Escalate basis
```

---

## 1. Parameterize the Ansatz (`A w ≤ b`, Scale-Free)

1. Check [`BARRIER_LEDGER.md`](../../../BARRIER_LEDGER.md) first so you do not re-explore a ruled-out `∀`-class.
2. Do **not** guess numeric lag weights, potential coefficients, or threshold multipliers manually.
3. Express the candidate Lyapunov decrease, difference inequality, or transducer ranking constraint over a finite basis of residue classes $m \pmod{3^k}$ / $2^k$, binary run/gap features $(l_i, g_i)$, or stopping-time horizons $\tau(n)$ as linear constraints $A w \le b$.
4. **Keep the LP scale-free (homogeneous):** Normalize only a single reference scale (e.g., `W_0 = 1` or simplex normalization) without arbitrary narrow box caps on weight ratios that can trigger artificial LP infeasibility.
5. Keep all solver scripts compliant with [`collatz-sympy-simulation`](../collatz-sympy-simulation/SKILL.md) (loop-free AST in `simulations/certificates/*.py` and `simulations/discovery/*.py`, HiGHS `scipy.optimize.linprog(..., method="highs")` for LP pre-solving, exact integer/rational post-verification).

---

## 2. Primal Feasible Branch $\to$ Pure-Kernel Certificate + Non-Vacuity Witness

When a strictly feasible weight vector $w$ exists (positive slack on all constraints):

1. **Scale & Polish Exact Integers:** Scale `w` into exact integer weights (`D_DEN`, `UInt16`, or `Nat`) and iteratively clamp/polish violations strictly using exact integer floor arithmetic until `0` failing constraints remain (pattern: `polish_int` in `simulations/certificates/krasikov_lagarias_lp_cert.py`).
2. **Pack & Emit Lean 4 Artifacts:** Serialize weights into compact `*Cert*.lean` / `*Tree*.lean` modules (such as ternary `T3` trees in [`KrasikovLagariasPowerLaw.lean`](../../../CollatzLean/KrasikovLagariasPowerLaw.lean) or lag tables in [`SyracuseLagAutomaton.lean`](../../../CollatzLean/SyracuseLagAutomaton.lean)).
3. **Kernel Reflection & Non-Vacuity (`collatz-lean4-standards`):** Verify table inequalities solely via kernel `rfl` / `decide` (zero `Lean.ofReduceBool`), compose with symbolic soundness (`*_sound`), AND include an explicit Lean **Non-Vacuity Witness** (`example : ∃ n > N₀, H n`) for every conditional hypothesis `H` (ensuring `H` is never vacuously false).

---

## 3. Dual Infeasible Branch $\to$ Phantom-Cycle Triage & `ℕ`-Realized Barrier Theorem

When the LP solver reports infeasibility for the current basis, treat that output strictly as an untrusted rumor until audited:

1. **Extract & Exact-Verify Dual Witness:** Retrieve the Farkas multipliers $y \ge 0$ (`Aᵀ y = 0`, `bᵀ y < 0`), prune near-zero entries, and verify exact rational non-negativity and impossibility in `sympy.Rational`.
2. **`ℕ`-Realizability Triage (Anti–False-Negative Filter):** Check via CRT / backtracking whether an actual positive odd integer `n : ℕ` above threshold (`n > N₀`) traverses the active transition cycle in `y`:
   * **Phantom Cycle (Unrealizable in `ℕ` or `ℤ₂`-only ghost):** Do **NOT** abandon the ansatz—this is a false negative caused by a too-coarse finite partition. Split only the conflicting window/residue state (`mod 2^{M+1}`) and re-solve!
   * **`ℕ`-Realized Cycle / Orbit:** Genuine mathematical obstruction. Prove a **Universally Quantified Lean Barrier Theorem** (`∀ params, ∃ n : ℕ, ...`) directly on `CollatzLean.iterSyracuse` / `iterCollatz` (which simultaneously catches any bug in Python constraint generation, cf. `no_eight_step_linear_popcount_runs_lyapunov_above_134m` in [`Stage6ExperimentalValidation.lean`](../../../CollatzSynthesis/CollatzSynthesis/Stage6ExperimentalValidation.lean)), and append it to [`BARRIER_LEDGER.md`](../../../BARRIER_LEDGER.md).

---

## 4. Ansatz Escalation Rule

Only expand the basis **after** inspecting the proved Farkas Barrier Theorem's active cycle:
* 1-body Hamming weight / runs blocked by separated $1$-clusters $\to$ add 2-body zero-gap interaction $K(g_{ij}; l_i, l_j)$.
* Fixed-horizon (`≤ 8`-step) decrease blocked by transient rises $\to$ switch to state-dependent stopping time $\tau(n)$ (e.g., until gap collision or $v_2 \ge 2$).

<!-- APAF Bioinformatics | SKILL.md | Approved | 2026-11-28 -->
