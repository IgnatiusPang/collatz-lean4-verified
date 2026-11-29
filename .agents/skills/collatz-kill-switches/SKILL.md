---
name: collatz-kill-switches
description: >-
  MANDATORY repository gate for proposing, evaluating, or formalizing any new Collatz
  invariant, Lyapunov potential, cohomology, metric, or proof strategy. Requires testing
  every candidate construction against the four machine-checked formal foils (+1 vs -1
  carry foil, N vs Z[1/6] ghost-cycle foil, 3n+1 vs 5n+1 slope foil, and density-1
  blindness foil) before implementation.
---

<!-- APAF Metadata -->
<!-- last_verified_date: 2026-11-28 -->
<!-- apaf_approved: true -->
<!-- apaf_version: "1.0" -->
<!-- apaf_org: APAF Bioinformatics -->

# Collatz Kill Switches: Mandatory Four-Foil Pre-Implementation Gate

Before investing effort into any new invariant, cohomology, Lyapunov potential, metric, or global Collatz proof strategy in this repository, **gate the idea through all four machine-checked formal foils first**.

> [!CAUTION]
> If a candidate construction survives on **any** of these four foils, it **cannot** prove the Collatz conjecture. Do not implement it as a proof attempt—either redesign the construction to break on the surviving foil, or formalize the failure explicitly as a Barrier Theorem.

---

## 1. The Four Mandatory Kill Switches

1. **The $+1$ vs. $-1$ Carry Foil ([`CollatzLean/NegativeCycles.lean`](../../../CollatzLean/NegativeCycles.lean)):**
   $3n - 1$ has the exact same archimedean drift ($\frac{3}{4}$), $2$-adic Haar measure, and $(\mathbb{Z}/3^N\mathbb{Z})^\times$ Markov mixing as $3n + 1$, yet loops at $5$ and $17$. Your mechanism **must** use the asymmetry between $+1$ trailing-$1$ carry avalanches and $-1$ stalls (or evaluations like $X = -1$ in [`CollatzSynthesis/CollatzSynthesis/Stage7Gen2Validation.lean`](../../../CollatzSynthesis/CollatzSynthesis/Stage7Gen2Validation.lean)).

2. **The $\mathbb{N}$ vs. $\mathbb{Z}[1/6]$ Ghost-Cycle Foil ([`CollatzSynthesis/CollatzSynthesis/AdelicLieCrossRatio.lean`](../../../CollatzSynthesis/CollatzSynthesis/AdelicLieCrossRatio.lean), [`CollatzSynthesis/CollatzSynthesis/PerfectoidFractalDim.lean`](../../../CollatzSynthesis/CollatzSynthesis/PerfectoidFractalDim.lean)):**
   Purely $2$-adic, $3$-adic, or smooth/ergodic completions cannot isolate $\mathbb{N}$ ($\dim_H(\mathbb{N}) = 0$ in $\mathbb{Z}_2$) from rational cycles like $-5/7$ whose reduced denominators carry primes $p \ge 5$. Your mechanism **must** break on non-integer $\mathbb{Z}_2 \cap \mathbb{Q}$ periodic orbits.

3. **The $3n + 1$ vs. $5n + 1$ Slope Foil ([`CollatzLean/MultiplierBarrier.lean`](../../../CollatzLean/MultiplierBarrier.lean)):**
   $5n + 1$ preserves $+1$ carry avalanches yet cycles at $13, 17$ and diverges on density $1$; your construction **must** break when $\log_2 3 < 2$ becomes $\log_2 5 > 2$.

4. **The Density-$1$ Blindness Foil ([`CollatzSynthesis/CollatzSynthesis/Stage5BarriersAndControl.lean`](../../../CollatzSynthesis/CollatzSynthesis/Stage5BarriersAndControl.lean)):**
   Bulk measure-theoretic contraction is provably blind to finite cycles and zero-density exceptional orbits; any claim targeting `NoNontrivialCycles` or pointwise `NoDivergentOrbits` **must** constrain every individual trajectory rather than hold only almost everywhere.

---

## 2. Mandatory Execution Protocol

Before authoring Lean 4 modules or proposing a full-conjecture architecture, output an explicit 4-row Kill-Switch Check:

| Kill Switch | Required Failure Mode | Concrete Check on Candidate Construction |
| :--- | :--- | :--- |
| **1. $+1$ vs. $-1$ ($3n - 1$)** | Must fail when `+1` becomes `-1` | Identify the exact step/axiom violated at `5` / `17` or `X = -1` |
| **2. $\mathbb{N}$ vs. $\mathbb{Z}[1/6]$** | Must fail on `-5/7` / `p ≥ 5` poles | Identify where integrality in `ℕ` vs `ℤ_2 ∩ ℚ` is forced |
| **3. $3n + 1$ vs. $5n + 1$** | Must fail when `log₂ 3 < 2` flips | Show why `5n + 1` cycles (`13`, `17`) or density-1 expansion violates it |
| **4. Density-$1$ Blindness** | Must not rely solely on `μ`-a.e. drift | Verify pointwise (all `n ≥ 1` or `n > 2^27`) rather than density-1 control |

If **any** cell fails to break the candidate construction, halt the proof attempt immediately: either refine the ansatz or record the counterexample as a new Lean 4 Barrier Theorem.

### Fifth audit case (odd shift `3n + 13`)

The Object #1 law bundle (`OverflowLawsD 3 d false`) holds for every `d ≡ 1 (mod 12)`, and `3n + 13` has primitive cycles through `211` and `131` (`CollatzLean/GenAffineStepOddD.lean`, `CollatzSynthesis/CollatzSynthesis/ConeKillSwitchAuditV8.lean`: `cone_audit_five_cases`). A candidate that uses only affine-step, window-transfer, `mod4_drop` and `mersenne_shield` facts therefore applies to `3n + 13` and cannot exclude cycles. After the four foils, check the candidate at `3n + 13` (`211`, `131`) and name the law that breaks there; for the current cone it is integrality (`13 ∤ 211`).

<!-- APAF Bioinformatics | SKILL.md | Approved | 2026-11-28 -->
