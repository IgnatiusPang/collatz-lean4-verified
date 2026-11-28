---
name: collatz-lean4-standards
description: >-
  Repository-specific Lean 4 (v4.36.0) architecture, API design, reflected certificate
  engineering, and tactic standards for CollatzLean (Mathlib-free), CollatzAnalytic, and
  CollatzSynthesis. Use whenever writing or refactoring Lean 4 functions, structures,
  inductive predicates, certificates, or proofs in this repository.
---

<!-- APAF Metadata -->
<!-- last_verified_date: 2026-11-28 -->
<!-- apaf_approved: true -->
<!-- apaf_version: "1.0" -->
<!-- apaf_org: APAF Bioinformatics -->

# CollatzLean Lean 4 (`v4.36.0`) Coding & Architecture Standards

Complements global `lean4_formalization` with repository-specific conventions across all three Lake packages.

---

## 1. Three-Package Architecture & Dependency Boundaries

| Package | Path & Namespace | Allowed Dependencies | Intended Scope & Style |
| :--- | :--- | :--- | :--- |
| **Root Core** | `CollatzLean/` (`CollatzLean`) | Pure Lean `v4.36.0` (`Init`/`Std` only, **zero Mathlib**) | Elementary `Nat`/`Int`/`Bool`/`List` definitions, reflected kernel certificates, CF cascades, and cross-multiplied Diophantine/Baker/Laurent predicates (`ScaledRhinForm23`, `EffectiveLaurent23`, `SieveFloor`). |
| **Analytic Engine** | `CollatzAnalytic/` (`CollatzAnalytic.*`) | `collatz_lean` (`..`) + `mathlib` (`v4.36.0`) | `ℝ`/`ℂ` calculus & integrals, Padé measures, Fourier operators, `Finset`/`BigOperators` word combinatorics, and unconditional discharge of `CollatzLean` analytic hypotheses ([`UnconditionalCycles.lean`](../../../CollatzAnalytic/CollatzAnalytic/UnconditionalCycles.lean)). |
| **Synthesis & Barriers** | `CollatzSynthesis/` (`CollatzSynthesis`) | `collatz_lean` + `collatz_analytic` + `mathlib` (`v4.36.0`) | Mixed-radix `(p, q)` carry polynomials, Laurent determinants, logarithmic density, `ℤ_[2]`/Witt bridges, formal barriers, and unified cross-package axiom audits. |

* **Zero Mathlib leakage into `CollatzLean/`:** Never import `Mathlib.*` under `CollatzLean/` or `CollatzLean.lean`. Express real/rational bounds by clearing denominators into `Nat`/`Int` inequalities.
* **Module layout:** Mirror Mathlib4 file stems in `CollatzAnalytic/CollatzAnalytic/<Module>.lean` under `namespace CollatzAnalytic.<Module>` unless extending the root `CollatzAnalytic` facade.

---

## 2. Designing Functions, Structures & Inductive Predicates

* **Prefer total structural recursion with `.add`/`.succ` simp lemmas:**
  Define orbits and numerators structurally on `Nat` or `List` (e.g., `iterCollatz`, `iterShortcut`, `ValidCircuits`, `totalStepsCircuits`, `wordC`), paired immediately with algebraic splitting lemmas (`iterShortcut_add`, `onesTotal_succ`, `wordC_succ`).
  * When an algorithm naturally uses fuel or bounded search (like greedy circuit parsing in [`UnconditionalTwoSwapCycles.lean`](../../../CollatzAnalytic/CollatzAnalytic/UnconditionalTwoSwapCycles.lean)), keep the fuel variable inside a `private` helper or local `have`, so public theorem signatures remain fuel-free.
* **Use `structure` for bundled invariants, recursive `def` for inductive trajectories:**
  * Bundle $\ge 4$ coordinated invariants into a clean `Prop` `structure` with descriptive field names (e.g., `IsCircularTwoSwap`, `SortedCircularSwaps`, `Approximants`) instead of nested `∧` chains.
  * Keep trajectory validity predicates recursive on `List` (`ValidCircuits`) or `Nat` (`AllOddSteps`, `AllEvenSteps`) for clean `induction` proofs.
* **Clean binders & hypotheses:**
  * Prefix intentionally unused proof parameters with `_` (e.g., `_hx_pos`, `_hA`) to keep builds warning-free.
  * Never leave dummy `True` binders in theorem signatures, and prefer minimal sufficient hypotheses (e.g., `∀ k, Odd (x k) → ...` instead of requiring unneeded everywhere-bounds).
* **Prove explicit cross-package representation bridges:**
  Whenever introducing a `Finset`, `ZMod`, or `Fin m` formulation of an existing `CollatzLean` `List`/`Nat` concept, add explicit bridge theorems (like `wordC_eq_shortcutWordDrift` in [`TwoSwapCutRotation.lean`](../../../CollatzAnalytic/CollatzAnalytic/TwoSwapCutRotation.lean) and `fin_circuits_to_validCircuits` in [`UnconditionalTwoSwapCycles.lean`](../../../CollatzAnalytic/CollatzAnalytic/UnconditionalTwoSwapCycles.lean)) so results compose cleanly.

---

## 3. Reflected Kernel Certificates (Zero `Lean.ofReduceBool`)

For large finite checks (`2^27` `DropTree` sieves, [`KrasikovLagariasPowerLaw.lean`](../../../CollatzLean/KrasikovLagariasPowerLaw.lean) `T3` trees, [`SyracuseLagAutomaton.lean`](../../../CollatzLean/SyracuseLagAutomaton.lean), [`HercherAllPairsCert.lean`](../../../CollatzLean/HercherAllPairsCert.lean)):

1. **Split Data from Logic:** Isolate raw literals (`UInt16` packed ternary trees, compressed strings, certificate arrays) in standalone `*Cert*.lean` / `*Tree*.lean` files so Lake caches `.olean` compilation independently from downstream proofs.
2. **Total `Bool` Verifier:** Write a pure terminating `check* : ... → Bool` evaluator over `Nat`/`Int`/`UInt16`.
3. **Pure-Kernel Proof:** Discharge `check* cert = true` exclusively via `rfl` or `decide` (`by decide`). Scope any needed `set_option maxRecDepth` or `set_option exponentiation.threshold` with `... in` on that single declaration. **Never** use compiler-trusted boolean reduction (`Lean.ofReduceBool`).
4. **Symbolic Soundness Lemma:** Separate computational reflection (`decide`) from the mathematical lift (`check*_sound : check* = true → ...`).

---

## 4. Lean `v4.36.0` & Mathlib4 Tactic Idioms

* **Avoid deprecated tactics:**
  * Use `push Not at h` instead of `push_neg`.
  * Use `simp only [h, ↓reduceIte]` / `simp only [h, ↓reduceDIte]` (or `simp [fn, h]`) instead of `if_pos`, `if_neg`, `dif_pos`, `dif_neg`.
  * Match `Nat.strong_induction_on` branch names with `| ind n ih =>`.
* **List & `Fin` indexing precision:**
  * Quantify proof-relevant `List.head` facts as `∀ h_ne : L ≠ [], (L.head h_ne).1 = pos`, not `(h_ne : L ≠ [] → ...)`.
  * Remember `List.getElem_zero` takes `(h : 0 < L.length)` and `Nat.mod_lt` needs an explicit positivity proof `0 < m`.
  * In `induction hk` over `h : a ≤ b`, coerce or rebind `hm' : a ≤ m := hm` before passing to `eq_or_lt_of_le`.
* **Keep `omega` and `nlinarith` fast & bounded:**
  * Never feed products of divisions (e.g., `85 * (S / k / 100)`) straight into `omega`; bind `set q := m / 100`, extract `100 * q ≤ m`, bound nonlinear products with `nlinarith` or `calc`, and finish linear steps with `omega`.
  * Normalize `-(N : ℕ)` inside `ℝ` via `push_cast` before calling `linarith`/`nlinarith` on `Real.rpow` or `Nat.cast_sub`.
* **Fast 3-second elaboration sandbox:** Test tricky Mathlib4 typeclass/lemma calls via `cd CollatzAnalytic && lake env lean --stdin` before writing 500 lines.

---

## 5. Build, Wiring & CI Verification Checklist

1. **Preserve `.lake` caches:** **Never** run `lake clean`. Use incremental `lake build` inside root, `CollatzAnalytic/`, and `CollatzSynthesis/`.
2. **Wire root exports & `#print axioms`:** Import new modules and add `#print axioms <Theorem>` checks to [`CollatzLean.lean`](../../../CollatzLean.lean), [`CollatzAnalytic.lean`](../../../CollatzAnalytic/CollatzAnalytic.lean), and/or [`CollatzSynthesis.lean`](../../../CollatzSynthesis/CollatzSynthesis.lean).
3. **Audit axioms & source hygiene (zero warnings, zero unapproved axioms):**
   * Allowed axioms only: `[propext, Classical.choice, Quot.sound]`.
   * Confirm zero `sorryAx` and zero `ofReduceBool` across all 3 packages:
     * `lake env lean CollatzLean.lean | grep -E "sorryAx|ofReduceBool"`
     * `(cd CollatzAnalytic && lake env lean CollatzAnalytic.lean) | grep -E "sorryAx|ofReduceBool"`
     * `(cd CollatzSynthesis && lake env lean CollatzSynthesis.lean) | grep -E "sorryAx|ofReduceBool"`
   * Avoid writing literal incomplete-proof keywords inside Lean comments/docstrings so automated grep scans stay clean.
4. **Repo cross-file constraints:** Keep all external URLs exclusively in [`references.md`](../../../references.md), keep `simulations/{certificates,discovery}/*.py` scripts 100% functional (zero `for` loops or comprehensions), and update [`notes/COLLATZ_PLAN.md`](../../../notes/COLLATZ_PLAN.md) & [`README.md`](../../../README.md) when adding major modules.

<!-- APAF Bioinformatics | SKILL.md | Approved | 2026-11-28 -->
