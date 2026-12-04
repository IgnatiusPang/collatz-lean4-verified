# Collatz Repository Mandatory Gate (`collatz-kill-switches`)

Before proposing, designing, evaluating, or formalizing any new Collatz invariant, cohomology, Lyapunov potential, metric, or global proof strategy (`NoNontrivialCycles` / `NoDivergentOrbits`) in this repository, you **MUST** read and execute the mandatory repository skill [`.agents/skills/collatz-kill-switches/SKILL.md`](.agents/skills/collatz-kill-switches/SKILL.md).

Specifically, every candidate construction **must** be explicitly tested against and broken by all four machine-checked formal foils before implementation:

1. **The $+1$ vs. $-1$ Carry Foil** (`CollatzLean/NegativeCycles.lean`, `CollatzSynthesis/CollatzSynthesis/Stage7Gen2Validation.lean`): must break on $3n - 1$ (`5`, `17`) and distinguish $+1$ carry avalanches from $-1$ stalls.
2. **The $\mathbb{N}$ vs. $\mathbb{Z}[1/6]$ Ghost-Cycle Foil** (`CollatzSynthesis/CollatzSynthesis/AdelicLieCrossRatio.lean`, `CollatzSynthesis/CollatzSynthesis/PerfectoidFractalDim.lean`): must isolate $\mathbb{N}$ from non-integer rational cycles like $-5/7$ carrying $p \ge 5$ denominators.
3. **The $3n + 1$ vs. $5n + 1$ Slope Foil** (`CollatzLean/MultiplierBarrier.lean`): must preserve $+1$ sensitivity while breaking when $\log_2 3 < 2$ becomes $\log_2 5 > 2$ (`13`, `17`).
4. **The Density-$1$ Blindness Foil** (`CollatzSynthesis/CollatzSynthesis/Stage5BarriersAndControl.lean`): must not confuse almost-everywhere contraction with pointwise exclusion of finite cycles or zero-density outliers.

## Barrier Ledger Gate (`BARRIER_LEDGER.md`)

- Before proposing, designing, or testing any new invariant, Lyapunov potential, transducer, or cycle-exclusion mechanism, **read [`BARRIER_LEDGER.md`](BARRIER_LEDGER.md)** to confirm the exact universally quantified function space is not already proved dead—and inspect the live escape directions (trusting the exact Lean `∀` theorem signature, never over-reading prose).
- Whenever an experiment produces a new machine-checked Lean Barrier Theorem, **append a row to [`BARRIER_LEDGER.md`](BARRIER_LEDGER.md)** in the same turn.

## Anti-Treadmill Structural Gate (`collatz-anti-treadmill`)

Before proposing, planning, or implementing any research track or Lean module, read and enforce [`.agents/skills/collatz-anti-treadmill/SKILL.md`](.agents/skills/collatz-anti-treadmill/SKILL.md): strictly reject incremental finite-`m` Hercher bumps, `+1`/`+k`-bit `SieveFloor` or `popcount` extensions, and bounded-`S` brute-force `decide` tables in favor of universal (`m → ∞`, `∀ S`, `∀ n`, `∀ p`) algebraic, Diophantine, or formal-barrier theorems.

## Two-Sided Lean Kernel Audit (Zero False Positives & Zero False Negatives)

Treat all Python, SymPy, and LP solver outputs (`feasible` or `infeasible`) strictly as untrusted rumors until both directions are kernel-verified directly against `CollatzLean` (`collatz`, `syracuseStep`, `iterSyracuse`):

1. **Anti–False-Positive Gate (Primal / Claimed Success):** Never accept floating-point slack or finite-seed empirical sampling as proof. Every positive Lean theorem MUST include:
   - An exact integer/rational certificate verified via `rfl`/`decide` (zero `ofReduceBool`) paired with a symbolic `∀ n : ℕ` soundness proof, AND
   - An explicit **Non-Vacuity Witness** (`example : ∃ n > N₀, H n`) in the same Lean file for any conditional hypothesis `H` so vacuous theorems (`False → ...`) cannot slip through.
2. **Anti–False-Negative Gate (Dual / Apparent Failure):** Never abandon an ansatz solely because Python or an LP solver reports `"infeasible"`. Every negative outcome MUST undergo **`ℕ`-Realizability Triage**:
   - Check (via CRT / backtracking) whether the Farkas dual cycle or counterexample is realized by an actual positive integer `n : ℕ` above threshold—as opposed to a coarse-window **phantom cycle** or `$2$-adic` rational ghost like `-5/7`. If unrealizable in `ℕ`, refine the partition window/modulus instead of discarding the ansatz.
   - Prove any genuine obstruction as a **Universally Quantified Lean Barrier Theorem** (`∀ params, ∃ n : ℕ, ...`) directly on `iterSyracuse` / `iterCollatz` (immediately catching Python matrix bugs and artificial LP weight caps).

## Lean 4 Coding & Architecture Standards (`collatz-lean4-standards`)

When authoring, editing, or refactoring Lean 4 modules, functions, structures, inductive predicates, or reflected certificates in this repository, read and follow [`.agents/skills/collatz-lean4-standards/SKILL.md`](.agents/skills/collatz-lean4-standards/SKILL.md) (three-package Mathlib-free/`CollatzAnalytic`/`CollatzSynthesis` separation, zero `ofReduceBool` / `sorryAx`, explicit representation bridges, and Lean `v4.36.0` tactic standards).

## SymPy & Python Simulation Standards (`collatz-sympy-simulation`)

When using Python or SymPy to explore hypotheses, run multi-foil simulations, solve LP/Farkas dualities, or synthesize exact witnesses and Lean 4 certificates, read and follow [`.agents/skills/collatz-sympy-simulation/SKILL.md`](.agents/skills/collatz-sympy-simulation/SKILL.md) (exact `int`/`Rational`/`mpmath` arithmetic, loop-free `simulations/` AST compliance, and `sympy`/HiGHS witness verification).

## LP / Farkas Potential & Certificate Discovery (`farkas-lean-discovery`)

Whenever searching for or testing a candidate Lyapunov potential, lag-credit table, transducer ranking, or difference-inequality density bound (after passing `collatz-kill-switches`), you **MUST** read and follow [`.agents/skills/farkas-lean-discovery/SKILL.md`](.agents/skills/farkas-lean-discovery/SKILL.md) rather than guessing weights by hand.

## Mandatory Git Push & Zenodo Sync Gate (`zenodo-git-push-sync`)

Whenever pushing commits to `origin` (`git push`), you **MUST** read and follow [`.agents/skills/zenodo-git-push-sync/SKILL.md`](.agents/skills/zenodo-git-push-sync/SKILL.md):
- Bump `CITATION.cff` and `.zenodo.json` (`python3 scripts/zenodo_deposit.py --bump patch` or `minor`) before committing, keeping `doi: "10.5281/zenodo.24649154"` (Concept RecID `24649154`).
- Stage only explicit committed file paths (never `git add .` / `-A` while dirty working-tree items exist).
- Run `python3 scripts/zenodo_deposit.py --sync-push` to tag `vX.Y.Z`, push `main` + `vX.Y.Z`, archive strictly from committed Git history, and publish the new Zenodo Version DOI.

<!-- APAF Bioinformatics | AGENTS.md | Approved | 2026-12-04 -->
