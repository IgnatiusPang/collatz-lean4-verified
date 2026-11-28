---
name: collatz-sympy-simulation
description: >-
  Repository guidelines and workflows for using SymPy, mpmath, exact integer/rational
  Python, and NumPy/SciPy to explore Collatz hypotheses, run multi-foil simulations,
  solve LP/Farkas dualities, and emit Lean 4 certificates and linear_combination witnesses.
---

<!-- APAF Metadata -->
<!-- last_verified_date: 2026-11-28 -->
<!-- apaf_approved: true -->
<!-- apaf_version: "1.0" -->
<!-- apaf_org: APAF Bioinformatics -->

# Collatz SymPy & Exact-Simulation Workflow

Standardizes how Python (`sympy`, `mpmath`, `fractions`, `decimal`, `numpy`, `scipy`) is used in this repository to explore mathematical conjectures, stress-test against formal foils, solve LP/Farkas optimization systems, and emit exact witnesses for Lean 4.

---

## 1. Exact Arithmetic & Code Hygiene Rules

* **Never rely on IEEE-754 `float` for number-theoretic claims:**
  Orbits past $2^{53}$, continued-fraction convergents (`c[63]`), and small linear forms $|S \log 2 - A \log 3| < 10^{-30}$ silently lose precision in 64-bit `float`.
  * Use Python `int`, `fractions.Fraction`, `sympy.Integer` / `sympy.Rational`, and `decimal.Decimal` (`prec >= 180`) or `mpmath.mp.dps >= 180`.
  * Use `float` / `numpy` **only** for fast vectorized pre-scans or HiGHS LP warm-starts; **always** re-verify every candidate inequality in exact `int` / `sympy.Rational` before drawing conclusions or emitting Lean 4 artifacts.
* **Fast bitwise Collatz primitives (`int`):**
  * Exact $v_2(m)$: `(m & -m).bit_length() - 1` (`m > 0`).
  * Hamming weight: `n.bit_count()`.
  * Exact $2$-adic Hensel inverse mod $2^k$: `pow(3 ** a, -1, 1 << k)` (pattern in [`hercher_chain_of_minima.py`](../../../simulations/certificates/hercher_chain_of_minima.py)).
* **Loop-free `simulations/` standard (plus scratch discipline):**
  * Persistent scripts in `simulations/certificates/` and `simulations/discovery/` **must contain zero `for` / `async for` loops and zero list/set/dict/generator comprehensions**. Write `map`, `filter`, `functools.reduce`, vectorized `numpy`, or bounded `while` state machines (see [`krasikov_lagarias_lp_cert.py`](../../../simulations/certificates/krasikov_lagarias_lp_cert.py)). (Archived Phase 36–37 baseline scripts live separately in `simulations/barriers/`.)
  * Keep ephemeral probes in the session scratch directory; never scatter temporary scripts in the repository root.

---

## 2. SymPy Patterns for Hypothesis Discovery & Lean 4 Witness Synthesis

### A. Polynomial & Cyclotomic `linear_combination` Witnesses
When proving identities modulo a cyclotomic or Eisenstein polynomial (e.g., $\Phi_9(\zeta) = \zeta^6 + \zeta^3 + 1$ in [`SyracuseFourierRecurrence.lean`](../../../CollatzAnalytic/CollatzAnalytic/SyracuseFourierRecurrence.lean) or $(X - 2)$ quotients in [`Stage1BreuilKisin.lean`](../../../CollatzSynthesis/CollatzSynthesis/Stage1BreuilKisin.lean)), compute the exact cofactor polynomial with `sympy.div` / `sympy.rem` so Lean 4 closes the goal in one line:
```python
import sympy as sp

z = sp.Symbol("z")
phi9 = z**6 + z**3 + 1
expr = sp.Rational(1856, 3969) + sp.Rational(20, 81) * z  # reduced target diff
q_poly, r_poly = sp.div(target_expr, phi9, z, domain="QQ")
assert r_poly == 0
```

### B. Exact Kernel Extrema & Rational Subdivision Meshes
Before writing a piecewise `by_cases` proof like `kernel_bound` in [`TwoLogBounds.lean`](../../../CollatzAnalytic/CollatzAnalytic/TwoLogBounds.lean), locate exact maxima with `sympy.diff` + `sympy.real_roots` and emit a minimal exact rational partition `[p_i / q_i, p_{i+1} / q_{i+1}]` verified by `sympy.Rational`:
```python
u = sp.Symbol("u", real=True)
K = (u - 8)**2 * (9 - u)**3 * (12 - u)**6 / u**6
crit = sp.real_roots(sp.Poly(sp.together(sp.diff(K, u)).as_numer_denom()[0], u))
```

### C. Determinants, Nullspaces & $\mathbb{Z}[1/6]$ Rational Cycles
* **Padé / Laurent interpolation matrices:** Build matrices over `ZZ`/`QQ` via `sp.Matrix(...)`, checking `.det()`, `.rank()`, and `.nullspace()` before proving non-vanishing in Lean 4.
* **Rational Lorenz cycles & $p \ge 5$ poles:** Evaluate $x_0 = \text{Rational}(C(w), 2^S - 3^A)$ and inspect `sp.factorint(x_0.q)` to test whether a periodic word generates an integer cycle or a non-integer $\mathbb{Z}[1/6]$ ghost cycle.

---

## 3. Adversarial Multi-Foil Simulation & LP / Farkas Discovery Loop

Pair simulations directly with [`collatz-kill-switches`](../collatz-kill-switches/SKILL.md) before attempting any Lean 4 proof:

1. **4-Foil Adversarial Test Battery:**
   Evaluate every candidate potential $V(n)$ or transition inequality across:
   * **Hard $3n + 1$ families:** Mersenne blocks $2^a - 1$, near-Mersenne $2^a + 2^b - 1$, sparse high-bit clusters, and known high-stopping-time seeds.
   * **$3n - 1$ foil:** Fixed cycles `5` and `17` ($V$ *must* fail to decrease around the cycle).
   * **$5n + 1$ foil:** Fixed cycles `13`, `17` and random odd orbits.
   * **$\mathbb{Z}_2 \cap \mathbb{Q}$ foil:** Rational cycle `-5/7` (verify why $V$ separates $\mathbb{N}$ from $\mathbb{Z}[1/6]$).
2. **LP Primal vs. Farkas Dual Discovery (`scipy.optimize.linprog(..., method="highs")`):**
   * **Feasible Primal $\to$ Lean 4 Kernel Certificate:** Quantize LP solution to exact integers (`D_DEN`, `UInt16`), polish strictly by integer arithmetic (`rhs // D_DEN`), emit Lean 4 `*Cert*.lean` / `T3` / `DropTree` files, and follow [`collatz-lean4-standards`](../collatz-lean4-standards/SKILL.md) for pure-kernel `rfl` / `decide`.
   * **Infeasible Primal $\to$ Farkas Barrier Theorem:** Extract the active dual ray from HiGHS, verify exact non-negative Farkas combination with `sympy.Rational`, reduce support to a minimal adversarial cycle of bit/residue transitions, and formalize the impossibility as a Lean 4 Barrier Theorem (cf. `no_eight_step_linear_popcount_runs_lyapunov_above_134m` in [`Stage6ExperimentalValidation.lean`](../../../CollatzSynthesis/CollatzSynthesis/Stage6ExperimentalValidation.lean)).

---

## 4. Verification Gate for Python Scripts (`simulations/`)

Before committing any script under `simulations/certificates/` or `simulations/discovery/`, verify both execution assertions and loop-free AST compliance in one command:
```zsh
python3 simulations/<subdir>/<script>.py && python3 -c '
import ast, pathlib
tree = ast.parse(pathlib.Path("simulations/<subdir>/<script>.py").read_text())
banned = (ast.For, ast.AsyncFor, ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)
hits = list(filter(lambda n: isinstance(n, banned), ast.walk(tree)))
assert not hits, f"Loop/comprehension violation: {hits}"
print("AST CLEAN")
'
```

<!-- APAF Bioinformatics | SKILL.md | Approved | 2026-11-28 -->
