# Wall 1 Guide: Non-Collatz `(2, 3)` Benchmark — Erdős's $2^H$ in Base 3 via Bridge 1

> **Status:** Open conjecture benchmark (clean two-prime + archimedean core without `+1` branching).  
> **Primary bridge:** **Bridge 1** (Object #1 `SignedBivariateCarryStokes` + Object #4 `RadixCorrelationEnergy`).

---

## 1. Target Statement

Erdős conjectured that for every $H > 8$, the base-$3$ representation of $2^H$ contains at least one digit `2`:
$$\forall H > 8, \quad \operatorname{base3Count2}(2^H) \ge 1.$$
Known sporadic solutions with `base3Count2(2^H) = 0` are $H \in \{0, 1, 2, 3, 4, 8\}$ ($2^8 = 256 = 100111_3$).

Why this wall matters for Collatz: it strips away the `+1` nonlinearity and even/odd parity switching while preserving the exact `(2 - X, 3Y - 1)` mixed-radix tension and positivity in $\mathbb{N}$.

---

## 2. Verified Starting Points in This Repository

- **2D `(p, q)` Unsigned Stokes & Erdős Specialization** (`CollatzSynthesis/CollatzSynthesis/BivariateCarryStokes.lean`):
  - `bivariate_carry_stokes_identity`:
    $$(qY - 1) X R - (p - X) Y D = X(Y^W P_{\text{right}} - P_{\text{left}}) + p Y(X^H P_{\text{bottom}} - P_{\text{top}})$$
  - `erdos_two_pow_base3_stokes_23` & `erdos_two_pow_base3_stokes_32`
- **Signed Stokes, Mixed Partial & `(1, 1)` Projections** (`CollatzSynthesis/CollatzSynthesis/SignedBivariateCarryStokes.lean`):
  - `signed_bivariate_carry_stokes_identity`
  - `signed_stokes_unit_projection` and `signed_stokes_closed_cycle_unit_conservation`
  - `signed_stokes_mixed_partial_one_one` and `signed_stokes_closed_cycle_mixed_partial`
  - `signed_stokes_row_base3_kummer_balance` (1-row `(2, 3)` halving/doubling Kummer law)
- **Base-3 Kummer Borrow & Count-2 Arithmetic** (`CollatzLean/Base3KummerBorrow.lean`):
  - `base3Sum_two_mul`, `base3Count2`, `base3DoubleCarries`

---

## 3. Universal 4-Step Research Loop

Before formalizing anything in Lean:
1. **Exact Python / SymPy lab first:** Use exact `int` / `Fraction` / `sympy` arithmetic (`simulations/` AST rules: loop-free `map`/`filter`/`reduce`).
2. **Barrier & Foil Gate:** Check `BARRIER_LEDGER.md` (`B-01`–`B-29`), allow all true small exceptions $H \in \{0, 1, 2, 3, 4, 8\}$, and test against the `(2, 4)` base-power foil.
3. **$\mathbb{N}$-Realizability Triage:** Distinguish true powers $2^H$ from synthetic `{0, 1}`-trit words that satisfy only truncated $3$-adic boundary congruences.
4. **Two-Sided Lean Closure:** Either formalize a positive structure/obstruction theorem (with an explicit witness) or record a formal Barrier Theorem (`B-30+`) proving the probed invariant family cannot separate true $2^H$ from fake `{0, 1}`-trit words.

---

## 4. Step-by-Step Proof & Exploration Playbook

### Step A — Encode `base3Count2 (2^H) = 0` inside the 2D `(2, 3)` Stokes Grid
1. Construct the `H × W` grid under `unsignedTile23` (`(3r + d)/2, (3r + d) % 2`) with `left` representing $0$ and `bottom` (or `top`) representing $2^H$ in base $3$.
2. Under the assumption `base3Count2(2^H) = 0`, every ternary digit of $2^H$ belongs to `{0, 1}` (`{0, 1}`-trit boundary condition, making the vertical polynomial $P_{\text{top}}(Y)$ or $P_{\text{bottom}}(Y)$ a $\{0, 1\}$-polynomial).

### Step B — Evaluate Beyond `(X, Y) = (1, 1)`
1. **Unit-point moments (`(1, 1)` and $\partial_X \partial_Y$):**
   - Run an exact SymPy sweep for $H \le 200$ comparing $(E(R), E(D), E_X, E_Y, E_{XY})$ on actual base-$3$ expansions of $2^H$ versus synthetic `{0, 1}`-trit lists matching $2^H \bmod 3^k$.
   - Check whether higher `(1, 1)` partial moments $(\partial_X^a \partial_Y^b)$ impose genuine obstructions or remain blind to fake $\{0, 1\}$-trit lists.
2. **Root-of-unity & algebraic-modulus specializations:**
   - **Set $X = -1$:** $(2 - X)$ evaluates to **$3$**, collapsing the binary operator directly into the ternary modulus while turning boundary sums into alternating digit sums.
   - **Set $Y = \omega$ ($\Phi_3(\omega) = \omega^2 + \omega + 1 = 0$):** $(3Y - 1)$ becomes $3\omega - 1$ ($\text{norm } 13$) and $P(Y)$ measures mod-$3$ exponent congruence of trits.
   - **Couple $X = -1$ with $Y = \omega$ or $Y = \zeta_{3^k}$:** test whether small $3$-adic periodicities in `{0, 1}`-trit strings force high carries `base3DoubleCarries` that violate $2$-adic divisibility.

### Step C — 4-Foil & `(2, 4)` Sanity Check
Verify any candidate inequality or divisibility condition:
- **Does not rule out** $H \in \{0, 1, 2, 3, 4, 8\}$ (in particular $2^8 = 256 = [1, 1, 1, 0, 0, 1]_3$).
- **Breaks cleanly** if base $3$ is replaced by base $4$ (`(2, 4)`), where $2^H$ is either $1\cdot 4^k$ or $2\cdot 4^k$.
- Does not confuse asymptotic density of digit `2` (`base3Count2 ~ W / 3`) with pointwise non-existence for large $H$.

---

## 5. Reachable Intermediate Milestones

- **Milestone W1.1 (Python Lab Diagnostic):** Exact test in `simulations/discovery/` comparing Stokes invariants at $(1, 1)$, $\partial_X \partial_Y$, $X = -1$, and $Y = \omega$ between real $2^H$ and synthetic $3$-adic `{0, 1}`-trit candidates.
- **Milestone W1.2 (Positive Theorem):** Formalize new structural bounds linking the `H`-step Kummer doubling flux `R(X, Y)` to $3$-adic carry propagation under `{0, 1}`-trit constraints (excluding large families of small-$H$ fake words).
- **Milestone W1.3 (Sharp Barrier if Needed):** If finite-order $(1, 1)$ Taylor moments fail to distinguish true $2^H$ from synthetic `{0, 1}`-trit boundary words, formalize that obstruction as a machine-checked Barrier Theorem so effort shifts immediately to $X = -1$ and cyclotomic evaluations.

<!-- APAF Bioinformatics | wall1_erdos_base23_stokes_20261129_110913.md | Approved | 2026-11-29 -->
