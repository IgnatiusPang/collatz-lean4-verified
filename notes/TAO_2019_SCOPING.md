# Step 5 Scoping Study: Formalizing `tao2019` (`TaoAlmostBoundedOrbits`)

> **Completion Status (2026-11-30):** **SUPERSEDED & COMPLETED** by [`tao_2019_formalization_plan.md`](tao_2019_formalization_plan.md) (`M1–M6`). Unconditional `theorem tao_almost_bounded_orbits : TaoAlmostBoundedOrbits` is now formally verified in [`../CollatzSynthesis/CollatzSynthesis/TaoAlmostBoundedProof.lean`](../CollatzSynthesis/CollatzSynthesis/TaoAlmostBoundedProof.lean) (paired with barrier `B-06` and wired into [`../CollatzSynthesis/CollatzSynthesis/BiRadixCarrySystem.lean`](../CollatzSynthesis/CollatzSynthesis/BiRadixCarrySystem.lean)). The original earlier-phase scoping text below is retained for historical context.

> **Target Reference:** `tao2019` in `references.md`  
> **Verdict:** **No-Go for full formalization right now** (~6,500–9,500 LOC of specialized harmonic/entropy/renewal analysis on top of missing prerequisite infrastructure; furthermore, by `Stage5BarriersAndControl.tao_almost_bounded_blind_to_bounded_exceptions`, it leaves both global Collatz frontiers open). A scoped ~400-LOC characteristic-function intermediate milestone is identified below if ever prioritized.

---

## 1. Target Formal Statements

1. **Primary Target (`CollatzSynthesis.LogarithmicDensity.TaoAlmostBoundedOrbits`):**
   ```lean
   def TaoAlmostBoundedOrbits : Prop :=
     ∀ f : ℕ → ℝ, Filter.Tendsto f Filter.atTop Filter.atTop →
       HasLogDensityOne {n : ℕ | ∃ k, (iterCollatz k n : ℝ) ≤ f n}
   ```
   Equivalent form (already linked in `LogarithmicDensity.lean` via `abel_summation_logWeight`): for any `f(n) → ∞`, the logarithmic density of integers whose minimum Collatz iterate satisfies `CollatzMin n ≤ f n` equals `1`.
2. **Weakened Finite-Scale Target (Tao Proposition 1.14 / First-Passage Density):**
   Fix `ε > 0`, threshold `N₀(ε)`, and large `M`. Show that `logDensity(M, {n ≤ M : ∃ k, iterCollatz k n ≤ f(n)}) ≥ 1 - ε` after `k ≍ ⌊κ log N⌋` Syracuse steps mod `3^n`.

---

## 2. Already Formalized in This Repository (~20% of Structural Preliminaries)

| Repository Module | Already Verified Components |
| :--- | :--- |
| `CollatzSynthesis/LogarithmicDensity.lean` | `logWeight`, `logWeight_true` (`= harmonic N`), `abel_summation_logWeight`, `natDensityOne_implies_logDensityOne`, `HasLogDensityOne`, `TaoAlmostBoundedOrbits`. |
| `CollatzSynthesis/SyracuseCharacterBridge.lean` | `(ℤ/3^kℤ)ˣ` additive character orthogonality (`addChar_zmod_orthogonality`), `ℓ¹ → ℓ^∞` Fourier bound (`norm_charPairingMod3Pow_le_l1NormInt`), level-`3^k` normalization & `8 : 1` skew. |
| `CollatzAnalytic/SyracuseMeasure.lean` | Syracuse offset map `syracOffset`, two-sided recursions (`syracOffset_cons`, `syracOffset_snoc`), `3 ∤ syracOffset`, level-1 geometric law (`1/3`, `2/3`), and exact level-1 characteristic contraction `|χ₁(ω)|² = 1/3` (`syrac_level_one_char_norm_sq`). |
| `CollatzLean/UniversalMod3PowMixing.lean` | Elementary all-`k ≥ 2` Dobrushin contraction & exponential TV mixing for `(ℤ/3^kℤ)ˣ` (`2` primitive root mod `3^k`). |
| `CollatzLean/KorecSublinear.lean` & `ArbitrarySublinear.lean` | Natural-density-1 sublinear contraction `n^{p/q}` for `p/q > log₄(3) ≈ 0.792481`. |

---

## 3. Unformalized Proof Components & LOC Estimates (`tao2019`)

| Component in `tao2019` | Mathematical Content Missing | Estimated Lean 4 + Mathlib Effort |
| :--- | :--- | :--- |
| **A. Probabilistic Setup & Renewal Process (`§2`)** | Exact coupling between uniform binary/2-adic shift mod `2^M` and the i.i.d. `Geom(1/2)` Syracuse random variable `Syrac(ℤ/3^nℤ)`; total-variation truncation error on dyadic shells `[N, 2N)`. | **~1,200–1,800 LOC** (Mathlib `PMF` / `MeasureTheory.Measure` pushforward bridges). |
| **B. Iterative Bit-Splitting & Truncated Orbit Stabilization (`§3`)** | Multi-block stopping-time concatenation decomposing `k ≈ c log N` steps into `m` renewal epochs, controlling exceptional `v₂` tails (`∑ v₂` deviations) and `1`-step error propagation in `CollatzMin`. | **~1,500–2,200 LOC**. |
| **C. Fine-Scale Characteristic Function Decay on `Syrac(ℤ/3^nℤ)` (`§4`, Core Hardness)** | Proving `|𝔼[e(ξ · Syrac(ℤ/3^nℤ) / 3^n)]| ≤ C · (1 - c)^n` uniformly over nonzero frequencies `ξ ∈ (ℤ/3^nℤ) \ 3^(n-1)ℤ` using the 2D triangle-process / van der Corput / additive-energy recurrence (not merely `SyracuseMeasure`'s `n = 1` case!). | **~2,200–3,000 LOC** (hardest analytic block; requires delicate inductive Fourier magnitude estimates). |
| **D. Plancherel / Entropy Inversion & Equidistribution (`§5`)** | Converting characteristic-function decay into total-variation / `L²`-density bounds on `ℤ/3^nℤ` (`n ≈ c log N`) while keeping logarithmic measure weights controlled. | **~800–1,200 LOC**. |
| **E. Dyadic Log-Density Integration (`§6`)** | Integrating shell exceptions via `abel_summation_logWeight` to deduce `TaoAlmostBoundedOrbits`. | **~800–1,300 LOC**. |
| **Total Full Project** | All 5 layers end-to-end with zero custom axioms. | **~6,500–9,500 LOC** (multi-month effort). |

---

## 4. Scoped Decision: Go / No-Go

- **Full `TaoAlmostBoundedOrbits`:** **NO-GO** for immediate implementation (6.5k–9.5k LOC; cannot close `NoNontrivialCycles` or `NoDivergentOrbits` due to `tao_almost_bounded_blind_to_bounded_exceptions`).
- **Recommended Bounded Sub-Milestone (if ever resumed later):** Prove the exact inductive recurrence for the characteristic function `χ_n(ξ) = 𝔼[e(ξ · syracOffset(a₁..a_n) / 3^n)]` in `CollatzAnalytic/SyracuseMeasure.lean` (~350–450 LOC) and check exponential decay numerically/inductively at `n = 2, 3, 4` before committing to Component C.

<!-- APAF Bioinformatics | TAO_2019_SCOPING.md | Approved | 2026-11-30 -->

<!-- APAF Bioinformatics | R_is_for_Robot | Approved -->