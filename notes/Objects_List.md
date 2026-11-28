# Objects List 

I am trying to invent mathematical objects, kind of like how perfectoids was invented, to help solve problems. Of course the objects invented here is not as powerful as perfectoids, but these are no less inspired by it. 

* Carry Wang System v3
* Multi-Scale (2, 3) Mixed-Radix Renormalizer (MultiScale23Renormalization.lean)
* Multi-Term S-Unit Cluster Engine (MultiTermSUnitCluster.lean & InhomogeneousCycleElimination.lean)


---
# Definitions

## Popcount
**`popcount`** stands for **"population count"**—it simply counts **how many `1`s appear when a number is written in binary** (the "population" of `1` bits).

In pure mathematics, the exact same function is usually called the **binary Hamming weight** or **binary sum-of-digits**, written $s_2(n)$ (and in your polynomial lift, `(binPoly n).eval 1 = popcount n`).

*(Fun trivia: the name `popcount` / `POPCNT` comes from 1950s–60s supercomputer hardware, when cryptanalysts requested a single CPU instruction to count `1`-bits in a machine word.)*

**Quick Examples**
- $5 = 101_2 \implies \text{popcount}(5) = 2$
- $15 = 1111_2 \implies \text{popcount}(15) = 4$
- $32 = 100000_2 \implies \text{popcount}(32) = 1$

**Why It Matters in Your Collatz Proofs ([CarryDynamics.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzLean/CarryDynamics.lean), [TropicalV3Cert10.lean](file:///Users/ignatiuspang/Workings/2026/collatz_lean/CollatzLean/TropicalV3Cert10.lean))**
1. **Dividing by $2$ never changes `popcount`:** Shifting off trailing `0`s leaves the count of `1`s untouched (`popcount (2 * n) = popcount n`), so *only* $3n + 1$ and its binary carries can change `popcount`.
2. **Sparsity vs. chaos:** Saying "`popcount n ≤ 10` for all odd `n > 2^{27}`" means **every** odd number of arbitrary size (even $10^{1000}$) that contains **at most ten `1`-bits** in binary is proved to drop in $\le 8$ Syracuse steps—whereas a typical "dense" $L$-bit number has roughly $L / 2$ ones.

---



