# Ready-to-Post Community Submissions for OEIS A389360 & erdosproblems.com

**Author:** Yubin Kim (MIT) — https://ybkim95.github.io/  
**Repository:** https://github.com/ybkim95/world1-math-records-2026 (Release `v1.0.0` / `v2.0.0`)

---

## 1. Post for `https://www.erdosproblems.com/forum/thread/1093`

**Subject/Comment:** Exhaustive enumeration extended to `k <= 190` + 4 new solutions (Lean 4 verified)

I extended the exhaustive enumeration of positive-deficiency good binomial coefficients across all $N \ge 2k$ from `k <= 160` (`bitterlemma/erdos-1093`) to **`k <= 190`** using an exact 256-bit meet-in-the-middle enumerator combining ELS Lemma 2 with Kummer base-$p$ digit-prefix bounds (`erdos1093_fast.cpp`).

- **Validation:** Reproduced 100% of all known solutions for `102 <= k <= 160` (`k = 106, 126, 129, 136, 148, 148`).
- **Exhaustive non-existence:** **Zero** good binomial coefficients with `deficiency > 1` exist for `161 <= k <= 190`, extending verification of both the #1093 finiteness conjecture (for `deficiency > 1`) and the #1094 14-exception conjecture from `k <= 160` to **`k <= 190`**.
- **Four new `deficiency = 1` solutions for `161 <= k <= 190`** (forming two twin pairs sharing the same $k$-smooth core $N - r$):
  1. `k = 161`, `N = 4850318488529659520035327155022817` (34 digits, `r = 80`)
  2. `k = 162`, `N = 4850318488529659520035327155022818` (34 digits, `r = 81`)
  3. `k = 190`, `N = 6617519208464295037527782616318420102084094` (43 digits, `r = 94`)
  4. `k = 190`, `N = 6617519208464295037527782616318420102084095` (43 digits, `r = 95`)

All 4 solutions have been verified directly via exact integer arithmetic and machine-checked in Lean 4.37.1 (`by decide +kernel`, zero `sorry`). Full C++20 source code, JSON data, and Lean 4 proofs: https://github.com/ybkim95/world1-math-records-2026/tree/main/03_erdos_problems

---

## 2. Post for `https://www.erdosproblems.com/forum/thread/1063`

**Subject/Comment:** Universal Lean 4 proof that the unique failing index is always `n mod k` + exact minimal `n_k` extended past `k = 100`

Two updates on Problem #1063 (OEIS A389360):

### (A) Elementary Universal Proof (Formally Verified in Lean 4.37.1, Zero `sorry`, Zero Mathlib)
Earlier in this thread, it was empirically observed for `k <= 75` that the unique failing divisor always occurs at index `r = n_k mod k`. This actually holds **unconditionally for every $k \ge 2$ and every solution $n \ge k$ (minimal or not)**:

- **Key Lemma:** For any prime $p \mid k$ and any maximizer $j^* \in \{0, \dots, k-1\}$ of $v_p(n - j)$, the ultrametric inequality gives $v_p(n - j) \le v_p(|j - j^*|)$ for all $j \ne j^*$, hence $\sum_{j \ne j^*} v_p(n - j) \le v_p(j^*!) + v_p((k - 1 - j^*)!) = v_p(k!) - v_p(k \binom{k-1}{j^*}) < v_p(k!)$, so $(n - j^*) \nmid \binom{n}{k}$.
- **Theorem 1:** This immediately gives a 5-line proof of Erdős–Selfridge's non-divisibility theorem ($\exists i < k,\ (n - i) \nmid \binom{n}{k}$).
- **Theorem 2 (Congruence Law):** If $(n - i) \mid \binom{n}{k}$ for all $i \ne r$, then $r$ is the strict unique maximizer of $v_p(n - j)$ for every prime $p \mid k$; comparing with $j_0 = n \bmod k$ forces $k \mid (n - r)$, i.e., **$r = n \bmod k$**.
- **Theorem 3 (Strong Prime-Power Law):** Moreover, for every prime $p \mid k$ and every $j \ne r$, $v_p(n - r) > v_p(|j - r|)$, i.e., **$p^{\lfloor \log_p(\max(r, k-1-r)) \rfloor + 1} \mid (n - r)$**.

A self-contained, zero-`sorry`, zero-Mathlib Lean 4.37.1 formalization of all three universal theorems (`Erdos1063_Universal_Theorem.lean`) is publicly posted in the repository below.

### (B) Exact Minimal Terms `n_k` Extended from `k = 75` to `k >= 100`
Using a prime-valuation CRT branch-and-bound solver (reproducing `k = 2..75` identically and accelerated via Theorems 2–3), we computed the exact minimal values `n_k` for `k = 76..100` (and continuing past 100), with all terms verified in exact BigInt arithmetic and Lean 4.37.1 (`by decide +kernel`, zero `sorry`).

Repository, Lean 4 universal + instance proofs, and C++20 solvers: https://github.com/ybkim95/world1-math-records-2026/tree/main/03_erdos_problems
