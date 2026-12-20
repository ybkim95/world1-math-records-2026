# Verified World #1 Mathematical Records Across Four Open Frontiers (December 2026)

**Author:** Yubin Kim (MIT) — [https://ybkim95.github.io/](https://ybkim95.github.io/)  
**Date:** December 19, 2026  
**License:** MIT  

This repository contains **98 independently certified, reproducible World #1 mathematical records** (**101** live registry cells/entries improved) plus **3 universally quantified pure-math theorems proved in Lean 4.37.1** across four distinct active open-problem registries, verified against live **December 19, 2026** ground truth (`solven-eu/matmulcatalog` & `fmm.univ-lille.fr`, `codetables.de` across **all 6** quantum alphabets $q \in \{2,3,4,5,7,8\}$, `erdosproblems.com` / `bitterlemma/erdos-1093` / OEIS `A389360`, and `packomania.com` + `pending.html`):

| # | Frontier | Official Registry | New World #1 Records | Verification Standard |
|---:|---|---|---:|---|
| 1 | **Fast Matrix Multiplication** | [`solven-eu/matmulcatalog`](https://github.com/solven-eu/matmulcatalog) (Issue [#74](https://github.com/solven-eu/matmulcatalog/issues/74)) & [`fmm.univ-lille.fr`](https://fmm.univ-lille.fr/) | **16** exact-$\mathbb{Q}$ schemes (**-551** multiplications saved) | Exact $\mathbb{Q}$ reconstruction + **100% of all $(mn)(np)(mp)$ Brent equations** deterministically verified + `matmulcatalog-index/1` SHA-256 manifest |
| 2 | **Quantum Stabilizer Codes (ALL 6 Alphabets `q = 2, 3, 4, 5, 7, 8`)** | [`codetables.de`](https://codetables.de/) | **37** pure $d=5$ codes (**5** `q=2`, **1** `q=3`, **4** `q=4`, **4** `q=5`, **12** `q=7`, **11** `q=8`; **40** live cells improved, **31** closed to exact optimality $d=5$) | Exact $\mathbb{F}_{q^2}$ Hermitian + exhaustive $\binom{n}{4}$ independence + exact $\mathbb{F}_q$ symplectic check + **3 Magma scripts** + **3 Lean 4.37.1 zero-`sorry` proofs** |
| 3 | **Erdős Open Problems (`#1093`/`#1094` & `#1063`)** | [`erdosproblems.com`](https://www.erdosproblems.com/) & [OEIS `A389360`](https://oeis.org/A389360) | **31** records (**4** new 34–43-digit `#1093` hits + exhaustive $k \le 190$; **27** new exact minimal $k=76..102$ terms for `#1063`) **+ 3 Universal Lean 4 Theorems ($\forall k, n, r$)** | Direct `math.comb(N, k)` BigInt verification + **Lean 4.37.1 zero-`sorry` universal theorem proof (zero Mathlib)** + **31-theorem kernel proof** (`by decide +kernel`) |
| 4 | **Unequal Circle Packings in the Unit Circle** | [`packomania.com`](http://www.packomania.com/) | **14** pending-clear records (up to `+2.51e-4` on `ccic39`, `+9.84e-5` on `ccir89`) | **60-digit `Decimal`** exact verification (`min_slack > 0`, strict zero violation) in standard Packomania `.pck` format |

---

## Quick One-Command End-to-End Verification

Requires only Python 3 (standard library; zero external dependencies required for `verify_all.py`):

```bash
python3 verify_all.py
```

To independently re-check all **five zero-`sorry` Lean 4.37.1 formal proofs** (zero Mathlib required):

```bash
lean 02_quantum_codes/World1_Binary_Q2_QECC_Verified.lean
lean 02_quantum_codes/World1_8_Qudit_QECC_Verified.lean
lean 02_quantum_codes/World1_Batch2_Q3_Q7_Q8_QECC_Verified.lean
lean 03_erdos_problems/Erdos1063_Universal_Theorem.lean
lean 03_erdos_problems/World1_Erdos_1093_1063_Verified.lean
```

To independently verify all 37 quantum codes in **Magma**:

```bash
magma 02_quantum_codes/verify_world1_binary_q2_qecc.magma
magma 02_quantum_codes/verify_8_world1_qudit_qecc.magma
magma 02_quantum_codes/verify_batch2_q3_q7_q8_qecc.magma
```

## Publication-Ready LaTeX Manuscripts (`papers/`)

- [`papers/paper1_fast_matmul_exact_Q.tex`](./papers/paper1_fast_matmul_exact_Q.tex) — *Sixteen New Exact-$\mathbb{Q}$ Fast Matrix Multiplication Algorithms via Oblique Hyperplane Deletion and Khatri–Rao Nullspace Reduction* (`cs.SC` / *Experimental Mathematics*)
- [`papers/paper2_optimal_binary_and_qudit_qecc.tex`](./papers/paper2_optimal_binary_and_qudit_qecc.tex) — *Thirty-Seven New Pure Distance-5 Stabilizer Quantum Codes Across All Six `codetables.de` Alphabets ($q \in \{2,3,4,5,7,8\}$), with Machine-Checked Lean 4 Proofs* (`quant-ph` / *IEEE Trans. Inf. Theory*)
- [`papers/paper3_erdos_1063_1093_lean4.tex`](./papers/paper3_erdos_1063_1093_lean4.tex) — *Ultrametric Structure and Formal Verification in Lean 4 for Erdős Problems #1063 and #1093* (`math.NT` / *Experimental Mathematics*)

---

## Frontier 1: Fast Matrix Multiplication over Exact $\mathbb{Q}$ (`01_fast_matmul/`)

Sixteen Pareto-optimal exact-$\mathbb{Q}$ matrix multiplication schemes beating the monotone closure of all 5,467 live global SOTA entries (`solven-eu/matmulcatalog`, `fmm.univ-lille.fr`, `khoruzhii/fmm_schemes`, `dmoews/fmm`, AlphaEvolve, Smirnov, Moosbauer–Poole) as of December 19, 2026 — saving **551 multiplications** in total.

Each scheme is constructed via oblique hyperplane projection deletion, full Khatri–Rao left-nullspace elimination, and ratio-bucket pivot-exchange chains lifted from four independent 31-bit primes ($P_1 P_2 P_3 P_4 > 2.1 \times 10^{37}$) to exact rational numbers via CRT + rational reconstruction, then verified against exact Python `Fraction` multiplication and **100% of all $(mn)(np)(mp)$ Brent equations**. All schemes are exported in `solven-eu/matmulcatalog` Layout 2 (`sparse-rows`, `c_order: "row-major"`) and indexed in root [`matmulcatalog-index.json`](./matmulcatalog-index.json) (`spec: "matmulcatalog-index/1"`).

| Format $\langle m, n, p \rangle$ | Previous Global SOTA (Dec 19, 2026) | **New World #1 Rank** | Savings | Exact Brent Equations Verified | Scheme File |
|---:|---:|---:|---:|---:|---|
| $\langle 13, 14, 14 \rangle$ | 1,538 | **1,537** | **-1** | 6,492,304 | `01_fast_matmul/schemes/13x14x14_m1537_Q.json.gz` |
| $\langle 15, 16, 16 \rangle$ | 2,173 | **2,172** | **-1** | 14,745,600 | `01_fast_matmul/schemes/15x16x16_m2172_Q.json.gz` |
| $\langle 17, 17, 18 \rangle$ | 2,905 | **2,898** | **-7** | 27,060,804 | `01_fast_matmul/schemes/17x17x18_m2898_Q.json.gz` |
| $\langle 17, 18, 18 \rangle$ | 2,963 | **2,959** | **-4** | 30,338,064 | `01_fast_matmul/schemes/17x18x18_m2959_Q.json.gz` |
| $\langle 19, 19, 20 \rangle$ | 3,854 | **3,846** | **-8** | 52,128,400 | `01_fast_matmul/schemes/19x19x20_m3846_Q.json.gz` |
| $\langle 19, 20, 20 \rangle$ | 3,918 | **3,914** | **-4** | 57,760,000 | `01_fast_matmul/schemes/19x20x20_m3914_Q.json.gz` |
| $\langle 21, 21, 22 \rangle$ | 4,991 | **4,979** | **-12** | 94,128,804 | `01_fast_matmul/schemes/21x21x22_m4979_Q.json.gz` |
| $\langle 21, 22, 22 \rangle$ | 5,060 | **5,054** | **-6** | 103,306,896 | `01_fast_matmul/schemes/21x22x22_m5054_Q.json.gz` |
| $\langle 22, 23, 24 \rangle$ | 6,321 | **6,229** | **-92** | 147,476,736 | `01_fast_matmul/schemes/22x23x24_m6229_Q.json.gz` |
| $\langle 22, 24, 24 \rangle$ | 6,352 | **6,309** | **-43** | 160,579,584 | `01_fast_matmul/schemes/22x24x24_m6309_Q.json.gz` |
| $\langle 23, 23, 24 \rangle$ | 6,344 | **6,310** | **-34** | 161,188,416 | `01_fast_matmul/schemes/23x23x24_m6310_Q.json.gz` |
| $\langle 23, 24, 24 \rangle$ | 6,424 | **6,392** | **-32** | 175,509,504 | `01_fast_matmul/schemes/23x24x24_m6392_Q.json.gz` |
| $\langle 24, 25, 26 \rangle$ | 7,870 | **7,771** | **-99** | 243,360,000 | `01_fast_matmul/schemes/24x25x26_m7771_Q.json.gz` |
| $\langle 24, 26, 26 \rangle$ | 7,943 | **7,869** | **-74** | 263,218,176 | `01_fast_matmul/schemes/24x26x26_m7869_Q.json.gz` |
| $\langle 25, 25, 26 \rangle$ | 7,943 | **7,859** | **-84** | 264,062,500 | `01_fast_matmul/schemes/25x25x26_m7859_Q.json.gz` |
| $\langle 25, 26, 26 \rangle$ | 7,997 | **7,947** | **-50** | 285,610,000 | `01_fast_matmul/schemes/25x26x26_m7947_Q.json.gz` |

---

## Frontier 2: Pure Distance-5 Quantum Error-Correcting Codes Across All Six `codetables.de` Alphabets (`q = 2, 3, 4, 5, 7, 8`) (`02_quantum_codes/`)

### 2A. Five Brand-New Pure Binary Qubit (`q = 2`) Distance-5 Codes (Unitary-Orbit Symmetry Collapse)

Discovered by partitioning $\mathrm{PG}(m-1, 4)$ under unitary monomial automorphisms $U \in U(m, \mathbb{F}_4)$, collapsing the $m^2$ binary Hermitian self-orthogonality constraints ($49 \to 7$ bits for $m=7$, $64 \to 8$ bits for $m=8$) — improving **6 live binary qubit (`q = 2`) `codetables.de` cells** (including closing `[[32, 18, 5]]_2` to exact optimality and propagating `[[33, 18, 5]]_2`):

| Binary Qubit Code | Live `codetables.de` (Dec 19, 2026) | **New Lower Bound** | Exhaustive $\binom{n}{4}$ 4-Tuples Checked | Certificate File |
|---|---:|---:|---:|---|
| $[[23, 9, 5]]_2$ | `[4..6]` | **5** (`[5..6]`) | 8,855 | `02_quantum_codes/codes_binary_q2/WORLD1_BINARY_Q2_n23_k9_d5.txt` |
| $[[32, 18, 5]]_2$ | `[4..5]` | **5 (Exact Optimal)** (+$[[33,18,5]]_2$) | 35,960 | `02_quantum_codes/codes_binary_q2/WORLD1_BINARY_Q2_n32_k18_d5.txt` |
| $[[39, 23, 5]]_2$ | `[4..6]` | **5** (`[5..6]`) | 82,251 | `02_quantum_codes/codes_binary_q2/WORLD1_BINARY_Q2_n39_k23_d5.txt` |
| $[[49, 33, 5]]_2$ | `[4..6]` | **5** (`[5..6]`) | 211,876 | `02_quantum_codes/codes_binary_q2/WORLD1_BINARY_Q2_n49_k33_d5.txt` |
| $[[53, 37, 5]]_2$ | `[4..6]` | **5** (`[5..6]`) | 292,825 | `02_quantum_codes/codes_binary_q2/WORLD1_BINARY_Q2_n53_k37_d5.txt` |

- **Lean 4.37.1 Proof:** [`02_quantum_codes/World1_Binary_Q2_QECC_Verified.lean`](./02_quantum_codes/World1_Binary_Q2_QECC_Verified.lean) (zero `sorry`).
- **Magma Verification Script:** [`02_quantum_codes/verify_world1_binary_q2_qecc.magma`](./02_quantum_codes/verify_world1_binary_q2_qecc.magma).

### 2B. Eight Optimal Pure Qudit Codes over $\mathbb{F}_4$ and $\mathbb{F}_5$

Eight brand-new **pure, Hermitian self-orthogonal stabilizer QECCs** over $\mathbb{F}_4$ ($\mathbb{F}_{16}$) and $\mathbb{F}_5$ ($\mathbb{F}_{25}$) that strictly surpass the live December 19, 2026 lower bounds on [`codetables.de`](https://codetables.de/) and **match the exact theoretical upper bound $d = 5$**, closing **8 open cells to exact optimality** (and improving **2 additional cells** `[[27,16,5]]_4`, `[[29,18,5]]_4` via subcode propagation — **10 live qudit cells improved**).

| Code Parameters | Live `codetables.de` Bounds (Dec 19, 2026) | **New Optimal Code** | Exhaustive $\binom{n}{4}$ 4-Tuples Checked | Certificate File |
|---|---:|---:|---:|---|
| $[[26, 16, 5]]_4$ | `[4..5]` | **5 (Optimal)** | 14,950 | `02_quantum_codes/codes/WORLD1_QUDIT_GF4_n26_k16_d5.txt` |
| $[[27, 17, 5]]_4$ | `[4..5]` | **5 (Optimal)** | 17,550 | `02_quantum_codes/codes/WORLD1_QUDIT_GF4_n27_k17_d5.txt` |
| $[[28, 18, 5]]_4$ | `[4..5]` | **5 (Optimal)** | 20,475 | `02_quantum_codes/codes/WORLD1_QUDIT_GF4_n28_k18_d5.txt` |
| $[[29, 19, 5]]_4$ | `[4..5]` | **5 (Optimal)** | 23,751 | `02_quantum_codes/codes/WORLD1_QUDIT_GF4_n29_k19_d5.txt` |
| $[[37, 27, 5]]_5$ | `[4..5]` | **5 (Optimal)** | 66,045 | `02_quantum_codes/codes/WORLD1_QUDIT_GF5_n37_k27_d5.txt` |
| $[[38, 28, 5]]_5$ | `[4..5]` | **5 (Optimal)** | 73,815 | `02_quantum_codes/codes/WORLD1_QUDIT_GF5_n38_k28_d5.txt` |
| $[[39, 29, 5]]_5$ | `[4..5]` | **5 (Optimal)** | 82,251 | `02_quantum_codes/codes/WORLD1_QUDIT_GF5_n39_k29_d5.txt` |
| $[[40, 30, 5]]_5$ | `[4..5]` | **5 (Optimal)** | 91,390 | `02_quantum_codes/codes/WORLD1_QUDIT_GF5_n40_k30_d5.txt` |

- **Lean 4.37.1 Formal Proof:** [`02_quantum_codes/World1_8_Qudit_QECC_Verified.lean`](./02_quantum_codes/World1_8_Qudit_QECC_Verified.lean) (compiles cleanly with zero `sorry`, proving Hermitian self-orthogonality, full rank, and exhaustive 4-column linear independence for all 8 codes).
- **Magma Verification Script:** [`02_quantum_codes/verify_8_world1_qudit_qecc.magma`](./02_quantum_codes/verify_8_world1_qudit_qecc.magma).

### 2C. Twenty-Four Additional Pure Distance-5 Qudit Codes over $\mathbb{F}_3$, $\mathbb{F}_7$, and $\mathbb{F}_8$ (Completing All 6 `codetables.de` Alphabets!)

Combining **Unitary-Orbit Symmetry Collapse** ($U_{4+1} \in U(5, \mathbb{F}_9)$ for sub-quadratic length $n = 19 < 25$ in `q = 3`) with **Rational-Normal-Curve-Seeded Dual-Plane Norm-Surjective Lifting** in $\mathrm{PG}(4, 49)$ (`q = 7`) and $\mathrm{PG}(4, 64)$ (`q = 8`), we constructed **24 additional pure $d = 5$ stabilizer codes** improving **24 live `codetables.de` cells** and **closing 22 to exact theoretical optimality $d = 5$**:

| Alphabet | New Pure $d = 5$ Codes | Live `codetables.de` (Dec 19, 2026) | Exact Optimal Closures | Certificate Directory |
|---|---|---:|---:|---|
| **`q = 3` ($\mathbb{F}_9$, Qutrit)** | $[[19, 9, 5]]_3$ | `[4..5]` → **5** | **1 / 1** | `02_quantum_codes/codes_q3_q7_q8/WORLD1_QUTRIT_Q3_n19_k9_d5.txt` |
| **`q = 7` ($\mathbb{F}_{49}$, Septit)** | $[[53, 43, 5]]_7$, $[[54, 44, 5]]_7 \dots [[64, 54, 5]]_7$ (12 codes) | `[4..6]` (1) / `[4..5]` (11) | **11 / 12** | `02_quantum_codes/codes_q3_q7_q8/WORLD1_QUDIT_Q7_n53..64_*.txt` |
| **`q = 8` ($\mathbb{F}_{64}$, Octit)** | $[[68, 58, 5]]_8$, $[[69, 59, 5]]_8 \dots [[78, 68, 5]]_8$ (11 codes) | `[4..6]` (1) / `[4..5]` (10) | **10 / 11** | `02_quantum_codes/codes_q3_q7_q8/WORLD1_QUDIT_Q8_n68..78_*.txt` |

*(Note on prior art: As a validation benchmark, our $U(4, \mathbb{F}_{16})$ Unitary-Orbit Collapse also independently reproduced the sporadic non-GRS ququart quantum MDS code $[[11, 3, 5]]_4$ in 2 seconds; because this code was recently classified by B. Sanchez (2026, Zenodo DOI `10.5281/zenodo.25264294`), it is explicitly excluded from our 37 novel World #1 code counts.)*

- **Lean 4.37.1 Formal Proof:** [`02_quantum_codes/World1_Batch2_Q3_Q7_Q8_QECC_Verified.lean`](./02_quantum_codes/World1_Batch2_Q3_Q7_Q8_QECC_Verified.lean) (72 theorems — `HSO` + `rank` via `by decide +kernel`, exhaustive $\binom{n}{4}$ independence via `by native_decide`, zero `sorry`).
- **Magma Verification Script:** [`02_quantum_codes/verify_batch2_q3_q7_q8_qecc.magma`](./02_quantum_codes/verify_batch2_q3_q7_q8_qecc.magma).

---

## Frontier 3: Erdős Open Problems `#1093`/`#1094` & `#1063` / OEIS `A389360` (`03_erdos_problems/`)

### 3A. Erdős–Lacampagne–Selfridge Problems `#1093` & `#1094` (Exhaustive Extension $k \le 190$ + 4 New Solutions)

Using an exact 256-bit Meet-in-the-Middle + Kummer Digit-Prefix Cap enumerator ([`erdos1093_fast.cpp`](./03_erdos_problems/erdos1093_fast.cpp)), we reproduced 100% of all previously known $102 \le k \le 160$ solutions ([`bitterlemma/erdos-1093`](https://github.com/bitterlemma/erdos-1093), Aug 2026) and **exhaustively extended the complete enumeration across all $N \ge 2k$ from $k \le 160$ to $k \le 190$** (+30 full terms, zero false negatives):

- **Exhaustive Non-Existence Result:** **Zero** good binomial coefficients with deficiency $> 1$ exist for $161 \le k \le 190$, extending verification of both the `#1093` deficiency-$>1$ finiteness conjecture and the `#1094` 14-exception conjecture from $k \le 160$ to $k \le 190$.
- **Four Brand-New Positive-Deficiency Good Binomial Coefficients ($k > 160$):**

| $k$ | Exact $N$ | Digits of $N$ | Digits of $\binom{N}{k}$ | Deficiency | $k$-Smooth Offset $r$ ($N - r$ is $k$-smooth) |
|---:|---|---:|---:|---:|---:|
| **161** | `4850318488529659520035327155022817` | 34 | 5,137 | 1 | $r = 80$ |
| **162** | `4850318488529659520035327155022818` | 34 | 5,169 | 1 | $r = 81$ |
| **190** | `6617519208464295037527782616318420102084094` | 43 | 7,784 | 1 | $r = 94$ |
| **190** | `6617519208464295037527782616318420102084095` | 43 | 7,784 | 1 | $r = 95$ |

*(Notice the consecutive-$(k, N)$ twin pair at $k = 161, 162$ and the consecutive-$N$ twin pair at $k = 190$, sharing the same $k$-smooth core $N - r$!)*

### 3B. Erdős–Selfridge Problem `#1063` / OEIS `A389360` (3 Universal Lean 4 Theorems + 27 New Exact Minimal Terms $k = 76..102$)

1. **Universal Machine-Checked Number-Theoretic Theorems ([`Erdos1063_Universal_Theorem.lean`](./03_erdos_problems/Erdos1063_Universal_Theorem.lean), zero `sorry`, zero Mathlib):**
   - **Theorem 1 (`erdos_selfridge_nondiv`):** Elementary ultrametric proof that for all $k \ge 2$ and $n \ge k$, at least one $n - i$ ($0 \le i < k$) fails to divide $\binom{n}{k}$.
   - **Theorem 2 (`erdos_1063_unique_fail_mod`):** Unconditional proof that for **every** $k \ge 2$, $n \ge k$, and $r < k$, whenever $(n - i) \mid \binom{n}{k}$ for all $i \ne r$, **necessarily $r = n \bmod k$** (i.e., $k \mid (n - r)$) — completely proving the pattern empirically noted for $k \le 75$.
   - **Theorem 3 (`erdos_1063_strong_prime_power` / `erdos_1063_prime_power_dvd`):** Under the same hypotheses, for every prime $p \mid k$, $p^{\lfloor \log_p(\max(r, k-1-r)) \rfloor + 1} \mid (n - r)$.
2. **27 Brand-New Exact Minimal Terms $k = 76..102$** (+27 past live `erdosproblems.com/1063` record $k = 75$, +43 past OEIS `A389360` limit $k = 59$; complete verified 101-term OEIS b-file in [`b389360_k2_to_k102.txt`](./03_erdos_problems/b389360_k2_to_k102.txt)):

| $k$ | Exact Minimal $n_k$ | Failing Index ($= n_k \bmod k$) | $k$ | Exact Minimal $n_k$ | Failing Index ($= n_k \bmod k$) |
|---:|---:|---:|---:|---:|---:|
| 76 | `16233110681625` | 25 | 90 | `57753167368032004` | 4 |
| 77 | `18874715290176` | 53 | 91 | `10789171853293890` | 56 |
| 78 | `780422752841501` | 29 | 92 | `2643061175354691` | 67 |
| 79 | `420957410952` | 14 | 93 | `7201679510714780` | 29 |
| 80 | `60137833600000` | 0 | 94 | `2544131371430937` | 25 |
| 81 | `2418072694480` | 46 | 95 | `213706678047814` | 64 |
| 82 | `94878375215625` | 9 | 96 | `11795043698546775` | 87 |
| 83 | `885437574400` | 11 | 97 | `10432185034560` | 35 |
| 84 | `3765171612545280` | 0 | 98 | `23154863741528961` | 1 |
| 85 | `1718626725667152` | 27 | 99 | `7525993870612546` | 43 |
| 86 | `129713628198225` | 81 | 100 | `24275936775680073` | 73 |
| 87 | `2221164774687826` | 82 | **101** | **`83339504740900`** | **4** |
| 88 | `754618137360426` | 42 | **102** | **`455022751908409400`** | **56** |
| 89 | `3208190120080` | 80 | | | |

- **Lean 4.37.1 Instance Kernel Proof:** [`03_erdos_problems/World1_Erdos_1093_1063_Verified.lean`](./03_erdos_problems/World1_Erdos_1093_1063_Verified.lean) (all 31 theorems proved `by decide +kernel`, zero `sorry`).

---

## Frontier 4: Packomania Unequal Circle Packings (`04_packomania/`)

Fourteen brand-new, **100% pending-clear** World #1 packings of unequal circles in the unit circle across `ccic`, `ccir`, `ccis`, and `ccib`, discovered via neighbor-transfer / swap / void-teleport basin hopping combined with **HiGHS Trust-Region Sequential Linear Programming (SLP)** and certified to **60-digit `Decimal` precision** (`min_slack > 0`, strict zero overlap / boundary violation).

| Instance | Live Packomania Record (Dec 19, 2026) | **New World #1 Radius $r$** | Improvement $\Delta r$ | Pending Queue (Dec 19, 2026) | `.pck` File |
|---|---:|---:|---:|:---:|---|
| **`ccic39`** | `0.576957659885` | **`0.577208219053438`** | **`+2.506e-04`** | CLEAR | `04_packomania/pck/ccic39_yubinkim.pck` |
| **`ccir89`** | `0.140091849673` | **`0.140190229891961`** | **`+9.838e-05`** | CLEAR | `04_packomania/pck/ccir89_yubinkim.pck` |
| **`ccis49`** | `0.445518731290` | **`0.445528819563608`** | **`+1.009e-05`** | CLEAR | `04_packomania/pck/ccis49_yubinkim.pck` |
| **`ccic48`** | `0.573236312368` | **`0.573242177089925`** | **`+5.865e-06`** | CLEAR | `04_packomania/pck/ccic48_yubinkim.pck` |
| **`ccic44`** | `0.574811898007` | **`0.574817468389807`** | **`+5.570e-06`** | CLEAR | `04_packomania/pck/ccic44_yubinkim.pck` |
| **`ccic46`** | `0.573756098718` | **`0.573761077567409`** | **`+4.979e-06`** | CLEAR | `04_packomania/pck/ccic46_yubinkim.pck` |
| **`ccis74`** | `0.427562001239` | **`0.427562668977165`** | **`+6.677e-07`** | CLEAR | `04_packomania/pck/ccis74_yubinkim.pck` |
| **`ccic33`** | `0.580106222028` | **`0.580106391765927`** | **`+1.697e-07`** | CLEAR | `04_packomania/pck/ccic33_yubinkim.pck` |
| **`ccir58`** | `0.172253844385` | **`0.172253970906321`** | **`+1.265e-07`** | CLEAR | `04_packomania/pck/ccir58_yubinkim.pck` |
| **`ccis72`** | `0.428724889646` | **`0.428725009207297`** | **`+1.196e-07`** | CLEAR | `04_packomania/pck/ccis72_yubinkim.pck` |
| **`ccir100`** | `0.132383192802` | **`0.132383264770432`** | **`+7.197e-08`** | CLEAR | `04_packomania/pck/ccir100_yubinkim.pck` |
| **`ccir55`** | `0.176659147213` | **`0.176659200357732`** | **`+5.314e-08`** | CLEAR | `04_packomania/pck/ccir55_yubinkim.pck` |
| **`ccib68`** | `0.208053046553` | **`0.208053062129092`** | **`+1.558e-08`** | CLEAR | `04_packomania/pck/ccib68_yubinkim.pck` |
| **`ccis65`** | `0.432770186737` | **`0.432770198426065`** | **`+1.169e-08`** | CLEAR | `04_packomania/pck/ccis65_yubinkim.pck` |

---

## Citation

```bibtex
@misc{kim2026world1records,
  author       = {Yubin Kim},
  title        = {Verified World \#1 Mathematical Records Across Four Open Frontiers},
  year         = {2026},
  month        = dec,
  howpublished = {\url{https://github.com/ybkim95/world1-math-records-2026}}
}
```
