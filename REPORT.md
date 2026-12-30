# Spread-3 Circuit Codes via Nonlinear Coset Switching, Connected Domination Lower Bound in Q_8, Dominating 64-Cycle Exclusion in FQ_10, and Pure-Kernel Lean 4 Proofs

**Author:** Wayde Lyle, Independent (Isle of Man), ORCID [0009-0002-3379-4540](https://orcid.org/0009-0002-3379-4540)  
**Date:** December 30, 2026  
**MSC 2020:** 05C38, 05C69, 94B25, 05C85, 68V20  
**Companion Dataset:** Wayde Lyle, *"Exact Connected Domination Number of Q_10 (gamma_c = 128, L = 896), New Upper Bounds for Hypercubes and Folded Cubes, and Verified Domatic Partitions"* (December 30, 2026), [github.com/waydelyle/hypercube-connected-domination-records](https://github.com/waydelyle/hypercube-connected-domination-records), DOI [10.5281/zenodo.25790523](https://doi.org/10.5281/zenodo.25790523) (concept DOI `10.5281/zenodo.25790522`).

---

## Abstract

We present new constructive lower bounds for spread-3 circuit codes $K(d, 3)$ across eight consecutive hypercube dimensions $d = 11, \dots, 18$, a strict new connected domination lower bound $\gamma_c(Q_8) \ge 43$, an Affine-Layer Parity Obstruction Theorem bypassed by Nonlinear Coset Switching, an LRAT exclusion of all dominating 64-cycles in the folded cube $FQ_{10}$, and a pure `Init`-only Lean 4.37.1 formalization. This work continues and formally certifies results from our companion dataset [Lyle 2026](https://doi.org/10.5281/zenodo.25790523), *"Exact Connected Domination Number of Q_10 (gamma_c = 128, L = 896), New Upper Bounds for Hypercubes and Folded Cubes, and Verified Domatic Partitions"* (DOI `10.5281/zenodo.25790523`), which previously published the $Q_{10}$ witness $C_{128}$, exact $\gamma_c(Q_{10}) = 128$, and the five connected domination upper bounds for $Q_8, Q_9, Q_{10}, FQ_9, FQ_{10}$ (plus the derived $Q_{11} \le 256$).

First, we construct and verify new spread-3 circuit codes for $d = 11, \dots, 18$ of lengths $192, 312, 512, 960, 2048, 4008, 8160, 15824$, each exceeding the compiled lower-bound table of Byrnes (2016/2017, Table 3). At $d = 11$, we exhibit two strictly non-isomorphic embedded realizations of length $192$ distinguished by their coordinate transition-frequency multisets ($[6^2, 14^6, 32^3]$ for `k11_3_192_sym.json` vs. $[10^4, 14^4, 32^3]$ for `k11_3_192_alg.json`), and prove a conditional lower bound showing that any connected dominating superset of `k11_3_192_alg.json` in $Q_{11}$ has size at least $256$. At $d = 15$, our switched construction attains a full $256/256$ layer orbit ($K(15, 3) \ge 2048$); at $d = 17$, it reaches $1020/1024$ ($8160$, $93.39\%$ of the sphere-packing ceiling $8738$); and at $d = 18$, it reaches $15824$ ($96.58\%$ of the sphere-packing ceiling $16384$, improving Byrnes's compiled baseline $5212$ by $203.6\%$, where $5212$ equals Singleton's generic one-dimension extension of the $d = 17$ baseline $3910$). Reusing the previously published $C_{128}$ witness from Lyle (2026, DOI `10.5281/zenodo.25790523`) together with the classical sphere-packing bound of Blass, Honkala, Karpovsky, and Litsyn (2001) also frames and formally certifies exact $K(10, 3) = 128$ (improving Byrnes's baseline $102$).

Second, we prove an Affine-Layer Parity Obstruction Theorem showing that any $P$-phase perfect unit-edge matching among affine $[n, n - 5, 4]$ binary layers ($n = 11, \dots, 16$) induces an even return permutation and therefore cannot achieve a single full $2^{n-5}$-orbit, together with an explicit stabilizer cap ($\le 512/1024$) for the four-support affine family at $n = 15$. Adapting classical perfect-code component switching (Vasil'ev 1962; Phelps 1983; Etzion-Vardy 1994; Solov'eva 2001; Ostergard-Pottonen-Phelps 2010), we introduce a Nonlinear Coset-Switching construction based on paired-label key parities that preserves distance-4 separation and unit-edge matchings while breaking the affine parity obstruction to produce the $d = 15, \dots, 18$ circuit codes.

Third, we prove the strict new lower bound $\gamma_c(Q_8) \ge 43$ (narrowing $[42, 46]$ to $[43, 46]$, implying $L(Q_8) \le 213$ and OEIS $A052185(8) \ge 43$; the dominating-cycle bound $A052184(8) \ge 44$ was already established by Blass et al. 2001, Corollary 1) via a zero-slack parity-interval reduction paired with a compact 578-clause, 229-step pure-RUP LRAT refutation and an independent exhaustive C++20 prefix search (`172,854` prefixes, max depth 20, 0 solutions). An analogous parity-interval reduction plus a 177,077-step pure-RUP LRAT refutation excludes all dominating 64-cycles in $FQ_{10}$ and all ambient-antipodal spread-3 128-cycles in $Q_{10}$, while leaving unrestricted non-cycle size-64 connected dominating sets in $FQ_{10}$ open.

Finally, in a pure `Init`-only Lean 4.37.1 library (zero Mathlib, zero `sorry`, zero `native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`), we formally certify the finite $K(10..18, 3)$ circuit-code witnesses, the sphere-packing upper bounds for $d = 9, \dots, 18$, exact $K(10, 3) = \gamma_c(Q_{10}) = 128$, the general square-growth connected domination bounds for $Q_d$ and $FQ_d$ and the five previously published CDS upper-bound witnesses from Lyle (2026), Singleton's doubling step applied to the $d = 10, 11$ seeds, and the complete end-to-end proof of $\gamma_c(Q_8) \ge 43$.

---

## 1. Scope, Provenance, and Executive Results Tables

### 1.1 Provenance: Companion Dataset vs. New Results

This report continues and extends [Lyle 2026](https://doi.org/10.5281/zenodo.25790523), *"Exact Connected Domination Number of Q_10 (gamma_c = 128, L = 896), New Upper Bounds for Hypercubes and Folded Cubes, and Verified Domatic Partitions"* ([github.com/waydelyle/hypercube-connected-domination-records](https://github.com/waydelyle/hypercube-connected-domination-records), DOI `10.5281/zenodo.25790523`, concept DOI `10.5281/zenodo.25790522`). To prevent any overlap ambiguity, the table below separates previously published results (from Lyle 2026 and outside literature) from results newly established in this work.

| Result / Artifact | Prior Source | Status in This Work |
|---|---|---|
| $K(d, 3) \ge 192, 312, 512, 960, 2048, 4008, 8160, 15824$ ($d = 11..18$) | None found (exceeds Byrnes Table 3) | **NEW** (all-pairs verified + Lean 4 certified) |
| Two non-isomorphic length-192 circuit codes in $Q_{11}$; conditional $Q_{11}$ CDS superset bound $256$ | None found | **NEW** (Theorem 2.7) |
| Affine-Layer Parity Obstruction & four-support stabilizer cap at $n = 15$ | None found | **NEW** (Theorem 2.4) |
| Nonlinear Coset-Switching applied to bypass parity obstruction for spread-3 circuits | Switching technique classical (Vasil'ev 1962; Phelps 1983; Etzion-Vardy 1994; Solov'eva 2001; Ostergard-Pottonen-Phelps 2010) | **NEW** application to circuit codes (Theorem 2.5) |
| $\gamma_c(Q_8) \ge 43$, $L(Q_8) \le 213$, $A052185(8) \ge 43$ | None found (improves Blass et al. 2001 LB 42) | **NEW** (Theorem 2.6(1), LRAT + Lean 4 end-to-end) |
| Exclusion of all dominating $C_{64}$ in $FQ_{10}$ and all ambient-antipodal spread-3 $C_{128}$ in $Q_{10}$ | None found | **NEW** (Theorem 2.6(2), 177,077-step C++20 LRAT) |
| Pure `Init`-only Lean 4.37.1 library for finite $K(10..18, 3)$, CDS UBs, and $\gamma_c(Q_8) \ge 43$ | Prior Lean 4 libraries: Garcia Roman (`10.5281/zenodo.25167148`, spread-3 asymptotics); Hashimoto (`10.5281/zenodo.24916094`, spread-2) | **NEW** finite certificates & $Q_8$ proof (Section 3) |
| $C_{128}$ witness in $Q_{10}$ (spread 3, translation `0x37B`, 4-slice structure) | Lyle (2026, DOI `10.5281/zenodo.25790523`) | **PREVIOUSLY PUBLISHED** object; framed here as exact $K(10, 3) = 128$ against Byrnes Table 3 + Lean 4 certified |
| $\gamma_c(Q_{10}) = 128$, $L(Q_{10}) = 896$, $A052184(10) = A052185(10) = 128$ | Lyle (2026, DOI `10.5281/zenodo.25790523`) | **PREVIOUSLY PUBLISHED**; Lean 4 formalization new here |
| $\gamma_c(Q_8) \le 46$, $\gamma_c(Q_9) \le 79$, $\gamma_c(Q_{11}) \le 256$ (doubled $Q_{10}$), $\gamma_c(FQ_9) \le 40$, $\gamma_c(FQ_{10}) \le 72$ | Lyle (2026, DOI `10.5281/zenodo.25790523`, identical vertex sets) | **PREVIOUSLY PUBLISHED**; Lean 4 certificates for $Q_8, Q_9, Q_{10}, FQ_9, FQ_{10}$ new here |
| Spread-3 bound $L(d - 2) \le 2^d$, path domination bound, Theorem 4 equality equivalence, $A052184(8) \ge 44$ | Blass, Honkala, Karpovsky, and Litsyn (2001, DOI `10.1007/PL00001292`) | **PRIOR LITERATURE**; Lean 4 formalization of $L(d-2) \le 2^d$ and square-growth bounds new here |
| General $Q_n$ / $FQ_n$ connected-set square-growth bound | Path case Blass et al. (2001); $FQ_9$ growth Weisstein (`A404241`); general connected sets Lyle (2026) | **PREVIOUSLY PUBLISHED**; Lean 4 formalization new here |
| $\gamma_c(FQ_9) \ge 37$ (excluding size 36) | E. W. Weisstein, OEIS `A404241` (December 29, 2026) | **PRIOR LITERATURE** (recalled for completeness; $\ge 36$ in Lean) |
| Doubling step $K(d + 2, 3) \ge 2L$ ($4 \mid L$) and infinite-family recursion | Singleton (1966, DOI `10.1109/PGEC.1966.264382`); Byrnes (2016/2017, Construction 3) | **PRIOR LITERATURE**; new here are the $d = 10, 11$ seeds and Lean 4 formalization |

### 1.2 Spread-3 Circuit Codes $K(d, 3)$ for $d = 10, \dots, 18$

Let $Q_d = (\mathbb{F}_2^d, \oplus)$ be the $d$-dimensional binary hypercube with Hamming distance $d_H$. A **spread-$s$ circuit code** (for $s \ge 1$, $d \ge 2$) is a simple cycle $C = (c_0, c_1, \dots, c_{L-1})$ of length $L \ge 2s$ in $Q_d$ such that $d_H(c_i, c_{i+1 \bmod L}) = 1$ for all $i$ and
$$d_H(c_i, c_j) \ge \min\!\big(d_C(i, j),\, s\big) \qquad \text{for all } 0 \le i, j < L,$$
where $d_C(i, j) = \min(|i - j|, L - |i - j|)$. At $s = 3$, the condition $L \ge 6$ excludes degenerate 4-cycles; it has no effect on extremal lengths for $d \ge 4$. Code- and coset-based circuit-code constructions have a long lineage including Singleton (1966), Klee (1967), Preparata and Nievergelt (1974), Evdokimov (1976; 2014 survey), van Zanten and Haryanto (2008, who constructed snakes from Reed-Muller codes; note that the $[8, 4, 4]$ code used in our $d = 10$ and $d = 11$ lifts is the first-order Reed-Muller code $\mathrm{RM}(1, 3)$), Byrnes and Spinu (2019), and Garcia Roman (2026).

Comparisons below are stated against the compiled spread-3 lower-bound table of Byrnes (2016/2017, Table 3, aggregating prior published records including Paterson and Tuliani 1998, Wynn 2012, and Hood et al. 2015), supplemented by a bounded literature sweep conducted on December 30, 2026 across OEIS, arXiv, Zenodo, HAL, Crossref, GitHub, and Leaps in Bounds (plus indirect web-search coverage of ResearchGate). **Important note on the $d = 18$ baseline:** Byrnes's compiled Table 3 entry $5212$ at $d = 18$ equals Singleton's generic one-dimension extension of the $d = 17$ entry ($3910 + 2 \lfloor 3910 / 6 \rfloor = 5212$), rather than a dedicated $d = 18$ search; all reported percentage gains at $d = 18$ (`+203.6%`) should be read in that context. Except at $d = 10$, where the sphere-packing upper bound of Blass et al. (2001) is matched identically, the entries below are constructive lower bounds and carry no claim of global optimality or global priority.

| Dim $d$ | Compiled Baseline (Byrnes Table 3) | Verified $K(d, 3)$ | Gain over Baseline | Sphere-Packing Ceiling $\mathrm{UB}(d)$ | Ceiling Ratio | Construction Method & Provenance | Pure-Kernel Lean 4 Theorem |
|---:|---:|---:|---:|---:|---:|---|---|
| 10 | 102 | **128 (EXACT)** | +26 (+25.5%) | **128** | **100.00%** | 4-phase `[8,4,4]` Gray-2 lift (`C_128` from Lyle 2026) | `K_10_3_exact` |
| 11 | 160 | **192** | +32 (+20.0%) | 226 | 84.96% | 6-phase `[8,4,4]` (2 non-iso, **NEW**) | `K_11_3_witness`, `K_11_3_witness_alt` |
| 12 | 288 | **312** | +24 (+8.3%) | 408 | 76.47% | Spliced Best-40 4-phase cover (**NEW**) | `K_12_3_witness` |
| 13 | 494 | **512** | +18 (+3.6%) | 744 | 68.82% | 3-bit reflected Gray lift (**NEW**) | `K_13_3_witness` |
| 14 | 812 | **960** | +148 (+18.2%) | 1364 | 70.38% | 4-phase affine `[12,7,4]` (120/128, **NEW**) | `K_14_3_witness` |
| 15 | 1380 | **2048** | +668 (+48.4%) | 2520 | 81.27% | Switched `[13,8,4]` (256/256 full, **NEW**) | `K_15_3_witness` |
| 16 | 2240 | **4008** | +1768 (+78.9%) | 4680 | 85.64% | Switched `[14,9,4]` (501/512, **NEW**) | `K_16_3_witness` |
| 17 | 3910 | **8160** | +4250 (+108.7%) | 8738 | 93.39% | Switched `[15,10,4]` (1020/1024, **NEW**) | `K_17_3_witness` |
| 18 | 5212* | **15824** | +10612 (+203.6%)* | 16384 | 96.58% | Switched `[16,11,4]` (1978/2048, **NEW**) | `K_18_3_witness` |

*\*At $d = 18$, Byrnes's compiled baseline $5212$ is Singleton's generic one-dimension extension of the $d = 17$ entry ($3910 + 2 \lfloor 3910/6 \rfloor = 5212$). Note on $d = 16$ ceiling: $\mathrm{UB}(d) = 2 \lfloor 2^{d-1}/(d-2) \rfloor$ evaluates at $d = 16$ to $2 \lfloor 32768 / 14 \rfloor = 4680$ (`K_16_3_upper`), since $4682 \cdot 14 = 65548 > 65536$.*

![Spread-3 Circuit Codes in Binary Hypercubes Q_d (d = 8 to 18)](figures/fig1_spread3_records.png)

### 1.3 Connected Domination Numbers $\gamma_c(Q_n)$ and $\gamma_c(FQ_n)$

For any connected graph $G$ of order $N \ge 3$, the connected domination number $\gamma_c(G)$ and maximum-leaf spanning tree number $L(G)$ satisfy $\gamma_c(G) + L(G) = N$. The folded hypercube $FQ_n$ ($n \ge 3$) is the $n$-regular Cayley graph on $\mathbb{F}_2^{n-1}$ with generators $\{e_0, \dots, e_{n-2}, \mathbf{1}^{n-1}\}$ (our folded-cube lower-bound theorem applies for $n \ge 4$). All five CDS upper-bound vertex sets (`Q_8 <= 46`, `Q_9 <= 79`, `Q_10 = 128`, `FQ_9 <= 40`, `FQ_10 <= 72`) and the doubled $Q_{11} \le 256$ bound were previously published in Lyle (2026, DOI `10.5281/zenodo.25790523`) and are formally certified in Lean 4 here; the **new** results in this table are the strict lower bound $\gamma_c(Q_8) \ge 43$ (with $L(Q_8) \le 213$ and $A052185(8) \ge 43$), the LRAT exclusion of all dominating 64-cycles in $FQ_{10}$, and the Lean 4 formalizations.

| Graph $G$ | Order $N$ | Deg $d$ | Comparator UB | Verified Interval $[\mathrm{LB}, \mathrm{UB}]$ | Max-Leaf $L(G)$ | Provenance, Structural & OEIS Notes | Lean 4 Theorems |
|---|---:|---:|---:|---|---|---|---|
| $Q_8$ | 256 | 8 | 56 (doubled $Q_7$) | **$[43, 46]$** | $[210, 213]$ | **NEW** LRAT/Lean LB $42 \to 43$ ($A052185(8) \ge 43$); UB $46$ from Lyle (2026); $A052184(8) \ge 44$ is Blass et al. (2001, Cor. 1) | `gamma_c_Q8_lower_43`, `gamma_c_Q8_upper` |
| $Q_9$ | 512 | 9 | 94 (Griggs 2021) | **$[73, 79]$** | $[433, 439]$ | UB $79$ from Lyle (2026); $-15$ below Griggs (2021) UB 94 | `gamma_c_Q9_lower`, `gamma_c_Q9_upper` |
| $Q_{10}$ | 1024 | 10 | 158 (Griggs / Blass et al.) | **$[128, 128]$ (EXACT)** | **$896$ (EXACT)** | Exact $A052184(10) = A052185(10) = 128$ from Lyle (2026); Lean-certified here | `gamma_c_Q10_exact` |
| $Q_{11}$ | 2048 | 11 | 286 (Griggs 2021) | **$[228, 256]$** | $[1792, 1820]$ | UB $256$ from Lyle (2026, doubled $Q_{10}$); **NEW** conditional optimum $256$ for supersets of `k11_3_192_alg.json` | `cds_Q_lower_bound` |
| $FQ_9$ | 256 | 9 | 56 (derived from $Q_8$) | **$[37, 40]$** | $[216, 219]$ | OEIS `A404241`: LB $37$ by Weisstein (Dec 29, 2026); UB $40$ from Lyle (2026); LB $36$ in Lean | `gamma_c_FQ9_lower` ($\ge 36$), `gamma_c_FQ9_upper` |
| $FQ_{10}$ | 512 | 10 | 94 (derived from $Q_9$) | **$[64, 72]$** | $[440, 448]$ | **NEW** LRAT exclusion of all dominating $C_{64}$ (unrestricted 64-CDS open); UB $72$ from Lyle (2026) | `gamma_c_FQ10_lower`, `gamma_c_FQ10_upper` |

*Scope note on doubling (from Lyle 2026):* Doubling $\gamma_c(Q_{10}) = 128$ yields $\gamma_c(Q_n) \le 2^{n-3}$ for $n \ge 10$, which improves Griggs (2021; arXiv:1905.13292, Proposition 5.1) for $n = 10, 11, 12, 13$. For $n = 14$ and $n = 15$, Griggs Section 6 combined with a binary length-11 radius-1 covering code of size $K(11, 1) \le 192$ (Cohen et al. 1997; Keri 2006) yields $1918 < 2048$ and $3454 < 4096$. The folded-cube comparators $56$ and $94$ are derived comparators inherited from the spanning subgraphs $Q_8 \subset FQ_9$ and $Q_9 \subset FQ_{10}$.

![Connected Domination Bounds and Nonlinear Coset Switching](figures/fig2_cds_and_switching.png)

---

## 2. Main Mathematical Theorems

### Theorem 2.1 (Sphere-Packing Upper Bound, Square-Growth Bounds, and Exact Dimension-10 Extrema)
Let $d \ge 4$ and let $C = (c_0, \dots, c_{L-1})$ be a spread-3 circuit code in $Q_d$ ($L \ge 6$). Then (Blass, Honkala, Karpovsky, and Litsyn 2001, Theorem 4 proof and following paragraph) $L$ is even and
$$L(d - 2) \le 2^d, \qquad \text{hence} \qquad K(d, 3) \le 2 \left\lfloor \frac{2^{d-1}}{d - 2} \right\rfloor.$$
Furthermore, for any connected dominating set $S$ of $Q_d$ ($d \ge 3$) or $FQ_d$ ($d \ge 4$), extending the path domination bound of Blass et al. (2001, Lemma 1 and Theorem 1) and the $FQ_9$ adjacent-pair growth argument of Weisstein (OEIS `A404241`, December 29, 2026) to arbitrary connected sets (Lyle 2026, Theorem 2.1),
$$2^d \le (d - 2)|S| + 4 \quad (\text{in } Q_d), \qquad 2^{d-1} \le (d - 2)|S| + 4 \quad (\text{in } FQ_d).$$
By Blass et al. (2001, Theorem 4), for every $d \ge 5$, a cycle of length $2^d / (d - 2)$ in $Q_d$ is a spread-3 circuit code if and only if it is a dominating cycle. At $d = 10$, equality $2^{10}/8 = 128$ is attained by the explicit 4-phase `[8,4,4]` Gray-2 lifted cycle $C_{128} \subset Q_{10}$ previously published in Lyle (2026, DOI `10.5281/zenodo.25790523`) and formally certified in Lean 4 here (`K_10_3_exact`, `gamma_c_Q10_exact`):
$$K(10, 3) = 128, \qquad \gamma_c(Q_{10}) = 128, \qquad L(Q_{10}) = 896, \qquad A052184(10) = A052185(10) = 128.$$

**Proof sketch (formalized in `CircuitCodes/Bounds.lean`).** Since $Q_d$ is bipartite and $s \ge 1$, every step flips Hamming parity, forcing $L$ even. For $L = 6$, $6(d - 2) \le 2^d$ holds directly for all $d \ge 4$ (in a spread-3 hexagon, alternating fourth corners coincide within each parity class, so this case is handled separately). For $L \ge 8$, associate to each index $i \in \mathbb{Z}_L$ the block $B_i = \{c_i, u_i\} \cup T_i$, where $u_i = c_i \oplus c_{i+1} \oplus c_{i+2}$ is the unique fourth corner of the 4-cycle on $(c_i, c_{i+1}, c_{i+2})$ and $T_i = N(c_i) \setminus \{c_{i-1}, c_{i+1}, u_{i-2}, u_i\}$. By the spread-3 condition, no two vertices at cyclic distance $\ge 3$ share a neighbor and all $u_i$ lie outside $C$ and are pairwise distinct. Thus the $L$ blocks $B_i$ are pairwise disjoint subsets of $Q_d$, each of size at least $2 + (d - 4) = d - 2$, yielding $L(d - 2) \le 2^d$.

For connected domination in any $d$-regular Cayley graph on $\mathbb{F}_2^m$ of order $2^m$ ($d \ge 3$ for $Q_d$, $d \ge 4$ for $FQ_d$), ordering $S$ as $v_0, v_1, \dots, v_{k-1}$ so each $v_t$ ($t \ge 1$) is adjacent to an earlier vertex $v_p$ ($p < t$) yields $|N[v_0]| = d + 1$, $|N[v_0] \cup N[v_1]| \le 2d$, and at every step $t \ge 2$, choosing an earlier neighbor $v_q$ of $v_p$ (taking $q = 1$ if $p = 0$) gives three distinct already-covered vertices $\{v_t, v_p, v_q \oplus v_p \oplus v_t\} \subseteq N[v_t]$, capping new coverage at $d - 2$. Summing gives $2^m \le 2d + (k - 2)(d - 2) = (d - 2)k + 4$. Substituting $d = 10$ gives $K(10, 3) \le 128$ and $\gamma_c(Q_{10}) \ge 128$, both met by `k10_3_128_exact.json` (which has the identical vertex set as `cds_q10_128.json` from Lyle 2026). $\square$

*Remark on the structure of $C_{128}$ (originally noted in Lyle 2026):* Projected onto the two control bits (indices 2 and 7, zero-based), $C_{128}$ is a 4-phase Gray-2 interleaving whose 64 data words partition into four disjoint affine cosets of $[8, 4, 4] = \mathrm{RM}(1, 3)$ extended Hamming codes with residue parities odd, even, odd, even and common linear direction intersection $\{0, 255\}$. Under the cyclic vertex ordering, the half-turn translation is $v \mapsto v \oplus \mathrm{0x37B}$ (Hamming weight 8, fixing bits 2 and 7), not ambient complementation $\mathrm{0x3FF}$.

---

### Theorem 2.2 (General $P$-Phase Control-Coil Interleaving)
Let $G = (g_0, \dots, g_{P-1})$ be an induced cycle (spread-2 circuit code) of even length $P \ge 4$ in $Q_r$, and let $Y = (y_0, \dots, y_{M-1})$ be a simple cycle in $Q_n$ of length $M \ge 2P$ divisible by $P$. Define the interleaved cycle $C = (c_0, \dots, c_{2M-1})$ in $Q_{n+r}$ by
$$c_{2t} = (g_{t \bmod P},\, y_t), \qquad c_{2t+1} = (g_{(t+1) \bmod P},\, y_t) \qquad (0 \le t < M).$$
Then $C$ is a spread-3 circuit code in $Q_{n+r}$ if and only if for every residue class $r \in \{0, \dots, P - 1\}$ and all distinct indices $t \neq s$ with $t \equiv s \pmod P$,
$$d_H(y_t, y_s) \ge 4.$$

*(This if-and-only-if characterization lies in the classical coordinate-interleaving / code-coset circuit-code tradition of Singleton 1966, Klee 1967, Preparata and Nievergelt 1974, Evdokimov 1976/2014, and van Zanten and Haryanto 2008.)*

**Proof.** Necessity: for distinct $t, s$ with $t \equiv s \pmod P$, $d_C(2t, 2s) \ge 2P \ge 8 > 3$, while the control halves of $c_{2t}$ and $c_{2s}$ are equal; thus $d_H(y_t, y_s) \ge 3$, and by bipartiteness $y_t, y_s$ share Hamming parity so $d_H(y_t, y_s) \ge 4$.

Sufficiency: each step flips one bit (including closure since $P \mid M$). Simplicity of $Y$ and distinctness of consecutive $g_k$ ensure all $2M$ vertices are distinct. Write $E(t) = c_{2t}$ and $O(t) = c_{2t+1}$ and check forward index offsets $s - t$:
- $s = t$: $d_H = 0$ (EE, OO) or $1$ (EO, OE), matching $d_C \in \{0, 1\}$.
- $s \equiv t + 1 \pmod M$: $d_H(y_t, y_s) = 1$, while control distances are $1, 2, 0, 1$ for EE, EO, OE, OO, giving total distances $2, 3, 1, 2$ matching exact shorter cyclic arcs.
- $s \neq t$ with $s \equiv t \pmod P$: $d_H(y_t, y_s) \ge 4$ directly gives total distance $\ge 4$.
- $s \equiv t + 1 \pmod P$ nonconsecutive: comparing $y_s$ with $y_{(t+1) \bmod M}$ (same residue class, hence distance $\ge 4$) via the triangle inequality gives $d_H(y_t, y_s) \ge 3$, yielding total distance lower bounds of $4, 5, 3, 4$ for EE, EO, OE, OO respectively (all $\ge 3$).
- $s \equiv t + 2 \pmod P$: $y_t, y_s$ are distinct of equal parity, so $d_H(y_t, y_s) \ge 2$, while for an induced cycle $G$, $d_H(g_t, g_{t+2}) = 2$ and $g_t \neq g_{t+3}$, $g_{t+1} \neq g_{t+2}$, giving control distance $\ge 1$ (and $\ge 2$ for EE/OO), hence total distance $\ge 3$.
- Negative offsets $s \equiv t - 1, t - 2 \pmod P$ follow symmetrically by reversing the roles of $t$ and $s$ (transposing EO and OE).
- All remaining residues (where the control index gap is neither $0, \pm 1$, nor $\pm 2$ modulo $P$): inducedness of $G$ gives control distance $\ge 2$ while distinctness of $y_t, y_s$ gives data distance $\ge 1$, totaling $\ge 3$. $\square$

*Corollaries:*
1. Taking $P = 4$ ($G = (00, 01, 11, 10)$ in $Q_2$) yields the formally certified theorem `gray2Interleave_isCircuitCode` and recovers Singleton's (1966) classical spread-3 doubling step (`spread3_doubling`, corresponding to Construction 3 in Byrnes 2016/2017: $N' = N + (k + 1)\lfloor N / (k + 1) \rfloor$, which equals $2N$ at $k = 3$ whenever $4 \mid N$): any spread-3 circuit code of length $L \ge 8$ with $4 \mid L$ in $Q_d$ lifts to length $2L$ in $Q_{d+2}$. Applying Singleton's doubling step inductively to our seeds $K(10, 3) = 128$ and $K(11, 3) \ge 192$ yields the Lean-certified infinite families $K(10 + 2k, 3) \ge 128 \cdot 2^k$ and $K(11 + 2k, 3) \ge 192 \cdot 2^k$ (`K_even_infinite_family`, `K_odd_infinite_family`), where the new contributions are the $d = 10, 11$ seeds and the Lean 4 formalization. Pure doubling grows as $O(2^{d/2})$ and falls below Byrnes Table 3 across $12 \le d \le 30$; it does not reach the sphere-packing asymptotic order $\Theta(2^d / d)$ (Byrnes and Spinu 2019; Garcia Roman 2026).
2. At $d = 13$, the witness `k13_3_512.json` uses a 3-bit reflected Gray cycle of length 8 on the low 3 bits (which has chords and is outside the induced-control hypothesis of Theorem 2.2) paired with a strictly induced $Q_{10}$ 256-cycle having zero distance-2 conflicts at index difference $0 \pmod 8$; its validity is certified directly in Lean via `checkSpread3Mask_sound`.

---

### Theorem 2.3 (Perfect Unit-Edge Matchings and Residual-Containment Shortened Cosets)
1. *(Counting matching for full extended codes.)* Let $n = 2^m$ ($m \ge 3$), and let $A, B \subset Q_n$ be two constant-parity codes of opposite parity, each of minimum Hamming distance at least $4$ and maximum size $|A| = |B| = 2^{n - m - 1}$. Then (by standard perfect-code packing) the bipartite graph of unit-distance edges between $A$ and $B$ is a perfect matching. If $B = \{y \in Q_n : H y = b,\, \mathrm{wt}(y) \equiv p \pmod 2\}$ is an affine coset of a linear extended Hamming code with distinct $m$-bit column labels $H = (h_0, \dots, h_{n-1})$, then the unique partner of $x \in A$ flips the unique coordinate $j$ satisfying $h_j = Hx \oplus b$.
2. *(Residual-containment criterion for shortened linear cosets.)* Let $A = x_0 + L_A$ and $B = \{y \in Q_n : H_B y = b_B,\, \mathrm{wt}(y) \equiv p_B \pmod 2\}$ be opposite-parity affine cosets of linear distance-4 codes of equal cardinality in $Q_n$, where $H_B$ has distinct $m$-bit column labels $V_B = \{h_0, \dots, h_{n-1}\}$. Every $x \in A$ has a unique unit-distance neighbor in $B$ if and only if the affine residual image satisfies
$$(H_B x_0 \oplus b_B) + H_B(L_A) \subseteq V_B.$$
In particular, if $H_A$ and $H_B$ permute a linear subspace $W \subseteq V_B$ on the same coordinates and agree elsewhere, and $b_A \oplus b_B \in W$, then the bipartite unit-edge graph between $A$ and $B$ is a perfect matching.

**Proof.** For (1), distance $\ge 4$ makes the $n$-element open 1-balls around vertices of $A$ pairwise disjoint inside the opposite-parity half-cube of size $2^{n-1}$. Since $|A| \cdot n = 2^{n-m-1} \cdot 2^m = 2^{n-1}$, every vertex of the opposite parity (in particular every $y \in B$) has a unique neighbor in $A$, and symmetrically every $x \in A$ has a unique neighbor in $B$. No linearity is needed for existence; linearity of $B$ yields the syndrome formula.

For (2), for $x \in A$ of opposite parity to $B$, $x \oplus e_j \in B$ iff $H_B(x \oplus e_j) = b_B$, i.e., $h_j = H_B x \oplus b_B$. Since columns of $H_B$ are distinct, a unique such $j$ exists iff $H_B x \oplus b_B \in V_B$ for all $x \in A$, which is precisely $(H_B x_0 \oplus b_B) + H_B(L_A) \subseteq V_B$. Injectivity follows from $d_{\min}(A) \ge 4$, and $|A| = |B|$ makes the injection a bijection. (Opposite parity and containment in $V_B$ are both indispensable: quotient equality modulo a direction space $W$ is insufficient in general whenever $W \not\subseteq V_B$.) $\square$

*Caution on global tours:* Local perfect matchings between consecutive layers $A_0, A_1, \dots, A_{P-1}$ do not by themselves force the composed return permutation $\rho : A_0 \to A_0$ to be a single cycle, nor do they force disjointness across non-adjacent layers. Both global simplicity of the selected orbit and layer disjointness on that orbit must be certified independently.

---

### Theorem 2.4 (Affine-Layer Parity Obstruction and Four-Support Stabilizer Cap)
Let $A_0, A_1, \dots, A_{P-1} \subset Q_n$ be affine binary $a$-spaces ($a \ge 3$), each of constant Hamming parity and minimum distance at least $4$, such that each successive pair $(A_r, A_{(r+1)\bmod P})$ has a perfect unit-edge matching $f_r : A_r \to A_{(r+1)\bmod P}$.
1. *(Parity obstruction.)* If for every $r \in \mathbb{Z}_P$ the direction spaces $L_r, L_{(r+1)\bmod P}$ satisfy $\dim(L_r \cap L_{(r+1)\bmod P}) \ge 2$, then the return permutation $\rho = f_{P-1} \circ \dots \circ f_0 \in \mathrm{Sym}(A_0)$ is an **even** permutation. Consequently, $\rho$ cannot be a single $2^a$-cycle.
2. *(Application to shortened extended Hamming layers.)* For any $[n, n - 5, 4]$ constant-parity affine layers with $11 \le n \le 16$ ($a = n - 5 \ge 6$), every direction space lies in the $(n - 1)$-dimensional even-weight hyperplane, so $\dim(L_r \cap L_{r+1}) \ge 2(n - 5) - (n - 1) = n - 9 \ge 2$. Therefore, **no full $2^{n-5}$-orbit exists for any number of phases $P$ using constant-parity affine $[n, n - 5, 4]$ layers with perfect unit-edge matchings**.
3. *(Four-support affine family stabilizer cap at $n = 15$.)* Define the **four-support affine family** on $n = 15$ bits ($d = 17$, $P = 4$, each $A_r$ an affine $[15, 10, 4]$ layer with 5-dimensional dual check space $L_r^\perp$ containing the all-ones parity row $\mathbf{1}$) as those four-phase configurations in which: (i) for each cyclic edge $r \in \mathbb{Z}_4$, there exists a shared check vector $h_r \in L_r^\perp \cap L_{(r+1)\bmod 4}^\perp$; and (ii) in each phase $r \in \mathbb{Z}_4$, the three vectors $\{\mathbf{1}, h_{(r-1)\bmod 4}, h_r\}$ are linearly independent (equivalently, each $L_r^\perp$ is spanned by $\mathbf{1}, h_{(r-1)\bmod 4}, h_r$ together with at most two additional check rows, yielding joint check rank $\dim(\sum_{r=0}^3 L_r^\perp) \le 1 + 4 + 4 \cdot 2 = 13$; for example, choosing four distinct incident weight-8 support indicators in $\mathbb{F}_2^{15}$ automatically satisfies (ii) since two weight-8 vectors in length 15 cannot be complements). Then the common translation subgroup $T = \bigcap_{r=0}^3 L_r = (\sum_{r=0}^3 L_r^\perp)^\perp$ has dimension at least $15 - 13 = 2$ ($|T| \ge 4$) and commutes with $\rho$ by uniqueness of unit partners. Since every nonidentity $t \in T$ has order 2, the setwise stabilizer of any single return orbit inside $T$ has order at most 2, forcing every orbit to have a distinct translate of equal length and capping every single orbit in this four-support affine family at $\le 512 / 1024$ ($\le 4096$ lifted length).

**Proof.** Give each affine layer $A_r$ coordinates in $\mathbb{F}_2^a$. Every affine coordinate change in $\mathrm{AGL}(a, 2)$ is an even permutation for $a \ge 3$: a nonzero translation is a product of $2^{a-1}$ disjoint transpositions (even), and an elementary transvection $(u_1, u_2) \mapsto (u_1, u_2 + u_1)$ or coordinate swap is a product of $2^{a-2}$ disjoint transpositions (even since $a \ge 3$). For each step $r$, let $W = L_r \cap L_{(r+1)\bmod P}$ with $\dim W \ge 2$. Translation by any $w \in W$ preserves both $A_r$ and $A_{(r+1)\bmod P}$ and preserves Hamming distance 1; by uniqueness of unit partners, $f_r(x + w) = f_r(x) + w$. Choosing adapted affine bases extending the same basis of $W$ at both ends, $f_r$ permutes cosets of $W$ (each of size $|W| \ge 4$, so every coset swap is a product of $|W|$ transpositions, hence even) and acts inside each coset by a translation in $W$ (which is $|W|/2$ transpositions, even since $4 \mid |W|$). Thus every $f_r$ has sign $+1$, so $\rho$ has sign $+1$. A single cycle on $2^a$ elements has sign $(-1)^{2^a - 1} = -1$, a contradiction. For part (3), the joint check-rank bound $\le 13$ gives $\dim T \ge 2$. Equivariance of $\rho$ under $T$ implies that the subgroup $T_0 \le T$ stabilizing an orbit of size $m$ acts faithfully (since no nonzero translation fixes a word) and commutes with the transitive $m$-cycle, hence embeds into $\mathbb{Z}_m$. Its 2-torsion has order $\le 2$, so $[T : T_0] \ge 2$, giving at least two disjoint orbits of size $m$ inside the 1024-word layer, hence $m \le 512$. Note that part (3) is scoped to this four-support family (with joint check rank $\le 13$), whereas the general sign obstruction in parts (1)-(2) requires no shared-support condition. $\square$

*Remark:* At $n = 8$ ($d = 10, 11$), $a = 4$, and adjacent direction intersections can have dimension $1$, which is precisely where the obstruction ceases to apply and full $16/16$ orbits exist ($K(10, 3) = 128$ and $K(11, 3) \ge 192$).

---

### Theorem 2.5 (Nonlinear Coset-Switching Construction)
Classical switching constructions of nonlinear perfect binary codes modify a linear code on distance-preserving components, beginning with Vasil'ev (1962) and developed systematically through combinatorial constructions and $i$-component switching by Phelps (1983), Etzion and Vardy (1994), Phelps and LeVan (1999), Solov'eva (2001), and Ostergard, Pottonen, and Phelps (2010). We adapt this switching paradigm to shortened extended Hamming layers to preserve unit-edge matchings while breaking the affine parity obstruction of Theorem 2.4.

Let $B \subset Q_n$ be an affine $[n, n - 5, 4]$ layer ($12 \le n \le 16$) defined by constant parity $p$, distinct 4-bit column labels $V_B = \{h_0, \dots, h_{n-1}\} \subseteq \mathbb{F}_2^4$, and target syndrome $b \in \mathbb{F}_2^4$. Fix a nonzero shift mask $\delta \in \mathbb{F}_2^4 \setminus \{0\}$ such that $V_B$ contains the complete pair $\{0, \delta\}$. Partition the ambient label space $\mathbb{F}_2^4$ into its 8 pairs $P_0, P_1, \dots, P_7$ of the form $\{u_j, u_j \oplus \delta\}$ ordered by increasing smaller label (with $P_0 = \{0, \delta\}$); when $n < 16$, some pairs have only one present label (e.g., singleton label $12$ at $n = 13$ and singleton label $14$ at $n = 15$) or no present labels. For $x \in Q_n$, define its **pair-key** $\kappa(x) \in \mathbb{F}_2^8$ by $\kappa(x)_j = \bigoplus_{i : h_i \in P_j} x_i$ (absent labels contribute $0$). For any subset of keys $K \subseteq \mathbb{F}_2^8$, define the **switched layer**
$$B_K = \big\{\, x \in Q_n : \mathrm{wt}(x) \equiv p \pmod 2,\;\; H x = b \oplus \mathbf{1}_K(\kappa(x)) \cdot \delta \,\big\}.$$
*(Relation to $i$-components:)* In a full extended Hamming coset ($n = 16$), puncturing the zero-labeled overall-parity coordinate yields a length-15 perfect code in which shifting the coordinate labeled $\delta$ on an $i$-component (where $i$ is the coordinate with label $\delta$, in the sense of Solov'eva 2001 and Ostergard-Pottonen-Phelps 2010) preserves minimum distance 3. In the constant-parity extended and shortened length-$n$ setting, maintaining constant Hamming parity requires toggling both coordinates of the complete pair $P_0 = \{0, \delta\}$ simultaneously. Each pair-key fiber $\{x \in B : \kappa(x) = k\}$ is invariant under every product of an even number of complete-pair flips, while any single complete-pair flip (in particular the weight-2 vector supported on $\{0, \delta\}$) preserves $\kappa(x)$ and shifts the fiber into the coset with syndrome $b \oplus \delta$; thus choosing $K \subseteq \mathbb{F}_2^8$ switches an arbitrary union of $\{0, \delta\}$-pair components (the shortened extended-Hamming analogue of unions of $i$-components).

Then:
1. $|B_K| = |B| = 2^{n-5}$ and $d_{\min}(B_K) \ge 4$.
2. Let $A \subset Q_n$ (affine or itself switched) be an opposite-parity code with $|A| = |B|$ and $d_{\min}(A) \ge 4$. If for every $x \in A$ both the unswitched residual $r(x) = Hx \oplus b$ and its shifted residual $r(x) \oplus \delta$ belong to $V_B$, then the unit-distance edges between $A$ and $B_K$ form a **perfect matching**: denoting by $j, j'$ the unique coordinates with $h_j = r(x)$ and $h_{j'} = r(x) \oplus \delta$, the unique partner of $x \in A$ in $B_K$ is $y = x \oplus e_j$ if $\kappa(y) \notin K$, and $y' = x \oplus e_{j'}$ if $\kappa(y) \in K$.
3. Switching can strictly increase the affine hull dimension of a layer above $n - 5$, removing the hypotheses of Theorem 2.4; in particular, at $d = 15$ ($n = 13$), our verified witness attains affine hull dimensions $(8, 9, 9, 9)$ (vs. affine dimension $8$) and a single full $256$-cycle return permutation, directly certifying an odd return permutation.

**Proof.** Toggling the two coordinates with labels $0$ and $\delta$ (both present in $V_B$) preserves parity, leaves $\kappa(x)$ unchanged (toggling both bits of $P_0$), and shifts $Hx$ by $0 \oplus \delta = \delta$. Applying this involution exclusively on words with $\kappa(x) \in K$ gives a bijection $B \to B_K$, preserving cardinality. For minimum distance: distinct $x, y \in B_K$ share parity, so $d_H(x, y)$ is even. If $\mathbf{1}_K(\kappa(x)) = \mathbf{1}_K(\kappa(y))$, then $H(x \oplus y) = 0$, excluding weight-2 differences since column labels are distinct. If $\mathbf{1}_K(\kappa(x)) \neq \mathbf{1}_K(\kappa(y))$, then $H(x \oplus y) = \delta$; if $d_H(x, y) = 2$ on two present coordinates $\{i_1, i_2\}$, then $h_{i_1} \oplus h_{i_2} = \delta$, meaning $\{h_{i_1}, h_{i_2}\} = P_j$ is a complete pair, so toggling both bits leaves $\kappa(x) = \kappa(y)$, contradicting $\mathbf{1}_K(\kappa(x)) \neq \mathbf{1}_K(\kappa(y))$. Hence $d_{\min}(B_K) \ge 4$. For (2), since $r(x), r(x) \oplus \delta \in V_B$, coordinates $j, j'$ both exist and belong to the same ambient pair $P_q$; flipping either coordinate toggles $\kappa_q$ identically, so $\kappa(x \oplus e_j) = \kappa(x \oplus e_{j'})$, while $H(x \oplus e_{j'}) = b \oplus \delta$. Thus exactly one of $x \oplus e_j, x \oplus e_{j'}$ lies in $B_K$. Because $d_{\min}(A) \ge 4$, no two distinct $x_1, x_2 \in A$ can share a unit neighbor in $B_K$; equal cardinalities $|A| = |B_K|$ therefore make the map a perfect matching. $\square$

Applying stochastic key-flip optimization over switched layers bypasses both the parity obstruction and the $n = 15$ four-support stabilizer cap decisively (measured affine hull dimensions of the four phases are $(7,7,7,7)$ at $d = 14$, $(8,9,9,9)$ at $d = 15$, $(10,10,10,10)$ at $d = 16$, $(11,11,11,11)$ at $d = 17$, and $(12,12,12,12)$ at $d = 18$; the affine column records the best archived affine orbit from our search runs rather than a proven affine optimum):

| Dim $d$ | Data Dim $n$ | Layer Size $2^{n-5}$ | 4-Phase Capacity | Best Archived Affine Length | Winning Orbit / Layer | Winning Length | Utilization |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 14 | 12 | 128 | 1024 | 960 (120/128) | 120 / 128 (affine) | **960** | 93.75% |
| 15 | 13 | 256 | 2048 | 1776 (222/256) | **256 / 256 (FULL)** | **2048** | **100.00%** |
| 16 | 14 | 512 | 4096 | 3392 (424/512) | 501 / 512 | **4008** | 97.85% |
| 17 | 15 | 1024 | 8192 | 3488 (436/1024) | **1020 / 1024** | **8160** | **99.61%** |
| 18 | 16 | 2048 | 16384 | 15296 (1912/2048) | 1978 / 2048 | **15824** | 96.58% |

All five resulting cycles are independently verified by all-pairs exact checking and formally certified in pure-kernel Lean 4 (`Cert14_17.lean`, `Cert18.lean`).

---

### Theorem 2.6 (Lower Bound $\gamma_c(Q_8) \ge 43$ and Exclusion of Dominating $C_{64}$ in $FQ_{10}$)
1. Every connected dominating set $S$ of $Q_8$ satisfies $|S| \ge 43$. Together with the previously published upper-bound witness (`cds_q8_46.json` from Lyle 2026), this narrows $\gamma_c(Q_8)$ from $[42, 46]$ to $[43, 46]$ and establishes the new consequences
$$L(Q_8) \le 213 \quad (L(Q_8) \in [210, 213]), \qquad A052185(8) \ge 43$$
(improving Blass et al. 2001 Theorem 1's dominating-path lower bound $42$; note that the dominating-cycle bound $A052184(8) \ge 44$ was already proved by Blass et al. 2001, Corollary 1: $S(n) \ge 2 \lceil \frac{1}{2} \lceil 2^n / (n - 2) \rceil \rceil = 44$ at $n = 8$).
2. The folded hypercube $FQ_{10}$ contains no dominating simple cycle of length $64$. Consequently, $Q_{10}$ contains no ambient-antipodal ($v \mapsto v \oplus \mathrm{0x3FF}$) spread-3 circuit code of length $128$. (Whether $FQ_{10}$ admits an unrestricted non-cycle connected dominating set of size $64$ remains open.)

**Proof.**
*Step 1 (Zero-slack square growth and $\deg_S \le 2$ in $Q_8$).* By Theorem 2.1, $|S| \ge 42$. Suppose $|S| = 42$. In any connected ordering $v_0, \dots, v_{41}$ of $S$, the coverage bound is $16 + 40 \cdot 6 = 256 = |V(Q_8)|$ with zero slack. If some $c \in S$ had three distinct neighbors $n_1, n_2, n_3 \in S$, beginning the ordering with $(c, n_1, n_2, n_3)$ covers at most $9 + 7 + 6 + 5 = 27$ vertices (since $N[n_3]$ contains four distinct already-covered vertices $n_3, c, n_3 \oplus c \oplus n_1, n_3 \oplus c \oplus n_2$) and at most $27 + 38 \cdot 6 = 255 < 256$ total vertices, contradicting domination. Thus $\deg_S(u) \le 2$ for all $u \in S$, so $Q_8[S]$ is either an induced path $P_{42}$ or an induced cycle $C_{42}$.

*Step 2 (Parity-interval double counting).* Let $S = (c_0, \dots, c_{k-1})$ be either $P_{42}$ or $C_{42}$ in $Q_8$ ($N = 256, d = 8, k = 42$), or any dominating simple cycle $C_{64}$ in $FQ_{10}$ ($N = 512, d = 10, k = 64$, noting $FQ_{10}$ is bipartite because all 10 generators have odd weight in $\mathbb{F}_2^9$, and every distance-2 pair has exactly 2 common neighbors because the sole linear dependence among generators has weight $10 > 4$). For each $z \in V(G)$, set $I(z) = \{i : c_i \in N(z)\}$. Domination and connectivity give $|I(z)| \ge 1$ everywhere, and bipartiteness forces all indices in $I(z)$ to share the same parity mod 2. Let $p(z)$ count 2-step pairs $(i, i+2)$ contained in $I(z)$ (cyclically mod $k$ for a cycle). Since $|I(z)| \le d < k/2$ ($8 < 21$ and $10 < 32$), $I(z)$ is a proper nonempty subset of its parity path or cycle, so $p(z) \le |I(z)| - 1$, with equality iff $I(z)$ is a consecutive parity interval. Double counting gives
$$\sum_{z \in V(G)} (|I(z)| - 1) = dk - N = \begin{cases} 80 & (Q_8, k = 42), \\ 128 & (FQ_{10}, k = 64), \end{cases}$$
while every 2-step pair $(c_i, c_{i+2})$ has exact common-neighbor count $2$, so $\sum_z p(z) = 2(k - 2)$ for a path and $2k$ for a cycle. For $C_{42}$ in $Q_8$, $84 = 2 \cdot 42 \le \sum_z p(z) \le 80$ is impossible immediately (recovering the Blass et al. 2001 Corollary 1 exclusion of $C_{42}$ inside the Lean reduction). For $P_{42}$ in $Q_8$ ($80 = 80$) and $C_{64}$ in $FQ_{10}$ ($128 = 128$), equality holds at every $z \in V(G)$, forcing every $I(z)$ to be a consecutive parity interval.

*Step 3 ($|I(z)| \le 2$ and exact-one square rule).* If some $z$ had $|I(z)| \ge 3$, then $\{i, i+2, i+4\} \subseteq I(z)$ (taken modulo $k$ for a cycle). The second common neighbor $w \neq z$ of $c_i$ and $c_{i+4}$ has $\{i, i+4\} \subseteq I(w)$; because $I(w)$ is a consecutive parity interval (and in $FQ_{10}$, the complementary cyclic arc has size $31 > 10 = \deg(w)$), $i+2 \in I(w)$ as well, so $z$ and $w$ share three common neighbors $c_i, c_{i+2}, c_{i+4}$, contradicting unique 4-cycles. Hence $1 \le |I(z)| \le 2$ everywhere. In $FQ_{10}$, this forces $C_{64}$ to be induced. In both graphs, whenever distinct $a, b \in N(x) \cap S$, after orienting the path or cycle we have $I(x) = \{i, j\}$ with $j \equiv i + 2 \pmod k$, so the midpoint $c_{(i+1) \bmod k} \in S$ lies in $\{x, x \oplus a \oplus b\}$; absence of 4-cycles in $G[S]$ forces exactly one of $\{x, x \oplus a \oplus b\}$ to lie in $S$.

*Step 4 (Automorphism normalization and LRAT UNSAT).* The first four step generators $(g_0, g_1, g_2, g_3)$ of $(c_0, c_1, c_2, c_3, c_4)$ are pairwise distinct: consecutive repeats violate simplicity, two-step repeats ($g_2 = g_0$ or $g_3 = g_1$) create a chord violating inducedness, and $g_3 = g_0$ places $c_0$ and $c_4$ at distance 2 so they share a common neighbor $z$ whose consecutive parity interval $I(z) \supseteq \{0, 4\}$ would force $2 \in I(z)$ and $|I(z)| \ge 3$, contradiction. By $\mathrm{Aut}(Q_8) \cong \mathbb{F}_2^8 \rtimes S_8$ and $\mathrm{Aut}(FQ_{10}) \ge \mathbb{F}_2^9 \rtimes S_{10}$, we normalize $(c_0, c_1, c_2, c_3, c_4) = (0, 1, 3, 7, 15)$ (and for $Q_8$, since $c_0 = 0$ is a path endpoint, $e_1, \dots, e_7 \notin S$). The full $Q_8$ formula (`q8.cnf`, 63,629 clauses) uses membership variables plus auxiliary endpoint flags $257, \dots, 512$, whereas both the compact $Q_8$ subset (`q8_compact.cnf`) and the $FQ_{10}$ formula (`anti.cnf`) use membership variables alone. Specifically, `q8_compact.cnf` (578 clauses: 48 closed-neighborhood clauses, 1 selected-neighbor clause, 257 positive square clauses, 1 negative square clause, 260 neighbor triples, 5 positive units, 6 negative units) is refuted by a 229-step pure-RUP LRAT proof (`q8_compact.lrat`, 4,632 hints), independently replayed in C++20 (`scripts/check_lrat.cpp`), confirmed by an exhaustive depth-first prefix search (`scripts/q8_prefix_search.cpp`: `172,854` prefixes, max depth 20, 0 solutions), and proved end-to-end inside the Lean 4 kernel (`gamma_c_Q8_lower_43`). For $FQ_{10}$, `anti.cnf` (113,157 clauses) is refuted by a 177,077-step pure-RUP LRAT proof (`anti.lrat`, 3,236,104 hints), verified by `scripts/check_lrat.cpp`. If an ambient-antipodal spread-3 $C_{128}$ existed in $Q_{10}$, its tight neighborhood count $128 \cdot 8 = 1024$ would force domination, and $v \mapsto v \oplus \mathrm{0x3FF}$ (having no fixed points and swapping no adjacent vertices) would act as a half-turn projecting to a dominating $C_{64}$ in $FQ_{10}$, contradiction. $\square$

---

### Theorem 2.7 (Non-Isomorphic Realizations of $K(11, 3) \ge 192$ and Conditional $Q_{11}$ CDS Bound)
1. There exist at least two strictly non-isomorphic embedded spread-3 circuit codes of length $192$ in $Q_{11}$, namely `k11_3_192_sym.json` and `k11_3_192_alg.json`. Both share a 6-phase `[8,4,4]` extended Hamming structure and identical all-pairs Hamming distance spectrum $\{1:192, 2:192, 3:1248, 4:3552, 5:4512, 6:3552, 7:2592, 8:1728, 9:672, 10:96\}$, but are distinguished by their $\mathrm{Aut}(Q_{11})$-invariant sorted bit-flip frequency multisets:
   - `k11_3_192_sym.json`: $[6, 6, 14, 14, 14, 14, 14, 14, 32, 32, 32]$ (in this realization, every 5-step and every 6-step cyclic arc is strictly geodesic: $d_H(c_i, c_{i+5}) = 5$ and $d_H(c_i, c_{i+6}) = 6$ for all $192$ indices);
   - `k11_3_192_alg.json`: $[10, 10, 10, 10, 14, 14, 14, 14, 32, 32, 32]$ (having 176 geodesic 5-step arcs and 160 geodesic 6-step arcs).
2. Extending `k11_3_192_alg.json` to a connected dominating set of $Q_{11}$ requires at least $64$ additional vertices (total size $256$): the uncovered complement of $N[C_{192}]$ consists of $160$ vertices in each of the two unused 3-bit control slices (`010` and `101`), where each vertex has exactly $5$ open neighbors in the uncovered set (and $\le 1$ outside those slices). Ordering any connected superset starting from $C_{192}$ and adjoining one adjacent vertex at a time, each added vertex is already dominated upon arrival (having an earlier neighbor) and therefore newly covers at most $5$ originally uncovered open neighbors, giving $\ge 320 / 5 = 64$ additions. Copying data phases 0 and 1 into each missing slice attains size $256$, proving optimality among connected supersets of this $C_{192}$ (without constraining other subsets of $Q_{11}$).

---

## 3. Pure `Init`-Only Lean 4 Formalization and Axiom Audit

Prior Lean 4 formalizations of hypercube circuit codes include Miguel Garcia Roman ([DOI 10.5281/zenodo.25167148](https://doi.org/10.5281/zenodo.25167148), December 2026, Lean 4.36.0), who defined `IsCircuit` and `HasSpread` and formalized the asymptotic sphere-packing order $\Theta(2^q / q^{\lfloor(s-1)/2\rfloor})$ including spread-3 packing upper bounds, and Katsutoshi Hashimoto ([DOI 10.5281/zenodo.24916094](https://doi.org/10.5281/zenodo.24916094), December 2026), who developed a pure-kernel Lean 4 library for spread-2 snake and coil Terwilliger-shell SDP upper bounds.

Our contribution in `lean4_project/` is a self-contained pure `Init`-only Lean 4.37.1 library (**zero Mathlib dependencies**, **zero `sorry`**, **zero `admit`**, **zero `native_decide`**, strictly standard axioms `[propext, Classical.choice, Quot.sound]`) focused specifically on certifying: (a) the finite spread-3 lower-bound witnesses across all nine dimensions $d = 10, \dots, 18$ (including both dimension-11 witnesses, noting that their two Lean statements assert existence of length 192 without formalizing inequivalence); (b) the spread-3 sphere-packing upper bounds for $d = 9, \dots, 18$ and exact dimension-10 extrema $K(10, 3) = \gamma_c(Q_{10}) = 128$; (c) the unified Cayley square-growth lower bounds for $Q_d$ and $FQ_d$ and the five previously published CDS upper-bound witnesses from Lyle (2026) for $Q_8, Q_9, Q_{10}, FQ_9, FQ_{10}$; (d) the complete end-to-end proof of $\gamma_c(Q_8) \ge 43$; and (e) the four-phase Gray lift and Singleton's doubling step applied to the $d = 10, 11$ seeds. The general $P$-phase equivalence (Theorem 2.2), matching theorems (Theorem 2.3), Affine-Layer Parity Obstruction (Theorem 2.4), Nonlinear Coset-Switching (Theorem 2.5), $FQ_{10}$ dominating 64-cycle LRAT exclusion (Theorem 2.6(2), verified by `scripts/check_lrat.cpp`), embedded non-isomorphism and conditional $Q_{11}$ bound (Theorem 2.7), leaf identity, and OEIS deductions are established mathematically in Section 2 rather than inside Lean.

1. **`CircuitCodes/Defs.lean` & `CircuitCodes/Bounds.lean`:** Exact definitions of `popcount`, `hammingDist`, `adjQ`, `adjFQ`, `IsCircuitCode`, `IsCDS_Q`, `IsCDS_FQ`; proofs of `circuitCode_even_length`, `spread3_upper_bound` (Blass et al. 2001) with exact parity-sharpened corollaries `K_9_3_upper` through `K_18_3_upper` (including `K_16_3_upper <= 4680`), and unified Cayley square-growth bounds `cds_Q_lower_bound` and `cds_FQ_lower_bound` with corollaries for $Q_8, Q_9, Q_{10}, FQ_9, FQ_{10}$.
2. **`CircuitCodes/Certificates.lean`:** Both direct $O(L^2)$ checker `checkCircuitCode` and sliding-window bitmask checker `checkSpread3Mask` ($O(L d^2)$ `Nat` mask operations) with soundness proofs, plus bitmask CDS checkers `checkCDS_Q` and `checkCDS_FQ` ($O(|S| d)$ `Nat` mask operations). Certifies `K_10_3_exact`, `K_11_3_witness`, `K_11_3_witness_alt`, `K_12_3_witness` (312), `K_13_3_witness` (512), `gamma_c_Q10_exact`, and the five CDS upper bounds (`Q_8 <= 46`, `Q_9 <= 79`, `Q_10 = 128`, `FQ_9 <= 40`, `FQ_10 <= 72`).
3. **`CircuitCodes/Algebraic.lean`, `Cert14_17.lean`, `Cert18.lean`:** Full proof of `gray2Interleave_isCircuitCode`, `spread3_doubling` (Singleton 1966), infinite families `K_even_infinite_family` and `K_odd_infinite_family`, and the open-1-ball bitmask soundness theorem `isGray4Base_of_openBalls` ($O(M n)$ `Nat` mask operations). Pure-kernel `rfl` certifies `K_14_3_witness` (960), `K_15_3_witness` (2048), `K_16_3_witness` (4008), `K_17_3_witness` (8160), and `K_18_3_witness` (15824).
4. **`CircuitCodes/Q8LRAT.lean` & `CircuitCodes/Q8Lower.lean`:** Complete end-to-end formalization of Theorem 2.6(1). `Q8LRAT.lean` implements a 10-bit binary-trie clause store with `Nat`-bitmask RUP unit propagation (`checkLRAT_sound`), certifies in `rfl` that all 578 clauses of `q8CompactCNF` match the seven normalized tight-path axioms (`check_q8CompactCNF_valid`), and certifies in `rfl` that all 229 LRAT steps derive the empty clause (`check_q8CompactLRAT_ok`), proving `normalized_tight_q8_unsat`. `Q8Lower.lean` formalizes the full graph-theoretic reduction ($\deg_S \le 2$, induced $P_{42}/C_{42}$ decomposition, parity-interval double counting ruling out $C_{42}$ and proving $|I(z)| \le 2$, and $\mathrm{Aut}(Q_8)$ bit-permutation normalization) to establish `gamma_c_Q8_lower_43 : ∀ S, IsCDS_Q 8 S -> 43 ≤ S.length`.

### Complete `#print axioms` Audit (`lean4_project/lean4_axiom_audit.log`)

Running `lake clean && lake build` (37 jobs, 0 errors, 0 warnings) followed by `lake env lean CircuitCodes/AxiomCheck.lean` reports exclusively the standard axioms `[propext, Classical.choice, Quot.sound]` for all 48 audited theorems:

| Category | Audited Lean 4 Declarations (48 total) | Axiom Footprint |
|---|---|---|
| Spread-3 upper bounds | `circuitCode_even_length`, `spread3_upper_bound`, `K_9_3_upper` .. `K_18_3_upper` (12) | `[propext, Classical.choice, Quot.sound]` |
| CDS lower bounds | `cds_Q_lower_bound`, `cds_FQ_lower_bound`, `gamma_c_Q8_lower`, `gamma_c_Q8_lower_43`, `gamma_c_Q9_lower`, `gamma_c_Q10_lower`, `gamma_c_FQ9_lower`, `gamma_c_FQ10_lower` (8) | `[propext, Classical.choice, Quot.sound]` |
| Soundness & LRAT UNSAT | `checkCircuitCode_sound`, `checkSpread3Mask_sound`, `checkCDS_Q_sound`, `checkCDS_FQ_sound`, `isGray4Base_of_openBalls`, `checkLRAT_sound`, `q8_compact_unsat`, `normalized_tight_q8_unsat` (8) | `[propext, Classical.choice, Quot.sound]` |
| Spread-3 witnesses ($d = 10..18$) | `K_10_3_witness`, `K_10_3_exact`, `K_11_3_witness`, `K_11_3_witness_alt`, `K_12_3_witness`, `K_13_3_witness`, `K_14_3_witness`, `K_15_3_witness`, `K_16_3_witness`, `K_17_3_witness`, `K_18_3_witness` (11) | `[propext, Classical.choice, Quot.sound]` |
| Algebraic lifts & CDS UBs | `gray2Interleave_isCircuitCode`, `spread3_doubling`, `K_even_infinite_family`, `K_odd_infinite_family`, `gamma_c_Q10_exact`, `gamma_c_Q8_upper`, `gamma_c_Q9_upper`, `gamma_c_FQ9_upper`, `gamma_c_FQ10_upper` (9) | `[propext, Classical.choice, Quot.sound]` |

---

## 4. Reproducibility, Verification, and Checksums

This repository is 100% self-contained. Every witness, CNF/LRAT proof, standalone Python verifier, C++20 all-pairs circuit verifier, C++20 strict pure-RUP LRAT verifier, C++20 exhaustive $Q_8$ prefix search, figure generator, and pure `Init`-only Lean 4.37.1 library is included with relative paths.

### Full Replay Commands (run from repository root)

```sh
# One-command replay: SHA-256 checks + Python verifier (controls & 15 witnesses)
#   + C++20 all-pairs circuit checker (169,290,904 pairs)
#   + C++20 strict pure-RUP LRAT replay (q8_compact, q8, anti)
#   + C++20 exhaustive Q_8 tight-path prefix search (172,854 prefixes, 0 solutions)
./scripts/replay_all.sh

# Include full cold Lean 4.37.1 build and 48-theorem axiom audit:
./scripts/replay_all.sh --with-lean
```

Or run each step individually from the repository root:

```sh
# 1. Verify repository-wide and canonical witness SHA-256 checksums
shasum -a 256 -c SHA256SUMS.txt
(cd canonical_witnesses && shasum -a 256 -c SHA256SUMS)

# 2. Run standalone Python exact verifier (positive/negative controls + all 15 witnesses)
python3 scripts/verify_witnesses.py --self-test
python3 scripts/verify_witnesses.py --all

# 3. Compile and run C++20 verifiers (all-pairs circuits, strict pure-RUP LRAT, Q_8 prefix search)
c++ -std=c++20 -O3 scripts/check_circuits.cpp -o /tmp/check_circuits
/tmp/check_circuits canonical_witnesses/k*.json

c++ -std=c++20 -O3 scripts/check_lrat.cpp -o /tmp/check_lrat
/tmp/check_lrat canonical_witnesses/q8_compact.cnf canonical_witnesses/q8_compact.lrat
/tmp/check_lrat canonical_witnesses/q8.cnf canonical_witnesses/q8.lrat
/tmp/check_lrat canonical_witnesses/anti.cnf canonical_witnesses/anti.lrat

c++ -std=c++20 -O3 scripts/q8_prefix_search.cpp -o /tmp/q8_prefix_search
/tmp/q8_prefix_search

# 4. Regenerate Lean witness modules (optional) and rebuild Lean 4.37.1 + axiom audit
python3 lean4_project/scripts/gen_lean_witnesses.py
export PATH="$HOME/.elan/bin:$PATH"
(cd lean4_project && lake clean && lake build && lake env lean CircuitCodes/AxiomCheck.lean)
```

*(On Linux systems without `shasum`, substitute `sha256sum -c`.)*

### Canonical Artifact Checksums (`canonical_witnesses/SHA256SUMS`)

```text
dce812ec7b015e0b195094e935e6d0af2647122f8421d2aeedfa2090ea992b5a  anti.cnf
418b0960efd1889541a2a4c6f632ebd0e3759c95c87cb63d997a7cf556ea772f  anti.lrat
4de0f871d99223a9c43c056f69ec71873855a075d1badd84bf025028109eb5a8  cds_fq10_72.json
21eb0c081ba92eb6022e37ea0c13b26029d1f9b16f59438fee2877ee3c1f2e04  cds_fq9_40.json
4bf7e057658b4476dd901508cb9c5f161b4aeaf073e39208a26d9f469a1c009e  cds_q10_128.json
42ded6dc5c17aa82ddc5207d93904421deb64ae0adb1635b32cc23003c8dc014  cds_q8_46.json
931256b282f3686af9cdd8902018cfda1f3619f157a1dad8cec877281ab6fe18  cds_q9_79.json
c657371e437f3b730524db19cc407061750a04df654207940f8bc2c978f85388  k10_3_128_exact.json
4f5242760eb923d8e7fb31abb945d274be19d4dd5a71a1033dd11ef40846c38f  k11_3_192_alg.json
63a4dfeafb8445fc4d829282f0645dc53b1a5bbe07592f63da73955011bcbbcf  k11_3_192_sym.json
ca1817591b025fa9145eca9e7165bde0bcdfd615ab88a2074fc6f01842ba91c9  k12_3_312.json
bc7744043de80beca211914ae763a4443c634a55c923e125c2c27760061f204e  k13_3_512.json
ba433492081b3d1a272a75ca58b45bc072ad6a0609b7cb817c7318b134b71ad7  k14_3_960.json
5cd3449ccab7beb4838b93e11bc47e7eb185741c9af84c96c96aa2a47327a48f  k15_3_2048.json
19471593b3504816c757a11a8d2bec35e9e6b43e3869b9c050553545543b9025  k16_3_4008.json
5db1f2009668b70915de51a9810311111a4d9538b7bf3eee840bbdb167c2c4c5  k17_3_8160.json
dae7b67c3c1049a60e7b1b6ad786a8c20397969077b5c94703e808893dd6b62e  k18_3_15824.json
7380b482b1cb1539aa992640e3709d19a65174a3aa84ca7a793b4863616a75dc  q8.cnf
3d7daabc304280ffbaf90c4fe384f0109266852c4a2b76ce3c2ec1ec2045b5d0  q8.lrat
e96fdd182abf113b1ce0d735e61fcab7f7918ed3b0fef70410ec311cb82e0b53  q8_compact.cnf
f4c0e0f9a5f43ad7d2b4054ef55a7d438b43e4a5735512e795298954ea80c82b  q8_compact.ids
68eb7c0d44e76059dc51b00ec5d7dd55a8f0d5331f6941b2aa947993c51fe506  q8_compact.lrat
```

Repository-wide checksums covering every tracked file are stored in `SHA256SUMS.txt`.

---

## References

1. U. Blass, I. Honkala, M. G. Karpovsky, and S. Litsyn, "Short Dominating Paths and Cycles in the Binary Hypercube," *Annals of Combinatorics* 5(1) (2001), 51-59, doi:10.1007/PL00001292.
2. K. M. Byrnes, "A New Method for Constructing Circuit Codes," arXiv:1604.02755 (2016); *Bulletin of the ICA* 80 (2017), 40-60.
3. K. M. Byrnes and F. Spinu, "On the Asymptotic Order of Circuit Codes," arXiv:1908.08817 (2019).
4. G. Cohen, I. Honkala, S. Litsyn, and A. Lobstein, *Covering Codes*, North-Holland (1997); and G. Keri, "Tables for bounds on covering codes" (2006), https://old.sztaki.hu/~keri/codes/.
5. T. Etzion and A. Vardy, "Perfect binary codes: constructions, properties, and enumeration," *IEEE Transactions on Information Theory* 40(3) (1994), 754-763, doi:10.1109/18.335887.
6. A. A. Evdokimov, "Chain codes with arbitrary distance," *Doklady Akademii Nauk SSSR* 228(6) (1976), 1273-1276; and A. A. Evdokimov, "Circuit codes and the snake-in-the-box problem," *Uchenye Zapiski Kazanskogo Universiteta. Seriya Fiziko-Matematicheskie Nauki* 156(3) (2014), 55-65.
7. M. Garcia Roman, "Circuit codes at the sphere-packing order," Zenodo (December 2026), doi:10.5281/zenodo.25167148.
8. J. R. Griggs, "Spanning Trees and Domination in Hypercubes," *Integers* 21A (2021), Paper No. A13 (arXiv:1905.13292, Proposition 5.1; reprinted in *Number Theory and Combinatorics*, De Gruyter, 2022, pp. 249-258, doi:10.1515/9783110754216-013).
9. K. Hashimoto, "snake-in-the-box-lean4: Pure-Kernel Lean 4 Proofs and Zero-Float Rational Terwilliger-Shell SDP Certificates for Snakes and Coils in Hypercubes," Zenodo (December 2026), doi:10.5281/zenodo.24916094.
10. S. Hood, D. Recoskie, J. Sawada, and D. Wong, "Snakes, coils, and single-track circuit codes with spread k," *Journal of Combinatorial Optimization* 30(1) (2015), 42-62, doi:10.1007/s10878-013-9630-z.
11. V. Klee, "A Method for Constructing Circuit Codes," *Journal of the ACM* 14(3) (1967), 520-528, doi:10.1145/321406.321414.
12. W. Lyle, "Exact Connected Domination Number of Q_10 (gamma_c = 128, L = 896), New Upper Bounds for Hypercubes and Folded Cubes, and Verified Domatic Partitions," Zenodo (December 30, 2026), doi:10.5281/zenodo.25790523 (concept DOI 10.5281/zenodo.25790522), https://github.com/waydelyle/hypercube-connected-domination-records.
13. OEIS Foundation Inc. (accessed December 30, 2026): E. W. Weisstein, `A404241` ($\gamma_c(FQ_n)$, created December 29, 2026, proving $a(9) \ge 37$); S. Litsyn, `A052184` and `A052185`; N. J. A. Sloane, `A000937`.
14. P. R. J. Ostergard, O. Pottonen, and K. T. Phelps, "The Perfect Binary One-Error-Correcting Codes of Length 15: Part II: Properties," *IEEE Transactions on Information Theory* 56(6) (2010), 2571-2582, doi:10.1109/TIT.2010.2046197 (arXiv:0903.2749).
15. K. G. Paterson and J. Tuliani, "Some new circuit codes," *IEEE Transactions on Information Theory* 44(3) (1998), 1305-1309, doi:10.1109/18.669420.
16. K. T. Phelps, "A Combinatorial Construction of Perfect Codes," *SIAM Journal on Algebraic Discrete Methods* 4(3) (1983), 398-403, doi:10.1137/0604040.
17. K. T. Phelps and M. LeVan, "Switching Equivalence Classes of Perfect Codes," *Designs, Codes and Cryptography* 16(2) (1999), 179-184, doi:10.1023/a:1017150214026.
18. F. P. Preparata and J. Nievergelt, "Difference-preserving codes," *IEEE Transactions on Information Theory* 20(5) (1974), 643-649, doi:10.1109/TIT.1974.1055267.
19. R. C. Singleton, "Generalized Snake-in-the-Box Codes," *IEEE Transactions on Electronic Computers* EC-15(4) (1966), 596-602, doi:10.1109/PGEC.1966.264382.
20. F. I. Solov'eva, "Structure of i-components of perfect binary codes," *Discrete Applied Mathematics* 111(1-2) (2001), 189-197, doi:10.1016/S0166-218X(00)00352-8.
21. A. J. van Zanten and L. Haryanto, "Sets of disjoint snakes based on a Reed-Muller code and covering the hypercube," *Designs, Codes and Cryptography* 48(3) (2008), 207-229, doi:10.1007/s10623-008-9202-x.
22. Yu. L. Vasil'ev, "On nongroup close-packed codes," *Problemy Kibernetiki* 8 (1962), 337-339.
23. E. Wynn, "Constructing circuit codes by permuting initial sequences," arXiv:1201.1647 (2012).
