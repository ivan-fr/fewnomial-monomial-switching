# Universal $d$-Fold Monomial Switching for Fewnomial Lower Bounds

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24655311.svg)](https://doi.org/10.5281/zenodo.24655311)

**100% Pure Lean 4.36.0 Formalization** (37 audited declarations, zero `sorry`, zero `admit`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`, zero tropical geometry) + **260-digit `mpmath` Independent Verification** + **Four-Source DP & BSS (2018) Log-Concave Envelope Audit** + **AMS LaTeX Paper**.

## Overview & Core Operator

We introduce and completely formalize a closed dimension-raising algebraic-analytic operator — **Universal $d$-Fold Monomial Switching** (`MonomialSwitching.SwitchableSystem.lift`) — mapping any switchable $n$-variable Laurent system of codimension $k$ with $(R_{\mathrm{on}}, R_{\mathrm{off}})$ nondegenerate positive roots to an $(n+1)$-variable system of codimension $k + d - 1$:

$$(n,\; k,\; R_{\mathrm{on}},\; R_{\mathrm{off}}) \;\longmapsto\; \bigl(n+1,\; k+d-1,\; d R_{\mathrm{on}} + R_{\mathrm{off}},\; (d-1) R_{\mathrm{on}} + R_{\mathrm{off}}\bigr) \qquad (\forall d \ge 1).$$

Iterating this single theorem on the constructive bivariate base $B(2, k) \ge 3k$ ($R_{\mathrm{off}} = 3k - 3$ for $k \ge 2$) yields unconditional pure-Lean 4 lower bounds (`AttainsFewnomialBound n k R`) for genuine polynomial systems.

> **Verification boundary:** Lean 4 proves the mathematical lower-bound predicate `AttainsFewnomialBound n k R` (`[L]`). All benchmark comparisons below (`[P]` / `[C]`) are external claims checked in [`scripts/verify_switching_records.py`](scripts/verify_switching_records.py) against all monomial-sharing products of the four published building-block families $\mathcal{A}_4 = \{\text{El Hilany } B(2,2)\ge 7,\ \text{Bihan/BRS } B(d,1)\ge d+1,\ \text{Descartes } B(1,d)\ge d+1,\ \text{Bihan–Santos–Spaenlehauer (SIAGA 2018, Thm. B)}\}$ and against the full **BSS (2018) Theorem D + $\mathcal{A}_3$ log-concave asymptotic envelope**.

## Finite-Dimensional Results & Exact Crossover Windows

Adding all finite cyclic-polytope bounds from Bihan–Santos–Spaenlehauer (SIAGA 2018, `arXiv:1804.05683`, Theorem B / Corollary 5.9 & Remark 5.10) as bricks in the dynamic program changes **0 cells** of $C_{\mathrm{DP}}(n, k)$ across $1 \le n, k \le 15$:

| $(n, k)$ | Monomials | **This Work (Pure Lean 4)** | Four-Source DP $C_{\mathrm{DP}}(n, k)$ | BSS (2018) Thm. B | Exact Status vs. $C_{\mathrm{DP}}$ | Lean 4 Theorem |
|---|---:|---:|---:|---:|---|---|
| $B(3, 2)$ | 6 | **9** | 7 | 6 | **Surpasses $C_{\mathrm{DP}}$ (+2)** | `bound_B32_ge_9` |
| **$B(3, 3)$** | **7** | **15** | $14 = 7 \cdot 2$ | 8 | **Surpasses $C_{\mathrm{DP}}$ (+1)** | `bound_B33_ge_15` |
| $B(3, 4)$ | 8 | **24** | $21 = 7 \cdot 3$ | 16 | **Surpasses $C_{\mathrm{DP}}$ (+3)** | `bound_B34_ge_24` |
| $B(3, 5)$ | 9 | **33** | $28 = 7 \cdot 4$ | 18 | **Surpasses $C_{\mathrm{DP}}$ (+5)** | `bound_B35_ge_33` |
| $B(3, 6)$ | 10 | **45** | $35 = 7 \cdot 5$ | 30 | **Surpasses $C_{\mathrm{DP}}$ (+10)** | `bound_B36_ge_45` |
| $B(3, 7)$ | 11 | **57** | $42 = 7 \cdot 6$ | 32 | **Surpasses $C_{\mathrm{DP}}$ (+15)** | `bound_B37_ge_57` |
| $B(3, k)$ ($\forall k \ge 2$) | $k + 4$ | **$3(\lfloor k/2\rfloor+1)(\lceil k/2\rceil+1)-3$** | $C_{\mathrm{DP}}(3, k)$ | — | **Wins on $k \in \{2,\dots,14\}$** ($189 > 180$); beaten at $k=15$ by Descartes $6^3 = 216 > 213$ | `bound_B3k_quadratic` |
| $B(n, 2)$ ($\forall n \ge 2$) | $n + 3$ | **$3n$** | $C_{\mathrm{DP}}(n, 2)$ | — | **Wins on $n \in \{3,\dots,7\}$** ($21 > 20$); El Hilany leads at $n=2$ (`7>6`), BRS overtakes at $n=8$ (`25>24`) | `bound_Bn2_ge_3n` |
| $B(n, 3)$ ($\forall n \ge 3$) | $n + 4$ | **$9n - 12$** | $C_{\mathrm{DP}}(n, 3)$ | — | **Wins on $n \in \{3,\dots,9\}$** ($69 > 64$); BRS overtakes at $n=10$ ($4\cdot 4\cdot 5 = 80 > 78$) | `bound_Bn3_ge_9n_sub_12` |
| **$B(5, 4)$** | **10** | **63** | $49 = 7^2$ | 30 | **Surpasses $C_{\mathrm{DP}}$ (+14)** | `bound_B54_ge_63` |
| **$B(5, 5)$** | **11** | **102** | $98 = 7^2 \cdot 2$ | 38 | **Surpasses $C_{\mathrm{DP}}$ (+4)** | `bound_B55_ge_102` |
| **$B(5, 6)$** | **12** | **165** | $147 = 7^2 \cdot 3$ | 76 | **Surpasses $C_{\mathrm{DP}}$ (+18)** | `bound_B56_ge_165` |
| **$B(7, 7)$** | **15** | **699** | $686 = 7^3 \cdot 2$ | 192 | **Surpasses $C_{\mathrm{DP}}$ (+13)** | `bound_B77_ge_699` |
| $B(n, n)$ ($\forall n \ge 2$) | $2n + 1$ | **$3 F_{2n-1}$** ($\sim 0.829 \cdot 2.618^n$) | $7^{\lfloor n/2\rfloor}\cdot 2^{n \bmod 2}$ | OEIS A110110 | Surpasses $C_{\mathrm{DP}}$ at $n \in \{3, 5, 7\}$; products of El Hilany's `7` lead on even $n$ and standalone $n \ge 9$ | `fibonacci_diagonal_bound` |
| $B(n, 1)$ ($\forall n \ge 1$) | $n + 2$ | **$n + 1$** | $n + 1$ | — | Matches Bihan (2007) sharp bound | `bihan_circuit_bound` |

- **Conditional All-Odd-Dimension Bound (`conditional_odd_diagonal_15_mul_7_pow`)**: Combining our unconditional `B(3, 3) ≥ 15` with El Hilany's tropical `HasLaurentSystem 2 2 7` yields $B(2m + 3, 2m + 3) \ge 15 \cdot 7^m > 14 \cdot 7^m$ for **every** odd dimension $n = 2m + 3 \ge 3$ ($+7.14\%$ over products of $B(2,2)\ge 7$ and $B(1,1)=2$).

## Eleven Off-Diagonal Exponential Rays vs. 3-Brick LP & BSS (2018) Log-Concave Envelope

Unlike the diagonal powers $B(3r,3r) \ge 15^r$, $B(5r,5r) \ge 102^r$, and $B(7r,7r) \ge 699^r$ — which hold for all $r \ge 1$ in Lean 4 but surpass products built from El Hilany's $B(2,2)\ge 7$ **only at $r = 1$** (at $r = 2$: $225 < 343 = 7^3$, $10\,404 < 16\,807 = 7^5$, $488\,601 < 823\,543 = 7^7$) — all **11 off-diagonal exponential families** below strictly exceed **both** the dual-certified 3-brick LP optimum $M^*(n,k)^r$ over $\mathcal{A}_3$ **and** the full **Bihan–Santos–Spaenlehauer (SIAGA 2018, Theorem D) + $\mathcal{A}_3$ log-concave envelope** $H_{\mathrm{BSS+cls}}(n,k)^r$ for **every integer $r \ge 1$**:

| Ray $(nr, kr)$ | $\alpha = \frac{n}{n+k}$ | **Lean 4 Base $b$** | $\xi_{\mathrm{ours}} = b^{1/(n+k)}$ | 3-Brick LP $M^*(n,k)$ | BSS (2018)+cls Hull $H_{\mathrm{BSS+cls}}(n,k)$ | Margin vs. BSS+cls | Lean 4 Theorem |
|---|---:|---:|---:|---:|---:|---:|---|
| $B(3r, 2r)$ | $0.6000$ | **$9^r$** | $1.55185$ | $(8.6544)^r$ | $(8.8150)^r$ | **+2.10%** | `exponential_B3r_2r_ge_9_pow` |
| $B(4r, 2r)$ | $0.6667$ | **$12^r$** | $1.51309$ | $(10.6999)^r$ | $(11.1005)^r$ | **+8.10%** | `exponential_B4r_2r_ge_12_pow` |
| $B(5r, 2r)$ | $0.7143$ | **$15^r$** | $1.47236$ | $(13.2288)^r$ | $(13.7702)^r$ | **+8.93%** | `exponential_B5r_2r_ge_15_pow` |
| $B(4r, 3r)$ | $0.5714$ | **$24^r$** | $1.57461$ | $(22.8975)^r$ | $(23.3222)^r$ | **+2.91%** | `exponential_B4r_3r_ge_24_pow` |
| $B(5r, 3r)$ | $0.6250$ | **$33^r$** | $1.54815$ | $(28.3092)^r$ | $(29.3692)^r$ | **+12.36%** | `exponential_B5r_3r_ge_33_pow` |
| $B(3r, 4r)$ | $0.4286$ | **$24^r$** | $1.57461$ | $(22.8975)^r$ | $(23.3222)^r$ | **+2.91%** | `exponential_B3r_4r_ge_24_pow` |
| $B(3r, 5r)$ | $0.3750$ | **$33^r$** | $1.54815$ | $(28.3092)^r$ | $(29.3692)^r$ | **+12.36%** | `exponential_B3r_5r_ge_33_pow` |
| $B(3r, 6r)$ | $0.3333$ | **$45^r$** | $1.52648$ | $35^r$ | $(36.9840)^r$ | **+21.67%** | `exponential_B3r_6r_ge_45_pow` |
| $B(3r, 7r)$ | $0.3000$ | **$57^r$** | $1.49826$ | $(43.2721)^r$ | $(46.1890)^r$ | **+23.41%** | `exponential_B3r_7r_ge_57_pow` |
| $B(5r, 4r)$ | $0.5556$ | **$63^r$** | $1.58463$ | $(60.5810)^r$ | $(61.7047)^r$ | **+2.10%** | `exponential_B5r_4r_ge_63_pow` |
| $B(5r, 6r)$ | $0.4545$ | **$165^r$** | $1.59070$ | $(160.2822)^r$ | $(163.2554)^r$ | **+1.07%** | `exponential_B5r_6r_ge_165_pow` |

Taking the log-concave envelope of our Lean 4 bounds strictly improves the full BSS (2018) + El Hilany + BRS/Descartes asymptotic envelope across $\alpha = d/(d+k) \in (1/7, 1/2) \cup (1/2, 5/6) \approx (0.1429, 0.5) \cup (0.5, 0.8333)$ when combined with $B(2,2)\ge 7$, and across $(0.1429, 0.4563) \cup (0.5507, 0.8333)$ purely in Lean 4 without invoking $B(2,2)\ge 7$.

## Transparent Scope, Conditioning & Literature Caveats

- **Where El Hilany (2017) & Classical Products Retain the Lead:**
  - Base $(2,2)$ and even diagonal dimensions: $B(2, 2) \ge 6 < 7$, $B(4, 4) \ge 39 < 49$, $B(6, 6) \ge 267 < 343$.
  - Standalone odd diagonal dimensions $n \ge 9$: $3 F_{17} = 4\,791 < 4\,802 = 7^4 \cdot 2$ (combining with $B(2,2)\ge 7$ via `conditional_odd_diagonal_15_mul_7_pow` gives $15 \cdot 7^3 = 5\,145 > 4\,802$).
  - Diagonal powers for $r \ge 2$: $15^r, 102^r, 699^r$ are overtaken at $r=2$ by $7^3, 7^5, 7^7$.
  - Asymptotic diagonal base at $\alpha = 1/2$: $\varphi^2 = (3+\sqrt{5})/2 \approx 2.618034 < \sqrt{7} \approx 2.645751$.
  - Outside the finite crossover windows: $B(3,k)$ at $k \ge 15$ (Descartes $216 > 213$), $B(n,2)$ at $n \ge 8$ (BRS $25 > 24$), $B(n,3)$ at $n \ge 10$ (BRS $80 > 78$).
- **Published SOTA vs. Author's Prior Unpublished Preprints:** Earlier bounds $B(3,2)\ge 8$, $B(4,2)\ge 11$, $B(5,2)\ge 14$, and $B(4,3)\ge 16$ in companion repositories were the author's own unpublished preprints, kept strictly distinct from the published baseline $C_{\mathrm{DP}}(n,k)$.
- **Post-2018 Literature Caveat:** Our literature search over 2019–2026 did not locate any published construction improving on the BSS (2018) log-concave envelope or $B(3,3)\ge 14$; nevertheless, our automated benchmark formally covers strictly the four published families `{Bihan/BRS, Descartes, El Hilany 2017, BSS 2018 (Theorems B & D)}` and does not claim an exhaustive proof over all unpublished or specialized constructions post-2018.
- **Perturbative Conditioning:** Explicit 260-digit integer-exponent realizations exhibit typical multiscale perturbative parameters (exponents up to $1.6\times 10^9$, coefficients down to $\sim 10^{-44302}$, minimum log-root separation $5.77\times 10^{-5}$, and row-normalized Jacobian determinants down to $1.95\times 10^{-19}$), certified to relative residuals $\le 1.01\times 10^{-185}$.

## Quick Verification

```bash
# 1. Build pure Lean 4 library & run full axiom audit (37 declarations)
cd lean
lake build MonomialSwitching
lake env lean MonomialSwitching/Audit.lean

# 2. Run independent 260-digit mpmath verifier + 4-source DP (incl. BSS 2018) & dual-LP / BSS Thm. D hull audit
cd ..
python3 scripts/verify_switching_records.py
```
