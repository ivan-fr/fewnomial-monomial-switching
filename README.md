# Universal $d$-Fold Monomial Switching for Fewnomial Lower Bounds

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24655312.svg)](https://doi.org/10.5281/zenodo.24655312)

**100% Pure Lean 4.36.0 Formalization** (37 audited declarations, zero `sorry`, zero `admit`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`, zero tropical geometry) + **260-digit `mpmath` Independent Verification** + **Exact DP & Dual-Certified LP Crossover Audit** + **AMS LaTeX Paper**.

## Overview & Core Operator

We introduce and completely formalize a closed dimension-raising algebraic-analytic operator — **Universal $d$-Fold Monomial Switching** (`MonomialSwitching.SwitchableSystem.lift`) — mapping any switchable $n$-variable Laurent system of codimension $k$ with $(R_{\mathrm{on}}, R_{\mathrm{off}})$ nondegenerate positive roots to an $(n+1)$-variable system of codimension $k + d - 1$:

$$(n,\; k,\; R_{\mathrm{on}},\; R_{\mathrm{off}}) \;\longmapsto\; \bigl(n+1,\; k+d-1,\; d R_{\mathrm{on}} + R_{\mathrm{off}},\; (d-1) R_{\mathrm{on}} + R_{\mathrm{off}}\bigr) \qquad (\forall d \ge 1).$$

Iterating this single theorem on the constructive bivariate base $B(2, k) \ge 3k$ ($R_{\mathrm{off}} = 3k - 3$ for $k \ge 2$) yields unconditional pure-Lean 4 lower bounds (`AttainsFewnomialBound n k R`) for genuine polynomial systems.

> **Verification boundary:** Lean 4 proves the mathematical lower-bound predicate `AttainsFewnomialBound n k R` (`[L]`). All comparisons against published literature benchmarks below (`[P]`) are external claims checked by exact dynamic programming and dual-certified linear programming in [`scripts/verify_switching_records.py`](scripts/verify_switching_records.py) against all monomial-sharing products of $\mathcal{A}_{\mathrm{cls}} = \{\text{El Hilany } B(2,2)\ge 7,\ \text{Bihan/BRS } B(d,1)\ge d+1,\ \text{Descartes } B(1,d)\ge d+1\}$.

## Finite-Dimensional Results & Exact Crossover Windows

| $(n, k)$ | Monomials | **This Work (Pure Lean 4)** | Classical DP $C_{\mathrm{DP}}(n, k)$ | Exact Status vs. Classical Products | Lean 4 Theorem |
|---|---:|---:|---:|---|---|
| $B(3, 2)$ | 6 | **9** | 7 | **Beats $C_{\mathrm{DP}}$ (+2)** | `bound_B32_ge_9` |
| **$B(3, 3)$** | **7** | **15** | $14 = 7 \cdot 2$ | **Beats $C_{\mathrm{DP}}$ (+1)** | `bound_B33_ge_15` |
| $B(3, 4)$ | 8 | **24** | $21 = 7 \cdot 3$ | **Beats $C_{\mathrm{DP}}$ (+3)** | `bound_B34_ge_24` |
| $B(3, 5)$ | 9 | **33** | $28 = 7 \cdot 4$ | **Beats $C_{\mathrm{DP}}$ (+5)** | `bound_B35_ge_33` |
| $B(3, 6)$ | 10 | **45** | $35 = 7 \cdot 5$ | **Beats $C_{\mathrm{DP}}$ (+10)** | `bound_B36_ge_45` |
| $B(3, 7)$ | 11 | **57** | $42 = 7 \cdot 6$ | **Beats $C_{\mathrm{DP}}$ (+15)** | `bound_B37_ge_57` |
| $B(3, k)$ ($\forall k \ge 2$) | $k + 4$ | **$3(\lfloor k/2\rfloor+1)(\lceil k/2\rceil+1)-3$** | $C_{\mathrm{DP}}(3, k)$ | **Beats $C_{\mathrm{DP}}$ on $k \in \{2,\dots,14\}$** ($k=14$: `189 > 180`); beaten at $k=15$ by Descartes $6^3 = 216 > 213$ | `bound_B3k_quadratic` |
| $B(n, 2)$ ($\forall n \ge 2$) | $n + 3$ | **$3n$** | $C_{\mathrm{DP}}(n, 2)$ | **Beats $C_{\mathrm{DP}}$ on $n \in \{3,\dots,7\}$** (`9>7, 12>9, 15>12, 18>16, 21>20`); El Hilany leads at $n=2$ (`7>6`), BRS overtakes at $n=8$ (`25>24`) | `bound_Bn2_ge_3n` |
| $B(n, 3)$ ($\forall n \ge 3$) | $n + 4$ | **$9n - 12$** | $C_{\mathrm{DP}}(n, 3)$ | **Beats $C_{\mathrm{DP}}$ on $n \in \{3,\dots,9\}$** (`15>14, 24>21, ..., 69>64`); BRS overtakes at $n=10$ ($4\cdot 4\cdot 5 = 80 > 78$) | `bound_Bn3_ge_9n_sub_12` |
| **$B(5, 4)$** | **10** | **63** | $49 = 7^2$ | **Beats $C_{\mathrm{DP}}$ (+14)** | `bound_B54_ge_63` |
| **$B(5, 5)$** | **11** | **102** | $98 = 7^2 \cdot 2$ | **Beats $C_{\mathrm{DP}}$ (+4)** | `bound_B55_ge_102` |
| **$B(5, 6)$** | **12** | **165** | $147 = 7^2 \cdot 3$ | **Beats $C_{\mathrm{DP}}$ (+18)** | `bound_B56_ge_165` |
| **$B(7, 7)$** | **15** | **699** | $686 = 7^3 \cdot 2$ | **Beats $C_{\mathrm{DP}}$ (+13)** | `bound_B77_ge_699` |
| $B(n, n)$ ($\forall n \ge 2$) | $2n + 1$ | **$3 F_{2n-1}$** ($\sim 0.829 \cdot 2.618^n$) | $7^{\lfloor n/2\rfloor}\cdot 2^{n \bmod 2}$ | Beats El Hilany at $n \in \{3, 5, 7\}$; El Hilany leads on even $n$ and standalone $n \ge 9$ | `fibonacci_diagonal_bound` |
| $B(n, 1)$ ($\forall n \ge 1$) | $n + 2$ | **$n + 1$** | $n + 1$ | Recovers Bihan (2007) sharp bound | `bihan_circuit_bound` |

- **Conditional All-Odd-Dimension Bound (`conditional_odd_diagonal_15_mul_7_pow`)**: Combining our unconditional `B(3, 3) ≥ 15` with El Hilany's tropical `HasLaurentSystem 2 2 7` yields $B(2m + 3, 2m + 3) \ge 15 \cdot 7^m > 14 \cdot 7^m$ for **every** odd dimension $n = 2m + 3 \ge 3$ ($+7.14\%$ for all odd $n \ge 3$).

## Eleven Off-Diagonal Exponential Rays Beating All Classical Products for ALL $r \ge 1$

Unlike the diagonal powers $B(3r,3r) \ge 15^r$, $B(5r,5r) \ge 102^r$, and $B(7r,7r) \ge 699^r$ — which hold for all $r \ge 1$ in Lean 4 but beat El Hilany's $7^{\lfloor rn/2\rfloor}\cdot 2^{rn\bmod 2}$ **only at $r = 1$** (at $r = 2$: $225 < 343 = 7^3$, $10\,404 < 16\,807 = 7^5$, $488\,601 < 823\,543 = 7^7$) — the following **11 off-diagonal exponential families** strictly surpass the **exact dual-certified LP asymptotic optimum** $M^*(n,k)^r$ over ALL combinations of $\{\text{El Hilany } B(2,2)\ge 7,\ \text{BRS } B(d,1)\ge d+1,\ \text{Descartes } B(1,d)\ge d+1\}$ for **every integer $r \ge 1$**:

| Ray $(nr, kr)$ | **Lean 4 Base $b$** | Classical LP Opt $M^*(n, k)$ | Per-$r$ Gain | Lean 4 Theorem |
|---|---:|---:|---:|---|
| $B(3r, 2r)$ | **$9^r$** | $(8.6544)^r$ | $1.0399\times$ | `exponential_B3r_2r_ge_9_pow` |
| $B(4r, 2r)$ | **$12^r$** | $(10.6999)^r$ | $1.1215\times$ | `exponential_B4r_2r_ge_12_pow` |
| $B(5r, 2r)$ | **$15^r$** | $(13.2288)^r$ | $1.1339\times$ | `exponential_B5r_2r_ge_15_pow` |
| $B(4r, 3r)$ | **$24^r$** | $(22.8975)^r$ | $1.0482\times$ | `exponential_B4r_3r_ge_24_pow` |
| $B(5r, 3r)$ | **$33^r$** | $(28.3092)^r$ | $1.1657\times$ | `exponential_B5r_3r_ge_33_pow` |
| $B(3r, 4r)$ | **$24^r$** | $(22.8975)^r$ | $1.0482\times$ | `exponential_B3r_4r_ge_24_pow` |
| $B(3r, 5r)$ | **$33^r$** | $(28.3092)^r$ | $1.1657\times$ | `exponential_B3r_5r_ge_33_pow` |
| $B(3r, 6r)$ | **$45^r$** | $35^r$ | $1.2857\times$ | `exponential_B3r_6r_ge_45_pow` |
| $B(3r, 7r)$ | **$57^r$** | $(43.2721)^r$ | $1.3172\times$ | `exponential_B3r_7r_ge_57_pow` |
| $B(5r, 4r)$ | **$63^r$** | $(60.5810)^r$ | $1.0399\times$ | `exponential_B5r_4r_ge_63_pow` |
| $B(5r, 6r)$ | **$165^r$** | $(160.2822)^r$ | $1.0294\times$ | `exponential_B5r_6r_ge_165_pow` |

## Transparent Scope, Conditioning & Literature Caveats

- **Where El Hilany (2017) & Classical Products Retain the Lead:**
  - Even diagonal dimensions: $B(2, 2) \ge 6 < 7$, $B(4, 4) \ge 39 < 49$, $B(6, 6) \ge 267 < 343$.
  - Standalone odd diagonal dimensions $n \ge 9$: $3 F_{17} = 4\,791 < 4\,802 = 7^4 \cdot 2$ (combining with $B(2,2)\ge 7$ via `conditional_odd_diagonal_15_mul_7_pow` gives $15 \cdot 7^3 = 5\,145 > 4\,802$).
  - Diagonal powers for $r \ge 2$: $15^r, 102^r, 699^r$ are overtaken at $r=2$ by $7^3, 7^5, 7^7$.
  - Asymptotic diagonal base: $\varphi^2 = (3+\sqrt{5})/2 \approx 2.618034 < \sqrt{7} \approx 2.645751$.
  - High codimension / dimension outside the finite windows above: $B(3,k)$ at $k \ge 15$ (Descartes $216 > 213$), $B(n,2)$ at $n \ge 8$ (BRS $25 > 24$), $B(n,3)$ at $n \ge 10$ (BRS $80 > 78$).
- **Published SOTA vs. Author's Prior Unpublished Preprints:** Earlier bounds $B(3,2)\ge 8$, $B(4,2)\ge 11$, $B(5,2)\ge 14$, and $B(4,3)\ge 16$ from companion repositories were the author's own unpublished preprints, kept strictly distinct from the published classical baseline $C_{\mathrm{DP}}(n,k)$.
- **Literature Caveat:** $C_{\mathrm{DP}}(n,k)$ and $M^*(n,k)$ exhaust all monomial-sharing products of Bihan/BRS circuits, univariate Descartes polynomials, and El Hilany's $B(2,2)\ge 7$, but do not constitute an exhaustive proof that no specialized polyhedral or tropical construction (e.g., Bihan–Spaenlehauer `arXiv:1510.05622`, Bihan–Santos–Spaenlehauer SIAGA 2018) achieves a stronger bound at some specific $(n,k)$.
- **Perturbative Conditioning:** Explicit 260-digit integer-exponent realizations exhibit typical multiscale perturbative parameters (exponents up to $1.6\times 10^9$, coefficients down to $\sim 10^{-44302}$, minimum log-root separation $5.77\times 10^{-5}$, and row-normalized Jacobian determinants down to $1.95\times 10^{-19}$), certified to relative residuals $\le 1.01\times 10^{-185}$.

## Repository Structure

```text
fewnomial-monomial-switching/
├── lean/
│   ├── MonomialSwitching.lean              # Root module
│   └── MonomialSwitching/
│       ├── PrimalSystem.lean               # SparseSystem, Laurent clearing, products, SwitchableSystem, 1D base
│       ├── RootPersistence.lean            # General Fin m -> R Newton-Banach contraction & log-Laurent fderiv
│       ├── SwitchLift.lean                 # Exact telescoping & Universal d-Fold Monomial-Switching Lift
│       ├── BivariateBase.lean              # Switchable bivariate linear base B(2, k) >= 3k (forall k >= 1)
│       ├── Records.lean                    # All 35 lower-bound theorems (finite, Fibonacci, 11 off-diagonal LP rays)
│       └── Audit.lean                      # #print axioms audit on all 37 exported declarations
├── scripts/
│   └── verify_switching_records.py         # 260-digit mpmath certification + exact DP crossover & dual-LP verifier
├── paper/
│   ├── Monomial_Switching_Fewnomials.tex   # AMS LaTeX paper
│   └── Monomial_Switching_Fewnomials.pdf   # Compiled PDF
├── CLAIMS.md                               # Detailed claim-by-claim verification ledger ([L]/[C]/[P])
└── .github/workflows/ci.yml                # Automated Lean 4.36.0 + 37-theorem axiom audit + 260-digit mpmath CI
```

## Quick Verification

```bash
# 1. Build pure Lean 4 library & run full axiom audit (37 declarations)
cd lean
lake build MonomialSwitching
lake env lean MonomialSwitching/Audit.lean

# 2. Run independent 260-digit mpmath verifier + exact DP & dual-certified LP audit
cd ..
python3 scripts/verify_switching_records.py
```
