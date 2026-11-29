# Universal $d$-Fold Monomial Switching for Fewnomial Lower Bounds

**100% Pure Lean 4.36.0 Formalization** (zero `sorry`, zero `admit`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`, zero tropical geometry) + **260-digit `mpmath` Independent Verification** + **AMS LaTeX Paper**.

## Headline Results

We introduce and completely formalize a closed dimension-raising algebraic-analytic operator — **Universal $d$-Fold Monomial Switching** (`MonomialSwitching.SwitchableSystem.lift`) — mapping any switchable $n$-variable Laurent system of codimension $k$ with $(R_{\mathrm{on}}, R_{\mathrm{off}})$ nondegenerate positive roots to an $(n+1)$-variable system of codimension $k + d - 1$:

$$(n,\; k,\; R_{\mathrm{on}},\; R_{\mathrm{off}}) \;\longmapsto\; \bigl(n+1,\; k+d-1,\; d R_{\mathrm{on}} + R_{\mathrm{off}},\; (d-1) R_{\mathrm{on}} + R_{\mathrm{off}}\bigr) \qquad (\forall d \ge 1).$$

Iterating this single theorem on the constructive bivariate base $B(2, k) \ge 3k$ ($R_{\mathrm{off}} = 3k - 3$ for $k \ge 2$) produces unconditional pure-Lean 4 lower bounds for genuine polynomial systems (`AttainsFewnomialBound n k R`) that **strictly surpass El Hilany (2017)** (`arXiv:1703.02272`) in 3D, 5D, 7D, and all $B(3, k)$ ($k \ge 3$):

| $(n, k)$ | Monomials | **This Work (Pure Lean 4)** | El Hilany (2017) Products | Prior Best | Lean 4 Theorem |
|---|---:|---:|---:|---:|---|
| $B(3, 2)$ | 6 | **9** | 7 *(as $(2,2)$)* | 8 | `record_B32_ge_9` |
| **$B(3, 3)$** | **7** | **15** | $14 = 7 \cdot 2$ | 14 | `record_B33_ge_15` |
| $B(3, 4)$ | 8 | **24** | $21 = 7 \cdot 3$ | 21 | `record_B34_ge_24` |
| $B(3, 5)$ | 9 | **33** | $28 = 7 \cdot 4$ | 28 | `record_B35_ge_33` |
| $B(3, 6)$ | 10 | **45** | $35 = 7 \cdot 5$ | 35 | `record_B36_ge_45` |
| $B(3, 7)$ | 11 | **57** | $42 = 7 \cdot 6$ | 42 | `record_B37_ge_57` |
| $B(3, k)$ ($\forall k \ge 2$) | $k + 4$ | **$3(\lfloor k/2\rfloor+1)(\lceil k/2\rceil+1)-3$** | $7(k - 1)$ | — | `record_B3k_quadratic` |
| $B(4, 2)$ | 7 | **12** | — | 11 | `record_B42_ge_12` |
| $B(4, 3)$ | 8 | **24** | 21 | 21 | `record_B43_ge_24` |
| $B(5, 2)$ | 8 | **15** | — | 14 | `record_B52_ge_15` |
| **$B(5, 5)$** | **11** | **102** | $98 = 7^2 \cdot 2$ | 98 | `record_B55_ge_102` |
| **$B(5, 6)$** | **12** | **165** | $147 = 7^2 \cdot 3$ | 147 | `record_B56_ge_165` |
| **$B(7, 7)$** | **15** | **699** | $686 = 7^3 \cdot 2$ | 686 | `record_B77_ge_699` |
| $B(n, n)$ ($\forall n \ge 2$) | $2n + 1$ | **$3 F_{2n-1}$** ($\sim 0.829 \cdot 2.618^n$) | $7^{\lfloor n/2\rfloor}\cdot 2^{n \bmod 2}$ | — | `fibonacci_diagonal_bound` |
| $B(n, 1)$ ($\forall n \ge 1$) | $n + 2$ | **$n + 1$** *(Bihan sharp)* | — | $n+1$ | `bihan_circuit_bound` |
| $B(3r, 3r)$ ($\forall r \ge 1$) | $6r + 1$ | **$15^r$** | $14^r$ | $14^r$ | `exponential_B3r_3r_ge_15_pow` |
| $B(5r, 5r)$ ($\forall r \ge 1$) | $10r + 1$ | **$102^r$** | $98^r$ | $98^r$ | `exponential_B5r_5r_ge_102_pow` |
| $B(7r, 7r)$ ($\forall r \ge 1$) | $14r + 1$ | **$699^r$** | $686^r$ | $686^r$ | `exponential_B7r_7r_ge_699_pow` |

- **Conditional All-Odd-Dimension Dominance (`conditional_odd_diagonal_beats_el_hilany`)**: Combining our unconditional `B(3, 3) ≥ 15` with El Hilany's tropical `HasLaurentSystem 2 2 7` yields $B(2m + 3, 2m + 3) \ge 15 \cdot 7^m > 14 \cdot 7^m$ for **every** odd dimension $n \ge 3$ ($+7.14\%$ for all odd $n \ge 3$).

### Transparent Scope & Where El Hilany (2017) Retains the Lead
Without invoking $B(2, 2) \ge 7$, our standalone pure-Lean 4 construction does **not** surpass El Hilany on:
- Even diagonal dimensions: $B(2, 2) \ge 6 < 7$, $B(4, 4) \ge 39 < 49$, $B(6, 6) \ge 267 < 343$.
- Standalone odd diagonal dimensions $n \ge 9$: $3 F_{17} = 4\,791 < 4\,802 = 7^4 \cdot 2$ (whereas combining with El Hilany's $B(2,2) \ge 7$ gives $15 \cdot 7^3 = 5\,145 > 4\,802$).
- Asymptotic diagonal base: $\varphi^2 = (3+\sqrt{5})/2 \approx 2.618034 < \sqrt{7} \approx 2.645751$.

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
│       ├── Records.lean                    # All 27 headline theorems & exponential/Fibonacci/conditional families
│       └── Audit.lean                      # #print axioms audit on all 29 exported declarations
├── scripts/
│   └── verify_switching_records.py         # Independent 260-digit mpmath certification (2D, 3D, 4D systems)
├── paper/
│   ├── Monomial_Switching_Fewnomials.tex   # AMS LaTeX paper
│   └── Monomial_Switching_Fewnomials.pdf   # Compiled PDF
├── CLAIMS.md                               # Detailed claim-by-claim verification ledger ([L]/[C]/[P])
└── .github/workflows/ci.yml                # Automated Lean 4.36.0 + axiom audit + 260-digit mpmath CI
```

## Quick Verification

```bash
# 1. Build pure Lean 4 library & run full axiom audit (29 declarations)
cd lean
lake build MonomialSwitching
lake env lean MonomialSwitching/Audit.lean

# 2. Run independent 260-digit mpmath verifier
cd ..
python3 scripts/verify_switching_records.py
```
