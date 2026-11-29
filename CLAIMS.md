# Verification Ledger (`CLAIMS.md`)

Every mathematical claim in this repository is tagged with its exact verification level:
- **[L]** — Machine-checked in **pure Lean 4.36.0** (`lean/MonomialSwitching/`), audited by `Audit.lean` (37 declarations) to depend strictly on `[propext, Classical.choice, Quot.sound]`, with zero `sorry`, zero `admit`, and zero `native_decide`. Lean proves the mathematical predicate `AttainsFewnomialBound n k R` or `SwitchableSystem n k R_on R_off`, **not** literature-dominance claims.
- **[C]** — Independently certified computationally by `scripts/verify_switching_records.py`: (a) 260-digit `mpmath` certification of explicit integer-exponent systems (relative residual `< 1e-185`, row-normalized Jacobian `|det J_norm| > 1e-19`, pairwise log-separation `> 5e-5`), and (b) exact DP crossover checks + dual-certified LP ray proofs over $\mathcal{A}_{\mathrm{cls}} = \{\text{El Hilany } B(2,2)\ge 7,\ \text{BRS } B(d,1)\ge d+1,\ \text{Descartes } B(1,d)\ge d+1\}$.
- **[P]** — External literature benchmark comparison or methodological remark (outside Lean).

## Core Operator & Base Systems

| Claim | Tag | Artifact / Theorem |
|---|---|---|
| Universal $d$-fold monomial-switching lift: `(n, k, R_on, R_off) ↦ (n+1, k+d-1, d*R_on + R_off, (d-1)*R_on + R_off)` for all $d \ge 1$ | **[L]** | `MonomialSwitching.SwitchableSystem.lift` (`SwitchLift.lean`) |
| Exact telescoping OFF identity `P_d^off = -(r_{d-1}^M) * P_{d-1}` preserving nondegenerate roots | **[L]** | `isNondegenPosLaurentRoot_erase_liftedSys` (`SwitchLift.lean`) |
| Quantitative Newton–Banach root persistence in `Fin m → ℝ` for arbitrary `m : ℕ` | **[L]** | `exists_root_of_banach`, `exists_roots_near_of_c1_limit` (`RootPersistence.lean`) |
| Switchable 1D base `SwitchableSystem 1 1 2 1` (`x^2 - 3x + 2 = 0`) | **[L]** | `switchable_1_1` (`PrimalSystem.lean`) |
| Switchable bivariate linear base `SwitchableSystem 2 k (3k) (if k=1 then 1 else 3(k-1))` for all $k \ge 1$ | **[L] [C]** | `BivariateBase.bivariate_codim_switchable` (`BivariateBase.lean`) + `verify_switching_records.py` ($k=2$) |

## Formalized Lower Bounds (`[L]`) & Exact Classical Comparison (`[C] / [P]`)

| Bound (proved in Lean 4) | Tag | Lean 4 Declaration | 260-Digit / DP / LP Check | Exact Comparison vs. Classical Products $C_{\mathrm{DP}}$ (`[P]`) |
|---|---|---|---|---|
| $B(n, 1) \ge n + 1$ ($\forall n \ge 1$) | **[L]** | `bihan_circuit_bound` | Exact formula | Matches Bihan (2007) sharp value |
| $B(3, 2) \ge 9$ | **[L] [C]** | `bound_B32_ge_9` | 9/9 roots, rel. res $\le 1.74\times 10^{-190}$ | Beats $C_{\mathrm{DP}}(3,2) = 7$ (+2); also beats author's unpublished preprint `8` |
| **$B(3, 3) \ge 15$** | **[L] [C]** | `bound_B33_ge_15` | 15/15 ON + 9/9 OFF, rel. res $\le 1.74\times 10^{-190}$ | **Beats $C_{\mathrm{DP}}(3,3) = 14$** (El Hilany $7\cdot 2$) |
| $B(3, 4)\ge 24$, $B(3, 5)\ge 33$, $B(3, 6)\ge 45$, $B(3, 7)\ge 57$ | **[L] [C]** | `bound_B34_ge_24` .. `bound_B37_ge_57` | $d=3$ multi-branch (21/21 roots) + exact DP | Beats $C_{\mathrm{DP}} = 21, 28, 35, 42$ |
| $B(3, k) \ge 3(\lfloor k/2\rfloor+1)(\lceil k/2\rceil+1)-3$ ($\forall k \ge 2$) | **[L] [C]** | `bound_B3k_quadratic` | Exact DP verified $k = 2 \dots 15$ | **Wins on $k \in \{2,\dots,14\}$** ($189>180$); **beaten at $k=15$** by Descartes $6^3=216 > 213$ |
| $B(n, 2) \ge 3n$ ($\forall n \ge 2$); $B(4,2)\ge 12$, $B(5,2)\ge 15$ | **[L] [C]** | `bound_Bn2_ge_3n`, `bound_B42_ge_12`, `bound_B52_ge_15` | $B(4,2)$: 12/12 roots ($\le 5.76\times 10^{-204}$) + exact DP | **Wins on $n \in \{3,\dots,7\}$** ($21>20$); El Hilany leads at $n=2$ ($7>6$); **beaten at $n=8$** by BRS $5^2=25 > 24$ (author's unpublished preprints had `11, 14`) |
| $B(n, 3) \ge 9n - 12$ ($\forall n \ge 3$); $B(4,3)\ge 24$, $B(5,3)\ge 33$ | **[L] [C]** | `bound_Bn3_ge_9n_sub_12`, `bound_B43_ge_24`, `bound_B53_ge_33` | $B(4,3)$: 24/24 roots ($\le 1.01\times 10^{-185}$) + exact DP | **Wins on $n \in \{3,\dots,9\}$** ($69>64$); **beaten at $n=10$** by BRS $4\cdot 4\cdot 5=80 > 78$ (author's unpublished preprint had `16`) |
| **$B(5, 4) \ge 63$** | **[L] [C]** | `bound_B54_ge_63` | Exact DP check | **Beats $C_{\mathrm{DP}}(5,4) = 49$** (+14) |
| **$B(5, 5) \ge 102$** | **[L] [C]** | `bound_B55_ge_102` | Exact Fibonacci + DP | **Beats $C_{\mathrm{DP}}(5,5) = 98$** (El Hilany $7^2\cdot 2$) |
| **$B(5, 6) \ge 165$** | **[L] [C]** | `bound_B56_ge_165` | Exact switching chain + DP | **Beats $C_{\mathrm{DP}}(5,6) = 147$** (El Hilany $7^2\cdot 3$) |
| **$B(7, 7) \ge 699$** | **[L] [C]** | `bound_B77_ge_699` | Exact Fibonacci + DP | **Beats $C_{\mathrm{DP}}(7,7) = 686$** (El Hilany $7^3\cdot 2$) |
| $B(n, n) \ge 3 F_{2n-1}$ ($\forall n \ge 2$) | **[L] [C]** | `fibonacci_diagonal_bound` | Verified $n = 2 \dots 9$ | Tropical-free base $\varphi^2 \approx 2.6180$; beats El Hilany at $n \in \{3, 5, 7\}$ |
| Diagonal powers $B(3r,3r)\ge 15^r$, $B(5r,5r)\ge 102^r$, $B(7r,7r)\ge 699^r$ ($\forall r \ge 1$) | **[L] [C]** | `exponential_B3r_3r_ge_15_pow` etc. | Exact check at $r=1, 2$ | Valid $\forall r\ge 1$, **beats El Hilany only at $r=1$**; beaten at $r\ge 2$ by $7^{\lfloor rn/2\rfloor}$ ($225<343$, $10\,404<16\,807$, $488\,601<823\,543$) |
| **11 Off-diagonal exponential rays** $B(nr,kr)\ge b^r$ ($\forall r \ge 1$): $(3,2)\!\mapsto\!9$, $(4,2)\!\mapsto\!12$, $(5,2)\!\mapsto\!15$, $(4,3)\!\mapsto\!24$, $(5,3)\!\mapsto\!33$, $(3,4)\!\mapsto\!24$, $(3,5)\!\mapsto\!33$, $(3,6)\!\mapsto\!45$, $(3,7)\!\mapsto\!57$, $(5,4)\!\mapsto\!63$, $(5,6)\!\mapsto\!165$ | **[L] [C]** | `exponential_B3r_2r_ge_9_pow` .. `exponential_B5r_6r_ge_165_pow` | Dual-certified LP for all $d \ge 1$ | **Strictly beats exact classical LP optimum $M^*(n,k)^r$ for ALL $r \ge 1$** (per-$r$ gain $1.0294\times$ to $1.3172\times$) |
| Conditional: `HasLaurentSystem 2 2 7 → ∀ m, B(2m+3, 2m+3) ≥ 15·7^m` | **[L] [C]** | `conditional_odd_diagonal_15_mul_7_pow` | Verified $m = 0 \dots 9$ | **Beats El Hilany `14·7^m` for ALL odd $n \ge 3$** |

## Honest Boundaries & Caveats (`[P]`)

| Regime / Remark | Exact Detail |
|---|---|
| Even diagonal $B(2,2), B(4,4), B(6,6)$ | El Hilany achieves $7, 49, 343$ vs. our standalone pure-Lean $6, 39, 267$. |
| Standalone odd diagonal $n \ge 9$ | El Hilany achieves $7^4\cdot 2 = 4\,802$ at $n=9$ vs. our standalone $3 F_{17} = 4\,791$ (conditional Cor. gives $15\cdot 7^3 = 5\,145$). |
| Asymptotic diagonal base | El Hilany achieves $\sqrt{7} \approx 2.645751$ vs. our tropical-free Fibonacci base $\varphi^2 \approx 2.618034$. |
| Perturbative conditioning of explicit realizations | Exponents up to $1.6\times 10^9$, coefficients down to $\sim 10^{-44302}$, min log-separation $5.77\times 10^{-5}$, min normalized Jacobian det $1.95\times 10^{-19}$ (valid mathematically, certified to $>185$ digits). |
| Literature scope | Automated DP/LP benchmark covers $\mathcal{A}_{\mathrm{cls}}$ (Bihan/BRS, Descartes, El Hilany); does not exhaustively rule out specialized polyhedral constructions (e.g., Bihan–Santos–Spaenlehauer SIAGA 2018) at isolated $(n,k)$. |
