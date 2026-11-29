# Verification Ledger (`CLAIMS.md`)

Every mathematical claim in this repository is tagged with its exact verification level:
- **[L]** — Machine-checked in **pure Lean 4.36.0** (`lean/MonomialSwitching/`), audited by `Audit.lean` (37 declarations) to depend strictly on `[propext, Classical.choice, Quot.sound]`, with zero `sorry`, zero `admit`, and zero `native_decide`. Lean proves `AttainsFewnomialBound n k R` or `SwitchableSystem n k R_on R_off`, **not** literature-comparison claims.
- **[C]** — Independently certified computationally by `scripts/verify_switching_records.py`: (a) 260-digit `mpmath` certification of explicit integer-exponent systems (relative residual `< 1e-185`, row-normalized Jacobian `|det J_norm| > 1e-19`, pairwise log-separation `> 5e-5`), (b) exact 4-source DP crossover checks including Bihan–Santos–Spaenlehauer (SIAGA 2018, `arXiv:1804.05683`, Theorem B), and (c) dual-certified 3-brick LP + full BSS (2018) Theorem D log-concave envelope verification.
- **[P]** — External literature benchmark comparison or methodological remark (outside Lean).

## Core Operator & Base Systems

| Claim | Tag | Artifact / Theorem |
|---|---|---|
| Universal $d$-fold monomial-switching lift: `(n, k, R_on, R_off) ↦ (n+1, k+d-1, d*R_on + R_off, (d-1)*R_on + R_off)` for all $d \ge 1$ | **[L]** | `MonomialSwitching.SwitchableSystem.lift` (`SwitchLift.lean`) |
| Exact telescoping OFF identity `P_d^off = -(r_{d-1}^M) * P_{d-1}` preserving nondegenerate roots | **[L]** | `isNondegenPosLaurentRoot_erase_liftedSys` (`SwitchLift.lean`) |
| Quantitative Newton–Banach root persistence in `Fin m → ℝ` for arbitrary `m : ℕ` | **[L]** | `exists_root_of_banach`, `exists_roots_near_of_c1_limit` (`RootPersistence.lean`) |
| Switchable 1D base `SwitchableSystem 1 1 2 1` (`x^2 - 3x + 2 = 0`) | **[L]** | `switchable_1_1` (`PrimalSystem.lean`) |
| Switchable bivariate linear base `SwitchableSystem 2 k (3k) (if k=1 then 1 else 3(k-1))` for all $k \ge 1$ | **[L] [C]** | `BivariateBase.bivariate_codim_switchable` (`BivariateBase.lean`) + `verify_switching_records.py` ($k=2$) |

## Formalized Lower Bounds (`[L]`) & Four-Source Published Benchmark Comparison (`[C] / [P]`)

| Bound (proved in Lean 4) | Tag | Lean 4 Declaration | 260-Digit / DP / Envelope Check | Exact Comparison vs. Four-Source Benchmark (`[P]`) |
|---|---|---|---|---|
| $B(n, 1) \ge n + 1$ ($\forall n \ge 1$) | **[L]** | `bihan_circuit_bound` | Exact formula | Matches Bihan (2007) sharp value |
| $B(3, 2) \ge 9$ | **[L] [C]** | `bound_B32_ge_9` | 9/9 roots, rel. res $\le 1.74\times 10^{-190}$ | Surpasses $C_{\mathrm{DP}}(3,2) = 7$ (BSS Thm. B: `6`); author's unpublished preprint had `8` |
| **$B(3, 3) \ge 15$** | **[L] [C]** | `bound_B33_ge_15` | 15/15 ON + 9/9 OFF, rel. res $\le 1.74\times 10^{-190}$ | **Surpasses $C_{\mathrm{DP}}(3,3) = 14$** (El Hilany product $7\cdot 2$; BSS Thm. B: `8`) |
| $B(3, 4)\ge 24$, $B(3, 5)\ge 33$, $B(3, 6)\ge 45$, $B(3, 7)\ge 57$ | **[L] [C]** | `bound_B34_ge_24` .. `bound_B37_ge_57` | $d=3$ multi-branch (21/21 roots) + 4-source DP | Surpasses $C_{\mathrm{DP}} = 21, 28, 35, 42$ (BSS Thm. B: `16, 18, 30, 32`) |
| $B(3, k) \ge 3(\lfloor k/2\rfloor+1)(\lceil k/2\rceil+1)-3$ ($\forall k \ge 2$) | **[L] [C]** | `bound_B3k_quadratic` | 4-source DP verified $k = 2 \dots 15$ | **Wins on $k \in \{2,\dots,14\}$** ($189>180$); **beaten at $k=15$** by Descartes $6^3=216 > 213$ |
| $B(n, 2) \ge 3n$ ($\forall n \ge 2$); $B(4,2)\ge 12$, $B(5,2)\ge 15$ | **[L] [C]** | `bound_Bn2_ge_3n`, `bound_B42_ge_12`, `bound_B52_ge_15` | $B(4,2)$: 12/12 roots ($\le 5.76\times 10^{-204}$) + 4-source DP | **Wins on $n \in \{3,\dots,7\}$** ($21>20$); El Hilany leads at $n=2$ ($7>6$); **beaten at $n=8$** by BRS $5^2=25 > 24$ (unpublished preprints: `11, 14`) |
| $B(n, 3) \ge 9n - 12$ ($\forall n \ge 3$); $B(4,3)\ge 24$, $B(5,3)\ge 33$ | **[L] [C]** | `bound_Bn3_ge_9n_sub_12`, `bound_B43_ge_24`, `bound_B53_ge_33` | $B(4,3)$: 24/24 roots ($\le 1.01\times 10^{-185}$) + 4-source DP | **Wins on $n \in \{3,\dots,9\}$** ($69>64$); **beaten at $n=10$** by BRS $4\cdot 4\cdot 5=80 > 78$ (unpublished preprint: `16`) |
| **$B(5, 4) \ge 63$** | **[L] [C]** | `bound_B54_ge_63` | 4-source DP check | **Surpasses $C_{\mathrm{DP}}(5,4) = 49$** (BSS Thm. B: `30`) |
| **$B(5, 5) \ge 102$** | **[L] [C]** | `bound_B55_ge_102` | Exact Fibonacci + 4-source DP | **Surpasses $C_{\mathrm{DP}}(5,5) = 98$** (BSS Thm. B: `38`) |
| **$B(5, 6) \ge 165$** | **[L] [C]** | `bound_B56_ge_165` | Exact switching chain + 4-source DP | **Surpasses $C_{\mathrm{DP}}(5,6) = 147$** (BSS Thm. B: `76`) |
| **$B(7, 7) \ge 699$** | **[L] [C]** | `bound_B77_ge_699` | Exact Fibonacci + 4-source DP | **Surpasses $C_{\mathrm{DP}}(7,7) = 686$** (BSS Thm. B: `192`) |
| $B(n, n) \ge 3 F_{2n-1}$ ($\forall n \ge 2$) | **[L] [C]** | `fibonacci_diagonal_bound` | Verified $n = 2 \dots 9$ | Tropical-free base $\varphi^2 \approx 2.6180$; surpasses $C_{\mathrm{DP}}$ at $n \in \{3, 5, 7\}$ |
| Diagonal powers $B(3r,3r)\ge 15^r$, $B(5r,5r)\ge 102^r$, $B(7r,7r)\ge 699^r$ ($\forall r \ge 1$) | **[L] [C]** | `exponential_B3r_3r_ge_15_pow` etc. | Exact check at $r=1, 2$ | Valid $\forall r\ge 1$, **exceeds El Hilany products only at $r=1$**; overtaken at $r\ge 2$ by $7^{\lfloor rn/2\rfloor}$ |
| **11 Off-diagonal exponential rays** $B(nr,kr)\ge b^r$ ($\forall r \ge 1$) | **[L] [C]** | `exponential_B3r_2r_ge_9_pow` .. `exponential_B5r_6r_ge_165_pow` | Dual-certified 3-brick LP + full BSS (2018) Thm. D hull | **Strictly surpasses both $M^*(n,k)^r$ and $H_{\mathrm{BSS+cls}}(n,k)^r$ for ALL $r \ge 1$** (per-$r$ margins vs. BSS+cls: `+1.07%` on `(5r,6r)` up to `+23.41%` on `(3r,7r)`) |
| Log-concave asymptotic envelope $\xi(\alpha)$ | **[C] [P]** | `verify_switching_records.py` | Dense concave hull check | Strictly improves BSS (2018)+El Hilany+BRS/Descartes envelope on $\alpha \in (1/7, 1/2) \cup (1/2, 5/6)$ (and on $(0.1429, 0.4563) \cup (0.5507, 0.8333)$ purely in Lean 4 without $B(2,2)\ge 7$) |
| Conditional: `HasLaurentSystem 2 2 7 → ∀ m, B(2m+3, 2m+3) ≥ 15·7^m` | **[L] [C]** | `conditional_odd_diagonal_15_mul_7_pow` | Verified $m = 0 \dots 9$ | **Surpasses `14·7^m` for ALL odd $n \ge 3$** (+7.14%) |

## Honest Boundaries & Caveats (`[P]`)

| Regime / Remark | Exact Detail |
|---|---|
| Base $(2,2)$ and even diagonal $B(4,4), B(6,6)$ | El Hilany's $B(2,2)\ge 7$ and its products achieve $7, 49, 343$ vs. our standalone pure-Lean $6, 39, 267$. |
| Standalone odd diagonal $n \ge 9$ | Products of $B(2,2)\ge 7$ achieve $7^4\cdot 2 = 4\,802$ at $n=9$ vs. our standalone $3 F_{17} = 4\,791$ (conditional Cor. gives $15\cdot 7^3 = 5\,145$). |
| Asymptotic diagonal base at $\alpha = 1/2$ | El Hilany products achieve $\sqrt{7} \approx 2.645751$ vs. our tropical-free Fibonacci base $\varphi^2 \approx 2.618034$. |
| Perturbative conditioning of explicit realizations | Exponents up to $1.6\times 10^9$, coefficients down to $\sim 10^{-44302}$, min log-separation $5.77\times 10^{-5}$, min normalized Jacobian det $1.95\times 10^{-19}$ (valid mathematically, certified to $>185$ digits). |
| Post-2018 literature scope | Automated DP/LP/envelope benchmark formally covers `{Bihan/BRS 2007, Descartes, El Hilany 2017, BSS 2018 (Thms. B & D)}`; our search over 2019–2026 found no published improvement over BSS (2018) or `14` at `B(3,3)`, without claiming an exhaustive proof over all unpublished constructions post-2018. |
