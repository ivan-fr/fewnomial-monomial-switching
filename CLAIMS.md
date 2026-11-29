# Verification Ledger (`CLAIMS.md`)

Every mathematical claim in this repository is tagged with its exact verification level:
- **[L]** — Machine-checked in **pure Lean 4.36.0** (`lean/MonomialSwitching/`), audited by `Audit.lean` (**50 declarations**) to depend strictly on `[propext, Classical.choice, Quot.sound]`, with zero `sorry`, zero `admit`, and zero `native_decide`. Lean proves **existence lower bounds** `AttainsFewnomialBound n k R` (existence of $\ge R$ distinct, strictly positive, nondegenerate $\det J \neq 0$ real roots — **not** global 0-dimensionality of the complex solution set or sharp upper bounds $= R$), `SwitchableSystem n k R_on R_off`, and `switchingEigenvalue_gt_brs`, **not** literature-comparison claims.
- **[C]** — Independently certified computationally by `scripts/verify_switching_records.py`: (a) 260-digit `mpmath` certification of explicit 1D–6D integer-exponent systems (incl. `B(3,3) >= 15`, `B(4,3) >= 24`, and circuit-seeded 6D `B(6,2) >= 19`, relative residual `< 1e-185`), (b) exact 4-source DP including Bihan–Santos–Spaenlehauer (SIAGA 2018, `arXiv:1804.05683`, Theorem B), and (c) dual-certified 3-brick LP + full BSS (2018) Theorem D log-concave envelope verification.
- **[P]** — External literature benchmark comparison or methodological remark (outside Lean).

## Core Operator & Block Operators

| Claim | Tag | Artifact / Theorem |
|---|---|---|
| Universal $d$-fold monomial-switching lift (`∀ d ≥ 1`) | **[L]** | `MonomialSwitching.SwitchableSystem.lift` (`SwitchLift.lean`) |
| Right block operator `M_s` (`Δn = s+1, Δk = 1`) and left block operator `N_{s+2}` (`Δn = 1, Δk = s+1`) | **[L]** | `SwitchableSystem.liftBlockRight`, `SwitchableSystem.liftBlockLeft` (`Records.lean`) |
| Exact telescoping OFF identity + Newton–Banach root persistence in `Fin m → ℝ` | **[L]** | `SwitchLift.lean`, `RootPersistence.lean` |
| Switchable 1D base (`(1,1,2,1)`) & bivariate base (`B(2,k) ≥ 3k`, `∀ k ≥ 1`) | **[L] [C]** | `switchable_1_1`, `bivariate_codim_switchable` + `verify_switching_records.py` |

## Formalized Bounds (`[L]`) & Four-Source Published Benchmark (`[C] / [P]`)

| Bound (proved in Lean 4) | Tag | Lean 4 Declaration | 260-Digit / DP / Envelope Check | Comparison vs. Four-Source Benchmark (`[P]`) |
|---|---|---|---|---|
| **$B(n, 2) \ge \lfloor (n+3)^2/4 \rfloor - 1$ ($\forall n \ge 3$)**; $B(6,2)\ge 19$, $B(8,2)\ge 29$ | **[L] [C]** | `bound_Bn2_quadratic`, `bound_B62_ge_19`, `bound_B82_ge_29` | **6D $B(6,2)\ge 19$ certified** (19/19 roots, rel. res $\le 1.34\times 10^{-194}$, min log-sep `0.0292`) + 4-source DP | **Surpasses BRS for ALL $n \ge 3$** (by $+\lfloor (n+1)/2 \rfloor$, **no crossover**) & surpasses $C_{\mathrm{DP}}$ through $n = 16$ |
| **$B(n, 3) \ge a_1 a_2 a_3 + (a_1-1)a_3 - a_1 \sim \frac{n^3}{27} + \frac{5n^2}{9}$ ($\forall n \ge 4$)**; $B(6,3)\ge 45$, $B(8,3)\ge 72$, $B(10,3)\ge 115$, $B(16,3)\ge 329$ | **[L] [C]** | `bound_Bn3_cubic`, `bound_B63_ge_45`, `bound_B83_ge_72`, `bound_B10_3_ge_115`, `bound_B16_3_ge_329` | 4-source DP verified $n = 3 \dots 16$; BRS checked $n = 3 \dots 200$ | **Surpasses BRS for ALL $n \ge 4$** (by $+\frac{2}{9} n^2$, **no crossover**) & surpasses $C_{\mathrm{DP}}$ for every $n \ge 3$ |
| **Universal Eigenvalue Theorem ($\forall d = s+1 \ge 1, \forall r \ge 0$):** $B(1+rd, 1+r) \ge \lambda_s^r$, $B(1+r, 1+rd) \ge \lambda_s^r$, $\lambda_s > d+1$ | **[L] [C]** | `switching_right_eigenvalue_bound`, `switching_left_eigenvalue_bound`, `switchingEigenvalue_gt_brs` | Exact hull check vs. BSS (2018) Thm. D + El Hilany + BRS/Descartes | **Strictly improves 2018 SOTA envelope on ALL off-diagonal $\alpha \in (0, \frac{1}{2}) \cup (\frac{1}{2}, 1)$** [and on $(0, 0.4796) \cup (0.5204, 1)$ purely in Lean 4 without $B(2,2)\ge 7$] |
| $B(3, 3) \ge 15$, $B(5, 4) \ge 63$, $B(5, 5) \ge 102$, $B(5, 6) \ge 165$, $B(7, 7) \ge 699$ | **[L] [C]** | `bound_B33_ge_15`, `bound_B54_ge_63`, `bound_B55_ge_102`, `bound_B56_ge_165`, `bound_B77_ge_699` | $B(3,3)$ 15/15 certified + 4-source DP (BSS Thm. B: `8, 30, 38, 76, 192`) | **Surpasses $C_{\mathrm{DP}} = 14, 49, 98, 147, 686$** |
| $B(3, k) \ge 3(\lfloor k/2\rfloor+1)(\lceil k/2\rceil+1)-3$ ($\forall k \ge 2$) | **[L] [C]** | `bound_B3k_quadratic` | 4-source DP verified $k = 2 \dots 15$ | Wins on $k \in \{2,\dots,14\}$ (`189 > 180`); Descartes $6^3 = 216 > 213$ at $k = 15$ |
| $B(n, n) \ge 3 F_{2n-1}$ ($\forall n \ge 2$) | **[L] [C]** | `fibonacci_diagonal_bound` | Verified $n = 2 \dots 9$ | Tropical-free base $\varphi^2 \approx 2.6180$; surpasses $C_{\mathrm{DP}}$ at $n \in \{3, 5, 7\}$ |
| 11 explicit off-diagonal rays (`9^r .. 165^r`) | **[L] [C]** | `exponential_B3r_2r_ge_9_pow` .. `exponential_B5r_6r_ge_165_pow` | Dual-certified LP + BSS (2018) Thm. D hull | Strictly exceed both $M^*$ and $H_{\mathrm{BSS+cls}}$ for all $r \ge 1$ (`+1.07%` to `+23.41%`) |
| Conditional odd-diagonal: `HasLaurentSystem 2 2 7 → ∀ m, B(2m+3, 2m+3) ≥ 15·7^m` | **[L] [C]** | `conditional_odd_diagonal_15_mul_7_pow` | Verified $m = 0 \dots 9$ | Surpasses `14·7^m` for ALL odd $n \ge 3$ (+7.14%) |

## Honest Boundaries & Caveats (`[P]`)

| Regime / Remark | Exact Detail |
|---|---|
| Formal Lean 4 proof scope | `AttainsFewnomialBound n k R` certifies existence of **$\ge R$ distinct simple ($\det J \neq 0$) strictly positive real solutions** only — it does **not** assert global 0-dimensionality over $\mathbb{C}^n$ or a sharp upper bound ($= R$). |
| Author's companion preprint `fewnomial-folded-haas` (`10.5281/zenodo.24526249`, `hexagon:2611.01048`) | Proves $B(n, 2) \ge 5\lfloor (n+2)/4\rfloor \lfloor (n+4)/4\rfloor = \frac{5}{16} n^2 + O(n)$ (`B(6,2) >= 20`, `B(8,2) >= 30`, ...), beating `bound_Bn2_quadratic` ($\frac{1}{4} n^2 + \frac{3}{2} n + O(1)$) for **even $n \ge 6$** and **all $n \ge 16$** (tie `80 = 80` at $n = 15$), while Monomial Switching leads on $n \in \{3, 4\}$ (`9, 12`) and **odd $n \in \{5, 7, 9, 11, 13\}$** (`15, 24, 35, 48, 63`). On $B(n, 3)$, `bound_Bn3_cubic` leads through $n = 19$ (`496 > 480`), ties at $n = 20$ (`560`), and Folded-Haas ($\sim \frac{5}{108} n^3$) overtakes for $n \ge 21$. On right asymptotic rays $\alpha = m/(m+1)$, `switching_right_eigenvalue_bound` ($\lambda_{m-1}^2$) beats Folded-Haas's simplified bound $\frac{5}{4} m^2$ for **$m \le 16$** (`321.997 > 320`; overtaken at $m = 17$) and beats the exact Folded-Haas value $B_{\mathrm{FH}}(2m, 2) = 5\lfloor (m+1)/2\rfloor\lfloor (m+2)/2\rfloor$ for **$m \le 6$** ($\alpha \le 6/7$; exact Folded-Haas overtakes at $m = 7$, $\alpha = 7/8$: `80 > 78.987`). On the left half $\alpha \in (0, \frac{1}{2})$, Folded-Haas does not compete with `switching_left_eigenvalue_bound`. |
| Diagonal $\alpha = \frac{1}{2}$ (even $n$, standalone odd $n \ge 9$, diagonal powers $r \ge 2$) | Products of El Hilany's $B(2,2)\ge 7$ retain the lead ($7, 49, 343$; $4\,802$ vs. $4\,791$ at $n=9$; base $\sqrt{7} \approx 2.6458 > \varphi^2 \approx 2.6180$). |
| Perturbative conditioning | Explicit 1D–6D realizations have exponents up to $1.6\times 10^9$ and min normalized Jacobian det down to $2.13\times 10^{-24}$ (6D after 5 lifts), all certified to $>185$ digits. |
| Post-2018 literature scope | Automated DP/envelope checks formally cover `{Bihan/BRS 2007, Descartes, El Hilany 2017, BSS 2018 (Thms. B & D)}`; our 2019–2026 search located no published improvement over BSS (2018) or `14` at `B(3,3)`. |
