# Verification Ledger (`CLAIMS.md`)

Every mathematical claim in this repository is tagged with its exact verification level:
- **[L]** — Machine-checked in **pure Lean 4.36.0** (`lean/MonomialSwitching/`), audited by `Audit.lean` to depend strictly on `[propext, Classical.choice, Quot.sound]`, with zero `sorry`, zero `admit`, and zero `native_decide`.
- **[C]** — Independently certified computationally at **260-digit arbitrary precision** (`mpmath`) by `scripts/verify_switching_records.py` (scale-invariant relative residual `< 1e-185`, nonsingular row-normalized Jacobian `|det J_norm| > 1e-19`, pairwise log-separation `> 5e-5`).
- **[P]** — Literature benchmark or algebraic remark (not a newly claimed Lean proof).

## Core Operator & Base Systems

| Claim | Tag | Artifact / Theorem |
|---|---|---|
| Universal $d$-fold monomial-switching lift: `(n, k, R_on, R_off) ↦ (n+1, k+d-1, d*R_on + R_off, (d-1)*R_on + R_off)` for all $d \ge 1$ | **[L]** | `MonomialSwitching.SwitchableSystem.lift` (`SwitchLift.lean`) |
| Exact telescoping OFF identity `P_d^off = -(r_{d-1}^M) * P_{d-1}` preserving nondegenerate roots | **[L]** | `isNondegenPosLaurentRoot_erase_liftedSys` (`SwitchLift.lean`) |
| Quantitative Newton–Banach root persistence in `Fin m → ℝ` for arbitrary `m : ℕ` | **[L]** | `exists_root_of_banach`, `exists_roots_near_of_c1_limit` (`RootPersistence.lean`) |
| Switchable 1D base `SwitchableSystem 1 1 2 1` (`x^2 - 3x + 2 = 0`) | **[L]** | `switchable_1_1` (`PrimalSystem.lean`) |
| Switchable bivariate linear base `SwitchableSystem 2 k (3k) (if k=1 then 1 else 3(k-1))` for all $k \ge 1$ | **[L] [C]** | `BivariateBase.bivariate_codim_switchable` (`BivariateBase.lean`) + `verify_switching_records.py` ($k=2$) |

## World-Record & Benchmark Theorems

| Bound | Tag | Lean 4 Declaration | 260-Digit Check | SOTA Comparison |
|---|---|---|---|---|
| $B(n, 1) \ge n + 1$ ($\forall n \ge 1$) | **[L]** | `bihan_circuit_bound` | Exact formula | Recovers Bihan (2007) sharp bound |
| $B(3, 2) \ge 9$ | **[L] [C]** | `record_B32_ge_9` | 9/9 roots, rel. res $\le 1.74\times 10^{-190}$ | Beats Pentagon-Haas `8` |
| **$B(3, 3) \ge 15$** | **[L] [C]** | `record_B33_ge_15` | 15/15 ON + 9/9 OFF, rel. res $\le 1.74\times 10^{-190}$ | **Beats El Hilany (2017) `14 = 7 × 2`** |
| $B(3, 4) \ge 24$, $B(3, 5) \ge 33$, $B(3, 6) \ge 45$, $B(3, 7) \ge 57$ | **[L] [C]** | `record_B34_ge_24` .. `record_B37_ge_57` | $d=3$ multi-branch (21/21 roots) + exact table | **Beats El Hilany `21, 28, 35, 42`** |
| $B(3, k) \ge 3(\lfloor k/2\rfloor+1)(\lceil k/2\rceil+1)-3$ ($\forall k \ge 2$) | **[L]** | `record_B3k_quadratic` | Verified $k=2\dots 10$ | **Beats El Hilany `7(k-1)` for all $k \ge 3$** |
| $B(4, 2) \ge 12$, $B(5, 2) \ge 15$, $B(n, 2) \ge 3n$ ($\forall n \ge 2$) | **[L] [C]** | `record_Bn2_ge_3n`, `record_B42_ge_12`, `record_B52_ge_15` | $B(4,2)$: 12/12 roots, rel. res $\le 5.76\times 10^{-204}$ | Beats Bitangent-Spike `11`, Spike-Folded-Haas `14` |
| $B(4, 3) \ge 24$, $B(5, 3) \ge 33$, $B(n, 3) \ge 9n-12$ ($\forall n \ge 3$) | **[L] [C]** | `record_Bn3_ge_9n_sub_12`, `record_B43_ge_24`, `record_B53_ge_33` | $B(4,3)$: 24/24 roots, rel. res $\le 1.01\times 10^{-185}$ | Beats prior `16` (+50%) & BRS `8` |
| **$B(5, 5) \ge 102$** | **[L]** | `record_B55_ge_102` | Exact Fibonacci recurrence | **Beats El Hilany `98 = 7² × 2`** |
| **$B(5, 6) \ge 165$** | **[L]** | `record_B56_ge_165` | Exact switching chain `(3,4) → (4,5) → (5,6)` | **Beats El Hilany `147 = 7² × 3`** |
| **$B(7, 7) \ge 699$** | **[L]** | `record_B77_ge_699` | Exact Fibonacci recurrence | **Beats El Hilany `686 = 7³ × 2`** |
| $B(n, n) \ge 3 F_{2n-1}$ ($\forall n \ge 2$) | **[L]** | `fibonacci_diagonal_bound` | Verified $n = 2 \dots 9$ | Tropical-free base $\varphi^2 \approx 2.6180$ |
| $B(3r,3r)\ge 15^r$, $B(5r,5r)\ge 102^r$, $B(7r,7r)\ge 699^r$ ($\forall r \ge 1$) | **[L]** | `exponential_B3r_3r_ge_15_pow` etc. | Exact product powers | **Beats El Hilany `14^r, 98^r, 686^r`** |
| Conditional: `HasLaurentSystem 2 2 7 → ∀ m, B(2m+3, 2m+3) ≥ 15·7^m` | **[L]** | `conditional_odd_diagonal_beats_el_hilany` | Verified $m = 0 \dots 9$ | **Beats El Hilany `14·7^m` for ALL odd $n \ge 3$** |

## Honest Boundaries (Where El Hilany 2017 Retains the Lead)

| Regime | Status | Exact Comparison |
|---|---|---|
| $B(2, 2), B(4, 4), B(6, 6)$ (even diagonal) | **[P]** | El Hilany achieves $7, 49, 343$ vs. our standalone pure-Lean $6, 39, 267$. |
| $B(n, n)$ for odd $n \ge 9$ (standalone, without $B(2,2)\ge 7$) | **[P]** | El Hilany achieves $7^4\cdot 2 = 4\,802$ at $n=9$ vs. our standalone $3 F_{17} = 4\,791$. (Combining with $B(2,2)\ge 7$ via `conditional_odd_diagonal_beats_el_hilany` gives $15\cdot 7^3 = 5\,145 > 4\,802$.) |
| Asymptotic diagonal base $\limsup B(n, n)^{1/n}$ | **[P]** | El Hilany achieves $\sqrt{7} \approx 2.645751$ vs. our tropical-free Fibonacci base $\varphi^2 \approx 2.618034$. |
