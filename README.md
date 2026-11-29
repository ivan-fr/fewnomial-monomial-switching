# Universal $d$-Fold Monomial Switching for Fewnomial Lower Bounds

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24655311.svg)](https://doi.org/10.5281/zenodo.24655311)

**100% Pure Lean 4.36.0 Formalization** (**50 audited declarations**, zero `sorry`, zero `admit`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`, zero tropical geometry) + **260-digit `mpmath` Independent Certification (1D–6D)** + **Four-Source DP & BSS (SIAGA 2018) Log-Concave Envelope Audit** + **AMS LaTeX Paper**.

## Core Operator

We introduce and completely formalize a closed dimension-raising algebraic-analytic operator — **Universal $d$-Fold Monomial Switching** (`MonomialSwitching.SwitchableSystem.lift`):

$$(n,\; k,\; R_{\mathrm{on}},\; R_{\mathrm{off}}) \;\longmapsto\; \bigl(n+1,\; k+d-1,\; d R_{\mathrm{on}} + R_{\mathrm{off}},\; (d-1) R_{\mathrm{on}} + R_{\mathrm{off}}\bigr) \qquad (\forall d \ge 1).$$

Composing this single theorem into two unimodular $2 \times 2$ block operators — $M_s = \bigl(\begin{smallmatrix}s+2 & s+1\\ 1 & 1\end{smallmatrix}\bigr)$ ($\Delta n = s+1, \Delta k = 1$, `liftBlockRight`) and $N_{s+2} = \bigl(\begin{smallmatrix}s+2 & 1\\ s+1 & 1\end{smallmatrix}\bigr)$ ($\Delta n = 1, \Delta k = s+1$, `liftBlockLeft`) — yields **all-dimension super-BRS bounds** and **global off-diagonal asymptotic dominance across $(0, \frac{1}{2}) \cup (\frac{1}{2}, 1)$**.

> **Verification boundary:** Lean 4 certifies every mathematical **existence lower-bound** predicate `AttainsFewnomialBound n k R` (existence of **$\ge R$ distinct, strictly positive, nondegenerate $\det J \neq 0$ real roots** — **not** global 0-dimensionality of the full complex solution set or sharp upper bounds $= R$) and the eigenvalue inequality `λ_s > s + 2` (`[L]`). All benchmark comparisons below (`[C]` / `[P]`) are checked externally in [`scripts/verify_switching_records.py`](scripts/verify_switching_records.py) against the four published families $\mathcal{A}_4 = \{\text{El Hilany } B(2,2)\ge 7,\ \text{Bihan/BRS } B(d,1)\ge d+1,\ \text{Descartes } B(1,d)\ge d+1,\ \text{Bihan–Santos–Spaenlehauer (SIAGA 2018, Thm. B)}\}$ and the full **BSS (2018) Theorem D + $\mathcal{A}_3$ log-concave envelope**.

## 1. All-$n$ Super-BRS Codimension-2 & Codimension-3 Bounds

- **Quadratic Codimension-2 (`bound_Bn2_quadratic`, $\forall n \ge 3$):**
  $$B(n, 2) \;\ge\; \left\lfloor \frac{(n + 3)^2}{4} \right\rfloor - 1,$$
  strictly surpassing Bihan–Rojas–Sottile's $\lfloor (n+2)^2/4 \rfloor$ by $+\lfloor (n+1)/2 \rfloor$ for **every** $n \ge 3$. Certified explicitly in 6D (`B(6,2) >= 19`, 9 monomials, 19 roots, rel. residual $\le 1.34\times 10^{-194}$, min log-separation `0.0292`).
- **Cubic Codimension-3 (`bound_Bn3_cubic`, $\forall n \ge 4$):**
  with $a_1 + a_2 + a_3 = n + 4$ balanced, $B(n, 3) \ge a_1 a_2 a_3 + (a_1 - 1) a_3 - a_1 \sim \frac{n^3}{27} + \frac{5n^2}{9}$, strictly surpassing BRS's $\frac{n^3}{27} + \frac{n^2}{3}$ by $+\frac{2}{9} n^2$ for **every** $n \ge 4$.

| $n$ | **$B(n, 2)$ (Pure Lean 4)** | Four-Source DP $C_{\mathrm{DP}}(n, 2)$ | **$B(n, 3)$ (Pure Lean 4)** | Four-Source DP $C_{\mathrm{DP}}(n, 3)$ |
|---:|---:|---:|---:|---:|
| 3 | **9** (`bound_B32_ge_9`) | 7 | **15** (`bound_B33_ge_15`) | 14 |
| 4 | **12** (`bound_B42_ge_12`) | 9 | **24** (`bound_B43_ge_24`) | 21 |
| 5 | **15** (`bound_B52_ge_15`) | 12 | **33** (`bound_B53_ge_33`) | 28 |
| 6 | **19** (`bound_B62_ge_19`, **260-digit certified**) | 16 | **45** (`bound_B63_ge_45`) | 35 |
| 8 | **29** (`bound_B82_ge_29`) | 25 | **72** (`bound_B83_ge_72`) | 49 |
| 10 | **41** (`bound_Bn2_quadratic`) | 36 | **115** (`bound_B10_3_ge_115`) | 80 |
| 12 | **55** (`bound_Bn2_quadratic`) | 49 | **169** (`bound_Bn3_cubic`) | 125 |
| 16 | **89** (`bound_Bn2_quadratic`) | 81 | **329** (`bound_B16_3_ge_329`) | 252 |

## 2. Universal Symmetric Eigenvalue Theorem: Global Off-Diagonal Dominance on $(0, \frac{1}{2}) \cup (\frac{1}{2}, 1)$

Formally proved in pure Lean 4 (`switching_right_eigenvalue_bound`, `switching_left_eigenvalue_bound`, `switchingEigenvalue_gt_brs`): for **every** integer $d = s + 1 \ge 1$ and every $r \ge 0$,
$$B(1 + rd,\; 1 + r) \;\ge\; \lambda_s^r \quad\text{and}\quad B(1 + r,\; 1 + rd) \;\ge\; \lambda_s^r, \qquad \lambda_s = \frac{(d+2)+\sqrt{(d+2)^2-4}}{2} > d + 1.$$
Hence for **every** $d \ge 2$:
$$\xi_{d, 1} \;=\; \xi_{1, d} \;\ge\; \left(\frac{(d + 2) + \sqrt{(d + 2)^2 - 4}}{2}\right)^{\frac{1}{d + 1}} \;>\; (d + 1)^{\frac{1}{d + 1}}.$$

| $d = s + 1$ | $\alpha = \frac{d}{d+1}$ (and $1 - \alpha$) | $\lambda_{d-1}$ | BRS ($d+1$) | **$\xi_{\mathrm{ours}} = \lambda_{d-1}^{1/(d+1)}$** | 2018 SOTA Envelope (`BSS Thm. D + EH + BRS`) |
|---:|---:|---:|---:|---:|---:|
| $2$ | $0.66667$ | $3.73205$ | $3$ | **$1.551134$** | $1.493564$ |
| $3$ | $0.75000$ | $4.79129$ | $4$ | **$1.479494$** | $1.422850$ |
| $4$ | $0.80000$ | $5.82843$ | $5$ | **$1.422690$** | $1.379730$ |
| $5$ | $0.83333$ | $6.85410$ | $6$ | **$1.378241$** | $1.348006$ |
| $10$ | $0.90909$ | $11.91608$ | $11$ | **$1.252652$** | $1.243575$ |
| $50$ | $0.98039$ | $51.98076$ | $51$ | **$1.080548$** | $1.080144$ |
| $100$ | $0.99010$ | $101.99020$ | $101$ | **$1.046855$** | $1.046754$ |

- **Combined with El Hilany $B(2,2)\ge 7$ at $\alpha = \frac{1}{2}$:** strictly improves the full BSS (2018) + El Hilany + BRS/Descartes log-concave asymptotic envelope across **every off-diagonal ratio** $\alpha \in (0, \frac{1}{2}) \cup (\frac{1}{2}, 1)$. (The relative gain on $\xi(\alpha)$ is largest on $[0.2, 0.8]$ and vanishes as $\alpha \to 0, 1$, e.g. $+0.04\%$ at $d = 50$ and $+0.01\%$ at $d = 100$.)
- **Purely in Lean 4 (without invoking $B(2,2)\ge 7$):** strictly improves the full 2018 SOTA envelope across **$(0, 0.4796) \cup (0.5204, 1)$** (**95.9% of $(0, 1)$**).

## 3. Additional Finite Odd-Diagonal, 3D, and Conditional Results

- **Finite odd-diagonal & off-diagonal:** $B(3, 3) \ge \mathbf{15}$ (vs. `14`, BSS Thm. B `8`), $B(5, 4) \ge \mathbf{63}$ (vs. `49`, BSS `30`), $B(5, 5) \ge \mathbf{102}$ (vs. `98`, BSS `38`), $B(5, 6) \ge \mathbf{165}$ (vs. `147`, BSS `76`), $B(7, 7) \ge \mathbf{699}$ (vs. `686`, BSS `192`).
- **3D quadratic band (`bound_B3k_quadratic`, $\forall k \ge 2$):** $B(3, k) \ge 3(\lfloor k/2\rfloor+1)(\lceil k/2\rceil+1)-3$ wins vs. $C_{\mathrm{DP}}$ on $k \in \{2,\dots,14\}$ (`189 > 180`; Descartes $6^3 = 216 > 213$ at $k = 15$).
- **Fibonacci diagonal (`fibonacci_diagonal_bound`, $\forall n \ge 2$):** $B(n, n) \ge 3 F_{2n-1}$ ($\varphi^2 \approx 2.6180$).
- **Conditional odd-diagonal (`conditional_odd_diagonal_15_mul_7_pow`):** `HasLaurentSystem 2 2 7 → ∀ m, B(2m+3, 2m+3) ≥ 15·7^m` ($+7.14\%$ for every odd $n \ge 3$).

## Transparent Scope & Caveats

- **Formal Proof Scope (Lower Bounds Only):** Every Lean 4 theorem (`AttainsFewnomialBound n k R`) formally proves the existence of **$\ge R$ distinct, strictly positive, simple ($\det J \neq 0$) real solutions** to a sparse polynomial system on $\le n + k + 1$ monomials; it does **not** prove global 0-dimensionality of the complex solution set or a sharp upper bound ($= R$).
- **Comparison with the Author's Companion Preprint [`fewnomial-folded-haas`](https://github.com/ivan-fr/fewnomial-folded-haas) (Zenodo [10.5281/zenodo.24526249](https://doi.org/10.5281/zenodo.24526249), `hexagon:2611.01048`):** Kept separate from the published four-source benchmark $C_{\mathrm{DP}}$ / $\xi^{\mathrm{SOTA}}_{2018}$ because it is an unpublished companion preprint, Folded-Haas proves via pure trinomials that
  $$B(n, 2) \;\ge\; 5 \left\lfloor \frac{n + 2}{4} \right\rfloor \left\lfloor \frac{n + 4}{4} \right\rfloor \;=\; \frac{5}{16} n^2 + O(n),$$
  giving $B(6, 2) \ge 20$, $B(8, 2) \ge 30$, $B(10, 2) \ge 45$, $B(12, 2) \ge 60$, $B(14, 2) \ge 80$, $B(16, 2) \ge 100$, etc. Thus:
  - **On $B(n, 2)$:** Folded-Haas beats `bound_Bn2_quadratic` ($\lfloor (n+3)^2/4 \rfloor - 1 = \frac{1}{4} n^2 + \frac{3}{2} n + O(1)$) on **every even $n \ge 6$** (`20 > 19`, `30 > 29`, `45 > 41`, ...) and **all $n \ge 16$** (tie `80 = 80` at $n = 15$), whereas Monomial Switching leads on $n \in \{3, 4\}$ (`9 > 5`, `12 > 10`) and **odd $n \in \{5, 7, 9, 11, 13\}$** (`15 > 10`, `24 > 20`, `35 > 30`, `48 > 45`, `63 > 60`). *(Likewise, on $B(n, 3)$, `bound_Bn3_cubic` leads Folded-Haas's product $B_{\mathrm{FH}}(n_1, 2)\cdot(n - n_1 + 1)$ through $n = 19$ (`496 > 480`), ties at $n = 20$ (`560 = 560`), and Folded-Haas overtakes for $n \ge 21$ with leading term $\frac{5}{108} n^3 > \frac{1}{27} n^3$.)*
  - **On the asymptotic right rays $\alpha = \frac{m}{m+1} \in (\frac{1}{2}, 1)$:** `switching_right_eigenvalue_bound` (per-$(2m+2)$ root factor $\lambda_{m-1}^2 \approx m^2 + 4m + 2$) beats Folded-Haas's simplified bound $B(2m, 2) \ge \frac{5}{4} m^2$ for **$m \le 16$** (`321.997 > 320` at $m = 16$; overtaken at $m = 17$ with `358.997 < 361.25`), and beats the **exact** Folded-Haas formula $B_{\mathrm{FH}}(2m, 2) = 5\lfloor (m+1)/2\rfloor \lfloor (m+2)/2\rfloor$ for **$m \le 6$** ($\alpha \le \frac{6}{7} \approx 0.8571$, e.g. `61.984 > 60` at $m = 6$; exact Folded-Haas overtakes at $m = 7$, $\alpha = \frac{7}{8} = 0.875$ with `80 > 78.987`). On the **left half $\alpha \in (0, \frac{1}{2})$** ($k > n$), Folded-Haas does not compete with `switching_left_eigenvalue_bound`.
- **Diagonal $\alpha = \frac{1}{2}$:** El Hilany's $B(2,2)\ge 7$ and its products retain the lead on even diagonal dimensions ($7, 49, 343$), standalone odd diagonals $n \ge 9$ ($4\,802$ vs. $4\,791$), diagonal powers $15^r, 102^r, 699^r$ for $r \ge 2$, and the asymptotic diagonal base ($\sqrt{7} \approx 2.6458 > \varphi^2 \approx 2.6180$).
- **Other Author Preprints:** Earlier incremental bounds $8, 11, 14, 16$ in `fewnomial-pentagon-spike` (`10.5281/zenodo.24566476`) and `fewnomial-codim3-records` (`10.5281/zenodo.24584244`) were unpublished preprints, kept separate from $C_{\mathrm{DP}}$ (note Spike-Folded-Haas gives pure-trinomial $5ml+2m$ on odd $n \ge 5$, surpassing `bound_Bn2_quadratic` from odd $n \ge 9$: `36 > 35`, `51 > 48`).
- **Post-2018 Literature Caveat:** Our 2019–2026 search found no published improvement over BSS (2018) or `14` at `B(3,3)`; our automated verification covers strictly `{Bihan/BRS, Descartes, El Hilany 2017, BSS 2018 (Thms. B & D)}`.

## Quick Verification

```bash
# 1. Build pure Lean 4 library & run full axiom audit (50 declarations)
cd lean
lake build MonomialSwitching
lake env lean MonomialSwitching/Audit.lean

# 2. Run independent 260-digit mpmath verifier (1D-6D incl. B(6,2)>=19) + 4-source DP & BSS (2018) envelope audit
cd ..
python3 scripts/verify_switching_records.py
```
