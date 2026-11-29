import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import MonomialSwitching.PrimalSystem

/-!
# Theorem 1: Linear Bivariate Fewnomial Lower Bound `B(2, k) ≥ 3k` (`∀ k ≥ 1`)

We formally prove completely unconditionally using strictly the three standard foundational
axioms `[propext, Classical.choice, Quot.sound]` that for every integer codimension `k ≥ 1`:

  **`B(2, k) ≥ 3k`** (`bivariate_codim_ge_3k`),

realized by a genuine bivariate polynomial system supported on at most `k + 3` shared monomials
admitting `3k` pairwise distinct, strictly positive, nondegenerate (`det J ≠ 0`) real roots.

Compared against the elementary univariate-product bound `B(2, k) ≥ (⌊k/2⌋ + 1)(⌈k/2⌉ + 1)`
(formalized in `Codim3Records.UnivariateProduct`) and all prior literature, this sets new
world records for **`k = 3, 4, 5, 6, 7`**:
- `B(2, 3) ≥ 9` (`record_B23_ge_9`, vs Gomez–Niles–Rojas 2007 `7`, univ. prod. `6`, preprint `8`),
- `B(2, 4) ≥ 12` (`record_B24_ge_12`, vs univ. prod. `9`, preprint `11`),
- `B(2, 5) ≥ 15` (`record_B25_ge_15`, vs univ. prod. `12`, preprint `14`),
- `B(2, 6) ≥ 18` (`record_B26_ge_18`, vs univ. prod. `16`, preprint `17`),
- `B(2, 7) ≥ 21` (`record_B27_ge_21`, vs univ. prod. `20`, preprint `20`),
while for `k ≥ 8` the quadratic univariate-product bound (`25 > 24` at `k = 8`) supersedes `3k`.
At `k = 2`, it yields an elementary Sard-free constructive proof of `B(2, 2) ≥ 6`
(`record_B22_ge_6`, below El Hilany 2017's non-transversal tropical `7`).
Via monomial-sharing products (`HasLaurentSystem.pow`), it further yields the exponential family:
  **`B(2r, kr) ≥ (3k)^r`** for all `r, k ≥ 1` (setting new exponential bases for `k = 3, 4, 5, 6, 7`).
-/

open Filter Topology
open scoped BigOperators

namespace MonomialSwitching.BivariateBase

/-! ## Section 2: Generalized Rational-Exponent Polynomials on `(0, 1)` -/

/-- Generalized polynomial `F(u) = ∑ (c, a, b) ∈ L, c * u^a * (1 - u)^b`. -/
noncomputable def evalGen (L : List (ℚ × ℚ × ℚ)) (u : ℝ) : ℝ :=
  (L.map fun t => (t.1 : ℝ) * u ^ (t.2.1 : ℝ) * (1 - u) ^ (t.2.2 : ℝ)).sum

/-- Formal derivative `F'(u)` on `(0, 1)`. -/
noncomputable def derivGen (L : List (ℚ × ℚ × ℚ)) (u : ℝ) : ℝ :=
  (L.map fun t => (t.1 : ℝ) *
    ((t.2.1 : ℝ) * u ^ ((t.2.1 : ℝ) - 1) * (1 - u) ^ (t.2.2 : ℝ) -
     (t.2.2 : ℝ) * u ^ (t.2.1 : ℝ) * (1 - u) ^ ((t.2.2 : ℝ) - 1))).sum

lemma hasDerivAt_genTerm (c a b : ℝ) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt (fun s => c * s ^ a * (1 - s) ^ b)
      (c * (a * u ^ (a - 1) * (1 - u) ^ b - b * u ^ a * (1 - u) ^ (b - 1))) u := by
  have h1 : HasDerivAt (fun s : ℝ => s ^ a) (a * u ^ (a - 1)) u := by
    have := Real.hasDerivAt_rpow_const (p := a) (x := u) (Or.inl hu0.ne')
    simpa [mul_one] using this
  have h2sub : HasDerivAt (fun s : ℝ => 1 - s) (-1) u := by
    simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
  have h2 := h2sub.rpow_const (p := b) (Or.inl (by linarith : 1 - u ≠ 0))
  have hmul := (h1.const_mul c).mul h2
  exact hmul.congr_deriv (by ring)

lemma hasDerivAt_evalGen (L : List (ℚ × ℚ × ℚ)) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt (evalGen L) (derivGen L u) u := by
  induction L with
  | nil =>
    simp [evalGen, derivGen]
    exact hasDerivAt_const u (0 : ℝ)
  | cons hd tl ih =>
    rcases hd with ⟨c, a, b⟩
    simp only [evalGen, derivGen, List.map_cons, List.sum_cons]
    exact (hasDerivAt_genTerm c a b hu0 hu1).add ih

lemma continuousOn_evalGen (L : List (ℚ × ℚ × ℚ)) :
    ContinuousOn (evalGen L) (Set.Ioo 0 1) := by
  intro u hu
  exact (hasDerivAt_evalGen L hu.1 hu.2).continuousAt.continuousWithinAt

lemma continuousOn_derivGen (L : List (ℚ × ℚ × ℚ)) :
    ContinuousOn (derivGen L) (Set.Ioo 0 1) := by
  induction L with
  | nil =>
    have : derivGen [] = fun _ => (0 : ℝ) := by ext; simp [derivGen]
    rw [this]; exact continuousOn_const
  | cons hd tl ih =>
    rcases hd with ⟨c, a, b⟩
    have hfun : derivGen ((c, a, b) :: tl) = fun u =>
        (c : ℝ) * ((a : ℝ) * u ^ ((a : ℝ) - 1) * (1 - u) ^ (b : ℝ) -
         (b : ℝ) * u ^ (a : ℝ) * (1 - u) ^ ((b : ℝ) - 1)) + derivGen tl u := by
      ext u; simp [derivGen]
    rw [hfun]
    have h1 : ContinuousOn (fun u : ℝ => (a : ℝ) * u ^ ((a : ℝ) - 1) * (1 - u) ^ (b : ℝ)) (Set.Ioo 0 1) := by
      refine ContinuousOn.mul (ContinuousOn.mul continuousOn_const ?_) ?_
      · refine ContinuousOn.rpow_const continuousOn_id ?_
        intro u hu; left; exact hu.1.ne'
      · refine ContinuousOn.rpow_const (Continuous.continuousOn (by continuity)) ?_
        intro u hu; left; linarith [hu.2]
    have h2 : ContinuousOn (fun u : ℝ => (b : ℝ) * u ^ (a : ℝ) * (1 - u) ^ ((b : ℝ) - 1)) (Set.Ioo 0 1) := by
      refine ContinuousOn.mul (ContinuousOn.mul continuousOn_const ?_) ?_
      · refine ContinuousOn.rpow_const continuousOn_id ?_
        intro u hu; left; exact hu.1.ne'
      · refine ContinuousOn.rpow_const (Continuous.continuousOn (by continuity)) ?_
        intro u hu; left; linarith [hu.2]
    exact (ContinuousOn.mul continuousOn_const (h1.sub h2)).add ih

/-- Shift all `u`-exponents by `-a0` and scale all coefficients by `s` (`s = ±1`). -/
def shiftScale (s a0 : ℚ) (L : List (ℚ × ℚ × ℚ)) : List (ℚ × ℚ × ℚ) :=
  L.map fun t => (s * t.1, t.2.1 - a0, t.2.2)

lemma evalGen_shiftScale (s a0 : ℚ) (L : List (ℚ × ℚ × ℚ)) {u : ℝ} (hu0 : 0 < u) :
    evalGen (shiftScale s a0 L) u = (s : ℝ) * u ^ (-(a0 : ℝ)) * evalGen L u := by
  induction L with
  | nil => simp [shiftScale, evalGen]
  | cons hd tl ih =>
    rcases hd with ⟨c, a, b⟩
    have hcons : shiftScale s a0 ((c, a, b) :: tl) = (s * c, a - a0, b) :: shiftScale s a0 tl := rfl
    rw [hcons]
    simp only [evalGen, List.map_cons, List.sum_cons, Rat.cast_mul, Rat.cast_sub]
    rw [show (List.map (fun t : ℚ × ℚ × ℚ => (t.1 : ℝ) * u ^ (t.2.1 : ℝ) * (1 - u) ^ (t.2.2 : ℝ))
      (shiftScale s a0 tl)).sum = evalGen (shiftScale s a0 tl) u from rfl, ih, mul_add]
    congr 1
    rw [sub_eq_add_neg, Real.rpow_add hu0]
    ring

/-! ## Section 3: Elementary Limit & Asymptotic Lemmas as `u → 0⁺`, `M → ∞`, `δ → 0⁺` -/

lemma tendsto_rpow_pos_nhdsGT_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun u : ℝ => u ^ p) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have h : Tendsto (fun u : ℝ => u ^ p) (nhds 0) (nhds ((0 : ℝ) ^ p)) :=
    (Real.continuous_rpow_const hp.le).tendsto 0
  rw [Real.zero_rpow hp.ne'] at h
  exact h.mono_left nhdsWithin_le_nhds

lemma tendsto_one_sub_rpow_nhdsGT_zero (b : ℝ) :
    Tendsto (fun u : ℝ => (1 - u) ^ b) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have h : ContinuousAt (fun u : ℝ => (1 - u) ^ b) 0 := by
    have hsub : ContinuousAt (fun u : ℝ => 1 - u) 0 := by fun_prop
    exact ContinuousAt.rpow_const hsub (Or.inl (by norm_num))
  simpa using h.tendsto.mono_left nhdsWithin_le_nhds

lemma tendsto_rest_div_rpow (rest : List (ℚ × ℚ × ℚ)) {γ : ℝ}
    (hrest : ∀ term ∈ rest, γ < (term.2.1 : ℝ)) :
    Tendsto (fun u : ℝ => evalGen rest u / u ^ γ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  induction rest with
  | nil =>
    simp [evalGen]
  | cons hd tl ih =>
    rcases hd with ⟨c, a, b⟩
    have ha : γ < (a : ℝ) := hrest (c, a, b) (by simp)
    have htl : ∀ term ∈ tl, γ < (term.2.1 : ℝ) := fun t ht => hrest t (by simp [ht])
    have hhd : Tendsto (fun u : ℝ => ((c : ℝ) * u ^ (a : ℝ) * (1 - u) ^ (b : ℝ)) / u ^ γ)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have heq : (fun u : ℝ => ((c : ℝ) * u ^ (a : ℝ) * (1 - u) ^ (b : ℝ)) / u ^ γ) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
          (fun u : ℝ => (c : ℝ) * u ^ ((a : ℝ) - γ) * (1 - u) ^ (b : ℝ)) := by
        filter_upwards [self_mem_nhdsWithin] with u hu
        have hu0 : 0 < u := hu
        rw [Real.rpow_sub hu0]
        ring
      rw [tendsto_congr' heq]
      have h0 : Tendsto (fun u : ℝ => (c : ℝ) * u ^ ((a : ℝ) - γ) * (1 - u) ^ (b : ℝ))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds ((c : ℝ) * 0 * 1)) :=
        ((tendsto_rpow_pos_nhdsGT_zero (by linarith)).const_mul _).mul
          (tendsto_one_sub_rpow_nhdsGT_zero b)
      simpa using h0
    have hsum := hhd.add (ih htl)
    simpa [evalGen, add_div] using hsum

lemma tendsto_derivRest_div_rpow (rest : List (ℚ × ℚ × ℚ)) {γ : ℝ}
    (hrest : ∀ term ∈ rest, γ < (term.2.1 : ℝ)) :
    Tendsto (fun u : ℝ => derivGen rest u / u ^ (γ - 1)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  induction rest with
  | nil =>
    simp [derivGen]
  | cons hd tl ih =>
    rcases hd with ⟨c, a, b⟩
    have ha : γ < (a : ℝ) := hrest (c, a, b) (by simp)
    have htl : ∀ term ∈ tl, γ < (term.2.1 : ℝ) := fun t ht => hrest t (by simp [ht])
    have hhd : Tendsto (fun u : ℝ =>
        ((c : ℝ) * ((a : ℝ) * u ^ ((a : ℝ) - 1) * (1 - u) ^ (b : ℝ) -
         (b : ℝ) * u ^ (a : ℝ) * (1 - u) ^ ((b : ℝ) - 1))) / u ^ (γ - 1))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have heq : (fun u : ℝ =>
          ((c : ℝ) * ((a : ℝ) * u ^ ((a : ℝ) - 1) * (1 - u) ^ (b : ℝ) -
           (b : ℝ) * u ^ (a : ℝ) * (1 - u) ^ ((b : ℝ) - 1))) / u ^ (γ - 1))
          =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
          (fun u : ℝ => (c : ℝ) * ((a : ℝ) * u ^ ((a : ℝ) - γ) * (1 - u) ^ (b : ℝ) -
            (b : ℝ) * u ^ ((a : ℝ) - γ + 1) * (1 - u) ^ ((b : ℝ) - 1))) := by
        filter_upwards [self_mem_nhdsWithin] with u hu
        have hu0 : 0 < u := hu
        have hsub1 : u ^ ((a : ℝ) - 1) / u ^ (γ - 1) = u ^ ((a : ℝ) - γ) := by
          rw [← Real.rpow_sub hu0]; congr 1; ring
        have hsub2 : u ^ (a : ℝ) / u ^ (γ - 1) = u ^ ((a : ℝ) - γ + 1) := by
          rw [← Real.rpow_sub hu0]; congr 1; ring
        calc ((c : ℝ) * ((a : ℝ) * u ^ ((a : ℝ) - 1) * (1 - u) ^ (b : ℝ) -
                (b : ℝ) * u ^ (a : ℝ) * (1 - u) ^ ((b : ℝ) - 1))) / u ^ (γ - 1)
            = (c : ℝ) * ((a : ℝ) * (u ^ ((a : ℝ) - 1) / u ^ (γ - 1)) * (1 - u) ^ (b : ℝ) -
                (b : ℝ) * (u ^ (a : ℝ) / u ^ (γ - 1)) * (1 - u) ^ ((b : ℝ) - 1)) := by ring
          _ = _ := by rw [hsub1, hsub2]
      rw [tendsto_congr' heq]
      have ht1 : Tendsto (fun u : ℝ => (a : ℝ) * u ^ ((a : ℝ) - γ) * (1 - u) ^ (b : ℝ))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds ((a : ℝ) * 0 * 1)) :=
        ((tendsto_rpow_pos_nhdsGT_zero (by linarith)).const_mul _).mul
          (tendsto_one_sub_rpow_nhdsGT_zero b)
      have ht2 : Tendsto (fun u : ℝ => (b : ℝ) * u ^ ((a : ℝ) - γ + 1) * (1 - u) ^ ((b : ℝ) - 1))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds ((b : ℝ) * 0 * 1)) :=
        ((tendsto_rpow_pos_nhdsGT_zero (by linarith)).const_mul _).mul
          (tendsto_one_sub_rpow_nhdsGT_zero ((b : ℝ) - 1))
      simpa using (ht1.sub ht2).const_mul (c : ℝ)
    have hsum := hhd.add (ih htl)
    simpa [derivGen, add_div] using hsum

/-- `((1 - u)^b - 1) / u^γ → 0` as `u → 0⁺` for any `γ ∈ (0, 1)`. -/
lemma tendsto_one_sub_rpow_sub_one_div_rpow (b : ℝ) {γ : ℝ} (hγ1 : γ < 1) :
    Tendsto (fun u : ℝ => ((1 - u) ^ b - 1) / u ^ γ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hd : HasDerivAt (fun u : ℝ => (1 - u) ^ b) (-b) 0 := by
    have hsub : HasDerivAt (fun u : ℝ => 1 - u) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_sub (1 : ℝ)
    have hpow := hsub.rpow_const (p := b) (Or.inl (by norm_num : (1 : ℝ) - 0 ≠ 0))
    exact hpow.congr_deriv (by norm_num)
  have hsl : Tendsto (fun u : ℝ => ((1 - u) ^ b - 1) / u) (nhdsWithin 0 (Set.Ioi 0)) (nhds (-b)) := by
    have h := hd.tendsto_slope_zero_right
    simpa [smul_eq_mul, div_eq_inv_mul] using h
  have heq : (fun u : ℝ => ((1 - u) ^ b - 1) / u ^ γ) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      (fun u : ℝ => (((1 - u) ^ b - 1) / u) * u ^ (1 - γ)) := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu0 : 0 < u := hu
    rw [Real.rpow_sub hu0, Real.rpow_one]
    field_simp [hu0.ne']
  rw [tendsto_congr' heq]
  simpa using hsl.mul (tendsto_rpow_pos_nhdsGT_zero (by linarith : 0 < 1 - γ))

/-- Elementary Bernoulli upper bound: if `0 ≤ u`, `M * u ≤ 1/2`, then `(1 - u)^(-M) ≤ 1 + 2 * M * u`. -/
lemma inv_one_sub_pow_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) {M : ℕ}
    (hMu : (M : ℝ) * u ≤ 1 / 2) :
    ((1 - u) ^ M)⁻¹ ≤ 1 + 2 * (M : ℝ) * u := by
  have hbern : 1 - (M : ℝ) * u ≤ (1 - u) ^ M := by
    have := one_add_mul_le_pow (a := -u) (by linarith : (-2 : ℝ) ≤ -u) M
    simpa [sub_eq_add_neg, mul_neg] using this
  have hpos1 : 0 < 1 - (M : ℝ) * u := by linarith
  have hinv : ((1 - u) ^ M)⁻¹ ≤ (1 - (M : ℝ) * u)⁻¹ :=
    inv_anti₀ hpos1 hbern
  have hlin : (1 - (M : ℝ) * u)⁻¹ ≤ 1 + 2 * (M : ℝ) * u := by
    rw [inv_le_iff_one_le_mul₀' hpos1]
    have hMu0 : 0 ≤ (M : ℝ) * u := mul_nonneg (Nat.cast_nonneg M) hu0
    nlinarith
  exact hinv.trans hlin

/-- `(k * δ) ^ (δ / γ) → 1` as `δ → 0⁺` for any `k > 0, γ > 0`. -/
lemma tendsto_const_mul_rpow_div_nhdsGT_zero {k γ : ℝ} (hk : 0 < k) (hγ : 0 < γ) :
    Tendsto (fun δ : ℝ => (k * δ) ^ (δ / γ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hlog : Tendsto (fun δ : ℝ => δ * Real.log δ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have htop : Tendsto (fun t : ℝ => Real.log t / t) atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hinv : Tendsto (fun δ : ℝ => δ⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
      tendsto_inv_nhdsGT_zero
    have hcomp := (htop.comp hinv).neg
    rw [neg_zero] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    simp only [Function.comp_apply, Real.log_inv, div_inv_eq_mul]
    ring
  have hexp_arg : Tendsto (fun δ : ℝ => (δ / γ) * Real.log (k * δ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have heq : (fun δ : ℝ => (δ / γ) * Real.log (k * δ)) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        (fun δ : ℝ => (Real.log k / γ) * δ + (1 / γ) * (δ * Real.log δ)) := by
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      have hδ0 : 0 < δ := hδ
      rw [Real.log_mul hk.ne' hδ0.ne']
      ring
    rw [tendsto_congr' heq]
    have hid : Tendsto (fun δ : ℝ => δ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have h1 : Tendsto (fun δ : ℝ => (Real.log k / γ) * δ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using hid.const_mul (Real.log k / γ)
    have h2 : Tendsto (fun δ : ℝ => (1 / γ) * (δ * Real.log δ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using hlog.const_mul (1 / γ)
    simpa using h1.add h2
  have heq2 : (fun δ : ℝ => (k * δ) ^ (δ / γ)) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      (fun δ : ℝ => Real.exp ((δ / γ) * Real.log (k * δ))) := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hpos : 0 < k * δ := mul_pos hk hδ
    rw [Real.rpow_def_of_pos hpos, mul_comm]
  rw [tendsto_congr' heq2]
  have hcomp : Tendsto (fun δ : ℝ => Real.exp ((δ / γ) * Real.log (k * δ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.exp 0)) :=
    (Real.continuous_exp.tendsto 0).comp hexp_arg
  simpa using hcomp


/-! ## Section 4: The Inductive Invariant (with Shared Support Anchors) & `k = 1` Base Case -/

/-- Inductive invariant `GenInv k` for codimension `k ≥ 1`:
    `k + 2` rational-exponent terms with `3 * k` strictly increasing simple roots in `(0, 1)`,
    leading exponents `a1 < a2` with `a2 - a1 < 1/16` and opposite-sign coefficients, AND
    two anchor exponents `(s, 0)` and `(s + 1, 0)` that share two monomials with `x^D + y^D - 1`
    once shifted by `-s` and scaled by `D`. -/
structure GenInv (k : ℕ) where
  c1 : ℚ
  c2 : ℚ
  a1 : ℚ
  a2 : ℚ
  b1 : ℚ
  b2 : ℚ
  rest : List (ℚ × ℚ × ℚ)
  s : ℚ
  len_eq : rest.length + 2 = k + 2
  hc1 : c1 ≠ 0
  hc2 : c2 ≠ 0
  hrest_c : ∀ term ∈ rest, term.1 ≠ 0
  hopp : (c1 : ℝ) * (c2 : ℝ) < 0
  ha_lt : a1 < a2
  ha_gap : a2 - a1 < 1 / 16
  hrest_a : ∀ term ∈ rest, a2 < term.2.1
  hrest_nodup : (rest.map Prod.snd).Nodup
  hmem0 : (s, (0 : ℚ)) ∈ ((c1, a1, b1) :: (c2, a2, b2) :: rest).map Prod.snd
  hmem1 : (s + 1, (0 : ℚ)) ∈ ((c1, a1, b1) :: (c2, a2, b2) :: rest).map Prod.snd
  roots : Fin (3 * k) → ℝ
  roots_mono : StrictMono roots
  roots_pos : ∀ i, 0 < roots i
  roots_lt1 : ∀ i, roots i < 1
  roots_zero : ∀ i, evalGen ((c1, a1, b1) :: (c2, a2, b2) :: rest) (roots i) = 0
  roots_simple : ∀ i, derivGen ((c1, a1, b1) :: (c2, a2, b2) :: rest) (roots i) ≠ 0

def GenInv.terms {k : ℕ} (G : GenInv k) : List (ℚ × ℚ × ℚ) :=
  (G.c1, G.a1, G.b1) :: (G.c2, G.a2, G.b2) :: G.rest

lemma GenInv.terms_zero {k : ℕ} (G : GenInv k) (i : Fin (3 * k)) :
    evalGen G.terms (G.roots i) = 0 := G.roots_zero i

lemma GenInv.terms_simple {k : ℕ} (G : GenInv k) (i : Fin (3 * k)) :
    derivGen G.terms (G.roots i) ≠ 0 := G.roots_simple i

lemma GenInv.terms_nodup {k : ℕ} (G : GenInv k) : (G.terms.map Prod.snd).Nodup := by
  simp only [GenInv.terms, List.map_cons, List.nodup_cons, List.mem_cons, List.mem_map]
  refine ⟨?_, ?_, G.hrest_nodup⟩
  · rintro (h | ⟨term, ht, hterm⟩)
    · have := congrArg Prod.fst h; linarith [G.ha_lt]
    · have := congrArg Prod.fst hterm; linarith [G.ha_lt, G.hrest_a term ht]
  · rintro ⟨term, ht, hterm⟩
    have := congrArg Prod.fst hterm; linarith [G.hrest_a term ht]

/-- Base case `k = 1` (`B(2, 1) = 3`):
    `F_1(u) = -4/5 + u^(1/32) * (1 - u)^2 + (9/10) * u` has 3 simple roots in `(0, 1)`,
    leading exponent gap `1/32 < 1/16`, opposite-sign leading coefficients `(-4/5) * 1 < 0`,
    and shares both `(0, 0)` and `(1, 0)` with `u + (1 - u) - 1`! -/
noncomputable def baseCase : GenInv 1 := by
  let L : List (ℚ × ℚ × ℚ) := [(-4 / 5, 0, 0), (1, 1 / 32, 2), (9 / 10, 1, 0)]
  have hF : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      evalGen L u = -(4 : ℝ) / 5 + u ^ ((1 : ℝ) / 32) * (1 - u) ^ (2 : ℕ) + (9 : ℝ) / 10 * u := by
    intro u hu
    simp only [L, evalGen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Rat.cast_neg, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one,
      Real.rpow_zero, Real.rpow_one, Real.rpow_two, one_mul, mul_one, add_zero]
    ring
  have hD : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      derivGen L u = ((1 : ℝ) / 32) * u ^ (-(31 : ℝ) / 32) * (1 - u) ^ (2 : ℕ) -
        2 * u ^ ((1 : ℝ) / 32) * (1 - u) + (9 : ℝ) / 10 := by
    intro u hu
    simp only [L, derivGen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Rat.cast_neg, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one,
      Real.rpow_zero, Real.rpow_one, Real.rpow_two, zero_mul, one_mul, mul_one,
      sub_zero, zero_sub, add_zero, zero_add]
    have h1 : ((1 : ℝ) / 32 - 1) = -(31 : ℝ) / 32 := by ring
    have h2 : (2 : ℝ) - 1 = 1 := by ring
    have h3 : (1 : ℝ) - 1 = 0 := by ring
    rw [h1, h2, h3, Real.rpow_one, Real.rpow_zero]
    ring
  have hpow32 : ∀ t : ℝ, 0 < t → t < 1 →
      0 < t ^ (32 : ℕ) ∧ t ^ (32 : ℕ) < 1 ∧
      (t ^ (32 : ℕ)) ^ ((1 : ℝ) / 32) = t ∧
      (t ^ (32 : ℕ)) ^ (-(31 : ℝ) / 32) = (t ^ (31 : ℕ))⁻¹ := by
    intro t ht0 ht1
    refine ⟨pow_pos ht0 32, ?_, ?_, ?_⟩
    · have hlt := pow_lt_pow_left₀ ht1 ht0.le (by norm_num : 32 ≠ 0)
      simpa using hlt
    · rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; norm_num
    · rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
      have h31 : ((32 : ℕ) : ℝ) * (-(31 : ℝ) / 32) = -((31 : ℕ) : ℝ) := by norm_num
      rw [h31, Real.rpow_neg ht0.le, Real.rpow_natCast]
  have hFeval : ∀ t : ℝ, 0 < t → t < 1 →
      evalGen L (t ^ (32 : ℕ)) = -(4 : ℝ) / 5 + t * (1 - t ^ (32 : ℕ)) ^ (2 : ℕ) + (9 : ℝ) / 10 * t ^ (32 : ℕ) := by
    intro t ht0 ht1
    have ⟨hp, hl, h1, _⟩ := hpow32 t ht0 ht1
    rw [hF (t ^ (32 : ℕ)) ⟨hp, hl⟩, h1]
  -- Monotonicity bounds on derivGen L u for u ∈ [ta^32, tb^32]
  have hD_bounds : ∀ ta tb u : ℝ, 0 < ta → ta < tb → tb < 1 →
      ta ^ (32 : ℕ) ≤ u → u ≤ tb ^ (32 : ℕ) →
      ((1 : ℝ) / 32) * (tb ^ (31 : ℕ))⁻¹ * (1 - tb ^ (32 : ℕ)) ^ (2 : ℕ) -
        2 * tb * (1 - ta ^ (32 : ℕ)) + (9 : ℝ) / 10 ≤ derivGen L u ∧
      derivGen L u ≤
      ((1 : ℝ) / 32) * (ta ^ (31 : ℕ))⁻¹ * (1 - ta ^ (32 : ℕ)) ^ (2 : ℕ) -
        2 * ta * (1 - tb ^ (32 : ℕ)) + (9 : ℝ) / 10 := by
    intro ta tb u hta0 htab htb1 hlo hhi
    have ⟨hpa, _, hra1, hra31⟩ := hpow32 ta hta0 (lt_trans htab htb1)
    have ⟨hpb, hlb, hrb1, hrb31⟩ := hpow32 tb (lt_trans hta0 htab) htb1
    have hu0 : 0 < u := lt_of_lt_of_le hpa hlo
    have hu1 : u < 1 := lt_of_le_of_lt hhi hlb
    rw [hD u ⟨hu0, hu1⟩]
    have ht_lo : ta ≤ u ^ ((1 : ℝ) / 32) := by
      rw [← hra1]; exact Real.rpow_le_rpow hpa.le hlo (by norm_num)
    have ht_hi : u ^ ((1 : ℝ) / 32) ≤ tb := by
      rw [← hrb1]; exact Real.rpow_le_rpow hu0.le hhi (by norm_num)
    have hm31_lo : (tb ^ (31 : ℕ))⁻¹ ≤ u ^ (-(31 : ℝ) / 32) := by
      rw [← hrb31]; exact Real.rpow_le_rpow_of_nonpos hu0 hhi (by norm_num)
    have hm31_hi : u ^ (-(31 : ℝ) / 32) ≤ (ta ^ (31 : ℕ))⁻¹ := by
      rw [← hra31]; exact Real.rpow_le_rpow_of_nonpos hpa hlo (by norm_num)
    have h1mu_lo : 1 - tb ^ (32 : ℕ) ≤ 1 - u := by linarith
    have h1mu_hi : 1 - u ≤ 1 - ta ^ (32 : ℕ) := by linarith
    have hsq_lo : (1 - tb ^ (32 : ℕ)) ^ (2 : ℕ) ≤ (1 - u) ^ (2 : ℕ) :=
      pow_le_pow_left₀ (by linarith) h1mu_lo 2
    have hsq_hi : (1 - u) ^ (2 : ℕ) ≤ (1 - ta ^ (32 : ℕ)) ^ (2 : ℕ) :=
      pow_le_pow_left₀ (by linarith) h1mu_hi 2
    have hterm1_lo : (tb ^ (31 : ℕ))⁻¹ * (1 - tb ^ (32 : ℕ)) ^ (2 : ℕ) ≤
        u ^ (-(31 : ℝ) / 32) * (1 - u) ^ (2 : ℕ) :=
      mul_le_mul hm31_lo hsq_lo (by positivity) (by positivity)
    have hterm1_hi : u ^ (-(31 : ℝ) / 32) * (1 - u) ^ (2 : ℕ) ≤
        (ta ^ (31 : ℕ))⁻¹ * (1 - ta ^ (32 : ℕ)) ^ (2 : ℕ) :=
      mul_le_mul hm31_hi hsq_hi (by positivity) (by positivity)
    have hterm2_lo : ta * (1 - tb ^ (32 : ℕ)) ≤ u ^ ((1 : ℝ) / 32) * (1 - u) :=
      mul_le_mul ht_lo h1mu_lo (by linarith) (by positivity)
    have hterm2_hi : u ^ ((1 : ℝ) / 32) * (1 - u) ≤ tb * (1 - ta ^ (32 : ℕ)) :=
      mul_le_mul ht_hi h1mu_hi (by linarith) (by linarith)
    constructor <;> linarith
  -- Fast 3-digit squaring bounds for t^32 (no huge-integer norm_num!)
  have sq_le : ∀ {x a b : ℝ}, 0 ≤ a → a ≤ x → x ≤ b → a ^ 2 ≤ x ^ 2 ∧ x ^ 2 ≤ b ^ 2 := by
    intro x a b ha h1 h2
    exact ⟨pow_le_pow_left₀ ha h1 2, pow_le_pow_left₀ (le_trans ha h1) h2 2⟩
  have pow32_step : ∀ (t a2 b2 a4 b4 a8 b8 a16 b16 a32 b32 : ℝ),
      0 ≤ t → 0 ≤ a2 → a2 ≤ t ^ 2 → t ^ 2 ≤ b2 →
      0 ≤ a4 → a4 ≤ a2 ^ 2 → b2 ^ 2 ≤ b4 →
      0 ≤ a8 → a8 ≤ a4 ^ 2 → b4 ^ 2 ≤ b8 →
      0 ≤ a16 → a16 ≤ a8 ^ 2 → b8 ^ 2 ≤ b16 →
      0 ≤ a32 → a32 ≤ a16 ^ 2 → b16 ^ 2 ≤ b32 →
      a32 ≤ t ^ (32 : ℕ) ∧ t ^ (32 : ℕ) ≤ b32 := by
    intro t a2 b2 a4 b4 a8 b8 a16 b16 a32 b32 ht ha2 h2l h2u ha4 h4l h4u ha8 h8l h8u ha16 h16l h16u ha32 h32l h32u
    have s4 := sq_le ha2 h2l h2u
    have h4l' : a4 ≤ (t ^ 2) ^ 2 := le_trans h4l s4.1
    have h4u' : (t ^ 2) ^ 2 ≤ b4 := le_trans s4.2 h4u
    have s8 := sq_le ha4 h4l' h4u'
    have h8l' : a8 ≤ ((t ^ 2) ^ 2) ^ 2 := le_trans h8l s8.1
    have h8u' : ((t ^ 2) ^ 2) ^ 2 ≤ b8 := le_trans s8.2 h8u
    have s16 := sq_le ha8 h8l' h8u'
    have h16l' : a16 ≤ (((t ^ 2) ^ 2) ^ 2) ^ 2 := le_trans h16l s16.1
    have h16u' : (((t ^ 2) ^ 2) ^ 2) ^ 2 ≤ b16 := le_trans s16.2 h16u
    have s32 := sq_le ha16 h16l' h16u'
    have heq32 : ((((t ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 = t ^ (32 : ℕ) := by ring
    rw [heq32] at s32
    exact ⟨le_trans h32l s32.1, le_trans s32.2 h32u⟩
  have hu34 : (0 : ℝ) ≤ ((3 : ℝ) / 4) ^ (32 : ℕ) ∧ ((3 : ℝ) / 4) ^ (32 : ℕ) ≤ 1 / 1000 :=
    pow32_step (3 / 4) (281 / 500) (563 / 1000) (63 / 200) (317 / 1000) (99 / 1000) (101 / 1000)
      (9 / 1000) (11 / 1000) 0 (1 / 1000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hu78 : (13 : ℝ) / 1000 ≤ ((7 : ℝ) / 8) ^ (32 : ℕ) ∧ ((7 : ℝ) / 8) ^ (32 : ℕ) ≤ 3 / 200 :=
    pow32_step (7 / 8) (153 / 200) (383 / 500) (117 / 200) (587 / 1000) (171 / 500) (69 / 200)
      (29 / 250) (3 / 25) (13 / 1000) (3 / 200)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hu1516 : (61 : ℝ) / 500 ≤ ((15 : ℝ) / 16) ^ (32 : ℕ) ∧ ((15 : ℝ) / 16) ^ (32 : ℕ) ≤ 129 / 1000 :=
    pow32_step (15 / 16) (439 / 500) (879 / 1000) (77 / 100) (773 / 1000) (74 / 125) (299 / 500)
      (7 / 20) (179 / 500) (61 / 500) (129 / 1000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hu3132 : (177 : ℝ) / 500 ≤ ((31 : ℝ) / 32) ^ (32 : ℕ) ∧ ((31 : ℝ) / 32) ^ (32 : ℕ) ≤ 46 / 125 :=
    pow32_step (31 / 32) (469 / 500) (939 / 1000) (879 / 1000) (441 / 500) (193 / 250) (389 / 500)
      (119 / 200) (303 / 500) (177 / 500) (46 / 125)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hu127 : (769 : ℝ) / 1000 ≤ ((127 : ℝ) / 128) ^ (32 : ℕ) ∧ ((127 : ℝ) / 128) ^ (32 : ℕ) ≤ 793 / 1000 :=
    pow32_step (127 / 128) (123 / 125) (197 / 200) (121 / 125) (971 / 1000) (937 / 1000) (943 / 1000)
      (877 / 1000) (89 / 100) (769 / 1000) (793 / 1000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hu511 : (15 : ℝ) / 16 ≤ ((511 : ℝ) / 512) ^ (32 : ℕ) ∧ ((511 : ℝ) / 512) ^ (32 : ℕ) < 1 := by
    refine ⟨?_, (hpow32 (511 / 512) (by norm_num) (by norm_num)).2.1⟩
    have hb := one_add_mul_le_pow (a := -((1 : ℝ) / 512)) (by norm_num) 32
    have h1 : (1 : ℝ) + -(1 / 512) = 511 / 512 := by norm_num
    rw [h1] at hb; linarith
  -- Interval 1: [(3/4)^32, (7/8)^32], F < 0 to F > 0, F' > 0
  have h1a : evalGen L (((3 : ℝ) / 4) ^ (32 : ℕ)) < 0 := by
    rw [hFeval (3 / 4) (by norm_num) (by norm_num)]
    have hsq : (1 - ((3 : ℝ) / 4) ^ (32 : ℕ)) ^ (2 : ℕ) ≤ 1 := by nlinarith [hu34.1, hu34.2]
    nlinarith [hu34.2]
  have h1b : 0 < evalGen L (((7 : ℝ) / 8) ^ (32 : ℕ)) := by
    rw [hFeval (7 / 8) (by norm_num) (by norm_num)]
    have hsq : ((197 : ℝ) / 200) ^ (2 : ℕ) ≤ (1 - ((7 : ℝ) / 8) ^ (32 : ℕ)) ^ (2 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) (by linarith [hu78.2]) 2
    nlinarith [hu78.1]
  have hcont1 : ContinuousOn (evalGen L) (Set.Icc (((3 : ℝ) / 4) ^ (32 : ℕ)) (((7 : ℝ) / 8) ^ (32 : ℕ))) :=
    (continuousOn_evalGen L).mono (fun u hu => ⟨by linarith [hu.1, (hpow32 (3 / 4) (by norm_num) (by norm_num)).1],
      by linarith [hu.2, hu78.2]⟩)
  have hex0 : ∃ r ∈ Set.Icc (((3 : ℝ) / 4) ^ (32 : ℕ)) (((7 : ℝ) / 8) ^ (32 : ℕ)), evalGen L r = 0 :=
    intermediate_value_Icc (by linarith [hu34.2, hu78.1]) hcont1 ⟨h1a.le, h1b.le⟩
  -- Interval 2: [(15/16)^32, (31/32)^32], F > 0 to F < 0, F' < 0
  have h2a : 0 < evalGen L (((15 : ℝ) / 16) ^ (32 : ℕ)) := by
    rw [hFeval (15 / 16) (by norm_num) (by norm_num)]
    have hsq : ((871 : ℝ) / 1000) ^ (2 : ℕ) ≤ (1 - ((15 : ℝ) / 16) ^ (32 : ℕ)) ^ (2 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) (by linarith [hu1516.2]) 2
    nlinarith [hu1516.1]
  have h2b : evalGen L (((31 : ℝ) / 32) ^ (32 : ℕ)) < 0 := by
    rw [hFeval (31 / 32) (by norm_num) (by norm_num)]
    have hsq : (1 - ((31 : ℝ) / 32) ^ (32 : ℕ)) ^ (2 : ℕ) ≤ ((323 : ℝ) / 500) ^ (2 : ℕ) :=
      pow_le_pow_left₀ (by linarith [hu3132.2]) (by linarith [hu3132.1]) 2
    nlinarith [hu3132.2]
  have hcont2 : ContinuousOn (evalGen L) (Set.Icc (((15 : ℝ) / 16) ^ (32 : ℕ)) (((31 : ℝ) / 32) ^ (32 : ℕ))) :=
    (continuousOn_evalGen L).mono (fun u hu => ⟨by linarith [hu.1, hu1516.1], by linarith [hu.2, hu3132.2]⟩)
  have hex1 : ∃ r ∈ Set.Icc (((15 : ℝ) / 16) ^ (32 : ℕ)) (((31 : ℝ) / 32) ^ (32 : ℕ)), evalGen L r = 0 :=
    intermediate_value_Icc' (by linarith [hu1516.2, hu3132.1]) hcont2 ⟨h2b.le, h2a.le⟩
  -- Interval 3: [(127/128)^32, (511/512)^32], F < 0 to F > 0, F' > 0
  have h3a : evalGen L (((127 : ℝ) / 128) ^ (32 : ℕ)) < 0 := by
    rw [hFeval (127 / 128) (by norm_num) (by norm_num)]
    have hsq : (1 - ((127 : ℝ) / 128) ^ (32 : ℕ)) ^ (2 : ℕ) ≤ ((231 : ℝ) / 1000) ^ (2 : ℕ) :=
      pow_le_pow_left₀ (by linarith [hu127.2]) (by linarith [hu127.1]) 2
    nlinarith [hu127.2]
  have h3b : 0 < evalGen L (((511 : ℝ) / 512) ^ (32 : ℕ)) := by
    rw [hFeval (511 / 512) (by norm_num) (by norm_num)]
    have hsq : 0 ≤ (1 - ((511 : ℝ) / 512) ^ (32 : ℕ)) ^ (2 : ℕ) := sq_nonneg _
    nlinarith [hu511.1]
  have hcont3 : ContinuousOn (evalGen L) (Set.Icc (((127 : ℝ) / 128) ^ (32 : ℕ)) (((511 : ℝ) / 512) ^ (32 : ℕ))) :=
    (continuousOn_evalGen L).mono (fun u hu => ⟨by linarith [hu.1, hu127.1], by linarith [hu.2, hu511.2]⟩)
  have hex2 : ∃ r ∈ Set.Icc (((127 : ℝ) / 128) ^ (32 : ℕ)) (((511 : ℝ) / 512) ^ (32 : ℕ)), evalGen L r = 0 :=
    intermediate_value_Icc (by linarith [hu127.2, hu511.1]) hcont3 ⟨h3a.le, h3b.le⟩
  let r0 := Classical.choose hex0
  have hr0 : r0 ∈ Set.Icc (((3 : ℝ) / 4) ^ (32 : ℕ)) (((7 : ℝ) / 8) ^ (32 : ℕ)) ∧ evalGen L r0 = 0 := Classical.choose_spec hex0
  let r1 := Classical.choose hex1
  have hr1 : r1 ∈ Set.Icc (((15 : ℝ) / 16) ^ (32 : ℕ)) (((31 : ℝ) / 32) ^ (32 : ℕ)) ∧ evalGen L r1 = 0 := Classical.choose_spec hex1
  let r2 := Classical.choose hex2
  have hr2 : r2 ∈ Set.Icc (((127 : ℝ) / 128) ^ (32 : ℕ)) (((511 : ℝ) / 512) ^ (32 : ℕ)) ∧ evalGen L r2 = 0 := Classical.choose_spec hex2
  let rs3 : Fin 3 → ℝ
    | ⟨0, _⟩ => r0
    | ⟨1, _⟩ => r1
    | ⟨2, _⟩ => r2
  exact {
    c1 := -4 / 5
    c2 := 1
    a1 := 0
    a2 := 1 / 32
    b1 := 0
    b2 := 2
    rest := [(9 / 10, 1, 0)]
    s := 0
    len_eq := rfl
    hc1 := by norm_num
    hc2 := by norm_num
    hrest_c := by intro term ht; simp at ht; rw [ht]; norm_num
    hopp := by norm_num
    ha_lt := by norm_num
    ha_gap := by norm_num
    hrest_a := by intro term ht; simp at ht; rw [ht]; norm_num
    hrest_nodup := by simp
    hmem0 := by simp
    hmem1 := by simp
    roots := rs3
    roots_mono := by
      rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
      change i < j at hij
      match i, hi, j, hj with
      | 0, _, 1, _ => dsimp [rs3]; linarith [hr0.1.2, hr1.1.1, hu78.2, hu1516.1]
      | 0, _, 2, _ => dsimp [rs3]; linarith [hr0.1.2, hr2.1.1, hu78.2, hu127.1]
      | 1, _, 2, _ => dsimp [rs3]; linarith [hr1.1.2, hr2.1.1, hu3132.2, hu127.1]
      | 0, _, 0, _ | 1, _, 0, _ | 1, _, 1, _ | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ => omega
    roots_pos := by
      rintro ⟨i, hi⟩
      match i, hi with
      | 0, _ => dsimp [rs3]; linarith [hr0.1.1, (hpow32 (3 / 4) (by norm_num) (by norm_num)).1]
      | 1, _ => dsimp [rs3]; linarith [hr1.1.1, hu1516.1]
      | 2, _ => dsimp [rs3]; linarith [hr2.1.1, hu127.1]
    roots_lt1 := by
      rintro ⟨i, hi⟩
      match i, hi with
      | 0, _ => dsimp [rs3]; linarith [hr0.1.2, hu78.2]
      | 1, _ => dsimp [rs3]; linarith [hr1.1.2, hu3132.2]
      | 2, _ => dsimp [rs3]; linarith [hr2.1.2, hu511.2]
    roots_zero := by
      rintro ⟨i, hi⟩
      match i, hi with
      | 0, _ => exact hr0.2
      | 1, _ => exact hr1.2
      | 2, _ => exact hr2.2
    roots_simple := by
      rintro ⟨i, hi⟩
      match i, hi with
      | 0, _ =>
        dsimp [rs3]; change derivGen L r0 ≠ 0
        have hb := (hD_bounds (3 / 4) (7 / 8) r0 (by norm_num) (by norm_num) (by norm_num) hr0.1.1 hr0.1.2).1
        have hp31 : ((7 : ℝ) / 8) ^ (31 : ℕ) ≤ 3 / 175 := by
          have : ((7 : ℝ) / 8) * ((7 : ℝ) / 8) ^ (31 : ℕ) = ((7 : ℝ) / 8) ^ (32 : ℕ) := by ring
          linarith [hu78.2]
        have hinv : (175 : ℝ) / 3 ≤ (((7 : ℝ) / 8) ^ (31 : ℕ))⁻¹ := by
          have hpos31 : 0 < ((7 : ℝ) / 8) ^ (31 : ℕ) := by positivity
          calc (175 : ℝ) / 3 = ((3 : ℝ) / 175)⁻¹ := by norm_num
            _ ≤ (((7 : ℝ) / 8) ^ (31 : ℕ))⁻¹ := inv_anti₀ hpos31 hp31
        have hsq : ((197 : ℝ) / 200) ^ (2 : ℕ) ≤ (1 - ((7 : ℝ) / 8) ^ (32 : ℕ)) ^ (2 : ℕ) :=
          pow_le_pow_left₀ (by norm_num) (by linarith [hu78.2]) 2
        have hprod : ((175 : ℝ) / 3) * ((197 : ℝ) / 200) ^ (2 : ℕ) ≤
            (((7 : ℝ) / 8) ^ (31 : ℕ))⁻¹ * (1 - ((7 : ℝ) / 8) ^ (32 : ℕ)) ^ (2 : ℕ) :=
          mul_le_mul hinv hsq (by positivity) (by positivity)
        have h1m : 1 - ((3 : ℝ) / 4) ^ (32 : ℕ) ≤ 1 := by linarith [hu34.1]
        have hgt : (0 : ℝ) < derivGen L r0 := by linarith
        exact hgt.ne'
      | 1, _ =>
        dsimp [rs3]; change derivGen L r1 ≠ 0
        have hb := (hD_bounds (15 / 16) (31 / 32) r1 (by norm_num) (by norm_num) (by norm_num) hr1.1.1 hr1.1.2).2
        have hp31 : (13 : ℝ) / 100 ≤ ((15 : ℝ) / 16) ^ (31 : ℕ) := by
          have : ((15 : ℝ) / 16) * ((15 : ℝ) / 16) ^ (31 : ℕ) = ((15 : ℝ) / 16) ^ (32 : ℕ) := by ring
          linarith [hu1516.1]
        have hinv : (((15 : ℝ) / 16) ^ (31 : ℕ))⁻¹ ≤ 100 / 13 := by
          calc (((15 : ℝ) / 16) ^ (31 : ℕ))⁻¹ ≤ ((13 : ℝ) / 100)⁻¹ := inv_anti₀ (by norm_num) hp31
            _ = (100 : ℝ) / 13 := by norm_num
        have hsq : (1 - ((15 : ℝ) / 16) ^ (32 : ℕ)) ^ (2 : ℕ) ≤ ((439 : ℝ) / 500) ^ (2 : ℕ) :=
          pow_le_pow_left₀ (by linarith [hu1516.2]) (by linarith [hu1516.1]) 2
        have hprod : (((15 : ℝ) / 16) ^ (31 : ℕ))⁻¹ * (1 - ((15 : ℝ) / 16) ^ (32 : ℕ)) ^ (2 : ℕ) ≤
            ((100 : ℝ) / 13) * ((439 : ℝ) / 500) ^ (2 : ℕ) :=
          mul_le_mul hinv hsq (by positivity) (by positivity)
        have h1m : (79 : ℝ) / 125 ≤ 1 - ((31 : ℝ) / 32) ^ (32 : ℕ) := by linarith [hu3132.2]
        have hlt : derivGen L r1 < 0 := by linarith
        exact hlt.ne
      | 2, _ =>
        dsimp [rs3]; change derivGen L r2 ≠ 0
        have hb := (hD_bounds (127 / 128) (511 / 512) r2 (by norm_num) (by norm_num) (by norm_num) hr2.1.1 hr2.1.2).1
        have hnonneg : (0 : ℝ) ≤ ((1 : ℝ) / 32) * (((511 : ℝ) / 512) ^ (31 : ℕ))⁻¹ * (1 - ((511 : ℝ) / 512) ^ (32 : ℕ)) ^ (2 : ℕ) := by positivity
        have h1m : 1 - ((127 : ℝ) / 128) ^ (32 : ℕ) ≤ 231 / 1000 := by linarith [hu127.1]
        have hgt : (0 : ℝ) < derivGen L r2 := by linarith
        exact hgt.ne'
  }

/-- Helper: persistence of `R` isolated simple roots of `G` under small `C¹` perturbation on `[uC, 1)`. -/
lemma persist_simple_roots {R : ℕ} {G G' : ℝ → ℝ} {uC : ℝ} (huC0 : 0 < uC)
    (roots : Fin R → ℝ) (hmono : StrictMono roots)
    (hgt : ∀ k, uC < roots k) (hlt : ∀ k, roots k < 1)
    (hzero : ∀ k, G (roots k) = 0) (hsimple : ∀ k, G' (roots k) ≠ 0)
    (hderivG : ∀ u ∈ Set.Ioo 0 1, HasDerivAt G (G' u) u)
    (hcontG' : ContinuousOn G' (Set.Ioo 0 1)) :
    ∃ (a b : Fin R → ℝ) (ε : ℝ),
      0 < ε ∧
      (∀ k, uC < a k ∧ a k < roots k ∧ roots k < b k ∧ b k < 1) ∧
      (∀ i j : Fin R, i < j → b i < a j) ∧
      (∀ (F F' : ℝ → ℝ),
        (∀ u ∈ Set.Ioo 0 1, HasDerivAt F (F' u) u) →
        (∀ u ∈ Set.Ico uC 1, |F u - G u| < ε ∧ |F' u - G' u| < ε) →
        ∃ new_roots : Fin R → ℝ,
          (∀ k, a k < new_roots k ∧ new_roots k < b k ∧ F (new_roots k) = 0 ∧ F' (new_roots k) ≠ 0)) := by
  -- Around each simple root r_k, pick small radius η_k so [r_k - η_k, r_k + η_k] are pairwise disjoint
  -- inside (uC, 1), |G'| >= m_k > 0 on [r_k - η_k, r_k + η_k], and G(r_k - η_k), G(r_k + η_k) have opposite signs!
  have hsingle : ∀ k : Fin R, ∃ η : ℝ, 0 < η ∧
      uC < roots k - η ∧ roots k + η < 1 ∧
      (∀ j : Fin R, j ≠ k → η < |roots j - roots k| / 3) ∧
      (0 < |G (roots k - η)| ∧ 0 < |G (roots k + η)| ∧
       G (roots k - η) * G (roots k + η) < 0) ∧
      (∃ m : ℝ, 0 < m ∧ ∀ u ∈ Set.Icc (roots k - η) (roots k + η), m ≤ |G' u|) := by
    intro k
    set rk := roots k
    have hrk : rk ∈ Set.Ioo 0 1 := ⟨lt_trans huC0 (hgt k), hlt k⟩
    have hne : 0 < |G' rk| := abs_pos.mpr (hsimple k)
    -- By continuity of G' at rk, |G' u| >= |G' rk|/2 on (rk - δ1, rk + δ1)
    have hcont_at : ContinuousAt G' rk := hcontG'.continuousAt (isOpen_Ioo.mem_nhds hrk)
    have hnear := (Metric.continuousAt_iff.mp hcont_at) (|G' rk| / 2) (by linarith)
    obtain ⟨δ1, hδ1_pos, hδ1⟩ := hnear
    -- Separation from other roots
    let sep : ℝ := if h : (Finset.univ.erase k).Nonempty then
      ((Finset.univ.erase k).image (fun j => |roots j - rk| / 3)).min' (h.image _)
      else 1
    have hsep_pos : 0 < sep := by
      dsimp [sep]
      split_ifs with h
      · rw [Finset.lt_min'_iff]
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
        have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
        have hne' : roots j - rk ≠ 0 := sub_ne_zero.mpr (hmono.injective.ne hjk)
        positivity
      · norm_num
    let η : ℝ := min (min ((rk - uC) / 2) ((1 - rk) / 2)) (min (δ1 / 2) (sep / 2))
    have hη_pos : 0 < η := by
      have : 0 < rk - uC := sub_pos.mpr (hgt k)
      have : 0 < 1 - rk := sub_pos.mpr (hlt k)
      positivity
    have hη_uC : uC < rk - η := by
      have : η ≤ (rk - uC) / 2 := (min_le_left _ _).trans (min_le_left _ _)
      linarith [hgt k]
    have hη_1 : rk + η < 1 := by
      have : η ≤ (1 - rk) / 2 := (min_le_left _ _).trans (min_le_right _ _)
      linarith [hlt k]
    have hη_δ1 : η < δ1 := by
      have : η ≤ δ1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    have hη_sep : ∀ j : Fin R, j ≠ k → η < |roots j - rk| / 3 := by
      intro j hjk
      have hne_s : (Finset.univ.erase k).Nonempty := ⟨j, Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩⟩
      have hle : sep ≤ |roots j - rk| / 3 := by
        dsimp [sep]; rw [dif_pos hne_s]
        exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩))
      have hηs : η ≤ sep / 2 := (min_le_right _ _).trans (min_le_right _ _)
      linarith
    -- On [rk - η, rk + η], G' keeps the same sign as G' rk and |G' u| >= |G' rk|/2!
    have hG'_bound : ∀ u ∈ Set.Icc (rk - η) (rk + η), |G' rk| / 2 ≤ |G' u| ∧
        (0 < G' rk → 0 < G' u) ∧ (G' rk < 0 → G' u < 0) := by
      intro u hu
      have hdist : dist u rk < δ1 := by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hu.1, hu.2]
      have hd := hδ1 hdist
      rw [Real.dist_eq] at hd
      refine ⟨?_, ?_, ?_⟩
      · have := abs_sub_abs_le_abs_sub (G' rk) (G' u)
        rw [abs_sub_comm] at hd
        linarith
      · intro hp
        rw [abs_of_pos hp] at hd
        linarith [(abs_lt.mp hd).1]
      · intro hn
        rw [abs_of_neg hn] at hd
        linarith [(abs_lt.mp hd).2]
    -- By MVT on [rk - η, rk] and [rk, rk + η], G(rk - η) and G(rk + η) have strictly opposite signs!
    have hG_signs : 0 < |G (rk - η)| ∧ 0 < |G (rk + η)| ∧ G (rk - η) * G (rk + η) < 0 := by
      have hcontL : ContinuousOn G (Set.Icc (rk - η) rk) := fun u hu =>
        (hderivG u ⟨by linarith [hu.1, hη_uC, huC0], by linarith [hu.2, hlt k]⟩).continuousAt.continuousWithinAt
      have hdiffL : DifferentiableOn ℝ G (Set.Ioo (rk - η) rk) := fun u hu =>
        (hderivG u ⟨by linarith [hu.1, hη_uC, huC0], by linarith [hu.2, hlt k]⟩).differentiableAt.differentiableWithinAt
      obtain ⟨cL, hcL, hEqL⟩ := exists_deriv_eq_slope G (by linarith : rk - η < rk) hcontL hdiffL
      have hderivL : deriv G cL = G' cL :=
        (hderivG cL ⟨by linarith [hcL.1, hη_uC, huC0], by linarith [hcL.2, hlt k]⟩).deriv
      rw [hderivL, hzero k] at hEqL
      have hGL : G (rk - η) = -η * G' cL := by
        have hne_η : rk - (rk - η) ≠ 0 := by linarith
        have := (eq_div_iff hne_η).mp hEqL
        linarith
      have hcontR : ContinuousOn G (Set.Icc rk (rk + η)) := fun u hu =>
        (hderivG u ⟨by linarith [hu.1, hgt k, huC0], by linarith [hu.2, hη_1]⟩).continuousAt.continuousWithinAt
      have hdiffR : DifferentiableOn ℝ G (Set.Ioo rk (rk + η)) := fun u hu =>
        (hderivG u ⟨by linarith [hu.1, hgt k, huC0], by linarith [hu.2, hη_1]⟩).differentiableAt.differentiableWithinAt
      obtain ⟨cR, hcR, hEqR⟩ := exists_deriv_eq_slope G (by linarith : rk < rk + η) hcontR hdiffR
      have hderivR : deriv G cR = G' cR :=
        (hderivG cR ⟨by linarith [hcR.1, hgt k, huC0], by linarith [hcR.2, hη_1]⟩).deriv
      rw [hderivR, hzero k] at hEqR
      have hGR : G (rk + η) = η * G' cR := by
        have hne_η : rk + η - rk ≠ 0 := by linarith
        have := (eq_div_iff hne_η).mp hEqR
        linarith
      have hL_in : cL ∈ Set.Icc (rk - η) (rk + η) := ⟨hcL.1.le, by linarith [hcL.2]⟩
      have hR_in : cR ∈ Set.Icc (rk - η) (rk + η) := ⟨by linarith [hcR.1], hcR.2.le⟩
      rcases lt_or_gt_of_ne (hsimple k) with hneg | hpos
      · have h1 := (hG'_bound cL hL_in).2.2 hneg
        have h2 := (hG'_bound cR hR_in).2.2 hneg
        rw [hGL, hGR]
        refine ⟨abs_pos.mpr (mul_ne_zero (neg_ne_zero.mpr hη_pos.ne') h1.ne),
          abs_pos.mpr (mul_ne_zero hη_pos.ne' h2.ne), ?_⟩
        have hmul_pos : 0 < G' cL * G' cR := mul_pos_of_neg_of_neg h1 h2
        have hsq_pos : 0 < η * η := mul_pos hη_pos hη_pos
        nlinarith [mul_pos hsq_pos hmul_pos]
      · have h1 := (hG'_bound cL hL_in).2.1 hpos
        have h2 := (hG'_bound cR hR_in).2.1 hpos
        rw [hGL, hGR]
        refine ⟨abs_pos.mpr (mul_ne_zero (neg_ne_zero.mpr hη_pos.ne') h1.ne'),
          abs_pos.mpr (mul_ne_zero hη_pos.ne' h2.ne'), ?_⟩
        have hmul_pos : 0 < G' cL * G' cR := mul_pos h1 h2
        have hsq_pos : 0 < η * η := mul_pos hη_pos hη_pos
        nlinarith [mul_pos hsq_pos hmul_pos]
    exact ⟨η, hη_pos, hη_uC, hη_1, hη_sep, hG_signs, |G' rk| / 2, by linarith,
      fun u hu => (hG'_bound u hu).1⟩
  choose η hη_pos hη_uC hη_1 hη_sep hG_signs m hm_pos hm_bound using hsingle
  let a : Fin R → ℝ := fun k => roots k - η k
  let b : Fin R → ℝ := fun k => roots k + η k
  let ε : ℝ := if h : (Finset.univ : Finset (Fin R)).Nonempty then
    (Finset.univ.image (fun k => min (min (|G (a k)|) (|G (b k)|)) (m k))).min' (h.image _) / 2
    else 1
  have hε_pos : 0 < ε := by
    dsimp [ε]
    split_ifs with h
    · apply half_pos
      rw [Finset.lt_min'_iff]
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
      exact lt_min (lt_min (hG_signs k).1 (hG_signs k).2.1) (hm_pos k)
    · norm_num
  refine ⟨a, b, ε, hε_pos, ?_, ?_, ?_⟩
  · intro k; exact ⟨hη_uC k, by linarith [hη_pos k], by linarith [hη_pos k], hη_1 k⟩
  · intro i j hij
    have hlt_r : roots i < roots j := hmono hij
    have h1 := hη_sep i j hij.ne'
    have h2 := hη_sep j i hij.ne
    rw [abs_of_pos (sub_pos.mpr hlt_r)] at h1
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt_r)] at h2
    dsimp [a, b]
    linarith
  · intro F F' hderivF hclose
    have hex_k : ∀ k : Fin R, ∃ r, a k < r ∧ r < b k ∧ F r = 0 ∧ F' r ≠ 0 := by
      intro k
      have hne_u : (Finset.univ : Finset (Fin R)).Nonempty := ⟨k, Finset.mem_univ k⟩
      have hε_le : ε < min (min (|G (a k)|) (|G (b k)|)) (m k) := by
        have hle : (Finset.univ.image (fun j => min (min (|G (a j)|) (|G (b j)|)) (m j))).min' (hne_u.image _) ≤
            min (min (|G (a k)|) (|G (b k)|)) (m k) :=
          Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
        have hpos_m : 0 < min (min (|G (a k)|) (|G (b k)|)) (m k) :=
          lt_min (lt_min (hG_signs k).1 (hG_signs k).2.1) (hm_pos k)
        dsimp [ε]; rw [dif_pos hne_u]
        linarith
      have hε_Ga : ε < |G (a k)| := lt_of_lt_of_le hε_le ((min_le_left _ _).trans (min_le_left _ _))
      have hε_Gb : ε < |G (b k)| := lt_of_lt_of_le hε_le ((min_le_left _ _).trans (min_le_right _ _))
      have hε_mk : ε < m k := lt_of_lt_of_le hε_le (min_le_right _ _)
      have hFa := (hclose (a k) ⟨(hη_uC k).le, by linarith [hη_pos k, hη_1 k]⟩).1
      have hFb := (hclose (b k) ⟨by linarith [hη_uC k, hη_pos k], hη_1 k⟩).1
      have hcontF : ContinuousOn F (Set.Icc (a k) (b k)) := fun u hu =>
        (hderivF u ⟨by linarith [hu.1, hη_uC k, huC0], by linarith [hu.2, hη_1 k]⟩).continuousAt.continuousWithinAt
      have hroot : ∃ r, a k < r ∧ r < b k ∧ F r = 0 := by
        have hab : a k < b k := by dsimp [a, b]; linarith [hη_pos k]
        rcases lt_or_gt_of_ne (abs_pos.mp (hG_signs k).1) with hGa_n | hGa_p
        · have hGb_p : 0 < G (b k) := by
            by_contra h; push Not at h
            have hle : 0 ≤ G (a k) * G (b k) := mul_nonneg_of_nonpos_of_nonpos hGa_n.le h
            linarith [(hG_signs k).2.2]
          have hFa_n : F (a k) < 0 := by
            rw [abs_of_neg hGa_n] at hε_Ga
            linarith [(abs_lt.mp hFa).2]
          have hFb_p : 0 < F (b k) := by
            rw [abs_of_pos hGb_p] at hε_Gb
            linarith [(abs_lt.mp hFb).1]
          obtain ⟨r, ⟨hr1, hr2⟩, hFr⟩ := intermediate_value_Icc hab.le hcontF ⟨hFa_n.le, hFb_p.le⟩
          exact ⟨r, lt_of_le_of_ne hr1 (fun h => by subst h; linarith),
            lt_of_le_of_ne hr2 (fun h => by subst h; linarith), hFr⟩
        · have hGb_n : G (b k) < 0 := by
            by_contra h; push Not at h
            have hle : 0 ≤ G (a k) * G (b k) := mul_nonneg hGa_p.le h
            linarith [(hG_signs k).2.2]
          have hFa_p : 0 < F (a k) := by
            rw [abs_of_pos hGa_p] at hε_Ga
            linarith [(abs_lt.mp hFa).1]
          have hFb_n : F (b k) < 0 := by
            rw [abs_of_neg hGb_n] at hε_Gb
            linarith [(abs_lt.mp hFb).2]
          obtain ⟨r, ⟨hr1, hr2⟩, hFr⟩ := intermediate_value_Icc' hab.le hcontF ⟨hFb_n.le, hFa_p.le⟩
          exact ⟨r, lt_of_le_of_ne hr1 (fun h => by subst h; linarith),
            lt_of_le_of_ne hr2 (fun h => by subst h; linarith), hFr⟩
      obtain ⟨r, hr1, hr2, hFr⟩ := hroot
      have hr_in : r ∈ Set.Icc (a k) (b k) := ⟨hr1.le, hr2.le⟩
      have hG'_r : m k ≤ |G' r| := hm_bound k r hr_in
      have hF'_close := (hclose r ⟨by linarith [hη_uC k, hr1], by linarith [hr2, hη_1 k]⟩).2
      have hF'_ne : F' r ≠ 0 := by
        intro h0
        rw [h0, zero_sub, abs_neg] at hF'_close
        linarith
      exact ⟨r, hr1, hr2, hFr, hF'_ne⟩
    choose nr hnr using hex_k
    exact ⟨nr, hnr⟩


set_option maxHeartbeats 6000000 in
/-- **The Inductive `+3` Boundary-Pole Insertion Step (Codimension `m → m + 1`):**
    Given `I : GenInv m` (`m ≥ 1`), proves existence of `I' : GenInv (m + 1)` with `3` additional
    simple roots in `(0, 1)` AND preserves the two shared-monomial anchors `(s', 0)` and `(s' + 1, 0)`. -/
theorem stepInsert_switchable {m : ℕ} (hm : 1 ≤ m) (I : GenInv m) :
    ∃ I' : GenInv (m + 1),
      I'.b1 ≠ 0 ∧ I'.b1 ≠ 1 ∧
      (∀ r : Fin (3 * m), evalGen I'.terms.tail (I.roots r) = 0 ∧
        derivGen I'.terms.tail (I.roots r) ≠ 0) := by
  -- 1. Normalize sign and shift u-exponents by -I.a1 so leading two terms are:
  --      c1' * (1 - u)^b1 - c2' * u^γ * (1 - u)^b2 + rest'
  --    with c1' = |I.c1| > 0, c2' = |I.c2| > 0, γ = I.a2 - I.a1 ∈ (0, 1/16).
  let sgn : ℚ := if 0 < I.c1 then 1 else -1
  have hsgn_ne : sgn ≠ 0 := by dsimp [sgn]; split_ifs <;> norm_num
  have hsgn_c1_pos : (0 : ℝ) < (sgn * I.c1 : ℚ) := by
    dsimp [sgn]; split_ifs with h
    · simp; exact_mod_cast h
    · push Not at h
      have hlt : I.c1 < 0 := lt_of_le_of_ne h I.hc1
      have hlt_r : (I.c1 : ℝ) < 0 := by exact_mod_cast hlt
      simp only [neg_one_mul, Rat.cast_neg]
      linarith
  have hsgn_c2_neg : ((sgn * I.c2 : ℚ) : ℝ) < 0 := by
    have hmul : ((sgn * I.c1 : ℚ) : ℝ) * ((sgn * I.c2 : ℚ) : ℝ) = (I.c1 : ℝ) * (I.c2 : ℝ) := by
      dsimp [sgn]; split_ifs <;> push_cast <;> ring
    nlinarith [I.hopp]
  let c1' : ℚ := sgn * I.c1
  let c2' : ℚ := sgn * I.c2
  let γq : ℚ := I.a2 - I.a1
  let rest' : List (ℚ × ℚ × ℚ) := shiftScale sgn I.a1 I.rest
  let L0 : List (ℚ × ℚ × ℚ) := (c1', 0, I.b1) :: (c2', γq, I.b2) :: rest'
  have hL0_eq : L0 = shiftScale sgn I.a1 I.terms := by
    simp [L0, GenInv.terms, shiftScale, c1', c2', γq, rest']
  -- Set shorthand positive real constants C1 = c1', C2 = -c2', γ = γq, A = γ * C2 / C1!
  let C1 : ℝ := (c1' : ℝ)
  let C2 : ℝ := -(c2' : ℝ)
  let γ : ℝ := (γq : ℝ)
  have hC1 : 0 < C1 := hsgn_c1_pos
  have hC2 : 0 < C2 := neg_pos.mpr hsgn_c2_neg
  have hγ0 : 0 < γ := by
    dsimp [γ, γq]; exact_mod_cast sub_pos.mpr I.ha_lt
  have hγ16 : γ < 1 / 16 := by
    have hq : γq < (1 / 16 : ℚ) := I.ha_gap
    have hr : (γq : ℝ) < ((1 / 16 : ℚ) : ℝ) := by exact_mod_cast hq
    simpa [γ] using hr
  let A : ℝ := γ * C2 / C1
  have hA : 0 < A := by positivity
  -- Verify G(u) = evalGen L0 u inherits all R = 3*m simple roots of I!
  let R := 3 * m
  have hR_pos : 0 < R := by omega
  have hG_zero : ∀ k : Fin R, evalGen L0 (I.roots k) = 0 := by
    intro k
    rw [hL0_eq, evalGen_shiftScale sgn I.a1 I.terms (I.roots_pos k), I.terms_zero k, mul_zero]
  have hG_simple : ∀ k : Fin R, derivGen L0 (I.roots k) ≠ 0 := by
    intro k
    have hu0 := I.roots_pos k
    have hu1 := I.roots_lt1 k
    have hd1 := hasDerivAt_evalGen L0 hu0 hu1
    have hfun : evalGen L0 =ᶠ[nhds (I.roots k)]
        (fun u => (sgn : ℝ) * u ^ (-(I.a1 : ℝ)) * evalGen I.terms u) := by
      filter_upwards [Ioi_mem_nhds hu0] with u hu
      rw [hL0_eq, evalGen_shiftScale sgn I.a1 I.terms hu]
    have hd2 : HasDerivAt (fun u => (sgn : ℝ) * u ^ (-(I.a1 : ℝ)) * evalGen I.terms u)
        ((sgn : ℝ) * (I.roots k) ^ (-(I.a1 : ℝ)) * derivGen I.terms (I.roots k)) (I.roots k) := by
      have hp : HasDerivAt (fun u : ℝ => (sgn : ℝ) * u ^ (-(I.a1 : ℝ)))
          ((sgn : ℝ) * (-(I.a1 : ℝ) * (I.roots k) ^ (-(I.a1 : ℝ) - 1))) (I.roots k) :=
        (Real.hasDerivAt_rpow_const (Or.inl hu0.ne')).const_mul _
      have hm := hp.mul (hasDerivAt_evalGen I.terms hu0 hu1)
      rw [I.terms_zero k, mul_zero, zero_add] at hm
      exact hm
    have heq_d := (hd1.congr_of_eventuallyEq hfun.symm).unique hd2
    rw [heq_d]
    have hsgn_r : (sgn : ℝ) ≠ 0 := by exact_mod_cast hsgn_ne
    have hpow_ne : (I.roots k) ^ (-(I.a1 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hu0 _).ne'
    exact mul_ne_zero (mul_ne_zero hsgn_r hpow_ne) (I.terms_simple k)
  -- Check rest' u-exponents > γ
  have hrest'_a : ∀ term ∈ rest', γ < (term.2.1 : ℝ) := by
    intro term ht
    rcases List.mem_map.mp ht with ⟨orig, horig, rfl⟩
    have := I.hrest_a orig horig
    dsimp [γ, γq]
    push_cast
    exact_mod_cast (by linarith : I.a2 - I.a1 < orig.2.1 - I.a1)
  -- 2. Asymptotics of G = evalGen L0 and G' = derivGen L0 as u → 0⁺!
  have hG_asymp : Tendsto (fun u : ℝ => (evalGen L0 u - C1) / u ^ γ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-C2)) := by
    have heq : (fun u : ℝ => (evalGen L0 u - C1) / u ^ γ) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        (fun u : ℝ => C1 * (((1 - u) ^ (I.b1 : ℝ) - 1) / u ^ γ) +
          (-C2) * (1 - u) ^ (I.b2 : ℝ) + evalGen rest' u / u ^ γ) := by
      filter_upwards [self_mem_nhdsWithin] with u hu
      have hu0 : 0 < u := hu
      have hp0 : u ^ (0 : ℝ) = 1 := Real.rpow_zero u
      have hupos : (u ^ γ) ≠ 0 := (Real.rpow_pos_of_pos hu0 _).ne'
      simp only [L0, evalGen, List.map_cons, List.sum_cons, Rat.cast_zero, hp0, mul_one]
      have hc2e : (c2' : ℝ) = -C2 := by dsimp [C2]; ring
      rw [hc2e]
      field_simp [hupos]
      dsimp [C1, γ]
      ring
    rw [tendsto_congr' heq]
    have h1 := (tendsto_one_sub_rpow_sub_one_div_rpow (I.b1 : ℝ) (by linarith : γ < 1)).const_mul C1
    have h2 := (tendsto_one_sub_rpow_nhdsGT_zero (I.b2 : ℝ)).const_mul (-C2)
    have h3 := tendsto_rest_div_rpow rest' hrest'_a
    simpa using (h1.add h2).add h3
  have hG'_asymp : Tendsto (fun u : ℝ => derivGen L0 u / u ^ (γ - 1))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-γ * C2)) := by
    have heq : (fun u : ℝ => derivGen L0 u / u ^ (γ - 1)) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        (fun u : ℝ => (-C1 * (I.b1 : ℝ)) * (1 - u) ^ ((I.b1 : ℝ) - 1) * u ^ (1 - γ) +
          (-C2) * (γ * (1 - u) ^ (I.b2 : ℝ) - (I.b2 : ℝ) * u * (1 - u) ^ ((I.b2 : ℝ) - 1)) +
          derivGen rest' u / u ^ (γ - 1)) := by
      filter_upwards [self_mem_nhdsWithin] with u hu
      have hu0 : 0 < u := hu
      have hp0 : u ^ (0 : ℝ) = 1 := Real.rpow_zero u
      have hupos : (u ^ (γ - 1)) ≠ 0 := (Real.rpow_pos_of_pos hu0 _).ne'
      have h1div : (1 : ℝ) / u ^ (γ - 1) = u ^ (1 - γ) := by
        rw [one_div, ← Real.rpow_neg hu0.le]; congr 1; ring
      have hug : u ^ γ / u ^ (γ - 1) = u := by
        rw [← Real.rpow_sub hu0]; simp
      have hL0d : derivGen L0 u = (c1' : ℝ) * -((I.b1 : ℝ) * (1 - u) ^ ((I.b1 : ℝ) - 1)) +
          ((c2' : ℝ) * ((γq : ℝ) * u ^ ((γq : ℝ) - 1) * (1 - u) ^ (I.b2 : ℝ) -
            (I.b2 : ℝ) * u ^ (γq : ℝ) * (1 - u) ^ ((I.b2 : ℝ) - 1)) +
           derivGen rest' u) := by
        simp only [L0, derivGen, List.map_cons, List.sum_cons, Rat.cast_zero, zero_mul, zero_sub, hp0, mul_one]
      rw [hL0d]
      have hc2e : (c2' : ℝ) = -C2 := by dsimp [C2]; ring
      rw [hc2e]
      dsimp only [C1, γ] at hupos h1div hug ⊢
      calc ((c1' : ℝ) * -((I.b1 : ℝ) * (1 - u) ^ ((I.b1 : ℝ) - 1)) +
              (-C2 * ((γq : ℝ) * u ^ ((γq : ℝ) - 1) * (1 - u) ^ (I.b2 : ℝ) -
                (I.b2 : ℝ) * u ^ (γq : ℝ) * (1 - u) ^ ((I.b2 : ℝ) - 1)) +
               derivGen rest' u)) / u ^ ((γq : ℝ) - 1)
          = (-(c1' : ℝ) * (I.b1 : ℝ)) * (1 - u) ^ ((I.b1 : ℝ) - 1) * (1 / u ^ ((γq : ℝ) - 1)) +
            (-C2) * ((γq : ℝ) * (u ^ ((γq : ℝ) - 1) / u ^ ((γq : ℝ) - 1)) * (1 - u) ^ (I.b2 : ℝ) -
              (I.b2 : ℝ) * (u ^ (γq : ℝ) / u ^ ((γq : ℝ) - 1)) * (1 - u) ^ ((I.b2 : ℝ) - 1)) +
            derivGen rest' u / u ^ ((γq : ℝ) - 1) := by ring
        _ = _ := by rw [h1div, div_self hupos, hug]; ring
    rw [tendsto_congr' heq]
    have h1 : Tendsto (fun u : ℝ => (-C1 * (I.b1 : ℝ)) * (1 - u) ^ ((I.b1 : ℝ) - 1) * u ^ (1 - γ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have ha := (tendsto_one_sub_rpow_nhdsGT_zero ((I.b1 : ℝ) - 1)).const_mul (-C1 * (I.b1 : ℝ))
      have hb := tendsto_rpow_pos_nhdsGT_zero (by linarith : 0 < 1 - γ)
      simpa using ha.mul hb
    have h2 : Tendsto (fun u : ℝ =>
        (-C2) * (γ * (1 - u) ^ (I.b2 : ℝ) - (I.b2 : ℝ) * u * (1 - u) ^ ((I.b2 : ℝ) - 1)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (-γ * C2)) := by
      have ha := (tendsto_one_sub_rpow_nhdsGT_zero (I.b2 : ℝ)).const_mul γ
      have hid : Tendsto (fun u : ℝ => u) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have hb : Tendsto (fun u : ℝ => (I.b2 : ℝ) * u * (1 - u) ^ ((I.b2 : ℝ) - 1))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        simpa using (hid.const_mul (I.b2 : ℝ)).mul (tendsto_one_sub_rpow_nhdsGT_zero ((I.b2 : ℝ) - 1))
      have hsub := (ha.sub hb).const_mul (-C2)
      convert hsub using 1; ring
    have h3 := tendsto_derivRest_div_rpow rest' hrest'_a
    simpa using (h1.add h2).add h3
  -- 3. Pick uC ∈ (0, min(1/2, r_0)) where G and G' obey clean two-sided asymptotic bounds!
  have huC_ex : ∃ uC : ℝ, 0 < uC ∧ uC < 1 / 2 ∧
      (∀ k : Fin R, uC < I.roots k) ∧
      (∀ u ∈ Set.Ioc 0 uC,
        C1 / 2 ≤ evalGen L0 u ∧
        C1 - (3 / 2) * C2 * u ^ γ ≤ evalGen L0 u ∧
        evalGen L0 u ≤ C1 - (1 / 2) * C2 * u ^ γ ∧
        -(3 / 2) * γ * C2 * u ^ (γ - 1) ≤ derivGen L0 u ∧
        derivGen L0 u ≤ -(1 / 2) * γ * C2 * u ^ (γ - 1)) := by
    have h1 := (Metric.tendsto_nhds.mp hG_asymp) (C2 / 2) (by linarith)
    have h2 := (Metric.tendsto_nhds.mp hG'_asymp) (γ * C2 / 2) (by positivity)
    have h3 : ∀ᶠ u in nhdsWithin 0 (Set.Ioi 0), (3 / 2) * C2 * u ^ γ ≤ C1 / 2 := by
      have ht := (tendsto_rpow_pos_nhdsGT_zero hγ0).const_mul ((3 / 2) * C2)
      rw [mul_zero] at ht
      exact (tendsto_order.mp ht).2 (C1 / 2) (by linarith) |>.mono (fun _ hu => hu.le)
    have hall := (h1.and (h2.and h3))
    rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hall
    obtain ⟨ρ, hρ_pos, hρ⟩ := hall
    let r0 := I.roots ⟨0, hR_pos⟩
    let uC : ℝ := min (min (1 / 4) (r0 / 2)) (ρ / 2)
    have huC0 : 0 < uC := by
      have : 0 < r0 := I.roots_pos ⟨0, hR_pos⟩
      positivity
    refine ⟨uC, huC0, ?_, ?_, ?_⟩
    · exact lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num)
    · intro k
      have hk : r0 ≤ I.roots k := I.roots_mono.monotone (show (⟨0, hR_pos⟩ : Fin R) ≤ k from Nat.zero_le _)
      have hu : uC ≤ r0 / 2 := (min_le_left _ _).trans (min_le_right _ _)
      linarith [I.roots_pos ⟨0, hR_pos⟩]
    · intro u hu
      have hu_pos : 0 < u := hu.1
      have hu_ρ : u ∈ Metric.ball (0 : ℝ) ρ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hu_pos]
        have : uC ≤ ρ / 2 := min_le_right _ _
        linarith [hu.2]
      obtain ⟨hA1, hA2, hA3⟩ := hρ ⟨hu_ρ, hu_pos⟩
      rw [Real.dist_eq] at hA1 hA2
      have hup_γ : 0 < u ^ γ := Real.rpow_pos_of_pos hu_pos _
      have hup_γ1 : 0 < u ^ (γ - 1) := Real.rpow_pos_of_pos hu_pos _
      have hG_lo : C1 - (3 / 2) * C2 * u ^ γ ≤ evalGen L0 u := by
        have hlt := (abs_lt.mp hA1).1
        have := (lt_div_iff₀ hup_γ).mp (by linarith : -(3 / 2) * C2 < (evalGen L0 u - C1) / u ^ γ)
        linarith
      have hG_hi : evalGen L0 u ≤ C1 - (1 / 2) * C2 * u ^ γ := by
        have hlt := (abs_lt.mp hA1).2
        have := (div_lt_iff₀ hup_γ).mp (by linarith : (evalGen L0 u - C1) / u ^ γ < -(1 / 2) * C2)
        linarith
      have hG'_lo : -(3 / 2) * γ * C2 * u ^ (γ - 1) ≤ derivGen L0 u := by
        have hlt := (abs_lt.mp hA2).1
        have := (lt_div_iff₀ hup_γ1).mp (by linarith : -(3 / 2) * γ * C2 < derivGen L0 u / u ^ (γ - 1))
        linarith
      have hG'_hi : derivGen L0 u ≤ -(1 / 2) * γ * C2 * u ^ (γ - 1) := by
        have hlt := (abs_lt.mp hA2).2
        have := (div_lt_iff₀ hup_γ1).mp (by linarith : derivGen L0 u / u ^ (γ - 1) < -(1 / 2) * γ * C2)
        linarith
      exact ⟨by linarith, hG_lo, hG_hi, hG'_lo, hG'_hi⟩
  obtain ⟨uC, huC0, huC_half, huC_lt_roots, huC_bounds⟩ := huC_ex
  -- 4. Get persistence intervals [a_k, b_k] and stability threshold ε > 0 for the R old simple roots!
  have hpers := persist_simple_roots huC0 I.roots I.roots_mono huC_lt_roots I.roots_lt1
    hG_zero hG_simple (fun u hu => hasDerivAt_evalGen L0 hu.1 hu.2) (continuousOn_derivGen L0)
  obtain ⟨old_a, old_b, ε, hε_pos, hold_in, hold_disj, hold_pers⟩ := hpers
  -- 5. Choose integer M ≥ 1 huge enough so:
  --    - uB = (A / (16 M))^(1/(1-γ)) < u3 = (4 A / M)^(1/(1-γ)) < uC
  --    - M * u3 ≤ 1/2 (so Bernoulli holds at both uB and u3!)
  --    - (1 - uC)^M is tiny enough for persistence (both F and F'!) and h(uC) > 2 * C1!
  have hM_ex : ∃ M : ℕ, 2 ≤ M ∧
      (4 * A / (M : ℝ)) ^ ((1 : ℝ) / (1 - γ)) < uC ∧
      (M : ℝ) * (4 * A / (M : ℝ)) ^ ((1 : ℝ) / (1 - γ)) ≤ 1 / 2 ∧
      (1 - uC) ^ M < C1 / 8 / (4 * C1) ∧
      2 * C1 * (1 - uC) ^ M < ε ∧
      2 * C1 * (1 - uC) ^ M * (1 / uC + (M : ℝ) / (1 - uC)) < ε ∧
      2 * C1 < (C1 / 4) * ((1 - uC) ^ M)⁻¹ := by
    have h1mg : 0 < 1 - γ := by linarith
    -- (4*A / M)^(1/(1-γ)) → 0 as M → ∞
    have ht_u3 : Tendsto (fun M : ℕ => (4 * A / (M : ℝ)) ^ ((1 : ℝ) / (1 - γ))) atTop (nhds 0) := by
      have hdiv : Tendsto (fun M : ℕ => 4 * A / (M : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hcont := (Real.continuous_rpow_const (by positivity : 0 ≤ (1 : ℝ) / (1 - γ))).tendsto 0
      rw [Real.zero_rpow (by positivity)] at hcont
      exact hcont.comp hdiv
    -- M * (4*A / M)^(1/(1-γ)) = (4*A)^(1/(1-γ)) * M^(-γ/(1-γ)) → 0 as M → ∞
    have ht_Mu3 : Tendsto (fun M : ℕ => (M : ℝ) * (4 * A / (M : ℝ)) ^ ((1 : ℝ) / (1 - γ))) atTop (nhds 0) := by
      have heq : (fun M : ℕ => (M : ℝ) * (4 * A / (M : ℝ)) ^ ((1 : ℝ) / (1 - γ))) =ᶠ[atTop]
          (fun M : ℕ => (4 * A) ^ ((1 : ℝ) / (1 - γ)) * ((M : ℝ) ^ (γ / (1 - γ)))⁻¹) := by
        filter_upwards [eventually_ge_atTop 1] with M hM
        have hMp : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
        rw [Real.div_rpow (by positivity) hMp.le, ← Real.rpow_neg hMp.le]
        have hexp : (M : ℝ) * ((M : ℝ) ^ ((1 : ℝ) / (1 - γ)))⁻¹ = (M : ℝ) ^ (-(γ / (1 - γ))) := by
          calc (M : ℝ) * ((M : ℝ) ^ ((1 : ℝ) / (1 - γ)))⁻¹
              = (M : ℝ) ^ (1 : ℝ) * (M : ℝ) ^ (-((1 : ℝ) / (1 - γ))) := by
                rw [Real.rpow_one, Real.rpow_neg hMp.le]
            _ = (M : ℝ) ^ (1 + -((1 : ℝ) / (1 - γ))) := (Real.rpow_add hMp _ _).symm
            _ = (M : ℝ) ^ (-(γ / (1 - γ))) := by congr 1; field_simp [h1mg.ne']; ring
        rw [div_eq_mul_inv, mul_left_comm, hexp]
      rw [tendsto_congr' heq]
      have hpow : Tendsto (fun M : ℕ => (M : ℝ) ^ (γ / (1 - γ))) atTop atTop :=
        (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
      simpa using (tendsto_inv_atTop_zero.comp hpow).const_mul ((4 * A) ^ ((1 : ℝ) / (1 - γ)))
    -- (1 - uC)^M → 0 and M * (1 - uC)^M → 0 as M → ∞!
    have hq0 : 0 ≤ 1 - uC := by linarith
    have hq1 : 1 - uC < 1 := by linarith
    have ht_pow : Tendsto (fun M : ℕ => (1 - uC) ^ M) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
    have ht_Mpow : Tendsto (fun M : ℕ => (M : ℝ) * (1 - uC) ^ M) atTop (nhds 0) := by
      have h := tendsto_self_mul_const_pow_of_lt_one hq0 hq1
      exact h
    have he1 : ∀ᶠ M : ℕ in atTop, 2 ≤ M := eventually_ge_atTop 2
    have he2 : ∀ᶠ M : ℕ in atTop, (4 * A / (M : ℝ)) ^ ((1 : ℝ) / (1 - γ)) < uC :=
      (tendsto_order.mp ht_u3).2 uC huC0
    have he3 : ∀ᶠ M : ℕ in atTop, (M : ℝ) * (4 * A / (M : ℝ)) ^ ((1 : ℝ) / (1 - γ)) ≤ 1 / 2 :=
      ((tendsto_order.mp ht_Mu3).2 (1 / 2) (by norm_num)).mono (fun _ h => h.le)
    have he4 : ∀ᶠ M : ℕ in atTop, (1 - uC) ^ M < C1 / 8 / (4 * C1) :=
      (tendsto_order.mp ht_pow).2 _ (by positivity)
    have he5 : ∀ᶠ M : ℕ in atTop, 2 * C1 * (1 - uC) ^ M < ε := by
      have ht := ht_pow.const_mul (2 * C1); rw [mul_zero] at ht
      exact (tendsto_order.mp ht).2 ε hε_pos
    have he6 : ∀ᶠ M : ℕ in atTop, 2 * C1 * (1 - uC) ^ M * (1 / uC + (M : ℝ) / (1 - uC)) < ε := by
      have htA : Tendsto (fun M : ℕ => (2 * C1 / uC) * (1 - uC) ^ M) atTop (nhds 0) := by
        simpa using ht_pow.const_mul (2 * C1 / uC)
      have htB : Tendsto (fun M : ℕ => (2 * C1 / (1 - uC)) * ((M : ℝ) * (1 - uC) ^ M)) atTop (nhds 0) := by
        simpa using ht_Mpow.const_mul (2 * C1 / (1 - uC))
      have htAB : Tendsto (fun M : ℕ => 2 * C1 * (1 - uC) ^ M * (1 / uC + (M : ℝ) / (1 - uC)))
          atTop (nhds 0) := by
        convert htA.add htB using 1
        · ext M; ring
        · ring
      exact (tendsto_order.mp htAB).2 ε hε_pos
    have he7 : ∀ᶠ M : ℕ in atTop, 2 * C1 < (C1 / 4) * ((1 - uC) ^ M)⁻¹ := by
      filter_upwards [(tendsto_order.mp ht_pow).2 (1 / 16) (by norm_num)] with M hM
      have hp : 0 < (1 - uC) ^ M := pow_pos (by linarith) M
      have hinv : (16 : ℝ) < ((1 - uC) ^ M)⁻¹ := by
        rw [lt_inv_comm₀ (by norm_num) hp]; norm_num; linarith
      nlinarith
    exact (he1.and (he2.and (he3.and (he4.and (he5.and (he6.and he7)))))).exists
  obtain ⟨M, hM1, hu3_lt_uC, hMu3_half, hpow_tiny, hpow_ε, hpow_dε, hpow_uC⟩ := hM_ex
  have hMp : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have h1mg : 0 < 1 - γ := by linarith
  -- Define uB and u3 explicitly!
  let uB : ℝ := (A / (16 * (M : ℝ))) ^ ((1 : ℝ) / (1 - γ))
  let u3 : ℝ := (4 * A / (M : ℝ)) ^ ((1 : ℝ) / (1 - γ))
  have huB0 : 0 < uB := Real.rpow_pos_of_pos (by positivity) _
  have hu30 : 0 < u3 := Real.rpow_pos_of_pos (by positivity) _
  have huB_lt_u3 : uB < u3 := by
    apply Real.rpow_lt_rpow (by positivity) _ (by positivity)
    have : A / (16 * (M : ℝ)) < 4 * A / (M : ℝ) := by
      rw [div_lt_div_iff₀ (by positivity) hMp]; nlinarith
    exact this
  have huB_lt_uC : uB < uC := lt_trans huB_lt_u3 hu3_lt_uC
  have hMuB_half : (M : ℝ) * uB ≤ 1 / 2 := le_trans (mul_le_mul_of_nonneg_left huB_lt_u3.le hMp.le) hMu3_half
  -- Key identities: M * uB = (A/16) * uB^γ and M * u3 = 4 * A * u3^γ!
  have hMuB_eq : (M : ℝ) * uB = (A / 16) * uB ^ γ := by
    have h1 : uB ^ (1 - γ) = A / (16 * (M : ℝ)) := by
      dsimp [uB]; rw [← Real.rpow_mul (by positivity)]
      rw [one_div_mul_cancel h1mg.ne', Real.rpow_one]
    have h2 : uB ^ (1 - γ) * uB ^ γ = uB := by
      rw [← Real.rpow_add huB0]; simp
    calc (M : ℝ) * uB
        = (M : ℝ) * (uB ^ (1 - γ) * uB ^ γ) := by rw [h2]
      _ = (M : ℝ) * (A / (16 * (M : ℝ)) * uB ^ γ) := by rw [h1]
      _ = (A / 16) * uB ^ γ := by field_simp [hMp.ne']
  have hMu3_eq : (M : ℝ) * u3 = 4 * A * u3 ^ γ := by
    have h1 : u3 ^ (1 - γ) = 4 * A / (M : ℝ) := by
      dsimp [u3]; rw [← Real.rpow_mul (by positivity)]
      rw [one_div_mul_cancel h1mg.ne', Real.rpow_one]
    have h2 : u3 ^ (1 - γ) * u3 ^ γ = u3 := by
      rw [← Real.rpow_add hu30]; simp
    calc (M : ℝ) * u3
        = (M : ℝ) * (u3 ^ (1 - γ) * u3 ^ γ) := by rw [h2]
      _ = (M : ℝ) * (4 * A / (M : ℝ) * u3 ^ γ) := by rw [h1]
      _ = 4 * A * u3 ^ γ := by field_simp [hMp.ne']
  -- Prove BOTH G(uB)/(1-uB)^M < C1 AND G(u3)/(1-u3)^M < C1 (thanks to γ < 1/16!!)!
  have hB_lt_C1 : evalGen L0 uB * ((1 - uB) ^ M)⁻¹ < C1 := by
    have hGb := (huC_bounds uB ⟨huB0, huB_lt_uC.le⟩).2.2.1
    have hinv := inv_one_sub_pow_le huB0.le (by linarith) hMuB_half
    have hGb_pos : 0 < evalGen L0 uB := by linarith [(huC_bounds uB ⟨huB0, huB_lt_uC.le⟩).1]
    have h2MuB : 2 * (M : ℝ) * uB ≤ (1 / 4) * (C2 / C1) * uB ^ γ := by
      rw [mul_assoc, hMuB_eq]; dsimp [A]
      have huBγ : 0 < uB ^ γ := Real.rpow_pos_of_pos huB0 _
      have heq : 2 * (γ * C2 / C1 / 16 * uB ^ γ) = (γ / 8) * ((C2 / C1) * uB ^ γ) := by ring
      rw [heq]
      have hpos : 0 < (C2 / C1) * uB ^ γ := by positivity
      have hγ8 : γ / 8 ≤ 1 / 4 := by linarith
      nlinarith
    have hprod : evalGen L0 uB * ((1 - uB) ^ M)⁻¹ ≤
        (C1 - (1 / 2) * C2 * uB ^ γ) * (1 + (1 / 4) * (C2 / C1) * uB ^ γ) := by
      calc evalGen L0 uB * ((1 - uB) ^ M)⁻¹
          ≤ evalGen L0 uB * (1 + 2 * (M : ℝ) * uB) := mul_le_mul_of_nonneg_left hinv hGb_pos.le
        _ ≤ (C1 - (1 / 2) * C2 * uB ^ γ) * (1 + 2 * (M : ℝ) * uB) :=
            mul_le_mul_of_nonneg_right hGb (by positivity)
        _ ≤ (C1 - (1 / 2) * C2 * uB ^ γ) * (1 + (1 / 4) * (C2 / C1) * uB ^ γ) := by
            apply mul_le_mul_of_nonneg_left (by linarith)
            linarith [(huC_bounds uB ⟨huB0, huB_lt_uC.le⟩).1]
    have hexp : (C1 - (1 / 2) * C2 * uB ^ γ) * (1 + (1 / 4) * (C2 / C1) * uB ^ γ) =
        C1 - (1 / 4) * C2 * uB ^ γ - (1 / 8) * (C2 ^ 2 / C1) * (uB ^ γ) ^ 2 := by
      field_simp [hC1.ne']; ring
    have huBγ : 0 < uB ^ γ := Real.rpow_pos_of_pos huB0 _
    have hC2uB : 0 < C2 * uB ^ γ := mul_pos hC2 huBγ
    have hsq : 0 ≤ (1 / 8) * (C2 ^ 2 / C1) * (uB ^ γ) ^ 2 := by positivity
    linarith
  have h3_lt_C1 : evalGen L0 u3 * ((1 - u3) ^ M)⁻¹ < C1 := by
    have hG3 := (huC_bounds u3 ⟨hu30, hu3_lt_uC.le⟩).2.2.1
    have hinv := inv_one_sub_pow_le hu30.le (by linarith) hMu3_half
    have hG3_pos : 0 < evalGen L0 u3 := by linarith [(huC_bounds u3 ⟨hu30, hu3_lt_uC.le⟩).1]
    -- Here 2 * M * u3 = 8 * A * u3^γ = 8 * γ * (C2 / C1) * u3^γ < (1/2) * (C2 / C1) * u3^γ (since γ < 1/16!)
    have h2Mu3 : 2 * (M : ℝ) * u3 < (1 / 2) * (C2 / C1) * u3 ^ γ := by
      rw [mul_assoc, hMu3_eq]; dsimp [A]
      have hu3γ : 0 < u3 ^ γ := Real.rpow_pos_of_pos hu30 _
      have : 2 * (4 * (γ * C2 / C1) * u3 ^ γ) = (8 * γ) * (C2 / C1) * u3 ^ γ := by ring
      rw [this]
      have h8γ : 8 * γ < 1 / 2 := by linarith
      have hpos : 0 < (C2 / C1) * u3 ^ γ := by positivity
      nlinarith
    have hprod : evalGen L0 u3 * ((1 - u3) ^ M)⁻¹ <
        (C1 - (1 / 2) * C2 * u3 ^ γ) * (1 + (1 / 2) * (C2 / C1) * u3 ^ γ) := by
      have hpos_f : 0 < C1 - (1 / 2) * C2 * u3 ^ γ := by
        linarith [(huC_bounds u3 ⟨hu30, hu3_lt_uC.le⟩).1]
      calc evalGen L0 u3 * ((1 - u3) ^ M)⁻¹
          ≤ evalGen L0 u3 * (1 + 2 * (M : ℝ) * u3) := mul_le_mul_of_nonneg_left hinv hG3_pos.le
        _ ≤ (C1 - (1 / 2) * C2 * u3 ^ γ) * (1 + 2 * (M : ℝ) * u3) :=
            mul_le_mul_of_nonneg_right hG3 (by positivity)
        _ < (C1 - (1 / 2) * C2 * u3 ^ γ) * (1 + (1 / 2) * (C2 / C1) * u3 ^ γ) :=
            mul_lt_mul_of_pos_left (by linarith) hpos_f
    have hexp : (C1 - (1 / 2) * C2 * u3 ^ γ) * (1 + (1 / 2) * (C2 / C1) * u3 ^ γ) =
        C1 - (1 / 4) * (C2 ^ 2 / C1) * (u3 ^ γ) ^ 2 := by
      field_simp [hC1.ne']; ring
    have hu3γ : 0 < u3 ^ γ := Real.rpow_pos_of_pos hu30 _
    have hsq : 0 < (1 / 4) * (C2 ^ 2 / C1) * (u3 ^ γ) ^ 2 := by positivity
    linarith
  -- 6. Pick rational c_new ∈ Q strictly between max(hB_raw, h3_raw) and C1!
  let Lmax : ℝ := max (evalGen L0 uB * ((1 - uB) ^ M)⁻¹) (evalGen L0 u3 * ((1 - u3) ^ M)⁻¹)
  have hLmax_lt : Lmax < C1 := max_lt hB_lt_C1 h3_lt_C1
  have hLmax_pos : 0 < Lmax := lt_of_lt_of_le
    (mul_pos (by linarith [(huC_bounds uB ⟨huB0, huB_lt_uC.le⟩).1]) (inv_pos.mpr (pow_pos (by linarith) M)))
    (le_max_left _ _)
  have hc_ex : ∃ c_new : ℚ, Lmax < (c_new : ℝ) ∧ (c_new : ℝ) < C1 := exists_rat_btwn hLmax_lt
  obtain ⟨c_new, hc_gt_Lmax, hc_lt_C1⟩ := hc_ex
  have hc_pos : (0 : ℝ) < (c_new : ℝ) := lt_trans hLmax_pos hc_gt_Lmax
  -- 7. Pick rational δ ∈ Q ∩ (0, γ) tiny enough that:
  --    - u1 = (δ / (6*A))^(1/γ) < u2 = (8*δ / A)^(1/γ) < uB
  --    - evalGen L0 u1 * u1^δ * (1-u1)^(-M) > c_new  (so F_new(u1) > 0!)
  --    - evalGen L0 u2 * u2^δ * (1-u2)^(-M) > c_new  (so F_new(u2) > 0!)
  --    - uC^(-δ) < 2  (so on [uC, 1), c_new * u^(-δ) * (1-u)^M < 2*C1*(1-uC)^M < ε!)
  --    - δ < 1
  have hδ_ex : ∃ δ : ℚ, 0 < δ ∧ δ < γq ∧
      ((8 * (δ : ℝ) / A) ^ ((1 : ℝ) / γ) < uB) ∧
      ((c_new : ℝ) < evalGen L0 (((δ : ℝ) / (6 * A)) ^ ((1 : ℝ) / γ)) *
        (((δ : ℝ) / (6 * A)) ^ ((1 : ℝ) / γ)) ^ (δ : ℝ) *
        ((1 - ((δ : ℝ) / (6 * A)) ^ ((1 : ℝ) / γ)) ^ M)⁻¹) ∧
      ((c_new : ℝ) < evalGen L0 ((8 * (δ : ℝ) / A) ^ ((1 : ℝ) / γ)) *
        ((8 * (δ : ℝ) / A) ^ ((1 : ℝ) / γ)) ^ (δ : ℝ) *
        ((1 - (8 * (δ : ℝ) / A) ^ ((1 : ℝ) / γ)) ^ M)⁻¹) ∧
      (uC ^ (-(δ : ℝ)) < 2) := by
    -- Helper: for any k > 0, as δ → 0⁺, u(δ) = (k*δ)^(1/γ) → 0⁺,
    -- G(u(δ)) → C1, u(δ)^δ = (k*δ)^(δ/γ) → 1, (1 - u(δ))^(-M) → 1, so product → C1 > c_new!
    have hprod_tendsto : ∀ k : ℝ, 0 < k →
        Tendsto (fun δ : ℝ => evalGen L0 ((k * δ) ^ ((1 : ℝ) / γ)) *
          ((k * δ) ^ ((1 : ℝ) / γ)) ^ δ * ((1 - (k * δ) ^ ((1 : ℝ) / γ)) ^ M)⁻¹)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds C1) := by
      intro k hk
      have hu_tend : Tendsto (fun δ : ℝ => (k * δ) ^ ((1 : ℝ) / γ))
          (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have hid : Tendsto (fun δ : ℝ => δ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
            tendsto_id.mono_left nhdsWithin_le_nhds
          have h1 : Tendsto (fun δ : ℝ => k * δ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
            simpa using hid.const_mul k
          have h2 : Tendsto (fun x : ℝ => x ^ ((1 : ℝ) / γ)) (nhds 0) (nhds 0) := by
            have hc := (Real.continuous_rpow_const (by positivity : 0 ≤ (1 : ℝ) / γ)).tendsto 0
            rwa [Real.zero_rpow (by positivity)] at hc
          exact h2.comp h1
        · filter_upwards [self_mem_nhdsWithin] with δ hδ
          exact Real.rpow_pos_of_pos (mul_pos hk hδ) _
      -- G(u) → C1 as u → 0⁺
      have hG_tend : Tendsto (evalGen L0) (nhdsWithin 0 (Set.Ioi 0)) (nhds C1) := by
        have heq : (fun u : ℝ => evalGen L0 u) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
            (fun u : ℝ => C1 + ((evalGen L0 u - C1) / u ^ γ) * u ^ γ) := by
          filter_upwards [self_mem_nhdsWithin] with u hu
          have hup : u ^ γ ≠ 0 := (Real.rpow_pos_of_pos hu _).ne'
          field_simp [hup]; ring
        rw [tendsto_congr' heq]
        simpa using tendsto_const_nhds.add (hG_asymp.mul (tendsto_rpow_pos_nhdsGT_zero hγ0))
      have hG_comp := hG_tend.comp hu_tend
      have hpow_comp : Tendsto (fun δ : ℝ => ((k * δ) ^ ((1 : ℝ) / γ)) ^ δ)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        have heq : (fun δ : ℝ => ((k * δ) ^ ((1 : ℝ) / γ)) ^ δ) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
            (fun δ : ℝ => (k * δ) ^ (δ / γ)) := by
          filter_upwards [self_mem_nhdsWithin] with δ hδ
          rw [← Real.rpow_mul (mul_pos hk hδ).le]; congr 1; ring
        rw [tendsto_congr' heq]
        exact tendsto_const_mul_rpow_div_nhdsGT_zero hk hγ0
      have hinv_comp : Tendsto (fun δ : ℝ => ((1 - (k * δ) ^ ((1 : ℝ) / γ)) ^ M)⁻¹)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        have hc : ContinuousAt (fun u : ℝ => ((1 - u) ^ M)⁻¹) 0 := by
          have : ((1 - (0 : ℝ)) ^ M) ≠ 0 := by norm_num
          fun_prop (disch := assumption)
        have ht : Tendsto (fun δ : ℝ => ((1 - (k * δ) ^ ((1 : ℝ) / γ)) ^ M)⁻¹)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (((1 - (0 : ℝ)) ^ M)⁻¹)) :=
          (hc.tendsto.mono_left nhdsWithin_le_nhds).comp hu_tend
        simpa using ht
      simpa using (hG_comp.mul hpow_comp).mul hinv_comp
    -- Collect all 4 eventually-true conditions on δ ∈ nhdsWithin 0 (Set.Ioi 0)
    have hcond1 : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0), (8 * δ / A) ^ ((1 : ℝ) / γ) < uB := by
      have ht : Tendsto (fun δ : ℝ => (8 * δ / A) ^ ((1 : ℝ) / γ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have hid : Tendsto (fun δ : ℝ => δ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
          tendsto_id.mono_left nhdsWithin_le_nhds
        have h1 : Tendsto (fun δ : ℝ => 8 * δ / A) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
          simpa using (hid.const_mul 8).div_const A
        have h2 : Tendsto (fun x : ℝ => x ^ ((1 : ℝ) / γ)) (nhds 0) (nhds 0) := by
          have hc := (Real.continuous_rpow_const (by positivity : 0 ≤ (1 : ℝ) / γ)).tendsto 0
          rwa [Real.zero_rpow (by positivity)] at hc
        exact h2.comp h1
      exact (tendsto_order.mp ht).2 uB huB0
    have hcond2 : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0),
        (c_new : ℝ) < evalGen L0 ((δ / (6 * A)) ^ ((1 : ℝ) / γ)) *
          ((δ / (6 * A)) ^ ((1 : ℝ) / γ)) ^ δ *
          ((1 - (δ / (6 * A)) ^ ((1 : ℝ) / γ)) ^ M)⁻¹ := by
      have ht := hprod_tendsto (1 / (6 * A)) (by positivity)
      have heq : ∀ δ : ℝ, 1 / (6 * A) * δ = δ / (6 * A) := fun δ => by ring
      simp only [heq] at ht
      exact (tendsto_order.mp ht).1 (c_new : ℝ) hc_lt_C1
    have hcond3 : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0),
        (c_new : ℝ) < evalGen L0 ((8 * δ / A) ^ ((1 : ℝ) / γ)) *
          ((8 * δ / A) ^ ((1 : ℝ) / γ)) ^ δ *
          ((1 - (8 * δ / A) ^ ((1 : ℝ) / γ)) ^ M)⁻¹ := by
      have ht := hprod_tendsto (8 / A) (by positivity)
      have heq : ∀ δ : ℝ, 8 / A * δ = 8 * δ / A := fun δ => by ring
      simp only [heq] at ht
      exact (tendsto_order.mp ht).1 (c_new : ℝ) hc_lt_C1
    have hcond4 : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0), uC ^ (-δ) < 2 := by
      have hc : ContinuousAt (fun δ : ℝ => uC ^ (-δ)) 0 :=
        (continuous_const.rpow continuous_neg (fun _ => Or.inl huC0.ne')).continuousAt
      have ht : Tendsto (fun δ : ℝ => uC ^ (-δ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      exact (tendsto_order.mp ht).2 2 (by norm_num)
    have hall := hcond1.and (hcond2.and (hcond3.and hcond4))
    rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hall
    obtain ⟨ρ, hρ_pos, hρ⟩ := hall
    obtain ⟨δ, hδ0, hδ_lt⟩ := exists_rat_btwn (lt_min hρ_pos hγ0)
    have hδr0 : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ0
    have hδ_ρ : (δ : ℝ) ∈ Metric.ball (0 : ℝ) ρ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδr0]
      exact lt_of_lt_of_le hδ_lt (min_le_left _ _)
    have hδ_γ : δ < γq := by
      have : (δ : ℝ) < (γq : ℝ) := lt_of_lt_of_le hδ_lt (min_le_right _ _)
      exact_mod_cast this
    obtain ⟨c1h, c2h, c3h, c4h⟩ := hρ ⟨hδ_ρ, hδr0⟩
    exact ⟨δ, by exact_mod_cast hδr0, hδ_γ, c1h, c2h, c3h, c4h⟩
  obtain ⟨δ, hδ_pos, hδ_lt_γ, hu2_lt_uB, hF_u1_raw, hF_u2_raw, huC_rpow_lt2⟩ := hδ_ex
  have hδr : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ_pos
  have hδ_lt1 : (δ : ℝ) < 1 := by
    have hδγ : (δ : ℝ) < (γq : ℝ) := by exact_mod_cast hδ_lt_γ
    have : γ = (γq : ℝ) := rfl
    linarith
  -- 8. Define the new (t+1)-term generalized polynomial L_new!
  let L_new : List (ℚ × ℚ × ℚ) := (-c_new, -δ, (M : ℚ)) :: L0
  have hLnew_eval : ∀ u : ℝ, evalGen L_new u =
      evalGen L0 u - (c_new : ℝ) * u ^ (-(δ : ℝ)) * (1 - u) ^ M := by
    intro u
    simp only [L_new, evalGen, List.map_cons, List.sum_cons, Rat.cast_neg, Rat.cast_natCast,
      Real.rpow_natCast]
    ring
  have hLnew_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, derivGen L_new u =
      derivGen L0 u + (c_new : ℝ) * u ^ (-(δ : ℝ)) * (1 - u) ^ M *
        ((δ : ℝ) / u + (M : ℝ) / (1 - u)) := by
    intro u hu
    simp only [L_new, derivGen, List.map_cons, List.sum_cons, Rat.cast_neg, Rat.cast_natCast]
    have h1 : u ^ (-(δ : ℝ) - 1) = u ^ (-(δ : ℝ)) / u := by
      rw [Real.rpow_sub hu.1, Real.rpow_one]
    have h2 : (1 - u) ^ ((M : ℝ) - 1) = (1 - u) ^ M / (1 - u) := by
      rw [Real.rpow_sub (by linarith [hu.2]), Real.rpow_one, Real.rpow_natCast]
    rw [h1, h2, Real.rpow_natCast]
    ring
  -- Key identity: at any zero r ∈ (0, 1) of evalGen L_new,
  --   derivGen L_new r = derivGen L0 r + evalGen L0 r * (δ / r + M / (1 - r))!
  have hderiv_at_zero : ∀ r ∈ Set.Ioo (0 : ℝ) 1, evalGen L_new r = 0 →
      derivGen L_new r = derivGen L0 r + evalGen L0 r * ((δ : ℝ) / r + (M : ℝ) / (1 - r)) := by
    intro r hr hzero
    rw [hLnew_deriv r hr]
    rw [hLnew_eval r] at hzero
    have hterm : (c_new : ℝ) * r ^ (-(δ : ℝ)) * (1 - r) ^ M = evalGen L0 r := by linarith
    rw [hterm]
  -- Define the 3 explicit breakpoints u1 < u2 < uB < u3 < uC!
  let u1 : ℝ := ((δ : ℝ) / (6 * A)) ^ ((1 : ℝ) / γ)
  let u2 : ℝ := (8 * (δ : ℝ) / A) ^ ((1 : ℝ) / γ)
  have hu10 : 0 < u1 := Real.rpow_pos_of_pos (by positivity) _
  have hu20 : 0 < u2 := Real.rpow_pos_of_pos (by positivity) _
  have hu1_lt_u2 : u1 < u2 := by
    apply Real.rpow_lt_rpow (by positivity) _ (by positivity)
    rw [div_lt_div_iff₀ (by positivity) hA]; nlinarith
  have hu1_lt_uC : u1 < uC := lt_trans hu1_lt_u2 (lt_trans hu2_lt_uB huB_lt_uC)
  have hu2_lt_uC : u2 < uC := lt_trans hu2_lt_uB huB_lt_uC
  -- Check signs of evalGen L_new at u0 (tiny), u1, u2, uB, u3, uC!
  have hF_u1_pos : 0 < evalGen L_new u1 := by
    rw [hLnew_eval u1]
    have hraw : (c_new : ℝ) < evalGen L0 u1 * u1 ^ (δ : ℝ) * ((1 - u1) ^ M)⁻¹ := hF_u1_raw
    have hpow_pos : 0 < u1 ^ (-(δ : ℝ)) * (1 - u1) ^ M :=
      mul_pos (Real.rpow_pos_of_pos hu10 _) (pow_pos (by linarith) M)
    have hinv_eq : u1 ^ (δ : ℝ) * ((1 - u1) ^ M)⁻¹ = (u1 ^ (-(δ : ℝ)) * (1 - u1) ^ M)⁻¹ := by
      rw [mul_inv, Real.rpow_neg hu10.le, inv_inv]
    have hmul := mul_lt_mul_of_pos_right hraw hpow_pos
    have hsimp : evalGen L0 u1 * u1 ^ (δ : ℝ) * ((1 - u1) ^ M)⁻¹ * (u1 ^ (-(δ : ℝ)) * (1 - u1) ^ M) =
        evalGen L0 u1 := by
      calc evalGen L0 u1 * u1 ^ (δ : ℝ) * ((1 - u1) ^ M)⁻¹ * (u1 ^ (-(δ : ℝ)) * (1 - u1) ^ M)
          = evalGen L0 u1 * ((u1 ^ (δ : ℝ) * ((1 - u1) ^ M)⁻¹) * (u1 ^ (-(δ : ℝ)) * (1 - u1) ^ M)) := by ring
        _ = evalGen L0 u1 * ((u1 ^ (-(δ : ℝ)) * (1 - u1) ^ M)⁻¹ * (u1 ^ (-(δ : ℝ)) * (1 - u1) ^ M)) := by
            rw [hinv_eq]
        _ = evalGen L0 u1 := by rw [inv_mul_cancel₀ hpow_pos.ne', mul_one]
    rw [hsimp] at hmul
    linarith
  have hF_u2_pos : 0 < evalGen L_new u2 := by
    rw [hLnew_eval u2]
    have hraw : (c_new : ℝ) < evalGen L0 u2 * u2 ^ (δ : ℝ) * ((1 - u2) ^ M)⁻¹ := hF_u2_raw
    have hpow_pos : 0 < u2 ^ (-(δ : ℝ)) * (1 - u2) ^ M :=
      mul_pos (Real.rpow_pos_of_pos hu20 _) (pow_pos (by linarith) M)
    have hinv_eq : u2 ^ (δ : ℝ) * ((1 - u2) ^ M)⁻¹ = (u2 ^ (-(δ : ℝ)) * (1 - u2) ^ M)⁻¹ := by
      rw [mul_inv, Real.rpow_neg hu20.le, inv_inv]
    have hmul := mul_lt_mul_of_pos_right hraw hpow_pos
    have hsimp : evalGen L0 u2 * u2 ^ (δ : ℝ) * ((1 - u2) ^ M)⁻¹ * (u2 ^ (-(δ : ℝ)) * (1 - u2) ^ M) =
        evalGen L0 u2 := by
      calc evalGen L0 u2 * u2 ^ (δ : ℝ) * ((1 - u2) ^ M)⁻¹ * (u2 ^ (-(δ : ℝ)) * (1 - u2) ^ M)
          = evalGen L0 u2 * ((u2 ^ (δ : ℝ) * ((1 - u2) ^ M)⁻¹) * (u2 ^ (-(δ : ℝ)) * (1 - u2) ^ M)) := by ring
        _ = evalGen L0 u2 * ((u2 ^ (-(δ : ℝ)) * (1 - u2) ^ M)⁻¹ * (u2 ^ (-(δ : ℝ)) * (1 - u2) ^ M)) := by
            rw [hinv_eq]
        _ = evalGen L0 u2 := by rw [inv_mul_cancel₀ hpow_pos.ne', mul_one]
    rw [hsimp] at hmul
    linarith
  have hF_uB_neg : evalGen L_new uB < 0 := by
    rw [hLnew_eval uB]
    have h1 : evalGen L0 uB * ((1 - uB) ^ M)⁻¹ < (c_new : ℝ) :=
      lt_of_le_of_lt (le_max_left _ _) hc_gt_Lmax
    have h2 : uB ^ (δ : ℝ) < 1 := Real.rpow_lt_one huB0.le (by linarith) hδr
    have h3 : 0 < evalGen L0 uB * ((1 - uB) ^ M)⁻¹ :=
      mul_pos (by linarith [(huC_bounds uB ⟨huB0, huB_lt_uC.le⟩).1]) (inv_pos.mpr (pow_pos (by linarith) M))
    have h4 : evalGen L0 uB * ((1 - uB) ^ M)⁻¹ * uB ^ (δ : ℝ) < (c_new : ℝ) := by nlinarith
    have hpow_pos : 0 < uB ^ (-(δ : ℝ)) * (1 - uB) ^ M :=
      mul_pos (Real.rpow_pos_of_pos huB0 _) (pow_pos (by linarith) M)
    have hmul := mul_lt_mul_of_pos_right h4 hpow_pos
    have hcancel : evalGen L0 uB * ((1 - uB) ^ M)⁻¹ * uB ^ (δ : ℝ) * (uB ^ (-(δ : ℝ)) * (1 - uB) ^ M) =
        evalGen L0 uB := by
      have hp1 : uB ^ (δ : ℝ) * uB ^ (-(δ : ℝ)) = 1 := by rw [← Real.rpow_add huB0]; simp
      have hp2 : ((1 - uB) ^ M)⁻¹ * (1 - uB) ^ M = 1 := inv_mul_cancel₀ (pow_pos (by linarith) M).ne'
      calc evalGen L0 uB * ((1 - uB) ^ M)⁻¹ * uB ^ (δ : ℝ) * (uB ^ (-(δ : ℝ)) * (1 - uB) ^ M)
          = evalGen L0 uB * (((1 - uB) ^ M)⁻¹ * (1 - uB) ^ M) * (uB ^ (δ : ℝ) * uB ^ (-(δ : ℝ))) := by ring
        _ = evalGen L0 uB := by rw [hp1, hp2]; ring
    rw [hcancel] at hmul
    linarith
  have hF_u3_neg : evalGen L_new u3 < 0 := by
    rw [hLnew_eval u3]
    have h1 : evalGen L0 u3 * ((1 - u3) ^ M)⁻¹ < (c_new : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) hc_gt_Lmax
    have h2 : u3 ^ (δ : ℝ) < 1 := Real.rpow_lt_one hu30.le (by linarith) hδr
    have h3 : 0 < evalGen L0 u3 * ((1 - u3) ^ M)⁻¹ :=
      mul_pos (by linarith [(huC_bounds u3 ⟨hu30, hu3_lt_uC.le⟩).1]) (inv_pos.mpr (pow_pos (by linarith) M))
    have h4 : evalGen L0 u3 * ((1 - u3) ^ M)⁻¹ * u3 ^ (δ : ℝ) < (c_new : ℝ) := by nlinarith
    have hpow_pos : 0 < u3 ^ (-(δ : ℝ)) * (1 - u3) ^ M :=
      mul_pos (Real.rpow_pos_of_pos hu30 _) (pow_pos (by linarith) M)
    have hmul := mul_lt_mul_of_pos_right h4 hpow_pos
    have hcancel : evalGen L0 u3 * ((1 - u3) ^ M)⁻¹ * u3 ^ (δ : ℝ) * (u3 ^ (-(δ : ℝ)) * (1 - u3) ^ M) =
        evalGen L0 u3 := by
      have hp1 : u3 ^ (δ : ℝ) * u3 ^ (-(δ : ℝ)) = 1 := by rw [← Real.rpow_add hu30]; simp
      have hp2 : ((1 - u3) ^ M)⁻¹ * (1 - u3) ^ M = 1 := inv_mul_cancel₀ (pow_pos (by linarith) M).ne'
      calc evalGen L0 u3 * ((1 - u3) ^ M)⁻¹ * u3 ^ (δ : ℝ) * (u3 ^ (-(δ : ℝ)) * (1 - u3) ^ M)
          = evalGen L0 u3 * (((1 - u3) ^ M)⁻¹ * (1 - u3) ^ M) * (u3 ^ (δ : ℝ) * u3 ^ (-(δ : ℝ))) := by ring
        _ = evalGen L0 u3 := by rw [hp1, hp2]; ring
    rw [hcancel] at hmul
    linarith
  have hF_uC_pos : 0 < evalGen L_new uC := by
    rw [hLnew_eval uC]
    have hG_uC : C1 / 2 ≤ evalGen L0 uC := (huC_bounds uC ⟨huC0, le_rfl⟩).1
    have hpert : (c_new : ℝ) * uC ^ (-(δ : ℝ)) * (1 - uC) ^ M < C1 / 4 := by
      have h1 : (c_new : ℝ) * uC ^ (-(δ : ℝ)) < 2 * C1 := by
        have hpos : 0 < uC ^ (-(δ : ℝ)) := Real.rpow_pos_of_pos huC0 _
        nlinarith
      have h2 : (1 - uC) ^ M < 1 / 32 := by
        have hEq : C1 / 8 / (4 * C1) = 1 / 32 := by field_simp [hC1.ne']; ring
        linarith
      have hp : 0 < (1 - uC) ^ M := pow_pos (by linarith) M
      calc (c_new : ℝ) * uC ^ (-(δ : ℝ)) * (1 - uC) ^ M
          ≤ 2 * C1 * (1 - uC) ^ M := mul_le_mul_of_nonneg_right h1.le hp.le
        _ < 2 * C1 * (1 / 32) := mul_lt_mul_of_pos_left h2 (by positivity)
        _ < C1 / 4 := by linarith
    linarith
  -- Find tiny u0 ∈ (0, u1) with evalGen L_new u0 < 0!
  have hu0_ex : ∃ u0 : ℝ, 0 < u0 ∧ u0 < u1 ∧ evalGen L_new u0 < 0 := by
    -- As u → 0⁺, c_new * u^(-δ) * (1-u)^M → +∞ while G(u) ≤ C1!
    have hbig : Tendsto (fun u : ℝ => u ^ (-(δ : ℝ))) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
      have heq : (fun u : ℝ => u ^ (-(δ : ℝ))) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
          (fun u : ℝ => (u ^ (δ : ℝ))⁻¹) := by
        filter_upwards [self_mem_nhdsWithin] with u hu
        exact Real.rpow_neg hu.le _
      rw [tendsto_congr' heq]
      apply Tendsto.inv_tendsto_nhdsGT_zero
      rw [tendsto_nhdsWithin_iff]
      exact ⟨tendsto_rpow_pos_nhdsGT_zero hδr,
        by filter_upwards [self_mem_nhdsWithin] with u hu; exact Real.rpow_pos_of_pos hu _⟩
    have h0 : ∀ᶠ u : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < u := self_mem_nhdsWithin
    have h1 : ∀ᶠ u : ℝ in nhdsWithin 0 (Set.Ioi 0), (2 * C1 / ((c_new : ℝ) * (1 - u1) ^ M)) < u ^ (-(δ : ℝ)) :=
      hbig.eventually_gt_atTop _
    have hid0 : Tendsto (fun u : ℝ => u) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have h2 : ∀ᶠ u : ℝ in nhdsWithin 0 (Set.Ioi 0), u < u1 :=
      (tendsto_order.mp hid0).2 u1 hu10
    have hall : ∀ᶠ u : ℝ in nhdsWithin 0 (Set.Ioi 0),
        0 < u ∧ (2 * C1 / ((c_new : ℝ) * (1 - u1) ^ M)) < u ^ (-(δ : ℝ)) ∧ u < u1 :=
      h0.and (h1.and h2)
    obtain ⟨u0, hu0_pos, hu0_big, hu0_lt⟩ := hall.exists
    refine ⟨u0, hu0_pos, hu0_lt, ?_⟩
    rw [hLnew_eval u0]
    have hGu0 : evalGen L0 u0 ≤ C1 := by
      have := (huC_bounds u0 ⟨hu0_pos, (lt_trans hu0_lt hu1_lt_uC).le⟩).2.2.1
      have : 0 ≤ (1 / 2) * C2 * u0 ^ γ := by positivity
      linarith
    have hpow_mono : (1 - u1) ^ M ≤ (1 - u0) ^ M :=
      pow_le_pow_left₀ (by linarith) (by linarith) M
    have hden : 0 < (c_new : ℝ) * (1 - u1) ^ M := mul_pos hc_pos (pow_pos (by linarith) M)
    have hprod : 2 * C1 < (c_new : ℝ) * u0 ^ (-(δ : ℝ)) * (1 - u0) ^ M := by
      have ha : 2 * C1 < (c_new : ℝ) * (1 - u1) ^ M * u0 ^ (-(δ : ℝ)) := by
        have := (div_lt_iff₀ hden).mp hu0_big; linarith
      have hb : (c_new : ℝ) * (1 - u1) ^ M * u0 ^ (-(δ : ℝ)) ≤
          (c_new : ℝ) * u0 ^ (-(δ : ℝ)) * (1 - u0) ^ M := by
        have hp : 0 < (c_new : ℝ) * u0 ^ (-(δ : ℝ)) := mul_pos hc_pos (Real.rpow_pos_of_pos hu0_pos _)
        nlinarith
      linarith
    linarith
  obtain ⟨u0, hu0_pos, hu0_lt_u1, hF_u0_neg⟩ := hu0_ex
  -- 9. Extract the 3 NEW SIMPLE roots r_a ∈ (u0, u1), r_b ∈ (u2, uB), r_c ∈ (u3, uC)!
  -- Root 1 in (u0, u1): at any zero r ∈ (0, u1], derivGen L_new r > 0!
  have hnew1 : ∃ r, u0 < r ∧ r < u1 ∧ evalGen L_new r = 0 ∧ derivGen L_new r ≠ 0 := by
    have hcont : ContinuousOn (evalGen L_new) (Set.Icc u0 u1) :=
      (continuousOn_evalGen L_new).mono (fun u hu => ⟨lt_of_lt_of_le hu0_pos hu.1, by linarith [hu.2]⟩)
    obtain ⟨r, ⟨hr1, hr2⟩, hFr⟩ := intermediate_value_Icc hu0_lt_u1.le hcont ⟨hF_u0_neg.le, hF_u1_pos.le⟩
    have hr1' : u0 < r := lt_of_le_of_ne hr1 (fun h => by subst h; linarith)
    have hr2' : r < u1 := lt_of_le_of_ne hr2 (fun h => by subst h; linarith)
    have hr0 : 0 < r := lt_trans hu0_pos hr1'
    have hrC : r ≤ uC := (lt_trans hr2' hu1_lt_uC).le
    refine ⟨r, hr1', hr2', hFr, ?_⟩
    rw [hderiv_at_zero r ⟨hr0, by linarith⟩ hFr]
    have hb := huC_bounds r ⟨hr0, hrC⟩
    -- r < u1 = (δ/(6*A))^(1/γ) => r^γ < δ/(6*A) => δ/r > 6*A*r^(γ-1) => G(r)*(δ/r) >= (C1/2)*6*A*r^(γ-1) = 3*γ*C2*r^(γ-1)!
    have hrγ_lt : r ^ γ < (δ : ℝ) / (6 * A) := by
      have hlt := Real.rpow_lt_rpow hr0.le hr2' hγ0
      have hu1γ : u1 ^ γ = (δ : ℝ) / (6 * A) := by
        dsimp [u1]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hγ0.ne', Real.rpow_one]
      rwa [hu1γ] at hlt
    have hδr_gt : 6 * A * r ^ (γ - 1) < (δ : ℝ) / r := by
      have h1 : 6 * A * r ^ γ < (δ : ℝ) := by
        have := (lt_div_iff₀ (by positivity : 0 < 6 * A)).mp hrγ_lt
        linarith
      have hrp : r ^ (γ - 1) = r ^ γ / r := by rw [Real.rpow_sub hr0, Real.rpow_one]
      rw [hrp, ← mul_div_assoc]
      exact div_lt_div_of_pos_right h1 hr0
    have hterm_gt : 3 * γ * C2 * r ^ (γ - 1) < evalGen L0 r * ((δ : ℝ) / r) := by
      have hG_lo : C1 / 2 ≤ evalGen L0 r := hb.1
      have hA_eq : (C1 / 2) * (6 * A * r ^ (γ - 1)) = 3 * γ * C2 * r ^ (γ - 1) := by
        dsimp [A]; field_simp [hC1.ne']; ring
      have hpos1 : 0 < 6 * A * r ^ (γ - 1) := by positivity
      calc 3 * γ * C2 * r ^ (γ - 1)
          = (C1 / 2) * (6 * A * r ^ (γ - 1)) := hA_eq.symm
        _ ≤ evalGen L0 r * (6 * A * r ^ (γ - 1)) := mul_le_mul_of_nonneg_right hG_lo hpos1.le
        _ < evalGen L0 r * ((δ : ℝ) / r) := mul_lt_mul_of_pos_left hδr_gt (by linarith)
    have hM_pos : 0 ≤ evalGen L0 r * ((M : ℝ) / (1 - r)) := by
      have : 0 < evalGen L0 r := by linarith [hb.1]
      have : 0 < 1 - r := by linarith
      positivity
    have hpos_d : 0 < derivGen L0 r + evalGen L0 r * ((δ : ℝ) / r + (M : ℝ) / (1 - r)) := by
      have : 0 < γ * C2 * r ^ (γ - 1) := by positivity
      linarith [hb.2.2.2.1]
    exact hpos_d.ne'
  -- Root 2 in (u2, uB): at any zero r ∈ [u2, uB], derivGen L_new r < 0!
  have hnew2 : ∃ r, u2 < r ∧ r < uB ∧ evalGen L_new r = 0 ∧ derivGen L_new r ≠ 0 := by
    have hcont : ContinuousOn (evalGen L_new) (Set.Icc u2 uB) :=
      (continuousOn_evalGen L_new).mono (fun u hu => ⟨lt_of_lt_of_le hu20 hu.1, by linarith [hu.2]⟩)
    obtain ⟨r, ⟨hr1, hr2⟩, hFr⟩ := intermediate_value_Icc' hu2_lt_uB.le hcont ⟨hF_uB_neg.le, hF_u2_pos.le⟩
    have hr1' : u2 < r := lt_of_le_of_ne hr1 (fun h => by subst h; linarith)
    have hr2' : r < uB := lt_of_le_of_ne hr2 (fun h => by subst h; linarith)
    have hr0 : 0 < r := lt_trans hu20 hr1'
    have hrC : r ≤ uC := (lt_trans hr2' huB_lt_uC).le
    refine ⟨r, hr1', hr2', hFr, ?_⟩
    rw [hderiv_at_zero r ⟨hr0, by linarith⟩ hFr]
    have hb := huC_bounds r ⟨hr0, hrC⟩
    -- 1. r > u2 = (8*δ/A)^(1/γ) => δ/r < (A/8) * r^(γ-1)
    have hδr_lt : (δ : ℝ) / r < (A / 8) * r ^ (γ - 1) := by
      have hgt := Real.rpow_lt_rpow hu20.le hr1' hγ0
      have hu2γ : u2 ^ γ = 8 * (δ : ℝ) / A := by
        dsimp [u2]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hγ0.ne', Real.rpow_one]
      rw [hu2γ] at hgt
      have h1 : (δ : ℝ) < (A / 8) * r ^ γ := by
        have := (div_lt_iff₀ hA).mp hgt; linarith
      have hrp : r ^ (γ - 1) = r ^ γ / r := by rw [Real.rpow_sub hr0, Real.rpow_one]
      rw [hrp, ← mul_div_assoc]
      exact div_lt_div_of_pos_right h1 hr0
    -- 2. r < uB = (A/(16*M))^(1/(1-γ)) => M < (A/16) * r^(γ-1), and 1-r > 1/2 => M/(1-r) < (A/8) * r^(γ-1)
    have hMr_lt : (M : ℝ) / (1 - r) < (A / 8) * r ^ (γ - 1) := by
      have h1mg : 0 < 1 - γ := by linarith
      have hlt := Real.rpow_lt_rpow hr0.le hr2' h1mg
      have huB1 : uB ^ (1 - γ) = A / (16 * (M : ℝ)) := by
        dsimp [uB]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1mg.ne', Real.rpow_one]
      rw [huB1] at hlt
      have hM_lt : (M : ℝ) < (A / 16) * r ^ (γ - 1) := by
        have h1 : (M : ℝ) * r ^ (1 - γ) < A / 16 := by
          have := (lt_div_iff₀ (by positivity)).mp hlt; linarith
        have hinv : r ^ (γ - 1) = (r ^ (1 - γ))⁻¹ := by
          rw [← Real.rpow_neg hr0.le]; congr 1; ring
        rw [hinv, ← div_eq_mul_inv]
        exact (lt_div_iff₀ (Real.rpow_pos_of_pos hr0 _)).mpr h1
      have h1mr : (1 : ℝ) / 2 < 1 - r := by linarith
      have hdiv : (M : ℝ) / (1 - r) < 2 * (M : ℝ) := by
        rw [div_lt_iff₀ (by linarith)]; nlinarith
      linarith
    have hG_le_C1 : evalGen L0 r ≤ C1 := by
      have : 0 ≤ (1 / 2) * C2 * r ^ γ := by positivity
      linarith [hb.2.2.1]
    have hG_pos : 0 < evalGen L0 r := by linarith [hb.1]
    have hsum_lt : evalGen L0 r * ((δ : ℝ) / r + (M : ℝ) / (1 - r)) < (1 / 4) * γ * C2 * r ^ (γ - 1) := by
      have hcomb : (δ : ℝ) / r + (M : ℝ) / (1 - r) < (A / 4) * r ^ (γ - 1) := by linarith
      have hA4 : C1 * ((A / 4) * r ^ (γ - 1)) = (1 / 4) * γ * C2 * r ^ (γ - 1) := by
        dsimp [A]; field_simp [hC1.ne']
      calc evalGen L0 r * ((δ : ℝ) / r + (M : ℝ) / (1 - r))
          < evalGen L0 r * ((A / 4) * r ^ (γ - 1)) := mul_lt_mul_of_pos_left hcomb hG_pos
        _ ≤ C1 * ((A / 4) * r ^ (γ - 1)) := mul_le_mul_of_nonneg_right hG_le_C1 (by positivity)
        _ = (1 / 4) * γ * C2 * r ^ (γ - 1) := hA4
    have hneg_d : derivGen L0 r + evalGen L0 r * ((δ : ℝ) / r + (M : ℝ) / (1 - r)) < 0 := by
      have : 0 < γ * C2 * r ^ (γ - 1) := by positivity
      linarith [hb.2.2.2.2]
    exact hneg_d.ne
  -- Root 3 in (u3, uC): at any zero r ∈ [u3, uC], derivGen L_new r > 0!
  have hnew3 : ∃ r, u3 < r ∧ r < uC ∧ evalGen L_new r = 0 ∧ derivGen L_new r ≠ 0 := by
    have hcont : ContinuousOn (evalGen L_new) (Set.Icc u3 uC) :=
      (continuousOn_evalGen L_new).mono (fun u hu => ⟨lt_of_lt_of_le hu30 hu.1, by linarith [hu.2]⟩)
    obtain ⟨r, ⟨hr1, hr2⟩, hFr⟩ := intermediate_value_Icc hu3_lt_uC.le hcont ⟨hF_u3_neg.le, hF_uC_pos.le⟩
    have hr1' : u3 < r := lt_of_le_of_ne hr1 (fun h => by subst h; linarith)
    have hr2' : r < uC := lt_of_le_of_ne hr2 (fun h => by subst h; linarith)
    have hr0 : 0 < r := lt_trans hu30 hr1'
    refine ⟨r, hr1', hr2', hFr, ?_⟩
    rw [hderiv_at_zero r ⟨hr0, by linarith⟩ hFr]
    have hb := huC_bounds r ⟨hr0, hr2'.le⟩
    -- r > u3 = (4*A/M)^(1/(1-γ)) => M > 4*A*r^(γ-1) => M/(1-r) > 4*A*r^(γ-1)
    -- => G(r) * M/(1-r) > (C1/2)*4*A*r^(γ-1) = 2*γ*C2*r^(γ-1) > (3/2)*γ*C2*r^(γ-1) >= -G'(r)!
    have hMr_gt : 4 * A * r ^ (γ - 1) < (M : ℝ) / (1 - r) := by
      have h1mg : 0 < 1 - γ := by linarith
      have hgt := Real.rpow_lt_rpow hu30.le hr1' h1mg
      have hu31 : u3 ^ (1 - γ) = 4 * A / (M : ℝ) := by
        dsimp [u3]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1mg.ne', Real.rpow_one]
      rw [hu31] at hgt
      have hM_gt : 4 * A * r ^ (γ - 1) < (M : ℝ) := by
        have h1 : 4 * A < (M : ℝ) * r ^ (1 - γ) := by
          have := (div_lt_iff₀ hMp).mp hgt; linarith
        have hinv : r ^ (γ - 1) = (r ^ (1 - γ))⁻¹ := by
          rw [← Real.rpow_neg hr0.le]; congr 1; ring
        rw [hinv, ← div_eq_mul_inv]
        exact (div_lt_iff₀ (Real.rpow_pos_of_pos hr0 _)).mpr h1
      have hlt_div : (M : ℝ) < (M : ℝ) / (1 - r) := by
        rw [lt_div_iff₀ (by linarith)]; nlinarith
      linarith
    have hterm_gt : 2 * γ * C2 * r ^ (γ - 1) < evalGen L0 r * ((M : ℝ) / (1 - r)) := by
      have hG_lo : C1 / 2 ≤ evalGen L0 r := hb.1
      have hA_eq : (C1 / 2) * (4 * A * r ^ (γ - 1)) = 2 * γ * C2 * r ^ (γ - 1) := by
        dsimp [A]; field_simp [hC1.ne']; ring
      calc 2 * γ * C2 * r ^ (γ - 1)
          = (C1 / 2) * (4 * A * r ^ (γ - 1)) := hA_eq.symm
        _ ≤ evalGen L0 r * (4 * A * r ^ (γ - 1)) := mul_le_mul_of_nonneg_right hG_lo (by positivity)
        _ < evalGen L0 r * ((M : ℝ) / (1 - r)) := mul_lt_mul_of_pos_left hMr_gt (by linarith)
    have hδ_pos' : 0 ≤ evalGen L0 r * ((δ : ℝ) / r) := by
      have : 0 < evalGen L0 r := by linarith [hb.1]
      positivity
    have hpos_d : 0 < derivGen L0 r + evalGen L0 r * ((δ : ℝ) / r + (M : ℝ) / (1 - r)) := by
      have : 0 < γ * C2 * r ^ (γ - 1) := by positivity
      linarith [hb.2.2.2.1]
    exact hpos_d.ne'
  -- 10. Persist the R old simple roots in (uC, 1)!
  have hclose_uC : ∀ u ∈ Set.Ico uC 1,
      |evalGen L_new u - evalGen L0 u| < ε ∧ |derivGen L_new u - derivGen L0 u| < ε := by
    intro u hu
    have hu0 : 0 < u := lt_of_lt_of_le huC0 hu.1
    have hu1 : u < 1 := hu.2
    have hur_le : u ^ (-(δ : ℝ)) ≤ uC ^ (-(δ : ℝ)) := by
      rw [Real.rpow_neg hu0.le, Real.rpow_neg huC0.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos huC0 _) (Real.rpow_le_rpow huC0.le hu.1 hδr.le)
    have h1mu_le : (1 - u) ^ M ≤ (1 - uC) ^ M :=
      pow_le_pow_left₀ (by linarith) (by linarith [hu.1]) M
    have h1 : (c_new : ℝ) * u ^ (-(δ : ℝ)) ≤ 2 * C1 := by
      have hpos : 0 < uC ^ (-(δ : ℝ)) := Real.rpow_pos_of_pos huC0 _
      calc (c_new : ℝ) * u ^ (-(δ : ℝ))
          ≤ (c_new : ℝ) * uC ^ (-(δ : ℝ)) := mul_le_mul_of_nonneg_left hur_le hc_pos.le
        _ ≤ C1 * uC ^ (-(δ : ℝ)) := mul_le_mul_of_nonneg_right hc_lt_C1.le hpos.le
        _ ≤ C1 * 2 := mul_le_mul_of_nonneg_left huC_rpow_lt2.le hC1.le
        _ = 2 * C1 := mul_comm C1 2
    have hpert_le : (c_new : ℝ) * u ^ (-(δ : ℝ)) * (1 - u) ^ M ≤ 2 * C1 * (1 - uC) ^ M := by
      have hp : 0 ≤ (1 - u) ^ M := pow_nonneg (by linarith) M
      have h2 : (c_new : ℝ) * u ^ (-(δ : ℝ)) * (1 - u) ^ M ≤ 2 * C1 * (1 - u) ^ M :=
        mul_le_mul_of_nonneg_right h1 hp
      exact h2.trans (mul_le_mul_of_nonneg_left h1mu_le (by positivity))
    constructor
    · rw [hLnew_eval u, sub_sub_cancel_left, abs_neg,
        abs_of_pos (mul_pos (mul_pos hc_pos (Real.rpow_pos_of_pos hu0 _)) (pow_pos (by linarith) M))]
      exact lt_of_le_of_lt hpert_le hpow_ε
    · rw [hLnew_deriv u ⟨hu0, hu1⟩, add_sub_cancel_left]
      have hpos_d : 0 < (c_new : ℝ) * u ^ (-(δ : ℝ)) * (1 - u) ^ M * ((δ : ℝ) / u + (M : ℝ) / (1 - u)) := by
        have : 0 < 1 - u := by linarith
        have : 0 < u ^ (-(δ : ℝ)) := Real.rpow_pos_of_pos hu0 _
        positivity
      rw [abs_of_pos hpos_d]
      -- Bound (c_new * u^(-δ) * (1-u)^M) * (δ/u + M/(1-u)) <= 2*C1*(1-uC)^M * (1/uC + M/(1-uC)) < ε!
      -- Notice (1-u)^M * (M/(1-u)) = M * (1-u)^(M-1) <= M * (1-uC)^(M-1) = (1-uC)^M * (M/(1-uC))!
      have hterm1 : (c_new : ℝ) * u ^ (-(δ : ℝ)) * (1 - u) ^ M * ((δ : ℝ) / u) ≤
          2 * C1 * (1 - uC) ^ M * (1 / uC) := by
        have hδu : (δ : ℝ) / u ≤ 1 / uC := by
          calc (δ : ℝ) / u ≤ 1 / u := div_le_div_of_nonneg_right hδ_lt1.le hu0.le
            _ ≤ 1 / uC := one_div_le_one_div_of_le huC0 hu.1
        have h1mC : 0 ≤ 1 - uC := by linarith
        exact mul_le_mul hpert_le hδu (div_nonneg hδr.le hu0.le)
          (mul_nonneg (mul_nonneg zero_le_two hC1.le) (pow_nonneg h1mC M))
      have hterm2 : (c_new : ℝ) * u ^ (-(δ : ℝ)) * (1 - u) ^ M * ((M : ℝ) / (1 - u)) ≤
          2 * C1 * (1 - uC) ^ M * ((M : ℝ) / (1 - uC)) := by
        have hpow_m1 : (1 - u) ^ M * ((M : ℝ) / (1 - u)) = (M : ℝ) * (1 - u) ^ (M - 1) := by
          cases M with
          | zero => omega
          | succ k => simp [pow_succ]; field_simp [(by linarith : 1 - u ≠ 0)]
        have hpow_m1C : (1 - uC) ^ M * ((M : ℝ) / (1 - uC)) = (M : ℝ) * (1 - uC) ^ (M - 1) := by
          cases M with
          | zero => omega
          | succ k => simp [pow_succ]; field_simp [(by linarith : 1 - uC ≠ 0)]
        rw [mul_assoc, hpow_m1, mul_assoc (2 * C1), hpow_m1C]
        have hm1 : (1 - u) ^ (M - 1) ≤ (1 - uC) ^ (M - 1) :=
          pow_le_pow_left₀ (by linarith) (by linarith [hu.1]) (M - 1)
        exact mul_le_mul h1 (mul_le_mul_of_nonneg_left hm1 hMp.le)
          (mul_nonneg hMp.le (pow_nonneg (by linarith) (M - 1)))
          (mul_nonneg zero_le_two hC1.le)
      calc (c_new : ℝ) * u ^ (-(δ : ℝ)) * (1 - u) ^ M * ((δ : ℝ) / u + (M : ℝ) / (1 - u))
          = (c_new : ℝ) * u ^ (-(δ : ℝ)) * (1 - u) ^ M * ((δ : ℝ) / u) +
            (c_new : ℝ) * u ^ (-(δ : ℝ)) * (1 - u) ^ M * ((M : ℝ) / (1 - u)) := mul_add _ _ _
        _ ≤ 2 * C1 * (1 - uC) ^ M * (1 / uC) +
            2 * C1 * (1 - uC) ^ M * ((M : ℝ) / (1 - uC)) := add_le_add hterm1 hterm2
        _ = 2 * C1 * (1 - uC) ^ M * (1 / uC + (M : ℝ) / (1 - uC)) := (mul_add _ _ _).symm
        _ < ε := hpow_dε
  obtain ⟨old_nr, hold_nr⟩ := hold_pers (evalGen L_new) (derivGen L_new)
    (fun u hu => hasDerivAt_evalGen L_new hu.1 hu.2) hclose_uC
  -- 11. Assemble all R + 3 = 3*(m+1) strictly increasing simple roots!
  obtain ⟨ra, hra1, hra2, hra3, hra4⟩ := hnew1
  obtain ⟨rb, hrb1, hrb2, hrb3, hrb4⟩ := hnew2
  obtain ⟨rc, hrc1, hrc2, hrc3, hrc4⟩ := hnew3
  have hra := And.intro hra1 (And.intro hra2 (And.intro hra3 hra4))
  have hrb := And.intro hrb1 (And.intro hrb2 (And.intro hrb3 hrb4))
  have hrc := And.intro hrc1 (And.intro hrc2 (And.intro hrc3 hrc4))
  have hR3 : 3 * (m + 1) = R + 3 := by dsimp [R]; omega
  let new_roots : Fin (3 * (m + 1)) → ℝ := fun k =>
    if h0 : k.1 = 0 then ra
    else if h1 : k.1 = 1 then rb
    else if h2 : k.1 = 2 then rc
    else old_nr ⟨k.1 - 3, by omega⟩
  have hrest_new_nodup : ((L0).map Prod.snd).Nodup := by
    rw [hL0_eq]
    have hnd := I.terms_nodup
    have hinj : Function.Injective (fun p : ℚ × ℚ => (p.1 - I.a1, p.2)) := by
      intro p1 p2 hp
      simp only [Prod.mk.injEq, sub_left_inj] at hp
      exact Prod.ext hp.1 hp.2
    have hmap : ((shiftScale sgn I.a1 I.terms).map Prod.snd) =
        (I.terms.map Prod.snd).map (fun p => (p.1 - I.a1, p.2)) := by
      simp [shiftScale, List.map_map]
    rw [hmap]
    exact hnd.map hinj
  exact ⟨{
    c1 := -c_new
    c2 := c1'
    a1 := -δ
    a2 := 0
    b1 := (M : ℚ)
    b2 := I.b1
    rest := (c2', γq, I.b2) :: rest'
    s := I.s - I.a1
    len_eq := by simp [rest', shiftScale]; have := I.len_eq; omega
    hc1 := neg_ne_zero.mpr (by exact_mod_cast hc_pos.ne')
    hc2 := by
      have h : (c1' : ℝ) ≠ 0 := hC1.ne'
      exact_mod_cast h
    hrest_c := by
      intro term ht
      simp only [List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact_mod_cast (by linarith : (c2' : ℝ) ≠ 0)
      · rcases List.mem_map.mp ht with ⟨orig, horig, rfl⟩
        exact mul_ne_zero hsgn_ne (I.hrest_c orig horig)
    hopp := by
      push_cast
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hc_pos) hC1
    ha_lt := by linarith
    ha_gap := by
      have : δ < 1 / 16 := lt_trans hδ_lt_γ I.ha_gap
      linarith
    hrest_a := by
      intro term ht
      simp only [List.mem_cons] at ht
      rcases ht with rfl | ht
      · dsimp [γq]; linarith [I.ha_lt]
      · have hgt := hrest'_a term ht
        have : (0 : ℝ) < (term.2.1 : ℝ) := lt_trans hγ0 hgt
        exact_mod_cast this
    hrest_nodup := by
      simp only [L0, List.map_cons, List.nodup_cons] at hrest_new_nodup ⊢
      exact hrest_new_nodup.2
    hmem0 := by
      have h0 : (I.s, (0 : ℚ)) ∈ I.terms.map Prod.snd := I.hmem0
      have hmap : (((c1', 0, I.b1) :: (c2', γq, I.b2) :: rest').map Prod.snd) =
          (I.terms.map Prod.snd).map (fun p => (p.1 - I.a1, p.2)) := by
        change (L0.map Prod.snd) = _
        rw [hL0_eq]; simp [shiftScale, List.map_map]
      rw [List.map_cons]
      refine List.mem_cons_of_mem _ ?_
      rw [hmap]
      exact List.mem_map_of_mem (f := fun p : ℚ × ℚ => (p.1 - I.a1, p.2)) h0
    hmem1 := by
      have h1 : (I.s + 1, (0 : ℚ)) ∈ I.terms.map Prod.snd := I.hmem1
      have hmap : (((c1', 0, I.b1) :: (c2', γq, I.b2) :: rest').map Prod.snd) =
          (I.terms.map Prod.snd).map (fun p => (p.1 - I.a1, p.2)) := by
        change (L0.map Prod.snd) = _
        rw [hL0_eq]; simp [shiftScale, List.map_map]
      rw [List.map_cons]
      refine List.mem_cons_of_mem _ ?_
      rw [hmap]
      have heq : (I.s - I.a1 + 1, (0 : ℚ)) = ((I.s + 1) - I.a1, (0 : ℚ)) := by
        ext <;> ring
      rw [heq]
      exact List.mem_map_of_mem (f := fun p : ℚ × ℚ => (p.1 - I.a1, p.2)) h1
    roots := new_roots
    roots_mono := by
      intro i j hij
      have hlt_ij : i.1 < j.1 := hij
      dsimp only [new_roots]
      split_ifs <;> try omega
      · linarith [hra.2.1, hu1_lt_u2, hrb.1]
      · linarith [hra.2.1, hu1_lt_u2, hu2_lt_uB, huB_lt_u3, hrc.1]
      · linarith [hra.2.1, hu1_lt_uC, (hold_nr ⟨j.1 - 3, by omega⟩).1, (hold_in ⟨j.1 - 3, by omega⟩).1]
      · linarith [hrb.2.1, huB_lt_u3, hrc.1]
      · linarith [hrb.2.1, huB_lt_uC, (hold_nr ⟨j.1 - 3, by omega⟩).1, (hold_in ⟨j.1 - 3, by omega⟩).1]
      · linarith [hrc.2.1, (hold_nr ⟨j.1 - 3, by omega⟩).1, (hold_in ⟨j.1 - 3, by omega⟩).1]
      · have hbi := (hold_nr ⟨i.1 - 3, by omega⟩).2.1
        have haj := (hold_nr ⟨j.1 - 3, by omega⟩).1
        have hdis := hold_disj ⟨i.1 - 3, by omega⟩ ⟨j.1 - 3, by omega⟩ (by simp [Fin.lt_def]; omega)
        linarith
    roots_pos := by
      intro k; dsimp only [new_roots]
      split_ifs
      · linarith [hra.1]
      · linarith [hrb.1]
      · linarith [hrc.1]
      · linarith [(hold_nr ⟨k.1 - 3, by omega⟩).1, (hold_in ⟨k.1 - 3, by omega⟩).1]
    roots_lt1 := by
      intro k; dsimp only [new_roots]
      split_ifs
      · linarith [hra.2.1, hu1_lt_uC]
      · linarith [hrb.2.1, huB_lt_uC]
      · linarith [hrc.2.1]
      · linarith [(hold_nr ⟨k.1 - 3, by omega⟩).2.1, (hold_in ⟨k.1 - 3, by omega⟩).2.2.2]
    roots_zero := by
      intro k; dsimp only [new_roots]
      change evalGen L_new _ = 0
      split_ifs
      · exact hra.2.2.1
      · exact hrb.2.2.1
      · exact hrc.2.2.1
      · exact (hold_nr ⟨k.1 - 3, by omega⟩).2.2.1
    roots_simple := by
      intro k; dsimp only [new_roots]
      change derivGen L_new _ ≠ 0
      split_ifs
      · exact hra.2.2.2
      · exact hrb.2.2.2
      · exact hrc.2.2.2
      · exact (hold_nr ⟨k.1 - 3, by omega⟩).2.2.2
  },
  Nat.cast_ne_zero.mpr (by omega),
  (by intro h; dsimp only at h; have : M = 1 := by exact_mod_cast h
      omega),
  fun r => by
    have htail_eq : ((c1', (0 : ℚ), I.b1) :: (c2', γq, I.b2) :: rest') = L0 := rfl
    change evalGen L0 (I.roots r) = 0 ∧ derivGen L0 (I.roots r) ≠ 0
    exact ⟨hG_zero r, hG_simple r⟩⟩

theorem stepInsert_exists {m : ℕ} (hm : 1 ≤ m) (I : GenInv m) : Nonempty (GenInv (m + 1)) :=
  let ⟨I', _⟩ := stepInsert_switchable hm I
  ⟨I'⟩

/-- Prove `Nonempty (GenInv k)` for EVERY codimension `k ≥ 1` by induction! -/
theorem exists_genInv : ∀ k : ℕ, 1 ≤ k → Nonempty (GenInv k)
  | 0, h => absurd h (by omega)
  | 1, _ => ⟨baseCase⟩
  | k + 1, h =>
    if h1 : 1 ≤ k then
      let ⟨I⟩ := exists_genInv k h1
      stepInsert_exists h1 I
    else by
      have hk0 : k = 0 := by omega
      subst hk0
      exact ⟨baseCase⟩

/-! ## Section 5: Clearing Denominators to Exact Integer Polynomials `f, g ∈ ℤ[X, Y]` -/

/-- Common positive denominator of all rational exponents `(a, b)` in a list. -/
def expDenom (L : List (ℚ × ℚ × ℚ)) : ℕ :=
  L.foldr (fun t acc => Nat.lcm (Nat.lcm t.2.1.den t.2.2.den) acc) 1

lemma expDenom_pos (L : List (ℚ × ℚ × ℚ)) : 0 < expDenom L := by
  induction L with
  | nil => simp [expDenom]
  | cons hd tl ih =>
    simp only [expDenom, List.foldr_cons]
    exact Nat.lcm_pos (Nat.lcm_pos hd.2.1.pos hd.2.2.pos) ih

lemma dvd_expDenom_a {L : List (ℚ × ℚ × ℚ)} {t : ℚ × ℚ × ℚ} (ht : t ∈ L) :
    t.2.1.den ∣ expDenom L := by
  induction L with
  | nil => simp at ht
  | cons hd tl ih =>
    simp only [expDenom, List.foldr_cons]
    rcases List.mem_cons.mp ht with rfl | ht
    · exact dvd_trans (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_left _ _)
    · exact dvd_trans (ih ht) (Nat.dvd_lcm_right _ _)

lemma dvd_expDenom_b {L : List (ℚ × ℚ × ℚ)} {t : ℚ × ℚ × ℚ} (ht : t ∈ L) :
    t.2.2.den ∣ expDenom L := by
  induction L with
  | nil => simp at ht
  | cons hd tl ih =>
    simp only [expDenom, List.foldr_cons]
    rcases List.mem_cons.mp ht with rfl | ht
    · exact dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_left _ _)
    · exact dvd_trans (ih ht) (Nat.dvd_lcm_right _ _)

/-- Common positive denominator of all rational coefficients `c` in a list. -/
def coeffDenom (L : List (ℚ × ℚ × ℚ)) : ℕ :=
  L.foldr (fun t acc => Nat.lcm t.1.den acc) 1

lemma coeffDenom_pos (L : List (ℚ × ℚ × ℚ)) : 0 < coeffDenom L := by
  induction L with
  | nil => simp [coeffDenom]
  | cons hd tl ih =>
    simp only [coeffDenom, List.foldr_cons]
    exact Nat.lcm_pos hd.1.pos ih

lemma dvd_coeffDenom {L : List (ℚ × ℚ × ℚ)} {t : ℚ × ℚ × ℚ} (ht : t ∈ L) :
    t.1.den ∣ coeffDenom L := by
  induction L with
  | nil => simp at ht
  | cons hd tl ih =>
    simp only [coeffDenom, List.foldr_cons]
    rcases List.mem_cons.mp ht with rfl | ht
    · exact Nat.dvd_lcm_left _ _
    · exact dvd_trans (ih ht) (Nat.dvd_lcm_right _ _)

/-- Exact integer numerator when multiplying `q : ℚ` by a multiple `M : ℕ` of `q.den`. -/
def ratMulInt (M : ℕ) (q : ℚ) : ℤ := q.num * ((M / q.den : ℕ) : ℤ)

lemma ratMulInt_cast {M : ℕ} {q : ℚ} (hdvd : q.den ∣ M) :
    ((ratMulInt M q : ℤ) : ℝ) = (M : ℝ) * (q : ℝ) := by
  dsimp [ratMulInt]
  have hden : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.pos.ne'
  have hM : ((M / q.den : ℕ) : ℝ) * (q.den : ℝ) = (M : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel hdvd
  rw [Rat.cast_def]
  push_cast
  rw [mul_div_assoc', eq_div_iff hden]
  calc (q.num : ℝ) * ((M / q.den : ℕ) : ℝ) * (q.den : ℝ)
      = (q.num : ℝ) * (((M / q.den : ℕ) : ℝ) * (q.den : ℝ)) := by ring
    _ = (q.num : ℝ) * (M : ℝ) := by rw [hM]
    _ = (M : ℝ) * (q.num : ℝ) := by ring


/-! ## Section 6: Direct Lifting to Shared-Support Bivariate Laurent & Polynomial Systems -/

/-- **Theorem 1 (Laurent form): `HasLaurentSystem 2 k (3 * k)` for EVERY `k ≥ 1`.**
    Shifting `I.terms` by `-I.s` puts BOTH `(0, 0)` and `(1, 0)` in its support; scaling by
    `D = expDenom L` puts BOTH `(0, 0)` and `(D, 0)` in the support of `g`, so the union of
    supports of `f(x, y) = x^D + y^D - 1` and `g(x, y)` has size `≤ (k + 2) + 1 = 2 + k + 1`! -/
theorem bivariate_codim_hasLaurent (k : ℕ) (hk : 1 ≤ k) : HasLaurentSystem 2 k (3 * k) := by
  obtain ⟨I⟩ := exists_genInv k hk
  let L : List (ℚ × ℚ × ℚ) := shiftScale 1 I.s I.terms
  have hL_len : L.length = k + 2 := by
    simp [L, shiftScale, GenInv.terms, I.len_eq]
  have hL_nodup : (L.map Prod.snd).Nodup := by
    have hmap : L.map Prod.snd = (I.terms.map Prod.snd).map (fun p => (p.1 - I.s, p.2)) := by
      simp [L, shiftScale, List.map_map]
    rw [hmap]
    exact I.terms_nodup.map (fun p1 p2 hp => by
      simp only [Prod.mk.injEq, sub_left_inj] at hp; exact Prod.ext hp.1 hp.2)
  have hL_mem0 : ((0 : ℚ), (0 : ℚ)) ∈ L.map Prod.snd := by
    have hmap : L.map Prod.snd = (I.terms.map Prod.snd).map (fun p => (p.1 - I.s, p.2)) := by
      simp [L, shiftScale, List.map_map]
    rw [hmap]
    have heq : ((0 : ℚ), (0 : ℚ)) = (I.s - I.s, 0) := by ext <;> ring
    rw [heq]; exact List.mem_map_of_mem I.hmem0
  have hL_mem1 : ((1 : ℚ), (0 : ℚ)) ∈ L.map Prod.snd := by
    have hmap : L.map Prod.snd = (I.terms.map Prod.snd).map (fun p => (p.1 - I.s, p.2)) := by
      simp [L, shiftScale, List.map_map]
    rw [hmap]
    have heq : ((1 : ℚ), (0 : ℚ)) = ((I.s + 1) - I.s, 0) := by ext <;> ring
    rw [heq]; exact List.mem_map_of_mem I.hmem1
  -- Roots of L coincide with I.roots and remain simple!
  have hL_zero : ∀ r : Fin (3 * k), evalGen L (I.roots r) = 0 := by
    intro r
    rw [evalGen_shiftScale 1 I.s I.terms (I.roots_pos r), I.terms_zero r, mul_zero]
  have hL_simple : ∀ r : Fin (3 * k), derivGen L (I.roots r) ≠ 0 := by
    intro r
    have hu0 := I.roots_pos r
    have hu1 := I.roots_lt1 r
    have hd1 := hasDerivAt_evalGen L hu0 hu1
    have hfun : evalGen L =ᶠ[nhds (I.roots r)]
        (fun u => (1 : ℝ) * u ^ (-(I.s : ℝ)) * evalGen I.terms u) := by
      filter_upwards [Ioi_mem_nhds hu0] with u hu
      simpa using evalGen_shiftScale 1 I.s I.terms hu
    have hd2 : HasDerivAt (fun u => (1 : ℝ) * u ^ (-(I.s : ℝ)) * evalGen I.terms u)
        ((1 : ℝ) * (I.roots r) ^ (-(I.s : ℝ)) * derivGen I.terms (I.roots r)) (I.roots r) := by
      have hp : HasDerivAt (fun u : ℝ => (1 : ℝ) * u ^ (-(I.s : ℝ)))
          ((1 : ℝ) * (-(I.s : ℝ) * (I.roots r) ^ (-(I.s : ℝ) - 1))) (I.roots r) :=
        (Real.hasDerivAt_rpow_const (Or.inl hu0.ne')).const_mul _
      have hm := hp.mul (hasDerivAt_evalGen I.terms hu0 hu1)
      rw [I.terms_zero r, mul_zero, zero_add] at hm
      exact hm
    rw [(hd1.congr_of_eventuallyEq hfun.symm).unique hd2]
    have hpow_ne : (I.roots r) ^ (-(I.s : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hu0 _).ne'
    exact mul_ne_zero (by simpa using hpow_ne) (I.terms_simple r)
  let D : ℕ := expDenom L
  have hD : 0 < D := expDenom_pos L
  have hD_ne : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  -- Map each term (c, a, b) ∈ L to integer exponent vector ![D*a, D*b] : Fin 2 → ℤ
  let toExp : ℚ × ℚ → (Fin 2 → ℤ) := fun p => ![ratMulInt D p.1, ratMulInt D p.2]
  have htoExp_inj : Set.InjOn toExp {p | p ∈ L.map Prod.snd} := by
    intro p1 hp1 p2 hp2 heq
    rcases List.mem_map.mp hp1 with ⟨t1, ht1, rfl⟩
    rcases List.mem_map.mp hp2 with ⟨t2, ht2, rfl⟩
    have e0 : ratMulInt D t1.2.1 = ratMulInt D t2.2.1 := congrFun heq 0
    have e1 : ratMulInt D t1.2.2 = ratMulInt D t2.2.2 := congrFun heq 1
    have r0 : (D : ℝ) * (t1.2.1 : ℝ) = (D : ℝ) * (t2.2.1 : ℝ) := by
      rw [← ratMulInt_cast (dvd_expDenom_a ht1), ← ratMulInt_cast (dvd_expDenom_a ht2)]; exact_mod_cast e0
    have r1 : (D : ℝ) * (t1.2.2 : ℝ) = (D : ℝ) * (t2.2.2 : ℝ) := by
      rw [← ratMulInt_cast (dvd_expDenom_b ht1), ← ratMulInt_cast (dvd_expDenom_b ht2)]; exact_mod_cast e1
    exact Prod.ext (by exact_mod_cast mul_left_cancel₀ hD_ne r0)
      (by exact_mod_cast mul_left_cancel₀ hD_ne r1)
  let e00 : Fin 2 → ℤ := 0
  let eD0 : Fin 2 → ℤ := ![(D : ℤ), 0]
  let e0D : Fin 2 → ℤ := ![0, (D : ℤ)]
  have htoExp00 : toExp (0, 0) = e00 := by
    ext j; fin_cases j <;> simp [toExp, e00, ratMulInt]
  have htoExpD0 : toExp (1, 0) = eD0 := by
    ext j; fin_cases j <;> simp [toExp, eD0, ratMulInt]
  -- Support Finset of g: image of L.map Prod.snd under toExp (card ≤ L.length = k + 2!)
  let Sg : Finset (Fin 2 → ℤ) := (L.map (fun t => toExp t.2)).toFinset
  have hSg_card : Sg.card ≤ k + 2 := by
    calc Sg.card ≤ (L.map (fun t => toExp t.2)).length := List.toFinset_card_le _
      _ = L.length := List.length_map _
      _ = k + 2 := hL_len
  have he00_Sg : e00 ∈ Sg := by
    rw [← htoExp00]; simp only [Sg, List.mem_toFinset, List.mem_map]
    rcases List.mem_map.mp hL_mem0 with ⟨t, ht, hteq⟩
    exact ⟨t, ht, by rw [hteq]⟩
  have heD0_Sg : eD0 ∈ Sg := by
    rw [← htoExpD0]; simp only [Sg, List.mem_toFinset, List.mem_map]
    rcases List.mem_map.mp hL_mem1 with ⟨t, ht, hteq⟩
    exact ⟨t, ht, by rw [hteq]⟩
  -- Shared total support S = insert e0D Sg has 0 ∈ S and S.card ≤ k + 3 = 2 + k + 1!
  let S : Finset (Fin 2 → ℤ) := insert e0D Sg
  have h0S : (0 : Fin 2 → ℤ) ∈ S := Finset.mem_insert_of_mem he00_Sg
  have hScard : S.card ≤ 2 + k + 1 := by
    have h1 : S.card ≤ Sg.card + 1 := Finset.card_insert_le e0D Sg
    omega
  -- Define LaurentSystem 2: lsys 0 = x^D + y^D - 1, lsys 1 = ∑_{t ∈ L} t.1 * x^(D*a) * y^(D*b)
  let gPoly : LaurentPoly 2 := {
    support := Sg
    coeff := fun α =>
      if h : ∃ t ∈ L, toExp t.2 = α then (h.choose.1 : ℝ) else 0
  }
  let fPoly : LaurentPoly 2 := {
    support := {eD0, e0D, e00}
    coeff := fun α => if α = eD0 then 1 else if α = e0D then 1 else if α = e00 then -1 else 0
  }
  let lsys : LaurentSystem 2 := fun i => if i = 0 then fPoly else gPoly
  have hsub : ∀ i : Fin 2, (lsys i).support ⊆ S := by
    intro i α hα
    fin_cases i
    · change α ∈ ({eD0, e0D, e00} : Finset (Fin 2 → ℤ)) at hα
      simp only [Finset.mem_insert, Finset.mem_singleton] at hα
      rcases hα with rfl | rfl | rfl
      · exact Finset.mem_insert_of_mem heD0_Sg
      · exact Finset.mem_insert_self _ _
      · exact h0S
    · change α ∈ Sg at hα
      exact Finset.mem_insert_of_mem hα
  -- Distinctness of the 3 monomials of fPoly
  have hne_D0_0D : eD0 ≠ e0D := by
    intro h; have := congrFun h 0; simp [eD0, e0D] at this; omega
  have hne_D0_00 : eD0 ≠ e00 := by
    intro h; have := congrFun h 0; simp [eD0, e00] at this; omega
  have hne_0D_00 : e0D ≠ e00 := by
    intro h; have := congrFun h 1; simp [e0D, e00] at this; omega
  -- Helper: evaluate gPoly and its log-derivatives at (u^(1/D), (1-u)^(1/D))!
  have hL_nodup_toExp : (L.map (fun t => toExp t.2)).Nodup := by
    have hmap : L.map (fun t => toExp t.2) = (L.map Prod.snd).map toExp := by
      simp [List.map_map]
    rw [hmap]
    exact (List.nodup_map_iff_inj_on hL_nodup).mpr (fun a ha b hb hab => htoExp_inj ha hb hab)
  have hg_coeff : ∀ t ∈ L, gPoly.coeff (toExp t.2) = (t.1 : ℝ) := by
    intro t ht
    dsimp only [gPoly]
    have hex : ∃ t' ∈ L, toExp t'.2 = toExp t.2 := ⟨t, ht, rfl⟩
    rw [dif_pos hex]
    have hch_mem := hex.choose_spec.1
    have hch_exp : hex.choose.2 = t.2 :=
      htoExp_inj (List.mem_map_of_mem hch_mem) (List.mem_map_of_mem ht) hex.choose_spec.2
    -- Since L.map Prod.snd is Nodup, t' = t!
    have huniq : ∀ M : List (ℚ × ℚ × ℚ), (M.map Prod.snd).Nodup →
        ∀ x ∈ M, ∀ y ∈ M, x.2 = y.2 → x = y := by
      intro M hnd
      induction M with
      | nil => intro x hx; simp at hx
      | cons hd tl ih =>
        simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
        intro x hx y hy hxy
        simp only [List.mem_cons] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · rfl
        · exfalso; exact hnd.1 ⟨y, hy, hxy.symm⟩
        · exfalso; exact hnd.1 ⟨x, hx, hxy⟩
        · exact ih hnd.2 x hx y hy hxy
    have hteq : hex.choose = t := huniq L hL_nodup hex.choose hch_mem t ht hch_exp
    rw [hteq]
  -- Helper: sum over Sg equals list sum over L!
  have hsum_Sg : ∀ (φ : (Fin 2 → ℤ) → ℝ),
      ∑ α ∈ Sg, φ α = (L.map (fun t => φ (toExp t.2))).sum := by
    intro φ
    dsimp only [Sg]
    rw [List.sum_toFinset _ hL_nodup_toExp, List.map_map]
    rfl
  have hmono_eval : ∀ (u : ℝ), 0 < u → u < 1 → ∀ t ∈ L,
      evalLaurentMono (toExp t.2) ![u ^ ((1 : ℝ) / (D : ℝ)), (1 - u) ^ ((1 : ℝ) / (D : ℝ))] =
        u ^ (t.2.1 : ℝ) * (1 - u) ^ (t.2.2 : ℝ) := by
    intro u hu0 hu1 t ht
    unfold evalLaurentMono toExp
    rw [Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    have h1 : (u ^ ((1 : ℝ) / (D : ℝ))) ^ (ratMulInt D t.2.1) = u ^ (t.2.1 : ℝ) := by
      have hc : ((ratMulInt D t.2.1 : ℤ) : ℝ) = (D : ℝ) * (t.2.1 : ℝ) := ratMulInt_cast (dvd_expDenom_a ht)
      rw [← Real.rpow_intCast, ← Real.rpow_mul hu0.le, hc]
      congr 1; field_simp [hD_ne]
    have h2 : ((1 - u) ^ ((1 : ℝ) / (D : ℝ))) ^ (ratMulInt D t.2.2) = (1 - u) ^ (t.2.2 : ℝ) := by
      have hc : ((ratMulInt D t.2.2 : ℤ) : ℝ) = (D : ℝ) * (t.2.2 : ℝ) := ratMulInt_cast (dvd_expDenom_b ht)
      rw [← Real.rpow_intCast, ← Real.rpow_mul (by linarith), hc]
      congr 1; field_simp [hD_ne]
    rw [h1, h2]
  -- Positive roots x_r = (u_r^(1/D), (1 - u_r)^(1/D))!
  let roots : Fin (3 * k) → (Fin 2 → ℝ) := fun r =>
    ![(I.roots r) ^ ((1 : ℝ) / (D : ℝ)), (1 - I.roots r) ^ ((1 : ℝ) / (D : ℝ))]
  refine ⟨lsys, S, hsub, h0S, hScard, roots, ?_, ?_⟩
  · -- Injectivity of roots
    intro i j hij
    have h0 := congrFun hij 0
    simp only [roots, Matrix.cons_val_zero] at h0
    have hpow := congrArg (fun z : ℝ => z ^ D) h0
    have hi0 := I.roots_pos i; have hj0 := I.roots_pos j
    have hpi : ((I.roots i) ^ ((1 : ℝ) / (D : ℝ))) ^ D = I.roots i := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hi0.le, one_div_mul_cancel hD_ne, Real.rpow_one]
    have hpj : ((I.roots j) ^ ((1 : ℝ) / (D : ℝ))) ^ D = I.roots j := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hj0.le, one_div_mul_cancel hD_ne, Real.rpow_one]
    rw [hpi, hpj] at hpow
    exact I.roots_mono.injective hpow
  · -- Strictly positive, lsys = 0, and nonsingular log-Jacobian at every root!
    intro r
    set u := I.roots r
    have hu0 : 0 < u := I.roots_pos r
    have hu1 : u < 1 := I.roots_lt1 r
    have hx0 : 0 < u ^ ((1 : ℝ) / (D : ℝ)) := Real.rpow_pos_of_pos hu0 _
    have hy0 : 0 < (1 - u) ^ ((1 : ℝ) / (D : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
    have hxD : (u ^ ((1 : ℝ) / (D : ℝ))) ^ (D : ℤ) = u := by
      rw [zpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hu0.le, one_div_mul_cancel hD_ne, Real.rpow_one]
    have hyD : ((1 - u) ^ ((1 : ℝ) / (D : ℝ))) ^ (D : ℤ) = 1 - u := by
      rw [zpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith), one_div_mul_cancel hD_ne, Real.rpow_one]
    refine ⟨?_, ?_, ?_⟩
    · intro j; fin_cases j
      · change 0 < u ^ ((1 : ℝ) / (D : ℝ)); exact hx0
      · change 0 < (1 - u) ^ ((1 : ℝ) / (D : ℝ)); exact hy0
    · intro i; fin_cases i
      · -- evalLaurent fPoly (roots r) = 0
        change evalLaurent fPoly (roots r) = 0
        unfold evalLaurent; dsimp only [fPoly]
        rw [Finset.sum_insert (by simp [hne_D0_0D, hne_D0_00]),
            Finset.sum_insert (by simp [hne_0D_00]), Finset.sum_singleton]
        simp only [↓reduceIte, hne_D0_0D.symm, hne_D0_00.symm, hne_0D_00.symm,
          evalLaurentMono, Fin.prod_univ_two, roots, eD0, e0D, e00,
          Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          zpow_zero, mul_one, one_mul]
        change (u ^ ((1 : ℝ) / (D : ℝ))) ^ (D : ℤ) + (((1 - u) ^ ((1 : ℝ) / (D : ℝ))) ^ (D : ℤ) + -1) = 0
        rw [hxD, hyD]; ring
      · -- evalLaurent gPoly (roots r) = evalGen L u = 0
        change evalLaurent gPoly (roots r) = 0
        have heq : evalLaurent gPoly (roots r) = evalGen L u := by
          unfold evalLaurent
          change ∑ α ∈ Sg, gPoly.coeff α * evalLaurentMono α (roots r) = evalGen L u
          rw [hsum_Sg]
          unfold evalGen
          congr 1
          refine List.map_congr_left (fun t ht => ?_)
          rw [hg_coeff t ht, hmono_eval u hu0 hu1 t ht]; ring
        rw [heq]; exact hL_zero r
    · -- Nonsingular logarithmic Jacobian!
      intro v hv
      have hv0 := hv 0
      have hv1 := hv 1
      -- Equation 0: D * u * v 0 + D * (1 - u) * v 1 = 0
      have hlin0 : (D : ℝ) * u * v 0 + (D : ℝ) * (1 - u) * v 1 = 0 := by
        rw [Fin.sum_univ_two] at hv0
        change logDerivLaurent fPoly 0 (roots r) * v 0 + logDerivLaurent fPoly 1 (roots r) * v 1 = 0 at hv0
        unfold logDerivLaurent at hv0; dsimp only [fPoly] at hv0
        rw [Finset.sum_insert (by simp [hne_D0_0D, hne_D0_00]),
            Finset.sum_insert (by simp [hne_0D_00]), Finset.sum_singleton,
            Finset.sum_insert (by simp [hne_D0_0D, hne_D0_00]),
            Finset.sum_insert (by simp [hne_0D_00]), Finset.sum_singleton] at hv0
        simp only [↓reduceIte, hne_D0_0D.symm, hne_D0_00.symm, hne_0D_00.symm,
          evalLaurentMono, Fin.prod_univ_two, roots, eD0, e0D, e00,
          Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Int.cast_natCast, Int.cast_zero, zpow_zero, mul_one, one_mul, mul_zero, zero_mul,
          add_zero, zero_add] at hv0
        change (D : ℝ) * (u ^ ((1 : ℝ) / (D : ℝ))) ^ (D : ℤ) * v 0 +
               (D : ℝ) * ((1 - u) ^ ((1 : ℝ) / (D : ℝ))) ^ (D : ℤ) * v 1 = 0 at hv0
        rw [hxD, hyD] at hv0; linarith
      -- Equation 1: logDeriv0 * v 0 + logDeriv1 * v 1 = D * u * derivGen L u * v 0
      have hv1_eq : v 1 = -(u / (1 - u)) * v 0 := by
        have h1mu : 1 - u ≠ 0 := by linarith
        have : (D : ℝ) * (1 - u) * v 1 = -((D : ℝ) * u * v 0) := by linarith
        have hD1mu : (D : ℝ) * (1 - u) ≠ 0 := mul_ne_zero hD_ne h1mu
        apply mul_left_cancel₀ hD1mu
        rw [this]; field_simp [h1mu]
      have hlin1 : (D : ℝ) * u * derivGen L u * v 0 = 0 := by
        rw [Fin.sum_univ_two] at hv1
        change logDerivLaurent gPoly 0 (roots r) * v 0 + logDerivLaurent gPoly 1 (roots r) * v 1 = 0 at hv1
        have hsum_eq :
            logDerivLaurent gPoly 0 (roots r) * v 0 + logDerivLaurent gPoly 1 (roots r) * v 1 =
            (D : ℝ) * u * derivGen L u * v 0 := by
          unfold logDerivLaurent
          change (∑ α ∈ Sg, gPoly.coeff α * (α 0 : ℝ) * evalLaurentMono α (roots r)) * v 0 +
                 (∑ α ∈ Sg, gPoly.coeff α * (α 1 : ℝ) * evalLaurentMono α (roots r)) * v 1 = _
          rw [hsum_Sg, hsum_Sg]
          -- Express each list sum cleanly and combine!
          have hcomb : ∀ M : List (ℚ × ℚ × ℚ), (∀ t ∈ M, t ∈ L) →
              (M.map (fun t => gPoly.coeff (toExp t.2) * ((toExp t.2 0 : ℤ) : ℝ) *
                evalLaurentMono (toExp t.2) (roots r))).sum * v 0 +
              (M.map (fun t => gPoly.coeff (toExp t.2) * ((toExp t.2 1 : ℤ) : ℝ) *
                evalLaurentMono (toExp t.2) (roots r))).sum * v 1 =
              (D : ℝ) * u * derivGen M u * v 0 := by
            intro M hM
            induction M with
            | nil => simp [derivGen]
            | cons hd tl ih =>
              have hhd := hM hd (by simp)
              have htl := ih (fun z hz => hM z (by simp [hz]))
              simp only [List.map_cons, List.sum_cons, derivGen] at htl ⊢
              rw [add_mul, add_mul]
              have hterm :
                  gPoly.coeff (toExp hd.2) * ((toExp hd.2 0 : ℤ) : ℝ) *
                    evalLaurentMono (toExp hd.2) (roots r) * v 0 +
                  gPoly.coeff (toExp hd.2) * ((toExp hd.2 1 : ℤ) : ℝ) *
                    evalLaurentMono (toExp hd.2) (roots r) * v 1 =
                  (D : ℝ) * u * ((hd.1 : ℝ) *
                    ((hd.2.1 : ℝ) * u ^ ((hd.2.1 : ℝ) - 1) * (1 - u) ^ (hd.2.2 : ℝ) -
                     (hd.2.2 : ℝ) * u ^ (hd.2.1 : ℝ) * (1 - u) ^ ((hd.2.2 : ℝ) - 1))) * v 0 := by
                rw [hg_coeff hd hhd, hmono_eval u hu0 hu1 hd hhd, hv1_eq]
                simp only [toExp, Matrix.cons_val_zero, Matrix.cons_val_one]
                have hca : ((ratMulInt D hd.2.1 : ℤ) : ℝ) = (D : ℝ) * (hd.2.1 : ℝ) := ratMulInt_cast (dvd_expDenom_a hhd)
                have hcb : ((ratMulInt D hd.2.2 : ℤ) : ℝ) = (D : ℝ) * (hd.2.2 : ℝ) := ratMulInt_cast (dvd_expDenom_b hhd)
                rw [hca, hcb]
                have hu_pow : u * u ^ ((hd.2.1 : ℝ) - 1) = u ^ (hd.2.1 : ℝ) := by
                  calc u * u ^ ((hd.2.1 : ℝ) - 1) = u ^ (1 : ℝ) * u ^ ((hd.2.1 : ℝ) - 1) := by rw [Real.rpow_one]
                    _ = u ^ ((1 : ℝ) + ((hd.2.1 : ℝ) - 1)) := (Real.rpow_add hu0 _ _).symm
                    _ = u ^ (hd.2.1 : ℝ) := by congr 1; ring
                have h1u_pow : (1 - u) * (1 - u) ^ ((hd.2.2 : ℝ) - 1) = (1 - u) ^ (hd.2.2 : ℝ) := by
                  calc (1 - u) * (1 - u) ^ ((hd.2.2 : ℝ) - 1) = (1 - u) ^ (1 : ℝ) * (1 - u) ^ ((hd.2.2 : ℝ) - 1) := by rw [Real.rpow_one]
                    _ = (1 - u) ^ ((1 : ℝ) + ((hd.2.2 : ℝ) - 1)) := (Real.rpow_add (by linarith : 0 < 1 - u) _ _).symm
                    _ = (1 - u) ^ (hd.2.2 : ℝ) := by congr 1; ring
                have h1mu : 1 - u ≠ 0 := by linarith
                calc (hd.1 : ℝ) * ((D : ℝ) * (hd.2.1 : ℝ)) * (u ^ (hd.2.1 : ℝ) * (1 - u) ^ (hd.2.2 : ℝ)) * v 0 +
                     (hd.1 : ℝ) * ((D : ℝ) * (hd.2.2 : ℝ)) * (u ^ (hd.2.1 : ℝ) * (1 - u) ^ (hd.2.2 : ℝ)) *
                       (-(u / (1 - u)) * v 0)
                    = (D : ℝ) * (hd.1 : ℝ) * ((hd.2.1 : ℝ) * u ^ (hd.2.1 : ℝ) * (1 - u) ^ (hd.2.2 : ℝ) -
                        (hd.2.2 : ℝ) * u * u ^ (hd.2.1 : ℝ) * ((1 - u) ^ (hd.2.2 : ℝ) / (1 - u))) * v 0 := by
                      field_simp [h1mu]; ring
                  _ = (D : ℝ) * (hd.1 : ℝ) * ((hd.2.1 : ℝ) * (u * u ^ ((hd.2.1 : ℝ) - 1)) * (1 - u) ^ (hd.2.2 : ℝ) -
                        (hd.2.2 : ℝ) * u * u ^ (hd.2.1 : ℝ) * (1 - u) ^ ((hd.2.2 : ℝ) - 1)) * v 0 := by
                      rw [hu_pow]
                      have hdiv : (1 - u) ^ (hd.2.2 : ℝ) / (1 - u) = (1 - u) ^ ((hd.2.2 : ℝ) - 1) := by
                        rw [← h1u_pow]; field_simp [h1mu]
                      rw [hdiv]
                  _ = _ := by ring
              linarith
          exact hcomb L (fun _ h => h)
        linarith
      have hv0_eq : v 0 = 0 := by
        have hpref : (D : ℝ) * u * derivGen L u ≠ 0 :=
          mul_ne_zero (mul_ne_zero hD_ne hu0.ne') (hL_simple r)
        exact (mul_eq_zero.mp hlin1).resolve_left hpref
      funext j
      fin_cases j
      · exact hv0_eq
      · change v 1 = 0; rw [hv1_eq, hv0_eq, mul_zero]

/-- **Theorem 1 (Polynomial form): `B(2, k) ≥ 3k` for EVERY codimension `k ≥ 1`.** -/
theorem bivariate_codim_ge_3k (k : ℕ) (hk : 1 ≤ k) : AttainsFewnomialBound 2 k (3 * k) :=
  (bivariate_codim_hasLaurent k hk).toSparseSystem

/-- New constructive Sard-free proof of `B(2, 2) ≥ 6` (matching El Hilany 2017's sharp
    transversal bound without tropical geometry). -/
theorem record_B22_ge_6 : AttainsFewnomialBound 2 2 6 :=
  bivariate_codim_ge_3k 2 (by norm_num)

/-- **New World Record: `B(2, 3) ≥ 9`** (6 monomials in 2 variables; beats `S(3, 4) ≥ 8`
    and Gomez–Niles–Rojas 2007 `= 7`). -/
theorem record_B23_ge_9 : AttainsFewnomialBound 2 3 9 :=
  bivariate_codim_ge_3k 3 (by norm_num)

/-- **New World Record: `B(2, 4) ≥ 12`** (7 monomials in 2 variables; beats `S(3, 5) ≥ 11`
    and `S(4, 4) ≥ 10`). -/
theorem record_B24_ge_12 : AttainsFewnomialBound 2 4 12 :=
  bivariate_codim_ge_3k 4 (by norm_num)

/-- **New World Record: `B(2, 5) ≥ 15`** (8 monomials in 2 variables; beats univariate product `12`
    and prior preprint `S(3, 6) ≥ 14`). -/
theorem record_B25_ge_15 : AttainsFewnomialBound 2 5 15 :=
  bivariate_codim_ge_3k 5 (by norm_num)

/-- **New World Record: `B(2, 6) ≥ 18`** (9 monomials in 2 variables; beats univariate product `16`
    and prior preprint `S(3, 7) ≥ 17`). -/
theorem record_B26_ge_18 : AttainsFewnomialBound 2 6 18 :=
  bivariate_codim_ge_3k 6 (by norm_num)

/-- **New World Record: `B(2, 7) ≥ 21`** (10 monomials in 2 variables; beats univariate product `20`
    and prior preprint `S(3, 8) ≥ 20`). -/
theorem record_B27_ge_21 : AttainsFewnomialBound 2 7 21 :=
  bivariate_codim_ge_3k 7 (by norm_num)

/-- **Exponential Family Corollary: `B(2r, kr) ≥ (3k)^r` for ALL `r ≥ 1, k ≥ 1`.**
    Sets new exponential lower-bound bases for `k ∈ {3, 4, 5, 6, 7}` (superseded by
    the univariate product bound for `k ≥ 8`). -/
theorem bivariate_codim_exponential (r k : ℕ) (hr : 1 ≤ r) (hk : 1 ≤ k) :
    AttainsFewnomialBound (2 * r) (k * r) ((3 * k) ^ r) := by
  have h := (bivariate_codim_hasLaurent k hk).pow r hr
  simpa [mul_comm] using h.toSparseSystem

/-- `B(2r, 3r) ≥ 9^r` for every `r ≥ 1`. -/
theorem exponential_B2r_3r (r : ℕ) (hr : 1 ≤ r) :
    AttainsFewnomialBound (2 * r) (3 * r) (9 ^ r) :=
  bivariate_codim_exponential r 3 hr (by norm_num)

/-- `B(2r, 4r) ≥ 12^r` for every `r ≥ 1`. -/
theorem exponential_B2r_4r (r : ℕ) (hr : 1 ≤ r) :
    AttainsFewnomialBound (2 * r) (4 * r) (12 ^ r) :=
  bivariate_codim_exponential r 4 hr (by norm_num)

/-- `B(2r, 5r) ≥ 15^r` for every `r ≥ 1`. -/
theorem exponential_B2r_5r (r : ℕ) (hr : 1 ≤ r) :
    AttainsFewnomialBound (2 * r) (5 * r) (15 ^ r) :=
  bivariate_codim_exponential r 5 hr (by norm_num)

/-- `B(2r, 6r) ≥ 18^r` for every `r ≥ 1`. -/
theorem exponential_B2r_6r (r : ℕ) (hr : 1 ≤ r) :
    AttainsFewnomialBound (2 * r) (6 * r) (18 ^ r) :=
  bivariate_codim_exponential r 6 hr (by norm_num)

/-- `B(2r, 7r) ≥ 21^r` for every `r ≥ 1`. -/
theorem exponential_B2r_7r (r : ℕ) (hr : 1 ≤ r) :
    AttainsFewnomialBound (2 * r) (7 * r) (21 ^ r) :=
  bivariate_codim_exponential r 7 hr (by norm_num)



/-! ## Section 7: Switchable Bivariate Base `SwitchableSystem 2 k (3 * k) R_off` -/

lemma list_map_erase_of_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (L : List α) (a : α) :
    (L.erase a).map f = (L.map f).erase (f a) := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    by_cases h : hd = a
    · subst h; simp
    · have hne : f hd ≠ f a := fun hfeq => h (hf hfeq)
      simp [List.erase_cons, beq_false_of_ne h, beq_false_of_ne hne, ih]

/-- Lift any `GenInv k` together with a switchable term `t_star ∈ I.terms` (having `b ∉ {0, 1}`)
    and `R_off` simple roots of `I.terms.erase t_star` directly to `SwitchableSystem 2 k (3 * k) R_off`. -/
lemma genInv_to_switchable {k R_off : ℕ} (I : GenInv k)
    (t_star : ℚ × ℚ × ℚ) (ht_mem : t_star ∈ I.terms)
    (hb0 : t_star.2.2 ≠ 0) (hb1 : t_star.2.2 ≠ 1)
    (off_roots : Fin R_off → ℝ) (hoff_inj : Function.Injective off_roots)
    (hoff_pos : ∀ r, 0 < off_roots r) (hoff_lt1 : ∀ r, off_roots r < 1)
    (hoff_zero : ∀ r, evalGen (I.terms.erase t_star) (off_roots r) = 0)
    (hoff_simple : ∀ r, derivGen (I.terms.erase t_star) (off_roots r) ≠ 0) :
    SwitchableSystem 2 k (3 * k) R_off := by
  let shiftFn : ℚ × ℚ × ℚ → ℚ × ℚ × ℚ := fun t => (1 * t.1, t.2.1 - I.s, t.2.2)
  have hshift_inj : Function.Injective shiftFn := by
    rintro ⟨c1, a1, b1⟩ ⟨c2, a2, b2⟩ h
    simp only [shiftFn, one_mul, Prod.mk.injEq, sub_left_inj] at h
    rcases h with ⟨rfl, rfl, rfl⟩; rfl
  let L : List (ℚ × ℚ × ℚ) := shiftScale 1 I.s I.terms
  let L_off : List (ℚ × ℚ × ℚ) := shiftScale 1 I.s (I.terms.erase t_star)
  let t_star_sh : ℚ × ℚ × ℚ := shiftFn t_star
  have hL_eq_map : L = I.terms.map shiftFn := rfl
  have hLoff_eq_erase : L_off = L.erase t_star_sh :=
    list_map_erase_of_injective hshift_inj I.terms t_star
  have ht_sh_mem : t_star_sh ∈ L := List.mem_map_of_mem ht_mem
  have hL_len : L.length = k + 2 := by
    simp [L, shiftScale, GenInv.terms, I.len_eq]
  have hL_nodup : (L.map Prod.snd).Nodup := by
    have hmap : L.map Prod.snd = (I.terms.map Prod.snd).map (fun p => (p.1 - I.s, p.2)) := by
      simp [L, shiftScale, List.map_map]
    rw [hmap]
    exact I.terms_nodup.map (fun p1 p2 hp => by
      simp only [Prod.mk.injEq, sub_left_inj] at hp; exact Prod.ext hp.1 hp.2)
  have hL_self_nodup : L.Nodup := List.Nodup.of_map Prod.snd hL_nodup
  have hL_mem0 : ((0 : ℚ), (0 : ℚ)) ∈ L.map Prod.snd := by
    have hmap : L.map Prod.snd = (I.terms.map Prod.snd).map (fun p => (p.1 - I.s, p.2)) := by
      simp [L, shiftScale, List.map_map]
    rw [hmap]
    have heq : ((0 : ℚ), (0 : ℚ)) = (I.s - I.s, 0) := by ext <;> ring
    rw [heq]; exact List.mem_map_of_mem I.hmem0
  have hL_mem1 : ((1 : ℚ), (0 : ℚ)) ∈ L.map Prod.snd := by
    have hmap : L.map Prod.snd = (I.terms.map Prod.snd).map (fun p => (p.1 - I.s, p.2)) := by
      simp [L, shiftScale, List.map_map]
    rw [hmap]
    have heq : ((1 : ℚ), (0 : ℚ)) = ((I.s + 1) - I.s, 0) := by ext <;> ring
    rw [heq]; exact List.mem_map_of_mem I.hmem1
  have hshift_roots : ∀ (M : List (ℚ × ℚ × ℚ)) (u : ℝ), 0 < u → u < 1 →
      evalGen M u = 0 → derivGen M u ≠ 0 →
      evalGen (shiftScale 1 I.s M) u = 0 ∧ derivGen (shiftScale 1 I.s M) u ≠ 0 := by
    intro M u hu0 hu1 hzero hsimple
    refine ⟨by rw [evalGen_shiftScale 1 I.s M hu0, hzero, mul_zero], ?_⟩
    have hd1 := hasDerivAt_evalGen (shiftScale 1 I.s M) hu0 hu1
    have hfun : evalGen (shiftScale 1 I.s M) =ᶠ[nhds u]
        (fun w => (1 : ℝ) * w ^ (-(I.s : ℝ)) * evalGen M w) := by
      filter_upwards [Ioi_mem_nhds hu0] with w hw
      simpa using evalGen_shiftScale 1 I.s M hw
    have hd2 : HasDerivAt (fun w => (1 : ℝ) * w ^ (-(I.s : ℝ)) * evalGen M w)
        ((1 : ℝ) * u ^ (-(I.s : ℝ)) * derivGen M u) u := by
      have hp : HasDerivAt (fun w : ℝ => (1 : ℝ) * w ^ (-(I.s : ℝ)))
          ((1 : ℝ) * (-(I.s : ℝ) * u ^ (-(I.s : ℝ) - 1))) u :=
        (Real.hasDerivAt_rpow_const (Or.inl hu0.ne')).const_mul _
      have hm := hp.mul (hasDerivAt_evalGen M hu0 hu1)
      rw [hzero, mul_zero, zero_add] at hm
      exact hm
    rw [(hd1.congr_of_eventuallyEq hfun.symm).unique hd2]
    have hpow_ne : u ^ (-(I.s : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hu0 _).ne'
    exact mul_ne_zero (by simpa using hpow_ne) hsimple
  let D : ℕ := expDenom L
  have hD : 0 < D := expDenom_pos L
  have hD_ne : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  let toExp : ℚ × ℚ → (Fin 2 → ℤ) := fun p => ![ratMulInt D p.1, ratMulInt D p.2]
  have htoExp_inj : Set.InjOn toExp {p | p ∈ L.map Prod.snd} := by
    intro p1 hp1 p2 hp2 heq
    rcases List.mem_map.mp hp1 with ⟨t1, ht1, rfl⟩
    rcases List.mem_map.mp hp2 with ⟨t2, ht2, rfl⟩
    have e0 : ratMulInt D t1.2.1 = ratMulInt D t2.2.1 := congrFun heq 0
    have e1 : ratMulInt D t1.2.2 = ratMulInt D t2.2.2 := congrFun heq 1
    have r0 : (D : ℝ) * (t1.2.1 : ℝ) = (D : ℝ) * (t2.2.1 : ℝ) := by
      rw [← ratMulInt_cast (dvd_expDenom_a ht1), ← ratMulInt_cast (dvd_expDenom_a ht2)]; exact_mod_cast e0
    have r1 : (D : ℝ) * (t1.2.2 : ℝ) = (D : ℝ) * (t2.2.2 : ℝ) := by
      rw [← ratMulInt_cast (dvd_expDenom_b ht1), ← ratMulInt_cast (dvd_expDenom_b ht2)]; exact_mod_cast e1
    exact Prod.ext (by exact_mod_cast mul_left_cancel₀ hD_ne r0)
      (by exact_mod_cast mul_left_cancel₀ hD_ne r1)
  let e00 : Fin 2 → ℤ := 0
  let eD0 : Fin 2 → ℤ := ![(D : ℤ), 0]
  let e0D : Fin 2 → ℤ := ![0, (D : ℤ)]
  let w_star : Fin 2 → ℤ := toExp t_star_sh.2
  have htoExp00 : toExp (0, 0) = e00 := by ext j; fin_cases j <;> simp [toExp, e00, ratMulInt]
  have htoExpD0 : toExp (1, 0) = eD0 := by ext j; fin_cases j <;> simp [toExp, eD0, ratMulInt]
  have hw_star_1 : ((w_star 1 : ℤ) : ℝ) = (D : ℝ) * (t_star.2.2 : ℝ) := by
    simpa [w_star, toExp, t_star_sh, shiftFn] using ratMulInt_cast (dvd_expDenom_b ht_sh_mem)
  have hw_ne_e00 : w_star ≠ e00 := by
    intro h
    have h1 := congrFun h 1
    have h1r : ((w_star 1 : ℤ) : ℝ) = 0 := by simp [h1, e00]
    rw [hw_star_1] at h1r
    have : (t_star.2.2 : ℝ) = 0 := (mul_eq_zero.mp h1r).resolve_left hD_ne
    exact hb0 (by exact_mod_cast this)
  have hw_ne_eD0 : w_star ≠ eD0 := by
    intro h
    have h1 := congrFun h 1
    have h1r : ((w_star 1 : ℤ) : ℝ) = 0 := by simp [h1, eD0]
    rw [hw_star_1] at h1r
    have : (t_star.2.2 : ℝ) = 0 := (mul_eq_zero.mp h1r).resolve_left hD_ne
    exact hb0 (by exact_mod_cast this)
  have hw_ne_e0D : w_star ≠ e0D := by
    intro h
    have h1 := congrFun h 1
    have h1r : ((w_star 1 : ℤ) : ℝ) = (D : ℝ) := by simp [h1, e0D]
    rw [hw_star_1] at h1r
    have : (D : ℝ) * ((t_star.2.2 : ℝ) - 1) = 0 := by linarith
    have : (t_star.2.2 : ℝ) = 1 := by linarith [(mul_eq_zero.mp this).resolve_left hD_ne]
    exact hb1 (by exact_mod_cast this)
  let Sg : Finset (Fin 2 → ℤ) := (L.map (fun t => toExp t.2)).toFinset
  have hSg_card : Sg.card ≤ k + 2 := by
    calc Sg.card ≤ (L.map (fun t => toExp t.2)).length := List.toFinset_card_le _
      _ = L.length := List.length_map _
      _ = k + 2 := hL_len
  have he00_Sg : e00 ∈ Sg := by
    rw [← htoExp00]; simp only [Sg, List.mem_toFinset, List.mem_map]
    rcases List.mem_map.mp hL_mem0 with ⟨t, ht, hteq⟩
    exact ⟨t, ht, by rw [hteq]⟩
  have heD0_Sg : eD0 ∈ Sg := by
    rw [← htoExpD0]; simp only [Sg, List.mem_toFinset, List.mem_map]
    rcases List.mem_map.mp hL_mem1 with ⟨t, ht, hteq⟩
    exact ⟨t, ht, by rw [hteq]⟩
  have hw_Sg : w_star ∈ Sg := by
    simp only [Sg, List.mem_toFinset, List.mem_map]
    exact ⟨t_star_sh, ht_sh_mem, rfl⟩
  let S : Finset (Fin 2 → ℤ) := insert e0D Sg
  have h0S : (0 : Fin 2 → ℤ) ∈ S := Finset.mem_insert_of_mem he00_Sg
  have hwS : w_star ∈ S := Finset.mem_insert_of_mem hw_Sg
  have hScard : S.card ≤ 2 + k + 1 := by
    have h1 : S.card ≤ Sg.card + 1 := Finset.card_insert_le e0D Sg
    omega
  let gPoly : LaurentPoly 2 := {
    support := Sg
    coeff := fun α => if h : ∃ t ∈ L, toExp t.2 = α then (h.choose.1 : ℝ) else 0
  }
  let fPoly : LaurentPoly 2 := {
    support := {eD0, e0D, e00}
    coeff := fun α => if α = eD0 then 1 else if α = e0D then 1 else if α = e00 then -1 else 0
  }
  let lsys : LaurentSystem 2 := fun i => if i = 0 then fPoly else gPoly
  have hsub : ∀ i : Fin 2, (lsys i).support ⊆ S := by
    intro i α hα
    fin_cases i
    · change α ∈ ({eD0, e0D, e00} : Finset (Fin 2 → ℤ)) at hα
      simp only [Finset.mem_insert, Finset.mem_singleton] at hα
      rcases hα with rfl | rfl | rfl
      · exact Finset.mem_insert_of_mem heD0_Sg
      · exact Finset.mem_insert_self _ _
      · exact h0S
    · exact Finset.mem_insert_of_mem hα
  have hne_D0_0D : eD0 ≠ e0D := by intro h; have := congrFun h 0; simp [eD0, e0D] at this; omega
  have hne_D0_00 : eD0 ≠ e00 := by intro h; have := congrFun h 0; simp [eD0, e00] at this; omega
  have hne_0D_00 : e0D ≠ e00 := by intro h; have := congrFun h 1; simp [e0D, e00] at this; omega
  have hL_nodup_toExp : (L.map (fun t => toExp t.2)).Nodup := by
    have hmap : L.map (fun t => toExp t.2) = (L.map Prod.snd).map toExp := by simp [List.map_map]
    rw [hmap]
    exact (List.nodup_map_iff_inj_on hL_nodup).mpr (fun a ha b hb hab => htoExp_inj ha hb hab)
  have huniq : ∀ M : List (ℚ × ℚ × ℚ), (M.map Prod.snd).Nodup →
      ∀ x ∈ M, ∀ y ∈ M, x.2 = y.2 → x = y := by
    intro M hnd
    induction M with
    | nil => intro x hx; simp at hx
    | cons hd tl ih =>
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
      intro x hx y hy hxy
      simp only [List.mem_cons] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · rfl
      · exfalso; exact hnd.1 ⟨y, hy, hxy.symm⟩
      · exfalso; exact hnd.1 ⟨x, hx, hxy⟩
      · exact ih hnd.2 x hx y hy hxy
  have hg_coeff : ∀ t ∈ L, gPoly.coeff (toExp t.2) = (t.1 : ℝ) := by
    intro t ht
    dsimp only [gPoly]
    have hex : ∃ t' ∈ L, toExp t'.2 = toExp t.2 := ⟨t, ht, rfl⟩
    rw [dif_pos hex]
    have hch_mem := hex.choose_spec.1
    have hch_exp : hex.choose.2 = t.2 :=
      htoExp_inj (List.mem_map_of_mem hch_mem) (List.mem_map_of_mem ht) hex.choose_spec.2
    rw [huniq L hL_nodup hex.choose hch_mem t ht hch_exp]
  have hmono_eval : ∀ (u : ℝ), 0 < u → u < 1 → ∀ t ∈ L,
      evalLaurentMono (toExp t.2) ![u ^ ((1 : ℝ) / (D : ℝ)), (1 - u) ^ ((1 : ℝ) / (D : ℝ))] =
        u ^ (t.2.1 : ℝ) * (1 - u) ^ (t.2.2 : ℝ) := by
    intro u hu0 hu1 t ht
    unfold evalLaurentMono toExp
    rw [Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    have h1 : (u ^ ((1 : ℝ) / (D : ℝ))) ^ (ratMulInt D t.2.1) = u ^ (t.2.1 : ℝ) := by
      have hc : ((ratMulInt D t.2.1 : ℤ) : ℝ) = (D : ℝ) * (t.2.1 : ℝ) := ratMulInt_cast (dvd_expDenom_a ht)
      rw [← Real.rpow_intCast, ← Real.rpow_mul hu0.le, hc]
      congr 1; field_simp [hD_ne]
    have h2 : ((1 - u) ^ ((1 : ℝ) / (D : ℝ))) ^ (ratMulInt D t.2.2) = (1 - u) ^ (t.2.2 : ℝ) := by
      have hc : ((ratMulInt D t.2.2 : ℤ) : ℝ) = (D : ℝ) * (t.2.2 : ℝ) := ratMulInt_cast (dvd_expDenom_b ht)
      rw [← Real.rpow_intCast, ← Real.rpow_mul (by linarith), hc]
      congr 1; field_simp [hD_ne]
    rw [h1, h2]
  -- Unified verification lemma for any sublist M ⊆ L with support Sm = (M.map (toExp ∘ snd)).toFinset!
  have hverify_sub : ∀ (M : List (ℚ × ℚ × ℚ)), (∀ t ∈ M, t ∈ L) →
      (M.map (fun t => toExp t.2)).Nodup →
      ∀ (u : ℝ), 0 < u → u < 1 → evalGen M u = 0 → derivGen M u ≠ 0 →
      IsNondegenPosLaurentRoot
        (fun i : Fin 2 => if i = 0 then fPoly else { support := (M.map (fun t => toExp t.2)).toFinset, coeff := gPoly.coeff })
        ![u ^ ((1 : ℝ) / (D : ℝ)), (1 - u) ^ ((1 : ℝ) / (D : ℝ))] := by
    intro M hM_sub hM_nodup u hu0 hu1 hM_zero hM_simple
    set pt : Fin 2 → ℝ := ![u ^ ((1 : ℝ) / (D : ℝ)), (1 - u) ^ ((1 : ℝ) / (D : ℝ))]
    set Sm : Finset (Fin 2 → ℤ) := (M.map (fun t => toExp t.2)).toFinset
    have hx0 : 0 < u ^ ((1 : ℝ) / (D : ℝ)) := Real.rpow_pos_of_pos hu0 _
    have hy0 : 0 < (1 - u) ^ ((1 : ℝ) / (D : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
    have hxD : (u ^ ((1 : ℝ) / (D : ℝ))) ^ (D : ℤ) = u := by
      rw [zpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hu0.le, one_div_mul_cancel hD_ne, Real.rpow_one]
    have hyD : ((1 - u) ^ ((1 : ℝ) / (D : ℝ))) ^ (D : ℤ) = 1 - u := by
      rw [zpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith), one_div_mul_cancel hD_ne, Real.rpow_one]
    have hsum_Sm : ∀ (φ : (Fin 2 → ℤ) → ℝ), ∑ α ∈ Sm, φ α = (M.map (fun t => φ (toExp t.2))).sum := by
      intro φ; dsimp only [Sm]; rw [List.sum_toFinset _ hM_nodup, List.map_map]; rfl
    refine ⟨?_, ?_, ?_⟩
    · intro j; fin_cases j
      · exact hx0
      · exact hy0
    · intro i; fin_cases i
      · change evalLaurent fPoly pt = 0
        unfold evalLaurent; dsimp only [fPoly]
        rw [Finset.sum_insert (by simp [hne_D0_0D, hne_D0_00]),
            Finset.sum_insert (by simp [hne_0D_00]), Finset.sum_singleton]
        simp only [↓reduceIte, hne_D0_0D.symm, hne_D0_00.symm, hne_0D_00.symm,
          evalLaurentMono, Fin.prod_univ_two, pt, eD0, e0D, e00,
          Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          zpow_zero, mul_one, one_mul]
        change (u ^ ((1 : ℝ) / (D : ℝ))) ^ (D : ℤ) + (((1 - u) ^ ((1 : ℝ) / (D : ℝ))) ^ (D : ℤ) + -1) = 0
        rw [hxD, hyD]; ring
      · change ∑ α ∈ Sm, gPoly.coeff α * evalLaurentMono α pt = 0
        rw [hsum_Sm]
        have heq : (M.map (fun t => gPoly.coeff (toExp t.2) * evalLaurentMono (toExp t.2) pt)).sum =
            evalGen M u := by
          unfold evalGen; congr 1
          refine List.map_congr_left (fun t ht => ?_)
          rw [hg_coeff t (hM_sub t ht), hmono_eval u hu0 hu1 t (hM_sub t ht)]; ring
        rw [heq]; exact hM_zero
    · intro v hv
      have hv0 := hv 0
      have hv1 := hv 1
      have hlin0 : (D : ℝ) * u * v 0 + (D : ℝ) * (1 - u) * v 1 = 0 := by
        rw [Fin.sum_univ_two] at hv0
        change logDerivLaurent fPoly 0 pt * v 0 + logDerivLaurent fPoly 1 pt * v 1 = 0 at hv0
        unfold logDerivLaurent at hv0; dsimp only [fPoly] at hv0
        rw [Finset.sum_insert (by simp [hne_D0_0D, hne_D0_00]),
            Finset.sum_insert (by simp [hne_0D_00]), Finset.sum_singleton,
            Finset.sum_insert (by simp [hne_D0_0D, hne_D0_00]),
            Finset.sum_insert (by simp [hne_0D_00]), Finset.sum_singleton] at hv0
        simp only [↓reduceIte, hne_D0_0D.symm, hne_D0_00.symm, hne_0D_00.symm,
          evalLaurentMono, Fin.prod_univ_two, pt, eD0, e0D, e00,
          Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Int.cast_natCast, Int.cast_zero, zpow_zero, mul_one, one_mul, mul_zero, zero_mul,
          add_zero, zero_add] at hv0
        change (D : ℝ) * (u ^ ((1 : ℝ) / (D : ℝ))) ^ (D : ℤ) * v 0 +
               (D : ℝ) * ((1 - u) ^ ((1 : ℝ) / (D : ℝ))) ^ (D : ℤ) * v 1 = 0 at hv0
        rw [hxD, hyD] at hv0; linarith
      have hv1_eq : v 1 = -(u / (1 - u)) * v 0 := by
        have h1mu : 1 - u ≠ 0 := by linarith
        have : (D : ℝ) * (1 - u) * v 1 = -((D : ℝ) * u * v 0) := by linarith
        apply mul_left_cancel₀ (mul_ne_zero hD_ne h1mu)
        rw [this]; field_simp [h1mu]
      have hlin1 : (D : ℝ) * u * derivGen M u * v 0 = 0 := by
        rw [Fin.sum_univ_two] at hv1
        change (∑ α ∈ Sm, gPoly.coeff α * (α 0 : ℝ) * evalLaurentMono α pt) * v 0 +
               (∑ α ∈ Sm, gPoly.coeff α * (α 1 : ℝ) * evalLaurentMono α pt) * v 1 = 0 at hv1
        rw [hsum_Sm, hsum_Sm] at hv1
        have hcomb : ∀ N : List (ℚ × ℚ × ℚ), (∀ t ∈ N, t ∈ L) →
            (N.map (fun t => gPoly.coeff (toExp t.2) * ((toExp t.2 0 : ℤ) : ℝ) *
              evalLaurentMono (toExp t.2) pt)).sum * v 0 +
            (N.map (fun t => gPoly.coeff (toExp t.2) * ((toExp t.2 1 : ℤ) : ℝ) *
              evalLaurentMono (toExp t.2) pt)).sum * v 1 =
            (D : ℝ) * u * derivGen N u * v 0 := by
          intro N hN
          induction N with
          | nil => simp [derivGen]
          | cons hd tl ih =>
            have hhd := hN hd (by simp)
            have htl := ih (fun z hz => hN z (by simp [hz]))
            simp only [List.map_cons, List.sum_cons, derivGen] at htl ⊢
            rw [add_mul, add_mul]
            have hterm :
                gPoly.coeff (toExp hd.2) * ((toExp hd.2 0 : ℤ) : ℝ) *
                  evalLaurentMono (toExp hd.2) pt * v 0 +
                gPoly.coeff (toExp hd.2) * ((toExp hd.2 1 : ℤ) : ℝ) *
                  evalLaurentMono (toExp hd.2) pt * v 1 =
                (D : ℝ) * u * ((hd.1 : ℝ) *
                  ((hd.2.1 : ℝ) * u ^ ((hd.2.1 : ℝ) - 1) * (1 - u) ^ (hd.2.2 : ℝ) -
                   (hd.2.2 : ℝ) * u ^ (hd.2.1 : ℝ) * (1 - u) ^ ((hd.2.2 : ℝ) - 1))) * v 0 := by
              rw [hg_coeff hd hhd, hmono_eval u hu0 hu1 hd hhd, hv1_eq]
              simp only [toExp, Matrix.cons_val_zero, Matrix.cons_val_one]
              have hca : ((ratMulInt D hd.2.1 : ℤ) : ℝ) = (D : ℝ) * (hd.2.1 : ℝ) := ratMulInt_cast (dvd_expDenom_a hhd)
              have hcb : ((ratMulInt D hd.2.2 : ℤ) : ℝ) = (D : ℝ) * (hd.2.2 : ℝ) := ratMulInt_cast (dvd_expDenom_b hhd)
              rw [hca, hcb]
              have hu_pow : u * u ^ ((hd.2.1 : ℝ) - 1) = u ^ (hd.2.1 : ℝ) := by
                calc u * u ^ ((hd.2.1 : ℝ) - 1) = u ^ (1 : ℝ) * u ^ ((hd.2.1 : ℝ) - 1) := by rw [Real.rpow_one]
                  _ = u ^ ((1 : ℝ) + ((hd.2.1 : ℝ) - 1)) := (Real.rpow_add hu0 _ _).symm
                  _ = u ^ (hd.2.1 : ℝ) := by congr 1; ring
              have h1u_pow : (1 - u) * (1 - u) ^ ((hd.2.2 : ℝ) - 1) = (1 - u) ^ (hd.2.2 : ℝ) := by
                calc (1 - u) * (1 - u) ^ ((hd.2.2 : ℝ) - 1) = (1 - u) ^ (1 : ℝ) * (1 - u) ^ ((hd.2.2 : ℝ) - 1) := by rw [Real.rpow_one]
                  _ = (1 - u) ^ ((1 : ℝ) + ((hd.2.2 : ℝ) - 1)) := (Real.rpow_add (by linarith : 0 < 1 - u) _ _).symm
                  _ = (1 - u) ^ (hd.2.2 : ℝ) := by congr 1; ring
              have h1mu : 1 - u ≠ 0 := by linarith
              calc (hd.1 : ℝ) * ((D : ℝ) * (hd.2.1 : ℝ)) * (u ^ (hd.2.1 : ℝ) * (1 - u) ^ (hd.2.2 : ℝ)) * v 0 +
                   (hd.1 : ℝ) * ((D : ℝ) * (hd.2.2 : ℝ)) * (u ^ (hd.2.1 : ℝ) * (1 - u) ^ (hd.2.2 : ℝ)) *
                     (-(u / (1 - u)) * v 0)
                  = (D : ℝ) * (hd.1 : ℝ) * ((hd.2.1 : ℝ) * u ^ (hd.2.1 : ℝ) * (1 - u) ^ (hd.2.2 : ℝ) -
                      (hd.2.2 : ℝ) * u * u ^ (hd.2.1 : ℝ) * ((1 - u) ^ (hd.2.2 : ℝ) / (1 - u))) * v 0 := by
                    field_simp [h1mu]; ring
                _ = (D : ℝ) * (hd.1 : ℝ) * ((hd.2.1 : ℝ) * (u * u ^ ((hd.2.1 : ℝ) - 1)) * (1 - u) ^ (hd.2.2 : ℝ) -
                      (hd.2.2 : ℝ) * u * u ^ (hd.2.1 : ℝ) * (1 - u) ^ ((hd.2.2 : ℝ) - 1)) * v 0 := by
                    rw [hu_pow]
                    have hdiv : (1 - u) ^ (hd.2.2 : ℝ) / (1 - u) = (1 - u) ^ ((hd.2.2 : ℝ) - 1) := by
                      rw [← h1u_pow]; field_simp [h1mu]
                    rw [hdiv]
                _ = _ := by ring
            linarith
        linarith [hcomb M hM_sub]
      have hv0_eq : v 0 = 0 :=
        (mul_eq_zero.mp hlin1).resolve_left (mul_ne_zero (mul_ne_zero hD_ne hu0.ne') hM_simple)
      funext j; fin_cases j
      · exact hv0_eq
      · change v 1 = 0; rw [hv1_eq, hv0_eq, mul_zero]
  -- Helper: injectivity of u ↦ ![u^(1/D), (1-u)^(1/D)]
  have hlift_inj : ∀ {R : ℕ} (rs : Fin R → ℝ), Function.Injective rs → (∀ r, 0 < rs r) →
      Function.Injective (fun r : Fin R => ![(rs r) ^ ((1 : ℝ) / (D : ℝ)), (1 - rs r) ^ ((1 : ℝ) / (D : ℝ))]) := by
    intro R rs hrs hpos i j hij
    have h0 := congrFun hij 0
    simp only [Matrix.cons_val_zero] at h0
    have hpow := congrArg (fun z : ℝ => z ^ D) h0
    have hpi : ((rs i) ^ ((1 : ℝ) / (D : ℝ))) ^ D = rs i := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hpos i).le, one_div_mul_cancel hD_ne, Real.rpow_one]
    have hpj : ((rs j) ^ ((1 : ℝ) / (D : ℝ))) ^ D = rs j := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hpos j).le, one_div_mul_cancel hD_ne, Real.rpow_one]
    rw [hpi, hpj] at hpow
    exact hrs hpow
  -- Relate eraseMonoSystem w_star lsys to the L_off system!
  have herase_f : eraseMonoPoly w_star fPoly = fPoly := by
    unfold eraseMonoPoly fPoly
    congr 1
    refine Finset.erase_eq_of_notMem ?_
    simp [hw_ne_eD0, hw_ne_e0D, hw_ne_e00]
  have hLoff_sub : ∀ t ∈ L_off, t ∈ L := fun t ht => by
    rw [hLoff_eq_erase] at ht; exact List.mem_of_mem_erase ht
  have hLoff_nodup_toExp : (L_off.map (fun t => toExp t.2)).Nodup := by
    rw [hLoff_eq_erase]
    exact hL_nodup_toExp.sublist (List.erase_sublist.map _)
  have herase_g_sup : Sg.erase w_star = (L_off.map (fun t => toExp t.2)).toFinset := by
    ext α
    simp only [Sg, Finset.mem_erase, List.mem_toFinset, List.mem_map, hLoff_eq_erase]
    constructor
    · rintro ⟨hne, t, ht, rfl⟩
      refine ⟨t, ?_, rfl⟩
      have htne : t ≠ t_star_sh := fun heq => hne (by rw [heq])
      exact (List.mem_erase_of_ne htne).mpr ht
    · rintro ⟨t, ht, rfl⟩
      have htL : t ∈ L := List.mem_of_mem_erase ht
      have htne : t ≠ t_star_sh := by
        intro heq; subst heq
        have hc := List.count_erase_self (a := t_star_sh) (l := L)
        have h1 := List.nodup_iff_count_le_one.mp hL_self_nodup t_star_sh
        have hpos := List.count_pos_iff.mpr ht
        omega
      refine ⟨fun h => htne (huniq L hL_nodup t htL t_star_sh ht_sh_mem
        (htoExp_inj (List.mem_map_of_mem htL) (List.mem_map_of_mem ht_sh_mem) h)), t, htL, rfl⟩
  have herase_sys : eraseMonoSystem w_star lsys =
      (fun i : Fin 2 => if i = 0 then fPoly else
        { support := (L_off.map (fun t => toExp t.2)).toFinset, coeff := gPoly.coeff }) := by
    funext i; fin_cases i
    · change eraseMonoPoly w_star fPoly = fPoly
      exact herase_f
    · change eraseMonoPoly w_star gPoly =
        { support := (L_off.map (fun t => toExp t.2)).toFinset, coeff := gPoly.coeff }
      unfold eraseMonoPoly gPoly; dsimp only; rw [herase_g_sup]
  refine ⟨lsys, S, w_star, hsub, h0S, hwS, hw_ne_e00, hScard, ?_, ?_⟩
  · refine ⟨fun r => ![(I.roots r) ^ ((1 : ℝ) / (D : ℝ)), (1 - I.roots r) ^ ((1 : ℝ) / (D : ℝ))],
      hlift_inj I.roots I.roots_mono.injective I.roots_pos, fun r => ?_⟩
    have hsh := hshift_roots I.terms (I.roots r) (I.roots_pos r) (I.roots_lt1 r)
      (I.terms_zero r) (I.terms_simple r)
    exact hverify_sub L (fun _ h => h) hL_nodup_toExp (I.roots r) (I.roots_pos r) (I.roots_lt1 r)
      hsh.1 hsh.2
  · refine ⟨fun r => ![(off_roots r) ^ ((1 : ℝ) / (D : ℝ)), (1 - off_roots r) ^ ((1 : ℝ) / (D : ℝ))],
      hlift_inj off_roots hoff_inj hoff_pos, fun r => ?_⟩
    rw [herase_sys]
    have hsh := hshift_roots (I.terms.erase t_star) (off_roots r) (hoff_pos r) (hoff_lt1 r)
      (hoff_zero r) (hoff_simple r)
    exact hverify_sub L_off hLoff_sub hLoff_nodup_toExp (off_roots r) (hoff_pos r) (hoff_lt1 r)
      hsh.1 hsh.2

/-- **Switchable Bivariate Base for `k = 1`**: `SwitchableSystem 2 1 3 1`. -/
theorem bivariate_codim_switchable_1 : SwitchableSystem 2 1 3 1 := by
  let t_star : ℚ × ℚ × ℚ := (1, 1 / 32, 2)
  have ht_mem : t_star ∈ baseCase.terms := by
    simp [baseCase, GenInv.terms, t_star]
  have herase : baseCase.terms.erase t_star = [(-4 / 5, 0, 0), (9 / 10, 1, 0)] := by
    simp [baseCase, GenInv.terms, t_star]
  refine genInv_to_switchable baseCase t_star ht_mem (by norm_num [t_star]) (by norm_num [t_star])
    (fun _ => (8 : ℝ) / 9) (fun a b _ => Subsingleton.elim a b)
    (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => ?_) (fun _ => ?_)
  · rw [herase]; unfold evalGen; norm_num
  · rw [herase]; unfold derivGen; norm_num

/-- **Switchable Bivariate Base for EVERY `k ≥ 2`**: `SwitchableSystem 2 k (3 * k) (3 * (k - 1))`. -/
theorem bivariate_codim_switchable_ge2 (k : ℕ) (hk : 2 ≤ k) :
    SwitchableSystem 2 k (3 * k) (3 * (k - 1)) := by
  cases k with
  | zero => omega
  | succ m =>
    have hm : 1 ≤ m := by omega
    obtain ⟨I⟩ := exists_genInv m hm
    obtain ⟨I', hb0, hb1, htail⟩ := stepInsert_switchable hm I
    let t_star : ℚ × ℚ × ℚ := (I'.c1, I'.a1, I'.b1)
    have ht_mem : t_star ∈ I'.terms := by simp [GenInv.terms, t_star]
    have herase : I'.terms.erase t_star = I'.terms.tail := by
      simp [GenInv.terms, t_star]
    simp only [Nat.add_sub_cancel]
    refine genInv_to_switchable I' t_star ht_mem hb0 hb1
      I.roots I.roots_mono.injective I.roots_pos I.roots_lt1
      (fun r => by rw [herase]; exact (htail r).1)
      (fun r => by rw [herase]; exact (htail r).2)

/-- Unified switchable bivariate theorem for all `k ≥ 1`. -/
theorem bivariate_codim_switchable (k : ℕ) (hk : 1 ≤ k) :
    SwitchableSystem 2 k (3 * k) (if k = 1 then 1 else 3 * (k - 1)) := by
  by_cases hk1 : k = 1
  · subst hk1; simpa using bivariate_codim_switchable_1
  · simp only [if_neg hk1]
    exact bivariate_codim_switchable_ge2 k (by omega)

end MonomialSwitching.BivariateBase
