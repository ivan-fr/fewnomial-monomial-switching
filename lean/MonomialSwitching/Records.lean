import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Analysis.Real.Sqrt
import MonomialSwitching.SwitchLift
import MonomialSwitching.BivariateBase

namespace MonomialSwitching

/-! # Fewnomial Lower Bounds from Universal `d`-Fold Monomial Switching

Every theorem in this file is derived completely unconditionally in pure Lean 4 (zero `sorry`,
zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`) by iterating
`SwitchableSystem.lift` on the 1D base `switchable_1_1` and the 2D base
`BivariateBase.bivariate_codim_switchable`.

Note on scope: Lean formally certifies each mathematical lower-bound predicate
`AttainsFewnomialBound n k R` (existence of a genuine polynomial system in `n` variables
supported on at most `n + k + 1` shared monomials with `R` distinct nondegenerate positive
roots). Comparisons against published literature bounds (Bihan 2007, Bihan–Rojas–Sottile 2007,
univariate Descartes products, El Hilany 2017/2018, Bihan–Santos–Spaenlehauer 2018) and exact
crossover windows are external claims documented in `README.md`, `CLAIMS.md`, and the paper.

Main theorem families:
- `bihan_circuit_bound`: `B(n, 1) ≥ n + 1` for all `n ≥ 1`.
- `bound_B3k_quadratic`: `B(3, k) ≥ 3 (⌊k/2⌋ + 1)(⌈k/2⌉ + 1) - 3` for all `k ≥ 2`,
  instantiated at `k = 2..7` (`9, 15, 24, 33, 45, 57`).
- `fibonacci_diagonal_bound`: `B(n, n) ≥ 3 · F_{2n - 1}` for all `n ≥ 2`
  (`B(4, 4) ≥ 39`, `B(5, 5) ≥ 102`, `B(7, 7) ≥ 699`).
- `bound_B54_ge_63`, `bound_B56_ge_165`: higher-dimensional switching instantiations.
- `bound_Bn2_ge_3n` (`∀ n ≥ 2`), `bound_Bn3_ge_9n_sub_12` (`∀ n ≥ 3`): codimension-2 and
  codimension-3 linear families.
- Diagonal exponential product families (`∀ r ≥ 1`): `B(3r, 3r) ≥ 15^r`,
  `B(5r, 5r) ≥ 102^r`, `B(7r, 7r) ≥ 699^r`.
- Off-diagonal exponential product families (`∀ r ≥ 1`): 11 rays
  `B(3r, 2r) ≥ 9^r`, `B(4r, 2r) ≥ 12^r`, `B(5r, 2r) ≥ 15^r`, `B(4r, 3r) ≥ 24^r`,
  `B(5r, 3r) ≥ 33^r`, `B(3r, 4r) ≥ 24^r`, `B(3r, 5r) ≥ 33^r`, `B(3r, 6r) ≥ 45^r`,
  `B(3r, 7r) ≥ 57^r`, `B(5r, 4r) ≥ 63^r`, `B(5r, 6r) ≥ 165^r`.
- `conditional_odd_diagonal_15_mul_7_pow`: given `HasLaurentSystem 2 2 7`,
  `B(2m + 3, 2m + 3) ≥ 15 · 7^m` for every `m : ℕ`.
-/

/-! ## Section 1: Circuit Lower Bound `B(n, 1) ≥ n + 1` (`∀ n ≥ 1`) -/

/-- Switchable circuit family: `SwitchableSystem n 1 (n + 1) 1` for every `n ≥ 1`. -/
theorem switchable_n_1 : ∀ n : ℕ, 1 ≤ n → SwitchableSystem n 1 (n + 1) 1
  | 0, h => absurd h (by omega)
  | 1, _ => switchable_1_1
  | n + 1, _ => by
    by_cases hn : n = 0
    · subst hn; exact switchable_1_1
    · have ih := switchable_n_1 n (by omega)
      simpa [Nat.add_sub_cancel, one_mul, zero_mul] using ih.lift 1 (le_rfl)

/-- Circuit lower bound (`∀ n ≥ 1`): `B(n, 1) ≥ n + 1` (recovering Bihan 2007). -/
theorem bihan_circuit_bound (n : ℕ) (hn : 1 ≤ n) : AttainsFewnomialBound n 1 (n + 1) :=
  (switchable_n_1 n hn).toSparseSystem

/-! ## Section 2: All-Codimension 3D Quadratic Family `B(3, k)` (`∀ k ≥ 2`) -/

/-- Switchable 3D quadratic family for every `k ≥ 2`:
    applying `d = ⌈k/2⌉` switching to `B(2, ⌊k/2⌋ + 1) = (3(⌊k/2⌋ + 1), 3⌊k/2⌋)` yields
    `R_on = 3 (⌊k/2⌋ + 1)(⌈k/2⌉ + 1) - 3`. -/
theorem switchable_3_k_quadratic (k : ℕ) (hk : 2 ≤ k) :
    SwitchableSystem 3 k (3 * (k / 2 + 1) * ((k + 1) / 2 + 1) - 3)
      (3 * (k / 2 + 1) * ((k + 1) / 2) - 3) := by
  let a : ℕ := k / 2
  let b : ℕ := (k + 1) / 2
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ b := by omega
  have hab : a + b = k := by omega
  have hbase : SwitchableSystem 2 (a + 1) (3 * (a + 1)) (3 * a) := by
    have h := BivariateBase.bivariate_codim_switchable_ge2 (a + 1) (by omega)
    simpa [Nat.add_sub_cancel] using h
  have hlift := hbase.lift b hb1
  have hk_eq : a + 1 + b - 1 = k := by omega
  have hon_eq : b * (3 * (a + 1)) + 3 * a = 3 * (a + 1) * (b + 1) - 3 := by
    have hpos : 3 ≤ 3 * (a + 1) * (b + 1) := by nlinarith
    zify [hpos]; ring
  have hoff_eq : (b - 1) * (3 * (a + 1)) + 3 * a = 3 * (a + 1) * b - 3 := by
    have hpos : 3 ≤ 3 * (a + 1) * b := by nlinarith
    zify [hb1, hpos]; ring
  rw [hk_eq, hon_eq, hoff_eq] at hlift
  exact hlift

/-- 3D quadratic lower bound (`∀ k ≥ 2`):
    `B(3, k) ≥ 3 (⌊k/2⌋ + 1)(⌈k/2⌉ + 1) - 3`. -/
theorem bound_B3k_quadratic (k : ℕ) (hk : 2 ≤ k) :
    AttainsFewnomialBound 3 k (3 * (k / 2 + 1) * ((k + 1) / 2 + 1) - 3) :=
  (switchable_3_k_quadratic k hk).toSparseSystem

theorem switchable_3_2 : SwitchableSystem 3 2 9 3 := by
  simpa using switchable_3_k_quadratic 2 (by norm_num)

theorem switchable_3_3 : SwitchableSystem 3 3 15 9 := by
  have h := switchable_3_k_quadratic 3 (by norm_num)
  norm_num at h
  exact h

theorem switchable_3_4 : SwitchableSystem 3 4 24 15 := by
  have h := switchable_3_k_quadratic 4 (by norm_num)
  norm_num at h
  exact h

theorem switchable_3_5 : SwitchableSystem 3 5 33 24 := by
  have h := switchable_3_k_quadratic 5 (by norm_num)
  norm_num at h
  exact h

theorem switchable_3_6 : SwitchableSystem 3 6 45 33 := by
  have h := switchable_3_k_quadratic 6 (by norm_num)
  norm_num at h
  exact h

theorem switchable_3_7 : SwitchableSystem 3 7 57 45 := by
  have h := switchable_3_k_quadratic 7 (by norm_num)
  norm_num at h
  exact h

/-- `B(3, 2) ≥ 9` (6 monomials in 3 variables). -/
theorem bound_B32_ge_9 : AttainsFewnomialBound 3 2 9 :=
  switchable_3_2.toSparseSystem

/-- `B(3, 3) ≥ 15` (7 monomials in 3 variables). -/
theorem bound_B33_ge_15 : AttainsFewnomialBound 3 3 15 :=
  switchable_3_3.toSparseSystem

/-- `B(3, 4) ≥ 24` (8 monomials in 3 variables). -/
theorem bound_B34_ge_24 : AttainsFewnomialBound 3 4 24 :=
  switchable_3_4.toSparseSystem

/-- `B(3, 5) ≥ 33` (9 monomials in 3 variables). -/
theorem bound_B35_ge_33 : AttainsFewnomialBound 3 5 33 :=
  switchable_3_5.toSparseSystem

/-- `B(3, 6) ≥ 45` (10 monomials in 3 variables). -/
theorem bound_B36_ge_45 : AttainsFewnomialBound 3 6 45 :=
  switchable_3_6.toSparseSystem

/-- `B(3, 7) ≥ 57` (11 monomials in 3 variables). -/
theorem bound_B37_ge_57 : AttainsFewnomialBound 3 7 57 :=
  switchable_3_7.toSparseSystem

/-! ## Section 3: Universal Fibonacci Diagonal Family `B(n, n) ≥ 3 · F_{2n - 1}` (`∀ n ≥ 2`) -/

/-- Switchable Fibonacci diagonal family: iterating `d = 2` switching on `B(2, 2) = (6, 3)`
    produces `SwitchableSystem n n (3 * F_{2n-1}) (3 * F_{2n-2})` for every `n ≥ 2`. -/
theorem switchable_fibonacci_diagonal :
    ∀ n : ℕ, 2 ≤ n → SwitchableSystem n n (3 * Nat.fib (2 * n - 1)) (3 * Nat.fib (2 * n - 2))
  | 0, h => absurd h (by omega)
  | 1, h => absurd h (by omega)
  | 2, _ => by
    have h := BivariateBase.bivariate_codim_switchable_ge2 2 (le_rfl)
    have hf3 : Nat.fib (2 * 2 - 1) = 2 := by decide
    have hf2 : Nat.fib (2 * 2 - 2) = 1 := by decide
    rw [hf3, hf2]
    simpa using h
  | n + 1, hn => by
    by_cases hn2 : n = 1
    · subst hn2
      have h := BivariateBase.bivariate_codim_switchable_ge2 2 (le_rfl)
      have hf3 : Nat.fib (2 * 2 - 1) = 2 := by decide
      have hf2 : Nat.fib (2 * 2 - 2) = 1 := by decide
      rw [hf3, hf2]
      simpa using h
    · have ih := switchable_fibonacci_diagonal n (by omega)
      have hlift := ih.lift 2 (by norm_num)
      have hk_eq : n + 2 - 1 = n + 1 := by omega
      have hfib_even : Nat.fib (2 * n) = Nat.fib (2 * n - 2) + Nat.fib (2 * n - 1) := by
        have hm : 2 * n = (2 * n - 2) + 2 := by omega
        conv_lhs => rw [hm, Nat.fib_add_two]
        have hm1 : 2 * n - 2 + 1 = 2 * n - 1 := by omega
        rw [hm1]
      have hfib_odd : Nat.fib (2 * n + 1) = Nat.fib (2 * n - 1) + Nat.fib (2 * n) := by
        have hm : 2 * n + 1 = (2 * n - 1) + 2 := by omega
        conv_lhs => rw [hm, Nat.fib_add_two]
        have hm1 : 2 * n - 1 + 1 = 2 * n := by omega
        rw [hm1]
      have hon_eq : 2 * (3 * Nat.fib (2 * n - 1)) + 3 * Nat.fib (2 * n - 2) =
          3 * Nat.fib (2 * (n + 1) - 1) := by
        have hidx : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
        rw [hidx, hfib_odd, hfib_even]; ring
      have hoff_eq : (2 - 1) * (3 * Nat.fib (2 * n - 1)) + 3 * Nat.fib (2 * n - 2) =
          3 * Nat.fib (2 * (n + 1) - 2) := by
        have hidx : 2 * (n + 1) - 2 = 2 * n := by omega
        rw [hidx, hfib_even]; ring
      rw [hk_eq, hon_eq, hoff_eq] at hlift
      exact hlift

/-- Universal Fibonacci diagonal lower bound (`∀ n ≥ 2`):
    `B(n, n) ≥ 3 · F_{2n - 1}` (asymptotic growth `~ (3 / √5) φ^{2n - 1}`). -/
theorem fibonacci_diagonal_bound (n : ℕ) (hn : 2 ≤ n) :
    AttainsFewnomialBound n n (3 * Nat.fib (2 * n - 1)) :=
  (switchable_fibonacci_diagonal n hn).toSparseSystem

theorem switchable_4_4 : SwitchableSystem 4 4 39 24 := by
  have h := switchable_fibonacci_diagonal 4 (by norm_num)
  have hf7 : Nat.fib (2 * 4 - 1) = 13 := by decide
  have hf6 : Nat.fib (2 * 4 - 2) = 8 := by decide
  rw [hf7, hf6] at h
  exact h

theorem switchable_5_4 : SwitchableSystem 5 4 63 24 := by
  have h := switchable_4_4.lift 1 (le_rfl)
  norm_num at h
  exact h

theorem switchable_5_5 : SwitchableSystem 5 5 102 63 := by
  have h := switchable_fibonacci_diagonal 5 (by norm_num)
  have hf9 : Nat.fib (2 * 5 - 1) = 34 := by decide
  have hf8 : Nat.fib (2 * 5 - 2) = 21 := by decide
  rw [hf9, hf8] at h
  exact h

theorem switchable_5_6 : SwitchableSystem 5 6 165 102 := by
  have h45 : SwitchableSystem 4 5 63 39 := by
    have h := switchable_3_4.lift 2 (by norm_num)
    norm_num at h
    exact h
  have h56 := h45.lift 2 (by norm_num)
  norm_num at h56
  exact h56

theorem switchable_7_7 : SwitchableSystem 7 7 699 432 := by
  have h := switchable_fibonacci_diagonal 7 (by norm_num)
  have hf13 : Nat.fib (2 * 7 - 1) = 233 := by decide
  have hf12 : Nat.fib (2 * 7 - 2) = 144 := by decide
  rw [hf13, hf12] at h
  exact h

/-- `B(4, 4) ≥ 39` (9 monomials in 4 variables). -/
theorem bound_B44_ge_39 : AttainsFewnomialBound 4 4 39 :=
  switchable_4_4.toSparseSystem

/-- `B(5, 4) ≥ 63` (10 monomials in 5 variables). -/
theorem bound_B54_ge_63 : AttainsFewnomialBound 5 4 63 :=
  switchable_5_4.toSparseSystem

/-- `B(5, 5) ≥ 102` (11 monomials in 5 variables). -/
theorem bound_B55_ge_102 : AttainsFewnomialBound 5 5 102 :=
  switchable_5_5.toSparseSystem

/-- `B(5, 6) ≥ 165` (12 monomials in 5 variables), via
    `(3, 4) = (24, 15) ↦ (4, 5) = (63, 39) ↦ (5, 6) = (165, 102)`. -/
theorem bound_B56_ge_165 : AttainsFewnomialBound 5 6 165 :=
  switchable_5_6.toSparseSystem

/-- `B(7, 7) ≥ 699` (15 monomials in 7 variables). -/
theorem bound_B77_ge_699 : AttainsFewnomialBound 7 7 699 :=
  switchable_7_7.toSparseSystem

/-! ## Section 4: Codimension-2 and Codimension-3 All-Dimension Linear Families -/

/-- All-dimension codimension-2 switchable family: `SwitchableSystem n 2 (3 * n) 3` (`∀ n ≥ 2`). -/
theorem switchable_n_2 : ∀ n : ℕ, 2 ≤ n → SwitchableSystem n 2 (3 * n) 3
  | 0, h => absurd h (by omega)
  | 1, h => absurd h (by omega)
  | 2, _ => by simpa using BivariateBase.bivariate_codim_switchable_ge2 2 (le_rfl)
  | n + 1, _ => by
    by_cases hn : n = 1
    · subst hn; simpa using BivariateBase.bivariate_codim_switchable_ge2 2 (le_rfl)
    · have ih := switchable_n_2 n (by omega)
      have h := ih.lift 1 (le_rfl)
      have hon : 1 * (3 * n) + 3 = 3 * (n + 1) := by ring
      have hoff : (1 - 1) * (3 * n) + 3 = 3 := by simp
      have hk : 2 + 1 - 1 = 2 := rfl
      rw [hk, hon, hoff] at h
      exact h

/-- Codimension-2 linear lower bound (`∀ n ≥ 2`): `B(n, 2) ≥ 3n`. -/
theorem bound_Bn2_ge_3n (n : ℕ) (hn : 2 ≤ n) : AttainsFewnomialBound n 2 (3 * n) :=
  (switchable_n_2 n hn).toSparseSystem

/-- `B(4, 2) ≥ 12` (7 monomials in 4 variables). -/
theorem bound_B42_ge_12 : AttainsFewnomialBound 4 2 12 := by
  simpa using bound_Bn2_ge_3n 4 (by norm_num)

/-- `B(5, 2) ≥ 15` (8 monomials in 5 variables). -/
theorem bound_B52_ge_15 : AttainsFewnomialBound 5 2 15 := by
  simpa using bound_Bn2_ge_3n 5 (by norm_num)

/-- All-dimension codimension-3 switchable family: `SwitchableSystem n 3 (9 * n - 12) 9` (`∀ n ≥ 3`). -/
theorem switchable_n_3 : ∀ n : ℕ, 3 ≤ n → SwitchableSystem n 3 (9 * n - 12) 9
  | 0, h => absurd h (by omega)
  | 1, h => absurd h (by omega)
  | 2, h => absurd h (by omega)
  | 3, _ => by simpa using switchable_3_3
  | n + 1, _ => by
    by_cases hn : n = 2
    · subst hn; simpa using switchable_3_3
    · have ih := switchable_n_3 n (by omega)
      have h := ih.lift 1 (le_rfl)
      have hon : 1 * (9 * n - 12) + 9 = 9 * (n + 1) - 12 := by omega
      have hoff : (1 - 1) * (9 * n - 12) + 9 = 9 := by simp
      have hk : 3 + 1 - 1 = 3 := rfl
      rw [hk, hon, hoff] at h
      exact h

/-- Codimension-3 linear lower bound (`∀ n ≥ 3`): `B(n, 3) ≥ 9n - 12`. -/
theorem bound_Bn3_ge_9n_sub_12 (n : ℕ) (hn : 3 ≤ n) : AttainsFewnomialBound n 3 (9 * n - 12) :=
  (switchable_n_3 n hn).toSparseSystem

/-- `B(4, 3) ≥ 24` (8 monomials in 4 variables). -/
theorem bound_B43_ge_24 : AttainsFewnomialBound 4 3 24 := by
  simpa using bound_Bn3_ge_9n_sub_12 4 (by norm_num)

/-- `B(5, 3) ≥ 33` (9 monomials in 5 variables). -/
theorem bound_B53_ge_33 : AttainsFewnomialBound 5 3 33 := by
  simpa using bound_Bn3_ge_9n_sub_12 5 (by norm_num)

/-! ## Section 5: Exponential Product Families (`∀ r ≥ 1`)

### Diagonal product families
Each theorem below holds for all `r ≥ 1`. (Note: in comparison with El Hilany 2017's
even-dimensional diagonal bound `B(2m, 2m) ≥ 7^m`, the diagonal powers `15^r`, `102^r`,
`699^r` exceed El Hilany's bound only at `r = 1`; for `r ≥ 2`, `7^{⌊rn/2⌋}` is larger.) -/

/-- Diagonal exponential family (`∀ r ≥ 1`): `B(3r, 3r) ≥ 15^r`. -/
theorem exponential_B3r_3r_ge_15_pow (r : ℕ) (hr : 1 ≤ r) :
    AttainsFewnomialBound (3 * r) (3 * r) (15 ^ r) := by
  have h := switchable_3_3.toHasLaurentSystem.pow r hr
  simpa [mul_comm] using h.toSparseSystem

/-- Diagonal exponential family (`∀ r ≥ 1`): `B(5r, 5r) ≥ 102^r`. -/
theorem exponential_B5r_5r_ge_102_pow (r : ℕ) (hr : 1 ≤ r) :
    AttainsFewnomialBound (5 * r) (5 * r) (102 ^ r) := by
  have h := switchable_5_5.toHasLaurentSystem.pow r hr
  simpa [mul_comm] using h.toSparseSystem

/-- Diagonal exponential family (`∀ r ≥ 1`): `B(7r, 7r) ≥ 699^r`. -/
theorem exponential_B7r_7r_ge_699_pow (r : ℕ) (hr : 1 ≤ r) :
    AttainsFewnomialBound (7 * r) (7 * r) (699 ^ r) := by
  have h := switchable_7_7.toHasLaurentSystem.pow r hr
  simpa [mul_comm] using h.toSparseSystem

/-! ### Off-diagonal exponential product families (`∀ r ≥ 1`) -/

/-- Off-diagonal exponential family (`∀ r ≥ 1`): `B(3r, 2r) ≥ 9^r`. -/
theorem exponential_B3r_2r_ge_9_pow (r : ℕ) (hr : 1 ≤ r) :
    AttainsFewnomialBound (3 * r) (2 * r) (9 ^ r) := by
  have h := switchable_3_2.toHasLaurentSystem.pow r hr
  simpa [mul_comm] using h.toSparseSystem

/-- Off-diagonal exponential family (`∀ r ≥ 1`): `B(4r, 2r) ≥ 12^r`. -/
theorem exponential_B4r_2r_ge_12_pow (r : ℕ) (hr : 1 ≤ r) :
    AttainsFewnomialBound (4 * r) (2 * r) (12 ^ r) := by
  have h := (switchable_n_2 4 (by norm_num)).toHasLaurentSystem.pow r hr
  simpa [mul_comm] using h.toSparseSystem

/-- Off-diagonal exponential family (`∀ r ≥ 1`): `B(5r, 2r) ≥ 15^r`. -/
theorem exponential_B5r_2r_ge_15_pow (r : ℕ) (hr : 1 ≤ r) :
    AttainsFewnomialBound (5 * r) (2 * r) (15 ^ r) := by
  have h := (switchable_n_2 5 (by norm_num)).toHasLaurentSystem.pow r hr
  simpa [mul_comm] using h.toSparseSystem

/-- Off-diagonal exponential family (`∀ r ≥ 1`): `B(4r, 3r) ≥ 24^r`. -/
theorem exponential_B4r_3r_ge_24_pow (r : ℕ) (hr : 1 ≤ r) :
    AttainsFewnomialBound (4 * r) (3 * r) (24 ^ r) := by
  have h := (switchable_n_3 4 (by norm_num)).toHasLaurentSystem.pow r hr
  simpa [mul_comm] using h.toSparseSystem

/-- Off-diagonal exponential family (`∀ r ≥ 1`): `B(5r, 3r) ≥ 33^r`. -/
theorem exponential_B5r_3r_ge_33_pow (r : ℕ) (hr : 1 ≤ r) :
    AttainsFewnomialBound (5 * r) (3 * r) (33 ^ r) := by
  have h := (switchable_n_3 5 (by norm_num)).toHasLaurentSystem.pow r hr
  simpa [mul_comm] using h.toSparseSystem

/-- Off-diagonal exponential family (`∀ r ≥ 1`): `B(3r, 4r) ≥ 24^r`. -/
theorem exponential_B3r_4r_ge_24_pow (r : ℕ) (hr : 1 ≤ r) :
    AttainsFewnomialBound (3 * r) (4 * r) (24 ^ r) := by
  have h := switchable_3_4.toHasLaurentSystem.pow r hr
  simpa [mul_comm] using h.toSparseSystem

/-- Off-diagonal exponential family (`∀ r ≥ 1`): `B(3r, 5r) ≥ 33^r`. -/
theorem exponential_B3r_5r_ge_33_pow (r : ℕ) (hr : 1 ≤ r) :
    AttainsFewnomialBound (3 * r) (5 * r) (33 ^ r) := by
  have h := switchable_3_5.toHasLaurentSystem.pow r hr
  simpa [mul_comm] using h.toSparseSystem

/-- Off-diagonal exponential family (`∀ r ≥ 1`): `B(3r, 6r) ≥ 45^r`. -/
theorem exponential_B3r_6r_ge_45_pow (r : ℕ) (hr : 1 ≤ r) :
    AttainsFewnomialBound (3 * r) (6 * r) (45 ^ r) := by
  have h := switchable_3_6.toHasLaurentSystem.pow r hr
  simpa [mul_comm] using h.toSparseSystem

/-- Off-diagonal exponential family (`∀ r ≥ 1`): `B(3r, 7r) ≥ 57^r`. -/
theorem exponential_B3r_7r_ge_57_pow (r : ℕ) (hr : 1 ≤ r) :
    AttainsFewnomialBound (3 * r) (7 * r) (57 ^ r) := by
  have h := switchable_3_7.toHasLaurentSystem.pow r hr
  simpa [mul_comm] using h.toSparseSystem

/-- Off-diagonal exponential family (`∀ r ≥ 1`): `B(5r, 4r) ≥ 63^r`. -/
theorem exponential_B5r_4r_ge_63_pow (r : ℕ) (hr : 1 ≤ r) :
    AttainsFewnomialBound (5 * r) (4 * r) (63 ^ r) := by
  have h := switchable_5_4.toHasLaurentSystem.pow r hr
  simpa [mul_comm] using h.toSparseSystem

/-- Off-diagonal exponential family (`∀ r ≥ 1`): `B(5r, 6r) ≥ 165^r`. -/
theorem exponential_B5r_6r_ge_165_pow (r : ℕ) (hr : 1 ≤ r) :
    AttainsFewnomialBound (5 * r) (6 * r) (165 ^ r) := by
  have h := switchable_5_6.toHasLaurentSystem.pow r hr
  simpa [mul_comm] using h.toSparseSystem

/-! ## Section 6: Conditional Odd-Diagonal Product Bound (`∀ m : ℕ`) -/

/-- Conditional odd-diagonal product bound (`∀ m : ℕ`):
    combining our unconditional pure-Lean theorem `B(3, 3) ≥ 15` with a `(2, 2, 7)` Laurent
    system hypothesis `hEH` (as constructed by El Hilany 2017) yields
    `B(2m + 3, 2m + 3) ≥ 15 · 7^m` for every `m : ℕ`. -/
theorem conditional_odd_diagonal_15_mul_7_pow
    (hEH : HasLaurentSystem 2 2 7) (m : ℕ) :
    AttainsFewnomialBound (2 * m + 3) (2 * m + 3) (15 * 7 ^ m) := by
  by_cases hm : m = 0
  · subst hm; simpa using bound_B33_ge_15
  · have hpow := hEH.pow m (by omega)
    have hprod := switchable_3_3.toHasLaurentSystem.mul hpow
    have hn : 3 + m * 2 = 2 * m + 3 := by ring
    rw [hn] at hprod
    exact hprod.toSparseSystem

/-! ## Section 7: Universal Block Operators, All-`n` Codim-2/3 Super-BRS Bounds,
    and Exact Irrational Eigenvalue Families (`∀ d ≥ 1`) -/

/-- Iterating `d = 1` switching `s` times preserves codimension `k` and `R_off`,
    while advancing `(n, R_on) ↦ (n + s, R_on + s * R_off)`. -/
theorem SwitchableSystem.lift1_iter {n k R_on R_off : ℕ}
    (S : SwitchableSystem n k R_on R_off) :
    ∀ s : ℕ, SwitchableSystem (n + s) k (R_on + s * R_off) R_off
  | 0 => by simpa using S
  | s + 1 => by
    have ih := S.lift1_iter s
    have h := ih.lift 1 (le_rfl)
    have hn : n + s + 1 = n + (s + 1) := by ring
    have hk : k + 1 - 1 = k := by omega
    have hon : 1 * (R_on + s * R_off) + R_off = R_on + (s + 1) * R_off := by ring
    have hoff : (1 - 1) * (R_on + s * R_off) + R_off = R_off := by simp
    rw [hn, hk, hon, hoff] at h
    exact h

/-- **Right Block Operator `M_s`** (`Δn = s + 1`, `Δk = 1`):
    applying one `d = 2` lift followed by `s` lifts of `d = 1` maps
    `(R_on, R_off) ↦ ((s + 2) * R_on + (s + 1) * R_off, R_on + R_off)`. -/
theorem SwitchableSystem.liftBlockRight {n k R_on R_off : ℕ}
    (S : SwitchableSystem n k R_on R_off) (s : ℕ) :
    SwitchableSystem (n + (s + 1)) (k + 1)
      ((s + 2) * R_on + (s + 1) * R_off) (R_on + R_off) := by
  have h2 := S.lift 2 (by norm_num)
  have hk2 : k + 2 - 1 = k + 1 := by omega
  have hoff2 : (2 - 1) * R_on + R_off = R_on + R_off := by ring
  rw [hk2, hoff2] at h2
  have h1 := h2.lift1_iter s
  have hn : n + 1 + s = n + (s + 1) := by ring
  have hon : 2 * R_on + R_off + s * (R_on + R_off) = (s + 2) * R_on + (s + 1) * R_off := by ring
  rw [hn, hon] at h1
  exact h1

/-- **Left Block Operator `N_{s+2}`** (`Δn = 1`, `Δk = s + 1`):
    applying one `d = s + 2` lift maps
    `(R_on, R_off) ↦ ((s + 2) * R_on + R_off, (s + 1) * R_on + R_off)`. -/
theorem SwitchableSystem.liftBlockLeft {n k R_on R_off : ℕ}
    (S : SwitchableSystem n k R_on R_off) (s : ℕ) :
    SwitchableSystem (n + 1) (k + (s + 1))
      ((s + 2) * R_on + R_off) ((s + 1) * R_on + R_off) := by
  have h := S.lift (s + 2) (by omega)
  have hk : k + (s + 2) - 1 = k + (s + 1) := by omega
  have hoff : (s + 2 - 1) * R_on + R_off = (s + 1) * R_on + R_off := by
    have : s + 2 - 1 = s + 1 := by omega
    rw [this]
  rw [hk, hoff] at h
  exact h

/-- Circuit-seeded codimension-2 switchable family (`∀ m ≥ 1, ∀ s : ℕ`):
    `SwitchableSystem (m + s + 1) 2 ((s + 2) * (m + 2) - 1) (m + 2)`. -/
theorem switchable_n_2_from_circuit (m : ℕ) (hm : 1 ≤ m) (s : ℕ) :
    SwitchableSystem (m + (s + 1)) 2 ((s + 2) * (m + 2) - 1) (m + 2) := by
  have h := (switchable_n_1 m hm).liftBlockRight s
  have hk : 1 + 1 = 2 := rfl
  have hpos : 1 ≤ (s + 2) * (m + 2) := by nlinarith
  have hon : (s + 2) * (m + 1) + (s + 1) * 1 = (s + 2) * (m + 2) - 1 := by
    zify [hpos]; ring
  have hoff : m + 1 + 1 = m + 2 := by omega
  rw [hk, hon, hoff] at h
  exact h

/-- **All-`n` Quadratic Codimension-2 Theorem (`∀ n ≥ 3`)**:
    `B(n, 2) ≥ ⌊(n + 3)² / 4⌋ - 1`, which strictly exceeds Bihan–Rojas–Sottile's
    `⌊(n + 2)² / 4⌋` by `+⌊(n + 1)/2⌋` for EVERY `n ≥ 3`. -/
theorem bound_Bn2_quadratic (n : ℕ) (hn : 3 ≤ n) :
    AttainsFewnomialBound n 2 (((n + 3) * (n + 3)) / 4 - 1) := by
  let m : ℕ := (n - 1) / 2
  let s : ℕ := n / 2
  have hm : 1 ≤ m := by omega
  have h := switchable_n_2_from_circuit m hm s
  have hn_eq : m + (s + 1) = n := by omega
  have hR_eq : (s + 2) * (m + 2) - 1 = ((n + 3) * (n + 3)) / 4 - 1 := by
    have hprod : (s + 2) * (m + 2) = ((n + 3) * (n + 3)) / 4 := by
      rcases Nat.even_or_odd n with ⟨t, ht⟩ | ⟨t, ht⟩
      · subst ht
        have hm_eq : m = t - 1 := by omega
        have hs_eq : s = t := by omega
        have h1 : m + 2 = t + 1 := by omega
        have h2 : s + 2 = t + 2 := by omega
        rw [h1, h2]
        have hnum : (t + t + 3) * (t + t + 3) = 4 * ((t + 2) * (t + 1)) + 1 := by ring
        omega
      · subst ht
        have hm_eq : m = t := by omega
        have hs_eq : s = t := by omega
        rw [hm_eq, hs_eq]
        have hnum : (2 * t + 1 + 3) * (2 * t + 1 + 3) = 4 * ((t + 2) * (t + 2)) := by ring
        omega
    rw [hprod]
  rw [hn_eq, hR_eq] at h
  exact h.toSparseSystem

/-- `B(6, 2) ≥ 19` (9 monomials in 6 variables; via `switchable_1_1` → `lift 1` → `lift 2` → 3× `lift 1`). -/
theorem bound_B62_ge_19 : AttainsFewnomialBound 6 2 19 := by
  simpa using bound_Bn2_quadratic 6 (by norm_num)

/-- `B(8, 2) ≥ 29` (11 monomials in 8 variables). -/
theorem bound_B82_ge_29 : AttainsFewnomialBound 8 2 29 := by
  simpa using bound_Bn2_quadratic 8 (by norm_num)

/-- Circuit-seeded codimension-3 switchable family (`∀ m ≥ 1, ∀ s2 s3 : ℕ`):
    with `a1 = m + 2`, `a2 = s2 + 2`, `a3 = s3 + 2` (`a1 + a2 + a3 = n + 4`),
    achieves `R_on = a1 * a2 * a3 + (a1 - 1) * a3 - a1`. -/
theorem switchable_n_3_from_circuit (m : ℕ) (hm : 1 ≤ m) (s2 s3 : ℕ) :
    SwitchableSystem (m + s2 + s3 + 2) 3
      ((m + 2) * (s2 + 2) * (s3 + 2) + (m + 1) * (s3 + 2) - (m + 2))
      ((m + 2) * (s2 + 3) - 1) := by
  have h2 := switchable_n_2_from_circuit m hm s2
  have h3 := h2.liftBlockRight s3
  have hn : m + (s2 + 1) + (s3 + 1) = m + s2 + s3 + 2 := by ring
  have hk : 2 + 1 = 3 := rfl
  have hpos1 : 1 ≤ (s2 + 2) * (m + 2) := by nlinarith
  have hpos2 : m + 2 ≤ (m + 2) * (s2 + 2) * (s3 + 2) + (m + 1) * (s3 + 2) := by nlinarith
  have hon : (s3 + 2) * ((s2 + 2) * (m + 2) - 1) + (s3 + 1) * (m + 2) =
      (m + 2) * (s2 + 2) * (s3 + 2) + (m + 1) * (s3 + 2) - (m + 2) := by
    zify [hpos1, hpos2]; ring
  have hoff : (s2 + 2) * (m + 2) - 1 + (m + 2) = (m + 2) * (s2 + 3) - 1 := by
    have hpos3 : 1 ≤ (m + 2) * (s2 + 3) := by nlinarith
    zify [hpos1, hpos3]; ring
  rw [hn, hk, hon, hoff] at h3
  exact h3

/-- **All-`n` Cubic Codimension-3 Theorem (`∀ n ≥ 4`)**:
    setting `q = (n + 4) / 3`, `r = (n + 4) % 3`, `a1 = q + (if r ≥ 1 then 1 else 0)`,
    `a2 = q`, `a3 = q + (if r = 2 then 1 else 0)` (`a1 + a2 + a3 = n + 4`), gives
    `B(n, 3) ≥ a1 * a2 * a3 + (a1 - 1) * a3 - a1 ~ n³/27 + 5n²/9`. -/
theorem bound_Bn3_cubic (n : ℕ) (hn : 4 ≤ n) :
    let q := (n + 4) / 3
    let r := (n + 4) % 3
    let a1 := q + if 1 ≤ r then 1 else 0
    let a2 := q
    let a3 := q + if r = 2 then 1 else 0
    AttainsFewnomialBound n 3 (a1 * a2 * a3 + (a1 - 1) * a3 - a1) := by
  intro q r a1 a2 a3
  have hq : 2 ≤ q := by omega
  have hr : r < 3 := Nat.mod_lt _ (by norm_num)
  have ha1 : 3 ≤ a1 := by
    dsimp [a1, q, r]
    split_ifs <;> omega
  have ha2 : 2 ≤ a2 := hq
  have ha3 : 2 ≤ a3 := by dsimp [a3]; omega
  let m := a1 - 2
  let s2 := a2 - 2
  let s3 := a3 - 2
  have hm : 1 ≤ m := by omega
  have h := switchable_n_3_from_circuit m hm s2 s3
  have hm2 : m + 2 = a1 := by omega
  have hm1 : m + 1 = a1 - 1 := by omega
  have hs2 : s2 + 2 = a2 := by omega
  have hs3 : s3 + 2 = a3 := by omega
  have hsum : a1 + a2 + a3 = n + 4 := by
    dsimp [a1, a2, a3, q, r]
    have hdiv := Nat.div_add_mod (n + 4) 3
    have hlt : (n + 4) % 3 < 3 := Nat.mod_lt _ (by norm_num)
    split_ifs <;> omega
  have hn_eq : m + s2 + s3 + 2 = n := by omega
  rw [hn_eq, hm2, hm1, hs2, hs3] at h
  exact h.toSparseSystem

/-- `B(6, 3) ≥ 45` (10 monomials in 6 variables; via `B(2,2) = (6,3)` → `lift 1` → `liftBlockRight 2`). -/
theorem bound_B63_ge_45 : AttainsFewnomialBound 6 3 45 := by
  have h22 : SwitchableSystem 2 2 6 3 := by
    simpa using BivariateBase.bivariate_codim_switchable_ge2 2 (le_rfl)
  have h32 := h22.lift1_iter 1
  have h63 := h32.liftBlockRight 2
  norm_num at h63
  exact h63.toSparseSystem

/-- `B(8, 3) ≥ 72` (12 monomials in 8 variables). -/
theorem bound_B83_ge_72 : AttainsFewnomialBound 8 3 72 := by
  simpa using bound_Bn3_cubic 8 (by norm_num)

/-- `B(10, 3) ≥ 115` (14 monomials in 10 variables). -/
theorem bound_B10_3_ge_115 : AttainsFewnomialBound 10 3 115 := by
  simpa using bound_Bn3_cubic 10 (by norm_num)

/-- `B(16, 3) ≥ 329` (20 monomials in 16 variables). -/
theorem bound_B16_3_ge_329 : AttainsFewnomialBound 16 3 329 := by
  simpa using bound_Bn3_cubic 16 (by norm_num)

/-- Exact dominant eigenvalue `λ_s = ((s + 3) + √((s + 3)² - 4)) / 2` shared by both
    the right block operator `M_s` (`Δn = s+1, Δk = 1`) and the left block operator
    `N_{s+2}` (`Δn = 1, Δk = s+1`). -/
noncomputable def switchingEigenvalue (s : ℕ) : ℝ :=
  (((s : ℝ) + 3) + Real.sqrt (((s : ℝ) + 3) ^ 2 - 4)) / 2

lemma switchingEigenvalue_sq (s : ℕ) :
    (switchingEigenvalue s) ^ 2 = ((s : ℝ) + 3) * switchingEigenvalue s - 1 := by
  unfold switchingEigenvalue
  have hs : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  have hnonneg : (0 : ℝ) ≤ ((s : ℝ) + 3) ^ 2 - 4 := by nlinarith
  have hsq : Real.sqrt (((s : ℝ) + 3) ^ 2 - 4) ^ 2 = ((s : ℝ) + 3) ^ 2 - 4 :=
    Real.sq_sqrt hnonneg
  nlinarith

/-- For EVERY `s : ℕ` (`d = s + 1 ≥ 1`), the switching eigenvalue `λ_s` strictly exceeds
    the Bihan–Rojas–Sottile / Descartes factor `d + 1 = s + 2`. -/
theorem switchingEigenvalue_gt_brs (s : ℕ) : ((s : ℝ) + 2) < switchingEigenvalue s := by
  unfold switchingEigenvalue
  have hs : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  have hgt : ((s : ℝ) + 1) < Real.sqrt (((s : ℝ) + 3) ^ 2 - 4) := by
    rw [Real.lt_sqrt (by positivity)]
    nlinarith
  linarith

/-- Pure `ℕ` state pair for iterating the right block `M_s` on `switchable_1_1 = (2, 1)`. -/
def rightBlockPair (s : ℕ) : ℕ → ℕ × ℕ
  | 0 => (2, 1)
  | r + 1 =>
    let p := rightBlockPair s r
    ((s + 2) * p.1 + (s + 1) * p.2, p.1 + p.2)

/-- Pure `ℕ` state pair for iterating the left block `N_{s+2}` on `switchable_1_1 = (2, 1)`. -/
def leftBlockPair (s : ℕ) : ℕ → ℕ × ℕ
  | 0 => (2, 1)
  | r + 1 =>
    let p := leftBlockPair s r
    ((s + 2) * p.1 + p.2, (s + 1) * p.1 + p.2)

theorem switchable_rightBlock_iter (s : ℕ) :
    ∀ r : ℕ, SwitchableSystem (1 + r * (s + 1)) (1 + r)
      (rightBlockPair s r).1 (rightBlockPair s r).2
  | 0 => by simpa [rightBlockPair] using switchable_1_1
  | r + 1 => by
    have ih := switchable_rightBlock_iter s r
    have h := ih.liftBlockRight s
    have hn : 1 + r * (s + 1) + (s + 1) = 1 + (r + 1) * (s + 1) := by ring
    have hk : 1 + r + 1 = 1 + (r + 1) := by ring
    rw [hn, hk] at h
    simpa [rightBlockPair] using h

theorem switchable_leftBlock_iter (s : ℕ) :
    ∀ r : ℕ, SwitchableSystem (1 + r) (1 + r * (s + 1))
      (leftBlockPair s r).1 (leftBlockPair s r).2
  | 0 => by simpa [leftBlockPair] using switchable_1_1
  | r + 1 => by
    have ih := switchable_leftBlock_iter s r
    have h := ih.liftBlockLeft s
    have hn : 1 + r + 1 = 1 + (r + 1) := by ring
    have hk : 1 + r * (s + 1) + (s + 1) = 1 + (r + 1) * (s + 1) := by ring
    rw [hn, hk] at h
    simpa [leftBlockPair] using h

lemma rightBlockPair_snd_le_fst (s : ℕ) :
    ∀ r : ℕ, (rightBlockPair s r).2 ≤ (rightBlockPair s r).1
  | 0 => by simp [rightBlockPair]
  | r + 1 => by
    simp only [rightBlockPair]
    nlinarith [rightBlockPair_snd_le_fst s r]

lemma leftBlockPair_snd_le_fst (s : ℕ) :
    ∀ r : ℕ, (leftBlockPair s r).2 ≤ (leftBlockPair s r).1
  | 0 => by simp [leftBlockPair]
  | r + 1 => by
    simp only [leftBlockPair]
    nlinarith [leftBlockPair_snd_le_fst s r]

/-- **Universal Right Eigenvalue Theorem (`∀ s r : ℕ`)**:
    for every slope `d = s + 1 ≥ 1` (`α = d / (d + 1) ∈ [1/2, 1)`) and every `r : ℕ`,
    `B(1 + r*(s + 1), 1 + r) ≥ R` with `(R : ℝ) ≥ λ_s ^ r`, where
    `λ_s = ((s + 3) + √((s + 3)² - 4)) / 2 > s + 2`. -/
theorem switching_right_eigenvalue_bound (s r : ℕ) :
    ∃ R : ℕ, AttainsFewnomialBound (1 + r * (s + 1)) (1 + r) R ∧
      (switchingEigenvalue s) ^ r ≤ (R : ℝ) := by
  refine ⟨(rightBlockPair s r).1, (switchable_rightBlock_iter s r).toSparseSystem, ?_⟩
  set lam : ℝ := switchingEigenvalue s
  have hlam_gt : (2 : ℝ) < lam := by
    have h1 := switchingEigenvalue_gt_brs s
    have hs : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
    linarith
  have hlam_sq : lam ^ 2 = ((s : ℝ) + 3) * lam - 1 := switchingEigenvalue_sq s
  set c : ℝ := lam - ((s : ℝ) + 2)
  have hc_pos : 0 < c := by
    have := switchingEigenvalue_gt_brs s
    dsimp [c]; linarith
  have hc_lt1 : c < 1 := by
    dsimp [c]
    have hmul : (lam - ((s : ℝ) + 2)) * lam = lam - 1 := by nlinarith
    nlinarith
  have hlin : ∀ k : ℕ,
      ((rightBlockPair s k).1 : ℝ) + c * ((rightBlockPair s k).2 : ℝ) =
        (2 + c) * lam ^ k := by
    intro k
    induction k with
    | zero => simp [rightBlockPair]
    | succ k ih =>
      simp only [rightBlockPair, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      have hstep1 : ((s : ℝ) + 2) + c = lam := by dsimp [c]; ring
      have hstep2 : ((s : ℝ) + 1) + c = lam * c := by
        dsimp [c]; nlinarith
      calc
        ((s : ℝ) + 2) * ((rightBlockPair s k).1 : ℝ) +
            ((s : ℝ) + 1) * ((rightBlockPair s k).2 : ℝ) +
            c * (((rightBlockPair s k).1 : ℝ) + ((rightBlockPair s k).2 : ℝ))
          = (((s : ℝ) + 2) + c) * ((rightBlockPair s k).1 : ℝ) +
              (((s : ℝ) + 1) + c) * ((rightBlockPair s k).2 : ℝ) := by ring
        _ = lam * (((rightBlockPair s k).1 : ℝ) + c * ((rightBlockPair s k).2 : ℝ)) := by
            rw [hstep1, hstep2]; ring
        _ = lam * ((2 + c) * lam ^ k) := by rw [ih]
        _ = (2 + c) * lam ^ (k + 1) := by rw [pow_succ]; ring
  have hle : ((rightBlockPair s r).2 : ℝ) ≤ ((rightBlockPair s r).1 : ℝ) := by
    exact_mod_cast rightBlockPair_snd_le_fst s r
  have hnonneg : (0 : ℝ) ≤ ((rightBlockPair s r).2 : ℝ) := Nat.cast_nonneg _
  have hpow_pos : (0 : ℝ) < lam ^ r := pow_pos (by linarith) r
  have h1 := hlin r
  nlinarith

/-- **Universal Left Eigenvalue Theorem (`∀ s r : ℕ`)**:
    symmetrically, for every `d = s + 1 ≥ 1` (`α = 1 / (d + 1) ∈ (0, 1/2]`) and every `r : ℕ`,
    `B(1 + r, 1 + r*(s + 1)) ≥ R` with `(R : ℝ) ≥ λ_s ^ r`. -/
theorem switching_left_eigenvalue_bound (s r : ℕ) :
    ∃ R : ℕ, AttainsFewnomialBound (1 + r) (1 + r * (s + 1)) R ∧
      (switchingEigenvalue s) ^ r ≤ (R : ℝ) := by
  refine ⟨(leftBlockPair s r).1, (switchable_leftBlock_iter s r).toSparseSystem, ?_⟩
  set lam : ℝ := switchingEigenvalue s
  have hlam_gt : (2 : ℝ) < lam := by
    have h1 := switchingEigenvalue_gt_brs s
    have hs : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
    linarith
  have hlam_sq : lam ^ 2 = ((s : ℝ) + 3) * lam - 1 := switchingEigenvalue_sq s
  have hs1_pos : (0 : ℝ) < (s : ℝ) + 1 := by positivity
  set c : ℝ := (lam - ((s : ℝ) + 2)) / ((s : ℝ) + 1)
  have hc_pos : 0 < c := div_pos (by have := switchingEigenvalue_gt_brs s; linarith) hs1_pos
  have hc_lt1 : c < 1 := by
    dsimp [c]
    rw [div_lt_one hs1_pos]
    have hmul : (lam - ((s : ℝ) + 2)) * lam = lam - 1 := by nlinarith
    have hlt : lam - ((s : ℝ) + 2) < 1 := by nlinarith
    linarith
  have hlin : ∀ k : ℕ,
      ((leftBlockPair s k).1 : ℝ) + c * ((leftBlockPair s k).2 : ℝ) =
        (2 + c) * lam ^ k := by
    intro k
    induction k with
    | zero => simp [leftBlockPair]
    | succ k ih =>
      simp only [leftBlockPair, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      have hc_mul : ((s : ℝ) + 1) * c = lam - ((s : ℝ) + 2) := by
        dsimp [c]; field_simp [hs1_pos.ne']
      have hstep1 : ((s : ℝ) + 2) + ((s : ℝ) + 1) * c = lam := by linarith
      have hstep2 : 1 + c = lam * c := by
        have hmul_s : ((s : ℝ) + 1) * (1 + c) = ((s : ℝ) + 1) * (lam * c) := by
          have : ((s : ℝ) + 1) * (lam * c) = lam * (((s : ℝ) + 1) * c) := by ring
          rw [this, hc_mul]
          have : ((s : ℝ) + 1) * (1 + c) = ((s : ℝ) + 1) + ((s : ℝ) + 1) * c := by ring
          rw [this, hc_mul]
          nlinarith
        exact mul_left_cancel₀ hs1_pos.ne' hmul_s
      calc
        ((s : ℝ) + 2) * ((leftBlockPair s k).1 : ℝ) + ((leftBlockPair s k).2 : ℝ) +
            c * (((s : ℝ) + 1) * ((leftBlockPair s k).1 : ℝ) + ((leftBlockPair s k).2 : ℝ))
          = (((s : ℝ) + 2) + ((s : ℝ) + 1) * c) * ((leftBlockPair s k).1 : ℝ) +
              (1 + c) * ((leftBlockPair s k).2 : ℝ) := by ring
        _ = lam * (((leftBlockPair s k).1 : ℝ) + c * ((leftBlockPair s k).2 : ℝ)) := by
            rw [hstep1, hstep2]; ring
        _ = lam * ((2 + c) * lam ^ k) := by rw [ih]
        _ = (2 + c) * lam ^ (k + 1) := by rw [pow_succ]; ring
  have hle : ((leftBlockPair s r).2 : ℝ) ≤ ((leftBlockPair s r).1 : ℝ) := by
    exact_mod_cast leftBlockPair_snd_le_fst s r
  have hnonneg : (0 : ℝ) ≤ ((leftBlockPair s r).2 : ℝ) := Nat.cast_nonneg _
  have hpow_pos : (0 : ℝ) < lam ^ r := pow_pos (by linarith) r
  have h1 := hlin r
  nlinarith

end MonomialSwitching
