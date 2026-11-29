import Mathlib.Data.Nat.Fib.Basic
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

end MonomialSwitching
