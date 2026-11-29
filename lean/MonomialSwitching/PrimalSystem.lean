import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

open scoped BigOperators

namespace MonomialSwitching

/-! # Core Fewnomial Polynomial Systems, Laurent Clearing, Products & Switchable Systems

This foundational module defines:
1. Genuine multivariate polynomial systems (`SparseSystem n`), exact Jacobians, and the
   standard fewnomial lower-bound predicate `AttainsFewnomialBound n k R` (`B(n, k) ≥ R`).
2. Laurent polynomial systems (`LaurentSystem n`), uniform denominator clearing
   (`HasLaurentSystem.toSparseSystem`), and disjoint monomial-sharing products
   (`HasLaurentSystem.mul`, `HasLaurentSystem.pow`).
3. Switchable Laurent systems (`SwitchableSystem n k R_on R_off`): Laurent systems with a
   distinguished non-constant monomial `w_star` whose presence ("ON") yields `R_on`
   nondegenerate positive roots and whose deletion ("OFF") yields `R_off` nondegenerate
   positive roots.
-/

/-! ## Section 1: Genuine Multivariate Polynomial Systems & Jacobians -/

structure SparsePoly (n : ℕ) where
  support : Finset (Fin n → ℕ)
  coeff : (Fin n → ℕ) → ℝ

abbrev SparseSystem (n : ℕ) := Fin n → SparsePoly n

def evalMono {n : ℕ} (α : Fin n → ℕ) (x : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, (x i) ^ (α i)

def evalPoly {n : ℕ} (p : SparsePoly n) (x : Fin n → ℝ) : ℝ :=
  ∑ α ∈ p.support, p.coeff α * evalMono α x

def partialDerivMono {n : ℕ} (α : Fin n → ℕ) (j : Fin n) (x : Fin n → ℝ) : ℝ :=
  (α j : ℝ) * (x j) ^ (α j - 1) * ∏ i ∈ Finset.univ.erase j, (x i) ^ (α i)

def partialDerivPoly {n : ℕ} (p : SparsePoly n) (j : Fin n) (x : Fin n → ℝ) : ℝ :=
  ∑ α ∈ p.support, p.coeff α * partialDerivMono α j x

def jacobian {n : ℕ} (sys : SparseSystem n) (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun i j => partialDerivPoly (sys i) j x)

def totalMonomials {n : ℕ} (sys : SparseSystem n) : Finset (Fin n → ℕ) :=
  Finset.univ.biUnion (fun i => (sys i).support)

def IsNondegenPosRoot {n : ℕ} (sys : SparseSystem n) (x : Fin n → ℝ) : Prop :=
  (∀ i : Fin n, 0 < x i) ∧
  (∀ i : Fin n, evalPoly (sys i) x = 0) ∧
  Matrix.det (jacobian sys x) ≠ 0

def HasAtLeastRoots {n : ℕ} (sys : SparseSystem n) (R : ℕ) : Prop :=
  ∃ roots : Fin R → (Fin n → ℝ),
    Function.Injective roots ∧ ∀ r : Fin R, IsNondegenPosRoot sys (roots r)

/-- Standard fewnomial lower-bound predicate: `B(n, k) ≥ R`, witnessed by a genuine polynomial
    system in `n` variables supported on at most `n + k + 1` distinct monomials having at least
    `R` distinct nondegenerate roots in the positive orthant `ℝ_{>0}^n`. -/
def AttainsFewnomialBound (n k R : ℕ) : Prop :=
  ∃ sys : SparseSystem n,
    (totalMonomials sys).card ≤ n + k + 1 ∧
    HasAtLeastRoots sys R

lemma mul_partialDerivMono {n : ℕ} (α : Fin n → ℕ) (j : Fin n) {x : Fin n → ℝ}
    (_hx : ∀ i, 0 < x i) :
    x j * partialDerivMono α j x = (α j : ℝ) * evalMono α x := by
  unfold partialDerivMono evalMono
  rw [← Finset.mul_prod_erase Finset.univ (fun i => (x i) ^ (α i)) (Finset.mem_univ j)]
  cases hα : α j with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel, pow_succ]
    ring

lemma det_ne_zero_of_mulVec_eq_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hker : ∀ w : Fin n → ℝ, M.mulVec w = 0 → w = 0) :
    M.det ≠ 0 := by
  intro hdet
  obtain ⟨w, hw_ne, hw_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact hw_ne (hker w hw_zero)

/-! ## Section 2: Laurent Systems, Denominator Clearing & Monomial-Sharing Products -/

structure LaurentPoly (n : ℕ) where
  support : Finset (Fin n → ℤ)
  coeff : (Fin n → ℤ) → ℝ

abbrev LaurentSystem (n : ℕ) := Fin n → LaurentPoly n

noncomputable def evalLaurentMono {n : ℕ} (α : Fin n → ℤ) (x : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, (x i) ^ (α i)

noncomputable def evalLaurent {n : ℕ} (p : LaurentPoly n) (x : Fin n → ℝ) : ℝ :=
  ∑ α ∈ p.support, p.coeff α * evalLaurentMono α x

noncomputable def logDerivLaurent {n : ℕ} (p : LaurentPoly n) (j : Fin n) (x : Fin n → ℝ) : ℝ :=
  ∑ α ∈ p.support, p.coeff α * (α j : ℝ) * evalLaurentMono α x

def IsNondegenPosLaurentRoot {n : ℕ} (lsys : LaurentSystem n) (x : Fin n → ℝ) : Prop :=
  (∀ i : Fin n, 0 < x i) ∧
  (∀ i : Fin n, evalLaurent (lsys i) x = 0) ∧
  (∀ v : Fin n → ℝ,
    (∀ i : Fin n, ∑ j : Fin n, logDerivLaurent (lsys i) j x * v j = 0) → v = 0)

def HasLaurentSystem (n k R : ℕ) : Prop :=
  ∃ (lsys : LaurentSystem n) (S : Finset (Fin n → ℤ)),
    (∀ i : Fin n, (lsys i).support ⊆ S) ∧
    (0 : Fin n → ℤ) ∈ S ∧
    S.card ≤ n + k + 1 ∧
    ∃ roots : Fin R → (Fin n → ℝ),
      Function.Injective roots ∧ ∀ r : Fin R, IsNondegenPosLaurentRoot lsys (roots r)

def shiftExp {n : ℕ} (s : Fin n → ℕ) (α : Fin n → ℤ) : Fin n → ℕ :=
  fun j => (α j + (s j : ℤ)).toNat

lemma shiftExp_injOn {n : ℕ} (s : Fin n → ℕ) (S : Finset (Fin n → ℤ))
    (hnonneg : ∀ α ∈ S, ∀ j, 0 ≤ α j + (s j : ℤ)) :
    Set.InjOn (shiftExp s) (S : Set (Fin n → ℤ)) := by
  intro α hα β hβ heq
  funext j
  have hj := congrFun heq j
  unfold shiftExp at hj
  have h1 : ((α j + (s j : ℤ)).toNat : ℤ) = α j + (s j : ℤ) := Int.toNat_of_nonneg (hnonneg α hα j)
  have h2 : ((β j + (s j : ℤ)).toNat : ℤ) = β j + (s j : ℤ) := Int.toNat_of_nonneg (hnonneg β hβ j)
  omega

noncomputable def shiftLaurentPoly {n : ℕ} (s : Fin n → ℕ) (p : LaurentPoly n) : SparsePoly n where
  support := p.support.image (shiftExp s)
  coeff := fun β =>
    if h : ∃ α ∈ p.support, shiftExp s α = β then p.coeff h.choose else 0

lemma evalMono_shiftExp {n : ℕ} (s : Fin n → ℕ) (α : Fin n → ℤ) {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (hnn : ∀ j, 0 ≤ α j + (s j : ℤ)) :
    evalMono (shiftExp s α) x = evalMono s x * evalLaurentMono α x := by
  unfold evalMono evalLaurentMono shiftExp
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro j _
  have hne : x j ≠ 0 := ne_of_gt (hx j)
  have hcast : ((α j + (s j : ℤ)).toNat : ℤ) = α j + (s j : ℤ) := Int.toNat_of_nonneg (hnn j)
  rw [← zpow_natCast (x j), hcast, zpow_add₀ hne, zpow_natCast, mul_comm]

lemma evalPoly_shiftLaurentPoly {n : ℕ} (s : Fin n → ℕ) (p : LaurentPoly n) {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (hnn : ∀ α ∈ p.support, ∀ j, 0 ≤ α j + (s j : ℤ)) :
    evalPoly (shiftLaurentPoly s p) x = evalMono s x * evalLaurent p x := by
  unfold evalPoly evalLaurent shiftLaurentPoly
  dsimp only
  rw [Finset.sum_image (shiftExp_injOn s p.support hnn), Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro α hα
  have hex : ∃ α' ∈ p.support, shiftExp s α' = shiftExp s α := ⟨α, hα, rfl⟩
  rw [dif_pos hex]
  have hch : hex.choose = α :=
    shiftExp_injOn s p.support hnn hex.choose_spec.1 hα hex.choose_spec.2
  rw [hch, evalMono_shiftExp s α hx (hnn α hα)]
  ring

lemma mul_partialDerivPoly_shiftLaurentPoly {n : ℕ} (s : Fin n → ℕ) (p : LaurentPoly n)
    (j : Fin n) {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (hnn : ∀ α ∈ p.support, ∀ k, 0 ≤ α k + (s k : ℤ))
    (hzero : evalLaurent p x = 0) :
    x j * partialDerivPoly (shiftLaurentPoly s p) j x = evalMono s x * logDerivLaurent p j x := by
  unfold partialDerivPoly logDerivLaurent shiftLaurentPoly
  dsimp only
  rw [Finset.mul_sum, Finset.sum_image (shiftExp_injOn s p.support hnn)]
  have hstep : ∀ α ∈ p.support,
      x j * ((if h : ∃ α' ∈ p.support, shiftExp s α' = shiftExp s α then p.coeff h.choose else 0) *
        partialDerivMono (shiftExp s α) j x) =
      evalMono s x * (p.coeff α * (α j : ℝ) * evalLaurentMono α x) +
      (s j : ℝ) * evalMono s x * (p.coeff α * evalLaurentMono α x) := by
    intro α hα
    have hex : ∃ α' ∈ p.support, shiftExp s α' = shiftExp s α := ⟨α, hα, rfl⟩
    rw [dif_pos hex]
    have hch : hex.choose = α :=
      shiftExp_injOn s p.support hnn hex.choose_spec.1 hα hex.choose_spec.2
    rw [hch]
    have h1 : x j * (p.coeff α * partialDerivMono (shiftExp s α) j x) =
        p.coeff α * (x j * partialDerivMono (shiftExp s α) j x) := by ring
    rw [h1, mul_partialDerivMono (shiftExp s α) j hx, evalMono_shiftExp s α hx (hnn α hα)]
    have hcast : ((shiftExp s α j : ℕ) : ℝ) = (α j : ℝ) + (s j : ℝ) := by
      unfold shiftExp
      have hi : ((α j + (s j : ℤ)).toNat : ℤ) = α j + (s j : ℤ) := Int.toNat_of_nonneg (hnn α hα j)
      exact_mod_cast hi
    rw [hcast]
    ring
  rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hzero' : ∑ α ∈ p.support, p.coeff α * evalLaurentMono α x = 0 := hzero
  rw [hzero', mul_zero, add_zero]

noncomputable def shiftLaurentSystem {n : ℕ} (s : Fin n → ℕ) (sys : LaurentSystem n) :
    SparseSystem n :=
  fun i => shiftLaurentPoly s (sys i)

lemma totalMonomials_shiftLaurentSystem_card_le {n : ℕ} (s : Fin n → ℕ) (sys : LaurentSystem n)
    (S : Finset (Fin n → ℤ)) (hsub : ∀ i, (sys i).support ⊆ S) :
    (totalMonomials (shiftLaurentSystem s sys)).card ≤ S.card := by
  have h1 : totalMonomials (shiftLaurentSystem s sys) ⊆ S.image (shiftExp s) := by
    intro β hβ
    unfold totalMonomials shiftLaurentSystem shiftLaurentPoly at hβ
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at hβ ⊢
    obtain ⟨i, α, hα, rfl⟩ := hβ
    exact ⟨α, hsub i hα, rfl⟩
  exact (Finset.card_le_card h1).trans Finset.card_image_le

lemma isNondegenPosRoot_shiftLaurentSystem {n : ℕ} (s : Fin n → ℕ) (sys : LaurentSystem n)
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    (hnn : ∀ i, ∀ α ∈ (sys i).support, ∀ j, 0 ≤ α j + (s j : ℤ))
    (hroot : ∀ i, evalLaurent (sys i) x = 0)
    (hker : ∀ v : Fin n → ℝ,
      (∀ i, ∑ j : Fin n, logDerivLaurent (sys i) j x * v j = 0) → v = 0) :
    IsNondegenPosRoot (shiftLaurentSystem s sys) x := by
  refine ⟨hx, ?_, ?_⟩
  · intro i
    rw [shiftLaurentSystem, evalPoly_shiftLaurentPoly s (sys i) hx (hnn i), hroot i, mul_zero]
  · refine det_ne_zero_of_mulVec_eq_zero _ ?_
    intro w hw
    have hms_pos : 0 < evalMono s x := Finset.prod_pos (fun j _ => pow_pos (hx j) _)
    let v : Fin n → ℝ := fun j => w j / x j
    have hv_zero : ∀ i, ∑ j : Fin n, logDerivLaurent (sys i) j x * v j = 0 := by
      intro i
      have hwi := congrFun hw i
      simp only [Matrix.mulVec, dotProduct, jacobian, Matrix.of_apply, Pi.zero_apply] at hwi
      have hsum : evalMono s x * ∑ j : Fin n, logDerivLaurent (sys i) j x * v j = 0 := by
        rw [Finset.mul_sum]
        calc ∑ j : Fin n, evalMono s x * (logDerivLaurent (sys i) j x * v j)
            = ∑ j : Fin n, (evalMono s x * logDerivLaurent (sys i) j x) * (w j / x j) := by
              refine Finset.sum_congr rfl (fun j _ => by dsimp only [v]; ring)
          _ = ∑ j : Fin n, (x j * partialDerivPoly (shiftLaurentPoly s (sys i)) j x) * (w j / x j) := by
              refine Finset.sum_congr rfl (fun j _ => ?_)
              rw [mul_partialDerivPoly_shiftLaurentPoly s (sys i) j hx (hnn i) (hroot i)]
          _ = ∑ j : Fin n, partialDerivPoly (shiftLaurentSystem s sys i) j x * w j := by
              refine Finset.sum_congr rfl (fun j _ => ?_)
              have hne : x j ≠ 0 := ne_of_gt (hx j)
              unfold shiftLaurentSystem
              field_simp
          _ = 0 := hwi
      exact (mul_eq_zero.mp hsum).resolve_left (ne_of_gt hms_pos)
    have hv : v = 0 := hker v hv_zero
    funext j
    have hvj := congrFun hv j
    dsimp only [v, Pi.zero_apply] at hvj
    exact (div_eq_zero_iff.mp hvj).resolve_right (ne_of_gt (hx j))

/-- Clear all negative exponents uniformly to obtain a genuine polynomial `SparseSystem n`. -/
theorem HasLaurentSystem.toSparseSystem {n k R : ℕ} (h : HasLaurentSystem n k R) :
    AttainsFewnomialBound n k R := by
  obtain ⟨lsys, S, hsub, _, hcard, roots, hinj, hok⟩ := h
  let s : Fin n → ℕ := fun j => S.sup (fun α => (-α j).toNat)
  have hnn : ∀ i : Fin n, ∀ α ∈ (lsys i).support, ∀ j : Fin n, 0 ≤ α j + (s j : ℤ) := by
    intro i α hα j
    have hαS : α ∈ S := hsub i hα
    have hle : (-α j).toNat ≤ s j := Finset.le_sup (f := fun β : Fin n → ℤ => (-β j).toNat) hαS
    have hleZ : ((-α j).toNat : ℤ) ≤ (s j : ℤ) := Int.ofNat_le.mpr hle
    by_cases hsign : 0 ≤ α j
    · omega
    · have hpos : 0 ≤ -α j := by omega
      have htn : ((-α j).toNat : ℤ) = -α j := Int.toNat_of_nonneg hpos
      omega
  refine ⟨shiftLaurentSystem s lsys,
    (totalMonomials_shiftLaurentSystem_card_le s lsys S hsub).trans hcard,
    ⟨roots, hinj, fun r =>
      isNondegenPosRoot_shiftLaurentSystem s lsys (hok r).1 hnn (hok r).2.1 (hok r).2.2⟩⟩

/-! ## Section 3: Disjoint Products Sharing Constant Monomial `0` in `HasLaurentSystem` -/

def liftLeftZ {n₁ n₂ : ℕ} (α : Fin n₁ → ℤ) : Fin (n₁ + n₂) → ℤ :=
  Fin.append α (fun _ => 0)

def liftRightZ {n₁ n₂ : ℕ} (β : Fin n₂ → ℤ) : Fin (n₁ + n₂) → ℤ :=
  Fin.append (fun _ => 0) β

lemma liftLeftZ_injective {n₁ n₂ : ℕ} : Function.Injective (@liftLeftZ n₁ n₂) := by
  intro α₁ α₂ h; funext i
  have hi := congrFun h (Fin.castAdd n₂ i)
  simpa only [liftLeftZ, Fin.append_left] using hi

lemma liftRightZ_injective {n₁ n₂ : ℕ} : Function.Injective (@liftRightZ n₁ n₂) := by
  intro β₁ β₂ h; funext i
  have hi := congrFun h (Fin.natAdd n₁ i)
  simpa only [liftRightZ, Fin.append_right] using hi

lemma liftLeftZ_zero {n₁ n₂ : ℕ} : @liftLeftZ n₁ n₂ 0 = 0 := by
  funext i; refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;> simp [liftLeftZ]

lemma liftRightZ_zero {n₁ n₂ : ℕ} : @liftRightZ n₁ n₂ 0 = 0 := by
  funext i; refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;> simp [liftRightZ]

noncomputable def liftLeftLaurent {n₁ n₂ : ℕ} (p : LaurentPoly n₁) : LaurentPoly (n₁ + n₂) where
  support := p.support.image (@liftLeftZ n₁ n₂)
  coeff := fun γ => p.coeff (fun i => γ (Fin.castAdd n₂ i))

noncomputable def liftRightLaurent {n₁ n₂ : ℕ} (p : LaurentPoly n₂) : LaurentPoly (n₁ + n₂) where
  support := p.support.image (@liftRightZ n₁ n₂)
  coeff := fun γ => p.coeff (fun i => γ (Fin.natAdd n₁ i))

lemma evalLaurentMono_liftLeftZ {n₁ n₂ : ℕ} (α : Fin n₁ → ℤ) (x : Fin n₁ → ℝ) (y : Fin n₂ → ℝ) :
    evalLaurentMono (liftLeftZ α) (Fin.append x y) = evalLaurentMono α x := by
  unfold evalLaurentMono liftLeftZ
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, zpow_zero, Finset.prod_const_one, mul_one]

lemma evalLaurentMono_liftRightZ {n₁ n₂ : ℕ} (β : Fin n₂ → ℤ) (x : Fin n₁ → ℝ) (y : Fin n₂ → ℝ) :
    evalLaurentMono (liftRightZ β) (Fin.append x y) = evalLaurentMono β y := by
  unfold evalLaurentMono liftRightZ
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, zpow_zero, Finset.prod_const_one, one_mul]

lemma evalLaurent_liftLeft {n₁ n₂ : ℕ} (p : LaurentPoly n₁) (x : Fin n₁ → ℝ) (y : Fin n₂ → ℝ) :
    evalLaurent (liftLeftLaurent p) (Fin.append x y) = evalLaurent p x := by
  unfold evalLaurent liftLeftLaurent; dsimp only
  rw [Finset.sum_image (fun _ _ _ _ h => liftLeftZ_injective h)]
  refine Finset.sum_congr rfl (fun α _ => ?_)
  have hc : (fun i => liftLeftZ (n₂ := n₂) α (Fin.castAdd n₂ i)) = α := by
    funext i; simp [liftLeftZ]
  rw [hc, evalLaurentMono_liftLeftZ]

lemma evalLaurent_liftRight {n₁ n₂ : ℕ} (p : LaurentPoly n₂) (x : Fin n₁ → ℝ) (y : Fin n₂ → ℝ) :
    evalLaurent (liftRightLaurent p) (Fin.append x y) = evalLaurent p y := by
  unfold evalLaurent liftRightLaurent; dsimp only
  rw [Finset.sum_image (fun _ _ _ _ h => liftRightZ_injective h)]
  refine Finset.sum_congr rfl (fun β _ => ?_)
  have hc : (fun i => liftRightZ (n₁ := n₁) β (Fin.natAdd n₁ i)) = β := by
    funext i; simp [liftRightZ]
  rw [hc, evalLaurentMono_liftRightZ]

lemma logDerivLaurent_liftLeft_left {n₁ n₂ : ℕ} (p : LaurentPoly n₁) (j : Fin n₁)
    (x : Fin n₁ → ℝ) (y : Fin n₂ → ℝ) :
    logDerivLaurent (liftLeftLaurent p) (Fin.castAdd n₂ j) (Fin.append x y) =
      logDerivLaurent p j x := by
  unfold logDerivLaurent liftLeftLaurent; dsimp only
  rw [Finset.sum_image (fun _ _ _ _ h => liftLeftZ_injective h)]
  refine Finset.sum_congr rfl (fun α _ => ?_)
  have hc : (fun i => liftLeftZ (n₂ := n₂) α (Fin.castAdd n₂ i)) = α := by
    funext i; simp [liftLeftZ]
  rw [evalLaurentMono_liftLeftZ, hc]
  simp only [liftLeftZ, Fin.append_left]

lemma logDerivLaurent_liftLeft_right {n₁ n₂ : ℕ} (p : LaurentPoly n₁) (j : Fin n₂)
    (x : Fin n₁ → ℝ) (y : Fin n₂ → ℝ) :
    logDerivLaurent (liftLeftLaurent p) (Fin.natAdd n₁ j) (Fin.append x y) = 0 := by
  unfold logDerivLaurent liftLeftLaurent; dsimp only
  rw [Finset.sum_image (fun _ _ _ _ h => liftLeftZ_injective h)]
  exact Finset.sum_eq_zero (fun α _ => by simp [liftLeftZ])

lemma logDerivLaurent_liftRight_left {n₁ n₂ : ℕ} (p : LaurentPoly n₂) (j : Fin n₁)
    (x : Fin n₁ → ℝ) (y : Fin n₂ → ℝ) :
    logDerivLaurent (liftRightLaurent p) (Fin.castAdd n₂ j) (Fin.append x y) = 0 := by
  unfold logDerivLaurent liftRightLaurent; dsimp only
  rw [Finset.sum_image (fun _ _ _ _ h => liftRightZ_injective h)]
  exact Finset.sum_eq_zero (fun β _ => by simp [liftRightZ])

lemma logDerivLaurent_liftRight_right {n₁ n₂ : ℕ} (p : LaurentPoly n₂) (j : Fin n₂)
    (x : Fin n₁ → ℝ) (y : Fin n₂ → ℝ) :
    logDerivLaurent (liftRightLaurent p) (Fin.natAdd n₁ j) (Fin.append x y) =
      logDerivLaurent p j y := by
  unfold logDerivLaurent liftRightLaurent; dsimp only
  rw [Finset.sum_image (fun _ _ _ _ h => liftRightZ_injective h)]
  refine Finset.sum_congr rfl (fun β _ => ?_)
  have hc : (fun i => liftRightZ (n₁ := n₁) β (Fin.natAdd n₁ i)) = β := by
    funext i; simp [liftRightZ]
  rw [evalLaurentMono_liftRightZ, hc]
  simp only [liftRightZ, Fin.append_right]

/-- Disjoint product of two Laurent systems sharing `0`: dimensions add, codimensions add,
    and positive nondegenerate root counts multiply. -/
theorem HasLaurentSystem.mul {n₁ n₂ k₁ k₂ R₁ R₂ : ℕ}
    (h₁ : HasLaurentSystem n₁ k₁ R₁) (h₂ : HasLaurentSystem n₂ k₂ R₂) :
    HasLaurentSystem (n₁ + n₂) (k₁ + k₂) (R₁ * R₂) := by
  obtain ⟨lsys₁, S₁, hsub₁, h0₁, hcard₁, r₁, hinj₁, hok₁⟩ := h₁
  obtain ⟨lsys₂, S₂, hsub₂, h0₂, hcard₂, r₂, hinj₂, hok₂⟩ := h₂
  let lsys : LaurentSystem (n₁ + n₂) :=
    Fin.append (fun i => liftLeftLaurent (lsys₁ i)) (fun j => liftRightLaurent (lsys₂ j))
  let S : Finset (Fin (n₁ + n₂) → ℤ) :=
    S₁.image (@liftLeftZ n₁ n₂) ∪ S₂.image (@liftRightZ n₁ n₂)
  have hsub : ∀ i, (lsys i).support ⊆ S := by
    intro k γ hγ
    revert hγ
    refine Fin.addCases (fun a hγ => ?_) (fun b hγ => ?_) k
    · simp only [lsys, Fin.append_left, liftLeftLaurent, Finset.mem_image] at hγ
      obtain ⟨α, hα, rfl⟩ := hγ
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨α, hsub₁ a hα, rfl⟩)
    · simp only [lsys, Fin.append_right, liftRightLaurent, Finset.mem_image] at hγ
      obtain ⟨β, hβ, rfl⟩ := hγ
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨β, hsub₂ b hβ, rfl⟩)
  have h0S : (0 : Fin (n₁ + n₂) → ℤ) ∈ S :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, h0₁, liftLeftZ_zero⟩)
  have h0_inter : (0 : Fin (n₁ + n₂) → ℤ) ∈
      S₁.image (@liftLeftZ n₁ n₂) ∩ S₂.image (@liftRightZ n₁ n₂) := by
    rw [Finset.mem_inter]
    exact ⟨Finset.mem_image.mpr ⟨0, h0₁, liftLeftZ_zero⟩,
           Finset.mem_image.mpr ⟨0, h0₂, liftRightZ_zero⟩⟩
  have hcard : S.card ≤ (n₁ + n₂) + (k₁ + k₂) + 1 := by
    have hunion := Finset.card_union_add_card_inter
      (S₁.image (@liftLeftZ n₁ n₂)) (S₂.image (@liftRightZ n₁ n₂))
    have hinter : 1 ≤ (S₁.image (@liftLeftZ n₁ n₂) ∩ S₂.image (@liftRightZ n₁ n₂)).card :=
      Finset.card_pos.mpr ⟨0, h0_inter⟩
    have hc1 : (S₁.image (@liftLeftZ n₁ n₂)).card ≤ S₁.card := Finset.card_image_le
    have hc2 : (S₂.image (@liftRightZ n₁ n₂)).card ≤ S₂.card := Finset.card_image_le
    dsimp only [S]; omega
  let e : Fin (R₁ * R₂) ≃ Fin R₁ × Fin R₂ := finProdFinEquiv.symm
  refine ⟨lsys, S, hsub, h0S, hcard, fun idx => Fin.append (r₁ (e idx).1) (r₂ (e idx).2), ?_, ?_⟩
  · intro i j hij
    apply e.injective
    apply Prod.ext
    · apply hinj₁; funext a
      have ha := congrFun hij (Fin.castAdd n₂ a)
      simpa only [Fin.append_left] using ha
    · apply hinj₂; funext b
      have hb := congrFun hij (Fin.natAdd n₁ b)
      simpa only [Fin.append_right] using hb
  · intro idx
    set x := r₁ (e idx).1
    set y := r₂ (e idx).2
    have hx := hok₁ (e idx).1
    have hy := hok₂ (e idx).2
    refine ⟨?_, ?_, ?_⟩
    · intro k; refine Fin.addCases (fun a => ?_) (fun b => ?_) k
      · simpa only [Fin.append_left] using hx.1 a
      · simpa only [Fin.append_right] using hy.1 b
    · intro k; refine Fin.addCases (fun a => ?_) (fun b => ?_) k
      · simpa only [lsys, Fin.append_left, evalLaurent_liftLeft] using hx.2.1 a
      · simpa only [lsys, Fin.append_right, evalLaurent_liftRight] using hy.2.1 b
    · intro v hv
      let v₁ : Fin n₁ → ℝ := fun a => v (Fin.castAdd n₂ a)
      let v₂ : Fin n₂ → ℝ := fun b => v (Fin.natAdd n₁ b)
      have hv₁ : v₁ = 0 := hx.2.2 v₁ (fun a => by
        have ha := hv (Fin.castAdd n₂ a)
        rw [Fin.sum_univ_add] at ha
        have hr : ∑ b : Fin n₂, logDerivLaurent (lsys (Fin.castAdd n₂ a)) (Fin.natAdd n₁ b)
            (Fin.append x y) * v (Fin.natAdd n₁ b) = 0 :=
          Finset.sum_eq_zero (fun b _ => by
            simp only [lsys, Fin.append_left, logDerivLaurent_liftLeft_right, zero_mul])
        rw [hr, add_zero] at ha
        simpa only [lsys, Fin.append_left, logDerivLaurent_liftLeft_left, v₁] using ha)
      have hv₂ : v₂ = 0 := hy.2.2 v₂ (fun b => by
        have hb := hv (Fin.natAdd n₁ b)
        rw [Fin.sum_univ_add] at hb
        have hl : ∑ a : Fin n₁, logDerivLaurent (lsys (Fin.natAdd n₁ b)) (Fin.castAdd n₂ a)
            (Fin.append x y) * v (Fin.castAdd n₂ a) = 0 :=
          Finset.sum_eq_zero (fun a _ => by
            simp only [lsys, Fin.append_right, logDerivLaurent_liftRight_left, zero_mul])
        rw [hl, zero_add] at hb
        simpa only [lsys, Fin.append_right, logDerivLaurent_liftRight_right, v₂] using hb)
      funext k; refine Fin.addCases (fun a => ?_) (fun b => ?_) k
      · exact congrFun hv₁ a
      · exact congrFun hv₂ b

theorem HasLaurentSystem.pow {n k R : ℕ} (h : HasLaurentSystem n k R) :
    ∀ r : ℕ, 1 ≤ r → HasLaurentSystem (r * n) (r * k) (R ^ r) := by
  intro r hr
  induction r with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simpa using h
    · have h1 : 1 ≤ m := by omega
      have hprod := (ih h1).mul h
      have hn : m * n + n = (m + 1) * n := by ring
      have hk : m * k + k = (m + 1) * k := by ring
      have hR : R ^ m * R = R ^ (m + 1) := by ring
      rw [← hn, ← hk, ← hR]
      exact hprod

/-! ## Section 4: Switchable Laurent Systems & Elementary 1D Base -/

/-- Delete a distinguished monomial `w` from a Laurent polynomial. -/
def eraseMonoPoly {n : ℕ} (w : Fin n → ℤ) (p : LaurentPoly n) : LaurentPoly n where
  support := p.support.erase w
  coeff := p.coeff

/-- Delete a distinguished monomial `w` from every equation of a Laurent system. -/
def eraseMonoSystem {n : ℕ} (w : Fin n → ℤ) (lsys : LaurentSystem n) : LaurentSystem n :=
  fun i => eraseMonoPoly w (lsys i)

/-- A switchable Laurent system in `n` variables of codimension `k` with `R_on` positive
    nondegenerate roots in its ON state and `R_off` positive nondegenerate roots in its OFF state
    (obtained by deleting the non-constant distinguished monomial `w_star`). -/
def SwitchableSystem (n k R_on R_off : ℕ) : Prop :=
  ∃ (lsys : LaurentSystem n) (S : Finset (Fin n → ℤ)) (w_star : Fin n → ℤ),
    (∀ i : Fin n, (lsys i).support ⊆ S) ∧
    (0 : Fin n → ℤ) ∈ S ∧
    w_star ∈ S ∧
    w_star ≠ 0 ∧
    S.card ≤ n + k + 1 ∧
    (∃ roots_on : Fin R_on → (Fin n → ℝ),
      Function.Injective roots_on ∧ ∀ r, IsNondegenPosLaurentRoot lsys (roots_on r)) ∧
    (∃ roots_off : Fin R_off → (Fin n → ℝ),
      Function.Injective roots_off ∧
      ∀ r, IsNondegenPosLaurentRoot (eraseMonoSystem w_star lsys) (roots_off r))

theorem SwitchableSystem.toHasLaurentSystem {n k R_on R_off : ℕ}
    (h : SwitchableSystem n k R_on R_off) : HasLaurentSystem n k R_on := by
  obtain ⟨lsys, S, _, hsub, h0, _, _, hcard, h_on, _⟩ := h
  exact ⟨lsys, S, hsub, h0, hcard, h_on⟩

theorem SwitchableSystem.toSparseSystem {n k R_on R_off : ℕ}
    (h : SwitchableSystem n k R_on R_off) : AttainsFewnomialBound n k R_on :=
  h.toHasLaurentSystem.toSparseSystem

theorem SwitchableSystem.mono_k {n k₁ k₂ R_on R_off : ℕ}
    (h : SwitchableSystem n k₁ R_on R_off) (hk : k₁ ≤ k₂) :
    SwitchableSystem n k₂ R_on R_off := by
  obtain ⟨lsys, S, w, hsub, h0, hw, hw0, hcard, hon, hoff⟩ := h
  exact ⟨lsys, S, w, hsub, h0, hw, hw0, by omega, hon, hoff⟩

/-- Elementary 1D switchable trinomial: `x^2 - 3 x + 2 = 0` has ON roots `{1, 2}` (`R_on = 2`),
    and deleting `x^2` leaves `-3 x + 2 = 0` with OFF root `{2/3}` (`R_off = 1`). -/
theorem switchable_1_1 : SwitchableSystem 1 1 2 1 := by
  let e0 : Fin 1 → ℤ := 0
  let e1 : Fin 1 → ℤ := fun _ => 1
  let e2 : Fin 1 → ℤ := fun _ => 2
  have h01 : e0 ≠ e1 := fun h => by have := congrFun h 0; norm_num [e0, e1] at this
  have h02 : e0 ≠ e2 := fun h => by have := congrFun h 0; norm_num [e0, e2] at this
  have h12 : e1 ≠ e2 := fun h => by have := congrFun h 0; norm_num [e1, e2] at this
  let p : LaurentPoly 1 :=
    { support := {e0, e1, e2}
      coeff := fun α => if α = e0 then 2 else if α = e1 then -3 else 1 }
  have hS_card : ({e0, e1, e2} : Finset (Fin 1 → ℤ)).card ≤ 1 + 1 + 1 := by
    have h1 := Finset.card_insert_le e0 ({e1, e2} : Finset _)
    have h2 := Finset.card_insert_le e1 ({e2} : Finset _)
    simp only [Finset.card_singleton] at h2
    omega
  refine ⟨fun _ => p, {e0, e1, e2}, e2, fun _ => Finset.Subset.rfl,
    by simp [e0], by simp [e2], h02.symm, hS_card, ?_, ?_⟩
  · -- ON: roots x = 1 and x = 2
    refine ⟨fun r _ => if r = 0 then 1 else 2, ?_, ?_⟩
    · intro a b hab
      have h0 := congrFun hab 0
      fin_cases a <;> fin_cases b <;> simp at h0 ⊢
    · intro r
      fin_cases r
      · refine ⟨fun _ => by norm_num, fun _ => ?_, fun v hv => ?_⟩
        · unfold evalLaurent evalLaurentMono p
          simp only [Finset.sum_insert (show e0 ∉ ({e1, e2} : Finset _) by simp [h01, h02]),
            Finset.sum_pair h12, Fin.prod_univ_one, ↓reduceIte, h01.symm, h02.symm, h12.symm]
          simp [e0, e1, e2]; norm_num
        · have hv0 := hv 0
          simp only [Fin.sum_univ_one, logDerivLaurent, evalLaurentMono, p,
            Finset.sum_insert (show e0 ∉ ({e1, e2} : Finset _) by simp [h01, h02]),
            Finset.sum_pair h12, Fin.prod_univ_one, ↓reduceIte, h01.symm, h02.symm, h12.symm] at hv0
          simp [e0, e1, e2] at hv0
          funext j; fin_cases j
          rcases hv0 with h | h
          · norm_num at h
          · exact h
      · refine ⟨fun _ => by norm_num, fun _ => ?_, fun v hv => ?_⟩
        · unfold evalLaurent evalLaurentMono p
          simp only [Finset.sum_insert (show e0 ∉ ({e1, e2} : Finset _) by simp [h01, h02]),
            Finset.sum_pair h12, Fin.prod_univ_one, ↓reduceIte, h01.symm, h02.symm, h12.symm]
          simp [e0, e1, e2]; norm_num
        · have hv0 := hv 0
          simp only [Fin.sum_univ_one, logDerivLaurent, evalLaurentMono, p,
            Finset.sum_insert (show e0 ∉ ({e1, e2} : Finset _) by simp [h01, h02]),
            Finset.sum_pair h12, Fin.prod_univ_one, ↓reduceIte, h01.symm, h02.symm, h12.symm] at hv0
          simp [e0, e1, e2] at hv0
          funext j; fin_cases j
          rcases hv0 with h | h
          · norm_num at h
          · exact h
  · -- OFF: erase e2 leaves -3 x + 2 = 0 with unique root x = 2 / 3
    have herase : ({e0, e1, e2} : Finset (Fin 1 → ℤ)).erase e2 = {e0, e1} := by
      ext α; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hne, rfl | rfl | rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd rfl hne
      · rintro (rfl | rfl)
        · exact ⟨h02, Or.inl rfl⟩
        · exact ⟨h12, Or.inr (Or.inl rfl)⟩
    refine ⟨fun _ _ => (2 : ℝ) / 3, fun a b _ => Subsingleton.elim a b, fun _ => ?_⟩
    refine ⟨fun _ => by norm_num, fun _ => ?_, fun v hv => ?_⟩
    · unfold eraseMonoSystem eraseMonoPoly evalLaurent evalLaurentMono p
      dsimp only
      rw [herase, Finset.sum_pair h01]
      simp only [Fin.prod_univ_one, ↓reduceIte, h01.symm]
      simp [e0, e1]; norm_num
    · have hv0 := hv 0
      simp only [Fin.sum_univ_one, eraseMonoSystem, eraseMonoPoly, logDerivLaurent,
        evalLaurentMono, p, herase, Finset.sum_pair h01, Fin.prod_univ_one, ↓reduceIte, h01.symm] at hv0
      simp [e0, e1] at hv0
      funext j; fin_cases j; exact hv0

end MonomialSwitching
