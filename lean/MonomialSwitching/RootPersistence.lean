import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.MetricSpace.Contracting
import MonomialSwitching.PrimalSystem

open scoped BigOperators NNReal

namespace MonomialSwitching

/-! # General `Fin m → ℝ` Banach-Contraction Root Persistence & Log-Laurent Derivatives

This module provides:
1. Entrywise `L¹` matrix norm `matL1` and `mulVecCLM` for arbitrary dimension `m : ℕ`.
2. Quantitative Banach-contraction root persistence (`exists_root_of_banach`) on `Fin m → ℝ`:
   if `G` is `C¹` on `closedBall x₀ δ`, `J₀` is invertible with `A = J₀⁻¹`,
   `matL1 (1 - A * JG x) ≤ 1/2` on `closedBall x₀ δ`, and `matL1 A * ‖G x₀‖ ≤ δ/2`,
   then `G` has a nondegenerate root `x ∈ closedBall x₀ δ`.
3. Filter-based `C¹` persistence for a single root (`exists_root_near_of_c1_limit`) and for
   a finite family of `R` distinct roots (`exists_roots_near_of_c1_limit`).
4. Exact Fréchet derivatives of `LaurentPoly` and `LaurentSystem` in log-coordinates
   `u ↦ (fun j => Real.exp (u j))`.
-/

/-! ## Section 1: Matrix Norm Bounds & Continuous Linear Maps -/

/-- Entrywise `L¹` norm of a real `m × m` matrix: upper-bounds the `ℓ∞ → ℓ∞` operator norm. -/
def matL1 {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, |A i j|

lemma matL1_nonneg {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) : 0 ≤ matL1 A :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))

lemma matL1_add_le {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) :
    matL1 (A + B) ≤ matL1 A + matL1 B := by
  unfold matL1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun j _ => abs_add_le (A i j) (B i j))

lemma matL1_sub_le {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) :
    matL1 (A - B) ≤ matL1 A + matL1 B := by
  unfold matL1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun j _ => abs_sub (A i j) (B i j))

lemma matL1_mul_le {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) :
    matL1 (A * B) ≤ matL1 A * matL1 B := by
  unfold matL1
  calc ∑ i : Fin m, ∑ j : Fin m, |(A * B) i j|
      ≤ ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, |A i k| * |B k j| := by
        refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
        rw [Matrix.mul_apply]
        calc |∑ k : Fin m, A i k * B k j|
            ≤ ∑ k : Fin m, |A i k * B k j| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ k : Fin m, |A i k| * |B k j| :=
            Finset.sum_congr rfl (fun k _ => abs_mul _ _)
    _ = ∑ i : Fin m, ∑ k : Fin m, |A i k| * ∑ j : Fin m, |B k j| := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [Finset.mul_sum]
    _ ≤ ∑ i : Fin m, ∑ k : Fin m, |A i k| * (∑ r : Fin m, ∑ j : Fin m, |B r j|) := by
        refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun k _ => ?_))
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        exact Finset.single_le_sum (f := fun r => ∑ j : Fin m, |B r j|)
          (fun r _ => Finset.sum_nonneg (fun j _ => abs_nonneg _)) (Finset.mem_univ k)
    _ = (∑ i : Fin m, ∑ k : Fin m, |A i k|) * (∑ r : Fin m, ∑ j : Fin m, |B r j|) := by
        simp_rw [← Finset.sum_mul]

lemma matL1_le_of_entry_le {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) {c : ℝ}
    (hc : ∀ i j, |A i j| ≤ c) :
    matL1 A ≤ (m : ℝ) * (m : ℝ) * c := by
  unfold matL1
  calc ∑ i : Fin m, ∑ j : Fin m, |A i j|
      ≤ ∑ _i : Fin m, ∑ _j : Fin m, c :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hc i j))
    _ = (m : ℝ) * (m : ℝ) * c := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- Coordinate projection as a continuous linear map `(Fin m → ℝ) →L[ℝ] ℝ`. -/
noncomputable def projCoord {m : ℕ} (j : Fin m) : (Fin m → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j

@[simp] lemma projCoord_apply {m : ℕ} (j : Fin m) (v : Fin m → ℝ) :
    projCoord j v = v j := rfl

/-- `mulVec` as a continuous linear map on `Fin m → ℝ`. -/
noncomputable def mulVecCLM {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) :=
  ContinuousLinearMap.pi (fun i => ∑ j : Fin m, (A i j) • projCoord j)

@[simp] lemma mulVecCLM_apply {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ) :
    mulVecCLM A v = A.mulVec v := by
  funext i
  simp [mulVecCLM, Matrix.mulVec, dotProduct, projCoord_apply]

lemma norm_mulVec_le {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ) :
    ‖A.mulVec v‖ ≤ matL1 A * ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (matL1_nonneg A) (norm_nonneg v))]
  intro i
  rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
  calc |∑ j : Fin m, A i j * v j|
      ≤ ∑ j : Fin m, |A i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin m, |A i j| * |v j| := Finset.sum_congr rfl (fun j _ => abs_mul _ _)
    _ ≤ ∑ j : Fin m, |A i j| * ‖v‖ := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (abs_nonneg _)
    _ = (∑ j : Fin m, |A i j|) * ‖v‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑ r : Fin m, ∑ j : Fin m, |A r j|) * ‖v‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg v)
        exact Finset.single_le_sum (f := fun r => ∑ j : Fin m, |A r j|)
          (fun r _ => Finset.sum_nonneg (fun j _ => abs_nonneg _)) (Finset.mem_univ i)

lemma opNorm_mulVecCLM_le {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    ‖mulVecCLM A‖ ≤ matL1 A :=
  ContinuousLinearMap.opNorm_le_bound _ (matL1_nonneg A) (fun v => by
    rw [mulVecCLM_apply]; exact norm_mulVec_le A v)

lemma mulVecCLM_one {m : ℕ} :
    mulVecCLM (1 : Matrix (Fin m) (Fin m) ℝ) = ContinuousLinearMap.id ℝ (Fin m → ℝ) := by
  ext v i; simp [mulVecCLM_apply]

lemma mulVecCLM_mul {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) :
    mulVecCLM (A * B) = (mulVecCLM A).comp (mulVecCLM B) := by
  ext v i; simp [mulVecCLM_apply, Matrix.mulVec_mulVec]

lemma mulVecCLM_sub {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) :
    mulVecCLM (A - B) = mulVecCLM A - mulVecCLM B := by
  ext v i; simp [mulVecCLM_apply, Matrix.sub_mulVec]

/-! ## Section 2: Quantitative Banach-Contraction Root Persistence -/

/-- Quantitative Newton-Banach root existence and nondegeneracy in `Fin m → ℝ`. -/
theorem exists_root_of_banach {m : ℕ}
    (G : (Fin m → ℝ) → (Fin m → ℝ))
    (JG : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (x₀ : Fin m → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (J₀ : Matrix (Fin m) (Fin m) ℝ) (hJ₀ : ∀ v, J₀.mulVec v = 0 → v = 0)
    (hderiv : ∀ x ∈ Metric.closedBall x₀ δ, HasFDerivAt G (mulVecCLM (JG x)) x)
    (hJclose : ∀ x ∈ Metric.closedBall x₀ δ, matL1 (1 - J₀⁻¹ * JG x) ≤ 1 / 2)
    (hG0 : matL1 J₀⁻¹ * ‖G x₀‖ ≤ δ / 2) :
    ∃ x ∈ Metric.closedBall x₀ δ, G x = 0 ∧ (∀ v, (JG x).mulVec v = 0 → v = 0) := by
  have hdet : J₀.det ≠ 0 := det_ne_zero_of_mulVec_eq_zero J₀ hJ₀
  have hdet_u : IsUnit J₀.det := isUnit_iff_ne_zero.mpr hdet
  have hJ₀_mul_inv : J₀ * J₀⁻¹ = 1 := Matrix.mul_nonsing_inv J₀ hdet_u
  set A : Matrix (Fin m) (Fin m) ℝ := J₀⁻¹
  let T : (Fin m → ℝ) → (Fin m → ℝ) := fun x => x - A.mulVec (G x)
  have hT_deriv : ∀ x ∈ Metric.closedBall x₀ δ,
      HasFDerivWithinAt T (mulVecCLM (1 - A * JG x)) (Metric.closedBall x₀ δ) x := by
    intro x hx
    have hid : HasFDerivAt (fun y : Fin m → ℝ => y) (ContinuousLinearMap.id ℝ (Fin m → ℝ)) x :=
      hasFDerivAt_id x
    have hAG : HasFDerivAt (fun y => A.mulVec (G y))
        ((mulVecCLM A).comp (mulVecCLM (JG x))) x := by
      have h := (mulVecCLM A).hasFDerivAt.comp x (hderiv x hx)
      simpa only [Function.comp_def, mulVecCLM_apply] using h
    have hsub : HasFDerivAt T (ContinuousLinearMap.id ℝ (Fin m → ℝ) - (mulVecCLM A).comp (mulVecCLM (JG x))) x :=
      hid.sub hAG
    rw [← mulVecCLM_one, ← mulVecCLM_mul, ← mulVecCLM_sub] at hsub
    exact hsub.hasFDerivWithinAt
  have hLip : LipschitzOnWith (1 / 2 : ℝ≥0) T (Metric.closedBall x₀ δ) := by
    refine Convex.lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
      (fun x hx => hT_deriv x hx) ?_ (convex_closedBall x₀ δ)
    intro x hx
    rw [← NNReal.coe_le_coe]
    push_cast
    exact (opNorm_mulVecCLM_le _).trans (hJclose x hx)
  have hself : Set.MapsTo T (Metric.closedBall x₀ δ) (Metric.closedBall x₀ δ) := by
    intro x hx
    rw [Metric.mem_closedBall] at hx ⊢
    have hdist1 : dist (T x) (T x₀) ≤ (1 / 2 : ℝ) * dist x x₀ := by
      have h := hLip.dist_le_mul x hx x₀ (Metric.mem_closedBall_self (le_of_lt hδ))
      simpa using h
    have hdist2 : dist (T x₀) x₀ ≤ δ / 2 := by
      rw [dist_eq_norm]
      have hrew : T x₀ - x₀ = -(A.mulVec (G x₀)) := by simp [T]
      rw [hrew, norm_neg]
      exact (norm_mulVec_le A (G x₀)).trans hG0
    calc dist (T x) x₀
        ≤ dist (T x) (T x₀) + dist (T x₀) x₀ := dist_triangle _ _ _
      _ ≤ (1 / 2) * dist x x₀ + δ / 2 := add_le_add hdist1 hdist2
      _ ≤ (1 / 2) * δ + δ / 2 := by linarith
      _ = δ := by ring
  let Tsub : Metric.closedBall x₀ δ → Metric.closedBall x₀ δ :=
    fun x => ⟨T x.1, hself x.2⟩
  have hcontr : ContractingWith (1 / 2 : ℝ≥0) Tsub := by
    refine ⟨by norm_num, ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro a b
    exact hLip.dist_le_mul a.1 a.2 b.1 b.2
  have : Nonempty (Metric.closedBall x₀ δ) := ⟨⟨x₀, Metric.mem_closedBall_self (le_of_lt hδ)⟩⟩
  have : CompleteSpace (Metric.closedBall x₀ δ) :=
    (Metric.isClosed_closedBall (x := x₀) (ε := δ)).completeSpace_coe
  obtain ⟨⟨x, hx_ball⟩, hx_fix, _, _⟩ :=
    ContractingWith.exists_fixedPoint hcontr ⟨x₀, Metric.mem_closedBall_self (le_of_lt hδ)⟩
      (by simp)
  have hTx : T x = x := congrArg Subtype.val hx_fix
  have hAGx : A.mulVec (G x) = 0 := by
    have : x - A.mulVec (G x) = x := hTx
    exact sub_eq_self.mp this
  have hGx : G x = 0 := by
    calc G x = (1 : Matrix (Fin m) (Fin m) ℝ).mulVec (G x) := (Matrix.one_mulVec _).symm
      _ = (J₀ * A).mulVec (G x) := by rw [hJ₀_mul_inv]
      _ = J₀.mulVec (A.mulVec (G x)) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = J₀.mulVec 0 := by rw [hAGx]
      _ = 0 := Matrix.mulVec_zero _
  refine ⟨x, hx_ball, hGx, ?_⟩
  intro v hv
  have h1 : (1 - A * JG x).mulVec v = v := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero, sub_zero]
  have hnorm : ‖v‖ ≤ (1 / 2 : ℝ) * ‖v‖ := by
    calc ‖v‖ = ‖(1 - A * JG x).mulVec v‖ := by rw [h1]
      _ ≤ matL1 (1 - A * JG x) * ‖v‖ := norm_mulVec_le _ _
      _ ≤ (1 / 2) * ‖v‖ := mul_le_mul_of_nonneg_right (hJclose x hx_ball) (norm_nonneg v)
  have hv0 : ‖v‖ = 0 := by linarith [norm_nonneg v]
  exact norm_eq_zero.mp hv0

/-! ## Section 3: Filter-Based `C¹` Persistence for Single Roots & Finite Families -/

/-- If `G_p → G_0` in `C¹` on a neighborhood of a simple root `x₀` of `G_0` along a filter `l`,
    then for any radius `r > 0`, eventually `G_p` has a simple root in `closedBall x₀ r`. -/
theorem exists_root_near_of_c1_limit {m : ℕ} {α : Type*} {l : Filter α}
    (G : α → (Fin m → ℝ) → (Fin m → ℝ))
    (JG : α → (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (G₀ : (Fin m → ℝ) → (Fin m → ℝ))
    (JG₀ : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (x₀ : Fin m → ℝ)
    (hroot₀ : G₀ x₀ = 0)
    (hinv₀ : ∀ v, (JG₀ x₀).mulVec v = 0 → v = 0)
    (hcont₀ : ∀ i j, ContinuousAt (fun x => JG₀ x i j) x₀)
    (δ₀ : ℝ) (hδ₀ : 0 < δ₀)
    (hderiv : ∀ᶠ p in l, ∀ x ∈ Metric.closedBall x₀ δ₀, HasFDerivAt (G p) (mulVecCLM (JG p x)) x)
    (hG_tendsto : Filter.Tendsto (fun p => G p x₀) l (nhds (G₀ x₀)))
    (hJG_unif : ∀ ε > 0, ∀ᶠ p in l, ∀ x ∈ Metric.closedBall x₀ δ₀, ∀ i j,
      |JG p x i j - JG₀ x i j| ≤ ε)
    (r : ℝ) (hr : 0 < r) :
    ∀ᶠ p in l, ∃ x ∈ Metric.closedBall x₀ r,
      G p x = 0 ∧ (∀ v, (JG p x).mulVec v = 0 → v = 0) := by
  set J₀ : Matrix (Fin m) (Fin m) ℝ := JG₀ x₀
  set A : Matrix (Fin m) (Fin m) ℝ := J₀⁻¹
  have hdet_u : IsUnit J₀.det := isUnit_iff_ne_zero.mpr (det_ne_zero_of_mulVec_eq_zero J₀ hinv₀)
  have hA_mul_J₀ : A * J₀ = 1 := Matrix.nonsing_inv_mul J₀ hdet_u
  set M_A : ℝ := matL1 A + 1
  have hM_A_pos : 0 < M_A := by linarith [matL1_nonneg A]
  -- Choose ε₁ > 0 so that M_A * (m² * ε₁) ≤ 1/4
  set denom : ℝ := M_A * ((m : ℝ) * (m : ℝ) + 1)
  have hdenom_pos : 0 < denom := by positivity
  set ε₁ : ℝ := 1 / (4 * denom)
  have hε₁_pos : 0 < ε₁ := by positivity
  -- Use continuity of JG₀ at x₀ to find δ₁ > 0
  have hcont_all : ∀ᶠ x in nhds x₀, ∀ i j : Fin m, |JG₀ x i j - JG₀ x₀ i j| ≤ ε₁ := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    have h := (Metric.tendsto_nhds.mp (hcont₀ i j)) ε₁ hε₁_pos
    exact h.mono (fun x hx => le_of_lt (by simpa [Real.dist_eq] using hx))
  rw [Metric.eventually_nhds_iff] at hcont_all
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hcont_all
  set δ : ℝ := min (min δ₀ r) (δ₁ / 2)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_δ₀ : δ ≤ δ₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_le_r : δ ≤ r := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_lt_δ₁ : δ < δ₁ := by
    have h1 : δ ≤ δ₁ / 2 := min_le_right _ _
    linarith
  have hG0_ev : ∀ᶠ p in l, matL1 A * ‖G p x₀‖ ≤ δ / 2 := by
    have hG_norm : Filter.Tendsto (fun p => ‖G p x₀‖) l (nhds 0) := by
      have h := hG_tendsto.norm
      simpa [hroot₀] using h
    have h := (Metric.tendsto_nhds.mp hG_norm) (δ / (2 * M_A)) (by positivity)
    exact h.mono (fun p hp => by
      simp only [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hp
      have hle : matL1 A ≤ M_A := by linarith
      calc matL1 A * ‖G p x₀‖ ≤ M_A * ‖G p x₀‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)
        _ ≤ M_A * (δ / (2 * M_A)) := mul_le_mul_of_nonneg_left (le_of_lt hp) (le_of_lt hM_A_pos)
        _ = δ / 2 := by field_simp)
  filter_upwards [hderiv, hJG_unif ε₁ hε₁_pos, hG0_ev] with p hp_deriv hp_JG hp_G0
  have hderiv_δ : ∀ x ∈ Metric.closedBall x₀ δ, HasFDerivAt (G p) (mulVecCLM (JG p x)) x :=
    fun x hx => hp_deriv x (Metric.closedBall_subset_closedBall hδ_le_δ₀ hx)
  have hJclose : ∀ x ∈ Metric.closedBall x₀ δ, matL1 (1 - A * JG p x) ≤ 1 / 2 := by
    intro x hx
    have hx_δ₀ : x ∈ Metric.closedBall x₀ δ₀ := Metric.closedBall_subset_closedBall hδ_le_δ₀ hx
    have hx_δ₁ : dist x x₀ < δ₁ := lt_of_le_of_lt (Metric.mem_closedBall.mp hx) hδ_lt_δ₁
    have h1 : 1 - A * JG p x = A * (JG₀ x₀ - JG₀ x) + A * (JG₀ x - JG p x) := by
      rw [← hA_mul_J₀]
      simp [J₀, mul_sub, sub_add_sub_cancel]
    have hb1 : matL1 (JG₀ x₀ - JG₀ x) ≤ (m : ℝ) * (m : ℝ) * ε₁ := by
      refine matL1_le_of_entry_le _ (fun i j => ?_)
      rw [Matrix.sub_apply, abs_sub_comm]
      exact hδ₁ hx_δ₁ i j
    have hb2 : matL1 (JG₀ x - JG p x) ≤ (m : ℝ) * (m : ℝ) * ε₁ := by
      refine matL1_le_of_entry_le _ (fun i j => ?_)
      rw [Matrix.sub_apply, abs_sub_comm]
      exact hp_JG x hx_δ₀ i j
    have hprod_le : matL1 A * ((m : ℝ) * (m : ℝ) * ε₁) ≤ 1 / 4 := by
      have hle1 : matL1 A ≤ M_A := by linarith
      have hle2 : (m : ℝ) * (m : ℝ) ≤ (m : ℝ) * (m : ℝ) + 1 := by linarith
      calc matL1 A * ((m : ℝ) * (m : ℝ) * ε₁)
          ≤ M_A * (((m : ℝ) * (m : ℝ) + 1) * ε₁) := by
            refine mul_le_mul hle1 ?_ (by positivity) (le_of_lt hM_A_pos)
            exact mul_le_mul_of_nonneg_right hle2 (le_of_lt hε₁_pos)
        _ = denom * (1 / (4 * denom)) := by ring
        _ = 1 / 4 := by field_simp
    calc matL1 (1 - A * JG p x)
        = matL1 (A * (JG₀ x₀ - JG₀ x) + A * (JG₀ x - JG p x)) := by rw [h1]
      _ ≤ matL1 (A * (JG₀ x₀ - JG₀ x)) + matL1 (A * (JG₀ x - JG p x)) := matL1_add_le _ _
      _ ≤ matL1 A * matL1 (JG₀ x₀ - JG₀ x) + matL1 A * matL1 (JG₀ x - JG p x) :=
          add_le_add (matL1_mul_le _ _) (matL1_mul_le _ _)
      _ ≤ matL1 A * ((m : ℝ) * (m : ℝ) * ε₁) + matL1 A * ((m : ℝ) * (m : ℝ) * ε₁) :=
          add_le_add (mul_le_mul_of_nonneg_left hb1 (matL1_nonneg A))
                     (mul_le_mul_of_nonneg_left hb2 (matL1_nonneg A))
      _ ≤ 1 / 4 + 1 / 4 := add_le_add hprod_le hprod_le
      _ = 1 / 2 := by norm_num
  obtain ⟨x, hx_ball, hGx, hJinv⟩ :=
    exists_root_of_banach (G p) (JG p) x₀ δ hδ_pos J₀ hinv₀ hderiv_δ hJclose hp_G0
  exact ⟨x, Metric.closedBall_subset_closedBall hδ_le_r hx_ball, hGx, hJinv⟩

/-- Finite-family version: `R` distinct simple roots of `G₀` persist simultaneously into
    `R` distinct simple roots of `G p`, each within `closedBall (roots₀ i) r`. -/
theorem exists_roots_near_of_c1_limit {m R : ℕ} {α : Type*} {l : Filter α}
    (G : α → (Fin m → ℝ) → (Fin m → ℝ))
    (JG : α → (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (G₀ : (Fin m → ℝ) → (Fin m → ℝ))
    (JG₀ : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (roots₀ : Fin R → (Fin m → ℝ))
    (hinj₀ : Function.Injective roots₀)
    (hroot₀ : ∀ q, G₀ (roots₀ q) = 0)
    (hinv₀ : ∀ q, ∀ v, (JG₀ (roots₀ q)).mulVec v = 0 → v = 0)
    (hcont₀ : ∀ q, ∀ i j, ContinuousAt (fun x => JG₀ x i j) (roots₀ q))
    (δ₀ : ℝ) (hδ₀ : 0 < δ₀)
    (hderiv : ∀ q, ∀ᶠ p in l, ∀ x ∈ Metric.closedBall (roots₀ q) δ₀,
      HasFDerivAt (G p) (mulVecCLM (JG p x)) x)
    (hG_tendsto : ∀ q, Filter.Tendsto (fun p => G p (roots₀ q)) l (nhds (G₀ (roots₀ q))))
    (hJG_unif : ∀ q, ∀ ε > 0, ∀ᶠ p in l, ∀ x ∈ Metric.closedBall (roots₀ q) δ₀, ∀ i j,
      |JG p x i j - JG₀ x i j| ≤ ε)
    (r : ℝ) (hr : 0 < r) :
    ∀ᶠ p in l, ∃ roots : Fin R → (Fin m → ℝ),
      Function.Injective roots ∧
      (∀ q, roots q ∈ Metric.closedBall (roots₀ q) r) ∧
      (∀ q, G p (roots q) = 0 ∧ (∀ v, (JG p (roots q)).mulVec v = 0 → v = 0)) := by
  -- Pick a pairwise separation radius r_sep ≤ r
  have hsep : ∃ r_sep > 0, r_sep ≤ r ∧
      ∀ q₁ q₂ : Fin R, q₁ ≠ q₂ → 2 * r_sep < dist (roots₀ q₁) (roots₀ q₂) := by
    let pairs : Finset (Fin R × Fin R) :=
      Finset.univ.filter (fun ab => ab.1 ≠ ab.2)
    by_cases hne : pairs.Nonempty
    · let dmin := pairs.inf' hne (fun ab => dist (roots₀ ab.1) (roots₀ ab.2))
      have hdmin_pos : 0 < dmin := by
        rw [Finset.lt_inf'_iff]
        intro ab hab
        have hne_ab : ab.1 ≠ ab.2 := (Finset.mem_filter.mp hab).2
        exact dist_pos.mpr (fun h => hne_ab (hinj₀ h))
      refine ⟨min r (dmin / 3), by positivity, min_le_left _ _, ?_⟩
      intro q₁ q₂ hq
      have hmem : (q₁, q₂) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩
      have hle : dmin ≤ dist (roots₀ q₁) (roots₀ q₂) := Finset.inf'_le _ hmem
      have hrle : min r (dmin / 3) ≤ dmin / 3 := min_le_right _ _
      linarith
    · refine ⟨r, hr, le_rfl, ?_⟩
      intro q₁ q₂ hq
      exfalso
      exact hne ⟨(q₁, q₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩⟩
  obtain ⟨r_sep, hr_sep_pos, hr_sep_le, hdist_sep⟩ := hsep
  have hall : ∀ᶠ p in l, ∀ q : Fin R, ∃ x ∈ Metric.closedBall (roots₀ q) r_sep,
      G p x = 0 ∧ (∀ v, (JG p x).mulVec v = 0 → v = 0) := by
    rw [Filter.eventually_all]
    intro q
    exact exists_root_near_of_c1_limit G JG G₀ JG₀ (roots₀ q) (hroot₀ q) (hinv₀ q)
      (hcont₀ q) δ₀ hδ₀ (hderiv q) (hG_tendsto q) (hJG_unif q) r_sep hr_sep_pos
  exact hall.mono (fun p hp => by
    choose roots hball hok using hp
    refine ⟨roots, ?_, fun q => Metric.closedBall_subset_closedBall hr_sep_le (hball q), hok⟩
    intro q₁ q₂ heq
    by_contra hne
    have h1 : dist (roots q₁) (roots₀ q₁) ≤ r_sep := Metric.mem_closedBall.mp (hball q₁)
    have h2 : dist (roots q₂) (roots₀ q₂) ≤ r_sep := Metric.mem_closedBall.mp (hball q₂)
    have h3 : dist (roots₀ q₁) (roots₀ q₂) ≤ 2 * r_sep := by
      calc dist (roots₀ q₁) (roots₀ q₂)
          ≤ dist (roots₀ q₁) (roots q₁) + dist (roots q₁) (roots₀ q₂) := dist_triangle _ _ _
        _ = dist (roots q₁) (roots₀ q₁) + dist (roots q₂) (roots₀ q₂) := by
            rw [dist_comm (roots₀ q₁), heq]
        _ ≤ r_sep + r_sep := add_le_add h1 h2
        _ = 2 * r_sep := by ring
    linarith [hdist_sep q₁ q₂ hne])

/-! ## Section 4: Log-Coordinate Evaluation & Exact Fréchet Derivatives for Laurent Systems -/

noncomputable def expVec {m : ℕ} (u : Fin m → ℝ) : Fin m → ℝ :=
  fun j => Real.exp (u j)

lemma expVec_pos {m : ℕ} (u : Fin m → ℝ) (j : Fin m) : 0 < expVec u j :=
  Real.exp_pos (u j)

lemma expVec_injective {m : ℕ} : Function.Injective (@expVec m) := by
  intro u v h
  funext j
  exact Real.exp_injective (congrFun h j)

lemma exp_zpow_eq (x : ℝ) (z : ℤ) : (Real.exp x) ^ z = Real.exp ((z : ℝ) * x) := by
  cases z with
  | ofNat k =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast, Real.exp_nat_mul]
  | negSucc k =>
    simp only [zpow_negSucc, Int.cast_negSucc]
    rw [← Real.exp_nat_mul, ← Real.exp_neg]
    congr 1; push_cast; ring

lemma evalLaurentMono_expVec {m : ℕ} (α : Fin m → ℤ) (u : Fin m → ℝ) :
    evalLaurentMono α (expVec u) = Real.exp (∑ j : Fin m, (α j : ℝ) * u j) := by
  unfold evalLaurentMono expVec
  rw [Real.exp_sum]
  refine Finset.prod_congr rfl (fun j _ => exp_zpow_eq (u j) (α j))

/-- Fréchet derivative of a Laurent monomial in log-coordinates `u ↦ evalLaurentMono α (expVec u)`. -/
lemma hasFDerivAt_evalLaurentMono_expVec {m : ℕ} (α : Fin m → ℤ) (u : Fin m → ℝ) :
    HasFDerivAt (fun w : Fin m → ℝ => evalLaurentMono α (expVec w))
      (∑ j : Fin m, ((α j : ℝ) * evalLaurentMono α (expVec u)) • projCoord j) u := by
  have hfun : (fun w : Fin m → ℝ => evalLaurentMono α (expVec w)) =
      fun w => Real.exp (∑ j : Fin m, (α j : ℝ) * w j) := by
    funext w; exact evalLaurentMono_expVec α w
  rw [hfun]
  have hlin : HasFDerivAt (fun w : Fin m → ℝ => ∑ j : Fin m, (α j : ℝ) * w j)
      (∑ j : Fin m, (α j : ℝ) • projCoord j) u := by
    refine HasFDerivAt.fun_sum (fun j _ => ?_)
    exact (projCoord j).hasFDerivAt.const_mul (α j : ℝ)
  have hexp := hlin.exp
  convert hexp using 1
  ext v
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply,
    projCoord_apply, smul_eq_mul, evalLaurentMono_expVec, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => by ring)

/-- Fréchet derivative of a Laurent polynomial in log-coordinates. -/
lemma hasFDerivAt_evalLaurent_expVec {m : ℕ} (p : LaurentPoly m) (u : Fin m → ℝ) :
    HasFDerivAt (fun w : Fin m → ℝ => evalLaurent p (expVec w))
      (∑ j : Fin m, (logDerivLaurent p j (expVec u)) • projCoord j) u := by
  unfold evalLaurent
  have hsum : HasFDerivAt (fun w : Fin m → ℝ => ∑ α ∈ p.support, p.coeff α * evalLaurentMono α (expVec w))
      (∑ α ∈ p.support, p.coeff α •
        (∑ j : Fin m, ((α j : ℝ) * evalLaurentMono α (expVec u)) • projCoord j)) u :=
    HasFDerivAt.fun_sum (fun α _ => (hasFDerivAt_evalLaurentMono_expVec α u).const_mul (p.coeff α))
  convert hsum using 1
  ext v
  simp [logDerivLaurent, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun α _ => by ring))

/-- Log-coordinate Jacobian matrix of a Laurent system. -/
noncomputable def logJac {m : ℕ} (lsys : LaurentSystem m) (u : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of (fun i j => logDerivLaurent (lsys i) j (expVec u))

/-- Fréchet derivative of a full Laurent system in log-coordinates. -/
lemma hasFDerivAt_laurentSystem_expVec {m : ℕ} (lsys : LaurentSystem m) (u : Fin m → ℝ) :
    HasFDerivAt (fun w : Fin m → ℝ => fun i : Fin m => evalLaurent (lsys i) (expVec w))
      (mulVecCLM (logJac lsys u)) u := by
  unfold mulVecCLM
  rw [hasFDerivAt_pi]
  intro i
  simpa [logJac] using hasFDerivAt_evalLaurent_expVec (lsys i) u

/-- Continuity of `evalLaurentMono` in log-coordinates. -/
lemma continuous_evalLaurentMono_expVec {m : ℕ} (α : Fin m → ℤ) :
    Continuous (fun u : Fin m → ℝ => evalLaurentMono α (expVec u)) := by
  have hfun : (fun u : Fin m → ℝ => evalLaurentMono α (expVec u)) =
      fun u => Real.exp (∑ j : Fin m, (α j : ℝ) * u j) := by
    funext u; exact evalLaurentMono_expVec α u
  rw [hfun]
  fun_prop

/-- Continuity of `evalLaurent` in log-coordinates. -/
lemma continuous_evalLaurent_expVec {m : ℕ} (p : LaurentPoly m) :
    Continuous (fun u : Fin m → ℝ => evalLaurent p (expVec u)) := by
  unfold evalLaurent
  induction p.support using Finset.induction with
  | empty => simp [continuous_const]
  | insert α s hα ih =>
    simp_rw [Finset.sum_insert hα]
    exact (continuous_const.mul (continuous_evalLaurentMono_expVec α)).add ih

/-- Continuity of `logDerivLaurent` in log-coordinates. -/
lemma continuous_logDerivLaurent_expVec {m : ℕ} (p : LaurentPoly m) (j : Fin m) :
    Continuous (fun u : Fin m → ℝ => logDerivLaurent p j (expVec u)) := by
  unfold logDerivLaurent
  induction p.support using Finset.induction with
  | empty => simp [continuous_const]
  | insert α s hα ih =>
    simp_rw [Finset.sum_insert hα]
    exact (continuous_const.mul (continuous_evalLaurentMono_expVec α)).add ih

/-- Equivalence between positive nondegenerate Laurent root at `expVec u` and log-coordinate zero
    with invertible `logJac`. -/
lemma isNondegenPosLaurentRoot_expVec_iff {m : ℕ} (lsys : LaurentSystem m) (u : Fin m → ℝ) :
    IsNondegenPosLaurentRoot lsys (expVec u) ↔
      (∀ i, evalLaurent (lsys i) (expVec u) = 0) ∧
      (∀ v, (logJac lsys u).mulVec v = 0 → v = 0) := by
  constructor
  · rintro ⟨_, hzero, hker⟩
    refine ⟨hzero, fun v hv => hker v (fun i => ?_)⟩
    simpa [Matrix.mulVec, dotProduct, logJac] using congrFun hv i
  · rintro ⟨hzero, hker⟩
    refine ⟨expVec_pos u, hzero, fun v hv => hker v ?_⟩
    funext i
    simpa [Matrix.mulVec, dotProduct, logJac] using hv i

end MonomialSwitching
