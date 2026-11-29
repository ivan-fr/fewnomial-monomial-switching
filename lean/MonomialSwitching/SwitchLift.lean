import MonomialSwitching.RootPersistence

open Filter Topology
open scoped BigOperators

namespace MonomialSwitching

/-! # Universal `d`-Fold Monomial-Switching Lift Theorem

This module formalizes the core algebraic-analytic theorem of the project:

**Theorem (`SwitchableSystem.lift`).**
For any `SwitchableSystem n k R_on R_off` and any integer `d ≥ 1`,
```
  SwitchableSystem (n + 1) (k + d - 1) (d * R_on + R_off) ((d - 1) * R_on + R_off).
```
That is, replacing the distinguished monomial `m_*(x)` by `m_*(x) * z` and adjoining `d` powers
`z^M, z^{2M}, ..., z^{dM}` via the telescoping switching equation `P_d(x, z) = 0` yields a
switchable `(n + 1)`-variable Laurent system of codimension `k + d - 1` whose ON state has
`d * R_on + R_off` nondegenerate positive roots and whose OFF state (deleting `z^{dM}`) satisfies
the exact telescoping identity `P_d^off = -(r_{d-1}^M) * P_{d-1}`, hence has `(d - 1) * R_on + R_off`
nondegenerate positive roots.
-/

/-! ## Section 1: Exponent Embeddings, Lifted Equations & Exact Telescoping Identity -/

/-- Embed an `n`-variable exponent with `z`-exponent `0`. -/
def embBase {n : ℕ} (α : Fin n → ℤ) : Fin (n + 1) → ℤ :=
  Fin.snoc α 0

/-- Embed the distinguished monomial `w_star` multiplied by `z^1`. -/
def embStar {n : ℕ} (w : Fin n → ℤ) : Fin (n + 1) → ℤ :=
  Fin.snoc w 1

/-- Pure `z`-power monomial `z^e`. -/
def embZ {n : ℕ} (e : ℤ) : Fin (n + 1) → ℤ :=
  Fin.snoc (0 : Fin n → ℤ) e

@[simp] lemma embBase_last {n : ℕ} (α : Fin n → ℤ) : embBase α (Fin.last n) = 0 :=
  by simp [embBase]

@[simp] lemma embStar_last {n : ℕ} (w : Fin n → ℤ) : embStar w (Fin.last n) = 1 :=
  by simp [embStar]

@[simp] lemma embZ_last {n : ℕ} (e : ℤ) : embZ (n := n) e (Fin.last n) = e :=
  by simp [embZ]

@[simp] lemma embBase_castSucc {n : ℕ} (α : Fin n → ℤ) (i : Fin n) :
    embBase α (Fin.castSucc i) = α i :=
  by simp [embBase]

@[simp] lemma embStar_castSucc {n : ℕ} (w : Fin n → ℤ) (i : Fin n) :
    embStar w (Fin.castSucc i) = w i :=
  by simp [embStar]

@[simp] lemma embZ_castSucc {n : ℕ} (e : ℤ) (i : Fin n) :
    embZ (n := n) e (Fin.castSucc i) = 0 :=
  by simp [embZ]

lemma embBase_zero {n : ℕ} : embBase (0 : Fin n → ℤ) = 0 := by
  funext i; refine Fin.lastCases ?_ ?_ i <;> simp [embBase]

lemma embBase_injective {n : ℕ} : Function.Injective (@embBase n) := by
  intro α β h
  funext i
  simpa [embBase] using congrFun h (Fin.castSucc i)

lemma embZ_injective {n : ℕ} : Function.Injective (@embZ n) := by
  intro a b h
  simpa [embZ] using congrFun h (Fin.last n)

lemma embStar_ne_zero {n : ℕ} (w : Fin n → ℤ) : embStar w ≠ 0 := by
  intro h
  have := congrFun h (Fin.last n)
  simp [embStar] at this

lemma embZ_ne_zero {n : ℕ} {e : ℤ} (he : e ≠ 0) : embZ (n := n) e ≠ 0 := by
  intro h
  have := congrFun h (Fin.last n)
  simp [embZ] at this
  exact he this

lemma embZ_ne_embStar {n : ℕ} (w : Fin n → ℤ) {e : ℤ} (he : e ≠ 1) :
    embZ (n := n) e ≠ embStar w := by
  intro h
  have := congrFun h (Fin.last n)
  simp [embZ, embStar] at this
  exact he this

lemma embZ_mul_ne_zero {n : ℕ} {j M : ℕ} (hj : 1 ≤ j) (hM : 2 ≤ M) :
    embZ (n := n) ((j * M : ℕ) : ℤ) ≠ 0 := by
  refine embZ_ne_zero ?_
  have h1 : 1 ≤ j * M := Nat.mul_pos (by omega) (by omega)
  omega

lemma embZ_mul_ne_embStar {n : ℕ} (w : Fin n → ℤ) {j M : ℕ} (hj : 1 ≤ j) (hM : 2 ≤ M) :
    embZ (n := n) ((j * M : ℕ) : ℤ) ≠ embStar w := by
  refine embZ_ne_embStar w ?_
  have h2 : 2 ≤ j * M := by nlinarith
  omega

lemma tendsto_finset_sum_zero {α ι : Type*} [DecidableEq ι] {l : Filter α} {s : Finset ι}
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (nhds 0)) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (nhds 0) := by
  induction s using Finset.induction with
  | empty => simp [tendsto_const_nhds]
  | insert a t ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hfun]
    simpa using (hf a (Finset.mem_insert_self a t)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma prod_le_one_of_nonneg {ι : Type*} [DecidableEq ι] {s : Finset ι} {f : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a t)
    have ha1 := h1 a (Finset.mem_insert_self a t)
    have ht0 : 0 ≤ ∏ i ∈ t, f i :=
      Finset.prod_nonneg (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
    have ht1 := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    nlinarith

/-- Exponent lifting map: replaces `w_star` by `embStar w_star` and embeds all other `α` as `embBase α`. -/
def liftExp {n : ℕ} (w_star : Fin n → ℤ) (α : Fin n → ℤ) : Fin (n + 1) → ℤ :=
  if α = w_star then embStar w_star else embBase α

lemma liftExp_injective {n : ℕ} (w_star : Fin n → ℤ) : Function.Injective (liftExp w_star) := by
  intro α β h
  unfold liftExp at h
  by_cases hα : α = w_star <;> by_cases hβ : β = w_star
  · rw [hα, hβ]
  · rw [if_pos hα, if_neg hβ] at h
    have := congrFun h (Fin.last n)
    simp at this
  · rw [if_neg hα, if_pos hβ] at h
    have := congrFun h (Fin.last n)
    simp at this
  · rw [if_neg hα, if_neg hβ] at h
    exact embBase_injective h

lemma init_liftExp {n : ℕ} (w_star α : Fin n → ℤ) :
    Fin.init (liftExp w_star α) = α := by
  funext i
  unfold liftExp Fin.init
  split_ifs with h
  · subst h; simp
  · simp

lemma liftExp_last_le_one {n : ℕ} (w_star α : Fin n → ℤ) :
    liftExp w_star α (Fin.last n) ≤ 1 := by
  unfold liftExp; split_ifs <;> simp

/-- Lift an `n`-variable Laurent polynomial by multiplying its `w_star` term by `z`. -/
def liftEq {n : ℕ} (w_star : Fin n → ℤ) (p : LaurentPoly n) : LaurentPoly (n + 1) where
  support := p.support.image (liftExp w_star)
  coeff := fun γ => p.coeff (Fin.init γ)

/-- Coefficient of `w_star` in `p` (zero if absent from `p.support`). -/
def wCoeff {n : ℕ} (w_star : Fin n → ℤ) (p : LaurentPoly n) : ℝ :=
  if w_star ∈ p.support then p.coeff w_star else 0

lemma evalLaurentMono_embBase {n : ℕ} (α : Fin n → ℤ) (x : Fin n → ℝ) (z : ℝ) :
    evalLaurentMono (embBase α) (Fin.snoc x z) = evalLaurentMono α x := by
  unfold evalLaurentMono embBase
  rw [Fin.prod_univ_castSucc]
  simp

lemma evalLaurentMono_embStar {n : ℕ} (w : Fin n → ℤ) (x : Fin n → ℝ) (z : ℝ) :
    evalLaurentMono (embStar w) (Fin.snoc x z) = evalLaurentMono w x * z := by
  unfold evalLaurentMono embStar
  rw [Fin.prod_univ_castSucc]
  simp

lemma evalLaurentMono_embZ {n : ℕ} (e : ℤ) (x : Fin n → ℝ) (z : ℝ) :
    evalLaurentMono (embZ (n := n) e) (Fin.snoc x z) = z ^ e := by
  unfold evalLaurentMono embZ
  rw [Fin.prod_univ_castSucc]
  simp

lemma evalLaurent_split_w {n : ℕ} (w_star : Fin n → ℤ) (p : LaurentPoly n) (x : Fin n → ℝ) :
    evalLaurent p x =
      evalLaurent (eraseMonoPoly w_star p) x + wCoeff w_star p * evalLaurentMono w_star x := by
  unfold evalLaurent eraseMonoPoly wCoeff
  dsimp only
  by_cases hw : w_star ∈ p.support
  · rw [if_pos hw, add_comm]
    exact (Finset.add_sum_erase p.support (fun α => p.coeff α * evalLaurentMono α x) hw).symm
  · rw [if_neg hw, Finset.erase_eq_of_notMem hw, zero_mul, add_zero]

lemma logDerivLaurent_split_w {n : ℕ} (w_star : Fin n → ℤ) (p : LaurentPoly n)
    (j : Fin n) (x : Fin n → ℝ) :
    logDerivLaurent p j x =
      logDerivLaurent (eraseMonoPoly w_star p) j x +
      wCoeff w_star p * (w_star j : ℝ) * evalLaurentMono w_star x := by
  unfold logDerivLaurent eraseMonoPoly wCoeff
  dsimp only
  by_cases hw : w_star ∈ p.support
  · rw [if_pos hw, add_comm]
    exact (Finset.add_sum_erase p.support
      (fun α => p.coeff α * (α j : ℝ) * evalLaurentMono α x) hw).symm
  · rw [if_neg hw, Finset.erase_eq_of_notMem hw, zero_mul, zero_mul, add_zero]

lemma evalLaurent_liftEq {n : ℕ} (w_star : Fin n → ℤ) (p : LaurentPoly n)
    (x : Fin n → ℝ) (z : ℝ) :
    evalLaurent (liftEq w_star p) (Fin.snoc x z) =
      evalLaurent (eraseMonoPoly w_star p) x + z * (wCoeff w_star p * evalLaurentMono w_star x) := by
  unfold evalLaurent liftEq eraseMonoPoly wCoeff
  dsimp only
  rw [Finset.sum_image (fun _ _ _ _ h => liftExp_injective w_star h)]
  have hterm : ∀ α ∈ p.support,
      p.coeff (Fin.init (liftExp w_star α)) * evalLaurentMono (liftExp w_star α) (Fin.snoc x z) =
      if α = w_star then z * (p.coeff w_star * evalLaurentMono w_star x)
      else p.coeff α * evalLaurentMono α x := by
    intro α _
    rw [init_liftExp]
    unfold liftExp
    split_ifs with h
    · subst h; rw [evalLaurentMono_embStar]; ring
    · rw [evalLaurentMono_embBase]
  rw [Finset.sum_congr rfl hterm]
  by_cases hw : w_star ∈ p.support
  · rw [if_pos hw, ← Finset.add_sum_erase _ _ hw, if_pos rfl, add_comm]
    congr 1
    refine Finset.sum_congr rfl (fun α hα => if_neg (Finset.ne_of_mem_erase hα))
  · rw [if_neg hw, Finset.erase_eq_of_notMem hw, zero_mul, mul_zero, add_zero]
    refine Finset.sum_congr rfl (fun α hα => if_neg (fun h => by subst h; exact hw hα))

lemma logDerivLaurent_liftEq_castSucc {n : ℕ} (w_star : Fin n → ℤ) (p : LaurentPoly n)
    (j : Fin n) (x : Fin n → ℝ) (z : ℝ) :
    logDerivLaurent (liftEq w_star p) (Fin.castSucc j) (Fin.snoc x z) =
      logDerivLaurent (eraseMonoPoly w_star p) j x +
      z * (wCoeff w_star p * (w_star j : ℝ) * evalLaurentMono w_star x) := by
  unfold logDerivLaurent liftEq eraseMonoPoly wCoeff
  dsimp only
  rw [Finset.sum_image (fun _ _ _ _ h => liftExp_injective w_star h)]
  have hterm : ∀ α ∈ p.support,
      p.coeff (Fin.init (liftExp w_star α)) *
        (liftExp w_star α (Fin.castSucc j) : ℝ) *
        evalLaurentMono (liftExp w_star α) (Fin.snoc x z) =
      if α = w_star then z * (p.coeff w_star * (w_star j : ℝ) * evalLaurentMono w_star x)
      else p.coeff α * (α j : ℝ) * evalLaurentMono α x := by
    intro α _
    rw [init_liftExp]
    unfold liftExp
    split_ifs with h
    · subst h; simp [evalLaurentMono_embStar]; ring
    · simp [evalLaurentMono_embBase]
  rw [Finset.sum_congr rfl hterm]
  by_cases hw : w_star ∈ p.support
  · rw [if_pos hw, ← Finset.add_sum_erase _ _ hw, if_pos rfl, add_comm]
    congr 1
    refine Finset.sum_congr rfl (fun α hα => if_neg (Finset.ne_of_mem_erase hα))
  · rw [if_neg hw, Finset.erase_eq_of_notMem hw, zero_mul, zero_mul, mul_zero, add_zero]
    refine Finset.sum_congr rfl (fun α hα => if_neg (fun h => by subst h; exact hw hα))

lemma logDerivLaurent_liftEq_last {n : ℕ} (w_star : Fin n → ℤ) (p : LaurentPoly n)
    (x : Fin n → ℝ) (z : ℝ) :
    logDerivLaurent (liftEq w_star p) (Fin.last n) (Fin.snoc x z) =
      z * (wCoeff w_star p * evalLaurentMono w_star x) := by
  unfold logDerivLaurent liftEq wCoeff
  dsimp only
  rw [Finset.sum_image (fun _ _ _ _ h => liftExp_injective w_star h)]
  have hterm : ∀ α ∈ p.support,
      p.coeff (Fin.init (liftExp w_star α)) *
        (liftExp w_star α (Fin.last n) : ℝ) *
        evalLaurentMono (liftExp w_star α) (Fin.snoc x z) =
      if α = w_star then z * (p.coeff w_star * evalLaurentMono w_star x) else 0 := by
    intro α _
    rw [init_liftExp]
    unfold liftExp
    split_ifs with h
    · subst h; simp [evalLaurentMono_embStar]; ring
    · simp
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_ite_eq', mul_ite, mul_zero]
  split_ifs <;> ring

lemma eraseMonoPoly_liftEq_of_ge_two {n : ℕ} (w_star : Fin n → ℤ) (p : LaurentPoly n)
    {e : ℤ} (he : 2 ≤ e) :
    eraseMonoPoly (embZ (n := n) e) (liftEq w_star p) = liftEq w_star p := by
  unfold eraseMonoPoly liftEq
  congr 1
  refine Finset.erase_eq_of_notMem ?_
  intro hmem
  rcases Finset.mem_image.mp hmem with ⟨α, _, hα⟩
  have hlast := congrFun hα (Fin.last n)
  rw [embZ_last] at hlast
  linarith [liftExp_last_le_one w_star α]

/-- Branch centers `r_i = 1 + i * η`. -/
def rVal (η : ℝ) (i : ℕ) : ℝ := 1 + (i : ℝ) * η

lemma rVal_pos {η : ℝ} (hη : 0 < η) (i : ℕ) : 0 < rVal η i := by
  unfold rVal; positivity

lemma rVal_ge_one {η : ℝ} (hη : 0 < η) (i : ℕ) : 1 ≤ rVal η i := by
  unfold rVal
  have : (0 : ℝ) ≤ (i : ℝ) * η := by positivity
  linarith

lemma rVal_strictMono {η : ℝ} (hη : 0 < η) : StrictMono (rVal η) := by
  intro a b hab
  unfold rVal
  have : (a : ℝ) * η < (b : ℝ) * η := mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hab) hη
  linarith

/-- Coefficient of `z^{j M}` in the `d`-fold switching polynomial `P_d`. -/
def cZ (d : ℕ) (η : ℝ) (M : ℕ) (j : ℕ) : ℝ :=
  (-1 : ℝ) ^ (d - j) * ∏ i ∈ Finset.Ico j d, (rVal η i) ^ M

/-- Coefficient of `m_*(x) * z` in `P_d`. -/
def cStar (d : ℕ) (η : ℝ) (M : ℕ) : ℝ :=
  (-1 : ℝ) ^ d * ∏ i ∈ Finset.Ico 1 d, (rVal η i) ^ M

/-- Constant term of `P_d`. -/
def cZero (d : ℕ) (η : ℝ) (M : ℕ) (ε : ℝ) : ℝ :=
  -ε * cStar d η M

lemma cStar_ne_zero (d : ℕ) {η : ℝ} (hη : 0 < η) (M : ℕ) : cStar d η M ≠ 0 := by
  unfold cStar
  refine mul_ne_zero (pow_ne_zero d (by norm_num)) ?_
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero M (rVal_pos hη i).ne')

/-- Exact telescoping recurrence for `cZ` when stepping from `d - 1` to `d`. -/
lemma cZ_step {d : ℕ} (hd : 1 ≤ d) (η : ℝ) (M : ℕ) {j : ℕ} (hj : j ≤ d - 1) :
    cZ d η M j = -((rVal η (d - 1)) ^ M) * cZ (d - 1) η M j := by
  unfold cZ
  have hIco : Finset.Ico j d = insert (d - 1) (Finset.Ico j (d - 1)) := by
    ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have hnotmem : d - 1 ∉ Finset.Ico j (d - 1) := by simp
  rw [hIco, Finset.prod_insert hnotmem]
  have hpow : d - j = (d - 1 - j) + 1 := by omega
  rw [hpow, pow_succ]
  ring

/-- Exact telescoping recurrence for `cStar` when stepping from `d - 1` to `d`. -/
lemma cStar_step {d : ℕ} (hd : 1 ≤ d) (η : ℝ) (M : ℕ) :
    cStar d η M = -((rVal η (d - 1)) ^ M) * cStar (d - 1) η M := by
  unfold cStar
  by_cases hd1 : d = 1
  · subst hd1; simp [rVal]
  · have hIco : Finset.Ico 1 d = insert (d - 1) (Finset.Ico 1 (d - 1)) := by
      ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnotmem : d - 1 ∉ Finset.Ico 1 (d - 1) := by simp
    rw [hIco, Finset.prod_insert hnotmem]
    have hpow : (-1 : ℝ) ^ d = (-1 : ℝ) ^ (d - 1) * (-1 : ℝ) := by
      have hd_eq : d = (d - 1) + 1 := by omega
      conv_lhs => rw [hd_eq, pow_succ]
    rw [hpow]
    ring

lemma cZero_step {d : ℕ} (hd : 1 ≤ d) (η : ℝ) (M : ℕ) (ε : ℝ) :
    cZero d η M ε = -((rVal η (d - 1)) ^ M) * cZero (d - 1) η M ε := by
  unfold cZero
  rw [cStar_step hd η M]
  ring

/-- The `(n + 1)`-th switching Laurent polynomial `P_d(x, z)`. -/
def switchPoly {n : ℕ} (w_star : Fin n → ℤ) (d : ℕ) (η : ℝ) (M : ℕ) (ε : ℝ) :
    LaurentPoly (n + 1) where
  support := insert (0 : Fin (n + 1) → ℤ)
    (insert (embStar w_star) ((Finset.Icc 1 d).image (fun j : ℕ => embZ (n := n) ((j * M : ℕ) : ℤ))))
  coeff := fun γ =>
    if γ = 0 then cZero d η M ε
    else if γ = embStar w_star then cStar d η M
    else cZ d η M ((γ (Fin.last n)).toNat / M)

/-- The full lifted `(n + 1)`-variable Laurent system for any `d ≥ 0`. -/
def liftedSys {n : ℕ} (lsys : LaurentSystem n) (w_star : Fin n → ℤ)
    (d : ℕ) (η : ℝ) (M : ℕ) (ε : ℝ) : LaurentSystem (n + 1) :=
  Fin.snoc (fun i => liftEq w_star (lsys i)) (switchPoly w_star d η M ε)

lemma evalLaurent_switchPoly {n : ℕ} (w_star : Fin n → ℤ) (d : ℕ) (η : ℝ)
    {M : ℕ} (hM : 2 ≤ M) (ε : ℝ) (x : Fin n → ℝ) (z : ℝ) :
    evalLaurent (switchPoly w_star d η M ε) (Fin.snoc x z) =
      cStar d η M * (evalLaurentMono w_star x * z - ε) +
      ∑ j ∈ Finset.Icc 1 d, cZ d η M j * z ^ (j * M) := by
  unfold evalLaurent switchPoly
  dsimp only
  set zSet := (Finset.Icc 1 d).image (fun j : ℕ => embZ (n := n) ((j * M : ℕ) : ℤ))
  have h0_not_z : (0 : Fin (n + 1) → ℤ) ∉ zSet := by
    intro h
    rcases Finset.mem_image.mp h with ⟨j, hj, hjeq⟩
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hlast := congrFun hjeq (Fin.last n)
    simp only [embZ_last, Pi.zero_apply] at hlast
    have : 1 ≤ j * M := Nat.mul_pos (by omega) (by omega)
    omega
  have hstar_not_z : embStar w_star ∉ zSet := by
    intro h
    rcases Finset.mem_image.mp h with ⟨j, hj, hjeq⟩
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hlast := congrFun hjeq (Fin.last n)
    simp only [embZ_last, embStar_last] at hlast
    have : 2 ≤ j * M := by nlinarith
    omega
  have h0_not_ins : (0 : Fin (n + 1) → ℤ) ∉ insert (embStar w_star) zSet := by
    simp [embStar_ne_zero w_star |>.symm, h0_not_z]
  rw [Finset.sum_insert h0_not_ins, Finset.sum_insert hstar_not_z]
  have h0_term : (if (0 : Fin (n + 1) → ℤ) = 0 then cZero d η M ε
      else if (0 : Fin (n + 1) → ℤ) = embStar w_star then cStar d η M
      else cZ d η M (((0 : Fin (n + 1) → ℤ) (Fin.last n)).toNat / M)) *
      evalLaurentMono (0 : Fin (n + 1) → ℤ) (Fin.snoc x z) = -ε * cStar d η M := by
    simp [evalLaurentMono, cZero]
  have hstar_term : (if embStar w_star = 0 then cZero d η M ε
      else if embStar w_star = embStar w_star then cStar d η M
      else cZ d η M ((embStar w_star (Fin.last n)).toNat / M)) *
      evalLaurentMono (embStar w_star) (Fin.snoc x z) =
      cStar d η M * (evalLaurentMono w_star x * z) := by
    rw [if_neg (embStar_ne_zero w_star), if_pos rfl, evalLaurentMono_embStar]
  have hinj_z : Set.InjOn (fun j : ℕ => embZ (n := n) ((j * M : ℕ) : ℤ)) (Finset.Icc 1 d : Set ℕ) := by
    intro a _ b _ hab
    have hlast := congrFun hab (Fin.last n)
    simp only [embZ_last, Nat.cast_inj] at hlast
    exact Nat.eq_of_mul_eq_mul_right (by omega) hlast
  have hz_sum : ∑ γ ∈ zSet,
      (if γ = 0 then cZero d η M ε
        else if γ = embStar w_star then cStar d η M
        else cZ d η M ((γ (Fin.last n)).toNat / M)) *
        evalLaurentMono γ (Fin.snoc x z) =
      ∑ j ∈ Finset.Icc 1 d, cZ d η M j * z ^ (j * M) := by
    rw [Finset.sum_image hinj_z]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hne0 : embZ (n := n) ((j * M : ℕ) : ℤ) ≠ 0 := embZ_mul_ne_zero hj1 hM
    have hne1 : embZ (n := n) ((j * M : ℕ) : ℤ) ≠ embStar w_star := embZ_mul_ne_embStar w_star hj1 hM
    rw [if_neg hne0, if_neg hne1, embZ_last, Int.toNat_natCast,
      Nat.mul_div_cancel j (by omega), evalLaurentMono_embZ, zpow_natCast]
  rw [h0_term, hstar_term, hz_sum]
  ring

lemma logDerivLaurent_switchPoly_castSucc {n : ℕ} (w_star : Fin n → ℤ) (d : ℕ) (η : ℝ)
    {M : ℕ} (hM : 2 ≤ M) (ε : ℝ) (j : Fin n) (x : Fin n → ℝ) (z : ℝ) :
    logDerivLaurent (switchPoly w_star d η M ε) (Fin.castSucc j) (Fin.snoc x z) =
      cStar d η M * (w_star j : ℝ) * evalLaurentMono w_star x * z := by
  unfold logDerivLaurent switchPoly
  dsimp only
  set zSet := (Finset.Icc 1 d).image (fun k : ℕ => embZ (n := n) ((k * M : ℕ) : ℤ))
  have h0_not_z : (0 : Fin (n + 1) → ℤ) ∉ zSet := by
    intro h
    rcases Finset.mem_image.mp h with ⟨k, hk, hkeq⟩
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hlast := congrFun hkeq (Fin.last n)
    simp only [embZ_last, Pi.zero_apply] at hlast
    have : 1 ≤ k * M := Nat.mul_pos (by omega) (by omega)
    omega
  have hstar_not_z : embStar w_star ∉ zSet := by
    intro h
    rcases Finset.mem_image.mp h with ⟨k, hk, hkeq⟩
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hlast := congrFun hkeq (Fin.last n)
    simp only [embZ_last, embStar_last] at hlast
    have : 2 ≤ k * M := by nlinarith
    omega
  have h0_not_ins : (0 : Fin (n + 1) → ℤ) ∉ insert (embStar w_star) zSet := by
    simp [embStar_ne_zero w_star |>.symm, h0_not_z]
  rw [Finset.sum_insert h0_not_ins, Finset.sum_insert hstar_not_z]
  have hz0 : ∑ γ ∈ zSet,
      (if γ = 0 then cZero d η M ε
        else if γ = embStar w_star then cStar d η M
        else cZ d η M ((γ (Fin.last n)).toNat / M)) *
        (γ (Fin.castSucc j) : ℝ) * evalLaurentMono γ (Fin.snoc x z) = 0 := by
    refine Finset.sum_eq_zero (fun γ hγ => ?_)
    rcases Finset.mem_image.mp hγ with ⟨k, _, rfl⟩
    simp
  rw [hz0, add_zero]
  simp [embStar_ne_zero w_star, evalLaurentMono_embStar]
  ring

lemma logDerivLaurent_switchPoly_last {n : ℕ} (w_star : Fin n → ℤ) (d : ℕ) (η : ℝ)
    {M : ℕ} (hM : 2 ≤ M) (ε : ℝ) (x : Fin n → ℝ) (z : ℝ) :
    logDerivLaurent (switchPoly w_star d η M ε) (Fin.last n) (Fin.snoc x z) =
      cStar d η M * evalLaurentMono w_star x * z +
      ∑ k ∈ Finset.Icc 1 d, cZ d η M k * ((k * M : ℕ) : ℝ) * z ^ (k * M) := by
  unfold logDerivLaurent switchPoly
  dsimp only
  set zSet := (Finset.Icc 1 d).image (fun k : ℕ => embZ (n := n) ((k * M : ℕ) : ℤ))
  have h0_not_z : (0 : Fin (n + 1) → ℤ) ∉ zSet := by
    intro h
    rcases Finset.mem_image.mp h with ⟨k, hk, hkeq⟩
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hlast := congrFun hkeq (Fin.last n)
    simp only [embZ_last, Pi.zero_apply] at hlast
    have : 1 ≤ k * M := Nat.mul_pos (by omega) (by omega)
    omega
  have hstar_not_z : embStar w_star ∉ zSet := by
    intro h
    rcases Finset.mem_image.mp h with ⟨k, hk, hkeq⟩
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hlast := congrFun hkeq (Fin.last n)
    simp only [embZ_last, embStar_last] at hlast
    have : 2 ≤ k * M := by nlinarith
    omega
  have h0_not_ins : (0 : Fin (n + 1) → ℤ) ∉ insert (embStar w_star) zSet := by
    simp [embStar_ne_zero w_star |>.symm, h0_not_z]
  rw [Finset.sum_insert h0_not_ins, Finset.sum_insert hstar_not_z]
  have hinj_z : Set.InjOn (fun k : ℕ => embZ (n := n) ((k * M : ℕ) : ℤ)) (Finset.Icc 1 d : Set ℕ) := by
    intro a _ b _ hab
    have hlast := congrFun hab (Fin.last n)
    simp only [embZ_last, Nat.cast_inj] at hlast
    exact Nat.eq_of_mul_eq_mul_right (by omega) hlast
  have hz_sum : ∑ γ ∈ zSet,
      (if γ = 0 then cZero d η M ε
        else if γ = embStar w_star then cStar d η M
        else cZ d η M ((γ (Fin.last n)).toNat / M)) *
        (γ (Fin.last n) : ℝ) * evalLaurentMono γ (Fin.snoc x z) =
      ∑ k ∈ Finset.Icc 1 d, cZ d η M k * ((k * M : ℕ) : ℝ) * z ^ (k * M) := by
    rw [Finset.sum_image hinj_z]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hne0 : embZ (n := n) ((k * M : ℕ) : ℤ) ≠ 0 := embZ_mul_ne_zero hk1 hM
    have hne1 : embZ (n := n) ((k * M : ℕ) : ℤ) ≠ embStar w_star := embZ_mul_ne_embStar w_star hk1 hM
    rw [if_neg hne0, if_neg hne1, embZ_last, Int.toNat_natCast,
      Nat.mul_div_cancel k (by omega), evalLaurentMono_embZ, zpow_natCast]
    norm_cast
  rw [hz_sum]
  simp [embStar_ne_zero w_star, evalLaurentMono_embStar]
  ring

/-- Exact telescoping identity: deleting the top monomial `z^{d M}` from `switchPoly d`
    gives `-(r_{d-1}^M) * switchPoly (d - 1)`. -/
lemma eraseMonoPoly_switchPoly_eval_and_logDeriv {n : ℕ} (w_star : Fin n → ℤ)
    {d : ℕ} (hd : 1 ≤ d) (η : ℝ) {M : ℕ} (hM : 2 ≤ M) (ε : ℝ) (y : Fin (n + 1) → ℝ) :
    evalLaurent (eraseMonoPoly (embZ (n := n) ((d * M : ℕ) : ℤ)) (switchPoly w_star d η M ε)) y =
      -((rVal η (d - 1)) ^ M) * evalLaurent (switchPoly w_star (d - 1) η M ε) y ∧
    ∀ k : Fin (n + 1),
      logDerivLaurent (eraseMonoPoly (embZ (n := n) ((d * M : ℕ) : ℤ)) (switchPoly w_star d η M ε)) k y =
        -((rVal η (d - 1)) ^ M) * logDerivLaurent (switchPoly w_star (d - 1) η M ε) k y := by
  set w_top : Fin (n + 1) → ℤ := embZ (n := n) ((d * M : ℕ) : ℤ)
  have hsup : (eraseMonoPoly w_top (switchPoly w_star d η M ε)).support =
      (switchPoly w_star (d - 1) η M ε).support := by
    unfold eraseMonoPoly switchPoly
    dsimp only
    ext γ
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨hne, rfl | rfl | ⟨j, ⟨hj1, hjd⟩, rfl⟩⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · refine Or.inr (Or.inr ⟨j, ⟨hj1, ?_⟩, rfl⟩)
        by_contra hgt
        have hjeq : j = d := by omega
        subst hjeq
        exact hne rfl
    · rintro (rfl | rfl | ⟨j, ⟨hj1, hjd⟩, rfl⟩)
      · refine ⟨?_, Or.inl rfl⟩
        exact (embZ_mul_ne_zero hd hM).symm
      · refine ⟨?_, Or.inr (Or.inl rfl)⟩
        exact (embZ_mul_ne_embStar w_star hd hM).symm
      · refine ⟨?_, Or.inr (Or.inr ⟨j, ⟨hj1, by omega⟩, rfl⟩)⟩
        intro heq
        have hlast := congrFun heq (Fin.last n)
        simp only [w_top, embZ_last, Nat.cast_inj] at hlast
        have hjeq : j = d := Nat.eq_of_mul_eq_mul_right (by omega) hlast
        omega
  have hcoeff : ∀ γ ∈ (switchPoly w_star (d - 1) η M ε).support,
      (switchPoly w_star d η M ε).coeff γ =
        -((rVal η (d - 1)) ^ M) * (switchPoly w_star (d - 1) η M ε).coeff γ := by
    intro γ hγ
    unfold switchPoly at hγ ⊢
    dsimp only at hγ ⊢
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_Icc] at hγ
    rcases hγ with rfl | rfl | ⟨j, ⟨hj1, hjd⟩, rfl⟩
    · simp only [↓reduceIte]
      exact cZero_step hd η M ε
    · simp only [embStar_ne_zero w_star, ↓reduceIte]
      exact cStar_step hd η M
    · have hne0 : embZ (n := n) ((j * M : ℕ) : ℤ) ≠ 0 := embZ_mul_ne_zero hj1 hM
      have hne1 : embZ (n := n) ((j * M : ℕ) : ℤ) ≠ embStar w_star := embZ_mul_ne_embStar w_star hj1 hM
      have hM0 : 0 < M := by omega
      simp only [hne0, hne1, ↓reduceIte, embZ_last, Int.toNat_natCast, Nat.mul_div_cancel j hM0]
      exact cZ_step hd η M hjd
  constructor
  · unfold evalLaurent
    rw [hsup, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun γ hγ => ?_)
    show (switchPoly w_star d η M ε).coeff γ * evalLaurentMono γ y =
      -((rVal η (d - 1)) ^ M) * ((switchPoly w_star (d - 1) η M ε).coeff γ * evalLaurentMono γ y)
    rw [hcoeff γ hγ]; ring
  · intro k
    unfold logDerivLaurent
    rw [hsup, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun γ hγ => ?_)
    show (switchPoly w_star d η M ε).coeff γ * (γ k : ℝ) * evalLaurentMono γ y =
      -((rVal η (d - 1)) ^ M) *
        ((switchPoly w_star (d - 1) η M ε).coeff γ * (γ k : ℝ) * evalLaurentMono γ y)
    rw [hcoeff γ hγ]; ring

/-- Deleting `z^{d M}` from `liftedSys d` preserves the exact set of nondegenerate positive roots
    of `liftedSys (d - 1)`. -/
lemma isNondegenPosLaurentRoot_erase_liftedSys {n : ℕ} (lsys : LaurentSystem n)
    (w_star : Fin n → ℤ) {d : ℕ} (hd : 1 ≤ d) {η : ℝ} (hη : 0 < η)
    {M : ℕ} (hM : 2 ≤ M) (ε : ℝ) (y : Fin (n + 1) → ℝ) :
    IsNondegenPosLaurentRoot
      (eraseMonoSystem (embZ (n := n) ((d * M : ℕ) : ℤ)) (liftedSys lsys w_star d η M ε)) y ↔
    IsNondegenPosLaurentRoot (liftedSys lsys w_star (d - 1) η M ε) y := by
  set w_top : Fin (n + 1) → ℤ := embZ (n := n) ((d * M : ℕ) : ℤ)
  have hdM_ge2 : (2 : ℤ) ≤ ((d * M : ℕ) : ℤ) := by
    have : 2 ≤ d * M := by nlinarith
    exact_mod_cast this
  have hfac_ne : -((rVal η (d - 1)) ^ M) ≠ 0 :=
    neg_ne_zero.mpr (pow_ne_zero M (rVal_pos hη (d - 1)).ne')
  have hlast := eraseMonoPoly_switchPoly_eval_and_logDeriv w_star hd η hM ε y
  have hinit : ∀ i : Fin n,
      eraseMonoSystem w_top (liftedSys lsys w_star d η M ε) (Fin.castSucc i) =
        liftedSys lsys w_star (d - 1) η M ε (Fin.castSucc i) := by
    intro i
    simp only [eraseMonoSystem, liftedSys, Fin.snoc_castSucc]
    exact eraseMonoPoly_liftEq_of_ge_two w_star (lsys i) hdM_ge2
  unfold IsNondegenPosLaurentRoot
  constructor
  · rintro ⟨hpos, hzero, hker⟩
    refine ⟨hpos, ?_, ?_⟩
    · intro idx
      refine Fin.lastCases ?_ ?_ idx
      · have h0 := hzero (Fin.last n)
        simp only [eraseMonoSystem, liftedSys, Fin.snoc_last] at h0 ⊢
        rw [hlast.1] at h0
        exact (mul_eq_zero.mp h0).resolve_left hfac_ne
      · intro i; rw [← hinit i]; exact hzero (Fin.castSucc i)
    · intro v hv
      refine hker v (fun idx => ?_)
      refine Fin.lastCases ?_ ?_ idx
      · have h1 := hv (Fin.last n)
        simp only [eraseMonoSystem, liftedSys, Fin.snoc_last] at h1 ⊢
        have : ∑ j : Fin (n + 1),
            logDerivLaurent (eraseMonoPoly w_top (switchPoly w_star d η M ε)) j y * v j =
            -((rVal η (d - 1)) ^ M) *
              ∑ j : Fin (n + 1), logDerivLaurent (switchPoly w_star (d - 1) η M ε) j y * v j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [hlast.2 j]; ring
        rw [this, h1, mul_zero]
      · intro i; rw [hinit i]; exact hv (Fin.castSucc i)
  · rintro ⟨hpos, hzero, hker⟩
    refine ⟨hpos, ?_, ?_⟩
    · intro idx
      refine Fin.lastCases ?_ ?_ idx
      · have h0 := hzero (Fin.last n)
        simp only [eraseMonoSystem, liftedSys, Fin.snoc_last] at h0 ⊢
        rw [hlast.1, h0, mul_zero]
      · intro i; rw [hinit i]; exact hzero (Fin.castSucc i)
    · intro v hv
      refine hker v (fun idx => ?_)
      refine Fin.lastCases ?_ ?_ idx
      · have h1 := hv (Fin.last n)
        simp only [eraseMonoSystem, liftedSys, Fin.snoc_last] at h1 ⊢
        have : ∑ j : Fin (n + 1),
            logDerivLaurent (eraseMonoPoly w_top (switchPoly w_star d η M ε)) j y * v j =
            -((rVal η (d - 1)) ^ M) *
              ∑ j : Fin (n + 1), logDerivLaurent (switchPoly w_star (d - 1) η M ε) j y * v j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [hlast.2 j]; ring
        rw [this] at h1
        exact (mul_eq_zero.mp h1).resolve_left hfac_ne
      · intro i; rw [← hinit i]; exact hv (Fin.castSucc i)

/-! ## Section 2: Elementary Matrix & Limit Helpers -/

/-- Lower block-triangular `(n + 1) × (n + 1)` matrix invertibility: if the top-left `n × n` block
    has trivial kernel, the top-right `n × 1` column is `0`, and the bottom-right `(n, n)` entry is
    nonzero, then the full matrix has trivial kernel. -/
lemma lower_block_tri_ker_trivial {n : ℕ} (J : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hTL : ∀ v : Fin n → ℝ,
      (∀ i : Fin n, ∑ j : Fin n, J (Fin.castSucc i) (Fin.castSucc j) * v j = 0) → v = 0)
    (hTR : ∀ i : Fin n, J (Fin.castSucc i) (Fin.last n) = 0)
    (hBR : J (Fin.last n) (Fin.last n) ≠ 0) :
    ∀ v : Fin (n + 1) → ℝ, J.mulVec v = 0 → v = 0 := by
  intro v hv
  have hv_init : Fin.init v = 0 := by
    refine hTL (Fin.init v) (fun i => ?_)
    have hi := congrFun hv (Fin.castSucc i)
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hi
    rw [Fin.sum_univ_castSucc, hTR i, zero_mul, add_zero] at hi
    exact hi
  have hv_last : v (Fin.last n) = 0 := by
    have hl := congrFun hv (Fin.last n)
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hl
    rw [Fin.sum_univ_castSucc] at hl
    have hsum0 : ∑ j : Fin n, J (Fin.last n) (Fin.castSucc j) * v (Fin.castSucc j) = 0 := by
      refine Finset.sum_eq_zero (fun j _ => ?_)
      have hj : v (Fin.castSucc j) = 0 := congrFun hv_init j
      rw [hj, mul_zero]
    rw [hsum0, zero_add] at hl
    exact (mul_eq_zero.mp hl).resolve_left hBR
  funext k
  refine Fin.lastCases hv_last (fun i => congrFun hv_init i) k

/-- Helper: `HasFDerivAt` for `y ↦ evalLaurentMono α (expVec (Fin.init y))` on `Fin (n + 1) → ℝ`. -/
lemma hasFDerivAt_evalLaurentMono_init {n : ℕ} (α : Fin n → ℤ) (y : Fin (n + 1) → ℝ) :
    HasFDerivAt (fun w : Fin (n + 1) → ℝ => evalLaurentMono α (expVec (Fin.init w)))
      (∑ j : Fin n, ((α j : ℝ) * evalLaurentMono α (expVec (Fin.init y))) •
        projCoord (Fin.castSucc j)) y := by
  have hfun : (fun w : Fin (n + 1) → ℝ => evalLaurentMono α (expVec (Fin.init w))) =
      fun w => evalLaurentMono (embBase α) (expVec w) := by
    funext w
    have hsnoc : expVec w = Fin.snoc (expVec (Fin.init w)) (Real.exp (w (Fin.last n))) := by
      funext k; refine Fin.lastCases ?_ ?_ k <;> simp [expVec, Fin.init]
    rw [hsnoc, evalLaurentMono_embBase]
  rw [hfun]
  have hd := hasFDerivAt_evalLaurentMono_expVec (embBase α) y
  convert hd using 1
  ext v
  have hsnoc : expVec y = Fin.snoc (expVec (Fin.init y)) (Real.exp (y (Fin.last n))) := by
    funext k; refine Fin.lastCases ?_ ?_ k <;> simp [expVec, Fin.init]
  rw [hsnoc, evalLaurentMono_embBase]
  simp [Fin.sum_univ_castSucc, embBase_last, embBase_castSucc]

/-- Helper: `HasFDerivAt` for `y ↦ evalLaurent p (expVec (Fin.init y))` on `Fin (n + 1) → ℝ`. -/
lemma hasFDerivAt_evalLaurent_init {n : ℕ} (p : LaurentPoly n) (y : Fin (n + 1) → ℝ) :
    HasFDerivAt (fun w : Fin (n + 1) → ℝ => evalLaurent p (expVec (Fin.init w)))
      (∑ j : Fin n, (logDerivLaurent p j (expVec (Fin.init y))) •
        projCoord (Fin.castSucc j)) y := by
  unfold evalLaurent
  have hsum : HasFDerivAt
      (fun w : Fin (n + 1) → ℝ => ∑ α ∈ p.support, p.coeff α * evalLaurentMono α (expVec (Fin.init w)))
      (∑ α ∈ p.support, p.coeff α •
        (∑ j : Fin n, ((α j : ℝ) * evalLaurentMono α (expVec (Fin.init y))) •
          projCoord (Fin.castSucc j))) y :=
    HasFDerivAt.fun_sum (fun α _ => (hasFDerivAt_evalLaurentMono_init α y).const_mul (p.coeff α))
  convert hsum using 1
  ext v
  simp [logDerivLaurent, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun α _ => by ring))

/-- Helper: `HasFDerivAt` for `y ↦ Real.exp (c * y (Fin.last n))`. -/
lemma hasFDerivAt_exp_last {n : ℕ} (c : ℝ) (y : Fin (n + 1) → ℝ) :
    HasFDerivAt (fun w : Fin (n + 1) → ℝ => Real.exp (c * w (Fin.last n)))
      ((c * Real.exp (c * y (Fin.last n))) •
        projCoord (Fin.last n)) y := by
  have hlin : HasFDerivAt (fun w : Fin (n + 1) → ℝ => c * w (Fin.last n))
      (c • projCoord (Fin.last n)) y :=
    (projCoord (Fin.last n)).hasFDerivAt.const_mul c
  have hexp := hlin.exp
  convert hexp using 1
  ext v
  simp only [ContinuousLinearMap.smul_apply, projCoord_apply, smul_eq_mul]
  ring

/-- Helper: continuity of `y ↦ evalLaurentMono α (expVec (Fin.init y))` on `Fin (n + 1) → ℝ`. -/
lemma continuous_evalLaurentMono_init {n : ℕ} (α : Fin n → ℤ) :
    Continuous (fun y : Fin (n + 1) → ℝ => evalLaurentMono α (expVec (Fin.init y))) := by
  have hinit : Continuous (fun y : Fin (n + 1) → ℝ => Fin.init y) :=
    continuous_pi (fun i => continuous_apply (Fin.castSucc i))
  exact (continuous_evalLaurentMono_expVec α).comp hinit

lemma continuous_logDerivLaurent_init {n : ℕ} (p : LaurentPoly n) (j : Fin n) :
    Continuous (fun y : Fin (n + 1) → ℝ => logDerivLaurent p j (expVec (Fin.init y))) := by
  have hinit : Continuous (fun y : Fin (n + 1) → ℝ => Fin.init y) :=
    continuous_pi (fun i => continuous_apply (Fin.castSucc i))
  exact (continuous_logDerivLaurent_expVec p j).comp hinit

/-- Compactness bound: a continuous function on `Fin m → ℝ` is bounded in abs value on `closedBall x₀ δ`. -/
lemma exists_abs_bound_on_closedBall {m : ℕ} {f : (Fin m → ℝ) → ℝ} (hf : Continuous f)
    (x₀ : Fin m → ℝ) (δ : ℝ) :
    ∃ C > 0, ∀ x ∈ Metric.closedBall x₀ δ, |f x| ≤ C := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall x₀ δ).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max B 0 + 1, by positivity, fun x hx => ?_⟩
  have := hB x hx
  rw [Real.norm_eq_abs] at this
  linarith [le_max_left B 0]

/-! ## Section 3: Stage 1 — Perturbing the Coefficient of `w_star` by `r ≈ 1` -/

/-- Scale the coefficient of `w_star` in every equation of `lsys` by `r`. -/
def scaledPoly {n : ℕ} (w_star : Fin n → ℤ) (r : ℝ) (p : LaurentPoly n) : LaurentPoly n where
  support := p.support
  coeff := fun α => if α = w_star then r * p.coeff α else p.coeff α

def scaledSys {n : ℕ} (lsys : LaurentSystem n) (w_star : Fin n → ℤ) (r : ℝ) : LaurentSystem n :=
  fun i => scaledPoly w_star r (lsys i)

lemma evalLaurent_scaledPoly {n : ℕ} (w_star : Fin n → ℤ) (r : ℝ) (p : LaurentPoly n)
    (x : Fin n → ℝ) :
    evalLaurent (scaledPoly w_star r p) x =
      evalLaurent (eraseMonoPoly w_star p) x + r * (wCoeff w_star p * evalLaurentMono w_star x) := by
  rw [evalLaurent_split_w w_star (scaledPoly w_star r p) x]
  have he : evalLaurent (eraseMonoPoly w_star (scaledPoly w_star r p)) x =
      evalLaurent (eraseMonoPoly w_star p) x := by
    unfold evalLaurent eraseMonoPoly scaledPoly; dsimp only
    refine Finset.sum_congr rfl (fun α hα => ?_)
    rw [if_neg (Finset.ne_of_mem_erase hα)]
  have hw : wCoeff w_star (scaledPoly w_star r p) = r * wCoeff w_star p := by
    simp only [wCoeff, scaledPoly, ↓reduceIte]
    split_ifs <;> ring
  rw [he, hw]; ring

lemma logDerivLaurent_scaledPoly {n : ℕ} (w_star : Fin n → ℤ) (r : ℝ) (p : LaurentPoly n)
    (j : Fin n) (x : Fin n → ℝ) :
    logDerivLaurent (scaledPoly w_star r p) j x =
      logDerivLaurent (eraseMonoPoly w_star p) j x +
      r * (wCoeff w_star p * (w_star j : ℝ) * evalLaurentMono w_star x) := by
  rw [logDerivLaurent_split_w w_star (scaledPoly w_star r p) j x]
  have he : logDerivLaurent (eraseMonoPoly w_star (scaledPoly w_star r p)) j x =
      logDerivLaurent (eraseMonoPoly w_star p) j x := by
    unfold logDerivLaurent eraseMonoPoly scaledPoly; dsimp only
    refine Finset.sum_congr rfl (fun α hα => ?_)
    rw [if_neg (Finset.ne_of_mem_erase hα)]
  have hw : wCoeff w_star (scaledPoly w_star r p) = r * wCoeff w_star p := by
    simp only [wCoeff, scaledPoly, ↓reduceIte]
    split_ifs <;> ring
  rw [he, hw]; ring

lemma scaledSys_one_eval {n : ℕ} (lsys : LaurentSystem n) (w_star : Fin n → ℤ)
    (i : Fin n) (x : Fin n → ℝ) :
    evalLaurent (scaledSys lsys w_star 1 i) x = evalLaurent (lsys i) x := by
  rw [scaledSys, evalLaurent_scaledPoly, evalLaurent_split_w w_star (lsys i)]; ring

lemma scaledSys_one_logDeriv {n : ℕ} (lsys : LaurentSystem n) (w_star : Fin n → ℤ)
    (i j : Fin n) (x : Fin n → ℝ) :
    logDerivLaurent (scaledSys lsys w_star 1 i) j x = logDerivLaurent (lsys i) j x := by
  rw [scaledSys, logDerivLaurent_scaledPoly, logDerivLaurent_split_w w_star (lsys i)]; ring

/-- Stage 1: For all `r` sufficiently close to `1`, `scaledSys lsys w_star r` retains `R_on`
    distinct nondegenerate positive roots. -/
lemma stage1_scaled_roots {n R_on : ℕ} (lsys : LaurentSystem n) (w_star : Fin n → ℤ)
    (roots_on : Fin R_on → (Fin n → ℝ))
    (hinj : Function.Injective roots_on)
    (hok : ∀ q, IsNondegenPosLaurentRoot lsys (roots_on q)) :
    ∃ r_tol > 0, ∀ r : ℝ, |r - 1| < r_tol →
      ∃ roots : Fin R_on → (Fin n → ℝ),
        Function.Injective roots ∧
        ∀ q, IsNondegenPosLaurentRoot (scaledSys lsys w_star r) (roots q) := by
  let u₀ : Fin R_on → (Fin n → ℝ) := fun q j => Real.log (roots_on q j)
  have hexp_u₀ : ∀ q, expVec (u₀ q) = roots_on q := by
    intro q; funext j; exact Real.exp_log ((hok q).1 j)
  have hinj_u₀ : Function.Injective u₀ := by
    intro a b hab
    apply hinj
    rw [← hexp_u₀ a, ← hexp_u₀ b, hab]
  let G : ℝ → (Fin n → ℝ) → (Fin n → ℝ) :=
    fun r u i => evalLaurent (scaledSys lsys w_star r i) (expVec u)
  let JG : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ :=
    fun r u => logJac (scaledSys lsys w_star r) u
  let G₀ : (Fin n → ℝ) → (Fin n → ℝ) := fun u i => evalLaurent (lsys i) (expVec u)
  let JG₀ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ := fun u => logJac lsys u
  have hev := exists_roots_near_of_c1_limit (l := nhds (1 : ℝ)) G JG G₀ JG₀ u₀ hinj_u₀
    (fun q => by funext i; simpa [G₀, hexp_u₀ q] using (hok q).2.1 i)
    (fun q => ((isNondegenPosLaurentRoot_expVec_iff lsys (u₀ q)).mp (by rw [hexp_u₀ q]; exact hok q)).2)
    (fun q i j => (continuous_logDerivLaurent_expVec (lsys i) j).continuousAt)
    1 zero_lt_one
    (fun _ => Eventually.of_forall (fun r u _ => hasFDerivAt_laurentSystem_expVec (scaledSys lsys w_star r) u))
    (fun q => by
      rw [tendsto_pi_nhds]
      intro i
      have hrew : (fun r => G r (u₀ q) i) =
          fun r => evalLaurent (eraseMonoPoly w_star (lsys i)) (expVec (u₀ q)) +
            r * (wCoeff w_star (lsys i) * evalLaurentMono w_star (expVec (u₀ q))) := by
        funext r; exact evalLaurent_scaledPoly w_star r (lsys i) (expVec (u₀ q))
      rw [hrew]
      have hval : G₀ (u₀ q) i =
          evalLaurent (eraseMonoPoly w_star (lsys i)) (expVec (u₀ q)) +
            1 * (wCoeff w_star (lsys i) * evalLaurentMono w_star (expVec (u₀ q))) := by
        dsimp only [G₀]; rw [evalLaurent_split_w w_star]; ring
      rw [hval]
      exact tendsto_const_nhds.add (tendsto_id.mul tendsto_const_nhds))
    (fun q ε hε => by
      obtain ⟨C_m, hC_m_pos, hC_m⟩ :=
        exists_abs_bound_on_closedBall (continuous_evalLaurentMono_expVec w_star) (u₀ q) 1
      let C_coeff : ℝ :=
        (∑ i : Fin n, ∑ j : Fin n, |wCoeff w_star (lsys i) * (w_star j : ℝ)|) + 1
      have hC_coeff_pos : 0 < C_coeff := by
        have : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, |wCoeff w_star (lsys i) * (w_star j : ℝ)| :=
          Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
        linarith
      have hC_entry : ∀ i j : Fin n, |wCoeff w_star (lsys i) * (w_star j : ℝ)| ≤ C_coeff := by
        intro i j
        have h1 : |wCoeff w_star (lsys i) * (w_star j : ℝ)| ≤
            ∑ r : Fin n, ∑ s : Fin n, |wCoeff w_star (lsys r) * (w_star s : ℝ)| := by
          have hinner : |wCoeff w_star (lsys i) * (w_star j : ℝ)| ≤
              ∑ s : Fin n, |wCoeff w_star (lsys i) * (w_star s : ℝ)| :=
            Finset.single_le_sum (f := fun s : Fin n => |wCoeff w_star (lsys i) * (w_star s : ℝ)|)
              (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
          exact hinner.trans (Finset.single_le_sum
            (f := fun r : Fin n => ∑ s : Fin n, |wCoeff w_star (lsys r) * (w_star s : ℝ)|)
            (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Finset.mem_univ i))
        linarith
      rw [Metric.eventually_nhds_iff]
      refine ⟨ε / (C_coeff * C_m), by positivity, fun r hr u hu i j => ?_⟩
      rw [Real.dist_eq] at hr
      have hdiff : JG r u i j - JG₀ u i j =
          (r - 1) * (wCoeff w_star (lsys i) * (w_star j : ℝ) * evalLaurentMono w_star (expVec u)) := by
        simp only [JG, JG₀, logJac, Matrix.of_apply, scaledSys]
        rw [logDerivLaurent_scaledPoly, logDerivLaurent_split_w w_star (lsys i)]
        ring
      rw [hdiff, abs_mul, abs_mul]
      calc |r - 1| * (|wCoeff w_star (lsys i) * (w_star j : ℝ)| * |evalLaurentMono w_star (expVec u)|)
          ≤ (ε / (C_coeff * C_m)) * (C_coeff * C_m) := by
            refine mul_le_mul (le_of_lt hr) ?_ (by positivity) (by positivity)
            exact mul_le_mul (hC_entry i j) (hC_m u hu) (abs_nonneg _) (le_of_lt hC_coeff_pos)
        _ = ε := by field_simp)
    1 zero_lt_one
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨r_tol, hr_tol_pos, hr_tol⟩ := hev
  refine ⟨r_tol, hr_tol_pos, fun r hr => ?_⟩
  obtain ⟨roots_u, hinj_u, _, hok_u⟩ := hr_tol (by rwa [Real.dist_eq])
  refine ⟨fun q => expVec (roots_u q), expVec_injective.comp hinj_u, fun q => ?_⟩
  rw [isNondegenPosLaurentRoot_expVec_iff]
  exact ⟨fun i => congrFun (hok_u q).1 i, (hok_u q).2⟩

/-! ## Section 4: Stage 2a — `ON-0` Chart (`z = exp(s / (M - 1))`, `M → ∞`, `ε = 0`) -/

/-- Exact normalized last equation in the `ON-0` chart (`z = exp(s / (M - 1))`, `ε = 0`). -/
lemma switchPoly_ON0_identity {n : ℕ} (w_star : Fin n → ℤ) {d : ℕ} (hd : 1 ≤ d)
    {η : ℝ} (hη : 0 < η) {M : ℕ} (hM : 2 ≤ M) (x : Fin n → ℝ) (s : ℝ) :
    let z := Real.exp (s / ((M : ℝ) - 1))
    let D₀ := (-1 : ℝ) ^ (d - 1) * ∏ i ∈ Finset.Ico 1 d, (rVal η i) ^ M
    evalLaurent (switchPoly w_star d η M 0) (Fin.snoc x z) / (D₀ * z) =
      Real.exp s - evalLaurentMono w_star x +
      ∑ j ∈ Finset.Icc 2 d, (-1 : ℝ) ^ (j - 1) * Real.exp s *
        ∏ i ∈ Finset.Ico 1 j, (z / rVal η i) ^ M := by
  intro z D₀
  have hM1 : (0 : ℝ) < (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have hz_pos : 0 < z := Real.exp_pos _
  have hprod_ne : (∏ i ∈ Finset.Ico 1 d, (rVal η i) ^ M) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero M (rVal_pos hη i).ne')
  have hD₀_ne : D₀ ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) hprod_ne
  have hz_M1 : z ^ (M - 1) = Real.exp s := by
    dsimp [z]
    rw [← Real.exp_nat_mul]
    congr 1
    rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
    field_simp
  have hz_M : z ^ M = Real.exp s * z := by
    have hM_eq : M = (M - 1) + 1 := by omega
    conv_lhs => rw [hM_eq, pow_succ, hz_M1]
  rw [evalLaurent_switchPoly w_star d η hM 0 x z, sub_zero]
  have hsplit : Finset.Icc 1 d = insert 1 (Finset.Icc 2 d) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have h1_not : (1 : ℕ) ∉ Finset.Icc 2 d := by simp
  rw [hsplit, Finset.sum_insert h1_not]
  rw [add_div, add_div, Finset.sum_div]
  have hcStar_div : cStar d η M * (evalLaurentMono w_star x * z) / (D₀ * z) =
      -evalLaurentMono w_star x := by
    have hc : cStar d η M = -D₀ := by
      unfold cStar; dsimp [D₀]
      have hpow : (-1 : ℝ) ^ d = (-1 : ℝ) ^ (d - 1) * (-1 : ℝ) := by
        have hd_eq : d = (d - 1) + 1 := by omega
        conv_lhs => rw [hd_eq, pow_succ]
      rw [hpow]; ring
    rw [hc]
    field_simp
  have hc1_div : cZ d η M 1 * z ^ (1 * M) / (D₀ * z) = Real.exp s := by
    have hc1 : cZ d η M 1 = D₀ := rfl
    rw [hc1, one_mul, hz_M]
    field_simp
  have htail : ∀ j ∈ Finset.Icc 2 d,
      cZ d η M j * z ^ (j * M) / (D₀ * z) =
        (-1 : ℝ) ^ (j - 1) * Real.exp s * ∏ i ∈ Finset.Ico 1 j, (z / rVal η i) ^ M := by
    intro j hj
    have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjd : j ≤ d := (Finset.mem_Icc.mp hj).2
    have hprod_split : (∏ i ∈ Finset.Ico 1 d, (rVal η i) ^ M) =
        (∏ i ∈ Finset.Ico 1 j, (rVal η i) ^ M) * (∏ i ∈ Finset.Ico j d, (rVal η i) ^ M) :=
      (Finset.prod_Ico_consecutive (fun i => (rVal η i) ^ M) (by omega) hjd).symm
    have hsign : (-1 : ℝ) ^ (d - j) / (-1 : ℝ) ^ (d - 1) = (-1 : ℝ) ^ (j - 1) := by
      have hne : (-1 : ℝ) ^ (d - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      rw [div_eq_iff hne, ← pow_add]
      have hsum_exp : j - 1 + (d - 1) = d - j + 2 * (j - 1) := by omega
      rw [hsum_exp, pow_add, pow_mul]
      simp
    have hz_jM : z ^ (j * M) = Real.exp s * z * (z ^ M) ^ (j - 1) := by
      have hexp : j * M = M + (j - 1) * M := by
        have : j = 1 + (j - 1) := by omega
        calc j * M = (1 + (j - 1)) * M := by rw [← this]
          _ = M + (j - 1) * M := by ring
      rw [hexp, pow_add, mul_comm (j - 1) M, pow_mul, hz_M]
    have hpow_z : (z ^ M) ^ (j - 1) = ∏ _i ∈ Finset.Ico 1 j, z ^ M := by
      simp [Finset.prod_const, Nat.card_Ico]
    have hprod_div : (∏ i ∈ Finset.Ico 1 j, z ^ M) / (∏ i ∈ Finset.Ico 1 j, (rVal η i) ^ M) =
        ∏ i ∈ Finset.Ico 1 j, (z / rVal η i) ^ M := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl (fun i _ => (div_pow z (rVal η i) M).symm)
    have hp1_ne : (∏ i ∈ Finset.Ico 1 j, (rVal η i) ^ M) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero M (rVal_pos hη i).ne')
    have hp2_ne : (∏ i ∈ Finset.Ico j d, (rVal η i) ^ M) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero M (rVal_pos hη i).ne')
    have hneg_ne : (-1 : ℝ) ^ (d - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    unfold cZ
    dsimp only [D₀]
    rw [hprod_split, hz_jM, hpow_z, ← hprod_div, ← hsign]
    field_simp
  rw [hcStar_div, hc1_div, Finset.sum_congr rfl htail]
  ring

/-- Stage 2a: For `d ≥ 1` and `η > 0`, eventually for large `M`, `liftedSys d η M 0` has `R_on`
    distinct nondegenerate positive roots with `z ∈ (3/4, 1 + η/4)`. -/
lemma stage2_ON0_roots {n R_on : ℕ} (lsys : LaurentSystem n) (w_star : Fin n → ℤ)
    (roots_on : Fin R_on → (Fin n → ℝ))
    (hinj : Function.Injective roots_on)
    (hok : ∀ q, IsNondegenPosLaurentRoot lsys (roots_on q))
    {d : ℕ} (hd : 1 ≤ d) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ M : ℕ in atTop,
      ∃ roots : Fin R_on → (Fin (n + 1) → ℝ),
        Function.Injective roots ∧
        (∀ q, IsNondegenPosLaurentRoot (liftedSys lsys w_star d η M 0) (roots q)) ∧
        (∀ q, 3 / 4 < roots q (Fin.last n) ∧ roots q (Fin.last n) < 1 + η / 4) := by
  let u₀ : Fin R_on → (Fin n → ℝ) := fun q j => Real.log (roots_on q j)
  have hexp_u₀ : ∀ q, expVec (u₀ q) = roots_on q := by
    intro q; funext j; exact Real.exp_log ((hok q).1 j)
  let s₀ : Fin R_on → ℝ := fun q => Real.log (evalLaurentMono w_star (roots_on q))
  have hm_pos : ∀ q, 0 < evalLaurentMono w_star (roots_on q) :=
    fun q => Finset.prod_pos (fun j _ => zpow_pos ((hok q).1 j) _)
  have hexp_s₀ : ∀ q, Real.exp (s₀ q) = evalLaurentMono w_star (roots_on q) :=
    fun q => Real.exp_log (hm_pos q)
  let y₀ : Fin R_on → (Fin (n + 1) → ℝ) := fun q => Fin.snoc (u₀ q) (s₀ q)
  have hinj_y₀ : Function.Injective y₀ := by
    intro a b hab
    apply hinj
    rw [← hexp_u₀ a, ← hexp_u₀ b]
    congr 1; funext j
    simpa [y₀] using congrFun hab (Fin.castSucc j)
  -- Chart map G_M(y) for M ≥ 2
  let zVal : ℕ → (Fin (n + 1) → ℝ) → ℝ := fun M y => Real.exp (y (Fin.last n) / ((M : ℝ) - 1))
  let G : ℕ → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun M y =>
    Fin.snoc
      (fun i : Fin n =>
        evalLaurent (eraseMonoPoly w_star (lsys i)) (expVec (Fin.init y)) +
        zVal M y * (wCoeff w_star (lsys i) * evalLaurentMono w_star (expVec (Fin.init y))))
      (Real.exp (y (Fin.last n)) - evalLaurentMono w_star (expVec (Fin.init y)) +
        ∑ j ∈ Finset.Icc 2 d, (-1 : ℝ) ^ (j - 1) * Real.exp (y (Fin.last n)) *
          ∏ i ∈ Finset.Ico 1 j, (zVal M y / rVal η i) ^ M)
  let JG : ℕ → (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun M y =>
    Matrix.of (fun r c =>
      Fin.lastCases
        (Fin.lastCases
          (Real.exp (y (Fin.last n)) +
            ∑ j ∈ Finset.Icc 2 d, (-1 : ℝ) ^ (j - 1) *
              (1 + ((j - 1 : ℕ) : ℝ) * (M : ℝ) / ((M : ℝ) - 1)) * Real.exp (y (Fin.last n)) *
              ∏ i ∈ Finset.Ico 1 j, (zVal M y / rVal η i) ^ M)
          (fun j => -((w_star j : ℝ) * evalLaurentMono w_star (expVec (Fin.init y))))
          c)
        (fun i =>
          Fin.lastCases
            ((1 / ((M : ℝ) - 1)) * zVal M y *
              (wCoeff w_star (lsys i) * evalLaurentMono w_star (expVec (Fin.init y))))
            (fun j =>
              logDerivLaurent (eraseMonoPoly w_star (lsys i)) j (expVec (Fin.init y)) +
              zVal M y * (wCoeff w_star (lsys i) * (w_star j : ℝ) *
                evalLaurentMono w_star (expVec (Fin.init y))))
            c)
        r)
  let G₀ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun y =>
    Fin.snoc
      (fun i : Fin n => evalLaurent (lsys i) (expVec (Fin.init y)))
      (Real.exp (y (Fin.last n)) - evalLaurentMono w_star (expVec (Fin.init y)))
  let JG₀ : (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun y =>
    Matrix.of (fun r c =>
      Fin.lastCases
        (Fin.lastCases
          (Real.exp (y (Fin.last n)))
          (fun j => -((w_star j : ℝ) * evalLaurentMono w_star (expVec (Fin.init y))))
          c)
        (fun i =>
          Fin.lastCases
            0
            (fun j => logDerivLaurent (lsys i) j (expVec (Fin.init y)))
            c)
        r)
  -- Derivative of G M at any y (for M ≥ 2)
  have hderiv : ∀ M : ℕ, 2 ≤ M → ∀ y : Fin (n + 1) → ℝ,
      HasFDerivAt (G M) (mulVecCLM (JG M y)) y := by
    intro M hM y
    have hM1_ne : ((M : ℝ) - 1) ≠ 0 := by
      have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      linarith
    unfold mulVecCLM
    rw [hasFDerivAt_pi]
    intro r
    refine Fin.lastCases ?_ ?_ r
    · -- Last row derivative
      have hfun : (fun w => G M w (Fin.last n)) = fun w =>
          Real.exp (1 * w (Fin.last n)) - evalLaurentMono w_star (expVec (Fin.init w)) +
          ∑ j ∈ Finset.Icc 2 d,
            ((-1 : ℝ) ^ (j - 1) / ∏ i ∈ Finset.Ico 1 j, (rVal η i) ^ M) *
            Real.exp ((1 + ((j - 1 : ℕ) : ℝ) * (M : ℝ) / ((M : ℝ) - 1)) * w (Fin.last n)) := by
        funext w
        simp only [G, Fin.snoc_last, one_mul]
        congr 1
        refine Finset.sum_congr rfl (fun j hj => ?_)
        have hprod_z : (∏ i ∈ Finset.Ico 1 j, (zVal M w / rVal η i) ^ M) =
            (zVal M w ^ M) ^ (j - 1) / (∏ i ∈ Finset.Ico 1 j, (rVal η i) ^ M) := by
          have h1 : (∏ i ∈ Finset.Ico 1 j, (zVal M w / rVal η i) ^ M) =
              (∏ _i ∈ Finset.Ico 1 j, zVal M w ^ M) / (∏ i ∈ Finset.Ico 1 j, (rVal η i) ^ M) := by
            rw [← Finset.prod_div_distrib]
            refine Finset.prod_congr rfl (fun i _ => div_pow _ _ M)
          rw [h1, Finset.prod_const, Nat.card_Ico]
        have hexp_eq : Real.exp (w (Fin.last n)) * (zVal M w ^ M) ^ (j - 1) =
            Real.exp ((1 + ((j - 1 : ℕ) : ℝ) * (M : ℝ) / ((M : ℝ) - 1)) * w (Fin.last n)) := by
          dsimp [zVal]
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
          congr 1; ring
        rw [hprod_z]
        have : (-1 : ℝ) ^ (j - 1) * Real.exp (w (Fin.last n)) *
            ((zVal M w ^ M) ^ (j - 1) / ∏ i ∈ Finset.Ico 1 j, (rVal η i) ^ M) =
            ((-1 : ℝ) ^ (j - 1) / ∏ i ∈ Finset.Ico 1 j, (rVal η i) ^ M) *
            (Real.exp (w (Fin.last n)) * (zVal M w ^ M) ^ (j - 1)) := by ring
        rw [this, hexp_eq]
      rw [hfun]
      have hd1 := (hasFDerivAt_exp_last 1 y).sub (hasFDerivAt_evalLaurentMono_init w_star y)
      have hd2 := HasFDerivAt.fun_sum (u := Finset.Icc 2 d) (fun j _ =>
        (hasFDerivAt_exp_last (1 + ((j - 1 : ℕ) : ℝ) * (M : ℝ) / ((M : ℝ) - 1)) y).const_mul
          ((-1 : ℝ) ^ (j - 1) / ∏ i ∈ Finset.Ico 1 j, (rVal η i) ^ M))
      convert hd1.add hd2 using 1
      ext v
      simp only [JG, Matrix.of_apply, Fin.sum_univ_castSucc, Fin.snoc_last,
        Fin.lastCases_last, Fin.lastCases_castSucc, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_sum',
        Finset.sum_apply, projCoord_apply, smul_eq_mul, one_mul]
      have htail_eq : ∑ j ∈ Finset.Icc 2 d,
          ((-1 : ℝ) ^ (j - 1) / ∏ i ∈ Finset.Ico 1 j, (rVal η i) ^ M) *
            ((1 + ((j - 1 : ℕ) : ℝ) * (M : ℝ) / ((M : ℝ) - 1)) *
              Real.exp ((1 + ((j - 1 : ℕ) : ℝ) * (M : ℝ) / ((M : ℝ) - 1)) * y (Fin.last n)) *
              v (Fin.last n)) =
          (∑ j ∈ Finset.Icc 2 d, (-1 : ℝ) ^ (j - 1) *
            (1 + ((j - 1 : ℕ) : ℝ) * (M : ℝ) / ((M : ℝ) - 1)) * Real.exp (y (Fin.last n)) *
            ∏ i ∈ Finset.Ico 1 j, (zVal M y / rVal η i) ^ M) * v (Fin.last n) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        have hprod_z : (∏ i ∈ Finset.Ico 1 j, (zVal M y / rVal η i) ^ M) =
            (zVal M y ^ M) ^ (j - 1) / (∏ i ∈ Finset.Ico 1 j, (rVal η i) ^ M) := by
          have h1 : (∏ i ∈ Finset.Ico 1 j, (zVal M y / rVal η i) ^ M) =
              (∏ _i ∈ Finset.Ico 1 j, zVal M y ^ M) / (∏ i ∈ Finset.Ico 1 j, (rVal η i) ^ M) := by
            rw [← Finset.prod_div_distrib]
            refine Finset.prod_congr rfl (fun i _ => div_pow _ _ M)
          rw [h1, Finset.prod_const, Nat.card_Ico]
        have hexp_eq : Real.exp (y (Fin.last n)) * (zVal M y ^ M) ^ (j - 1) =
            Real.exp ((1 + ((j - 1 : ℕ) : ℝ) * (M : ℝ) / ((M : ℝ) - 1)) * y (Fin.last n)) := by
          dsimp [zVal]
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
          congr 1; ring
        rw [hprod_z, ← hexp_eq]; ring
      rw [htail_eq]
      simp only [neg_mul, Finset.sum_neg_distrib]
      ring
    · -- First n rows derivative
      intro i
      have hfun : (fun w => G M w (Fin.castSucc i)) = fun w =>
          evalLaurent (eraseMonoPoly w_star (lsys i)) (expVec (Fin.init w)) +
          Real.exp ((1 / ((M : ℝ) - 1)) * w (Fin.last n)) *
            (wCoeff w_star (lsys i) * evalLaurentMono w_star (expVec (Fin.init w))) := by
        funext w
        simp only [G, Fin.snoc_castSucc, zVal]
        congr 2; ring
      rw [hfun]
      have hd1 := hasFDerivAt_evalLaurent_init (eraseMonoPoly w_star (lsys i)) y
      have hd2a := hasFDerivAt_exp_last (1 / ((M : ℝ) - 1)) y
      have hd2b := (hasFDerivAt_evalLaurentMono_init w_star y).const_mul (wCoeff w_star (lsys i))
      have hd2 := hd2a.mul hd2b
      convert hd1.add hd2 using 1
      ext v
      have hz_eq : Real.exp ((1 / ((M : ℝ) - 1)) * y (Fin.last n)) = zVal M y := by
        dsimp [zVal]; congr 1; ring
      simp only [JG, Matrix.of_apply, Fin.sum_univ_castSucc,
        Fin.lastCases_castSucc, Fin.lastCases_last, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply,
        projCoord_apply, smul_eq_mul, hz_eq, Finset.mul_sum, add_mul, Finset.sum_add_distrib]
      simp_rw [mul_assoc]
      ring
  -- Uniform convergence of JG M to JG₀ on closedBall (y₀ q) 1
  have hJG_unif : ∀ q, ∀ ε > 0, ∀ᶠ M : ℕ in atTop,
      ∀ y ∈ Metric.closedBall (y₀ q) 1, ∀ r c, |JG M y r c - JG₀ y r c| ≤ ε := by
    intro q ε hε
    set S_max : ℝ := |s₀ q| + 1
    have hS_max : ∀ y ∈ Metric.closedBall (y₀ q) 1, |y (Fin.last n)| ≤ S_max := by
      intro y hy
      have hdist : |y (Fin.last n) - s₀ q| ≤ 1 := by
        have := norm_le_pi_norm (y - y₀ q) (Fin.last n)
        have hd : ‖y - y₀ q‖ ≤ 1 := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hy
        simpa [y₀, Real.norm_eq_abs] using this.trans hd
      have := abs_sub_abs_le_abs_sub (y (Fin.last n)) (s₀ q)
      linarith
    obtain ⟨C_m, hC_m_pos, hC_m⟩ :=
      exists_abs_bound_on_closedBall (continuous_evalLaurentMono_init w_star) (y₀ q) 1
    let C_w : ℝ := (∑ i : Fin n, |wCoeff w_star (lsys i)| *
      (1 + ∑ j : Fin n, |(w_star j : ℝ)|)) + 1
    have hC_w_pos : 0 < C_w := by
      have : 0 ≤ ∑ i : Fin n, |wCoeff w_star (lsys i)| * (1 + ∑ j : Fin n, |(w_star j : ℝ)|) :=
        Finset.sum_nonneg (fun _ _ => mul_nonneg (abs_nonneg _)
          (add_nonneg zero_le_one (Finset.sum_nonneg (fun _ _ => abs_nonneg _))))
      linarith
    have hC_wi : ∀ i : Fin n, |wCoeff w_star (lsys i)| ≤ C_w := by
      intro i
      have h1 : |wCoeff w_star (lsys i)| ≤ |wCoeff w_star (lsys i)| *
          (1 + ∑ j : Fin n, |(w_star j : ℝ)|) := by
        have hs : 0 ≤ ∑ j : Fin n, |(w_star j : ℝ)| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
        nlinarith [abs_nonneg (wCoeff w_star (lsys i))]
      have h2 := Finset.single_le_sum (f := fun r : Fin n =>
          |wCoeff w_star (lsys r)| * (1 + ∑ j : Fin n, |(w_star j : ℝ)|))
        (fun _ _ => mul_nonneg (abs_nonneg _)
          (add_nonneg zero_le_one (Finset.sum_nonneg (fun _ _ => abs_nonneg _))))
        (Finset.mem_univ i)
      linarith
    have hC_wij : ∀ i j : Fin n, |wCoeff w_star (lsys i) * (w_star j : ℝ)| ≤ C_w := by
      intro i j
      rw [abs_mul]
      have h1 : |(w_star j : ℝ)| ≤ 1 + ∑ s : Fin n, |(w_star s : ℝ)| := by
        have := Finset.single_le_sum (f := fun s : Fin n => |(w_star s : ℝ)|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
        linarith
      have h2 : |wCoeff w_star (lsys i)| * |(w_star j : ℝ)| ≤
          |wCoeff w_star (lsys i)| * (1 + ∑ s : Fin n, |(w_star s : ℝ)|) :=
        mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      have h3 := Finset.single_le_sum (f := fun r : Fin n =>
          |wCoeff w_star (lsys r)| * (1 + ∑ s : Fin n, |(w_star s : ℝ)|))
        (fun _ _ => mul_nonneg (abs_nonneg _)
          (add_nonneg zero_le_one (Finset.sum_nonneg (fun _ _ => abs_nonneg _))))
        (Finset.mem_univ i)
      linarith
    -- Ratio ρ = (1 + η/2) / (1 + η) < 1
    set ρ : ℝ := (1 + η / 2) / (1 + η)
    have hρ0 : 0 < ρ := by positivity
    have hρ1 : ρ < 1 := by rw [div_lt_one (by linarith)]; linarith
    -- Eventually zVal M y ≤ 1 + η/2 and |zVal M y - 1| is tiny and 1/(M-1) is tiny
    have hinvM : Tendsto (fun M : ℕ => S_max / ((M : ℝ) - 1)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hexp_pos : Tendsto (fun M : ℕ => Real.exp (S_max / ((M : ℝ) - 1))) atTop (nhds 1) := by
      simpa [Function.comp_def, Real.exp_zero] using Real.continuous_exp.continuousAt.tendsto.comp hinvM
    have hexp_neg : Tendsto (fun M : ℕ => Real.exp (-(S_max / ((M : ℝ) - 1)))) atTop (nhds 1) := by
      simpa [Function.comp_def, Real.exp_zero] using Real.continuous_exp.continuousAt.tendsto.comp hinvM.neg
    have h1 : ∀ᶠ M : ℕ in atTop, Real.exp (S_max / ((M : ℝ) - 1)) ≤ 1 + η / 2 :=
      (hexp_pos.eventually (gt_mem_nhds (by linarith : (1 : ℝ) < 1 + η / 2))).mono
        (fun _ h => le_of_lt h)
    set δ_z : ℝ := ε / (C_w * C_m)
    have hδ_z : 0 < δ_z := by positivity
    have h2 : ∀ᶠ M : ℕ in atTop,
        Real.exp (S_max / ((M : ℝ) - 1)) - 1 ≤ δ_z ∧
        1 - Real.exp (-(S_max / ((M : ℝ) - 1))) ≤ δ_z := by
      filter_upwards [hexp_pos.eventually (gt_mem_nhds (by linarith : (1 : ℝ) < 1 + δ_z)),
        hexp_neg.eventually (lt_mem_nhds (by linarith : 1 - δ_z < 1))] with M hp hn
      exact ⟨by linarith, by linarith⟩
    have h3 : ∀ᶠ M : ℕ in atTop,
        (1 / ((M : ℝ) - 1)) * (1 + η / 2) * C_w * C_m ≤ ε := by
      have ht : Tendsto (fun M : ℕ => (1 / ((M : ℝ) - 1)) * (1 + η / 2) * C_w * C_m) atTop (nhds 0) := by
        have hdiv : Tendsto (fun M : ℕ => (1 : ℝ) / ((M : ℝ) - 1)) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using ((hdiv.mul_const (1 + η / 2)).mul_const C_w).mul_const C_m
      exact (ht.eventually (gt_mem_nhds hε)).mono (fun _ h => le_of_lt h)
    have h4 : ∀ᶠ M : ℕ in atTop,
        ((d : ℝ) * (1 + 2 * (d : ℝ)) * Real.exp S_max) * ρ ^ M ≤ ε := by
      have ht : Tendsto (fun M : ℕ => ((d : ℝ) * (1 + 2 * (d : ℝ)) * Real.exp S_max) * ρ ^ M)
          atTop (nhds 0) := by
        simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hρ0) hρ1)
      exact (ht.eventually (gt_mem_nhds hε)).mono (fun _ h => le_of_lt h)
    filter_upwards [eventually_ge_atTop 2, h1, h2, h3, h4] with M hM hM_z hM_z1 hM_tr hM_tail
    have hM1_pos : (0 : ℝ) < (M : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      linarith
    have hM_ratio : (M : ℝ) / ((M : ℝ) - 1) ≤ 2 := by
      rw [div_le_iff₀ hM1_pos]
      have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      linarith
    intro y hy r c
    have hyS : |y (Fin.last n)| ≤ S_max := hS_max y hy
    have hz_upper : zVal M y ≤ Real.exp (S_max / ((M : ℝ) - 1)) := by
      dsimp [zVal]
      exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (le_abs_self _ |>.trans hyS) (le_of_lt hM1_pos))
    have hz_lower : Real.exp (-(S_max / ((M : ℝ) - 1))) ≤ zVal M y := by
      dsimp [zVal]
      refine Real.exp_le_exp.mpr ?_
      rw [← neg_div]
      exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp hyS).1]) (le_of_lt hM1_pos)
    have hz_abs_sub : |zVal M y - 1| ≤ δ_z := by
      rw [abs_le]; constructor <;> linarith [hM_z1.1, hM_z1.2]
    refine Fin.lastCases ?_ ?_ r
    · refine Fin.lastCases ?_ ?_ c
      · -- Bottom-right entry
        simp only [JG, JG₀, Matrix.of_apply, Fin.lastCases_last, add_sub_cancel_left]
        calc |∑ j ∈ Finset.Icc 2 d, (-1 : ℝ) ^ (j - 1) *
              (1 + ((j - 1 : ℕ) : ℝ) * (M : ℝ) / ((M : ℝ) - 1)) * Real.exp (y (Fin.last n)) *
              ∏ i ∈ Finset.Ico 1 j, (zVal M y / rVal η i) ^ M|
            ≤ ∑ j ∈ Finset.Icc 2 d, |(-1 : ℝ) ^ (j - 1) *
              (1 + ((j - 1 : ℕ) : ℝ) * (M : ℝ) / ((M : ℝ) - 1)) * Real.exp (y (Fin.last n)) *
              ∏ i ∈ Finset.Ico 1 j, (zVal M y / rVal η i) ^ M| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j ∈ Finset.Icc 2 d, (1 + 2 * (d : ℝ)) * Real.exp S_max * ρ ^ M := by
              refine Finset.sum_le_sum (fun j hj => ?_)
              have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
              have hjd : j ≤ d := (Finset.mem_Icc.mp hj).2
              rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
                abs_of_pos (Real.exp_pos _)]
              have hfac_nonneg : 0 ≤ 1 + ((j - 1 : ℕ) : ℝ) * (M : ℝ) / ((M : ℝ) - 1) := by positivity
              rw [abs_of_nonneg hfac_nonneg]
              have hfac_le : 1 + ((j - 1 : ℕ) : ℝ) * (M : ℝ) / ((M : ℝ) - 1) ≤ 1 + 2 * (d : ℝ) := by
                have hj_le : ((j - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : j - 1 ≤ d)
                have : ((j - 1 : ℕ) : ℝ) * ((M : ℝ) / ((M : ℝ) - 1)) ≤ (d : ℝ) * 2 :=
                  mul_le_mul hj_le hM_ratio (by positivity) (by positivity)
                linarith [show ((j - 1 : ℕ) : ℝ) * (M : ℝ) / ((M : ℝ) - 1) =
                  ((j - 1 : ℕ) : ℝ) * ((M : ℝ) / ((M : ℝ) - 1)) by ring]
              have hexp_le : Real.exp (y (Fin.last n)) ≤ Real.exp S_max :=
                Real.exp_le_exp.mpr ((le_abs_self _).trans hyS)
              have hprod_le : |∏ i ∈ Finset.Ico 1 j, (zVal M y / rVal η i) ^ M| ≤ ρ ^ M := by
                have hprod_nn : 0 ≤ ∏ i ∈ Finset.Ico 1 j, (zVal M y / rVal η i) ^ M :=
                  Finset.prod_nonneg (fun i _ => pow_nonneg
                    (div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (rVal_pos hη i))) M)
                rw [abs_of_nonneg hprod_nn]
                have h1in : 1 ∈ Finset.Ico 1 j := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
                rw [← Finset.mul_prod_erase _ _ h1in]
                have hterm1 : (zVal M y / rVal η 1) ^ M ≤ ρ ^ M := by
                  refine pow_le_pow_left₀ (div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (rVal_pos hη 1))) ?_ M
                  have h1 : zVal M y ≤ 1 + η / 2 := hz_upper.trans hM_z
                  have hr1 : rVal η 1 = 1 + η := by simp [rVal]
                  rw [hr1]; exact div_le_div_of_nonneg_right h1 (by linarith)
                have hrest : ∏ i ∈ (Finset.Ico 1 j).erase 1, (zVal M y / rVal η i) ^ M ≤ 1 := by
                  refine prod_le_one_of_nonneg (fun i _ => pow_nonneg
                    (div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (rVal_pos hη i))) M) (fun i hi => ?_)
                  have hi1 : 1 ≤ i := (Finset.mem_Ico.mp (Finset.mem_of_mem_erase hi)).1
                  have hri : 1 + η ≤ rVal η i := by
                    have := (rVal_strictMono hη).monotone hi1
                    simpa [rVal] using this
                  have hle1 : zVal M y / rVal η i ≤ 1 := by
                    rw [div_le_one (rVal_pos hη i)]
                    linarith [hz_upper.trans hM_z]
                  exact pow_le_one₀ (div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (rVal_pos hη i))) hle1
                calc (zVal M y / rVal η 1) ^ M *
                      ∏ i ∈ (Finset.Ico 1 j).erase 1, (zVal M y / rVal η i) ^ M
                    ≤ ρ ^ M * 1 := mul_le_mul hterm1 hrest
                      (Finset.prod_nonneg (fun i _ => pow_nonneg
                        (div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (rVal_pos hη i))) M))
                      (pow_nonneg (le_of_lt hρ0) M)
                  _ = ρ ^ M := mul_one _
              exact mul_le_mul (mul_le_mul hfac_le hexp_le (le_of_lt (Real.exp_pos _)) (by positivity))
                hprod_le (abs_nonneg _) (by positivity)
          _ ≤ ((d : ℝ) * (1 + 2 * (d : ℝ)) * Real.exp S_max) * ρ ^ M := by
              rw [Finset.sum_const, nsmul_eq_mul]
              have hcard : ((Finset.Icc 2 d).card : ℝ) ≤ (d : ℝ) := by
                have : (Finset.Icc 2 d).card ≤ d := by simp
                exact_mod_cast this
              have hnonneg : 0 ≤ (1 + 2 * (d : ℝ)) * Real.exp S_max * ρ ^ M := by positivity
              calc ((Finset.Icc 2 d).card : ℝ) * ((1 + 2 * (d : ℝ)) * Real.exp S_max * ρ ^ M)
                  ≤ (d : ℝ) * ((1 + 2 * (d : ℝ)) * Real.exp S_max * ρ ^ M) :=
                    mul_le_mul_of_nonneg_right hcard hnonneg
                _ = ((d : ℝ) * (1 + 2 * (d : ℝ)) * Real.exp S_max) * ρ ^ M := by ring
          _ ≤ ε := hM_tail
      · -- Bottom-left entry: identical!
        intro j
        simp only [JG, JG₀, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc,
          sub_self, abs_zero]
        exact le_of_lt hε
    · intro i
      refine Fin.lastCases ?_ ?_ c
      · -- Top-right entry
        simp only [JG, JG₀, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last, sub_zero]
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hM1_pos),
          abs_of_pos (Real.exp_pos _)]
        have hz_le : zVal M y ≤ 1 + η / 2 := hz_upper.trans hM_z
        calc (1 / ((M : ℝ) - 1)) * zVal M y *
              (|wCoeff w_star (lsys i)| * |evalLaurentMono w_star (expVec (Fin.init y))|)
            ≤ (1 / ((M : ℝ) - 1)) * (1 + η / 2) * (C_w * C_m) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hz_le (by positivity))
                (mul_le_mul (hC_wi i) (hC_m y hy) (abs_nonneg _) (le_of_lt hC_w_pos))
                (by positivity) (by positivity)
          _ = (1 / ((M : ℝ) - 1)) * (1 + η / 2) * C_w * C_m := by ring
          _ ≤ ε := hM_tr
      · -- Top-left entry
        intro j
        simp only [JG, JG₀, Matrix.of_apply, Fin.lastCases_castSucc]
        rw [logDerivLaurent_split_w w_star (lsys i) j (expVec (Fin.init y))]
        have hdiff : logDerivLaurent (eraseMonoPoly w_star (lsys i)) j (expVec (Fin.init y)) +
            zVal M y * (wCoeff w_star (lsys i) * (w_star j : ℝ) * evalLaurentMono w_star (expVec (Fin.init y))) -
            (logDerivLaurent (eraseMonoPoly w_star (lsys i)) j (expVec (Fin.init y)) +
            wCoeff w_star (lsys i) * (w_star j : ℝ) * evalLaurentMono w_star (expVec (Fin.init y))) =
            (zVal M y - 1) * (wCoeff w_star (lsys i) * (w_star j : ℝ) *
              evalLaurentMono w_star (expVec (Fin.init y))) := by ring
        rw [hdiff, abs_mul, abs_mul]
        calc |zVal M y - 1| * (|wCoeff w_star (lsys i) * (w_star j : ℝ)| *
              |evalLaurentMono w_star (expVec (Fin.init y))|)
            ≤ δ_z * (C_w * C_m) := by
              refine mul_le_mul hz_abs_sub
                (mul_le_mul (hC_wij i j) (hC_m y hy) (abs_nonneg _) (le_of_lt hC_w_pos))
                (by positivity) (le_of_lt hδ_z)
          _ = ε := by dsimp [δ_z]; field_simp
  -- Apply exists_roots_near_of_c1_limit
  have hev := exists_roots_near_of_c1_limit (l := atTop) G JG G₀ JG₀ y₀ hinj_y₀
    (fun q => by
      funext r
      refine Fin.lastCases ?_ ?_ r
      · simp [G₀, y₀, hexp_u₀ q, hexp_s₀ q]
      · intro i
        have hinit : Fin.init (y₀ q) = u₀ q := by funext j; simp [y₀, Fin.init]
        simpa [G₀, hinit, hexp_u₀ q] using (hok q).2.1 i)
    (fun q => by
      refine lower_block_tri_ker_trivial (JG₀ (y₀ q)) ?_ (fun i => by simp [JG₀])
        (by simp [JG₀, (Real.exp_pos _).ne'])
      intro v hv
      have hinit : Fin.init (y₀ q) = u₀ q := by funext j; simp [y₀, Fin.init]
      exact (hok q).2.2 v (fun i => by
        simpa [JG₀, hinit, hexp_u₀ q] using hv i))
    (fun q r c => by
      refine Fin.lastCases ?_ ?_ r
      · refine Fin.lastCases ?_ ?_ c
        · simp only [JG₀, Matrix.of_apply, Fin.lastCases_last]
          exact (Real.continuous_exp.comp (continuous_apply (Fin.last n))).continuousAt
        · intro j
          simp only [JG₀, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc]
          exact (continuous_const.mul (continuous_evalLaurentMono_init w_star)).neg.continuousAt
      · intro i
        refine Fin.lastCases ?_ ?_ c
        · simp only [JG₀, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last]
          exact continuousAt_const
        · intro j
          simp only [JG₀, Matrix.of_apply, Fin.lastCases_castSucc]
          exact (continuous_logDerivLaurent_init (lsys i) j).continuousAt)
    1 zero_lt_one
    (fun _ => (eventually_ge_atTop 2).mono (fun M hM y _ => hderiv M hM y))
    (fun q => by
      rw [tendsto_pi_nhds]
      intro r
      have hinit : Fin.init (y₀ q) = u₀ q := by funext j; simp [y₀, Fin.init]
      have hz_t : Tendsto (fun M : ℕ => zVal M (y₀ q)) atTop (nhds 1) := by
        have hdiv : Tendsto (fun M : ℕ => y₀ q (Fin.last n) / ((M : ℝ) - 1)) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [Function.comp_def, zVal, Real.exp_zero] using Real.continuous_exp.continuousAt.tendsto.comp hdiv
      refine Fin.lastCases ?_ ?_ r
      · simp only [G, G₀, Fin.snoc_last]
        have htail : Tendsto (fun M : ℕ => ∑ j ∈ Finset.Icc 2 d,
            (-1 : ℝ) ^ (j - 1) * Real.exp (y₀ q (Fin.last n)) *
              ∏ i ∈ Finset.Ico 1 j, (zVal M (y₀ q) / rVal η i) ^ M) atTop (nhds 0) := by
          refine tendsto_finset_sum_zero (fun j hj => ?_)
          have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
          have h1in : 1 ∈ Finset.Ico 1 j := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
          have hprod0 : Tendsto (fun M : ℕ => ∏ i ∈ Finset.Ico 1 j, (zVal M (y₀ q) / rVal η i) ^ M)
              atTop (nhds 0) := by
            set ρ : ℝ := (1 + η / 2) / (1 + η)
            have hρ0 : 0 < ρ := by positivity
            have hρ1 : ρ < 1 := by rw [div_lt_one (by linarith)]; linarith
            refine squeeze_zero'
              (Eventually.of_forall (fun M => Finset.prod_nonneg (fun i _ => pow_nonneg
                (div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (rVal_pos hη i))) M)))
              ((hz_t.eventually (gt_mem_nhds (by linarith : (1 : ℝ) < 1 + η / 2))).mono (fun M hM => by
                rw [← Finset.mul_prod_erase _ _ h1in]
                have hterm1 : (zVal M (y₀ q) / rVal η 1) ^ M ≤ ρ ^ M := by
                  refine pow_le_pow_left₀ (div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (rVal_pos hη 1))) ?_ M
                  have hr1 : rVal η 1 = 1 + η := by simp [rVal]
                  rw [hr1]; exact div_le_div_of_nonneg_right (le_of_lt hM) (by linarith)
                have hrest : ∏ i ∈ (Finset.Ico 1 j).erase 1, (zVal M (y₀ q) / rVal η i) ^ M ≤ 1 := by
                  refine prod_le_one_of_nonneg (fun i _ => pow_nonneg
                    (div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (rVal_pos hη i))) M) (fun i hi => ?_)
                  have hi1 : 1 ≤ i := (Finset.mem_Ico.mp (Finset.mem_of_mem_erase hi)).1
                  have hri : 1 + η ≤ rVal η i := by
                    simpa [rVal] using (rVal_strictMono hη).monotone hi1
                  exact pow_le_one₀ (div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (rVal_pos hη i)))
                    ((div_le_one (rVal_pos hη i)).mpr (by linarith))
                calc (zVal M (y₀ q) / rVal η 1) ^ M *
                      ∏ i ∈ (Finset.Ico 1 j).erase 1, (zVal M (y₀ q) / rVal η i) ^ M
                    ≤ ρ ^ M * 1 := mul_le_mul hterm1 hrest
                      (Finset.prod_nonneg (fun i _ => pow_nonneg
                        (div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (rVal_pos hη i))) M))
                      (pow_nonneg (le_of_lt hρ0) M)
                  _ = ρ ^ M := mul_one _))
              (tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hρ0) hρ1)
          simpa using tendsto_const_nhds.mul hprod0
        simpa using tendsto_const_nhds.add htail
      · intro i
        simp only [G, G₀, Fin.snoc_castSucc]
        rw [evalLaurent_split_w w_star (lsys i) (expVec (Fin.init (y₀ q)))]
        simpa using tendsto_const_nhds.add (hz_t.mul tendsto_const_nhds))
    hJG_unif 1 zero_lt_one
  -- Also ensure zVal M (roots_y q) ∈ (3/4, 1 + η/4) for large M
  have hS_all : ∀ q : Fin R_on, ∀ᶠ M : ℕ in atTop,
      3 / 4 < Real.exp (-(|s₀ q| + 1) / ((M : ℝ) - 1)) ∧
      Real.exp ((|s₀ q| + 1) / ((M : ℝ) - 1)) < 1 + η / 4 := by
    intro q
    have hdiv : Tendsto (fun M : ℕ => (|s₀ q| + 1) / ((M : ℝ) - 1)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hp : Tendsto (fun M : ℕ => Real.exp ((|s₀ q| + 1) / ((M : ℝ) - 1))) atTop (nhds 1) := by
      simpa [Function.comp_def, Real.exp_zero] using Real.continuous_exp.continuousAt.tendsto.comp hdiv
    have hn : Tendsto (fun M : ℕ => Real.exp (-(|s₀ q| + 1) / ((M : ℝ) - 1))) atTop (nhds 1) := by
      have hfun : (fun M : ℕ => Real.exp (-(|s₀ q| + 1) / ((M : ℝ) - 1))) =
          fun M : ℕ => Real.exp (-((|s₀ q| + 1) / ((M : ℝ) - 1))) := by funext M; rw [neg_div]
      rw [hfun]
      simpa [Function.comp_def, Real.exp_zero] using Real.continuous_exp.continuousAt.tendsto.comp hdiv.neg
    filter_upwards [hn.eventually (lt_mem_nhds (by norm_num : (3 : ℝ) / 4 < 1)),
      hp.eventually (gt_mem_nhds (by linarith : (1 : ℝ) < 1 + η / 4))] with M h1 h2
    exact ⟨h1, h2⟩
  filter_upwards [eventually_ge_atTop 2, hev, Filter.eventually_all.mpr hS_all] with M hM hM_roots hM_bnd
  obtain ⟨roots_y, hinj_y, hball_y, hok_y⟩ := hM_roots
  have hM1_pos : (0 : ℝ) < (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  let mapRoot : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) :=
    fun y => Fin.snoc (expVec (Fin.init y)) (zVal M y)
  have hmap_inj : Function.Injective mapRoot := by
    intro a b hab
    funext k
    refine Fin.lastCases ?_ ?_ k
    · have hl := congrFun hab (Fin.last n)
      simp only [mapRoot, Fin.snoc_last, zVal] at hl
      have := Real.exp_injective hl
      exact (div_left_inj' hM1_pos.ne').mp this
    · intro i
      have hi := congrFun hab (Fin.castSucc i)
      simp only [mapRoot, Fin.snoc_castSucc, expVec, Fin.init] at hi
      exact Real.exp_injective hi
  refine ⟨fun q => mapRoot (roots_y q), hmap_inj.comp hinj_y, ?_, ?_⟩
  · intro q
    set y := roots_y q
    set x := expVec (Fin.init y)
    set z := zVal M y
    have hGy := (hok_y q).1
    have hJGy := (hok_y q).2
    have hD₀_ne : (-1 : ℝ) ^ (d - 1) * ∏ i ∈ Finset.Ico 1 d, (rVal η i) ^ M ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num))
        (Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero M (rVal_pos hη i).ne'))
    have hz_pos : 0 < z := Real.exp_pos _
    have hsw_zero : evalLaurent (switchPoly w_star d η M 0) (Fin.snoc x z) = 0 := by
      have hlast0 : G M y (Fin.last n) = 0 := congrFun hGy (Fin.last n)
      have hid := switchPoly_ON0_identity w_star hd hη hM x (y (Fin.last n))
      have hEq : evalLaurent (switchPoly w_star d η M 0) (Fin.snoc x z) /
          (((-1 : ℝ) ^ (d - 1) * ∏ i ∈ Finset.Ico 1 d, (rVal η i) ^ M) * z) = G M y (Fin.last n) := by
        simpa only [G, Fin.snoc_last, zVal, x, z] using hid
      rw [← hEq] at hlast0
      exact (div_eq_zero_iff.mp hlast0).resolve_right (mul_ne_zero hD₀_ne hz_pos.ne')
    refine ⟨fun k => Fin.lastCases (motive := fun k => 0 < mapRoot y k)
      (by simpa [mapRoot, z] using hz_pos) (fun i => by simp [mapRoot, expVec_pos]) k, ?_, ?_⟩
    · intro idx
      refine Fin.lastCases ?_ ?_ idx
      · simpa [liftedSys, mapRoot, x, z] using hsw_zero
      · intro i
        have hi := congrFun hGy (Fin.castSucc i)
        simpa [liftedSys, mapRoot, G, evalLaurent_liftEq, x, z] using hi
    · -- Nondegeneracy: pull back kernel vector through chart scaling!
      intro v hv
      -- Scale last coordinate by (M - 1) to match chart coordinates (u, s) where log z = s / (M - 1)
      let w : Fin (n + 1) → ℝ := Fin.snoc (Fin.init v) (((M : ℝ) - 1) * v (Fin.last n))
      have hw0 : (JG M y).mulVec w = 0 := by
        -- Compare JG M y with fderiv of (y ↦ G M y) = chain rule of liftedSys at mapRoot y!
        have hlink : ∀ r : Fin (n + 1), ((JG M y).mulVec w) r = 0 := by
          intro r
          refine Fin.lastCases ?_ ?_ r
          · -- Last row of JG M y applied to w equals
            -- (1 / (D₀ * z)) * ∑ k, logDerivLaurent (switchPoly) k (snoc x z) * v k
            -- minus (1 / (D₀ * z)) * 0!
            -- Verify directly via HasFDerivAt of (u, s) ↦ evalLaurent switchPoly / (D₀ * z)!
            set D₀ : ℝ := (-1 : ℝ) ^ (d - 1) * ∏ i ∈ Finset.Ico 1 d, (rVal η i) ^ M
            have hchain : HasFDerivAt
                (fun y' : Fin (n + 1) → ℝ =>
                  evalLaurent (switchPoly w_star d η M 0) (Fin.snoc (expVec (Fin.init y')) (zVal M y')) *
                  ((1 / D₀) * Real.exp (-(1 / ((M : ℝ) - 1)) * y' (Fin.last n))))
                ((projCoord (Fin.last n)).comp (mulVecCLM (JG M y))) y := by
              have hEq : (fun y' : Fin (n + 1) → ℝ =>
                  evalLaurent (switchPoly w_star d η M 0) (Fin.snoc (expVec (Fin.init y')) (zVal M y')) *
                  ((1 / D₀) * Real.exp (-(1 / ((M : ℝ) - 1)) * y' (Fin.last n)))) =
                  fun y' => G M y' (Fin.last n) := by
                funext y'
                have hid := switchPoly_ON0_identity w_star hd hη hM (expVec (Fin.init y')) (y' (Fin.last n))
                have hexp_inv : Real.exp (-(1 / ((M : ℝ) - 1)) * y' (Fin.last n)) = (zVal M y')⁻¹ := by
                  dsimp [zVal]; rw [← Real.exp_neg]; congr 1; ring
                rw [hexp_inv]
                have hdiv_eq : evalLaurent (switchPoly w_star d η M 0)
                      (Fin.snoc (expVec (Fin.init y')) (zVal M y')) * (1 / D₀ * (zVal M y')⁻¹) =
                    evalLaurent (switchPoly w_star d η M 0)
                      (Fin.snoc (expVec (Fin.init y')) (zVal M y')) / (D₀ * zVal M y') := by
                  field_simp [hD₀_ne, (Real.exp_pos _).ne']
                rw [hdiv_eq]
                simpa only [G, Fin.snoc_last, zVal, D₀] using hid
              rw [hEq]
              exact (projCoord (Fin.last n)).hasFDerivAt.comp y (hderiv M hM y)
            let φ : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
              ContinuousLinearMap.pi (fun k =>
                Fin.lastCases
                  ((1 / ((M : ℝ) - 1)) • projCoord (Fin.last n))
                  (fun i => projCoord (Fin.castSucc i))
                  k)
            have hφ_exp : ∀ y' : Fin (n + 1) → ℝ,
                expVec (φ y') = Fin.snoc (expVec (Fin.init y')) (zVal M y') := by
              intro y'; funext k
              refine Fin.lastCases ?_ ?_ k
              · simp only [expVec, φ, zVal, ContinuousLinearMap.pi_apply, Fin.lastCases_last,
                  ContinuousLinearMap.smul_apply, projCoord_apply, smul_eq_mul, Fin.snoc_last]
                congr 1; ring
              · intro i; simp [expVec, φ, Fin.init]
            have hsw_fderiv : HasFDerivAt
                (fun y' => evalLaurent (switchPoly w_star d η M 0)
                  (Fin.snoc (expVec (Fin.init y')) (zVal M y')))
                ((∑ k : Fin (n + 1),
                    (logDerivLaurent (switchPoly w_star d η M 0) k (Fin.snoc x z)) •
                      projCoord k).comp φ) y := by
              have hrew : (fun y' => evalLaurent (switchPoly w_star d η M 0)
                  (Fin.snoc (expVec (Fin.init y')) (zVal M y'))) =
                  (fun u' => evalLaurent (switchPoly w_star d η M 0) (expVec u')) ∘ φ := by
                funext y'; simp [hφ_exp]
              rw [hrew]
              have h1 := hasFDerivAt_evalLaurent_expVec (switchPoly w_star d η M 0) (φ y)
              rw [hφ_exp y] at h1
              exact h1.comp y φ.hasFDerivAt
            have hinv_fderiv := (hasFDerivAt_exp_last (-(1 / ((M : ℝ) - 1))) y).const_mul (1 / D₀)
            have hmul_fd := hsw_fderiv.mul hinv_fderiv
            have huniq := hchain.unique hmul_fd
            have happly := congrArg (fun L => L w) huniq
            simp only [ContinuousLinearMap.comp_apply, projCoord_apply, mulVecCLM_apply,
              ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
              ContinuousLinearMap.coe_sum', Finset.sum_apply, smul_eq_mul,
              hsw_zero, zero_mul, zero_add] at happly
            have hφw : φ w = v := by
              funext k; refine Fin.lastCases ?_ ?_ k
              · simp only [φ, w, ContinuousLinearMap.pi_apply, Fin.lastCases_last,
                  ContinuousLinearMap.smul_apply, projCoord_apply, smul_eq_mul,
                  Fin.snoc_last]
                field_simp [hM1_pos.ne']
              · intro i; simp [φ, w, Fin.init]
            rw [hφw] at happly
            have hvl := hv (Fin.last n)
            simp only [liftedSys, Fin.snoc_last, mapRoot] at hvl
            change (JG M y).mulVec w (Fin.last n) = 0
            rw [happly, hvl, mul_zero]
            change evalLaurent (switchPoly w_star d η M 0) (Fin.snoc x z) * _ + 0 = 0
            rw [hsw_zero, zero_mul, zero_add]
          · intro i
            have hi := hv (Fin.castSucc i)
            simp only [liftedSys, Fin.snoc_castSucc, mapRoot, x, z] at hi
            rw [Fin.sum_univ_castSucc] at hi
            simp only [JG, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_castSucc,
              Fin.lastCases_castSucc, Fin.lastCases_last, w, Fin.snoc_castSucc, Fin.snoc_last,
              Fin.init]
            have hterm_eq : ∀ j : Fin n,
                (logDerivLaurent (eraseMonoPoly w_star (lsys i)) j x +
                  z * (wCoeff w_star (lsys i) * (w_star j : ℝ) * evalLaurentMono w_star x)) *
                  v (Fin.castSucc j) =
                logDerivLaurent (liftEq w_star (lsys i)) (Fin.castSucc j) (Fin.snoc x z) *
                  v (Fin.castSucc j) := by
              intro j; rw [logDerivLaurent_liftEq_castSucc]
            have hlast_eq : (1 / ((M : ℝ) - 1)) * z *
                  (wCoeff w_star (lsys i) * evalLaurentMono w_star x) *
                  (((M : ℝ) - 1) * v (Fin.last n)) =
                logDerivLaurent (liftEq w_star (lsys i)) (Fin.last n) (Fin.snoc x z) *
                  v (Fin.last n) := by
              rw [logDerivLaurent_liftEq_last]
              field_simp [hM1_pos.ne']
            rw [Finset.sum_congr rfl (fun j _ => hterm_eq j), hlast_eq]
            exact hi
        funext r; exact hlink r
      have hw_zero : w = 0 := hJGy w hw0
      funext k
      refine Fin.lastCases ?_ ?_ k
      · have hl : ((M : ℝ) - 1) * v (Fin.last n) = 0 := by
          simpa [w] using congrFun hw_zero (Fin.last n)
        exact (mul_eq_zero.mp hl).resolve_left hM1_pos.ne'
      · intro i; simpa [w, Fin.init] using congrFun hw_zero (Fin.castSucc i)
  · intro q
    have hdist : |roots_y q (Fin.last n) - s₀ q| ≤ 1 := by
      have := norm_le_pi_norm (roots_y q - y₀ q) (Fin.last n)
      have hd : ‖roots_y q - y₀ q‖ ≤ 1 := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp (hball_y q)
      simpa [y₀, Real.norm_eq_abs] using this.trans hd
    have hy_le : roots_y q (Fin.last n) ≤ |s₀ q| + 1 := by
      linarith [(abs_le.mp hdist).2, le_abs_self (s₀ q)]
    have hy_ge : -(|s₀ q| + 1) ≤ roots_y q (Fin.last n) := by
      linarith [(abs_le.mp hdist).1, neg_abs_le (s₀ q)]
    simp only [mapRoot, Fin.snoc_last, zVal]
    constructor
    · exact lt_of_lt_of_le (hM_bnd q).1
        (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hy_ge (le_of_lt hM1_pos)))
    · exact lt_of_le_of_lt
        (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hy_le (le_of_lt hM1_pos)))
        (hM_bnd q).2

/-! ## Section 5: Stage 2b — `ON-q` Chart (`1 ≤ q < d`, `z = r_q * exp(s / M)`, `M → ∞`, `ε = 0`) -/

/-- Exact normalized last equation in the `ON-q` chart (`1 ≤ q < d`, `z = r_q * exp(s / M)`, `ε = 0`). -/
lemma switchPoly_ONq_identity {n : ℕ} (w_star : Fin n → ℤ) {d q : ℕ}
    (hq1 : 1 ≤ q) (hqd : q < d) {η : ℝ} (hη : 0 < η) {M : ℕ} (hM : 2 ≤ M)
    (x : Fin n → ℝ) (s : ℝ) :
    let rq := rVal η q
    let z := rq * Real.exp (s / (M : ℝ))
    let Dq := (-1 : ℝ) ^ (d - q - 1) * (∏ i ∈ Finset.Ico q d, (rVal η i) ^ M) * rq ^ (q * M)
    evalLaurent (switchPoly w_star d η M 0) (Fin.snoc x z) / Dq =
      Real.exp (((q + 1 : ℕ) : ℝ) * s) - Real.exp ((q : ℝ) * s) +
      (-1 : ℝ) ^ (q + 1) * evalLaurentMono w_star x * z * (1 / rq) ^ M *
        (∏ i ∈ Finset.Ico 1 q, (rVal η i / rq) ^ M) +
      (∑ j ∈ Finset.Icc 1 (q - 1), (-1 : ℝ) ^ (q + 1 - j) * Real.exp ((j : ℝ) * s) *
        ∏ i ∈ Finset.Ico j q, (rVal η i / rq) ^ M) +
      (∑ j ∈ Finset.Icc (q + 2) d, (-1 : ℝ) ^ (j - q - 1) * Real.exp ((j : ℝ) * s) *
        ∏ i ∈ Finset.Ico (q + 1) j, (rq / rVal η i) ^ M) := by
  intro rq z Dq
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hrq_pos : 0 < rq := rVal_pos hη q
  have hprod_ne : (∏ i ∈ Finset.Ico q d, (rVal η i) ^ M) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero M (rVal_pos hη i).ne')
  have hDq_ne : Dq ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hprod_ne)
      (pow_ne_zero _ hrq_pos.ne')
  have hz_jM : ∀ j : ℕ, z ^ (j * M) = rq ^ (j * M) * Real.exp ((j : ℝ) * s) := by
    intro j
    dsimp [z]
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    push_cast; field_simp
  rw [evalLaurent_switchPoly w_star d η hM 0 x z, sub_zero, add_div]
  -- Split Icc 1 d into Icc 1 (q-1), {q}, {q+1}, Icc (q+2) d
  have hsplit_sum : ∑ j ∈ Finset.Icc 1 d, cZ d η M j * z ^ (j * M) =
      (∑ j ∈ Finset.Icc 1 (q - 1), cZ d η M j * z ^ (j * M)) +
      cZ d η M q * z ^ (q * M) +
      cZ d η M (q + 1) * z ^ ((q + 1) * M) +
      (∑ j ∈ Finset.Icc (q + 2) d, cZ d η M j * z ^ (j * M)) := by
    have hdisj1 : Disjoint (Finset.Icc 1 (q - 1)) {q} := by
      simp [Finset.disjoint_singleton_right]; omega
    have hdisj2 : Disjoint (Finset.Icc 1 (q - 1) ∪ {q}) {q + 1} := by
      simp [Finset.disjoint_singleton_right]
    have hdisj3 : Disjoint (Finset.Icc 1 (q - 1) ∪ {q} ∪ {q + 1}) (Finset.Icc (q + 2) d) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton] at hj1 hj2
      omega
    have hunion : Finset.Icc 1 d =
        Finset.Icc 1 (q - 1) ∪ {q} ∪ {q + 1} ∪ Finset.Icc (q + 2) d := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]
      omega
    rw [hunion, Finset.sum_union hdisj3, Finset.sum_union hdisj2, Finset.sum_union hdisj1,
      Finset.sum_singleton, Finset.sum_singleton]
  rw [hsplit_sum, add_div, add_div, add_div, Finset.sum_div, Finset.sum_div]
  -- 1. Term j = q + 1
  have hterm_q1 : cZ d η M (q + 1) * z ^ ((q + 1) * M) / Dq = Real.exp (((q + 1 : ℕ) : ℝ) * s) := by
    rw [hz_jM (q + 1)]
    have hIco : Finset.Ico q d = insert q (Finset.Ico (q + 1) d) := by
      ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnotmem : q ∉ Finset.Ico (q + 1) d := by simp
    have hpow_rq : rq ^ ((q + 1) * M) = rq ^ M * rq ^ (q * M) := by
      rw [← pow_add]; congr 1; ring
    have hsub_eq : d - (q + 1) = d - q - 1 := by omega
    unfold cZ; dsimp only [Dq]
    rw [hIco, Finset.prod_insert hnotmem, hpow_rq, hsub_eq]
    have hp_ne : (∏ i ∈ Finset.Ico (q + 1) d, (rVal η i) ^ M) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero M (rVal_pos hη i).ne')
    have hneg_ne : (-1 : ℝ) ^ (d - q - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hr1_ne : rq ^ M ≠ 0 := pow_ne_zero _ hrq_pos.ne'
    have hr2_ne : rq ^ (q * M) ≠ 0 := pow_ne_zero _ hrq_pos.ne'
    change ((-1 : ℝ) ^ (d - q - 1) * ∏ i ∈ Finset.Ico (q + 1) d, rVal η i ^ M) *
      (rq ^ M * rq ^ (q * M) * Real.exp (((q + 1 : ℕ) : ℝ) * s)) /
      ((-1 : ℝ) ^ (d - q - 1) * (rq ^ M * ∏ i ∈ Finset.Ico (q + 1) d, rVal η i ^ M) * rq ^ (q * M)) = _
    field_simp
  -- 2. Term j = q
  have hterm_q : cZ d η M q * z ^ (q * M) / Dq = -Real.exp ((q : ℝ) * s) := by
    rw [hz_jM q]
    have hpow_neg : (-1 : ℝ) ^ (d - q) = -((-1 : ℝ) ^ (d - q - 1)) := by
      have hsub_eq : d - q = (d - q - 1) + 1 := by omega
      conv_lhs => rw [hsub_eq, pow_succ]
      ring
    unfold cZ; dsimp only [Dq]
    rw [hpow_neg]
    have hneg_ne : (-1 : ℝ) ^ (d - q - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hr2_ne : rq ^ (q * M) ≠ 0 := pow_ne_zero _ hrq_pos.ne'
    field_simp
  -- 3. cStar term
  have hterm_star : cStar d η M * (evalLaurentMono w_star x * z) / Dq =
      (-1 : ℝ) ^ (q + 1) * evalLaurentMono w_star x * z * (1 / rq) ^ M *
        (∏ i ∈ Finset.Ico 1 q, (rVal η i / rq) ^ M) := by
    have hprod_split : (∏ i ∈ Finset.Ico 1 d, (rVal η i) ^ M) =
        (∏ i ∈ Finset.Ico 1 q, (rVal η i) ^ M) * (∏ i ∈ Finset.Ico q d, (rVal η i) ^ M) :=
      (Finset.prod_Ico_consecutive (fun i => (rVal η i) ^ M) hq1 (le_of_lt hqd)).symm
    have hsign : (-1 : ℝ) ^ d / (-1 : ℝ) ^ (d - q - 1) = (-1 : ℝ) ^ (q + 1) := by
      have hne : (-1 : ℝ) ^ (d - q - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      rw [div_eq_iff hne, ← pow_add]
      congr 1; omega
    have hrq_split : rq ^ (q * M) = rq ^ M * ∏ _i ∈ Finset.Ico 1 q, rq ^ M := by
      rw [Finset.prod_const, Nat.card_Ico, ← pow_mul, ← pow_add]
      congr 1
      have : q = 1 + (q - 1) := by omega
      calc q * M = (1 + (q - 1)) * M := by rw [← this]
        _ = M + M * (q - 1) := by ring
    have hprod_div : (∏ i ∈ Finset.Ico 1 q, (rVal η i) ^ M) / (∏ _i ∈ Finset.Ico 1 q, rq ^ M) =
        ∏ i ∈ Finset.Ico 1 q, (rVal η i / rq) ^ M := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl (fun i _ => (div_pow (rVal η i) rq M).symm)
    unfold cStar; dsimp only [Dq]
    rw [hprod_split, hrq_split, ← hprod_div, ← hsign, one_div, inv_pow]
    have hneg_ne : (-1 : ℝ) ^ (d - q - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hr1_ne : rq ^ M ≠ 0 := pow_ne_zero _ hrq_pos.ne'
    have hrp_ne : (∏ _i ∈ Finset.Ico 1 q, rq ^ M) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun _ _ => pow_ne_zero _ hrq_pos.ne')
    field_simp
  -- 4. Terms j < q
  have hterm_low : ∀ j ∈ Finset.Icc 1 (q - 1),
      cZ d η M j * z ^ (j * M) / Dq =
        (-1 : ℝ) ^ (q + 1 - j) * Real.exp ((j : ℝ) * s) *
          ∏ i ∈ Finset.Ico j q, (rVal η i / rq) ^ M := by
    intro j hj
    have hjq : j ≤ q - 1 := (Finset.mem_Icc.mp hj).2
    rw [hz_jM j]
    have hprod_split : (∏ i ∈ Finset.Ico j d, (rVal η i) ^ M) =
        (∏ i ∈ Finset.Ico j q, (rVal η i) ^ M) * (∏ i ∈ Finset.Ico q d, (rVal η i) ^ M) :=
      (Finset.prod_Ico_consecutive (fun i => (rVal η i) ^ M) (by omega) (le_of_lt hqd)).symm
    have hsign : (-1 : ℝ) ^ (d - j) / (-1 : ℝ) ^ (d - q - 1) = (-1 : ℝ) ^ (q + 1 - j) := by
      have hne : (-1 : ℝ) ^ (d - q - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      rw [div_eq_iff hne, ← pow_add]
      congr 1; omega
    have hrq_split : rq ^ (q * M) = rq ^ (j * M) * ∏ _i ∈ Finset.Ico j q, rq ^ M := by
      rw [Finset.prod_const, Nat.card_Ico, ← pow_mul, ← pow_add]
      congr 1
      have : q = j + (q - j) := by omega
      calc q * M = (j + (q - j)) * M := by rw [← this]
        _ = j * M + M * (q - j) := by ring
    have hprod_div : (∏ i ∈ Finset.Ico j q, (rVal η i) ^ M) / (∏ _i ∈ Finset.Ico j q, rq ^ M) =
        ∏ i ∈ Finset.Ico j q, (rVal η i / rq) ^ M := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl (fun i _ => (div_pow (rVal η i) rq M).symm)
    unfold cZ; dsimp only [Dq]
    rw [hprod_split, hrq_split, ← hprod_div, ← hsign]
    have hneg_ne : (-1 : ℝ) ^ (d - q - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hrj_ne : rq ^ (j * M) ≠ 0 := pow_ne_zero _ hrq_pos.ne'
    have hrp_ne : (∏ _i ∈ Finset.Ico j q, rq ^ M) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun _ _ => pow_ne_zero _ hrq_pos.ne')
    field_simp
  -- 5. Terms j > q + 1
  have hterm_high : ∀ j ∈ Finset.Icc (q + 2) d,
      cZ d η M j * z ^ (j * M) / Dq =
        (-1 : ℝ) ^ (j - q - 1) * Real.exp ((j : ℝ) * s) *
          ∏ i ∈ Finset.Ico (q + 1) j, (rq / rVal η i) ^ M := by
    intro j hj
    have hjq2 : q + 2 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjd : j ≤ d := (Finset.mem_Icc.mp hj).2
    rw [hz_jM j]
    have hIco1 : Finset.Ico q d = insert q (Finset.Ico (q + 1) d) := by
      ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnotmem : q ∉ Finset.Ico (q + 1) d := by simp
    have hprod_split : (∏ i ∈ Finset.Ico (q + 1) d, (rVal η i) ^ M) =
        (∏ i ∈ Finset.Ico (q + 1) j, (rVal η i) ^ M) * (∏ i ∈ Finset.Ico j d, (rVal η i) ^ M) :=
      (Finset.prod_Ico_consecutive (fun i => (rVal η i) ^ M) (by omega) hjd).symm
    have hsign : (-1 : ℝ) ^ (d - j) / (-1 : ℝ) ^ (d - q - 1) = (-1 : ℝ) ^ (j - q - 1) := by
      have hne : (-1 : ℝ) ^ (d - q - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      rw [div_eq_iff hne, ← pow_add]
      have hexp : j - q - 1 + (d - q - 1) = d - j + 2 * (j - q - 1) := by omega
      rw [hexp, pow_add, pow_mul]; simp
    have hrq_split : rq ^ (j * M) =
        rq ^ M * rq ^ (q * M) * ∏ _i ∈ Finset.Ico (q + 1) j, rq ^ M := by
      rw [Finset.prod_const, Nat.card_Ico, ← pow_mul, ← pow_add, ← pow_add]
      congr 1
      have : j = 1 + q + (j - (q + 1)) := by omega
      calc j * M = (1 + q + (j - (q + 1))) * M := by rw [← this]
        _ = M + q * M + M * (j - (q + 1)) := by ring
    have hprod_div : (∏ _i ∈ Finset.Ico (q + 1) j, rq ^ M) /
        (∏ i ∈ Finset.Ico (q + 1) j, (rVal η i) ^ M) =
        ∏ i ∈ Finset.Ico (q + 1) j, (rq / rVal η i) ^ M := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl (fun i _ => (div_pow rq (rVal η i) M).symm)
    unfold cZ; dsimp only [Dq]
    rw [hIco1, Finset.prod_insert hnotmem, hprod_split, hrq_split, ← hprod_div, ← hsign]
    have hneg_ne : (-1 : ℝ) ^ (d - q - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hr1_ne : rq ^ M ≠ 0 := pow_ne_zero _ hrq_pos.ne'
    have hr2_ne : rq ^ (q * M) ≠ 0 := pow_ne_zero _ hrq_pos.ne'
    have hp1_ne : (∏ i ∈ Finset.Ico (q + 1) j, (rVal η i) ^ M) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero M (rVal_pos hη i).ne')
    have hp2_ne : (∏ i ∈ Finset.Ico j d, (rVal η i) ^ M) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero M (rVal_pos hη i).ne')
    change ((-1 : ℝ) ^ (d - j) * ∏ i ∈ Finset.Ico j d, rVal η i ^ M) *
      (rq ^ M * rq ^ (q * M) * (∏ _i ∈ Finset.Ico (q + 1) j, rq ^ M) * Real.exp ((j : ℝ) * s)) /
      ((-1 : ℝ) ^ (d - q - 1) * (rq ^ M * ((∏ i ∈ Finset.Ico (q + 1) j, rVal η i ^ M) *
        ∏ i ∈ Finset.Ico j d, rVal η i ^ M)) * rq ^ (q * M)) =
      (-1 : ℝ) ^ (d - j) / (-1 : ℝ) ^ (d - q - 1) * Real.exp ((j : ℝ) * s) *
        ((∏ _i ∈ Finset.Ico (q + 1) j, rq ^ M) / ∏ i ∈ Finset.Ico (q + 1) j, rVal η i ^ M)
    field_simp
  rw [hterm_q1, hterm_q, hterm_star, Finset.sum_congr rfl hterm_low,
    Finset.sum_congr rfl hterm_high]
  ring

/-- Stage 2b: For `1 ≤ q < d`, `η > 0`, if `scaledSys lsys w_star (rVal η q)` has `R_on` distinct
    nondegenerate positive roots, then eventually for large `M`, `liftedSys d η M 0` has `R_on`
    distinct nondegenerate positive roots with `z ∈ (r_q - η/4, r_q + η/4)`. -/
lemma stage2_ONq_roots {n R_on : ℕ} (lsys : LaurentSystem n) (w_star : Fin n → ℤ)
    {d q : ℕ} (hq1 : 1 ≤ q) (hqd : q < d) {η : ℝ} (hη : 0 < η)
    (roots_q : Fin R_on → (Fin n → ℝ))
    (hinj : Function.Injective roots_q)
    (hok : ∀ r, IsNondegenPosLaurentRoot (scaledSys lsys w_star (rVal η q)) (roots_q r)) :
    ∀ᶠ M : ℕ in atTop,
      ∃ roots : Fin R_on → (Fin (n + 1) → ℝ),
        Function.Injective roots ∧
        (∀ r, IsNondegenPosLaurentRoot (liftedSys lsys w_star d η M 0) (roots r)) ∧
        (∀ r, rVal η q - η / 4 < roots r (Fin.last n) ∧
              roots r (Fin.last n) < rVal η q + η / 4) := by
  set rq : ℝ := rVal η q
  have hrq_pos : 0 < rq := rVal_pos hη q
  have hrq_gt1 : 1 < rq := by
    have h0q : rVal η 0 < rVal η q := rVal_strictMono hη (by omega)
    simp only [rVal, Nat.cast_zero, zero_mul, add_zero] at h0q
    exact h0q
  let u₀ : Fin R_on → (Fin n → ℝ) := fun r j => Real.log (roots_q r j)
  have hexp_u₀ : ∀ r, expVec (u₀ r) = roots_q r := by
    intro r; funext j; exact Real.exp_log ((hok r).1 j)
  let y₀ : Fin R_on → (Fin (n + 1) → ℝ) := fun r => Fin.snoc (u₀ r) 0
  have hinj_y₀ : Function.Injective y₀ := by
    intro a b hab
    apply hinj
    rw [← hexp_u₀ a, ← hexp_u₀ b]
    congr 1; funext j
    simpa [y₀] using congrFun hab (Fin.castSucc j)
  let zVal : ℕ → (Fin (n + 1) → ℝ) → ℝ := fun M y => rq * Real.exp (y (Fin.last n) / (M : ℝ))
  let aStar : ℕ → ℝ := fun M => (-1 : ℝ) ^ (q + 1) * (1 / rq) ^ M *
    ∏ i ∈ Finset.Ico 1 q, (rVal η i / rq) ^ M
  let aLow : ℕ → ℕ → ℝ := fun M j => (-1 : ℝ) ^ (q + 1 - j) *
    ∏ i ∈ Finset.Ico j q, (rVal η i / rq) ^ M
  let aHigh : ℕ → ℕ → ℝ := fun M j => (-1 : ℝ) ^ (j - q - 1) *
    ∏ i ∈ Finset.Ico (q + 1) j, (rq / rVal η i) ^ M
  let G : ℕ → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun M y =>
    Fin.snoc
      (fun i : Fin n =>
        evalLaurent (eraseMonoPoly w_star (lsys i)) (expVec (Fin.init y)) +
        zVal M y * (wCoeff w_star (lsys i) * evalLaurentMono w_star (expVec (Fin.init y))))
      (Real.exp (((q + 1 : ℕ) : ℝ) * y (Fin.last n)) - Real.exp ((q : ℝ) * y (Fin.last n)) +
        aStar M * evalLaurentMono w_star (expVec (Fin.init y)) * zVal M y +
        (∑ j ∈ Finset.Icc 1 (q - 1), aLow M j * Real.exp ((j : ℝ) * y (Fin.last n))) +
        (∑ j ∈ Finset.Icc (q + 2) d, aHigh M j * Real.exp ((j : ℝ) * y (Fin.last n))))
  let JG : ℕ → (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun M y =>
    Matrix.of (fun r c =>
      Fin.lastCases
        (Fin.lastCases
          (((q + 1 : ℕ) : ℝ) * Real.exp (((q + 1 : ℕ) : ℝ) * y (Fin.last n)) -
            (q : ℝ) * Real.exp ((q : ℝ) * y (Fin.last n)) +
            aStar M * evalLaurentMono w_star (expVec (Fin.init y)) * (1 / (M : ℝ)) * zVal M y +
            (∑ j ∈ Finset.Icc 1 (q - 1), aLow M j * (j : ℝ) * Real.exp ((j : ℝ) * y (Fin.last n))) +
            (∑ j ∈ Finset.Icc (q + 2) d, aHigh M j * (j : ℝ) * Real.exp ((j : ℝ) * y (Fin.last n))))
          (fun j => aStar M * zVal M y * (w_star j : ℝ) * evalLaurentMono w_star (expVec (Fin.init y)))
          c)
        (fun i =>
          Fin.lastCases
            ((1 / (M : ℝ)) * zVal M y *
              (wCoeff w_star (lsys i) * evalLaurentMono w_star (expVec (Fin.init y))))
            (fun j =>
              logDerivLaurent (eraseMonoPoly w_star (lsys i)) j (expVec (Fin.init y)) +
              zVal M y * (wCoeff w_star (lsys i) * (w_star j : ℝ) *
                evalLaurentMono w_star (expVec (Fin.init y))))
            c)
        r)
  let G₀ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun y =>
    Fin.snoc
      (fun i : Fin n => evalLaurent (scaledSys lsys w_star rq i) (expVec (Fin.init y)))
      (Real.exp (((q + 1 : ℕ) : ℝ) * y (Fin.last n)) - Real.exp ((q : ℝ) * y (Fin.last n)))
  let JG₀ : (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun y =>
    Matrix.of (fun r c =>
      Fin.lastCases
        (Fin.lastCases
          (((q + 1 : ℕ) : ℝ) * Real.exp (((q + 1 : ℕ) : ℝ) * y (Fin.last n)) -
            (q : ℝ) * Real.exp ((q : ℝ) * y (Fin.last n)))
          (fun _ => 0)
          c)
        (fun i =>
          Fin.lastCases
            0
            (fun j => logDerivLaurent (scaledSys lsys w_star rq i) j (expVec (Fin.init y)))
            c)
        r)
  -- Derivative of G M at any y (for M ≥ 2)
  have hderiv : ∀ M : ℕ, 2 ≤ M → ∀ y : Fin (n + 1) → ℝ,
      HasFDerivAt (G M) (mulVecCLM (JG M y)) y := by
    intro M hM y
    unfold mulVecCLM
    rw [hasFDerivAt_pi]
    intro r
    refine Fin.lastCases ?_ ?_ r
    · -- Last row
      have hfun : (fun w => G M w (Fin.last n)) = fun w =>
          (Real.exp (((q + 1 : ℕ) : ℝ) * w (Fin.last n)) - Real.exp ((q : ℝ) * w (Fin.last n))) +
          ((aStar M * rq) * (evalLaurentMono w_star (expVec (Fin.init w)) *
            Real.exp ((1 / (M : ℝ)) * w (Fin.last n)))) +
          (∑ j ∈ Finset.Icc 1 (q - 1), aLow M j * Real.exp ((j : ℝ) * w (Fin.last n))) +
          (∑ j ∈ Finset.Icc (q + 2) d, aHigh M j * Real.exp ((j : ℝ) * w (Fin.last n))) := by
        funext w
        simp only [G, Fin.snoc_last, zVal]
        have : Real.exp ((1 / (M : ℝ)) * w (Fin.last n)) = Real.exp (w (Fin.last n) / (M : ℝ)) := by
          congr 1; ring
        rw [this]; ring
      rw [hfun]
      have hd1 := (hasFDerivAt_exp_last ((q + 1 : ℕ) : ℝ) y).sub (hasFDerivAt_exp_last (q : ℝ) y)
      have hd2 := ((hasFDerivAt_evalLaurentMono_init w_star y).mul
        (hasFDerivAt_exp_last (1 / (M : ℝ)) y)).const_mul (aStar M * rq)
      have hd3 := HasFDerivAt.fun_sum (u := Finset.Icc 1 (q - 1))
        (fun j _ => (hasFDerivAt_exp_last (j : ℝ) y).const_mul (aLow M j))
      have hd4 := HasFDerivAt.fun_sum (u := Finset.Icc (q + 2) d)
        (fun j _ => (hasFDerivAt_exp_last (j : ℝ) y).const_mul (aHigh M j))
      convert ((hd1.add hd2).add hd3).add hd4 using 1
      ext v
      have hz_eq : rq * Real.exp ((1 / (M : ℝ)) * y (Fin.last n)) = zVal M y := by
        dsimp [zVal]; congr 2; ring
      have hexp_eq : Real.exp ((1 / (M : ℝ)) * y (Fin.last n)) = zVal M y / rq := by
        rw [← hz_eq]; field_simp [hrq_pos.ne']
      simp only [JG, Matrix.of_apply, Fin.sum_univ_castSucc,
        Fin.lastCases_last, Fin.lastCases_castSucc, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_sum',
        Finset.sum_apply, projCoord_apply, smul_eq_mul, hexp_eq, Finset.mul_sum, Finset.sum_mul]
      have hsum_init : ∑ j : Fin n, aStar M * rq * (zVal M y / rq *
            ((w_star j : ℝ) * evalLaurentMono w_star (expVec (Fin.init y)) * v (Fin.castSucc j))) =
          ∑ j : Fin n, aStar M * zVal M y * (w_star j : ℝ) *
            evalLaurentMono w_star (expVec (Fin.init y)) * v (Fin.castSucc j) := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        field_simp [hrq_pos.ne']
      have hterm_last : aStar M * rq * (evalLaurentMono w_star (expVec (Fin.init y)) *
            (1 / (M : ℝ) * (zVal M y / rq) * v (Fin.last n))) =
          aStar M * evalLaurentMono w_star (expVec (Fin.init y)) * (1 / (M : ℝ)) * zVal M y *
            v (Fin.last n) := by
        field_simp [hrq_pos.ne']
      have hlow_eq : ∑ j ∈ Finset.Icc 1 (q - 1), aLow M j * ((j : ℝ) * Real.exp ((j : ℝ) * y (Fin.last n)) * v (Fin.last n)) =
          ∑ j ∈ Finset.Icc 1 (q - 1), aLow M j * (j : ℝ) * Real.exp ((j : ℝ) * y (Fin.last n)) * v (Fin.last n) :=
        Finset.sum_congr rfl (fun j _ => by ring)
      have hhigh_eq : ∑ j ∈ Finset.Icc (q + 2) d, aHigh M j * ((j : ℝ) * Real.exp ((j : ℝ) * y (Fin.last n)) * v (Fin.last n)) =
          ∑ j ∈ Finset.Icc (q + 2) d, aHigh M j * (j : ℝ) * Real.exp ((j : ℝ) * y (Fin.last n)) * v (Fin.last n) :=
        Finset.sum_congr rfl (fun j _ => by ring)
      rw [mul_add, Finset.mul_sum, hsum_init, hterm_last, hlow_eq, hhigh_eq]
      simp_rw [add_mul, sub_mul, Finset.sum_mul, mul_assoc]
      ring
    · -- First n rows
      intro i
      have hfun : (fun w => G M w (Fin.castSucc i)) = fun w =>
          evalLaurent (eraseMonoPoly w_star (lsys i)) (expVec (Fin.init w)) +
          (rq * Real.exp ((1 / (M : ℝ)) * w (Fin.last n))) *
            (wCoeff w_star (lsys i) * evalLaurentMono w_star (expVec (Fin.init w))) := by
        funext w
        simp only [G, Fin.snoc_castSucc, zVal]
        congr 3; ring
      rw [hfun]
      have hd1 := hasFDerivAt_evalLaurent_init (eraseMonoPoly w_star (lsys i)) y
      have hd2a := (hasFDerivAt_exp_last (1 / (M : ℝ)) y).const_mul rq
      have hd2b := (hasFDerivAt_evalLaurentMono_init w_star y).const_mul (wCoeff w_star (lsys i))
      have hd2 := hd2a.mul hd2b
      convert hd1.add hd2 using 1
      ext v
      have hz_eq : rq * Real.exp ((1 / (M : ℝ)) * y (Fin.last n)) = zVal M y := by
        dsimp [zVal]; congr 2; ring
      simp only [JG, Matrix.of_apply, Fin.sum_univ_castSucc,
        Fin.lastCases_castSucc, Fin.lastCases_last, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply,
        projCoord_apply, smul_eq_mul, Finset.mul_sum, add_mul, Finset.sum_add_distrib]
      have h1 : rq * (1 / (M : ℝ) * Real.exp ((1 / (M : ℝ)) * y (Fin.last n)) * v (Fin.last n)) =
          (1 / (M : ℝ)) * zVal M y * v (Fin.last n) := by
        rw [← hz_eq]; ring
      rw [hz_eq, h1]; simp_rw [mul_assoc]; ring
  -- Decay of aStar, aLow, aHigh to 0
  have haStar_zero : Tendsto aStar atTop (nhds 0) := by
    have hinv_lt : 1 / rq < 1 := by rw [div_lt_one hrq_pos]; exact hrq_gt1
    have hprod_le : ∀ M : ℕ, |∏ i ∈ Finset.Ico 1 q, (rVal η i / rq) ^ M| ≤ 1 := by
      intro M
      rw [abs_of_nonneg (Finset.prod_nonneg (fun i _ => pow_nonneg
        (div_nonneg (le_of_lt (rVal_pos hη i)) (le_of_lt hrq_pos)) M))]
      refine prod_le_one_of_nonneg (fun i _ => pow_nonneg
        (div_nonneg (le_of_lt (rVal_pos hη i)) (le_of_lt hrq_pos)) M) (fun i hi => ?_)
      have hiq : i < q := (Finset.mem_Ico.mp hi).2
      exact pow_le_one₀ (div_nonneg (le_of_lt (rVal_pos hη i)) (le_of_lt hrq_pos))
        ((div_le_one hrq_pos).mpr (le_of_lt (rVal_strictMono hη hiq)))
    refine squeeze_zero_norm (fun M => ?_) (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hinv_lt)
    rw [Real.norm_eq_abs]
    dsimp only [aStar]
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (pow_nonneg (by positivity) M)]
    calc (1 / rq) ^ M * |∏ i ∈ Finset.Ico 1 q, (rVal η i / rq) ^ M|
        ≤ (1 / rq) ^ M * 1 := mul_le_mul_of_nonneg_left (hprod_le M) (pow_nonneg (by positivity) M)
      _ = (1 / rq) ^ M := mul_one _
  have haLow_zero : ∀ j ∈ Finset.Icc 1 (q - 1), Tendsto (fun M => aLow M j) atTop (nhds 0) := by
    intro j hj
    have hjq : j < q := by have := (Finset.mem_Icc.mp hj).2; omega
    have hlt1 : rVal η j / rq < 1 := (div_lt_one hrq_pos).mpr (rVal_strictMono hη hjq)
    refine squeeze_zero_norm (fun M => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (le_of_lt (rVal_pos hη j)) (le_of_lt hrq_pos)) hlt1)
    rw [Real.norm_eq_abs]
    dsimp only [aLow]
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Finset.prod_nonneg (fun i _ => pow_nonneg
        (div_nonneg (le_of_lt (rVal_pos hη i)) (le_of_lt hrq_pos)) M))]
    have hjin : j ∈ Finset.Ico j q := Finset.mem_Ico.mpr ⟨le_rfl, hjq⟩
    rw [← Finset.mul_prod_erase _ _ hjin]
    have hrest : ∏ i ∈ (Finset.Ico j q).erase j, (rVal η i / rq) ^ M ≤ 1 :=
      prod_le_one_of_nonneg (fun i _ => pow_nonneg
        (div_nonneg (le_of_lt (rVal_pos hη i)) (le_of_lt hrq_pos)) M) (fun i hi =>
        pow_le_one₀ (div_nonneg (le_of_lt (rVal_pos hη i)) (le_of_lt hrq_pos))
          ((div_le_one hrq_pos).mpr (le_of_lt (rVal_strictMono hη (Finset.mem_Ico.mp (Finset.mem_of_mem_erase hi)).2))))
    calc (rVal η j / rq) ^ M * ∏ i ∈ (Finset.Ico j q).erase j, (rVal η i / rq) ^ M
        ≤ (rVal η j / rq) ^ M * 1 := mul_le_mul_of_nonneg_left hrest
          (pow_nonneg (div_nonneg (le_of_lt (rVal_pos hη j)) (le_of_lt hrq_pos)) M)
      _ = (rVal η j / rq) ^ M := mul_one _
  have haHigh_zero : ∀ j ∈ Finset.Icc (q + 2) d, Tendsto (fun M => aHigh M j) atTop (nhds 0) := by
    intro j hj
    have hjq2 : q + 2 ≤ j := (Finset.mem_Icc.mp hj).1
    have hlt1 : rq / rVal η (q + 1) < 1 :=
      (div_lt_one (rVal_pos hη (q + 1))).mpr (rVal_strictMono hη (by omega))
    refine squeeze_zero_norm (fun M => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (le_of_lt hrq_pos) (le_of_lt (rVal_pos hη (q + 1)))) hlt1)
    rw [Real.norm_eq_abs]
    dsimp only [aHigh]
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Finset.prod_nonneg (fun i _ => pow_nonneg
        (div_nonneg (le_of_lt hrq_pos) (le_of_lt (rVal_pos hη i))) M))]
    have hq1in : q + 1 ∈ Finset.Ico (q + 1) j := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    rw [← Finset.mul_prod_erase _ _ hq1in]
    have hrest : ∏ i ∈ (Finset.Ico (q + 1) j).erase (q + 1), (rq / rVal η i) ^ M ≤ 1 :=
      prod_le_one_of_nonneg (fun i _ => pow_nonneg
        (div_nonneg (le_of_lt hrq_pos) (le_of_lt (rVal_pos hη i))) M) (fun i hi =>
        pow_le_one₀ (div_nonneg (le_of_lt hrq_pos) (le_of_lt (rVal_pos hη i)))
          ((div_le_one (rVal_pos hη i)).mpr (le_of_lt (rVal_strictMono hη (by
            have := (Finset.mem_Ico.mp (Finset.mem_of_mem_erase hi)).1; omega)))))
    calc (rq / rVal η (q + 1)) ^ M * ∏ i ∈ (Finset.Ico (q + 1) j).erase (q + 1), (rq / rVal η i) ^ M
        ≤ (rq / rVal η (q + 1)) ^ M * 1 := mul_le_mul_of_nonneg_left hrest
          (pow_nonneg (div_nonneg (le_of_lt hrq_pos) (le_of_lt (rVal_pos hη (q + 1)))) M)
      _ = (rq / rVal η (q + 1)) ^ M := mul_one _
  -- Uniform convergence of JG M to JG₀ on closedBall (y₀ r_idx) 1
  have hJG_unif : ∀ r_idx, ∀ ε > 0, ∀ᶠ M : ℕ in atTop,
      ∀ y ∈ Metric.closedBall (y₀ r_idx) 1, ∀ r c, |JG M y r c - JG₀ y r c| ≤ ε := by
    intro r_idx ε hε
    obtain ⟨C_m, hC_m_pos, hC_m⟩ :=
      exists_abs_bound_on_closedBall (continuous_evalLaurentMono_init w_star) (y₀ r_idx) 1
    let C_w : ℝ := (∑ i : Fin n, |wCoeff w_star (lsys i)| * (1 + ∑ j : Fin n, |(w_star j : ℝ)|)) +
      (∑ j : Fin n, |(w_star j : ℝ)|) + 1
    have hC_w_pos : 0 < C_w := by
      have h1 : 0 ≤ ∑ i : Fin n, |wCoeff w_star (lsys i)| * (1 + ∑ j : Fin n, |(w_star j : ℝ)|) :=
        Finset.sum_nonneg (fun _ _ => mul_nonneg (abs_nonneg _)
          (add_nonneg zero_le_one (Finset.sum_nonneg (fun _ _ => abs_nonneg _))))
      have h2 : 0 ≤ ∑ j : Fin n, |(w_star j : ℝ)| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      linarith
    have hC_wi : ∀ i : Fin n, |wCoeff w_star (lsys i)| ≤ C_w := by
      intro i
      have h2 : 0 ≤ ∑ j : Fin n, |(w_star j : ℝ)| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      have h1 : |wCoeff w_star (lsys i)| ≤
          |wCoeff w_star (lsys i)| * (1 + ∑ j : Fin n, |(w_star j : ℝ)|) := by
        nlinarith [abs_nonneg (wCoeff w_star (lsys i))]
      have h3 := Finset.single_le_sum (f := fun r : Fin n =>
          |wCoeff w_star (lsys r)| * (1 + ∑ j : Fin n, |(w_star j : ℝ)|))
        (fun _ _ => mul_nonneg (abs_nonneg _) (add_nonneg zero_le_one h2)) (Finset.mem_univ i)
      linarith
    have hC_wij : ∀ i j : Fin n, |wCoeff w_star (lsys i) * (w_star j : ℝ)| ≤ C_w := by
      intro i j
      rw [abs_mul]
      have h2 : 0 ≤ ∑ s : Fin n, |(w_star s : ℝ)| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      have h1 : |(w_star j : ℝ)| ≤ 1 + ∑ s : Fin n, |(w_star s : ℝ)| := by
        have := Finset.single_le_sum (f := fun s : Fin n => |(w_star s : ℝ)|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
        linarith
      have h3 : |wCoeff w_star (lsys i)| * |(w_star j : ℝ)| ≤
          |wCoeff w_star (lsys i)| * (1 + ∑ s : Fin n, |(w_star s : ℝ)|) :=
        mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      have h4 := Finset.single_le_sum (f := fun r : Fin n =>
          |wCoeff w_star (lsys r)| * (1 + ∑ s : Fin n, |(w_star s : ℝ)|))
        (fun _ _ => mul_nonneg (abs_nonneg _) (add_nonneg zero_le_one h2)) (Finset.mem_univ i)
      linarith
    have hC_wj : ∀ j : Fin n, |(w_star j : ℝ)| ≤ C_w := by
      intro j
      have h1 : 0 ≤ ∑ i : Fin n, |wCoeff w_star (lsys i)| * (1 + ∑ s : Fin n, |(w_star s : ℝ)|) :=
        Finset.sum_nonneg (fun _ _ => mul_nonneg (abs_nonneg _)
          (add_nonneg zero_le_one (Finset.sum_nonneg (fun _ _ => abs_nonneg _))))
      have h2 := Finset.single_le_sum (f := fun s : Fin n => |(w_star s : ℝ)|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
      linarith
    -- On closedBall (y₀ r_idx) 1, |y (Fin.last n)| ≤ 1!
    have hinvM : Tendsto (fun M : ℕ => (1 : ℝ) / (M : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hexp_p : Tendsto (fun M : ℕ => Real.exp (1 / (M : ℝ))) atTop (nhds 1) := by
      simpa [Function.comp_def, Real.exp_zero] using Real.continuous_exp.continuousAt.tendsto.comp hinvM
    have hexp_n : Tendsto (fun M : ℕ => Real.exp (-(1 / (M : ℝ)))) atTop (nhds 1) := by
      simpa [Function.comp_def, Real.exp_zero] using Real.continuous_exp.continuousAt.tendsto.comp hinvM.neg
    -- Bound on the error terms as M → ∞
    have htot_BR : Tendsto (fun M : ℕ =>
        |aStar M| * C_m * (rq * Real.exp 1) +
        (∑ j ∈ Finset.Icc 1 (q - 1), |aLow M j| * (j : ℝ) * Real.exp (j : ℝ)) +
        (∑ j ∈ Finset.Icc (q + 2) d, |aHigh M j| * (j : ℝ) * Real.exp (j : ℝ))) atTop (nhds 0) := by
      have h1 : Tendsto (fun M => |aStar M| * C_m * (rq * Real.exp 1)) atTop (nhds 0) := by
        simpa using (haStar_zero.abs.mul_const C_m).mul_const (rq * Real.exp 1)
      have h2 : Tendsto (fun M => ∑ j ∈ Finset.Icc 1 (q - 1), |aLow M j| * (j : ℝ) * Real.exp (j : ℝ))
          atTop (nhds 0) := by
        refine tendsto_finset_sum_zero (fun j hj => by
          simpa using ((haLow_zero j hj).abs.mul_const (j : ℝ)).mul_const (Real.exp (j : ℝ)))
      have h3 : Tendsto (fun M => ∑ j ∈ Finset.Icc (q + 2) d, |aHigh M j| * (j : ℝ) * Real.exp (j : ℝ))
          atTop (nhds 0) := by
        refine tendsto_finset_sum_zero (fun j hj => by
          simpa using ((haHigh_zero j hj).abs.mul_const (j : ℝ)).mul_const (Real.exp (j : ℝ)))
      simpa using (h1.add h2).add h3
    have htot_BL : Tendsto (fun M => |aStar M| * (rq * Real.exp 1) * C_w * C_m) atTop (nhds 0) := by
      simpa using ((haStar_zero.abs.mul_const (rq * Real.exp 1)).mul_const C_w).mul_const C_m
    have htot_TR : Tendsto (fun M : ℕ => (1 / (M : ℝ)) * (rq * Real.exp 1) * C_w * C_m) atTop (nhds 0) := by
      simpa using ((hinvM.mul_const (rq * Real.exp 1)).mul_const C_w).mul_const C_m
    set δ_z : ℝ := ε / (rq * C_w * C_m)
    have hδ_z : 0 < δ_z := by positivity
    filter_upwards [eventually_ge_atTop 2,
      htot_BR.eventually (gt_mem_nhds hε),
      htot_BL.eventually (gt_mem_nhds hε),
      htot_TR.eventually (gt_mem_nhds hε),
      hexp_p.eventually (gt_mem_nhds (by linarith : (1 : ℝ) < 1 + δ_z)),
      hexp_n.eventually (lt_mem_nhds (by linarith : 1 - δ_z < 1))] with
        M hM hBR hBL hTR hp hn
    have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    intro y hy r c
    have hy1 : |y (Fin.last n)| ≤ 1 := by
      have := norm_le_pi_norm (y - y₀ r_idx) (Fin.last n)
      have hd : ‖y - y₀ r_idx‖ ≤ 1 := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hy
      simpa [y₀, Real.norm_eq_abs] using this.trans hd
    have hz_le_re1 : zVal M y ≤ rq * Real.exp 1 := by
      dsimp [zVal]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (le_of_lt hrq_pos)
      rw [div_le_iff₀ hM_pos]
      linarith [(abs_le.mp hy1).2]
    have hz_diff : |zVal M y - rq| ≤ rq * δ_z := by
      have h1 : zVal M y - rq = rq * (Real.exp (y (Fin.last n) / (M : ℝ)) - 1) := by
        dsimp [zVal]; ring
      rw [h1, abs_mul, abs_of_pos hrq_pos]
      refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hrq_pos)
      rw [abs_le]
      have hexp_u : Real.exp (y (Fin.last n) / (M : ℝ)) ≤ Real.exp (1 / (M : ℝ)) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (abs_le.mp hy1).2 (le_of_lt hM_pos))
      have hexp_l : Real.exp (-(1 / (M : ℝ))) ≤ Real.exp (y (Fin.last n) / (M : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        rw [← neg_div]
        exact div_le_div_of_nonneg_right (abs_le.mp hy1).1 (le_of_lt hM_pos)
      constructor <;> linarith
    refine Fin.lastCases ?_ ?_ r
    · refine Fin.lastCases ?_ ?_ c
      · -- Bottom-right
        simp only [JG, JG₀, Matrix.of_apply, Fin.lastCases_last]
        have hsub : (((q + 1 : ℕ) : ℝ) * Real.exp (((q + 1 : ℕ) : ℝ) * y (Fin.last n)) -
            (q : ℝ) * Real.exp ((q : ℝ) * y (Fin.last n)) +
            aStar M * evalLaurentMono w_star (expVec (Fin.init y)) * (1 / (M : ℝ)) * zVal M y +
            (∑ j ∈ Finset.Icc 1 (q - 1), aLow M j * (j : ℝ) * Real.exp ((j : ℝ) * y (Fin.last n))) +
            (∑ j ∈ Finset.Icc (q + 2) d, aHigh M j * (j : ℝ) * Real.exp ((j : ℝ) * y (Fin.last n)))) -
            (((q + 1 : ℕ) : ℝ) * Real.exp (((q + 1 : ℕ) : ℝ) * y (Fin.last n)) -
              (q : ℝ) * Real.exp ((q : ℝ) * y (Fin.last n))) =
            aStar M * evalLaurentMono w_star (expVec (Fin.init y)) * (1 / (M : ℝ)) * zVal M y +
            (∑ j ∈ Finset.Icc 1 (q - 1), aLow M j * (j : ℝ) * Real.exp ((j : ℝ) * y (Fin.last n))) +
            (∑ j ∈ Finset.Icc (q + 2) d, aHigh M j * (j : ℝ) * Real.exp ((j : ℝ) * y (Fin.last n))) := by
          ring
        rw [hsub]
        have hb1 : |aStar M * evalLaurentMono w_star (expVec (Fin.init y)) * (1 / (M : ℝ)) * zVal M y| ≤
            |aStar M| * C_m * (rq * Real.exp 1) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hM_pos),
            abs_of_pos (mul_pos hrq_pos (Real.exp_pos _))]
          have hinv1 : 1 / (M : ℝ) ≤ 1 := (div_le_one hM_pos).mpr hM_ge1
          have hstep : |aStar M| * |evalLaurentMono w_star (expVec (Fin.init y))| * (1 / (M : ℝ)) ≤
              |aStar M| * C_m * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hC_m y hy) (abs_nonneg _)) hinv1
              (by positivity) (by positivity)
          simpa using mul_le_mul hstep hz_le_re1 (by positivity) (by positivity)
        have hb2 : |∑ j ∈ Finset.Icc 1 (q - 1), aLow M j * (j : ℝ) * Real.exp ((j : ℝ) * y (Fin.last n))| ≤
            ∑ j ∈ Finset.Icc 1 (q - 1), |aLow M j| * (j : ℝ) * Real.exp (j : ℝ) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
          have hj_nn : |(j : ℝ)| = (j : ℝ) := abs_of_nonneg (Nat.cast_nonneg j)
          rw [abs_mul, abs_mul, hj_nn, abs_of_pos (Real.exp_pos _)]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          nlinarith [(abs_le.mp hy1).2, Nat.cast_nonneg (α := ℝ) j]
        have hb3 : |∑ j ∈ Finset.Icc (q + 2) d, aHigh M j * (j : ℝ) * Real.exp ((j : ℝ) * y (Fin.last n))| ≤
            ∑ j ∈ Finset.Icc (q + 2) d, |aHigh M j| * (j : ℝ) * Real.exp (j : ℝ) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
          have hj_nn : |(j : ℝ)| = (j : ℝ) := abs_of_nonneg (Nat.cast_nonneg j)
          rw [abs_mul, abs_mul, hj_nn, abs_of_pos (Real.exp_pos _)]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          nlinarith [(abs_le.mp hy1).2, Nat.cast_nonneg (α := ℝ) j]
        set T1 := aStar M * evalLaurentMono w_star (expVec (Fin.init y)) * (1 / (M : ℝ)) * zVal M y
        set T2 := ∑ j ∈ Finset.Icc 1 (q - 1), aLow M j * (j : ℝ) * Real.exp ((j : ℝ) * y (Fin.last n))
        set T3 := ∑ j ∈ Finset.Icc (q + 2) d, aHigh M j * (j : ℝ) * Real.exp ((j : ℝ) * y (Fin.last n))
        have htri : |T1 + T2 + T3| ≤ |T1| + |T2| + |T3| := by
          linarith [abs_add_le (T1 + T2) T3, abs_add_le T1 T2]
        linarith [htri, hb1, hb2, hb3, hBR]
      · -- Bottom-left
        intro j
        simp only [JG, JG₀, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc, sub_zero]
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (mul_pos hrq_pos (Real.exp_pos _))]
        calc |aStar M| * zVal M y * |(w_star j : ℝ)| * |evalLaurentMono w_star (expVec (Fin.init y))|
            ≤ |aStar M| * (rq * Real.exp 1) * C_w * C_m := by
              refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hz_le_re1 (abs_nonneg _))
                (hC_wj j) (abs_nonneg _) (by positivity))
                (hC_m y hy) (abs_nonneg _) (by positivity)
          _ ≤ ε := le_of_lt hBL
    · intro i
      refine Fin.lastCases ?_ ?_ c
      · -- Top-right
        simp only [JG, JG₀, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last, sub_zero]
        have hz_pos : 0 < zVal M y := mul_pos hrq_pos (Real.exp_pos _)
        rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hM_pos), abs_of_pos hz_pos, abs_mul]
        calc (1 / (M : ℝ)) * zVal M y * (|wCoeff w_star (lsys i)| * |evalLaurentMono w_star (expVec (Fin.init y))|)
            ≤ (1 / (M : ℝ)) * (rq * Real.exp 1) * (C_w * C_m) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hz_le_re1 (by positivity))
                (mul_le_mul (hC_wi i) (hC_m y hy) (abs_nonneg _) (le_of_lt hC_w_pos))
                (by positivity) (by positivity)
          _ = (1 / (M : ℝ)) * (rq * Real.exp 1) * C_w * C_m := by ring
          _ ≤ ε := le_of_lt hTR
      · -- Top-left
        intro j
        simp only [JG, JG₀, Matrix.of_apply, Fin.lastCases_castSucc, scaledSys,
          logDerivLaurent_scaledPoly]
        have hdiff : logDerivLaurent (eraseMonoPoly w_star (lsys i)) j (expVec (Fin.init y)) +
            zVal M y * (wCoeff w_star (lsys i) * (w_star j : ℝ) * evalLaurentMono w_star (expVec (Fin.init y))) -
            (logDerivLaurent (eraseMonoPoly w_star (lsys i)) j (expVec (Fin.init y)) +
            rq * (wCoeff w_star (lsys i) * (w_star j : ℝ) * evalLaurentMono w_star (expVec (Fin.init y)))) =
            (zVal M y - rq) * (wCoeff w_star (lsys i) * (w_star j : ℝ) *
              evalLaurentMono w_star (expVec (Fin.init y))) := by ring
        rw [hdiff, abs_mul, abs_mul]
        calc |zVal M y - rq| * (|wCoeff w_star (lsys i) * (w_star j : ℝ)| *
              |evalLaurentMono w_star (expVec (Fin.init y))|)
            ≤ (rq * δ_z) * (C_w * C_m) :=
              mul_le_mul hz_diff
                (mul_le_mul (hC_wij i j) (hC_m y hy) (abs_nonneg _) (le_of_lt hC_w_pos))
                (by positivity) (by positivity)
          _ = ε := by dsimp [δ_z]; field_simp
  -- Apply exists_roots_near_of_c1_limit
  have hev := exists_roots_near_of_c1_limit (l := atTop) G JG G₀ JG₀ y₀ hinj_y₀
    (fun r_idx => by
      funext r
      refine Fin.lastCases ?_ ?_ r
      · simp [G₀, y₀]
      · intro i
        have hinit : Fin.init (y₀ r_idx) = u₀ r_idx := by funext j; simp [y₀, Fin.init]
        simpa [G₀, hinit, hexp_u₀ r_idx] using (hok r_idx).2.1 i)
    (fun r_idx => by
      refine lower_block_tri_ker_trivial (JG₀ (y₀ r_idx)) ?_ (fun i => by simp [JG₀]) ?_
      · intro v hv
        have hinit : Fin.init (y₀ r_idx) = u₀ r_idx := by funext j; simp [y₀, Fin.init]
        exact (hok r_idx).2.2 v (fun i => by
          simpa [JG₀, eraseMonoSystem, hinit, hexp_u₀ r_idx] using hv i)
      · simp only [JG₀, Matrix.of_apply, Fin.lastCases_last, y₀, Fin.snoc_last, mul_zero,
          Real.exp_zero, mul_one, Nat.cast_add, Nat.cast_one]
        norm_num)
    (fun r_idx r c => by
      refine Fin.lastCases ?_ ?_ r
      · refine Fin.lastCases ?_ ?_ c
        · simp only [JG₀, Matrix.of_apply, Fin.lastCases_last]
          exact ((continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul (continuous_apply (Fin.last n))))).sub
            (continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul (continuous_apply (Fin.last n)))))).continuousAt
        · intro _
          simp only [JG₀, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc]
          exact continuousAt_const
      · intro i
        refine Fin.lastCases ?_ ?_ c
        · simp only [JG₀, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last]
          exact continuousAt_const
        · intro j
          simp only [JG₀, Matrix.of_apply, Fin.lastCases_castSucc]
          exact (continuous_logDerivLaurent_init (scaledSys lsys w_star rq i) j).continuousAt)
    1 zero_lt_one
    (fun _ => (eventually_ge_atTop 2).mono (fun M hM y _ => hderiv M hM y))
    (fun r_idx => by
      rw [tendsto_pi_nhds]
      intro r
      have hinit : Fin.init (y₀ r_idx) = u₀ r_idx := by funext j; simp [y₀, Fin.init]
      have hz0 : ∀ M : ℕ, zVal M (y₀ r_idx) = rq := by
        intro M; simp [zVal, y₀]
      refine Fin.lastCases ?_ ?_ r
      · simp only [G, G₀, Fin.snoc_last, mul_zero, Real.exp_zero, sub_self, zero_add, hz0]
        have hy_last : y₀ r_idx (Fin.last n) = 0 := by simp [y₀]
        simp only [hy_last, mul_zero, Real.exp_zero, sub_self, zero_add]
        have h1 : Tendsto (fun M => aStar M * evalLaurentMono w_star (expVec (Fin.init (y₀ r_idx))) * rq)
            atTop (nhds 0) := by
          simpa using (haStar_zero.mul_const _).mul_const rq
        have h2 : Tendsto (fun M => ∑ j ∈ Finset.Icc 1 (q - 1), aLow M j * 1) atTop (nhds 0) := by
          exact tendsto_finset_sum_zero (fun j hj => by simpa using haLow_zero j hj)
        have h3 : Tendsto (fun M => ∑ j ∈ Finset.Icc (q + 2) d, aHigh M j * 1) atTop (nhds 0) := by
          exact tendsto_finset_sum_zero (fun j hj => by simpa using haHigh_zero j hj)
        simpa using (h1.add h2).add h3
      · intro i
        simp only [G, G₀, Fin.snoc_castSucc, hz0, scaledSys, evalLaurent_scaledPoly]
        exact tendsto_const_nhds)
    hJG_unif 1 zero_lt_one
  -- Also ensure zVal M (roots_y r) ∈ (rq - η/4, rq + η/4)
  have hinvM : Tendsto (fun M : ℕ => (1 : ℝ) / (M : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hzp : Tendsto (fun M : ℕ => rq * Real.exp (1 / (M : ℝ))) atTop (nhds rq) := by
    simpa [Function.comp_def, Real.exp_zero] using tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp hinvM)
  have hzn : Tendsto (fun M : ℕ => rq * Real.exp (-(1 / (M : ℝ)))) atTop (nhds rq) := by
    simpa [Function.comp_def, Real.exp_zero] using tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp hinvM.neg)
  filter_upwards [eventually_ge_atTop 2, hev,
    hzn.eventually (lt_mem_nhds (by linarith : rq - η / 4 < rq)),
    hzp.eventually (gt_mem_nhds (by linarith : rq < rq + η / 4))] with M hM hM_roots hM_lo hM_hi
  obtain ⟨roots_y, hinj_y, hball_y, hok_y⟩ := hM_roots
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  let mapRoot : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) :=
    fun y => Fin.snoc (expVec (Fin.init y)) (zVal M y)
  have hmap_inj : Function.Injective mapRoot := by
    intro a b hab
    funext k
    refine Fin.lastCases ?_ ?_ k
    · have hl := congrFun hab (Fin.last n)
      simp only [mapRoot, Fin.snoc_last, zVal] at hl
      have := Real.exp_injective ((mul_right_inj' hrq_pos.ne').mp hl)
      exact (div_left_inj' hM_pos.ne').mp this
    · intro i
      have hi := congrFun hab (Fin.castSucc i)
      simp only [mapRoot, Fin.snoc_castSucc, expVec, Fin.init] at hi
      exact Real.exp_injective hi
  refine ⟨fun r => mapRoot (roots_y r), hmap_inj.comp hinj_y, ?_, ?_⟩
  · intro r_idx
    set y := roots_y r_idx
    set x := expVec (Fin.init y)
    set z := zVal M y
    have hGy := (hok_y r_idx).1
    have hJGy := (hok_y r_idx).2
    set Dq := (-1 : ℝ) ^ (d - q - 1) * (∏ i ∈ Finset.Ico q d, (rVal η i) ^ M) * rq ^ (q * M)
    have hDq_ne : Dq ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
        (Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero M (rVal_pos hη i).ne')))
        (pow_ne_zero _ hrq_pos.ne')
    have hz_pos : 0 < z := mul_pos hrq_pos (Real.exp_pos _)
    have hsw_zero : evalLaurent (switchPoly w_star d η M 0) (Fin.snoc x z) = 0 := by
      have hlast0 : G M y (Fin.last n) = 0 := congrFun hGy (Fin.last n)
      have hid := switchPoly_ONq_identity w_star hq1 hqd hη hM x (y (Fin.last n))
      have hEq : evalLaurent (switchPoly w_star d η M 0) (Fin.snoc x z) / Dq = G M y (Fin.last n) := by
        dsimp only [G, Fin.snoc_last, aStar, aLow, aHigh, zVal, rq, z, Dq] at hid ⊢
        rw [hid]
        have hL : ∑ j ∈ Finset.Icc 1 (q - 1), (-1 : ℝ) ^ (q + 1 - j) * Real.exp ((j : ℝ) * y (Fin.last n)) *
            ∏ i ∈ Finset.Ico j q, (rVal η i / rVal η q) ^ M =
            ∑ j ∈ Finset.Icc 1 (q - 1), (-1 : ℝ) ^ (q + 1 - j) *
            (∏ i ∈ Finset.Ico j q, (rVal η i / rVal η q) ^ M) * Real.exp ((j : ℝ) * y (Fin.last n)) :=
          Finset.sum_congr rfl (fun _ _ => by ring)
        have hH : ∑ j ∈ Finset.Icc (q + 2) d, (-1 : ℝ) ^ (j - q - 1) * Real.exp ((j : ℝ) * y (Fin.last n)) *
            ∏ i ∈ Finset.Ico (q + 1) j, (rVal η q / rVal η i) ^ M =
            ∑ j ∈ Finset.Icc (q + 2) d, (-1 : ℝ) ^ (j - q - 1) *
            (∏ i ∈ Finset.Ico (q + 1) j, (rVal η q / rVal η i) ^ M) * Real.exp ((j : ℝ) * y (Fin.last n)) :=
          Finset.sum_congr rfl (fun _ _ => by ring)
        have hS : (-1 : ℝ) ^ (q + 1) * evalLaurentMono w_star x *
            (rVal η q * Real.exp (y (Fin.last n) / (M : ℝ))) * (1 / rVal η q) ^ M *
            (∏ i ∈ Finset.Ico 1 q, (rVal η i / rVal η q) ^ M) =
            (-1 : ℝ) ^ (q + 1) * (1 / rVal η q) ^ M *
            (∏ i ∈ Finset.Ico 1 q, (rVal η i / rVal η q) ^ M) *
            evalLaurentMono w_star x * (rVal η q * Real.exp (y (Fin.last n) / (M : ℝ))) := by ring
        rw [hL, hH, hS, Fin.snoc_last]
      rw [← hEq] at hlast0
      exact (div_eq_zero_iff.mp hlast0).resolve_right hDq_ne
    refine ⟨fun k => Fin.lastCases (motive := fun k => 0 < mapRoot y k)
      (by simpa [mapRoot, z] using hz_pos) (fun i => by simp [mapRoot, expVec_pos]) k, ?_, ?_⟩
    · intro idx
      refine Fin.lastCases ?_ ?_ idx
      · simpa [liftedSys, mapRoot, x, z] using hsw_zero
      · intro i
        have hi := congrFun hGy (Fin.castSucc i)
        simpa [liftedSys, mapRoot, G, evalLaurent_liftEq, x, z] using hi
    · intro v hv
      let w : Fin (n + 1) → ℝ := Fin.snoc (Fin.init v) ((M : ℝ) * v (Fin.last n))
      have hw0 : (JG M y).mulVec w = 0 := by
        funext r
        refine Fin.lastCases ?_ ?_ r
        · -- Last row: pull back via uniqueness of HasFDerivAt of (evalLaurent switchPoly / Dq)
          have hchain : HasFDerivAt
              (fun y' : Fin (n + 1) → ℝ =>
                evalLaurent (switchPoly w_star d η M 0)
                  (Fin.snoc (expVec (Fin.init y')) (zVal M y')) / Dq)
              ((projCoord (Fin.last n)).comp (mulVecCLM (JG M y))) y := by
            have hEq : (fun y' : Fin (n + 1) → ℝ =>
                evalLaurent (switchPoly w_star d η M 0)
                  (Fin.snoc (expVec (Fin.init y')) (zVal M y')) / Dq) =
                fun y' => G M y' (Fin.last n) := by
              funext y'
              have hid := switchPoly_ONq_identity w_star hq1 hqd hη hM (expVec (Fin.init y')) (y' (Fin.last n))
              dsimp only [G, Fin.snoc_last, aStar, aLow, aHigh, zVal, rq, Dq] at hid ⊢
              rw [hid]
              have hL : ∑ j ∈ Finset.Icc 1 (q - 1), (-1 : ℝ) ^ (q + 1 - j) * Real.exp ((j : ℝ) * y' (Fin.last n)) *
                  ∏ i ∈ Finset.Ico j q, (rVal η i / rVal η q) ^ M =
                  ∑ j ∈ Finset.Icc 1 (q - 1), (-1 : ℝ) ^ (q + 1 - j) *
                  (∏ i ∈ Finset.Ico j q, (rVal η i / rVal η q) ^ M) * Real.exp ((j : ℝ) * y' (Fin.last n)) :=
                Finset.sum_congr rfl (fun _ _ => by ring)
              have hH : ∑ j ∈ Finset.Icc (q + 2) d, (-1 : ℝ) ^ (j - q - 1) * Real.exp ((j : ℝ) * y' (Fin.last n)) *
                  ∏ i ∈ Finset.Ico (q + 1) j, (rVal η q / rVal η i) ^ M =
                  ∑ j ∈ Finset.Icc (q + 2) d, (-1 : ℝ) ^ (j - q - 1) *
                  (∏ i ∈ Finset.Ico (q + 1) j, (rVal η q / rVal η i) ^ M) * Real.exp ((j : ℝ) * y' (Fin.last n)) :=
                Finset.sum_congr rfl (fun _ _ => by ring)
              have hS : (-1 : ℝ) ^ (q + 1) * evalLaurentMono w_star (expVec (Fin.init y')) *
                  (rVal η q * Real.exp (y' (Fin.last n) / (M : ℝ))) * (1 / rVal η q) ^ M *
                  (∏ i ∈ Finset.Ico 1 q, (rVal η i / rVal η q) ^ M) =
                  (-1 : ℝ) ^ (q + 1) * (1 / rVal η q) ^ M *
                  (∏ i ∈ Finset.Ico 1 q, (rVal η i / rVal η q) ^ M) *
                  evalLaurentMono w_star (expVec (Fin.init y')) *
                  (rVal η q * Real.exp (y' (Fin.last n) / (M : ℝ))) := by ring
              rw [hL, hH, hS, Fin.snoc_last]
            rw [hEq]
            exact (projCoord (Fin.last n)).hasFDerivAt.comp y (hderiv M hM y)
          let φ_aff : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) :=
            fun y' => Fin.snoc (Fin.init y') (Real.log rq + y' (Fin.last n) / (M : ℝ))
          let φ_lin : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
            ContinuousLinearMap.pi (fun k =>
              Fin.lastCases
                ((1 / (M : ℝ)) • projCoord (Fin.last n))
                (fun i => projCoord (Fin.castSucc i))
                k)
          have hφ_fd : HasFDerivAt φ_aff φ_lin y := by
            rw [hasFDerivAt_pi]
            intro k; refine Fin.lastCases ?_ ?_ k
            · have hrew : (fun y' => φ_aff y' (Fin.last n)) =
                  fun y' => Real.log rq + (1 / (M : ℝ)) * y' (Fin.last n) := by
                funext y'; simp [φ_aff]; ring
              rw [hrew]
              have hadd := (hasFDerivAt_const (Real.log rq) y).add
                ((projCoord (Fin.last n)).hasFDerivAt.const_mul (1 / (M : ℝ)))
              rw [zero_add] at hadd
              simp only [Fin.lastCases_last]
              exact hadd
            · intro i
              have hrew : (fun y' => φ_aff y' (Fin.castSucc i)) = fun y' => y' (Fin.castSucc i) := by
                funext y'; simp [φ_aff, Fin.init]
              rw [hrew]
              simp only [Fin.lastCases_castSucc]
              exact (projCoord (Fin.castSucc i)).hasFDerivAt
          have hφ_exp : ∀ y' : Fin (n + 1) → ℝ,
              expVec (φ_aff y') = Fin.snoc (expVec (Fin.init y')) (zVal M y') := by
            intro y'; funext k
            refine Fin.lastCases ?_ ?_ k
            · simp [expVec, φ_aff, zVal, Real.exp_add, Real.exp_log hrq_pos]
            · intro i; simp [expVec, φ_aff, Fin.init]
          have hsw_fd : HasFDerivAt
              (fun y' => evalLaurent (switchPoly w_star d η M 0)
                (Fin.snoc (expVec (Fin.init y')) (zVal M y')) / Dq)
              ((1 / Dq) • ((∑ k : Fin (n + 1),
                  (logDerivLaurent (switchPoly w_star d η M 0) k (Fin.snoc x z)) •
                    projCoord k).comp φ_lin)) y := by
            have hrew : (fun y' => evalLaurent (switchPoly w_star d η M 0)
                (Fin.snoc (expVec (Fin.init y')) (zVal M y')) / Dq) =
                fun y' => (1 / Dq) * (evalLaurent (switchPoly w_star d η M 0) (expVec (φ_aff y'))) := by
              funext y'; rw [hφ_exp]; ring
            rw [hrew]
            have h1 := hasFDerivAt_evalLaurent_expVec (switchPoly w_star d η M 0) (φ_aff y)
            rw [hφ_exp y] at h1
            exact (h1.comp y hφ_fd).const_mul (1 / Dq)
          have huniq := hchain.unique hsw_fd
          have happly := congrArg (fun L => L w) huniq
          simp only [ContinuousLinearMap.comp_apply, projCoord_apply,
            mulVecCLM_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_sum',
            Finset.sum_apply, smul_eq_mul] at happly
          have hφw : φ_lin w = v := by
            funext k; refine Fin.lastCases ?_ ?_ k
            · simp only [φ_lin, w, ContinuousLinearMap.pi_apply, Fin.lastCases_last,
                ContinuousLinearMap.smul_apply, projCoord_apply, smul_eq_mul,
                Fin.snoc_last]
              field_simp [hM_pos.ne']
            · intro i; simp [φ_lin, w, Fin.init]
          rw [hφw] at happly
          have hvl := hv (Fin.last n)
          simp only [liftedSys, Fin.snoc_last, mapRoot] at hvl
          change (JG M y).mulVec w (Fin.last n) = 0
          rw [happly, hvl, mul_zero]
        · intro i
          have hi := hv (Fin.castSucc i)
          simp only [liftedSys, Fin.snoc_castSucc, mapRoot, x, z] at hi
          rw [Fin.sum_univ_castSucc] at hi
          simp only [JG, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_castSucc,
            Fin.lastCases_castSucc, Fin.lastCases_last, w, Fin.snoc_castSucc, Fin.snoc_last,
            Fin.init]
          have hterm_eq : ∀ j : Fin n,
              (logDerivLaurent (eraseMonoPoly w_star (lsys i)) j x +
                z * (wCoeff w_star (lsys i) * (w_star j : ℝ) * evalLaurentMono w_star x)) *
                v (Fin.castSucc j) =
              logDerivLaurent (liftEq w_star (lsys i)) (Fin.castSucc j) (Fin.snoc x z) *
                v (Fin.castSucc j) := by
            intro j; rw [logDerivLaurent_liftEq_castSucc]
          have hlast_eq : (1 / (M : ℝ)) * z *
                (wCoeff w_star (lsys i) * evalLaurentMono w_star x) *
                ((M : ℝ) * v (Fin.last n)) =
              logDerivLaurent (liftEq w_star (lsys i)) (Fin.last n) (Fin.snoc x z) *
                v (Fin.last n) := by
            rw [logDerivLaurent_liftEq_last]
            field_simp [hM_pos.ne']
          rw [Finset.sum_congr rfl (fun j _ => hterm_eq j), hlast_eq]
          exact hi
      have hw_zero : w = 0 := hJGy w hw0
      funext k
      refine Fin.lastCases ?_ ?_ k
      · have hl : (M : ℝ) * v (Fin.last n) = 0 := by
          simpa [w] using congrFun hw_zero (Fin.last n)
        exact (mul_eq_zero.mp hl).resolve_left hM_pos.ne'
      · intro i; simpa [w, Fin.init] using congrFun hw_zero (Fin.castSucc i)
  · intro r_idx
    have hy1 : |roots_y r_idx (Fin.last n)| ≤ 1 := by
      have := norm_le_pi_norm (roots_y r_idx - y₀ r_idx) (Fin.last n)
      have hd : ‖roots_y r_idx - y₀ r_idx‖ ≤ 1 := by
        simpa [dist_eq_norm] using Metric.mem_closedBall.mp (hball_y r_idx)
      simpa [y₀, Real.norm_eq_abs] using this.trans hd
    simp only [mapRoot, Fin.snoc_last, zVal]
    constructor
    · refine lt_of_lt_of_le hM_lo (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (le_of_lt hrq_pos))
      rw [← neg_div]
      exact div_le_div_of_nonneg_right (abs_le.mp hy1).1 (le_of_lt hM_pos)
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_right (abs_le.mp hy1).2 (le_of_lt hM_pos))) (le_of_lt hrq_pos)) hM_hi

/-! ## Section 6: Stage 2 Combined (`d * R_on` ON Roots at `ε = 0`) -/

/-- Stage 2 combined: For `d : ℕ` and small `η > 0`, eventually for large `M`,
    `liftedSys d η M 0` has `d * R_on` pairwise distinct nondegenerate positive roots with all `z > 3/4`. -/
lemma stage2_combined_ON_roots {n R_on : ℕ} (lsys : LaurentSystem n) (w_star : Fin n → ℤ)
    (roots_on : Fin R_on → (Fin n → ℝ))
    (hinj : Function.Injective roots_on)
    (hok : ∀ q, IsNondegenPosLaurentRoot lsys (roots_on q))
    (d : ℕ) :
    ∃ η₀ > 0, ∀ η ∈ Set.Ioo 0 η₀,
      ∃ M₀ : ℕ, ∀ M ≥ M₀,
        ∃ roots : Fin (d * R_on) → (Fin (n + 1) → ℝ),
          Function.Injective roots ∧
          (∀ r, IsNondegenPosLaurentRoot (liftedSys lsys w_star d η M 0) (roots r)) ∧
          (∀ r, 3 / 4 < roots r (Fin.last n)) := by
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨1, zero_lt_one, fun _ _ => ⟨2, fun _ _ => ⟨fun a => (a.cast (Nat.zero_mul R_on)).elim0,
      fun a => (a.cast (Nat.zero_mul R_on)).elim0,
      fun a => (a.cast (Nat.zero_mul R_on)).elim0,
      fun a => (a.cast (Nat.zero_mul R_on)).elim0⟩⟩⟩
  have hd : 1 ≤ d := by omega
  obtain ⟨r_tol, hr_tol_pos, hr_tol⟩ := stage1_scaled_roots lsys w_star roots_on hinj hok
  refine ⟨min (1 / 2) (r_tol / ((d : ℝ) + 1)), by positivity, fun η hη => ?_⟩
  have hη_pos : 0 < η := hη.1
  have hη_lt : η < r_tol / ((d : ℝ) + 1) := lt_of_lt_of_le hη.2 (min_le_right _ _)
  -- For each branch q : Fin d, eventually M gives R_on roots in band q
  have hbranch : ∀ q : Fin d, ∀ᶠ M : ℕ in atTop,
      ∃ roots : Fin R_on → (Fin (n + 1) → ℝ),
        Function.Injective roots ∧
        (∀ r, IsNondegenPosLaurentRoot (liftedSys lsys w_star d η M 0) (roots r)) ∧
        (∀ r, 3 / 4 < roots r (Fin.last n) ∧
              (q.val = 0 → roots r (Fin.last n) < 1 + η / 4) ∧
              (1 ≤ q.val → rVal η q.val - η / 4 < roots r (Fin.last n) ∧
                            roots r (Fin.last n) < rVal η q.val + η / 4)) := by
    intro q
    by_cases hq0 : q.val = 0
    · exact (stage2_ON0_roots lsys w_star roots_on hinj hok hd hη_pos).mono (fun M hM => by
        obtain ⟨roots, hinj_r, hok_r, hbnd⟩ := hM
        exact ⟨roots, hinj_r, hok_r, fun r =>
          ⟨(hbnd r).1, fun _ => (hbnd r).2, fun h1 => by omega⟩⟩)
    · have hq1 : 1 ≤ q.val := by omega
      have hrq_close : |rVal η q.val - 1| < r_tol := by
        have hdiff : rVal η q.val - 1 = (q.val : ℝ) * η := by simp [rVal]
        rw [hdiff, abs_of_nonneg (by positivity)]
        have hq_le : (q.val : ℝ) < (d : ℝ) + 1 := by
          have : q.val < d + 1 := by omega
          exact_mod_cast this
        calc (q.val : ℝ) * η < ((d : ℝ) + 1) * (r_tol / ((d : ℝ) + 1)) :=
              mul_lt_mul' (le_of_lt hq_le) hη_lt (le_of_lt hη_pos) (by positivity)
          _ = r_tol := by field_simp
      obtain ⟨roots_q, hinj_q, hok_q⟩ := hr_tol (rVal η q.val) hrq_close
      exact (stage2_ONq_roots lsys w_star hq1 q.isLt hη_pos roots_q hinj_q hok_q).mono (fun M hM => by
        obtain ⟨roots, hinj_r, hok_r, hbnd⟩ := hM
        refine ⟨roots, hinj_r, hok_r, fun r => ⟨?_, fun h => absurd h hq0, fun _ => hbnd r⟩⟩
        have h1 : 1 + η ≤ rVal η q.val := by simpa [rVal] using (rVal_strictMono hη_pos).monotone hq1
        linarith [(hbnd r).1])
  have hall := Filter.eventually_all.mpr hbranch
  rw [Filter.eventually_atTop] at hall
  obtain ⟨M₀, hM₀⟩ := hall
  refine ⟨M₀, fun M hM => ?_⟩
  choose roots_b hinj_b hok_b hbnd_b using hM₀ M hM
  let e : Fin (d * R_on) ≃ Fin d × Fin R_on := finProdFinEquiv.symm
  refine ⟨fun idx => roots_b (e idx).1 (e idx).2, ?_,
    fun idx => hok_b (e idx).1 (e idx).2,
    fun idx => (hbnd_b (e idx).1 (e idx).2).1⟩
  intro idx₁ idx₂ heq
  dsimp only at heq
  apply e.injective
  have hcontra : ∀ a b : Fin (d * R_on), (e a).1.val < (e b).1.val →
      roots_b (e a).1 (e a).2 = roots_b (e b).1 (e b).2 → False := by
    intro a b hlt hab
    have hz_eq : roots_b (e a).1 (e a).2 (Fin.last n) =
        roots_b (e b).1 (e b).2 (Fin.last n) := congrFun hab (Fin.last n)
    have hq2_ge1 : 1 ≤ (e b).1.val := by omega
    have hlo2 : rVal η (e b).1.val - η / 4 < roots_b (e b).1 (e b).2 (Fin.last n) :=
      ((hbnd_b (e b).1 (e b).2).2.2 hq2_ge1).1
    have hhi1 : roots_b (e a).1 (e a).2 (Fin.last n) < rVal η (e a).1.val + η / 4 := by
      by_cases hq10 : (e a).1.val = 0
      · simpa [rVal, hq10] using (hbnd_b (e a).1 (e a).2).2.1 hq10
      · exact ((hbnd_b (e a).1 (e a).2).2.2 (by omega)).2
    have hgap : rVal η (e a).1.val + η ≤ rVal η (e b).1.val := by
      unfold rVal
      have hcast : ((e a).1.val : ℝ) + 1 ≤ ((e b).1.val : ℝ) := by
        exact_mod_cast (by omega : (e a).1.val + 1 ≤ (e b).1.val)
      nlinarith
    linarith
  have hq_eq : (e idx₁).1 = (e idx₂).1 := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact hcontra idx₁ idx₂ hlt heq
    · exact hcontra idx₂ idx₁ hlt heq.symm
  apply Prod.ext hq_eq
  rw [hq_eq] at heq
  exact hinj_b (e idx₂).1 heq

/-! ## Section 7: Stage 3 — `ε → 0^+` at Fixed `(η, M)` (`ON` Persistence + `OFF` Chart) -/

/-- Stage 3a: At fixed `(η, M)`, `d * R_on` roots of `liftedSys d η M 0` with `z > 3/4` persist
    for all small `ε > 0` as distinct nondegenerate positive roots of `liftedSys d η M ε` with `z > 1/2`. -/
lemma stage3a_persist_ON_roots {n K : ℕ} (lsys : LaurentSystem n) (w_star : Fin n → ℤ)
    (d : ℕ) {η : ℝ} (hη : 0 < η) {M : ℕ} (hM : 2 ≤ M)
    (roots_0 : Fin K → (Fin (n + 1) → ℝ))
    (hinj₀ : Function.Injective roots_0)
    (hok₀ : ∀ r, IsNondegenPosLaurentRoot (liftedSys lsys w_star d η M 0) (roots_0 r))
    (hz₀ : ∀ r, 3 / 4 < roots_0 r (Fin.last n)) :
    ∃ ε_on > 0, ∀ ε ∈ Set.Ioo 0 ε_on,
      ∃ roots : Fin K → (Fin (n + 1) → ℝ),
        Function.Injective roots ∧
        (∀ r, IsNondegenPosLaurentRoot (liftedSys lsys w_star d η M ε) (roots r)) ∧
        (∀ r, 1 / 2 < roots r (Fin.last n)) := by
  let y₀ : Fin K → (Fin (n + 1) → ℝ) := fun r k => Real.log (roots_0 r k)
  have hexp_y₀ : ∀ r, expVec (y₀ r) = roots_0 r := by
    intro r; funext k; exact Real.exp_log ((hok₀ r).1 k)
  have hinj_y₀ : Function.Injective y₀ := by
    intro a b hab
    apply hinj₀; rw [← hexp_y₀ a, ← hexp_y₀ b, hab]
  let G : ℝ → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) :=
    fun ε y i => evalLaurent (liftedSys lsys w_star d η M ε i) (expVec y)
  let JG : ℝ → (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    fun ε y => logJac (liftedSys lsys w_star d η M ε) y
  -- Remarkable fact: logJac is INDEPENDENT of ε because cZero is a constant term!
  have hJG_eq : ∀ ε y, JG ε y = JG 0 y := by
    intro ε y
    ext r c
    simp only [JG, logJac, Matrix.of_apply]
    have hsnoc : expVec y = Fin.snoc (expVec (Fin.init y)) (Real.exp (y (Fin.last n))) := by
      funext k; refine Fin.lastCases ?_ ?_ k <;> simp [expVec, Fin.init]
    rw [hsnoc]
    refine Fin.lastCases ?_ ?_ r
    · refine Fin.lastCases ?_ ?_ c
      · simp only [liftedSys, Fin.snoc_last, logDerivLaurent_switchPoly_last w_star d η hM]
      · intro j
        simp only [liftedSys, Fin.snoc_last, logDerivLaurent_switchPoly_castSucc w_star d η hM]
    · intro i
      simp only [liftedSys, Fin.snoc_castSucc]
  -- Pick radius r_ball > 0 so that exp(y₀ r (last) - r_ball) > 1/2 (e.g. r_ball = 1/4 since 3/4 * e^(-1/4) > 1/2!)
  have hev := exists_roots_near_of_c1_limit (l := nhdsWithin (0 : ℝ) (Set.Ioi 0))
    G JG (G 0) (JG 0) y₀ hinj_y₀
    (fun r => by funext i; simpa [G, hexp_y₀ r] using (hok₀ r).2.1 i)
    (fun r => ((isNondegenPosLaurentRoot_expVec_iff _ (y₀ r)).mp (by rw [hexp_y₀ r]; exact hok₀ r)).2)
    (fun _ i j => (continuous_logDerivLaurent_expVec _ j).continuousAt)
    1 zero_lt_one
    (fun _ => Eventually.of_forall (fun ε y _ => hasFDerivAt_laurentSystem_expVec _ y))
    (fun r => by
      rw [tendsto_pi_nhds]
      intro idx
      refine Fin.lastCases ?_ ?_ idx
      · have hsnoc : expVec (y₀ r) =
            Fin.snoc (expVec (Fin.init (y₀ r))) (Real.exp (y₀ r (Fin.last n))) := by
          funext k; refine Fin.lastCases ?_ ?_ k <;> simp [expVec, Fin.init]
        have hfun : (fun ε => G ε (y₀ r) (Fin.last n)) = fun ε =>
            cStar d η M * (evalLaurentMono w_star (expVec (Fin.init (y₀ r))) *
              Real.exp (y₀ r (Fin.last n)) - ε) +
            ∑ j ∈ Finset.Icc 1 d, cZ d η M j * (Real.exp (y₀ r (Fin.last n))) ^ (j * M) := by
          funext ε
          simp only [G, liftedSys, Fin.snoc_last, hsnoc]
          exact evalLaurent_switchPoly w_star d η hM ε _ _
        rw [hfun]
        have hval : G 0 (y₀ r) (Fin.last n) =
            cStar d η M * (evalLaurentMono w_star (expVec (Fin.init (y₀ r))) *
              Real.exp (y₀ r (Fin.last n)) - 0) +
            ∑ j ∈ Finset.Icc 1 d, cZ d η M j * (Real.exp (y₀ r (Fin.last n))) ^ (j * M) := by
          simp only [G, liftedSys, Fin.snoc_last, hsnoc]
          exact evalLaurent_switchPoly w_star d η hM 0 _ _
        rw [hval]
        exact (tendsto_const_nhds.mul (tendsto_const_nhds.sub continuous_id.continuousWithinAt)).add tendsto_const_nhds
      · intro i
        simp only [G, liftedSys, Fin.snoc_castSucc]
        exact tendsto_const_nhds)
    (fun _ ε hε => Eventually.of_forall (fun p y _ i j => by rw [hJG_eq p y, sub_self, abs_zero]; exact le_of_lt hε))
    (1 / 4) (by norm_num)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε_on, hε_on_pos, hε_on⟩ := hev
  refine ⟨ε_on, hε_on_pos, fun ε hε => ?_⟩
  have hmem : dist ε 0 < ε_on := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε.1]; exact hε.2
  obtain ⟨roots_y, hinj_y, hball_y, hok_y⟩ := hε_on hmem hε.1
  refine ⟨fun r => expVec (roots_y r), expVec_injective.comp hinj_y, fun r => ?_, fun r => ?_⟩
  · rw [isNondegenPosLaurentRoot_expVec_iff]
    exact ⟨fun i => congrFun (hok_y r).1 i, (hok_y r).2⟩
  · -- Show exp(roots_y r (last)) > 1/2 from exp(y₀ r (last)) > 3/4 and |roots_y - y₀| ≤ 1/4
    have hdist : |roots_y r (Fin.last n) - y₀ r (Fin.last n)| ≤ 1 / 4 := by
      have := norm_le_pi_norm (roots_y r - y₀ r) (Fin.last n)
      have hd : ‖roots_y r - y₀ r‖ ≤ 1 / 4 := by
        simpa [dist_eq_norm] using Metric.mem_closedBall.mp (hball_y r)
      simpa [Real.norm_eq_abs] using this.trans hd
    have hge : y₀ r (Fin.last n) - 1 / 4 ≤ roots_y r (Fin.last n) := by linarith [(abs_le.mp hdist).1]
    have hexp_ge : Real.exp (y₀ r (Fin.last n)) * Real.exp (-(1 / 4 : ℝ)) ≤
        Real.exp (roots_y r (Fin.last n)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    have hroots0_last : Real.exp (y₀ r (Fin.last n)) = roots_0 r (Fin.last n) :=
      congrFun (hexp_y₀ r) (Fin.last n)
    have he_inv : (3 : ℝ) / 4 * Real.exp (-(1 / 4 : ℝ)) > 1 / 2 := by
      -- e^(1/4) < 3/2 since 1 - 1/4 = 3/4 > 2/3, and e^(-1/4) ≥ 1 - 1/4 = 3/4!
      have h1 : (3 : ℝ) / 4 ≤ Real.exp (-(1 / 4 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
      nlinarith
    simp only [expVec]
    rw [hroots0_last] at hexp_ge
    have hpos_e : 0 < Real.exp (-(1 / 4 : ℝ)) := Real.exp_pos _
    nlinarith [hz₀ r]

/-- Stage 3b: At fixed `(η, M)` (`M ≥ 2`), for all small `ε > 0`, `liftedSys d η M ε` has `R_off`
    distinct nondegenerate positive roots with `z < 1/2` (via the OFF chart `z = ε * exp w`). -/
lemma stage3b_OFF_roots {n R_off : ℕ} (lsys : LaurentSystem n) (w_star : Fin n → ℤ)
    (roots_off : Fin R_off → (Fin n → ℝ))
    (hinj_off : Function.Injective roots_off)
    (hok_off : ∀ r, IsNondegenPosLaurentRoot (eraseMonoSystem w_star lsys) (roots_off r))
    (d : ℕ) {η : ℝ} (hη : 0 < η) {M : ℕ} (hM : 2 ≤ M) :
    ∃ ε_off > 0, ∀ ε ∈ Set.Ioo 0 ε_off,
      ∃ roots : Fin R_off → (Fin (n + 1) → ℝ),
        Function.Injective roots ∧
        (∀ r, IsNondegenPosLaurentRoot (liftedSys lsys w_star d η M ε) (roots r)) ∧
        (∀ r, roots r (Fin.last n) < 1 / 2) := by
  have hcStar_ne : cStar d η M ≠ 0 := cStar_ne_zero d hη M
  let u₀ : Fin R_off → (Fin n → ℝ) := fun r j => Real.log (roots_off r j)
  have hexp_u₀ : ∀ r, expVec (u₀ r) = roots_off r := by
    intro r; funext j; exact Real.exp_log ((hok_off r).1 j)
  have hm_pos : ∀ r, 0 < evalLaurentMono w_star (roots_off r) :=
    fun r => Finset.prod_pos (fun j _ => zpow_pos ((hok_off r).1 j) _)
  let w₀ : Fin R_off → ℝ := fun r => -Real.log (evalLaurentMono w_star (roots_off r))
  have hexp_w₀ : ∀ r, evalLaurentMono w_star (roots_off r) * Real.exp (w₀ r) = 1 := by
    intro r; dsimp [w₀]; rw [Real.exp_neg, Real.exp_log (hm_pos r)]
    exact mul_inv_cancel₀ (hm_pos r).ne'
  let y₀ : Fin R_off → (Fin (n + 1) → ℝ) := fun r => Fin.snoc (u₀ r) (w₀ r)
  have hinj_y₀ : Function.Injective y₀ := by
    intro a b hab
    apply hinj_off
    rw [← hexp_u₀ a, ← hexp_u₀ b]
    congr 1; funext j
    simpa [y₀] using congrFun hab (Fin.castSucc j)
  let G : ℝ → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun ε y =>
    Fin.snoc
      (fun i : Fin n =>
        evalLaurent (eraseMonoPoly w_star (lsys i)) (expVec (Fin.init y)) +
        (ε * Real.exp (y (Fin.last n))) *
          (wCoeff w_star (lsys i) * evalLaurentMono w_star (expVec (Fin.init y))))
      (evalLaurentMono w_star (expVec (Fin.init y)) * Real.exp (y (Fin.last n)) - 1 +
        ∑ j ∈ Finset.Icc 1 d, (cZ d η M j / cStar d η M) * ε ^ (j * M - 1) *
          Real.exp (((j * M : ℕ) : ℝ) * y (Fin.last n)))
  let JG : ℝ → (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun ε y =>
    Matrix.of (fun r c =>
      Fin.lastCases
        (Fin.lastCases
          (evalLaurentMono w_star (expVec (Fin.init y)) * Real.exp (y (Fin.last n)) +
            ∑ j ∈ Finset.Icc 1 d, (cZ d η M j / cStar d η M) * ε ^ (j * M - 1) *
              ((j * M : ℕ) : ℝ) * Real.exp (((j * M : ℕ) : ℝ) * y (Fin.last n)))
          (fun j => (w_star j : ℝ) * evalLaurentMono w_star (expVec (Fin.init y)) *
            Real.exp (y (Fin.last n)))
          c)
        (fun i =>
          Fin.lastCases
            (ε * Real.exp (y (Fin.last n)) *
              (wCoeff w_star (lsys i) * evalLaurentMono w_star (expVec (Fin.init y))))
            (fun j =>
              logDerivLaurent (eraseMonoPoly w_star (lsys i)) j (expVec (Fin.init y)) +
              (ε * Real.exp (y (Fin.last n))) *
                (wCoeff w_star (lsys i) * (w_star j : ℝ) * evalLaurentMono w_star (expVec (Fin.init y))))
            c)
        r)
  let G₀ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun y =>
    Fin.snoc
      (fun i : Fin n => evalLaurent (eraseMonoPoly w_star (lsys i)) (expVec (Fin.init y)))
      (evalLaurentMono w_star (expVec (Fin.init y)) * Real.exp (y (Fin.last n)) - 1)
  let JG₀ : (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun y =>
    Matrix.of (fun r c =>
      Fin.lastCases
        (Fin.lastCases
          (evalLaurentMono w_star (expVec (Fin.init y)) * Real.exp (y (Fin.last n)))
          (fun j => (w_star j : ℝ) * evalLaurentMono w_star (expVec (Fin.init y)) *
            Real.exp (y (Fin.last n)))
          c)
        (fun i =>
          Fin.lastCases
            0
            (fun j => logDerivLaurent (eraseMonoPoly w_star (lsys i)) j (expVec (Fin.init y)))
            c)
        r)
  -- Derivative of G ε
  have hderiv : ∀ ε : ℝ, ∀ y : Fin (n + 1) → ℝ,
      HasFDerivAt (G ε) (mulVecCLM (JG ε y)) y := by
    intro ε y
    unfold mulVecCLM
    rw [hasFDerivAt_pi]
    intro r
    refine Fin.lastCases ?_ ?_ r
    · have hfun : (fun w => G ε w (Fin.last n)) = fun w =>
          (evalLaurentMono w_star (expVec (Fin.init w)) * Real.exp (1 * w (Fin.last n)) - 1) +
          ∑ j ∈ Finset.Icc 1 d, ((cZ d η M j / cStar d η M) * ε ^ (j * M - 1)) *
            Real.exp (((j * M : ℕ) : ℝ) * w (Fin.last n)) := by
        funext w; simp [G, mul_assoc]
      rw [hfun]
      have hd1 := ((hasFDerivAt_evalLaurentMono_init w_star y).mul
        (hasFDerivAt_exp_last 1 y)).sub (hasFDerivAt_const (1 : ℝ) y)
      have hd2 := HasFDerivAt.fun_sum (u := Finset.Icc 1 d) (fun j _ =>
        (hasFDerivAt_exp_last ((j * M : ℕ) : ℝ) y).const_mul ((cZ d η M j / cStar d η M) * ε ^ (j * M - 1)))
      convert hd1.add hd2 using 1
      ext v
      simp only [JG, Matrix.of_apply, Fin.sum_univ_castSucc,
        Fin.lastCases_last, Fin.lastCases_castSucc, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_sum',
        Finset.sum_apply, ContinuousLinearMap.zero_apply, projCoord_apply, smul_eq_mul, one_mul,
        sub_zero, Finset.mul_sum, Finset.sum_mul]
      have h1 : ∑ j : Fin n, Real.exp (y (Fin.last n)) *
            ((w_star j : ℝ) * evalLaurentMono w_star (expVec (Fin.init y)) * v (Fin.castSucc j)) =
          ∑ j : Fin n, (w_star j : ℝ) * evalLaurentMono w_star (expVec (Fin.init y)) *
            Real.exp (y (Fin.last n)) * v (Fin.castSucc j) :=
        Finset.sum_congr rfl (fun _ _ => by ring)
      have h2 : ∑ j ∈ Finset.Icc 1 d, (cZ d η M j / cStar d η M) * ε ^ (j * M - 1) *
            (((j * M : ℕ) : ℝ) * Real.exp (((j * M : ℕ) : ℝ) * y (Fin.last n)) * v (Fin.last n)) =
          ∑ j ∈ Finset.Icc 1 d, (cZ d η M j / cStar d η M) * ε ^ (j * M - 1) *
            ((j * M : ℕ) : ℝ) * Real.exp (((j * M : ℕ) : ℝ) * y (Fin.last n)) * v (Fin.last n) :=
        Finset.sum_congr rfl (fun _ _ => by ring)
      rw [h1, h2]; simp_rw [add_mul, Finset.sum_mul, mul_assoc]; ring
    · intro i
      have hfun : (fun w => G ε w (Fin.castSucc i)) = fun w =>
          evalLaurent (eraseMonoPoly w_star (lsys i)) (expVec (Fin.init w)) +
          (ε * Real.exp (1 * w (Fin.last n))) *
            (wCoeff w_star (lsys i) * evalLaurentMono w_star (expVec (Fin.init w))) := by
        funext w; simp [G]
      rw [hfun]
      have hd1 := hasFDerivAt_evalLaurent_init (eraseMonoPoly w_star (lsys i)) y
      have hd2a := (hasFDerivAt_exp_last 1 y).const_mul ε
      have hd2b := (hasFDerivAt_evalLaurentMono_init w_star y).const_mul (wCoeff w_star (lsys i))
      have hd2 := hd2a.mul hd2b
      convert hd1.add hd2 using 1
      ext v
      simp only [JG, Matrix.of_apply, Fin.sum_univ_castSucc,
        Fin.lastCases_castSucc, Fin.lastCases_last, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply,
        projCoord_apply, smul_eq_mul, one_mul, Finset.mul_sum, add_mul, Finset.sum_add_distrib]
      simp_rw [mul_assoc]
      ring
  -- Uniform convergence of JG ε to JG₀ on closedBall (y₀ r_idx) 1
  have hJG_unif : ∀ r_idx, ∀ tol > 0, ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ∀ y ∈ Metric.closedBall (y₀ r_idx) 1, ∀ r c, |JG ε y r c - JG₀ y r c| ≤ tol := by
    intro r_idx tol htol
    set W_max : ℝ := |w₀ r_idx| + 1
    obtain ⟨C_m, hC_m_pos, hC_m⟩ :=
      exists_abs_bound_on_closedBall (continuous_evalLaurentMono_init w_star) (y₀ r_idx) 1
    let C_w : ℝ := (∑ i : Fin n, |wCoeff w_star (lsys i)| * (1 + ∑ j : Fin n, |(w_star j : ℝ)|)) + 1
    have hC_w_pos : 0 < C_w := by
      have : 0 ≤ ∑ i : Fin n, |wCoeff w_star (lsys i)| * (1 + ∑ j : Fin n, |(w_star j : ℝ)|) :=
        Finset.sum_nonneg (fun _ _ => mul_nonneg (abs_nonneg _)
          (add_nonneg zero_le_one (Finset.sum_nonneg (fun _ _ => abs_nonneg _))))
      linarith
    have hC_wi : ∀ i : Fin n, |wCoeff w_star (lsys i)| ≤ C_w := by
      intro i
      have h1 : |wCoeff w_star (lsys i)| ≤ |wCoeff w_star (lsys i)| *
          (1 + ∑ j : Fin n, |(w_star j : ℝ)|) := by
        have hs : 0 ≤ ∑ j : Fin n, |(w_star j : ℝ)| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
        nlinarith [abs_nonneg (wCoeff w_star (lsys i))]
      have h2 := Finset.single_le_sum (f := fun r : Fin n =>
          |wCoeff w_star (lsys r)| * (1 + ∑ j : Fin n, |(w_star j : ℝ)|))
        (fun _ _ => mul_nonneg (abs_nonneg _)
          (add_nonneg zero_le_one (Finset.sum_nonneg (fun _ _ => abs_nonneg _))))
        (Finset.mem_univ i)
      linarith
    have hC_wij : ∀ i j : Fin n, |wCoeff w_star (lsys i) * (w_star j : ℝ)| ≤ C_w := by
      intro i j
      rw [abs_mul]
      have h1 : |(w_star j : ℝ)| ≤ 1 + ∑ s : Fin n, |(w_star s : ℝ)| := by
        have := Finset.single_le_sum (f := fun s : Fin n => |(w_star s : ℝ)|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
        linarith
      have h2 : |wCoeff w_star (lsys i)| * |(w_star j : ℝ)| ≤
          |wCoeff w_star (lsys i)| * (1 + ∑ s : Fin n, |(w_star s : ℝ)|) :=
        mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      have h3 := Finset.single_le_sum (f := fun r : Fin n =>
          |wCoeff w_star (lsys r)| * (1 + ∑ s : Fin n, |(w_star s : ℝ)|))
        (fun _ _ => mul_nonneg (abs_nonneg _)
          (add_nonneg zero_le_one (Finset.sum_nonneg (fun _ _ => abs_nonneg _))))
        (Finset.mem_univ i)
      linarith
    let C_sum : ℝ := (∑ j ∈ Finset.Icc 1 d, |cZ d η M j / cStar d η M| * ((j * M : ℕ) : ℝ) *
      Real.exp (((j * M : ℕ) : ℝ) * W_max)) + Real.exp W_max * C_w * C_m + 1
    have hC_sum_pos : 0 < C_sum := by
      have : 0 ≤ ∑ j ∈ Finset.Icc 1 d, |cZ d η M j / cStar d η M| * ((j * M : ℕ) : ℝ) *
          Real.exp (((j * M : ℕ) : ℝ) * W_max) :=
        Finset.sum_nonneg (fun _ _ => by positivity)
      have : 0 ≤ Real.exp W_max * C_w * C_m := by positivity
      linarith
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨min 1 (tol / C_sum), by positivity, fun ε hε_dist hε_mem => ?_⟩
    have hε_pos : 0 < ε := hε_mem
    rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos] at hε_dist
    have hε_le1 : ε ≤ 1 := le_of_lt (lt_of_lt_of_le hε_dist (min_le_left _ _))
    have hε_le_tol : ε * C_sum ≤ tol := by
      have hlt : ε < tol / C_sum := lt_of_lt_of_le hε_dist (min_le_right _ _)
      have := (lt_div_iff₀ hC_sum_pos).mp hlt
      linarith
    intro y hy r c
    have hyW : y (Fin.last n) ≤ W_max := by
      have hdist : |y (Fin.last n) - w₀ r_idx| ≤ 1 := by
        have := norm_le_pi_norm (y - y₀ r_idx) (Fin.last n)
        have hd : ‖y - y₀ r_idx‖ ≤ 1 := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hy
        simpa [y₀, Real.norm_eq_abs] using this.trans hd
      linarith [(abs_le.mp hdist).2, le_abs_self (w₀ r_idx)]
    have hexp_W : Real.exp (y (Fin.last n)) ≤ Real.exp W_max := Real.exp_le_exp.mpr hyW
    refine Fin.lastCases ?_ ?_ r
    · refine Fin.lastCases ?_ ?_ c
      · -- Bottom-right
        simp only [JG, JG₀, Matrix.of_apply, Fin.lastCases_last, add_sub_cancel_left]
        calc |∑ j ∈ Finset.Icc 1 d, (cZ d η M j / cStar d η M) * ε ^ (j * M - 1) *
              ((j * M : ℕ) : ℝ) * Real.exp (((j * M : ℕ) : ℝ) * y (Fin.last n))|
            ≤ ∑ j ∈ Finset.Icc 1 d, |(cZ d η M j / cStar d η M) * ε ^ (j * M - 1) *
              ((j * M : ℕ) : ℝ) * Real.exp (((j * M : ℕ) : ℝ) * y (Fin.last n))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j ∈ Finset.Icc 1 d, ε * (|cZ d η M j / cStar d η M| * ((j * M : ℕ) : ℝ) *
              Real.exp (((j * M : ℕ) : ℝ) * W_max)) := by
              refine Finset.sum_le_sum (fun j hj => ?_)
              have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
              have hjM2 : 2 ≤ j * M := by nlinarith
              have hjM1 : 1 ≤ j * M - 1 := by omega
              have hε_pow : ε ^ (j * M - 1) ≤ ε := by
                simpa using pow_le_pow_of_le_one (le_of_lt hε_pos) hε_le1 hjM1
              have hjM_nn : |((j * M : ℕ) : ℝ)| = ((j * M : ℕ) : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos (pow_pos hε_pos _),
                hjM_nn, abs_of_pos (Real.exp_pos _)]
              have hexp_j : Real.exp (((j * M : ℕ) : ℝ) * y (Fin.last n)) ≤
                  Real.exp (((j * M : ℕ) : ℝ) * W_max) :=
                Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hyW (Nat.cast_nonneg _))
              calc |cZ d η M j / cStar d η M| * ε ^ (j * M - 1) * ((j * M : ℕ) : ℝ) *
                    Real.exp (((j * M : ℕ) : ℝ) * y (Fin.last n))
                  ≤ |cZ d η M j / cStar d η M| * ε * ((j * M : ℕ) : ℝ) *
                    Real.exp (((j * M : ℕ) : ℝ) * W_max) := by
                      refine mul_le_mul ?_ hexp_j (le_of_lt (Real.exp_pos _)) (by positivity)
                      exact mul_le_mul_of_nonneg_right
                        (mul_le_mul_of_nonneg_left hε_pow (abs_nonneg _)) (Nat.cast_nonneg _)
                _ = ε * (|cZ d η M j / cStar d η M| * ((j * M : ℕ) : ℝ) *
                    Real.exp (((j * M : ℕ) : ℝ) * W_max)) := by ring
          _ = ε * ∑ j ∈ Finset.Icc 1 d, |cZ d η M j / cStar d η M| * ((j * M : ℕ) : ℝ) *
              Real.exp (((j * M : ℕ) : ℝ) * W_max) := (Finset.mul_sum _ _ _).symm
          _ ≤ ε * C_sum := by
              refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hε_pos)
              have : 0 ≤ Real.exp W_max * C_w * C_m := by positivity
              dsimp [C_sum]; linarith
          _ ≤ tol := hε_le_tol
      · -- Bottom-left: identical!
        intro j
        simp only [JG, JG₀, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc,
          sub_self, abs_zero]
        exact le_of_lt htol
    · intro i
      refine Fin.lastCases ?_ ?_ c
      · -- Top-right
        simp only [JG, JG₀, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last, sub_zero]
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos hε_pos, abs_of_pos (Real.exp_pos _)]
        have hle_sum : Real.exp W_max * C_w * C_m ≤ C_sum := by
          have : 0 ≤ ∑ j ∈ Finset.Icc 1 d, |cZ d η M j / cStar d η M| * ((j * M : ℕ) : ℝ) *
              Real.exp (((j * M : ℕ) : ℝ) * W_max) := Finset.sum_nonneg (fun _ _ => by positivity)
          dsimp [C_sum]; linarith
        calc ε * Real.exp (y (Fin.last n)) *
              (|wCoeff w_star (lsys i)| * |evalLaurentMono w_star (expVec (Fin.init y))|)
            ≤ ε * Real.exp W_max * (C_w * C_m) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hexp_W (le_of_lt hε_pos))
                (mul_le_mul (hC_wi i) (hC_m y hy) (abs_nonneg _) (le_of_lt hC_w_pos))
                (by positivity) (by positivity)
          _ = ε * (Real.exp W_max * C_w * C_m) := by ring
          _ ≤ ε * C_sum := mul_le_mul_of_nonneg_left hle_sum (le_of_lt hε_pos)
          _ ≤ tol := hε_le_tol
      · -- Top-left
        intro j
        simp only [JG, JG₀, Matrix.of_apply, Fin.lastCases_castSucc, add_sub_cancel_left]
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos hε_pos, abs_of_pos (Real.exp_pos _)]
        have hle_sum : Real.exp W_max * C_w * C_m ≤ C_sum := by
          have : 0 ≤ ∑ j ∈ Finset.Icc 1 d, |cZ d η M j / cStar d η M| * ((j * M : ℕ) : ℝ) *
              Real.exp (((j * M : ℕ) : ℝ) * W_max) := Finset.sum_nonneg (fun _ _ => by positivity)
          dsimp [C_sum]; linarith
        calc ε * Real.exp (y (Fin.last n)) *
              (|wCoeff w_star (lsys i) * (w_star j : ℝ)| * |evalLaurentMono w_star (expVec (Fin.init y))|)
            ≤ ε * Real.exp W_max * (C_w * C_m) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hexp_W (le_of_lt hε_pos))
                (mul_le_mul (hC_wij i j) (hC_m y hy) (abs_nonneg _) (le_of_lt hC_w_pos))
                (by positivity) (by positivity)
          _ = ε * (Real.exp W_max * C_w * C_m) := by ring
          _ ≤ ε * C_sum := mul_le_mul_of_nonneg_left hle_sum (le_of_lt hε_pos)
          _ ≤ tol := hε_le_tol
  -- Apply exists_roots_near_of_c1_limit
  have hev := exists_roots_near_of_c1_limit (l := nhdsWithin (0 : ℝ) (Set.Ioi 0))
    G JG G₀ JG₀ y₀ hinj_y₀
    (fun r_idx => by
      funext r
      refine Fin.lastCases ?_ ?_ r
      · have hinit : Fin.init (y₀ r_idx) = u₀ r_idx := by funext j; simp [y₀, Fin.init]
        simp [G₀, hinit, hexp_u₀ r_idx, y₀, hexp_w₀ r_idx]
      · intro i
        have hinit : Fin.init (y₀ r_idx) = u₀ r_idx := by funext j; simp [y₀, Fin.init]
        simpa [G₀, eraseMonoSystem, hinit, hexp_u₀ r_idx] using (hok_off r_idx).2.1 i)
    (fun r_idx => by
      refine lower_block_tri_ker_trivial (JG₀ (y₀ r_idx)) ?_ (fun i => by simp [JG₀]) ?_
      · intro v hv
        have hinit : Fin.init (y₀ r_idx) = u₀ r_idx := by funext j; simp [y₀, Fin.init]
        exact (hok_off r_idx).2.2 v (fun i => by
          simpa [JG₀, eraseMonoSystem, hinit, hexp_u₀ r_idx] using hv i)
      · have hinit : Fin.init (y₀ r_idx) = u₀ r_idx := by funext j; simp [y₀, Fin.init]
        simp [JG₀, hinit, hexp_u₀ r_idx, y₀, hexp_w₀ r_idx])
    (fun _ r c => by
      refine Fin.lastCases ?_ ?_ r
      · refine Fin.lastCases ?_ ?_ c
        · simp only [JG₀, Matrix.of_apply, Fin.lastCases_last]
          exact ((continuous_evalLaurentMono_init w_star).mul
            (Real.continuous_exp.comp (continuous_apply (Fin.last n)))).continuousAt
        · intro j
          simp only [JG₀, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc]
          exact ((continuous_const.mul (continuous_evalLaurentMono_init w_star)).mul
            (Real.continuous_exp.comp (continuous_apply (Fin.last n)))).continuousAt
      · intro i
        refine Fin.lastCases ?_ ?_ c
        · simp only [JG₀, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last]
          exact continuousAt_const
        · intro j
          simp only [JG₀, Matrix.of_apply, Fin.lastCases_castSucc]
          exact (continuous_logDerivLaurent_init (eraseMonoPoly w_star (lsys i)) j).continuousAt)
    1 zero_lt_one
    (fun _ => Eventually.of_forall (fun ε y _ => hderiv ε y))
    (fun r_idx => by
      rw [tendsto_pi_nhds]
      intro r
      refine Fin.lastCases ?_ ?_ r
      · simp only [G, G₀, Fin.snoc_last]
        have htail : Tendsto (fun ε : ℝ => ∑ j ∈ Finset.Icc 1 d,
            (cZ d η M j / cStar d η M) * ε ^ (j * M - 1) *
              Real.exp (((j * M : ℕ) : ℝ) * y₀ r_idx (Fin.last n)))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
          refine tendsto_finset_sum_zero (fun j hj => ?_)
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          have hpow0 : Tendsto (fun ε : ℝ => ε ^ (j * M - 1)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
            have hjM2 : 2 ≤ j * M := by nlinarith
            have hne : j * M - 1 ≠ 0 := by omega
            have hc := ((continuous_pow (j * M - 1)).continuousWithinAt
              (s := Set.Ioi (0 : ℝ)) (x := (0 : ℝ))).tendsto
            simpa [zero_pow hne] using hc
          simpa using (tendsto_const_nhds.mul hpow0).mul tendsto_const_nhds
        simpa using tendsto_const_nhds.add htail
      · intro i
        simp only [G, G₀, Fin.snoc_castSucc]
        have h0 : Tendsto (fun ε : ℝ => ε * Real.exp (y₀ r_idx (Fin.last n)) *
            (wCoeff w_star (lsys i) * evalLaurentMono w_star (expVec (Fin.init (y₀ r_idx)))))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
          have hid : Tendsto (fun ε : ℝ => ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
            tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto (0 : ℝ))
          simpa using (hid.mul tendsto_const_nhds).mul tendsto_const_nhds
        simpa using tendsto_const_nhds.add h0)
    hJG_unif 1 zero_lt_one
  -- Also pick ε small enough so ε * exp(|w₀ r| + 1) < 1/2 for all r
  have hz_small : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ∀ r : Fin R_off, ε * Real.exp (|w₀ r| + 1) < 1 / 2 := by
    rw [Filter.eventually_all]
    intro r
    have ht : Tendsto (fun ε : ℝ => ε * Real.exp (|w₀ r| + 1)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hid : Tendsto (fun ε : ℝ => ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto (0 : ℝ))
      simpa using hid.mul tendsto_const_nhds
    exact ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hcomb := hev.and hz_small
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hcomb
  obtain ⟨ε_off, hε_off_pos, hε_off⟩ := hcomb
  refine ⟨ε_off, hε_off_pos, fun ε hε => ?_⟩
  have hmem : dist ε 0 < ε_off := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε.1]; exact hε.2
  obtain ⟨⟨roots_y, hinj_y, hball_y, hok_y⟩, hz_bnd⟩ := hε_off hmem hε.1
  let mapRoot : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) :=
    fun y => Fin.snoc (expVec (Fin.init y)) (ε * Real.exp (y (Fin.last n)))
  have hmap_inj : Function.Injective mapRoot := by
    intro a b hab
    funext k
    refine Fin.lastCases ?_ ?_ k
    · have hl := congrFun hab (Fin.last n)
      simp only [mapRoot, Fin.snoc_last] at hl
      exact Real.exp_injective ((mul_right_inj' hε.1.ne').mp hl)
    · intro i
      have hi := congrFun hab (Fin.castSucc i)
      simp only [mapRoot, Fin.snoc_castSucc, expVec, Fin.init] at hi
      exact Real.exp_injective hi
  refine ⟨fun r => mapRoot (roots_y r), hmap_inj.comp hinj_y, ?_, ?_⟩
  · intro r_idx
    set y := roots_y r_idx
    set x := expVec (Fin.init y)
    set z := ε * Real.exp (y (Fin.last n))
    have hGy := (hok_y r_idx).1
    have hJGy := (hok_y r_idx).2
    have hz_pos : 0 < z := mul_pos hε.1 (Real.exp_pos _)
    have hsw_id : ∀ y' : Fin (n + 1) → ℝ,
        evalLaurent (switchPoly w_star d η M ε)
          (Fin.snoc (expVec (Fin.init y')) (ε * Real.exp (y' (Fin.last n)))) / (cStar d η M * ε) =
        G ε y' (Fin.last n) := by
      intro y'
      rw [evalLaurent_switchPoly w_star d η hM ε, add_div, Finset.sum_div]
      simp only [G, Fin.snoc_last]
      have h1 : cStar d η M * (evalLaurentMono w_star (expVec (Fin.init y')) *
          (ε * Real.exp (y' (Fin.last n))) - ε) / (cStar d η M * ε) =
          evalLaurentMono w_star (expVec (Fin.init y')) * Real.exp (y' (Fin.last n)) - 1 := by
        field_simp [hcStar_ne, hε.1.ne']
      have h2 : ∀ j ∈ Finset.Icc 1 d,
          cZ d η M j * (ε * Real.exp (y' (Fin.last n))) ^ (j * M) / (cStar d η M * ε) =
          (cZ d η M j / cStar d η M) * ε ^ (j * M - 1) *
            Real.exp (((j * M : ℕ) : ℝ) * y' (Fin.last n)) := by
        intro j hj
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hpow_ε : ε ^ (j * M) = ε ^ (j * M - 1) * ε := by
          have h1jM : 1 ≤ j * M := by nlinarith
          have : j * M = (j * M - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ]
        rw [mul_pow, hpow_ε, ← Real.exp_nat_mul]
        field_simp [hcStar_ne, hε.1.ne']
      rw [h1, Finset.sum_congr rfl h2]
    have hsw_zero : evalLaurent (switchPoly w_star d η M ε) (Fin.snoc x z) = 0 := by
      have hlast0 : G ε y (Fin.last n) = 0 := congrFun hGy (Fin.last n)
      rw [← hsw_id y] at hlast0
      exact (div_eq_zero_iff.mp hlast0).resolve_right (mul_ne_zero hcStar_ne hε.1.ne')
    refine ⟨fun k => Fin.lastCases (motive := fun k => 0 < mapRoot y k)
      (by simpa [mapRoot, z] using hz_pos) (fun i => by simp [mapRoot, expVec_pos]) k, ?_, ?_⟩
    · intro idx
      refine Fin.lastCases ?_ ?_ idx
      · simpa [liftedSys, mapRoot, x, z] using hsw_zero
      · intro i
        have hi := congrFun hGy (Fin.castSucc i)
        simpa [liftedSys, mapRoot, G, evalLaurent_liftEq, x, z] using hi
    · intro v hv
      -- Here log z = log ε + w, so chart derivative IS literally the identity in v!
      have hv0 : (JG ε y).mulVec v = 0 := by
        funext r
        refine Fin.lastCases ?_ ?_ r
        · have hchain : HasFDerivAt
              (fun y' : Fin (n + 1) → ℝ =>
                evalLaurent (switchPoly w_star d η M ε)
                  (Fin.snoc (expVec (Fin.init y')) (ε * Real.exp (y' (Fin.last n)))) /
                  (cStar d η M * ε))
              ((projCoord (Fin.last n)).comp (mulVecCLM (JG ε y))) y := by
            have hEq : (fun y' : Fin (n + 1) → ℝ =>
                evalLaurent (switchPoly w_star d η M ε)
                  (Fin.snoc (expVec (Fin.init y')) (ε * Real.exp (y' (Fin.last n)))) /
                  (cStar d η M * ε)) = fun y' => G ε y' (Fin.last n) := funext hsw_id
            rw [hEq]
            exact (projCoord (Fin.last n)).hasFDerivAt.comp y (hderiv ε y)
          let φ_aff : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) :=
            fun y' => Fin.snoc (Fin.init y') (Real.log ε + y' (Fin.last n))
          have hφ_fd : HasFDerivAt φ_aff (ContinuousLinearMap.id ℝ (Fin (n + 1) → ℝ)) y := by
            have hid_pi : ContinuousLinearMap.id ℝ (Fin (n + 1) → ℝ) = ContinuousLinearMap.pi projCoord := by
              ext v k; simp
            rw [hid_pi, hasFDerivAt_pi]
            intro k; refine Fin.lastCases ?_ ?_ k
            · have hrew : (fun y' => φ_aff y' (Fin.last n)) =
                  fun y' => Real.log ε + y' (Fin.last n) := by funext y'; simp [φ_aff]
              rw [hrew]
              have hadd := (hasFDerivAt_const (Real.log ε) y).add
                (projCoord (Fin.last n)).hasFDerivAt
              rw [zero_add] at hadd
              exact hadd
            · intro i
              have hrew : (fun y' => φ_aff y' (Fin.castSucc i)) = fun y' => y' (Fin.castSucc i) := by
                funext y'; simp [φ_aff, Fin.init]
              rw [hrew]
              exact (projCoord (Fin.castSucc i)).hasFDerivAt
          have hφ_exp : ∀ y' : Fin (n + 1) → ℝ,
              expVec (φ_aff y') = Fin.snoc (expVec (Fin.init y')) (ε * Real.exp (y' (Fin.last n))) := by
            intro y'; funext k
            refine Fin.lastCases ?_ ?_ k
            · simp [expVec, φ_aff, Real.exp_add, Real.exp_log hε.1]
            · intro i; simp [expVec, φ_aff, Fin.init]
          have hsw_fd : HasFDerivAt
              (fun y' => evalLaurent (switchPoly w_star d η M ε)
                (Fin.snoc (expVec (Fin.init y')) (ε * Real.exp (y' (Fin.last n)))) /
                (cStar d η M * ε))
              ((1 / (cStar d η M * ε)) • ((∑ k : Fin (n + 1),
                  (logDerivLaurent (switchPoly w_star d η M ε) k (Fin.snoc x z)) •
                    projCoord k).comp
                  (ContinuousLinearMap.id ℝ (Fin (n + 1) → ℝ)))) y := by
            have hrew : (fun y' => evalLaurent (switchPoly w_star d η M ε)
                (Fin.snoc (expVec (Fin.init y')) (ε * Real.exp (y' (Fin.last n)))) /
                (cStar d η M * ε)) =
                fun y' => (1 / (cStar d η M * ε)) *
                  evalLaurent (switchPoly w_star d η M ε) (expVec (φ_aff y')) := by
              funext y'; rw [hφ_exp]; ring
            rw [hrew]
            have h1 := hasFDerivAt_evalLaurent_expVec (switchPoly w_star d η M ε) (φ_aff y)
            rw [hφ_exp y] at h1
            exact (h1.comp y hφ_fd).const_mul (1 / (cStar d η M * ε))
          have huniq := hchain.unique hsw_fd
          have happly := congrArg (fun L => L v) huniq
          simp only [ContinuousLinearMap.comp_apply, projCoord_apply,
            ContinuousLinearMap.id_apply, mulVecCLM_apply, ContinuousLinearMap.smul_apply,
            ContinuousLinearMap.coe_sum', Finset.sum_apply, smul_eq_mul] at happly
          have hvl := hv (Fin.last n)
          simp only [liftedSys, Fin.snoc_last, mapRoot] at hvl
          change (JG ε y).mulVec v (Fin.last n) = 0
          rw [happly, hvl, mul_zero]
        · intro i
          have hi := hv (Fin.castSucc i)
          simp only [liftedSys, Fin.snoc_castSucc, mapRoot, x, z] at hi
          rw [Fin.sum_univ_castSucc] at hi
          simp only [JG, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_castSucc,
            Fin.lastCases_castSucc, Fin.lastCases_last]
          have hterm_eq : ∀ j : Fin n,
              (logDerivLaurent (eraseMonoPoly w_star (lsys i)) j x +
                z * (wCoeff w_star (lsys i) * (w_star j : ℝ) * evalLaurentMono w_star x)) *
                v (Fin.castSucc j) =
              logDerivLaurent (liftEq w_star (lsys i)) (Fin.castSucc j) (Fin.snoc x z) *
                v (Fin.castSucc j) := by
            intro j; rw [logDerivLaurent_liftEq_castSucc]
          have hlast_eq : z * (wCoeff w_star (lsys i) * evalLaurentMono w_star x) * v (Fin.last n) =
              logDerivLaurent (liftEq w_star (lsys i)) (Fin.last n) (Fin.snoc x z) * v (Fin.last n) := by
            rw [logDerivLaurent_liftEq_last]
          rw [Finset.sum_congr rfl (fun j _ => hterm_eq j), hlast_eq]
          exact hi
      exact hJGy v hv0
  · intro r_idx
    have hyW : roots_y r_idx (Fin.last n) ≤ |w₀ r_idx| + 1 := by
      have hdist : |roots_y r_idx (Fin.last n) - w₀ r_idx| ≤ 1 := by
        have := norm_le_pi_norm (roots_y r_idx - y₀ r_idx) (Fin.last n)
        have hd : ‖roots_y r_idx - y₀ r_idx‖ ≤ 1 := by
          simpa [dist_eq_norm] using Metric.mem_closedBall.mp (hball_y r_idx)
        simpa [y₀, Real.norm_eq_abs] using this.trans hd
      linarith [(abs_le.mp hdist).2, le_abs_self (w₀ r_idx)]
    simp only [mapRoot, Fin.snoc_last]
    calc ε * Real.exp (roots_y r_idx (Fin.last n))
        ≤ ε * Real.exp (|w₀ r_idx| + 1) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hyW) (le_of_lt hε.1)
      _ < 1 / 2 := hz_bnd r_idx

/-- Unified root existence for `liftedSys d η M ε` for any `d ≥ 0`:
    yields `d * R_on + R_off` distinct nondegenerate positive roots for all small `η > 0`,
    large `M ≥ M₀(η)`, and small `ε ∈ (0, ε₀(η, M))`. -/
lemma liftedSys_has_roots {n R_on R_off : ℕ} (lsys : LaurentSystem n) (w_star : Fin n → ℤ)
    (roots_on : Fin R_on → (Fin n → ℝ))
    (hinj_on : Function.Injective roots_on)
    (hok_on : ∀ r, IsNondegenPosLaurentRoot lsys (roots_on r))
    (roots_off : Fin R_off → (Fin n → ℝ))
    (hinj_off : Function.Injective roots_off)
    (hok_off : ∀ r, IsNondegenPosLaurentRoot (eraseMonoSystem w_star lsys) (roots_off r))
    (d : ℕ) :
    ∃ η₀ > 0, ∀ η ∈ Set.Ioo 0 η₀,
      ∃ M₀ : ℕ, ∀ M ≥ M₀,
        ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀,
          ∃ roots : Fin (d * R_on + R_off) → (Fin (n + 1) → ℝ),
            Function.Injective roots ∧
            ∀ r, IsNondegenPosLaurentRoot (liftedSys lsys w_star d η M ε) (roots r) := by
  obtain ⟨η₀, hη₀_pos, hη₀⟩ := stage2_combined_ON_roots lsys w_star roots_on hinj_on hok_on d
  refine ⟨η₀, hη₀_pos, fun η hη => ?_⟩
  obtain ⟨M₀, hM₀⟩ := hη₀ η hη
  refine ⟨max M₀ 2, fun M hM => ?_⟩
  have hM2 : 2 ≤ M := le_trans (le_max_right _ _) hM
  obtain ⟨roots_0, hinj_0, hok_0, hz_0⟩ := hM₀ M (le_trans (le_max_left _ _) hM)
  obtain ⟨ε_on, hε_on_pos, hε_on⟩ :=
    stage3a_persist_ON_roots lsys w_star d hη.1 hM2 roots_0 hinj_0 hok_0 hz_0
  obtain ⟨ε_off, hε_off_pos, hε_off⟩ :=
    stage3b_OFF_roots lsys w_star roots_off hinj_off hok_off d hη.1 hM2
  refine ⟨min ε_on ε_off, by positivity, fun ε hε => ?_⟩
  obtain ⟨r_on, hinj_r_on, hok_r_on, hz_r_on⟩ :=
    hε_on ε ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩
  obtain ⟨r_off, hinj_r_off, hok_r_off, hz_r_off⟩ :=
    hε_off ε ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_right _ _)⟩
  refine ⟨Fin.append r_on r_off, ?_, ?_⟩
  · intro a b
    refine Fin.addCases (fun a1 => ?_) (fun a2 => ?_) a <;>
      refine Fin.addCases (fun b1 => ?_) (fun b2 => ?_) b <;> intro hab
    · simp only [Fin.append_left] at hab
      rw [hinj_r_on hab]
    · simp only [Fin.append_left, Fin.append_right] at hab
      have hlast := congrFun hab (Fin.last n)
      linarith [hz_r_on a1, hz_r_off b2]
    · simp only [Fin.append_left, Fin.append_right] at hab
      have hlast := congrFun hab (Fin.last n)
      linarith [hz_r_on b1, hz_r_off a2]
    · simp only [Fin.append_right] at hab
      rw [hinj_r_off hab]
  · intro idx
    refine Fin.addCases (fun a => ?_) (fun b => ?_) idx
    · simpa only [Fin.append_left] using hok_r_on a
    · simpa only [Fin.append_right] using hok_r_off b

/-! ## Section 8: Grand Master Theorem — Universal `d`-Fold Monomial-Switching Lift -/

/-- **Universal `d`-Fold Monomial-Switching Lift Theorem.**
    Any switchable Laurent system in `n` variables of codimension `k` with `(R_on, R_off)` roots
    lifts, for any `d ≥ 1`, to a switchable Laurent system in `n + 1` variables of codimension
    `k + d - 1` with `(d * R_on + R_off, (d - 1) * R_on + R_off)` roots. -/
theorem SwitchableSystem.lift {n k R_on R_off : ℕ}
    (h : SwitchableSystem n k R_on R_off) (d : ℕ) (hd : 1 ≤ d) :
    SwitchableSystem (n + 1) (k + d - 1) (d * R_on + R_off) ((d - 1) * R_on + R_off) := by
  obtain ⟨lsys, S, w_star, hsub, h0S, hwS, hw0, hcard, ⟨roots_on, hinj_on, hok_on⟩,
    ⟨roots_off, hinj_off, hok_off⟩⟩ := h
  -- Apply liftedSys_has_roots simultaneously to d (ON) and d - 1 (OFF)!
  obtain ⟨η_d, hη_d_pos, hη_d⟩ :=
    liftedSys_has_roots lsys w_star roots_on hinj_on hok_on roots_off hinj_off hok_off d
  obtain ⟨η_p, hη_p_pos, hη_p⟩ :=
    liftedSys_has_roots lsys w_star roots_on hinj_on hok_on roots_off hinj_off hok_off (d - 1)
  set η : ℝ := min η_d η_p / 2
  have hmin_η : 0 < min η_d η_p := lt_min hη_d_pos hη_p_pos
  have hη_pos : 0 < η := half_pos hmin_η
  have hη_in_d : η ∈ Set.Ioo 0 η_d := ⟨hη_pos, by dsimp only [η]; linarith [min_le_left η_d η_p]⟩
  have hη_in_p : η ∈ Set.Ioo 0 η_p := ⟨hη_pos, by dsimp only [η]; linarith [min_le_right η_d η_p]⟩
  obtain ⟨M_d, hM_d⟩ := hη_d η hη_in_d
  obtain ⟨M_p, hM_p⟩ := hη_p η hη_in_p
  set M : ℕ := max (max M_d M_p) 2
  have hM2 : 2 ≤ M := le_max_right _ _
  obtain ⟨ε_d, hε_d_pos, hε_d⟩ := hM_d M ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨ε_p, hε_p_pos, hε_p⟩ := hM_p M ((le_max_right _ _).trans (le_max_left _ _))
  set ε : ℝ := min ε_d ε_p / 2
  have hmin_ε : 0 < min ε_d ε_p := lt_min hε_d_pos hε_p_pos
  have hε_pos : 0 < ε := half_pos hmin_ε
  have hε_in_d : ε ∈ Set.Ioo 0 ε_d := ⟨hε_pos, by dsimp only [ε]; linarith [min_le_left ε_d ε_p]⟩
  have hε_in_p : ε ∈ Set.Ioo 0 ε_p := ⟨hε_pos, by dsimp only [ε]; linarith [min_le_right ε_d ε_p]⟩
  obtain ⟨r_on, hinj_r_on, hok_r_on⟩ := hε_d ε hε_in_d
  obtain ⟨r_off, hinj_r_off, hok_r_off⟩ := hε_p ε hε_in_p
  -- Define lifted support S_new and distinguished top monomial w_new = z^{d M}
  let S_base : Finset (Fin (n + 1) → ℤ) := (S.erase w_star).image embBase
  let S_z : Finset (Fin (n + 1) → ℤ) :=
    (Finset.Icc 1 d).image (fun j : ℕ => embZ (n := n) ((j * M : ℕ) : ℤ))
  let S_new : Finset (Fin (n + 1) → ℤ) := insert (embStar w_star) (S_base ∪ S_z)
  let w_new : Fin (n + 1) → ℤ := embZ (n := n) ((d * M : ℕ) : ℤ)
  have hsub_new : ∀ i : Fin (n + 1), (liftedSys lsys w_star d η M ε i).support ⊆ S_new := by
    intro idx γ hγ
    refine Fin.lastCases ?_ ?_ idx hγ
    · intro hγ
      simp only [liftedSys, Fin.snoc_last, switchPoly, Finset.mem_insert] at hγ
      rcases hγ with rfl | rfl | hz
      · refine Finset.mem_insert_of_mem (Finset.mem_union_left _ ?_)
        refine Finset.mem_image.mpr ⟨0, Finset.mem_erase.mpr ⟨hw0.symm, h0S⟩, embBase_zero⟩
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hz)
    · intro i hγ
      simp only [liftedSys, Fin.snoc_castSucc, liftEq, Finset.mem_image] at hγ
      obtain ⟨α, hα, rfl⟩ := hγ
      unfold liftExp
      split_ifs with hαw
      · exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem (Finset.mem_union_left _ ?_)
        exact Finset.mem_image.mpr ⟨α, Finset.mem_erase.mpr ⟨hαw, hsub i hα⟩, rfl⟩
  have h0_new : (0 : Fin (n + 1) → ℤ) ∈ S_new :=
    Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨0, Finset.mem_erase.mpr ⟨hw0.symm, h0S⟩, embBase_zero⟩))
  have hw_new_mem : w_new ∈ S_new :=
    Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨d, Finset.mem_Icc.mpr ⟨hd, le_rfl⟩, rfl⟩))
  have hw_new_ne : w_new ≠ 0 := embZ_mul_ne_zero hd hM2
  have hcard_new : S_new.card ≤ (n + 1) + (k + d - 1) + 1 := by
    have h1 : S_new.card ≤ 1 + (S_base ∪ S_z).card := by
      dsimp only [S_new]
      have := Finset.card_insert_le (embStar w_star) (S_base ∪ S_z)
      omega
    have h2 : (S_base ∪ S_z).card ≤ S_base.card + S_z.card := Finset.card_union_le _ _
    have h3 : S_base.card ≤ (S.erase w_star).card := Finset.card_image_le
    have h4 : (S.erase w_star).card = S.card - 1 := Finset.card_erase_of_mem hwS
    have h5 : S_z.card ≤ (Finset.Icc 1 d).card := Finset.card_image_le
    have h6 : (Finset.Icc 1 d).card = d := by simp
    have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨w_star, hwS⟩
    omega
  refine ⟨liftedSys lsys w_star d η M ε, S_new, w_new, hsub_new, h0_new, hw_new_mem, hw_new_ne,
    hcard_new, ⟨r_on, hinj_r_on, hok_r_on⟩,
    ⟨r_off, hinj_r_off, fun r =>
      (isNondegenPosLaurentRoot_erase_liftedSys lsys w_star hd hη_pos hM2 ε (r_off r)).mpr
        (hok_r_off r)⟩⟩

end MonomialSwitching
