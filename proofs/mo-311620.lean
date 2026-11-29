import OMAStatements.S_mo_311620
import Mathlib

-- Credit: @jsnider3

namespace OMAmo311620

open Matrix Finset
open OMA.S_mo_311620

lemma principal {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    (1 - M).det = ∑ T : Finset ι, (-1 : ℝ) ^ T.card *
      (M.submatrix (Subtype.val : T → ι) Subtype.val).det := by
  classical
  rw [sub_eq_add_neg, add_comm]
  let D := (detRowAlternating : (ι → ℝ) [⋀^ι]→ₗ[ℝ] ℝ)
  change D ((fun i => (-M) i) + (fun i => (1 : Matrix ι ι ℝ) i)) = _
  rw [D.map_add_univ]
  apply sum_congr rfl
  intro T _
  change (Matrix.of (T.piecewise (-M).row (1 : Matrix ι ι ℝ).row)).det = _
  rw [det_piecewise_one_eq_submatrix_det]
  change (-(M.submatrix (Subtype.val : T → ι) Subtype.val)).det = _
  simp [det_neg]

lemma expand {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (B : Matrix κ ι ℝ) :
    (A * B).det = ∑ f : ι → κ, (A.submatrix id f).det * ∏ i, B (f i) i := by
  classical
  simp only [det_apply', mul_apply, prod_univ_sum, mul_sum, Fintype.piFinset_univ]
  rw [sum_comm]
  apply sum_congr rfl
  intro f _
  simp only [sum_mul, prod_mul_distrib, submatrix_apply, id_eq, mul_assoc]

lemma fiber {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℝ) (B : Matrix κ ι ℝ) (J : Finset κ) (e : ι ≃ J) :
    (∑ f : ι → κ with univ.image f = J, (A.submatrix id f).det * ∏ i, B (f i) i) =
    (A.submatrix id (fun i => (e i : κ))).det *
      (B.submatrix (fun i => (e i : κ)) id).det := by
  classical
  rw [det_apply' (B.submatrix _ _), mul_sum]
  symm
  apply sum_bij (fun (σ : Equiv.Perm ι) _ i => (e (σ i) : κ))
  · intro σ _
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    ext x
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact (e (σ i)).prop
    · intro hx
      exact ⟨σ.symm (e.symm ⟨x, hx⟩), by simp⟩
  · intro σ _ τ _ h
    ext i
    exact e.injective (Subtype.ext (congrFun h i))
  · intro f hf
    have him := (mem_filter.mp hf).2
    let g : ι → J := fun i => ⟨f i, him ▸ mem_image_of_mem f (mem_univ i)⟩
    have hs : Function.Surjective g := by
      intro x
      have hx : (x : κ) ∈ univ.image f := by rw [him]; exact x.prop
      obtain ⟨i, _, hi⟩ := mem_image.mp hx
      exact ⟨i, Subtype.ext hi⟩
    let p : ι → ι := fun i => e.symm (g i)
    have hp : Function.Surjective p := e.symm.surjective.comp hs
    refine ⟨Equiv.ofBijective p ((Finite.surjective_iff_bijective).mp hp), mem_univ _, ?_⟩
    funext i
    change (e (e.symm (g i)) : κ) = f i
    rw [e.apply_symm_apply]
  · intro σ _
    have h := det_permute' σ (A.submatrix id (fun i => (e i : κ)))
    change (A.submatrix id (fun i => (e (σ i) : κ))).det = _ at h
    rw [h]
    simp only [submatrix_apply, id_eq]
    ring

lemma fiber_zero {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℝ) (B : Matrix κ ι ℝ) (J : Finset κ) (h : Fintype.card ι ≠ J.card) :
    (∑ f : ι → κ with univ.image f = J, (A.submatrix id f).det * ∏ i, B (f i) i) = 0 := by
  classical
  apply sum_eq_zero
  intro f hf
  have hn : ¬ Function.Injective f := by
    intro hi
    apply h
    rw [← (mem_filter.mp hf).2, card_image_of_injective _ hi, card_univ]
  obtain ⟨i, j, hij, hne⟩ : ∃ i j, f i = f j ∧ i ≠ j := by
    simpa [Function.Injective, not_forall] using hn
  rw [det_zero_of_column_eq hne (by intro k; change A k (f i) = A k (f j); rw [hij]), zero_mul]

lemma weighted_gram {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ) (g : Fin n → ℝ) :
    (1 - U.transpose * diagonal (fun i => (g i)⁻¹) * U).det =
      ∑ T : Finset (Fin r), ∑ J : Finset (Fin n),
        (-1 : ℝ) ^ T.card * minorSq U J T / ∏ j ∈ J, g j := by
  classical
  let d := fun i => (g i)⁻¹
  rw [principal]
  apply sum_congr rfl
  intro T _
  let A := (U.transpose * diagonal d).submatrix (Subtype.val : T → Fin r) id
  let B := U.submatrix id (Subtype.val : T → Fin r)
  change (-1 : ℝ) ^ T.card * (A * B).det = _
  rw [expand, ← sum_fiberwise univ (fun f : T → Fin n => univ.image f), mul_sum]
  apply sum_congr rfl
  intro J _
  by_cases h : T.card = J.card
  · let e := rowEquiv T J h
    rw [fiber A B J e, minorSq, dif_pos h]
    let V := U.submatrix (fun i : T => (e i : Fin n)) (Subtype.val : T → Fin r)
    have ha : A.submatrix id (fun i => (e i : Fin n)) =
        V.transpose * diagonal (fun i => d (e i)) := by
      ext i j
      simp [A, V, mul_diagonal]
    rw [ha, det_mul, det_transpose, det_diagonal]
    have hd : (∏ i : T, d (e i)) = (∏ j ∈ J, g j)⁻¹ := by
      rw [e.prod_comp (fun j : J => d j)]
      simp only [d, prod_inv_distrib]
      exact congrArg Inv.inv (prod_coe_sort J g)
    rw [hd]
    change (-1 : ℝ) ^ T.card * (V.det * _ * V.det) = _ * V.det ^ 2 / _
    ring
  · rw [fiber_zero A B J (by simpa using h), minorSq, dif_neg h]
    simp

end OMAmo311620

theorem OMA.solution : type_of% @OMA.S_mo_311620.main := by
  intro n r U eigenvalue t _
  exact OMAmo311620.weighted_gram U (fun i => t - eigenvalue i)
