import OMAStatements.S_oeis_a059777
import Mathlib

-- Credit: @jsnider3
-- The finite Gauss triangular-number identity (namespace OMA.GaussTriangular) is copied from
-- proofs/oeis-a003056.lean. The continued fraction q k d is a ratio V k (d+1) / V (k+1) d of
-- solutions of a three-term recurrence that the finite theta series B also satisfy; this gives
-- 1 / ((1 + X) * theta(-X)), which Gauss and the identity (1 + a)(1 - a) = 1 - a^2 turn into the
-- generating function of ways.

namespace OMA.GaussTriangular

open Finset Polynomial
open scoped PowerSeries.WithPiTopology

/-! ## Part 1: Congruence of polynomials modulo `X ^ (D + 1)` -/

def EqMod {R : Type*} [CommRing R] (D : ℕ) (f g : Polynomial R) : Prop :=
  ∀ m ≤ D, f.coeff m = g.coeff m

lemma eqMod_refl {R : Type*} [CommRing R] (D : ℕ) (f : Polynomial R) : EqMod D f f :=
  fun _ _ => rfl

lemma eqMod_symm {R : Type*} [CommRing R] {D : ℕ} {f g : Polynomial R}
    (h : EqMod D f g) : EqMod D g f :=
  fun m hm => (h m hm).symm

lemma eqMod_trans {R : Type*} [CommRing R] {D : ℕ} {f g h : Polynomial R}
    (h1 : EqMod D f g) (h2 : EqMod D g h) : EqMod D f h :=
  fun m hm => (h1 m hm).trans (h2 m hm)

private lemma eqMod_add {R : Type*} [CommRing R] {D : ℕ} {f1 f2 g1 g2 : Polynomial R}
    (h1 : EqMod D f1 g1) (h2 : EqMod D f2 g2) : EqMod D (f1 + f2) (g1 + g2) := by
  intro m hm
  simp only [Polynomial.coeff_add, h1 m hm, h2 m hm]

lemma eqMod_mul {R : Type*} [CommRing R] {D : ℕ} {f1 f2 g1 g2 : Polynomial R}
    (h1 : EqMod D f1 g1) (h2 : EqMod D f2 g2) : EqMod D (f1 * f2) (g1 * g2) := by
  intro m hm
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun u v => f1.coeff u * f2.coeff v),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun u v => g1.coeff u * g2.coeff v)]
  refine Finset.sum_congr rfl ?_
  intro k hk
  have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [h1 k (by omega), h2 (m - k) (by omega)]

private lemma eqMod_sum {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι) (D : ℕ)
    (f g : ι → Polynomial R) (h : ∀ i ∈ s, EqMod D (f i) (g i)) :
    EqMod D (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  intro m hm
  simp only [Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl ?_
  intro i hi
  exact h i hi m hm

private lemma eqMod_prod {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι) (D : ℕ)
    (f g : ι → Polynomial R) (h : ∀ i ∈ s, EqMod D (f i) (g i)) :
    EqMod D (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [eqMod_refl]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact eqMod_mul (h a (Finset.mem_insert_self a s))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

private lemma eqMod_X_pow_zero {R : Type*} [CommRing R] (D k : ℕ) (hk : D < k) :
    EqMod D (Polynomial.X ^ k : Polynomial R) 0 := by
  intro m hm
  rw [Polynomial.coeff_X_pow, Polynomial.coeff_zero, if_neg (by omega)]

private lemma eqMod_one_add_X_pow {R : Type*} [CommRing R] (D k : ℕ) (hk : D < k) :
    EqMod D (1 + Polynomial.X ^ k : Polynomial R) 1 := by
  simpa using eqMod_add (eqMod_refl D (1 : Polynomial R)) (eqMod_X_pow_zero (R := R) D k hk)

private lemma eqMod_one_sub_X_pow {R : Type*} [CommRing R] (D k : ℕ) (hk : D < k) :
    EqMod D (1 - Polynomial.X ^ k : Polynomial R) 1 := by
  intro m hm
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, if_neg (by omega), sub_zero]

private lemma eqMod_cancel_unit {R : Type*} [CommRing R] {D : ℕ} {f g u : Polynomial R}
    (hu : u.coeff 0 = 1) (h : EqMod D (f * u) (g * u)) : EqMod D f g := by
  intro m hm
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have hcoeff := h m hm
    rw [Polynomial.coeff_mul, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => f.coeff a * u.coeff b),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => g.coeff a * u.coeff b),
      Finset.sum_range_succ, Finset.sum_range_succ, Nat.sub_self, hu, mul_one, mul_one] at hcoeff
    have hrest :
        ∑ k ∈ Finset.range m, f.coeff k * u.coeff (m - k) =
        ∑ k ∈ Finset.range m, g.coeff k * u.coeff (m - k) := by
      refine Finset.sum_congr rfl ?_
      intro k hk
      have hlt : k < m := Finset.mem_range.mp hk
      rw [ih k hlt (by omega)]
    rw [hrest] at hcoeff
    exact add_left_cancel hcoeff

lemma eqMod_prod_one_sub_drop (D M : ℕ) (hM : D ≤ M) :
    EqMod D (∏ i ∈ Finset.range M, (1 - (Polynomial.X : Polynomial ℤ) ^ (i + 1)))
      (∏ i ∈ Finset.range D, (1 - (Polynomial.X : Polynomial ℤ) ^ (i + 1))) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hM
  rw [Finset.prod_range_add]
  have htail : EqMod D (∏ i ∈ Finset.range r, (1 - (Polynomial.X : Polynomial ℤ) ^ (D + i + 1))) 1 := by
    have h1 : (∏ _i ∈ Finset.range r, (1 : Polynomial ℤ)) = 1 := by simp
    conv_rhs => rw [← h1]
    exact eqMod_prod (Finset.range r) D _ _ (fun i _ => eqMod_one_sub_X_pow D (D + i + 1) (by omega))
  simpa [mul_one] using eqMod_mul (eqMod_refl D _) htail

private lemma eqMod_prod_one_add_sq_drop (D M : ℕ) (hM : D ≤ M) :
    EqMod D (∏ i ∈ Finset.range M, (1 + (Polynomial.X : Polynomial ℤ) ^ (i + 1)) ^ 2)
      (∏ i ∈ Finset.range D, (1 + (Polynomial.X : Polynomial ℤ) ^ (i + 1)) ^ 2) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hM
  rw [Finset.prod_range_add]
  have htail : EqMod D (∏ i ∈ Finset.range r, (1 + (Polynomial.X : Polynomial ℤ) ^ (D + i + 1)) ^ 2) 1 := by
    have h1 : (∏ _i ∈ Finset.range r, (1 : Polynomial ℤ)) = 1 := by simp
    conv_rhs => rw [← h1]
    refine eqMod_prod (Finset.range r) D _ _ (fun i _ => ?_)
    have hadd := eqMod_one_add_X_pow (R := ℤ) D (D + i + 1) (by omega)
    simpa [sq] using eqMod_mul hadd hadd
  simpa [mul_one] using eqMod_mul (eqMod_refl D _) htail

/-! ## Part 2: Finite-polynomial Gauss triangular number identity -/

private noncomputable def PPoly (N : ℕ) : Polynomial (Polynomial ℤ) :=
  ∏ k ∈ Finset.range N,
    ((1 + Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ (k + 1)) * Polynomial.X) *
     (Polynomial.X + Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ k)))

lemma coeff_comp_C_mul_X {R : Type*} [CommRing R] (a : R) (f : Polynomial R) (j : ℕ) :
    (f.comp (Polynomial.C a * Polynomial.X)).coeff j = a ^ j * f.coeff j := by
  induction f using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [Polynomial.add_comp, Polynomial.coeff_add, ihp, ihq, mul_add]
  | monomial n c =>
    rw [Polynomial.monomial_comp, mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_monomial]
    by_cases h : n = j
    · subst h; simp [mul_comm]
    · simp [h, Ne.symm h]

lemma comp_finset_prod {R ι : Type*} [CommRing R] (s : Finset ι)
    (f : ι → Polynomial R) (g : Polynomial R) :
    (∏ i ∈ s, f i).comp g = ∏ i ∈ s, (f i).comp g := by
  classical
  induction s using Finset.induction with
  | empty => simp [Polynomial.one_comp]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Polynomial.mul_comp, ih]

private lemma PPoly_func_eq (N : ℕ) (hN : 1 ≤ N) :
    (Polynomial.X + Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ (N - 1))) *
      (PPoly N).comp (Polynomial.C Polynomial.X * Polynomial.X) =
    Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ (N - 1)) *
      (1 + Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ (N + 1)) * Polynomial.X) * PPoly N := by
  set q : Polynomial (Polynomial ℤ) := Polynomial.C Polynomial.X
  set z : Polynomial (Polynomial ℤ) := Polynomial.X
  have hcomp_prod :
      (PPoly N).comp (q * z) =
      (∏ k ∈ Finset.range N, (1 + q ^ (k + 2) * z)) *
      (∏ k ∈ Finset.range N, (q * z + q ^ k)) := by
    unfold PPoly
    rw [Finset.prod_mul_distrib, Polynomial.mul_comp, comp_finset_prod, comp_finset_prod]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl ?_) (Finset.prod_congr rfl ?_)
    · intro k _
      simp only [Polynomial.add_comp, Polynomial.one_comp, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.X_comp]
      simp only [q, z, map_pow]
      ring
    · intro k _
      simp only [Polynomial.add_comp, Polynomial.C_comp, Polynomial.X_comp]
      simp only [q, z, map_pow]
  have hP_split :
      PPoly N =
      (∏ k ∈ Finset.range N, (1 + q ^ (k + 1) * z)) *
      (∏ k ∈ Finset.range N, (z + q ^ k)) := by
    unfold PPoly
    rw [Finset.prod_mul_distrib]
    exact congrArg₂ (· * ·)
      (Finset.prod_congr rfl (fun k _ => by simp only [q, z, map_pow]))
      (Finset.prod_congr rfl (fun k _ => by simp only [q, z, map_pow]))
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [show 1 + M = M + 1 by omega] at hcomp_prod hP_split ⊢
  simp only [Nat.add_sub_cancel]
  have hA : (1 + q * z) * (∏ k ∈ Finset.range (M + 1), (1 + q ^ (k + 2) * z)) =
      (1 + q ^ (M + 2) * z) * (∏ k ∈ Finset.range (M + 1), (1 + q ^ (k + 1) * z)) := by
    rw [Finset.prod_range_succ, Finset.prod_range_succ']
    simp only [zero_add, pow_one]
    ring
  have hB : ∏ k ∈ Finset.range (M + 1), (q * z + q ^ k) =
      (1 + q * z) * q ^ M * (∏ k ∈ Finset.range M, (z + q ^ k)) := by
    rw [Finset.prod_range_succ']
    have hfactor : ∏ k ∈ Finset.range M, (q * z + q ^ (k + 1)) =
        q ^ M * ∏ k ∈ Finset.range M, (z + q ^ k) := by
      have : ∀ k, q * z + q ^ (k + 1) = q * (z + q ^ k) := fun k => by ring
      simp_rw [this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    rw [hfactor]
    simp only [pow_zero]
    ring
  have hC : (z + q ^ M) * (∏ k ∈ Finset.range M, (z + q ^ k)) =
      ∏ k ∈ Finset.range (M + 1), (z + q ^ k) := by
    rw [Finset.prod_range_succ]; ring
  have hqM : Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ M) = q ^ M := map_pow _ _ _
  have hqM2 : Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ (M + 2)) = q ^ (M + 2) := map_pow _ _ _
  rw [hqM, hqM2]
  change (z + q ^ M) * (PPoly (M + 1)).comp (q * z) = q ^ M * (1 + q ^ (M + 2) * z) * PPoly (M + 1)
  rw [hcomp_prod, hP_split, hB]
  calc (z + q ^ M) * ((∏ k ∈ Finset.range (M + 1), (1 + q ^ (k + 2) * z)) *
        ((1 + q * z) * q ^ M * ∏ k ∈ Finset.range M, (z + q ^ k)))
      = q ^ M * ((1 + q * z) * ∏ k ∈ Finset.range (M + 1), (1 + q ^ (k + 2) * z)) *
        ((z + q ^ M) * ∏ k ∈ Finset.range M, (z + q ^ k)) := by ring
    _ = q ^ M * ((1 + q ^ (M + 2) * z) * ∏ k ∈ Finset.range (M + 1), (1 + q ^ (k + 1) * z)) *
        ∏ k ∈ Finset.range (M + 1), (z + q ^ k) := by rw [hA, hC]
    _ = q ^ M * (1 + q ^ (M + 2) * z) *
        ((∏ k ∈ Finset.range (M + 1), (1 + q ^ (k + 1) * z)) *
        ∏ k ∈ Finset.range (M + 1), (z + q ^ k)) := by ring

private lemma PPoly_coeff_rec (N j : ℕ) (hN : 1 ≤ N) (hj : 1 ≤ j) (hj2 : j ≤ 2 * N) :
    (Polynomial.X : Polynomial ℤ) ^ (N - 1) * (1 - Polynomial.X ^ j) * (PPoly N).coeff j =
    (Polynomial.X : Polynomial ℤ) ^ (j - 1) * (1 - Polynomial.X ^ (2 * N + 1 - j)) *
      (PPoly N).coeff (j - 1) := by
  have hfe := congrArg (fun f => f.coeff j) (PPoly_func_eq N hN)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [show 1 + m = m + 1 by omega] at hfe hj2 ⊢
  simp only [Nat.add_sub_cancel]
  have hlhs :
      ((Polynomial.X + Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ (N - 1))) *
        (PPoly N).comp (Polynomial.C Polynomial.X * Polynomial.X)).coeff (m + 1) =
      Polynomial.X ^ m * (PPoly N).coeff m +
        Polynomial.X ^ (N - 1) * (Polynomial.X ^ (m + 1) * (PPoly N).coeff (m + 1)) := by
    rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul,
      coeff_comp_C_mul_X, coeff_comp_C_mul_X]
  have hrhs :
      (Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ (N - 1)) *
        (1 + Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ (N + 1)) * Polynomial.X) *
        PPoly N).coeff (m + 1) =
      Polynomial.X ^ (N - 1) * (PPoly N).coeff (m + 1) +
        Polynomial.X ^ (N - 1) * (Polynomial.X ^ (N + 1) * (PPoly N).coeff m) := by
    rw [mul_assoc, Polynomial.coeff_C_mul, add_mul, one_mul, Polynomial.coeff_add,
      mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, mul_add]
  rw [hlhs, hrhs] at hfe
  have hexp : (Polynomial.X : Polynomial ℤ) ^ (N - 1) * Polynomial.X ^ (N + 1) =
      Polynomial.X ^ m * Polynomial.X ^ (2 * N - m) := by
    rw [← pow_add, ← pow_add]
    congr 1; omega
  have hsub : 2 * N + 1 - (m + 1) = 2 * N - m := by omega
  rw [hsub]
  linear_combination -hfe - (PPoly N).coeff m * hexp

private def triExp (N j : ℕ) : ℕ :=
  if N ≤ j then (j - N) * (j - N + 1) / 2 else (N - 1 - j) * (N - j) / 2

private lemma triExp_step (N j : ℕ) (hN : 1 ≤ N) (hj : 1 ≤ j) :
    (j - 1) + triExp N (j - 1) = (N - 1) + triExp N j := by
  unfold triExp
  by_cases h1 : N < j
  · have hge1 : N ≤ j - 1 := by omega
    have hge2 : N ≤ j := by omega
    rw [if_pos hge1, if_pos hge2]
    set k := j - 1 - N
    have hk1 : j - N = k + 1 := by omega
    have hk2 : j - 1 - N + 1 = k + 1 := by omega
    rw [hk1, hk2]
    have hdiv : (k + 1) * (k + 1 + 1) / 2 = k * (k + 1) / 2 + (k + 1) := by
      have : (k + 1) * (k + 1 + 1) = k * (k + 1) + (k + 1) * 2 := by ring
      rw [this, Nat.add_mul_div_right _ _ (by norm_num)]
    omega
  · by_cases h2 : j = N
    · subst h2
      have hlt : ¬ (j ≤ j - 1) := by omega
      rw [if_neg hlt, if_pos le_rfl]
      simp
    · have hlt1 : ¬ (N ≤ j - 1) := by omega
      have hlt2 : ¬ (N ≤ j) := by omega
      rw [if_neg hlt1, if_neg hlt2]
      set k := N - 1 - j
      have hk1 : N - j = k + 1 := by omega
      have hk2 : N - 1 - (j - 1) = k + 1 := by omega
      have hk3 : N - (j - 1) = k + 2 := by omega
      rw [hk1, hk2, hk3]
      have hdiv : (k + 1) * (k + 2) / 2 = k * (k + 1) / 2 + (k + 1) := by
        have : (k + 1) * (k + 2) = k * (k + 1) + (k + 1) * 2 := by ring
        rw [this, Nat.add_mul_div_right _ _ (by norm_num)]
      omega

private lemma PPoly_coeff_zero (N : ℕ) :
    (PPoly N).coeff 0 = (Polynomial.X : Polynomial ℤ) ^ (N * (N - 1) / 2) := by
  rw [Polynomial.coeff_zero_eq_eval_zero, PPoly, Polynomial.eval_prod]
  have hfac : ∀ k ∈ Finset.range N,
      Polynomial.eval 0 ((1 + Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ (k + 1)) * Polynomial.X) *
        (Polynomial.X + Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ k))) =
      (Polynomial.X : Polynomial ℤ) ^ k := by
    intro k _; simp
  rw [Finset.prod_congr rfl hfac, Finset.prod_pow_eq_pow_sum]
  congr 1
  rw [Finset.sum_range_id]

private lemma PPoly_coeff_formula (N j : ℕ) (hN : 1 ≤ N) (hj : j ≤ 2 * N) :
    (PPoly N).coeff j *
      (∏ i ∈ Finset.range j, (1 - (Polynomial.X : Polynomial ℤ) ^ (i + 1))) *
      (∏ i ∈ Finset.range (2 * N - j), (1 - (Polynomial.X : Polynomial ℤ) ^ (i + 1))) =
    (Polynomial.X : Polynomial ℤ) ^ (triExp N j) *
      ∏ i ∈ Finset.range (2 * N), (1 - (Polynomial.X : Polynomial ℤ) ^ (i + 1)) := by
  induction j with
  | zero =>
    have htri : triExp N 0 = N * (N - 1) / 2 := by
      unfold triExp
      rw [if_neg (by omega)]
      simp [mul_comm]
    rw [PPoly_coeff_zero, htri]
    simp
  | succ j ih =>
    have hrec := PPoly_coeff_rec N (j + 1) hN (by omega) hj
    simp only [Nat.add_sub_cancel] at hrec
    have hstep := triExp_step N (j + 1) hN (by omega)
    simp only [Nat.add_sub_cancel] at hstep
    have hsub : 2 * N - j = (2 * N - (j + 1)) + 1 := by omega
    have hsub2 : 2 * N + 1 - (j + 1) = (2 * N - (j + 1)) + 1 := by omega
    have hih := ih (by omega)
    have hmul :
        (Polynomial.X : Polynomial ℤ) ^ (N - 1) *
        ((PPoly N).coeff (j + 1) *
          (∏ i ∈ Finset.range (j + 1), (1 - (Polynomial.X : Polynomial ℤ) ^ (i + 1))) *
          (∏ i ∈ Finset.range (2 * N - (j + 1)), (1 - (Polynomial.X : Polynomial ℤ) ^ (i + 1)))) =
        (Polynomial.X : Polynomial ℤ) ^ (N - 1) *
        ((Polynomial.X : Polynomial ℤ) ^ (triExp N (j + 1)) *
          ∏ i ∈ Finset.range (2 * N), (1 - (Polynomial.X : Polynomial ℤ) ^ (i + 1))) := by
      calc (Polynomial.X : Polynomial ℤ) ^ (N - 1) *
            ((PPoly N).coeff (j + 1) *
              (∏ i ∈ Finset.range (j + 1), (1 - Polynomial.X ^ (i + 1))) *
              (∏ i ∈ Finset.range (2 * N - (j + 1)), (1 - Polynomial.X ^ (i + 1))))
          = ((Polynomial.X ^ (N - 1) * (1 - Polynomial.X ^ (j + 1)) * (PPoly N).coeff (j + 1))) *
              (∏ i ∈ Finset.range j, (1 - Polynomial.X ^ (i + 1))) *
              (∏ i ∈ Finset.range (2 * N - (j + 1)), (1 - Polynomial.X ^ (i + 1))) := by
            rw [Finset.prod_range_succ]; ring
        _ = (Polynomial.X ^ j * (1 - Polynomial.X ^ (2 * N + 1 - (j + 1))) * (PPoly N).coeff j) *
              (∏ i ∈ Finset.range j, (1 - Polynomial.X ^ (i + 1))) *
              (∏ i ∈ Finset.range (2 * N - (j + 1)), (1 - Polynomial.X ^ (i + 1))) := by
            rw [hrec]
        _ = Polynomial.X ^ j *
              ((PPoly N).coeff j *
                (∏ i ∈ Finset.range j, (1 - Polynomial.X ^ (i + 1))) *
                (∏ i ∈ Finset.range (2 * N - j), (1 - Polynomial.X ^ (i + 1)))) := by
            rw [hsub, hsub2, Finset.prod_range_succ]; ring
        _ = Polynomial.X ^ j *
              (Polynomial.X ^ (triExp N j) *
                ∏ i ∈ Finset.range (2 * N), (1 - Polynomial.X ^ (i + 1))) := by
            rw [hih]
        _ = Polynomial.X ^ (N - 1) *
              (Polynomial.X ^ (triExp N (j + 1)) *
                ∏ i ∈ Finset.range (2 * N), (1 - Polynomial.X ^ (i + 1))) := by
            rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, hstep]
    exact mul_left_cancel₀ (pow_ne_zero (N - 1) Polynomial.X_ne_zero) hmul

private lemma prod_one_sub_coeff_zero (M : ℕ) :
    (∏ i ∈ Finset.range M, (1 - (Polynomial.X : Polynomial ℤ) ^ (i + 1))).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
  refine Finset.prod_eq_one ?_
  intro i _
  simp [zero_pow (Nat.succ_ne_zero i)]

private lemma PPoly_natDegree_le (N : ℕ) : (PPoly N).natDegree ≤ 2 * N := by
  unfold PPoly
  calc (∏ k ∈ Finset.range N,
          ((1 + Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ (k + 1)) * Polynomial.X) *
           (Polynomial.X + Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ k)))).natDegree
      ≤ ∑ k ∈ Finset.range N,
          ((1 + Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ (k + 1)) * Polynomial.X) *
           (Polynomial.X + Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ k))).natDegree :=
        Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _k ∈ Finset.range N, 2 := by
        refine Finset.sum_le_sum ?_
        intro k _
        have h1 : (1 + Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ (k + 1)) * Polynomial.X).natDegree ≤ 1 := by
          refine le_trans (Polynomial.natDegree_add_le _ _) ?_
          simp only [Polynomial.natDegree_one, max_le_iff, zero_le, true_and]
          exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
        have h2 : (Polynomial.X + Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ k)).natDegree ≤ 1 := by
          refine le_trans (Polynomial.natDegree_add_le _ _) ?_
          simp
        exact le_trans (Polynomial.natDegree_mul_le) (by omega)
    _ = 2 * N := by simp [mul_comm]

private lemma PPoly_eval_one (N : ℕ) (hN : 1 ≤ N) :
    (PPoly N).eval 1 =
    2 * (1 + (Polynomial.X : Polynomial ℤ) ^ N) *
      ∏ k ∈ Finset.range (N - 1), (1 + (Polynomial.X : Polynomial ℤ) ^ (k + 1)) ^ 2 := by
  unfold PPoly
  rw [Polynomial.eval_prod]
  have hfac : ∀ k ∈ Finset.range N,
      Polynomial.eval 1 ((1 + Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ (k + 1)) * Polynomial.X) *
        (Polynomial.X + Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ k))) =
      (1 + (Polynomial.X : Polynomial ℤ) ^ (k + 1)) * (1 + (Polynomial.X : Polynomial ℤ) ^ k) := by
    intro k _; simp
  rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib]
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [show 1 + M = M + 1 by omega]
  simp only [Nat.add_sub_cancel]
  rw [Finset.prod_range_succ (fun k => (1 + (Polynomial.X : Polynomial ℤ) ^ (k + 1))),
    Finset.prod_range_succ' (fun k => (1 + (Polynomial.X : Polynomial ℤ) ^ k))]
  simp only [pow_zero]
  rw [show (1 : Polynomial ℤ) + 1 = 2 by ring, Finset.prod_pow]
  ring

lemma gauss_triangular_eqMod (D : ℕ) :
    EqMod D
      (∏ k ∈ Finset.range D,
        ((1 + (Polynomial.X : Polynomial ℤ) ^ (k + 1)) * (1 - (Polynomial.X : Polynomial ℤ) ^ (2 * (k + 1)))))
      (∑ k ∈ Finset.range (D + 1), (Polynomial.X : Polynomial ℤ) ^ (k * (k + 1) / 2)) := by
  set N := 2 * D + 2
  have hN : 1 ≤ N := by omega
  set E := ∏ i ∈ Finset.range D, (1 - (Polynomial.X : Polynomial ℤ) ^ (i + 1))
  have hE0 : E.coeff 0 = 1 := prod_one_sub_coeff_zero D
  -- For each j ≤ 2 * N, relate (PPoly N).coeff j * E to X ^ (triExp N j) modulo X ^ (D + 1).
  have hterm : ∀ j ∈ Finset.range (2 * N + 1),
      EqMod D ((PPoly N).coeff j * E) ((Polynomial.X : Polynomial ℤ) ^ (triExp N j)) := by
    intro j hj
    have hj_le : j ≤ 2 * N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hform := PPoly_coeff_formula N j hN hj_le
    by_cases htri : triExp N j ≤ D
    · have hj_gt : D ≤ j := by
        by_contra hlt
        have hlt' : j < D := Nat.lt_of_not_ge hlt
        have hle_j : ¬ (N ≤ j) := by omega
        have hval : triExp N j = (N - 1 - j) * (N - j) / 2 := by unfold triExp; rw [if_neg hle_j]
        have hbig : D + 2 ≤ N - 1 - j := by omega
        have hprod : (D + 2) * (D + 3) ≤ (N - 1 - j) * (N - j) :=
          Nat.mul_le_mul hbig (by omega)
        have h2D : 2 * (D + 1) ≤ (N - 1 - j) * (N - j) := by nlinarith
        omega
      have h2Nj_gt : D ≤ 2 * N - j := by
        by_contra hlt
        have hlt' : 2 * N - j < D := Nat.lt_of_not_ge hlt
        have hge_j : N ≤ j := by omega
        have hval : triExp N j = (j - N) * (j - N + 1) / 2 := by unfold triExp; rw [if_pos hge_j]
        have hbig : D + 2 ≤ j - N := by omega
        have hprod : (D + 2) * (D + 3) ≤ (j - N) * (j - N + 1) :=
          Nat.mul_le_mul hbig (by omega)
        have h2D : 2 * (D + 1) ≤ (j - N) * (j - N + 1) := by nlinarith
        omega
      have h1 : EqMod D (∏ i ∈ Finset.range j, (1 - (Polynomial.X : Polynomial ℤ) ^ (i + 1))) E :=
        eqMod_prod_one_sub_drop D j hj_gt
      have h2 : EqMod D (∏ i ∈ Finset.range (2 * N - j), (1 - (Polynomial.X : Polynomial ℤ) ^ (i + 1))) E :=
        eqMod_prod_one_sub_drop D (2 * N - j) h2Nj_gt
      have h3 : EqMod D (∏ i ∈ Finset.range (2 * N), (1 - (Polynomial.X : Polynomial ℤ) ^ (i + 1))) E :=
        eqMod_prod_one_sub_drop D (2 * N) (by omega)
      have hlhs : EqMod D
          ((PPoly N).coeff j *
            (∏ i ∈ Finset.range j, (1 - (Polynomial.X : Polynomial ℤ) ^ (i + 1))) *
            (∏ i ∈ Finset.range (2 * N - j), (1 - (Polynomial.X : Polynomial ℤ) ^ (i + 1))))
          ((PPoly N).coeff j * E * E) :=
        eqMod_mul (eqMod_mul (eqMod_refl D _) h1) h2
      have hrhs : EqMod D
          ((Polynomial.X : Polynomial ℤ) ^ (triExp N j) *
            ∏ i ∈ Finset.range (2 * N), (1 - (Polynomial.X : Polynomial ℤ) ^ (i + 1)))
          ((Polynomial.X : Polynomial ℤ) ^ (triExp N j) * E) :=
        eqMod_mul (eqMod_refl D _) h3
      have hcomb : EqMod D ((PPoly N).coeff j * E * E)
          ((Polynomial.X : Polynomial ℤ) ^ (triExp N j) * E) :=
        eqMod_trans (eqMod_symm hlhs) (hform ▸ hrhs)
      exact eqMod_cancel_unit hE0 hcomb
    · have hgt : D < triExp N j := Nat.lt_of_not_ge htri
      set u := (∏ i ∈ Finset.range j, (1 - (Polynomial.X : Polynomial ℤ) ^ (i + 1))) *
          (∏ i ∈ Finset.range (2 * N - j), (1 - (Polynomial.X : Polynomial ℤ) ^ (i + 1)))
      have hu0 : u.coeff 0 = 1 := by
        rw [Polynomial.mul_coeff_zero, prod_one_sub_coeff_zero, prod_one_sub_coeff_zero, mul_one]
      have hzero : EqMod D ((PPoly N).coeff j * u) (0 * u) := by
        rw [zero_mul]
        have hform' : (PPoly N).coeff j * u =
            (Polynomial.X : Polynomial ℤ) ^ (triExp N j) *
              ∏ i ∈ Finset.range (2 * N), (1 - (Polynomial.X : Polynomial ℤ) ^ (i + 1)) := by
          simpa [u, mul_assoc] using hform
        rw [hform']
        simpa [zero_mul] using eqMod_mul (eqMod_X_pow_zero (R := ℤ) D (triExp N j) hgt) (eqMod_refl D _)
      have hc0 : EqMod D ((PPoly N).coeff j) 0 := eqMod_cancel_unit hu0 hzero
      exact eqMod_trans (by simpa [zero_mul] using eqMod_mul hc0 (eqMod_refl D E))
        (eqMod_symm (eqMod_X_pow_zero (R := ℤ) D (triExp N j) hgt))
  -- Sum over j ∈ range (2 * N + 1)
  have hsum_eq : EqMod D ((PPoly N).eval 1 * E)
      (∑ j ∈ Finset.range (2 * N + 1), (Polynomial.X : Polynomial ℤ) ^ (triExp N j)) := by
    have heval : (PPoly N).eval 1 = ∑ j ∈ Finset.range (2 * N + 1), (PPoly N).coeff j := by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (PPoly_natDegree_le N))]
      simp
    rw [heval, Finset.sum_mul]
    exact eqMod_sum (Finset.range (2 * N + 1)) D _ _ hterm
  -- Simplify LHS: (PPoly N).eval 1 * E ≡ 2 * ∏_{k < D} (1 + X^(k+1)) * (1 - X^(2*(k+1)))
  have hlhs_mod : EqMod D ((PPoly N).eval 1 * E)
      (2 * ∏ k ∈ Finset.range D,
        ((1 + (Polynomial.X : Polynomial ℤ) ^ (k + 1)) * (1 - (Polynomial.X : Polynomial ℤ) ^ (2 * (k + 1))))) := by
    rw [PPoly_eval_one N hN]
    have h1 : EqMod D (1 + (Polynomial.X : Polynomial ℤ) ^ N) 1 :=
      eqMod_one_add_X_pow D N (by omega)
    have h2 : EqMod D
        (∏ k ∈ Finset.range (N - 1), (1 + (Polynomial.X : Polynomial ℤ) ^ (k + 1)) ^ 2)
        (∏ k ∈ Finset.range D, (1 + (Polynomial.X : Polynomial ℤ) ^ (k + 1)) ^ 2) :=
      eqMod_prod_one_add_sq_drop D (N - 1) (by omega)
    have hcomb : EqMod D
        (2 * (1 + (Polynomial.X : Polynomial ℤ) ^ N) *
          (∏ k ∈ Finset.range (N - 1), (1 + (Polynomial.X : Polynomial ℤ) ^ (k + 1)) ^ 2) * E)
        (2 * 1 * (∏ k ∈ Finset.range D, (1 + (Polynomial.X : Polynomial ℤ) ^ (k + 1)) ^ 2) * E) :=
      eqMod_mul (eqMod_mul (eqMod_mul (eqMod_refl D 2) h1) h2) (eqMod_refl D E)
    have hrewrite :
        2 * (1 : Polynomial ℤ) *
          (∏ k ∈ Finset.range D, (1 + (Polynomial.X : Polynomial ℤ) ^ (k + 1)) ^ 2) * E =
        2 * ∏ k ∈ Finset.range D,
          ((1 + (Polynomial.X : Polynomial ℤ) ^ (k + 1)) * (1 - (Polynomial.X : Polynomial ℤ) ^ (2 * (k + 1)))) := by
      dsimp only [E]
      rw [mul_one, mul_assoc, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl ?_
      intro k _
      rw [mul_comm 2 (k + 1), pow_mul]
      ring
    rw [hrewrite] at hcomb
    exact hcomb
  -- Simplify RHS: ∑_{j < 2*N + 1} X^(triExp N j) ≡ 2 * ∑_{k ≤ D} X^(k*(k+1)/2)
  have hrhs_mod : EqMod D
      (∑ j ∈ Finset.range (2 * N + 1), (Polynomial.X : Polynomial ℤ) ^ (triExp N j))
      (2 * ∑ k ∈ Finset.range (D + 1), (Polynomial.X : Polynomial ℤ) ^ (k * (k + 1) / 2)) := by
    have hsplit :
        ∑ j ∈ Finset.range (2 * N + 1), (Polynomial.X : Polynomial ℤ) ^ (triExp N j) =
        (∑ k ∈ Finset.range N, (Polynomial.X : Polynomial ℤ) ^ (k * (k + 1) / 2)) +
        (∑ k ∈ Finset.range (N + 1), (Polynomial.X : Polynomial ℤ) ^ (k * (k + 1) / 2)) := by
      rw [show 2 * N + 1 = N + (N + 1) by omega, Finset.sum_range_add]
      congr 1
      · refine Finset.sum_bij (fun j _ => N - 1 - j) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
        · intro j1 hj1 j2 hj2 h
          simp only [Finset.mem_range] at hj1 hj2; omega
        · intro k hk
          simp only [Finset.mem_range] at hk
          exact ⟨N - 1 - k, Finset.mem_range.mpr (by omega), by omega⟩
        · intro j hj
          simp only [Finset.mem_range] at hj
          unfold triExp
          rw [if_neg (by omega), show N - j = N - 1 - j + 1 by omega]
      · refine Finset.sum_congr rfl ?_
        intro k _
        unfold triExp
        rw [if_pos (by omega), Nat.add_sub_cancel_left]
    rw [hsplit]
    have hdrop : ∀ M : ℕ, D + 1 ≤ M →
        EqMod D (∑ k ∈ Finset.range M, (Polynomial.X : Polynomial ℤ) ^ (k * (k + 1) / 2))
          (∑ k ∈ Finset.range (D + 1), (Polynomial.X : Polynomial ℤ) ^ (k * (k + 1) / 2)) := by
      intro M hM
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hM
      rw [Finset.sum_range_add]
      have htail : EqMod D
          (∑ i ∈ Finset.range r, (Polynomial.X : Polynomial ℤ) ^ ((D + 1 + i) * (D + 1 + i + 1) / 2)) 0 := by
        have h0 : (0 : Polynomial ℤ) = ∑ _i ∈ Finset.range r, (0 : Polynomial ℤ) := by simp
        rw [h0]
        refine eqMod_sum (Finset.range r) D _ _ (fun i _ => ?_)
        refine eqMod_X_pow_zero D _ ?_
        have : (D + 1) * (D + 2) ≤ (D + 1 + i) * (D + 1 + i + 1) :=
          Nat.mul_le_mul (by omega) (by omega)
        have h2D : 2 * (D + 1) ≤ (D + 1 + i) * (D + 1 + i + 1) := by nlinarith
        omega
      simpa [add_zero] using eqMod_add (eqMod_refl D _) htail
    have hadd := eqMod_add (hdrop N (by omega)) (hdrop (N + 1) (by omega))
    simpa [two_mul] using hadd
  -- Combine and cancel factor of 2 in ℤ!
  have h2 := eqMod_trans (eqMod_symm hlhs_mod) (eqMod_trans hsum_eq hrhs_mod)
  intro m hm
  have hcm := h2 m hm
  simp only [Polynomial.coeff_ofNat_mul] at hcm
  omega

end OMA.GaussTriangular

namespace OMAa059777

open PowerSeries Finset OMA.S_oeis_a059777

/-! ## Congruences modulo powers of `X` -/

lemma coeff_eq_of_dvd {n : ℕ} {f g : ℚ⟦X⟧} (h : (X : ℚ⟦X⟧) ^ (n + 1) ∣ f - g) :
    coeff n f = coeff n g := by
  have := X_pow_dvd_iff.mp h n (by omega)
  rwa [map_sub, sub_eq_zero] at this

lemma dvd_of_unit_mul {N : ℕ} {u f : ℚ⟦X⟧} (hu : constantCoeff u ≠ 0)
    (h : (X : ℚ⟦X⟧) ^ N ∣ u * f) : (X : ℚ⟦X⟧) ^ N ∣ f := by
  rw [show f = u⁻¹ * (u * f) by rw [← mul_assoc, PowerSeries.inv_mul_cancel _ hu, one_mul]]
  exact dvd_mul_of_dvd_right h _

lemma inv_cong {N : ℕ} {f g : ℚ⟦X⟧} (hf : constantCoeff f ≠ 0) (hg : constantCoeff g ≠ 0)
    (h : (X : ℚ⟦X⟧) ^ N ∣ f - g) : (X : ℚ⟦X⟧) ^ N ∣ f⁻¹ - g⁻¹ := by
  have h1 := PowerSeries.inv_mul_cancel _ hf
  have h2 := PowerSeries.inv_mul_cancel _ hg
  have e : f⁻¹ - g⁻¹ = f⁻¹ * g⁻¹ * (g - f) := by
    linear_combination (-f⁻¹) * h2 + g⁻¹ * h1
  rw [e]
  exact dvd_mul_of_dvd_right (dvd_sub_comm.mp h) _

lemma prod_cong_one {N : ℕ} (s : Finset ℕ) (f : ℕ → ℚ⟦X⟧)
    (h : ∀ i ∈ s, (X : ℚ⟦X⟧) ^ N ∣ f i - 1) : (X : ℚ⟦X⟧) ^ N ∣ ∏ i ∈ s, f i - 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha,
      show f a * ∏ i ∈ s, f i - 1 = (f a - 1) * ∏ i ∈ s, f i + (∏ i ∈ s, f i - 1) by ring]
    exact dvd_add (dvd_mul_of_dvd_left (h a (mem_insert_self a s)) _)
      (ih (fun i hi => h i (mem_insert_of_mem hi)))

lemma prod_drop {N : ℕ} (f : ℕ → ℚ⟦X⟧) (A B : ℕ) (hAB : A ≤ B)
    (h : ∀ i, A ≤ i → (X : ℚ⟦X⟧) ^ N ∣ f i - 1) :
    (X : ℚ⟦X⟧) ^ N ∣ ∏ i ∈ range B, f i - ∏ i ∈ range A, f i := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hAB
  rw [prod_range_add, show (∏ i ∈ range A, f i) * (∏ i ∈ range r, f (A + i)) - ∏ i ∈ range A, f i =
    (∏ i ∈ range A, f i) * (∏ i ∈ range r, f (A + i) - 1) by ring]
  exact dvd_mul_of_dvd_right (prod_cong_one _ _ (fun i _ => h (A + i) (by omega))) _

/-! ## The variable `y = -X` -/

noncomputable def y : ℚ⟦X⟧ := -X

lemma cc_y : constantCoeff y = 0 := by simp [y]

lemma X_dvd_y : (X : ℚ⟦X⟧) ∣ y := ⟨-1, by simp [y]⟩

lemma X_pow_dvd_y_pow (m : ℕ) : (X : ℚ⟦X⟧) ^ m ∣ y ^ m := pow_dvd_pow_of_dvd X_dvd_y m

lemma cc_y_pow {m : ℕ} (hm : m ≠ 0) : constantCoeff (y ^ m) = 0 := by
  rw [map_pow, cc_y, zero_pow hm]

lemma q_succ (k d : ℕ) : q k (d + 1) = 1 + y ^ k - y ^ (k + 2) * (q (k + 1) d)⁻¹ := rfl

/-! ## The continued fraction as a ratio -/

noncomputable def V : ℕ → ℕ → ℚ⟦X⟧
  | _, 0 => 1
  | _, 1 => 1
  | k, j + 2 => (1 + y ^ k) * V (k + 1) (j + 1) - y ^ (k + 2) * V (k + 2) j

lemma V_ss (k j : ℕ) :
    V k (j + 1 + 1) = (1 + y ^ k) * V (k + 1) (j + 1) - y ^ (k + 2) * V (k + 2) j := by
  rw [V]

lemma V_cc : ∀ j k, 1 ≤ k → constantCoeff (V k j) = 1 := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro k hk
    rcases j with _ | _ | j
    · simp [V]
    · simp [V]
    · rw [V_ss, map_sub, map_mul, map_mul, map_add, map_one, cc_y_pow (by omega),
        cc_y_pow (by omega), ih (j + 1) (by omega) (k + 1) (by omega)]
      simp

lemma V0_cc (j : ℕ) : constantCoeff (V 0 (j + 1 + 1)) = 2 := by
  rw [V_ss, map_sub, map_mul, map_mul, map_add, map_one, pow_zero, map_one,
    cc_y_pow (by omega), V_cc (j + 1) 1 le_rfl]
  norm_num

lemma q_mul_V : ∀ d k, q k d * V (k + 1) d = V k (d + 1) := by
  intro d
  induction d with
  | zero => intro k; simp [q, V]
  | succ d ih =>
    intro k
    have h := ih (k + 1)
    have hc : constantCoeff (q (k + 1) d) ≠ 0 := by
      have := congrArg constantCoeff h
      rw [map_mul, V_cc d (k + 1 + 1) (by omega), V_cc (d + 1) (k + 1) (by omega), mul_one] at this
      rw [this]; exact one_ne_zero
    have hinv := PowerSeries.inv_mul_cancel _ hc
    rw [q_succ, V_ss, ← h]
    linear_combination (-(y ^ (k + 2)) * V (k + 1 + 1) d) * hinv

/-! ## Finite theta series -/

lemma tri_aux (j : ℕ) : j * (j + 1) / 2 = j * (j - 1) / 2 + j := by
  have : j * (j + 1) = j * (j - 1) + 2 * j := by
    rcases j with _ | j
    · rfl
    · simp only [Nat.add_sub_cancel]; ring
  rw [this, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]

def e (k j : ℕ) : ℕ := k * j + j * (j - 1) / 2

lemma e_succ (k j : ℕ) : e k (j + 1) = k + e (k + 1) j := by
  unfold e
  rw [Nat.add_sub_cancel, mul_comm (j + 1) j, tri_aux]
  ring

lemma e_one (j : ℕ) : e 1 j = j * (j + 1) / 2 := by
  unfold e; rw [tri_aux]; ring

noncomputable def B (M k : ℕ) : ℚ⟦X⟧ := ∑ j ∈ range (M - k), y ^ e k j

lemma B_rec (M k : ℕ) (hk : k < M) : B M k = 1 + y ^ k * B M (k + 1) := by
  unfold B
  rw [show M - k = (M - (k + 1)) + 1 by omega, sum_range_succ', mul_sum]
  simp only [e_succ, pow_add]
  rw [show e k 0 = 0 by simp [e], pow_zero, add_comm]

noncomputable def G (M k : ℕ) : ℚ⟦X⟧ := B M k - y * B M (k + 1)

lemma G_rec (M k : ℕ) (hk : k + 3 ≤ M) :
    G M k = (1 + y ^ k) * G M (k + 1) - y ^ (k + 2) * G M (k + 2) := by
  have h0 := B_rec M k (by omega)
  have h1 := B_rec M (k + 1) (by omega)
  have h2 := B_rec M (k + 2) (by omega)
  unfold G
  linear_combination h0 - (1 + y) * h1 + y * h2

lemma D_dvd (M : ℕ) : ∀ j k, k + j + 3 ≤ M →
    (X : ℚ⟦X⟧) ^ (k + j - 1) ∣ (1 - y) * V k j - G M k := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro k hkj
    have base : (X : ℚ⟦X⟧) ^ k ∣ (1 - y) - G M k := by
      have h0 := B_rec M k (by omega)
      have h1 := B_rec M (k + 1) (by omega)
      have : (1 - y) - G M k = y ^ k * (y ^ 2 * B M (k + 1 + 1) - B M (k + 1)) := by
        unfold G; linear_combination (-1 : ℚ⟦X⟧) * h0 + y * h1
      rw [this]
      exact dvd_mul_of_dvd_left (X_pow_dvd_y_pow k) _
    rcases j with _ | _ | j
    · simp only [V, mul_one]; exact (pow_dvd_pow X (by omega)).trans base
    · simp only [V, mul_one]; exact (pow_dvd_pow X (by omega)).trans base
    · have e1 := ih (j + 1) (by omega) (k + 1) (by omega)
      have e2 := ih j (by omega) (k + 2) (by omega)
      have hG := G_rec M k (by omega)
      have : (1 - y) * V k (j + 1 + 1) - G M k =
          (1 + y ^ k) * ((1 - y) * V (k + 1) (j + 1) - G M (k + 1)) -
            y ^ (k + 2) * ((1 - y) * V (k + 2) j - G M (k + 2)) := by
        rw [V_ss]; linear_combination -hG
      rw [this]
      apply dvd_sub
      · rw [show k + (j + 1 + 1) - 1 = k + 1 + (j + 1) - 1 by omega]
        exact dvd_mul_of_dvd_right e1 _
      · have : (X : ℚ⟦X⟧) ^ (k + (j + 1 + 1) - 1) ∣ X ^ (k + 2) * X ^ (k + 2 + j - 1) := by
          rw [← pow_add]; exact pow_dvd_pow X (by omega)
        exact this.trans (mul_dvd_mul (X_pow_dvd_y_pow _) e2)

/-- The continued fraction agrees with `(1 - y) * θ` to order `n`. -/
lemma partA (n : ℕ) :
    (X : ℚ⟦X⟧) ^ (n + 1) ∣ (q 0 (n + 1) - 1) - (1 - y) * B (n + 5) 1 := by
  have hq : q 0 (n + 1) * V 1 (n + 1) = V 0 (n + 1 + 1) := q_mul_V (n + 1) 0
  have ha : constantCoeff (V 1 (n + 1)) = 1 := V_cc (n + 1) 1 le_rfl
  have hainv := PowerSeries.inv_mul_cancel (V 1 (n + 1)) (by rw [ha]; exact one_ne_zero)
  have d1 := D_dvd (n + 5) (n + 1) 1 (by omega)
  have d0 := D_dvd (n + 5) (n + 1 + 1) 0 (by omega)
  have g1 : G (n + 5) 1 = 1 := by
    unfold G; rw [B_rec (n + 5) 1 (by omega)]; ring
  have g0 : G (n + 5) 0 = 1 + (1 - y) * B (n + 5) 1 := by
    unfold G; rw [B_rec (n + 5) 0 (by omega), zero_add]; ring
  rw [g1, show 1 + (n + 1) - 1 = n + 1 by omega] at d1
  rw [g0, show 0 + (n + 1 + 1) - 1 = n + 1 by omega] at d0
  set a := V 1 (n + 1)
  set b := V 0 (n + 1 + 1)
  set T := B (n + 5) 1
  have hZ : (X : ℚ⟦X⟧) ^ (n + 1) ∣ (1 - y) * ((b - a) - (1 - y) * a * T) := by
    have : (1 - y) * ((b - a) - (1 - y) * a * T) = ((1 - y) * b - (1 + (1 - y) * T)) -
        ((1 - y) * a - 1) - (1 - y) * T * ((1 - y) * a - 1) := by ring
    rw [this]
    exact dvd_sub (dvd_sub d0 d1) (dvd_mul_of_dvd_right d1 _)
  have hZ' := dvd_of_unit_mul (u := 1 - y) (by simp [cc_y]) hZ
  have : q 0 (n + 1) - 1 - (1 - y) * T = a⁻¹ * ((b - a) - (1 - y) * a * T) := by
    rw [← hq]
    linear_combination (-(q 0 (n + 1) - 1 - (1 - y) * T)) * hainv
  rw [this]
  exact dvd_mul_of_dvd_right hZ' _

end OMAa059777

namespace OMAa059777

open PowerSeries Finset OMA.S_oeis_a059777

/-! ## Gauss: the theta series is a product -/

lemma partB (n : ℕ) : (X : ℚ⟦X⟧) ^ (n + 1) ∣
    B (n + 5) 1 - ∏ k ∈ range (n + 3), (1 + y ^ (k + 1)) * (1 - y ^ (2 * (k + 1))) := by
  have hg := OMA.GaussTriangular.gauss_triangular_eqMod (n + 3)
  have hd : (Polynomial.X : Polynomial ℤ) ^ (n + 3 + 1) ∣
      (∑ k ∈ range (n + 3 + 1), (Polynomial.X : Polynomial ℤ) ^ (k * (k + 1) / 2)) -
        ∏ k ∈ range (n + 3), ((1 + (Polynomial.X : Polynomial ℤ) ^ (k + 1)) *
          (1 - (Polynomial.X : Polynomial ℤ) ^ (2 * (k + 1)))) := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [Polynomial.coeff_sub, hg d (by omega), sub_self]
  have hm := map_dvd (Polynomial.eval₂RingHom (Int.castRingHom ℚ⟦X⟧) y) hd
  simp only [map_pow, map_sub, map_sum, map_prod, map_add, map_mul, map_one,
    Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X] at hm
  have hB : B (n + 5) 1 = ∑ k ∈ range (n + 3 + 1), y ^ (k * (k + 1) / 2) := by
    unfold B
    rw [show n + 5 - 1 = n + 3 + 1 by omega]
    exact sum_congr rfl (fun j _ => by rw [e_one])
  rw [hB]
  exact (pow_dvd_pow X (by omega)).trans ((X_pow_dvd_y_pow _).trans hm)

/-! ## The generating function of `ways` -/

lemma ways_succ (k n : ℕ) : ways (k + 1) n =
    if k + 1 = 1 then ways k n
    else if (k + 1) % 2 = 0 then
      ∑ m ∈ Finset.range (n / (k + 1) + 1), ways k (n - m * (k + 1))
    else ways k n + (if k + 1 ≤ n then ways k (n - (k + 1)) else 0) := by
  rw [ways]

lemma ways_even (k m : ℕ) (h1 : k + 1 ≠ 1) (h2 : (k + 1) % 2 = 0) :
    ways (k + 1) m = ways k m + (if k + 1 ≤ m then ways (k + 1) (m - (k + 1)) else 0) := by
  split_ifs with hm
  · rw [ways_succ, if_neg h1, if_pos h2, ways_succ, if_neg h1, if_pos h2,
      Nat.div_eq_sub_div (by omega) hm,
      sum_range_succ' (fun t => ways k (m - t * (k + 1))) ((m - (k + 1)) / (k + 1) + 1)]
    simp only [zero_mul, Nat.sub_zero]
    rw [add_comm (ways k m)]
    congr 1
    apply sum_congr rfl
    intro t _
    congr 1
    rw [Nat.sub_sub]
    congr 1
    ring
  · rw [ways_succ, if_neg h1, if_pos h2, Nat.div_eq_of_lt (by omega)]
    simp

lemma ways_odd (k m : ℕ) (h1 : k + 1 ≠ 1) (h2 : ¬ (k + 1) % 2 = 0) :
    ways (k + 1) m = ways k m + (if k + 1 ≤ m then ways k (m - (k + 1)) else 0) := by
  rw [ways_succ, if_neg h1, if_neg h2]

lemma ways_succ_of_lt (k m : ℕ) (hm : m < k + 1) : ways (k + 1) m = ways k m := by
  by_cases h1 : k + 1 = 1
  · rw [ways_succ, if_pos h1]
  by_cases h2 : (k + 1) % 2 = 0
  · rw [ways_even k m h1 h2, if_neg (by omega), add_zero]
  · rw [ways_odd k m h1 h2, if_neg (by omega), add_zero]

noncomputable def W (k : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (ways k m : ℚ)

lemma W_zero : W 0 = 1 := by
  ext m
  simp only [W, coeff_mk, coeff_one, ways]
  split_ifs <;> simp

lemma W_one : W 1 = W 0 := by
  ext m
  simp only [W, coeff_mk]
  rw [ways_succ, if_pos rfl]

lemma W_even (k : ℕ) (h1 : k + 1 ≠ 1) (h2 : (k + 1) % 2 = 0) :
    W (k + 1) = W k + X ^ (k + 1) * W (k + 1) := by
  ext m
  rw [map_add, coeff_X_pow_mul']
  simp only [W, coeff_mk]
  rw [ways_even k m h1 h2]
  split_ifs <;> push_cast <;> ring

lemma W_odd (k : ℕ) (h1 : k + 1 ≠ 1) (h2 : ¬ (k + 1) % 2 = 0) :
    W (k + 1) = W k + X ^ (k + 1) * W k := by
  ext m
  rw [map_add, coeff_X_pow_mul']
  simp only [W, coeff_mk]
  rw [ways_odd k m h1 h2]
  split_ifs <;> push_cast <;> ring

/-! ## The exact product identity -/

noncomputable def E (k : ℕ) : ℚ⟦X⟧ := ∏ i ∈ range k, (1 - y ^ (i + 1))

noncomputable def Ev (k : ℕ) : ℚ⟦X⟧ := ∏ i ∈ range (k / 2), (1 - y ^ (2 * (i + 1)))

lemma partE (k : ℕ) (hk : 1 ≤ k) : (1 - y) * Ev k ^ 2 * W k = E k := by
  induction k, hk using Nat.le_induction with
  | base => simp [Ev, E, W_one, W_zero]
  | succ k hk ih =>
    have hE : E (k + 1) = E k * (1 - y ^ (k + 1)) := by unfold E; rw [prod_range_succ]
    rcases Nat.even_or_odd (k + 1) with he | ho
    · have h2 : (k + 1) % 2 = 0 := Nat.even_iff.mp he
      have hW := W_even k (by omega) h2
      have hyX : y ^ (k + 1) = X ^ (k + 1) := by rw [y, he.neg_pow]
      have hEv : Ev (k + 1) = Ev k * (1 - y ^ (k + 1)) := by
        unfold Ev
        rw [show (k + 1) / 2 = k / 2 + 1 by omega, prod_range_succ,
          show 2 * (k / 2 + 1) = k + 1 by omega]
      rw [hEv, hE, ← ih, hyX]
      linear_combination ((1 - y) * Ev k ^ 2 * (1 - X ^ (k + 1))) * hW
    · have h2' : (k + 1) % 2 = 1 := Nat.odd_iff.mp ho
      have h2 : ¬ (k + 1) % 2 = 0 := by omega
      have hW := W_odd k (by omega) h2
      have hyX : y ^ (k + 1) = -X ^ (k + 1) := by rw [y, ho.neg_pow]
      have hEv : Ev (k + 1) = Ev k := by
        unfold Ev; rw [show (k + 1) / 2 = k / 2 by omega]
      rw [hEv, hE, ← ih, hyX]
      linear_combination ((1 - y) * Ev k ^ 2) * hW

lemma partC (D : ℕ) : (∏ k ∈ range D, (1 + y ^ (k + 1)) * (1 - y ^ (2 * (k + 1)))) * E D =
    (∏ k ∈ range D, (1 - y ^ (2 * (k + 1)))) ^ 2 := by
  unfold E
  rw [← prod_mul_distrib, ← prod_pow]
  exact prod_congr rfl (fun k _ => by ring)

lemma cc_E (k : ℕ) : constantCoeff (E k) = 1 := by
  unfold E
  rw [map_prod]
  exact prod_eq_one (fun i _ => by rw [map_sub, map_one, cc_y_pow (by omega), sub_zero])

/-- The product side agrees with the generating function of `ways` to order `n`. -/
lemma partD (n : ℕ) : (X : ℚ⟦X⟧) ^ (n + 1) ∣ (1 - y) *
    (∏ k ∈ range (n + 3), (1 + y ^ (k + 1)) * (1 - y ^ (2 * (k + 1)))) * W (n + 1) - 1 := by
  set P := ∏ k ∈ range (n + 3), (1 + y ^ (k + 1)) * (1 - y ^ (2 * (k + 1)))
  set Q := ∏ k ∈ range (n + 3), (1 - y ^ (2 * (k + 1)))
  have hC := partC (n + 3)
  have hE := partE (n + 1) (by omega)
  have hQ : (X : ℚ⟦X⟧) ^ (n + 1) ∣ Q - Ev (n + 1) := by
    unfold Ev
    refine prod_drop (fun i => 1 - y ^ (2 * (i + 1))) _ _ (by omega) (fun i hi => ?_)
    simp only [sub_sub_cancel_left]
    exact dvd_neg.mpr ((pow_dvd_pow X (by omega)).trans (X_pow_dvd_y_pow _))
  have hED : (X : ℚ⟦X⟧) ^ (n + 1) ∣ E (n + 3) - E (n + 1) := by
    unfold E
    refine prod_drop (fun i => 1 - y ^ (i + 1)) _ _ (by omega) (fun i hi => ?_)
    simp only [sub_sub_cancel_left]
    exact dvd_neg.mpr ((pow_dvd_pow X (by omega)).trans (X_pow_dvd_y_pow _))
  apply dvd_of_unit_mul (u := E (n + 3)) (by rw [cc_E]; exact one_ne_zero)
  have : E (n + 3) * ((1 - y) * P * W (n + 1) - 1) =
      (1 - y) * (Q - Ev (n + 1)) * (Q + Ev (n + 1)) * W (n + 1) - (E (n + 3) - E (n + 1)) := by
    linear_combination ((1 - y) * W (n + 1)) * hC + hE
  rw [this]
  exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hQ _) _) _) hED

end OMAa059777

open OMA.S_oeis_a059777 OMAa059777

theorem OMA.solution : type_of% @OMA.S_oeis_a059777.main := by
  intro n
  have hA := partA n
  have hB := partB n
  have hD := partD n
  set T := B (n + 5) 1
  set P := ∏ k ∈ Finset.range (n + 3), (1 + y ^ (k + 1)) * (1 - y ^ (2 * (k + 1)))
  have hT : PowerSeries.constantCoeff T = 1 := by
    rw [show T = B (n + 5) 1 from rfl, B_rec (n + 5) 1 (by omega), map_add, map_one, map_mul,
      cc_y_pow (by omega), zero_mul, add_zero]
  have hg : PowerSeries.constantCoeff ((1 - y) * T) ≠ 0 := by
    rw [map_mul, hT, map_sub, map_one, cc_y]; norm_num
  have hq : PowerSeries.constantCoeff (q 0 (n + 1) - 1) ≠ 0 := by
    rw [q_succ, map_sub, map_sub, map_add, map_mul, map_one, pow_zero, map_one,
      cc_y_pow (by omega), zero_mul]
    norm_num
  -- (1 - y) T W ≡ 1
  have hTW : (PowerSeries.X : PowerSeries ℚ) ^ (n + 1) ∣ (1 - y) * T * W (n + 1) - 1 := by
    have : (1 - y) * T * W (n + 1) - 1 =
        (1 - y) * W (n + 1) * (T - P) + ((1 - y) * P * W (n + 1) - 1) := by ring
    rw [this]
    exact dvd_add (dvd_mul_of_dvd_right hB _) hD
  have hW : (PowerSeries.X : PowerSeries ℚ) ^ (n + 1) ∣ ((1 - y) * T)⁻¹ - W (n + 1) := by
    have hinv := PowerSeries.inv_mul_cancel _ hg
    have : ((1 - y) * T)⁻¹ - W (n + 1) = -(((1 - y) * T)⁻¹ * ((1 - y) * T * W (n + 1) - 1)) := by
      linear_combination (W (n + 1)) * hinv
    rw [this]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right hTW _)
  rw [coeff_eq_of_dvd (inv_cong hq hg hA), coeff_eq_of_dvd hW]
  simp only [W, PowerSeries.coeff_mk, OMA.S_oeis_a059777.a, ways_succ_of_lt n n (by omega)]
