import OMAStatements.S_oeis_a295811
import Mathlib

-- Credit: @jsnider3

namespace OMAproof

open PowerSeries

abbrev F := ZMod 2

lemma square_coeff (B : PowerSeries F) (k : ℕ) :
    coeff k (B^2) = if 2 ∣ k then coeff (k/2) B else 0 := by
  have h : map (frobenius F 2) (expand 2 (by decide) B) = B ^ 2 :=
    MvPowerSeries.map_frobenius_expand 2 (by decide)
  rw [← h, coeff_map, frobenius_def, ZMod.pow_card, coeff_expand]

lemma leading (U V : PowerSeries F) (k : ℕ)
    (hu : ∀ j < k, coeff j U = 0) :
    coeff k (U * V) = coeff k U * constantCoeff V := by
  rw [coeff_mul, Finset.sum_eq_single (k,0), coeff_zero_eq_constantCoeff_apply]
  · intro p hp hn
    have hs : p.1 + p.2 = k := by simpa using hp
    have hl : p.1 < k := by
      by_contra! hge
      exact hn (Prod.ext (by omega) (by omega))
    simp [hu _ hl]
  · simp

lemma derivative_identity (A : PowerSeries ℤ) (k N : ℕ) :
    ((k : ℤ)+1) * coeff (k+1) (A^N) =
      (N : ℤ) * coeff k (derivative ℤ A * A^(N-1)) := by
  have h := coeff_derivative (A^N) k
  rw [derivative_pow, mul_comm _ (derivative ℤ A), ← mul_assoc,
      mul_comm (derivative ℤ A) _, mul_assoc, ← map_natCast (C (R := ℤ)), coeff_C_mul] at h
  linarith

abbrev red := Int.castRingHom F

lemma red_derivative (A : PowerSeries ℤ) :
    map red (derivative ℤ A) = derivative F (map red A) := by
  ext k
  simp [coeff_derivative]

abbrev defect {R : Type*} [Ring R] (B x : R) := B - 1 - B^2 * x

lemma shift_square (S : PowerSeries F) (t : ℕ) :
    coeff (2*t) (S^2 * X) = 0 := by
  cases t with
  | zero => simp [coeff_zero_eq_constantCoeff_apply]
  | succ t =>
    rw [show 2*(t+1) = (2*t+1)+1 by omega, ← pow_one (X : PowerSeries F), coeff_mul_X_pow,
      square_coeff, if_neg (by omega)]

lemma even_product (B S : PowerSeries F) (t : ℕ)
    (h : ∀ i < 2*t, coeff i (defect B X) = 0) :
    coeff (2*t) (B * S^2) = coeff (2*t) (S^2) +
      coeff (2*t) (defect B X) * constantCoeff (S^2) := by
  have e : B*S^2 = S^2 + (B*S)^2 * X + defect B X * S^2 := by unfold defect; ring
  rw [e, map_add, map_add, shift_square, add_zero, leading _ _ _ h]

lemma defect_derivative (B : PowerSeries F) :
    derivative F (defect B X) = derivative F B - B^2 := by
  simp [defect, Derivation.leibniz, two_smul]
  rw [← two_mul, show (2 : PowerSeries F) = 0 by rw [← map_ofNat (C (R := F)), show (2 : F) = 0 by decide, map_zero], zero_mul]

lemma cast_coeff_pow (A : PowerSeries ℤ) (k N : ℕ) :
    red (coeff k (A^N)) = coeff k ((map red A)^N) := by
  rw [← map_pow, coeff_map]

lemma cast_coeff_diff (A : PowerSeries ℤ) (k N : ℕ) :
    red (coeff k (derivative ℤ A * A^N)) =
      coeff k (derivative F (map red A) * (map red A)^N) := by
  rw [← red_derivative, ← map_pow, ← map_mul, coeff_map]

lemma even_index (A : PowerSeries ℤ) (ha : constantCoeff A = 1)
    (t : ℕ) (ht : 0 < t)
    (h : ∀ i < 2*t, coeff i (defect (map red A) X) = 0)
    (rec : coeff (2*t) (A^((2*t+1)^2)) =
      2 * ((2*t+1 : ℕ) : ℤ) * coeff (2*t-1) (A^((2*t+1)^2))) :
    coeff (2*t) (defect (map red A) X) = 0 := by
  let B := map red A
  let e := 2*t*(2*t+2)
  have hd := derivative_identity A (2*t-1) e
  rw [show 2*t-1+1 = 2*t by omega] at hd
  push_cast [Nat.cast_sub (by omega : 1 ≤ 2*t), e] at hd
  have hc : coeff (2*t) (A^e) =
      (2*(t : ℤ)+2) * coeff (2*t-1) (derivative ℤ A * A^(e-1)) := by
    dsimp [e] at *
    apply mul_left_cancel₀ (show (2*(t : ℤ)) ≠ 0 by positivity)
    linear_combination hd
  have hz : coeff (2*t) (B^e) = 0 := by
    rw [← cast_coeff_pow, hc]
    simp [red, show (2 : F) = 0 by decide]
  have hr : coeff (2*t) (B^((2*t+1)^2)) = 0 := by
    rw [← cast_coeff_pow, rec]
    simp [red, show (2 : F) = 0 by decide]
  let S := B^(t*(2*t+2))
  have hs : S^2 = B^e := by dsimp [S,e]; rw [← pow_mul]; congr 1; ring
  have hB : constantCoeff B = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, ha, map_one]
  have hb : constantCoeff (S^2) = 1 := by simp [S,hB]
  have hh := even_product B S t h
  rw [hb, mul_one, hs, hz, zero_add, ← pow_succ', show e+1 = (2*t+1)^2 by dsimp [e]; ring,
    hr] at hh
  exact hh.symm

lemma odd_relation (A : PowerSeries ℤ) (t : ℕ)
    (rec : coeff (2*t+1) (A^((2*t+2)^2)) =
      2 * ((2*t+2 : ℕ) : ℤ) * coeff (2*t) (A^((2*t+2)^2))) :
    let B := map red A
    let N := (2*t+2)^2
    coeff (2*t) (derivative F B * B^(N-1)) = coeff (2*t) (B^N) := by
  dsimp only
  let N := (2*t+2)^2
  let v := coeff (2*t) (A^N)
  let d := coeff (2*t) (derivative ℤ A * A^(N-1))
  have hd := derivative_identity A (2*t) N
  change _ * coeff (2*t+1) (A^((2*t+2)^2)) = (N : ℤ)*d at hd
  rw [rec] at hd
  change (_ : ℤ) * (2 * _ * v) = _ at hd
  push_cast [N] at hd
  have h : ((t : ℤ)+1)*d = (2*t+1)*v := by
    apply mul_left_cancel₀ (show (4*((t : ℤ)+1)) ≠ 0 by positivity)
    linear_combination -hd
  change coeff _ (_ * _^ (N-1)) = coeff _ (_^N)
  rw [← cast_coeff_diff, ← cast_coeff_pow]
  change red d = red v
  have two : (2 : F) = 0 := by decide
  by_cases he : Even t
  · have ht := he.natCast_zmod_two
    have hg := congrArg red h
    simpa [red, ht, two] using hg
  · have ht : Odd t := Nat.not_even_iff_odd.mp he
    have ht' := ht.natCast_zmod_two
    have hz := derivative_identity A (2*t-1) N
    have htpos : 1 ≤ 2*t := by rcases ht with ⟨j,hj⟩; omega
    rw [show 2*t-1+1 = 2*t by omega] at hz
    let w := coeff (2*t-1) (derivative ℤ A * A^(N-1))
    change _ * v = (N : ℤ) * w at hz
    push_cast [Nat.cast_sub htpos, N] at hz
    have hw : (t : ℤ)*d = (2*t+1)*(2*t+2)*w := by
      apply mul_left_cancel₀ (show (2*((t : ℤ)+1)) ≠ 0 by positivity)
      linear_combination 2*(t : ℤ)*h + (2*(t : ℤ)+1)*hz
    have hz' : red d = 0 := by
      simpa [red, ht', two] using congrArg red hw
    rw [hz']
    change 0 = red (coeff (2*t) (A^N))
    rw [cast_coeff_pow]
    let S := (map red A)^((t+1)^2)
    have hS : (map red A)^N = (S^2)^2 := by
      dsimp [S,N]; rw [← pow_mul, ← pow_mul]; congr 1; ring
    rw [hS, square_coeff, if_pos (by simp), Nat.mul_div_cancel_left _ (by decide : 0 < 2),
      square_coeff, if_neg (by rwa [← even_iff_two_dvd])]

lemma odd_index (A : PowerSeries ℤ) (ha : constantCoeff A = 1) (t : ℕ)
    (h : ∀ i < 2*t+1, coeff i (defect (map red A) X) = 0)
    (rec : coeff (2*t+1) (A^((2*t+2)^2)) =
      2 * ((2*t+2 : ℕ) : ℤ) * coeff (2*t) (A^((2*t+2)^2))) :
    coeff (2*t+1) (defect (map red A) X) = 0 := by
  let B := map red A
  let N := (2*t+2)^2
  have hr : coeff (2*t) (derivative F B * B^(N-1)) = coeff (2*t) (B^N) :=
    odd_relation A t rec
  have hB : constantCoeff B = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, ha, map_one]
  let S := B^((t+1)*(2*t+2))
  have hs : S^2 = B^N := by dsimp [S,N]; rw [← pow_mul]; congr 1; ring
  have hh := even_product B S t (fun i hi => h i (by omega))
  rw [h _ (by omega), zero_mul, add_zero, hs] at hh
  have he : B^2 * B^(N-1) = B * B^N := by
    rw [← pow_add, ← pow_succ']
    congr 1
    have : N ≠ 0 := by dsimp [N]; positivity
    omega
  have hd : coeff (2*t) (derivative F (defect B X) * B^(N-1)) = 0 := by
    rw [defect_derivative, sub_mul, map_sub, hr, he, hh, sub_self]
  have hl (i : ℕ) (hi : i < 2*t) : coeff i (derivative F (defect B X)) = 0 := by
    rw [coeff_derivative, h _ (by omega), zero_mul]
  rw [leading _ _ _ hl, map_pow, hB, one_pow, mul_one, coeff_derivative] at hd
  change coeff (2*t+1) (defect B X) = 0
  simpa only [Nat.cast_mul, Nat.cast_ofNat, show (2 : F) = 0 by decide, zero_mul, zero_add, mul_one] using hd

lemma series_equation (A : PowerSeries ℤ) (ha : constantCoeff A = 1)
    (rec : ∀ n : ℕ, 2 ≤ n → coeff (n-1) (A^(n^2)) =
      2*(n : ℤ)*coeff (n-2) (A^(n^2))) : defect (map red A) X = 0 := by
  ext k
  rw [map_zero]
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k = 0
    · subst k
      have hc : constantCoeff (map red A) = 1 := by
        rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, ha, map_one]
      simp [defect, coeff_zero_eq_constantCoeff_apply, hc]
    · let t := k/2
      by_cases he : k = 2*t
      · have hr := rec (2*t+1) (by omega)
        rw [show 2*t+1-1 = 2*t by omega, show 2*t+1-2 = 2*t-1 by omega] at hr
        exact he ▸ even_index A ha t (by omega) (fun i hi => ih i (by omega)) hr
      · have ho : k = 2*t+1 := by dsimp [t] at *; omega
        have hr := rec (2*t+2) (by omega)
        rw [show 2*t+2-1 = 2*t+1 by omega, show 2*t+2-2 = 2*t by omega] at hr
        exact ho ▸ odd_index A ha t (fun i hi => ih i (by omega)) hr

lemma support_equation (B : PowerSeries F) (h : defect B X = 0) (k : ℕ) :
    coeff k B = 1 ↔ ∃ j : ℕ, k+1 = 2^j := by
  have hb : B = 1 + B^2*X := by unfold defect at h; linear_combination h
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      have hz := congrArg (coeff (R := F) 0) hb
      simp [coeff_zero_eq_constantCoeff_apply] at hz
      simp only [coeff_zero_eq_constantCoeff_apply, hz, true_iff]
      exact ⟨0,rfl⟩
    | succ k =>
      have hc := congrArg (coeff (R := F) (k+1)) hb
      rw [map_add, coeff_one, if_neg (by omega), zero_add, ← pow_one (X : PowerSeries F),
        coeff_mul_X_pow, square_coeff] at hc
      rw [hc]
      split_ifs with he
      · obtain ⟨m,hm⟩ := he
        have hm_ind := ih m (by omega)
        rw [hm, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
        refine hm_ind.trans ?_
        constructor
        · rintro ⟨j,hj⟩
          exact ⟨j+1, by rw [pow_succ, ← hj]; omega⟩
        · rintro ⟨j,hj⟩
          cases j with
          | zero => simp at hj
          | succ j => exact ⟨j, by rw [pow_succ] at hj; omega⟩
      · simp only [zero_ne_one, false_iff, not_exists]
        intro j hj
        cases j with
        | zero => simp at hj
        | succ j => rw [pow_succ] at hj; omega

end OMAproof

theorem OMA.solution : type_of% @OMA.S_oeis_a295811.main := by
  intro A ha rec k
  rw [← ZMod.intCast_eq_one_iff_odd]
  exact OMAproof.support_equation _ (OMAproof.series_equation A ha rec) k
