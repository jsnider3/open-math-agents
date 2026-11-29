import OMAStatements.S_oeis_a026004
import Mathlib

-- Credit: @jsnider3

namespace OMAproof
open OMA.S_oeis_a026004

def d (r n : ℕ) := (3*n+r).choose n

lemma bound (r n : ℕ) : (d r n : ℝ) ≤ (3/2:ℝ)^r * (27/4:ℝ)^n := by
  have h := Finset.single_le_sum (f := fun i => (1:ℝ)^i * 2^(3*n+r-i) * ((3*n+r).choose i : ℝ))
    (fun i _ => by positivity) (Finset.mem_range.mpr (show n < 3*n+r+1 by omega))
  rw [← add_pow] at h
  simp only [one_pow, one_mul, show 3*n+r-n = 2*n+r by omega] at h
  have hp : (0:ℝ) < 2^(2*n+r) := by positivity
  apply (le_of_mul_le_mul_left ?_ hp : (d r n : ℝ) ≤ _)
  calc
    _ ≤ ((1:ℝ)+2)^(3*n+r) := h
    _ = _ := by
      rw [show (1:ℝ)+2 = 3 by norm_num, pow_add, pow_mul, pow_add, pow_mul]
      rw [div_pow, div_pow]
      norm_num
      field_simp

lemma series (x : ℝ) (hx : 0 < x) (h : x < 4/27) (r : ℕ) :
    Summable (fun n => (d r n : ℝ)*x^n) ∧
    (∑' n, (d r n : ℝ)*x^n) ≤ (3/2:ℝ)^r * (1-27/4*x)⁻¹ := by
  have hq : 27/4*x < 1 := by linarith
  have hg := summable_geometric_of_lt_one (by positivity : 0 ≤ 27/4*x) hq
  have hb (n : ℕ) : (d r n : ℝ)*x^n ≤ (3/2:ℝ)^r*(27/4*x)^n := by
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (bound r n) (by positivity)
  have hs := Summable.of_nonneg_of_le (fun n => by positivity) hb (hg.mul_left ((3/2:ℝ)^r))
  refine ⟨hs, ?_⟩
  apply (hs.tsum_le_tsum hb (hg.mul_left ((3/2:ℝ)^r))).trans_eq
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hq]

lemma shift (r n : ℕ) : d (r+1) (n+1) = d r (n+1) + d (r+3) n := by
  unfold d
  rw [show 3*(n+1)+(r+1) = (3*(n+1)+r)+1 by omega, Nat.choose_succ_succ]
  rw [show 3*n+(r+3) = 3*(n+1)+r by omega, Nat.add_comm]

lemma initial (n : ℕ) : d 0 (n+1) = 3 * d 2 n := by
  have h := Nat.add_one_mul_choose_eq (3*n+2) n
  unfold d
  rw [show 3*(n+1)+0 = (3*n+2)+1 by omega]
  nlinarith

lemma uniqueSeq (x y : ℝ) (hx : 0 < x) (h : x < 4/27)
    (hy : 0 ≤ y) (hy' : y ≤ 3/2) (hc : y = 1+x*y^3)
    (D : ℕ → ℝ) (hd : ∀ r, 0 ≤ D r)
    (K : ℝ) (hb : ∀ r, D r ≤ (3/2:ℝ)^r*K)
    (hr : ∀ r, D (r+1) = D r+x*D (r+3)) :
    ∀ r, D r = D 0*y^r := by
  let E (r : ℕ) := D r - D 0*y^r
  let w : ℝ := 3/2
  have hw : 0 < w := by norm_num [w]
  let f (r : ℕ) := |E r| / w^r
  have hf (r : ℕ) : 0 ≤ f r := by dsimp [f]; positivity
  have hb' : BddAbove (Set.range f) := by
    use K+D 0
    rintro _ ⟨r,rfl⟩
    apply (div_le_iff₀ (pow_pos hw r)).2
    have he := abs_sub (D r) (D 0*y^r)
    have hpow := pow_le_pow_left₀ hy hy' r
    have hh := mul_le_mul_of_nonneg_left hpow (hd 0)
    dsimp [E,w]
    rw [abs_of_nonneg (hd r), abs_of_nonneg (mul_nonneg (hd 0) (pow_nonneg hy r))] at he
    nlinarith [hb r]
  let M := sSup (Set.range f)
  have hm (r : ℕ) : f r ≤ M := le_csSup hb' ⟨r,rfl⟩
  have hM := (hf 0).trans (hm 0)
  have he (r : ℕ) : |E r| ≤ M*w^r := (div_le_iff₀ (pow_pos hw r)).1 (hm r)
  have heq (r : ℕ) : E (r+1) = E r+x*E (r+3) := by
    dsimp [E]
    rw [hr, pow_succ, pow_add]
    linear_combination -(D 0*y^r)*(hc)
  have hM' : M ≤ (2/3+x*(9/4))*M := by
    apply csSup_le (Set.range_nonempty f)
    rintro _ ⟨r,rfl⟩
    cases r with
    | zero => simp [f,E]; positivity
    | succ r =>
      apply (div_le_iff₀ (pow_pos hw _)).2
      rw [heq]
      calc
        _ ≤ |E r|+|x*E (r+3)| := abs_add_le _ _
        _ ≤ M*w^r+x*(M*w^(r+3)) := by
          rw [abs_mul,abs_of_pos hx]
          exact add_le_add (he r) (mul_le_mul_of_nonneg_left (he _) hx.le)
        _ = _ := by rw [pow_succ, pow_add]; dsimp [w]; ring
  have hsmall : 2/3+x*(9/4) < 1 := by linarith
  have hzero : M = 0 := by
    by_contra hn
    have := mul_pos (sub_pos.mpr hsmall) (lt_of_le_of_ne hM (Ne.symm hn))
    nlinarith
  intro r
  have hh := he r
  rw [hzero,zero_mul,abs_nonpos_iff] at hh
  exact sub_eq_zero.mp hh

lemma trig (x : ℝ) (hx : 0 < x) (hh : x < 4/27) :
    ∃ y : ℝ, 0 ≤ y ∧ y ≤ 3/2 ∧ y = 1+x*y^3 ∧
      (1-3*x*y^2) ≠ 0 ∧ G x = (y-x*y^4)/(1-3*x*y^2) := by
  let u := 3*Real.sqrt 3*Real.sqrt x/2
  have hu : 0 < u := by dsimp [u]; positivity
  have hu2 : u^2 = 27*x/4 := by
    dsimp [u]
    rw [div_pow,mul_pow,mul_pow,Real.sq_sqrt hx.le,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    ring
  have hu1 : u < 1 := by nlinarith
  let t := Real.arcsin u / 3
  have ht : 3*t = Real.arcsin u := by dsimp [t]; ring
  have ht0 : 0 < t := by dsimp [t]; exact div_pos (Real.arcsin_pos.mpr hu) (by norm_num)
  have ht1 : t < Real.pi/6 := by linarith [Real.arcsin_lt_pi_div_two.mpr hu1]
  let s := Real.sin t
  let c := Real.cos t
  have hs : 0 < s := Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith [Real.pi_pos])
  have hc : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  have hs' : s < 1/2 := by
    rw [← Real.sin_pi_div_six]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) ht1
  let v := 3-4*s^2
  let z := 1-4*s^2
  have hz : 0 < z := by dsimp [z]; nlinarith [mul_pos (by linarith : 0 < 1/2-s) (by linarith : 0 < 1/2+s)]
  have hv : 2 < v := by dsimp [v,z] at *; linarith
  have huv : u = s*v := by
    have he := Real.sin_arcsin (by linarith : -1 ≤ u) hu1.le
    rw [← ht,Real.sin_three_mul] at he
    dsimp [v,s]; linarith
  have hxx : x = 4*s^2*v^2/27 := by rw [huv,mul_pow] at hu2; linarith
  have hcos : Real.cos (3*t) = c*z := by
    rw [Real.cos_three_mul]
    dsimp [z,c,s]
    linear_combination 4*Real.cos t * (Real.sin_sq_add_cos_sq t)
  have hrad : Real.sqrt 3 * Real.sqrt (4/3-9*x) = 2*(c*z) := by
    have ha : 0 ≤ 4/3-9*x := by linarith
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
    have hsin : Real.sin (3*t) = u := ht ▸ Real.sin_arcsin (by linarith) hu1.le
    have hh' := Real.sin_sq_add_cos_sq (3*t)
    rw [hsin,hcos] at hh'
    nlinarith
  have harc : Real.arccos (1-27*x/2) = 2*Real.arcsin u := by
    have he : Real.cos (2*Real.arcsin u) = 1-27*x/2 := by
      rw [Real.cos_two_mul_eq_one_sub,Real.sin_arcsin (by linarith) hu1.le]; linarith
    rw [← he, Real.arccos_cos (by linarith) (by linarith [Real.arcsin_lt_pi_div_two.mpr hu1])]
  have hfrac : Real.sqrt x * Real.sin (2*t) / Real.sqrt (4/3-9*x) =
      (2*s*v/3)*(2*s*c)/(2*(c*z)) := by
    have hr : 0 < Real.sqrt (4/3-9*x) := Real.sqrt_pos.2 (by linarith)
    rw [div_eq_div_iff hr.ne' (by positivity),Real.sin_two_mul]
    change Real.sqrt x * (2*s*c) * (2*(c*z)) = _
    rw [← hrad]
    have he : Real.sqrt x * Real.sqrt 3 = 2*s*v/3 := by
      dsimp [u] at huv; linarith
    linear_combination (2*s*c*Real.sqrt (4/3-9*x))*he
  have hd : 1-3*x*(3/v)^2 = z := by rw [hxx]; dsimp [z]; field_simp; ring
  refine ⟨3/v, by positivity, (div_le_iff₀ (by linarith)).2 (by linarith), ?_, hd ▸ hz.ne', ?_⟩
  · rw [hxx]; field_simp [show v ≠ 0 by linarith]; dsimp [v]; ring
  · unfold G
    change (Real.sqrt x * Real.sin (2/3*Real.arcsin u) / _ - Real.cos (1/3*Real.arccos _) + 1) / _ = _
    rw [harc,show 2/3*Real.arcsin u = 2*t by dsimp [t]; ring,
      show 1/3*(2*Real.arcsin u) = 2*t by dsimp [t]; ring,
      hfrac,Real.cos_two_mul_eq_one_sub,hd,hxx]
    change (_ - (1-2*s^2)+1)/_ = _
    field_simp [show v ≠ 0 by linarith,hz.ne',hs.ne',hc.ne']
    dsimp [v,z]; ring

lemma evaluate (x : ℝ) (hx : 0 < x) (hh : x < 4/27) :
    HasSum (fun n : ℕ => (a n : ℝ)*x^n) (G x) := by
  let F (r n : ℕ) := (d r n : ℝ)*x^n
  let D (r : ℕ) := ∑' n, F r n
  have full (r : ℕ) : HasSum (F r) (D r) := (series x hx hh r).1.hasSum
  have tail (r : ℕ) : HasSum (fun n => F r (n+1)) (D r-1) := by
    simpa [F,d] using (hasSum_nat_add_iff' 1).2 (full r)
  have hr (r : ℕ) : D (r+1) = D r + x*D (r+3) := by
    have he : HasSum (fun n => F (r+1) (n+1)) ((D r-1)+x*D (r+3)) := by
      convert (tail r).add ((full (r+3)).mul_left x) using 1
      funext n
      dsimp [F]; rw [shift,Nat.cast_add,pow_succ]; ring
    linarith [he.unique (tail (r+1))]
  have hi : D 0-1 = (3*x)*D 2 := by
    apply (tail 0).unique
    apply ((full 2).mul_left (3*x)).congr_fun
    intro n
    dsimp [F]; rw [initial,Nat.cast_mul,pow_succ]; norm_num; ring
  obtain ⟨y,hy,hy',hc,hn,hg⟩ := trig x hx hh
  have hD := uniqueSeq x y hx hh hy hy' hc D (fun r => tsum_nonneg (fun n => by dsimp [F]; positivity))
    _ (fun r => (series x hx hh r).2) hr
  have htot : D 1-x*D 4 = G x := by
    rw [hg,hD 1,hD 4,eq_div_iff hn]
    rw [hD 2] at hi
    linear_combination (y-x*y^4)*hi
  rw [← htot, ← hasSum_nat_add_iff' 1]
  convert (tail 1).sub ((full 4).mul_left x) using 1
  · funext n
    simp [a,F,d,pow_succ,show 3*(n+1)+1=3*n+4 by omega]
    ring
  · simp [a]; ring

end OMAproof

theorem OMA.solution : type_of% @OMA.S_oeis_a026004.main := by
  exact OMAproof.evaluate
