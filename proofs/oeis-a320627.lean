import OMAStatements.S_oeis_a320627
import Mathlib

-- Credit: @jsnider3

namespace OMAproof
open OMA.S_oeis_a320627 Polynomial Finset

def v : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | k+2 => -3*v (k+1)-3*v k

lemma vS (r : ℕ) : v (r+2) = -3*v (r+1)-3*v r := by rw [v]

def F {R : Type*} [CommRing R] (t : R) := 3*(t^2-t)
def E {R : Type*} [CommRing R] (t : R) : ℕ → R
  | 0 => 0
  | k+1 => F t ^ k - E t k - (v (k+1):R)*t^k

def tr {R : Type*} [AddMonoid R] (f : ℕ → R) : ℕ → ℕ → R
  | 0,s => f s
  | n+1,s => tr f n s + tr f n (s+1)

lemma tr_sum {R : Type*} [CommSemiring R] (f : ℕ → R) (n s : ℕ) :
    tr f n s = ∑ j ∈ range (n+1), (n.choose j:R)*f (s+j) := by
  induction n generalizing s with
  | zero => simp [tr]
  | succ n ih =>
    rw [tr,ih,ih,Finset.sum_range_succ' (f := fun j => ((n+1).choose j:R)*f (s+j))]
    simp only [Nat.choose_succ_succ,Nat.cast_add,add_mul,Finset.sum_add_distrib,Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.add_zero]
    rw [Finset.sum_range_succ' (f := fun j => (n.choose j:R)*f (s+j)),
      Finset.sum_range_succ (f := fun j => (n.choose (j+1):R)*f (s+(j+1)))]
    simp [add_comm,add_left_comm]

lemma tr_ext {R : Type*} [AddMonoid R] (f g : ℕ → R) (n : ℕ)
    (h : ∀ s, f s=g s) (s : ℕ) : tr f n s=tr g n s := by rw [funext h]

lemma tr_step {R : Type*} [AddMonoid R] (f : ℕ → R) (n s : ℕ) :
    tr f (n+1) s = tr (fun k => f k+f (k+1)) n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => exact congrArg₂ (·+·) (ih s) (ih (s+1))

lemma tr_pow {R : Type*} [CommRing R] (t : R) (n s : ℕ) :
    tr (fun k => t^k) n s = (1+t)^n*t^s := by
  induction n generalizing s with
  | zero => simp [tr]
  | succ n ih => rw [tr,ih,ih,pow_succ,pow_succ]; ring

lemma tr_v (m s : ℕ) : tr v (3*m) s = v s := by
  induction m generalizing s with
  | zero => rfl
  | succ m ih =>
    rw [show 3*(m+1) = 3*m+3 by omega]
    simp only [tr,ih]
    rw [show s+1+1+1=s+1+2 by omega, vS (s+1), show s+1+1=s+2 by omega, vS s]
    ring

lemma poly_identity {R : Type*} [CommRing R] (t : R) (r : ℕ) :
    (1+F t)*E t r = F t^r - t^r*((v (r+1):R)+3*(v r:R)*t) := by
  induction r with
  | zero => simp [v,E]
  | succ r ih =>
    rw [E,show r+1+1=r+2 by omega,vS r]
    push_cast
    dsimp [F] at *
    linear_combination -ih

lemma v_dvd (r : ℕ) : (3:ℤ)^(r/2) ∣ v (r+1) ∧ (3:ℤ)^(r/2) ∣ 3*v r := by
  induction r using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more r ih _ =>
    rw [show (r+2)/2=r/2+1 by omega,pow_succ,vS (r+1),vS r]
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := ih
    constructor
    · refine ⟨2*a+b,?_⟩
      linear_combination 6*ha+3*hb
    · refine ⟨-3*a-b,?_⟩
      linear_combination -9*ha-3*hb

lemma E_dvd (r : ℕ) : (3:ℤ[X])^(r/2) ∣ E X r := by
  let t : ℤ[X] := X
  have hc : IsCoprime (3:ℤ[X]) (1+F t) :=
    ⟨-(t^2-t),1,by dsimp [F]; ring⟩
  apply (hc.pow_left (m := r/2)).dvd_of_dvd_mul_left
  rw [poly_identity]
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := v_dvd r
  have ha' : (v (r+1):ℤ[X]) = 3^(r/2)*(a:ℤ[X]) := by exact_mod_cast ha
  have hb' : 3*(v r:ℤ[X]) = 3^(r/2)*(b:ℤ[X]) := by exact_mod_cast hb
  apply dvd_sub
  · dsimp [F]; rw [mul_pow]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 3 (by omega)) _
  · rw [ha',hb']
    use t^r*((a:ℤ[X])+(b:ℤ[X])*t); ring

lemma E_degree (r : ℕ) : (E (X : ℤ[X]) r).natDegree ≤ 2*r := by
  induction r with
  | zero => simp [E]
  | succ r ih =>
    rw [E]
    apply (natDegree_sub_le ..).trans
    apply max_le
    · apply (natDegree_sub_le ..).trans
      apply max_le
      · apply natDegree_pow_le.trans
        have h : (F (X:ℤ[X])).natDegree ≤ 2 := by
          dsimp [F]; compute_degree
        nlinarith
      · omega
    · change (((C (v (r+1)))*X^r : ℤ[X]).natDegree ≤ _)
      apply (natDegree_C_mul_le ..).trans
      simp; omega

abbrev IType := ℤ[X] →ₗ[ℤ] ℚ

lemma integral_exists : ∃ I : IType, ∀ k z, I (monomial k z) = (z:ℚ)/(k+1) := by
  let I : IType := Polynomial.lsum (fun k : ℕ => LinearMap.toSpanSingleton ℤ ℚ (1/((k:ℚ)+1)))
  refine ⟨I,fun k z => ?_⟩
  change (monomial k z).sum _ = _
  rw [Polynomial.sum_monomial_index]
  · simp [LinearMap.toSpanSingleton_apply,div_eq_mul_inv]
  · simp

def beta : ℕ → ℚ
  | 0 => 1
  | n+1 => -3*(n+1)/(4*(n+1)+2)*beta n

def bE : ℕ → ℚ
  | 0 => 0
  | n+1 => beta n-bE n-(v (n+1):ℚ)/(n+1)

def weight (i : ℕ) := bE (i+1)/(2*(i+1))

section
variable (I : IType)

lemma int_const (z : ℤ) (p : ℤ[X]) : I ((z:ℤ[X])*p) = z*I p := by
  simpa [zsmul_eq_mul] using I.map_smul z p

lemma int_one (hI : ∀ k z, I (monomial k z) = (z:ℚ)/(k+1)) : I 1 = 1 := by simpa using hI 0 1

lemma fundamental (hI : ∀ k z, I (monomial k z) = (z:ℚ)/(k+1)) (p : ℤ[X]) : I (derivative p) = ((eval (1:ℤ) p:ℤ):ℚ) - ((eval (0:ℤ) p:ℤ):ℚ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add,eval_add,Int.cast_add,hp,hq]; ring
  | monomial n z =>
    cases n with
    | zero => simp
    | succ n =>
      rw [derivative_monomial_succ,hI]
      simp [eval_monomial]
      field_simp

lemma integral_rec (hI : ∀ k z, I (monomial k z) = (z:ℚ)/(k+1)) (c : ℤ) (n : ℕ) :
    (4*(n+1)+2:ℚ)*I (((c:ℤ[X])+F X)^(n+1)) +
    (n+1)*(3-4*(c:ℚ))*I (((c:ℤ[X])+F X)^n) = 2*(c:ℚ)^(n+1) := by
  let P : ℤ[X] := (c:ℤ[X])+F X
  have hd : derivative ((2*X-1)*P^(n+1)) =
      ((4*((n:ℤ)+1)+2:ℤ):ℤ[X])*P^(n+1) +
      ((((n:ℤ)+1)*(3-4*c):ℤ):ℤ[X])*P^n := by
    rw [derivative_mul,derivative_pow,Nat.add_sub_cancel]
    have hp : derivative P = 3*(2*X-1) := by simp [P,F,derivative_sub,derivative_mul,derivative_pow]
    rw [hp]
    simp [derivative_sub,derivative_mul,pow_succ,P,F]
    ring
  have hh := fundamental I hI ((2*X-1)*P^(n+1))
  rw [hd,map_add,int_const,int_const] at hh
  simp [P,F] at hh
  unfold F
  linear_combination hh

lemma int_beta (hI : ∀ k z, I (monomial k z) = (z:ℚ)/(k+1)) (n : ℕ) : I (F X ^ n) = beta n := by
  induction n with
  | zero => simpa [beta] using int_one I hI
  | succ n ih =>
    have hh := integral_rec I hI 0 n
    simp [ih] at hh
    rw [beta]
    field_simp
    linarith

lemma int_E (hI : ∀ k z, I (monomial k z) = (z:ℚ)/(k+1)) (r : ℕ) : I (E X r) = bE r := by
  induction r with
  | zero => simp [E,bE]
  | succ r ih =>
    rw [E,bE,map_sub,map_sub,int_beta I hI,ih]
    change _ - I (C (v (r+1))*X^r) = _
    rw [C_mul_X_pow_eq_monomial,hI]

lemma central_sum (hI : ∀ k z, I (monomial k z) = (z:ℚ)/(k+1)) (n : ℕ) : (A006134 n : ℚ) =
    (n+1)*Nat.centralBinom (n+1)*I ((1+F X)^n)/2 := by
  induction n with
  | zero => norm_num [A006134,Nat.centralBinom,int_one I hI]
  | succ n ih =>
    have hr := integral_rec I hI 1 n
    norm_num at hr
    have hstep : ((n:ℚ)+1+1)*Nat.centralBinom (n+1+1) =
        2*(2*((n:ℚ)+1)+1)*Nat.centralBinom (n+1) := by exact_mod_cast Nat.succ_mul_centralBinom_succ (n+1)
    have he : A006134 (n+1) = A006134 n + Nat.centralBinom (n+1) := Finset.sum_range_succ ..
    rw [he,Nat.cast_add,ih,Nat.cast_succ,hstep]
    linear_combination -((Nat.centralBinom (n+1):ℚ)/2)*hr

lemma int_transform (hI : ∀ k z, I (monomial k z) = (z:ℚ)/(k+1)) (n : ℕ) (hn : 3 ∣ n+1) :
    I ((1+F X)^n) = ∑ j ∈ range (n+1), (n.choose j:ℚ)*(bE j+bE (j+1)) := by
  have hv := tr_sum v (n+1) 0
  obtain ⟨m,hm⟩ := hn
  rw [hm,tr_v,← hm,Finset.sum_range_succ'] at hv
  simp only [Nat.zero_add,v,Nat.choose_zero_right,Nat.cast_one,mul_zero,add_zero] at hv
  have hv' : (∑ j ∈ range (n+1), (n.choose j:ℚ)*((v (j+1):ℚ)/(j+1)))=0 := by
    apply mul_left_cancel₀ (a := (n:ℚ)+1) (by positivity)
    rw [mul_zero,Finset.mul_sum]
    have hz : (∑ j ∈ range (n+1), ((n+1).choose (j+1):ℚ)*(v (j+1):ℚ))=0 := by exact_mod_cast hv.symm
    rw [← hz]
    apply Finset.sum_congr rfl
    intro j _
    have hh : ((n:ℚ)+1)*n.choose j = ((n+1).choose (j+1):ℚ)*(j+1) := by exact_mod_cast Nat.add_one_mul_choose_eq n j
    field_simp
    linear_combination (v (j+1):ℚ)*hh
  have hpow := tr_pow (F (X:ℤ[X])) n 0
  rw [tr_sum] at hpow
  simp only [Nat.zero_add,pow_zero,mul_one] at hpow
  rw [← hpow,map_sum]
  have hc (j : ℕ) : I ((n.choose j:ℤ[X])*F X^j) = (n.choose j:ℚ)*beta j := by
    rw [← int_beta I hI]
    exact int_const I (n.choose j) _
  simp_rw [hc]
  calc
    _ = ∑ j ∈ range (n+1), ((n.choose j:ℚ)*(bE j+bE (j+1)) + n.choose j*((v (j+1):ℚ)/(j+1))) := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [bE]; ring
    _ = _ := by rw [Finset.sum_add_distrib,hv',add_zero]

end

lemma exact_sum (n : ℕ) (hn : 3 ∣ n+1) :
    (A006134 n : ℚ) = ((n:ℚ)+1)^2*Nat.centralBinom (n+1)*
      (∑ j ∈ range (n+1), (n.choose j:ℚ)*weight j) := by
  obtain ⟨I,hI⟩ := integral_exists
  rw [central_sum I hI,int_transform I hI n hn]
  have hh := tr_sum bE (n+1) 0
  rw [tr_step,tr_sum] at hh
  simp only [Nat.zero_add] at hh
  rw [hh,Finset.sum_range_succ']
  simp only [show bE 0=0 from rfl,Nat.choose_zero_right,Nat.cast_one,mul_zero,add_zero]
  have hcoef (j : ℕ) : ((n+1).choose (j+1):ℚ)*bE (j+1) =
      (2*((n:ℚ)+1))*((n.choose j:ℚ)*weight j) := by
    have he : ((n:ℚ)+1)*n.choose j = ((n+1).choose (j+1):ℚ)*(j+1) := by exact_mod_cast Nat.add_one_mul_choose_eq n j
    unfold weight
    field_simp
    linear_combination -bE (j+1)*he
  simp_rw [hcoef]
  rw [← Finset.mul_sum]; ring

def loc : Subring ℚ where
  carrier := {q | ∃ b : ℕ, Nat.Coprime 3 b ∧ ∃ a : ℤ, q*b=a}
  one_mem' := ⟨1,by decide,1,by norm_num⟩
  zero_mem' := ⟨1,by decide,0,by norm_num⟩
  neg_mem' := by
    rintro q ⟨b,hb,a,ha⟩
    exact ⟨b,hb,-a,by push_cast; linear_combination -ha⟩
  add_mem' := by
    rintro q z ⟨b,hb,a,ha⟩ ⟨d,hd,c,hc⟩
    exact ⟨b*d,hb.mul_right hd,a*d+c*b,by push_cast; linear_combination (d:ℚ)*ha+(b:ℚ)*hc⟩
  mul_mem' := by
    rintro q z ⟨b,hb,a,ha⟩ ⟨d,hd,c,hc⟩
    exact ⟨b*d,hb.mul_right hd,a*c,by push_cast; linear_combination (z*d)*ha+(a:ℚ)*hc⟩

lemma loc_den (q : ℚ) (h : Nat.Coprime 3 q.den) : q ∈ loc :=
  ⟨q.den,h,q.num,by simp⟩

lemma expbound (r : ℕ) (hr : 16 ≤ r) : r*(2*r+1)<3^(r/2-2) := by
  obtain ⟨k,rfl⟩ : ∃ k, r=16+k := ⟨r-16,by omega⟩
  clear hr
  induction k using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more k ih _ =>
    rw [show (16+(k+2))/2-2=((16+k)/2-2)+1 by omega,pow_succ]
    nlinarith

lemma loc_term (r d : ℕ) (hr : 16 ≤ r) (hd : d ≤ 2*r) (z : ℤ) :
    ((3:ℚ)^(r/2)*z/(d+1)/(2*r)/27) ∈ loc := by
  obtain ⟨i,u,hu,heu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show r≠0 by omega) 3 (by decide)
  obtain ⟨j,w,hw,hew⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.succ_ne_zero d) 3 (by decide)
  have hpow : 3^(i+j) ≤ r*(2*r+1) := by
    rw [pow_add]
    apply Nat.mul_le_mul
    · exact Nat.le_of_dvd (by omega) ⟨_,heu⟩
    · exact (Nat.le_of_dvd (Nat.succ_pos d) ⟨_,hew⟩).trans (by omega)
  have hh := (Nat.pow_lt_pow_iff_right (by decide : 1<3)).1 (hpow.trans_lt (expbound r hr))
  let k := r/2-(i+j+3)
  have hsplit : r/2=i+j+3+k := by dsimp [k]; omega
  have hu' := Nat.prime_three.coprime_iff_not_dvd.mpr hu
  have hw' := Nat.prime_three.coprime_iff_not_dvd.mpr hw
  refine ⟨2*u*w,((by decide : Nat.Coprime 3 2).mul_right hu').mul_right hw',3^k*z,?_⟩
  have hew' : (d:ℚ)+1=(3:ℚ)^j*w := by exact_mod_cast hew
  have heu' : (r:ℚ)=(3:ℚ)^i*u := by exact_mod_cast heu
  have huz : u ≠ 0 := by rintro rfl; simp at hu
  have hwz : w ≠ 0 := by rintro rfl; simp at hw
  rw [hsplit,hew',heu']
  push_cast
  simp only [pow_add]
  field_simp; ring

lemma tail_weight (i : ℕ) (hi : 15 ≤ i) : weight i /27 ∈ loc := by
  obtain ⟨I,hI⟩ := integral_exists
  let r := i+1
  let p := E (X:ℤ[X]) r
  obtain ⟨g,hg⟩ := E_dvd r
  have hd : p.natDegree ≤ 2*r := E_degree r
  unfold weight
  rw [← int_E I hI]
  rw [← Nat.cast_succ]
  change I p/(2*(r:ℚ))/27 ∈ loc
  rw [p.as_sum_range' (2*r+1) (by omega),map_sum,Finset.sum_div,Finset.sum_div]
  apply loc.sum_mem
  intro d hdm
  rw [hI]
  have hc : p.coeff d = (3:ℤ)^(r/2)*g.coeff d := by
    dsimp [p]
    rw [hg,← map_ofNat C 3,← map_pow,coeff_C_mul]
  rw [hc]
  push_cast
  exact loc_term r d (by dsimp [r]; omega) (by have := mem_range.mp hdm; omega) _

def residues : ℕ → ℕ
  | 0 => 0
  | 1 => 7
  | 2 => 9
  | 3 => 18
  | 4 => 9
  | 5 => 24
  | 6 => 18
  | 7 => 18
  | _+8 => 0

lemma weights (i : ℕ) : (weight i-residues i)/27 ∈ loc := by
  by_cases hi : i<15
  · apply loc_den
    exact (by intro j; fin_cases j <;> norm_num [weight,bE,beta,v,residues] : ∀ j : Fin 15, Nat.Coprime 3 ((weight j.val-residues j.val)/27).den) ⟨i,hi⟩
  · have hr : residues i=0 := by
      obtain ⟨k,rfl⟩ : ∃ k, i=k+8 := ⟨i-8,by omega⟩
      rfl
    simpa [hr] using tail_weight i (by omega)


lemma frob {R : Type*} [CommRing R] (t : R) (m : ℕ) :
    (3:R)^(m+1) ∣ (1+t)^(3^(m+1))-(1+t^3)^(3^m) := by
  induction m with
  | zero => use t+t^2; norm_num; ring
  | succ m ih =>
    let a := (1+t)^(3^(m+1))
    let b := (1+t^3)^(3^m)
    obtain ⟨u,hu⟩ := ih
    have he : a=b+3^(m+1)*u := by dsimp [a,b]; linear_combination hu
    change 3^(m+1+1) ∣ _
    have he1 : (1+t)^(3^(m+1+1))=a^3 := by rw [pow_succ 3 (m+1),pow_mul]
    have he2 : (1+t^3)^(3^(m+1))=b^3 := by rw [pow_succ 3 m,pow_mul]
    rw [he1,he2]
    change _ ∣ a^3-b^3
    rw [he]
    use b^2*u + b*3^(m+1)*u^2 + (3*(3^m)^2)*u^3
    simp only [pow_add]; ring

lemma central_step (c m : ℕ) : Nat.centralBinom (c*3^(m+1)) ≡
    Nat.centralBinom (c*3^m) [MOD 3^(m+1)] := by
  let t : ℤ[X] := X
  have hh := (frob t m).trans (sub_dvd_pow_sub_pow _ _ (2*c))
  obtain ⟨g,hg⟩ := hh
  let n := c*3^m
  have h1 : 3^(m+1)*(2*c)=2*(c*3^(m+1)) := by ring
  have h2 : 3^m*(2*c)=2*n := by dsimp [n]; ring
  rw [← pow_mul,← pow_mul,h1,h2] at hg
  have hex : (1+t^3)^(2*n)=expand ℤ 3 ((1+X)^(2*n)) := by simp [t]
  rw [hex] at hg
  have hk := congrArg (fun p : ℤ[X] => p.coeff (3*n)) hg
  have hn : 3*n = c*3^(m+1) := by dsimp [n]; ring
  simp only [coeff_sub,t,coeff_one_add_X_pow,coeff_expand_mul' (by decide : 0<3)] at hk
  rw [← map_ofNat C 3,← map_pow,coeff_C_mul] at hk
  rw [Nat.modEq_iff_dvd]
  use -(g.coeff (3*n))
  unfold Nat.centralBinom
  push_cast
  rw [hn] at hk
  rw [hn]
  dsimp only [n] at *
  linear_combination -hk

lemma central_even (m : ℕ) (hm : 1 ≤ m) : Nat.centralBinom (3^m) ≡ 20 [MOD 27] := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : m < 2
    · interval_cases m <;> decide
    have hh := (central_step 1 m).of_dvd (show 27 ∣ 3^(m+1) from pow_dvd_pow 3 (by omega : 3 ≤ m+1))
    simpa using hh.trans (by simpa using ih (by omega))

lemma central_odd (m : ℕ) (hm : 1 ≤ m) : Nat.centralBinom (2*3^m) ≡ 33 [MOD 81] := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : m < 3
    · interval_cases m <;> norm_num [Nat.ModEq,Nat.centralBinom,Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial,Nat.factorial]
    exact ((central_step 2 m).of_dvd (show 81 ∣ 3^(m+1) from pow_dvd_pow 3 (by omega : 4 ≤ m+1))).trans (ih (by omega))

def state (k : ℕ) : ℕ → ℕ
  | 0 => 23
  | 1 => 16+12*k
  | 2 => 24*k
  | 3 => 6
  | 4 => 21+9*k
  | 5 => 24
  | 6 => 0
  | 7 => 18
  | _+8 => 0

lemma states (k s : ℕ) : tr residues (3*k+2) s ≡ state k s [MOD 27] := by
  induction k generalizing s with
  | zero =>
    by_cases hs : s < 8
    · interval_cases s <;> decide
    obtain ⟨u,rfl⟩ : ∃ u, s=u+8 := ⟨s-8,by omega⟩
    rfl
  | succ k ih =>
    have he (n s : ℕ) : tr residues (n+3) s = tr residues n s + 3*tr residues n (s+1) +
        3*tr residues n (s+2) + tr residues n (s+3) := by simp only [tr,show s+1+1=s+2 from rfl,show s+2+1=s+3 from rfl]; omega
    rw [show 3*(k+1)+2=3*k+2+3 by omega,he]
    apply Nat.ModEq.trans (((ih s).add ((ih (s+1)).mul_left 3)).add ((ih (s+2)).mul_left 3) |>.add (ih (s+3)))
    by_cases hs : s < 8
    · interval_cases s <;> simp [state,Nat.ModEq] <;> omega
    obtain ⟨u,rfl⟩ : ∃ u, s=u+8 := ⟨s-8,by omega⟩
    rfl

lemma normalized (n : ℕ) (hn : 3 ∣ n+1) :
    ∃ q ∈ loc, (A006134 n : ℚ) = ((n:ℚ)+1)^2*Nat.centralBinom (n+1)*(23+27*q) := by
  obtain ⟨m,hm⟩ := hn
  obtain ⟨k,rfl⟩ : ∃ k, m=k+1 := ⟨m-1,by omega⟩
  have hn' : n=3*k+2 := by omega
  have hc := states k 0
  change tr residues (3*k+2) 0 ≡ 23 [MOD 27] at hc
  obtain ⟨z,hz⟩ := (Nat.modEq_iff_dvd.mp hc.symm)
  rw [← hn',tr_sum] at hz
  simp only [Nat.zero_add,Nat.cast_id] at hz
  let Q := ∑ j ∈ range (n+1), (n.choose j:ℚ)*((weight j-residues j)/27)
  refine ⟨Q+z,loc.add_mem (loc.sum_mem fun j _ => loc.mul_mem (natCast_mem loc _) (weights j)) (intCast_mem loc _),?_⟩
  rw [exact_sum n ⟨_,hm⟩]
  congr 1
  have hh : (∑ j ∈ range (n+1), (n.choose j:ℚ)*(residues j:ℚ))-23=27*z := by exact_mod_cast hz
  dsimp only [Q]
  rw [mul_add,Finset.mul_sum]
  have hd : ∀ j, 27*((n.choose j:ℚ)*((weight j-residues j)/27)) =
      (n.choose j:ℚ)*weight j - n.choose j*(residues j:ℚ) := by intro j; ring
  simp_rw [hd,Finset.sum_sub_distrib]
  linarith

lemma extract_residue (s n r : ℕ) (hr : r<27) (q : ℚ) (hq : q ∈ loc)
    (hs : (s:ℚ)=3^n*(r+27*q)) : s/3^n%27=r := by
  obtain ⟨b,hb,z,hz⟩ := hq
  have he : ((s:ℤ)-3^n*r)*b=3^(n+3)*z := by
    apply (Int.cast_injective (α := ℚ))
    push_cast
    rw [pow_add]
    linear_combination (b:ℚ)*hs + 27*(3:ℚ)^n*hz
  have hc : IsCoprime ((3:ℤ)^(n+3)) (b:ℤ) := hb.isCoprime.pow_left
  obtain ⟨u,hu⟩ := hc.dvd_of_dvd_mul_right ⟨z,he⟩
  have heq : (s:ℤ)=(r+27*u)*(3:ℤ)^n := by
    rw [pow_add] at hu; linear_combination hu
  have hdiv : ((s/3^n:ℕ):ℤ) = r+27*u := by
    rw [Int.natCast_ediv, Nat.cast_pow]
    push_cast
    rw [heq,Int.mul_ediv_cancel _ (by positivity)]
  omega

lemma even_case (m : ℕ) (hm : 1 ≤ m) : a (2*m)%27=1 := by
  let N := 3^m
  have hp : 0<N := by dsimp [N]; positivity
  have hd : 3 ∣ N := pow_dvd_pow 3 (show 1 ≤ m from hm)
  have hN : N-1+1 = N := by omega
  obtain ⟨q,hq,hs⟩ := normalized (N-1) (hN ▸ hd)
  have H : (((N-1:ℕ):ℚ)+1)=(N:ℚ) := by exact_mod_cast hN
  rw [hN,H] at hs
  have hc := (central_even m hm).symm.dvd
  obtain ⟨z,hz⟩ := hc
  have hB : (Nat.centralBinom N:ℚ)-20=27*z := by exact_mod_cast hz
  have hpar : (2*m)%2=0 := by omega
  simp only [a,A038754,hpar,if_true,show 2*m/2=m by omega]
  apply extract_residue _ _ _ (by decide) (17+23*(z:ℚ)+(Nat.centralBinom N:ℚ)*q)
  · exact loc.add_mem (loc.add_mem (ofNat_mem loc _) (loc.mul_mem (ofNat_mem loc _) (intCast_mem loc _)))
      (loc.mul_mem (natCast_mem loc _) hq)
  · change (A006134 (N-1):ℚ) = _
    have hpow : (3:ℚ)^(2*m)=(N:ℚ)^2 := by dsimp [N]; push_cast; rw [Nat.mul_comm,pow_mul]
    rw [hpow]
    linear_combination hs + 23*(N:ℚ)^2*hB

lemma odd_case (m : ℕ) (hm : 1 ≤ m) : a (2*m+1)%27=13 := by
  let N := 2*3^m
  have hp : 0<N := by dsimp [N]; positivity
  have hd : 3 ∣ N := dvd_mul_of_dvd_right (pow_dvd_pow 3 (show 1 ≤ m from hm)) _
  have hN : N-1+1 = N := by omega
  obtain ⟨q,hq,hs⟩ := normalized (N-1) (hN ▸ hd)
  have H : (((N-1:ℕ):ℚ)+1)=(N:ℚ) := by exact_mod_cast hN
  rw [hN,H] at hs
  obtain ⟨z,hz⟩ := (central_odd m hm).symm.dvd
  have hB : (Nat.centralBinom N:ℚ)-33=81*z := by exact_mod_cast hz
  have hpar : (2*m+1)%2 ≠ 0 := by omega
  simp only [a,A038754,if_neg hpar,show (2*m+1)/2=m by omega]
  apply extract_residue _ _ _ (by decide) (37+92*(z:ℚ)+4*(11+27*(z:ℚ))*q)
  · exact loc.add_mem (loc.add_mem (ofNat_mem loc _) (loc.mul_mem (ofNat_mem loc _) (intCast_mem loc _)))
      (loc.mul_mem (loc.mul_mem (ofNat_mem loc _) (loc.add_mem (ofNat_mem loc _)
        (loc.mul_mem (ofNat_mem loc _) (intCast_mem loc _)))) hq)
  · change (A006134 (N-1):ℚ) = _
    have hpow : (3:ℚ)^(2*m+1)=3*((3:ℚ)^m)^2 := by rw [pow_succ,Nat.mul_comm 2 m,pow_mul]; ring
    have he : (N:ℚ)=2*(3:ℚ)^m := by simp [N]
    rw [hpow]
    rw [he] at hs
    linear_combination hs + 4*((3:ℚ)^m)^2*(23+27*q)*hB

end OMAproof

theorem OMA.solution : type_of% @OMA.S_oeis_a320627.main := by
  intro n hn
  by_cases he : n%2=0
  · rw [if_pos he]
    simpa only [show 2*(n/2)=n by omega] using OMAproof.even_case (n/2) (by omega)
  · rw [if_neg he]
    simpa only [show 2*(n/2)+1=n by omega] using OMAproof.odd_case (n/2) (by omega)
