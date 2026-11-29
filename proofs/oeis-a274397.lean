import OMAStatements.S_oeis_a274397
import Mathlib

-- Credit: @jsnider3

/-!
Hasler's conjecture lim a(k)/k = 2 for A274397 (positive m with 5 dividing sigma(m)) is false.
If a prime p with p = 4 mod 5 divides m exactly once, then 1 + p divides sigma(m), so 5 does.
By the Chinese remainder theorem, for finitely many such primes the integers avoiding this have
upper density at most the product of 1 - (p - 1)/p^2, and since the reciprocals of these primes
diverge (Dirichlet, from the pole of the residue-class L-series), the product tends to zero. Hence the
terms have density 1, and the proof exhibits arbitrarily large k with a(k)/k at most 8/5, so a(k)/k
does not tend to 2.
-/

namespace OMAproof
open Filter Finset ArithmeticFunction ArithmeticFunction.vonMangoldt
open OMA.S_oeis_a274397

abbrev AP (n : ℕ) : Prop := n.Prime ∧ (n : ZMod 5) = -1

lemma weight_nn (n : ℕ) : 0 ≤ (fun m : ℕ => if AP m then (1 : ℝ)/(m:ℝ) else 0) n := by dsimp only; split <;> positivity

lemma majorize {t : ℝ} (ht : 0<t) (ht1 : t≤1) (n : ℕ) :
    ‖t * ((residueClass (-1 : ZMod 5)) n / (n:ℝ)^(1+t))‖ ≤ (fun m : ℕ => if AP m then (1 : ℝ)/(m:ℝ) else 0) n + (fun m : ℕ => (if m.Prime then 0 else (residueClass (-1 : ZMod 5)) m) / (m : ℝ)) n := by
  have hv := residueClass_nonneg (-1 : ZMod 5) n
  change 0 ≤ (residueClass (-1 : ZMod 5)) n at hv
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  rcases n.eq_zero_or_pos with rfl|hn
  · simp [AP]
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have h1 : (1:ℝ)≤n := by exact_mod_cast hn
  rw [Real.rpow_add hn', Real.rpow_one]
  have hpow := Real.one_le_rpow h1 ht.le
  have hpos := Real.rpow_pos_of_pos hn' t
  by_cases hp : n.Prime
  · by_cases ha : (n:ZMod 5) = -1
    · have hv' : (residueClass (-1 : ZMod 5)) n=Real.log n := by simp [residueClass,Set.indicator,ha,vonMangoldt_apply_prime hp]
      simp only [hv',AP,hp,ha,and_self,if_true,zero_div,add_zero]
      rw [← mul_div_assoc,div_le_div_iff₀ (mul_pos hn' hpos) hn']
      have he : t * Real.log n ≤ (n:ℝ)^t := by
        rw [Real.rpow_def_of_pos hn']
        linarith [Real.add_one_le_exp (Real.log n*t)]
      nlinarith [mul_le_mul_of_nonneg_right he hn'.le]
    · have hv' : (residueClass (-1 : ZMod 5)) n=0 := by simp [residueClass,Set.indicator,ha]
      simp [AP,hp,ha]
  · simp only [AP,hp,false_and,if_false,zero_add]
    rw [← mul_div_assoc,div_le_div_iff₀ (mul_pos hn' hpos) hn']
    nlinarith [mul_nonneg (mul_nonneg hv hn'.le) (sub_nonneg.mpr (ht1.trans hpow))]

lemma divergence : ¬ Summable (fun m : ℕ => if AP m then (1 : ℝ)/(m:ℝ) else 0) := by
  intro h
  let t : ℕ → ℝ := fun k => 1/((k:ℝ)+1)
  have ht (k : ℕ) : 0<t k := by dsimp [t]; positivity
  have ht1 (k : ℕ) : t k ≤ 1 := by dsimp [t]; rw [div_le_one (by positivity)]; linarith
  have ht0 : Tendsto t atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hs := h.add (summable_residueClass_non_primes_div (-1 : ZMod 5))
  have hlim : Tendsto (fun k => ∑' n, t k*((residueClass (-1 : ZMod 5)) n / (n:ℝ)^(1+t k))) atTop (nhds 0) := by
    have pt (n : ℕ) : Tendsto (fun k => t k*((residueClass (-1 : ZMod 5)) n / (n:ℝ)^(1+t k))) atTop (nhds 0) := by
      rcases n.eq_zero_or_pos with rfl|hn
      · simp
      have hp : (0:ℝ)<n := by exact_mod_cast hn
      have hc : ContinuousAt (fun u : ℝ => u*((residueClass (-1 : ZMod 5)) n/(n:ℝ)^(1+u))) 0 := by fun_prop (disch := positivity)
      simpa [Function.comp_def] using hc.tendsto.comp ht0
    simpa using tendsto_tsum_of_dominated_convergence hs pt
      (Eventually.of_forall (fun k n => majorize (ht k) (ht1 k) n))
  obtain ⟨C,hC⟩ := LSeries_residueClass_lower_bound (a:=(-1:ZMod 5)) (isUnit_one.neg)
  have hl (k : ℕ) : ((5:ℕ).totient:ℝ)⁻¹ ≤
      (∑' n, t k*((residueClass (-1 : ZMod 5)) n/(n:ℝ)^(1+t k))) + C*t k := by
    have hc := hC (x:=1+t k) (show 1+t k ∈ Set.Ioc (1:ℝ) 2 by constructor <;> linarith [ht k, ht1 k])
    rw [show 1+t k-1=t k by ring] at hc
    rw [tsum_mul_left]
    exact (div_le_iff₀ (ht k)).mp (by linarith : ((5:ℕ).totient:ℝ)⁻¹ / t k ≤
      (∑' n, (residueClass (-1 : ZMod 5)) n/(n:ℝ)^(1+t k)) + C) |> fun e => by linarith only [e]
  have hz : ((5:ℕ).totient:ℝ)⁻¹ ≤ 0+ C*0 := le_of_tendsto_of_tendsto'
    tendsto_const_nhds (hlim.add (tendsto_const_nhds.mul ht0)) hl
  norm_num [show (5:ℕ).totient=4 by decide] at hz

lemma finitePrimes : ∃ S : Finset ℕ, (∀ p∈S, AP p) ∧ 4 < ∑ p ∈ S, (1/(p:ℝ)) := by
  have h : ∃ T : Finset ℕ, 4 < ∑ p ∈ T, (fun m : ℕ => if AP m then (1 : ℝ)/(m:ℝ) else 0) p := by
    by_contra! bad
    exact divergence (summable_of_sum_le weight_nn bad)
  obtain ⟨T,hT⟩ := h
  refine ⟨T.filter AP,fun p hp => (mem_filter.mp hp).2,?_⟩
  simpa [sum_filter] using hT

lemma term_of_exact {x p : ℕ} (hp : AP p) (hx : 0<x)
    (hd : p ∣ x) (hnd : ¬ p^2 ∣ x) : isTerm x := by
  obtain ⟨m,rfl⟩ := hd
  have hc : p.Coprime m := hp.1.coprime_iff_not_dvd.mpr (by
    rintro ⟨k,rfl⟩
    exact hnd ⟨k,by ring⟩)
  refine ⟨hx,?_⟩
  rw [isMultiplicative_sigma.map_mul_of_coprime hc]
  apply dvd_mul_of_dvd_left
  have hσ := sigma_one_apply_prime_pow (i:=1) hp.1
  simp [Finset.sum_range_succ] at hσ
  rw [hσ,← ZMod.natCast_eq_zero_iff]
  simp [hp.2]

lemma five_le {p : ℕ} (hp : AP p) : 5≤p := by
  by_contra! small
  interval_cases p <;> revert hp <;> decide

lemma invSqBound (S : Finset ℕ) (hs : ∀ p∈S, 5≤p) :
    ∑ p ∈ S, (1:ℝ)/(p:ℝ)^2 ≤ 1/4 := by
  let N := S.sup id
  have sub : S ⊆ Finset.Ico 5 (5+N) := by
    intro p hp
    exact Finset.mem_Ico.mpr ⟨hs p hp,by have h : p≤N := Finset.le_sup (f:=id) hp; omega⟩
  have H (k : ℕ) : ∑ p ∈ Finset.Ico 5 (5+k), (1:ℝ)/(p:ℝ)^2 ≤ 1/4-1/(4+k) := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [show 5+(k+1)=(5+k)+1 by omega,Finset.sum_Ico_succ_top (by omega)]
      push_cast
      have hstep : (1:ℝ)/((5:ℝ)+k)^2 ≤ 1/(4+k)-1/(5+k) := by
        field_simp
        nlinarith [sq_nonneg (k:ℝ)]
      rw [show (4:ℝ)+(k+1)=5+k by ring]
      linarith
  exact (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans <|
    (H N).trans (sub_le_self _ (by positivity))

lemma smallTotient {S : Finset ℕ} (hs : ∀ p∈S, AP p) (hbig : 4 < ∑ p ∈ S, (1/(p:ℝ))) :
    16 * (∏ p ∈ S, p).totient ≤ ∏ p ∈ S, p := by
  let P := ∏ p ∈ S, p
  have hf : P.primeFactors=S := Nat.primeFactors_prod (fun p hp => (hs p hp).1)
  have hφ : (P.totient:ℝ) = P * ∏ p ∈ S, (1-(p:ℝ)⁻¹) := by
    have he := Nat.totient_eq_mul_prod_factors P
    rw [hf] at he
    have e := congrArg (fun x : ℚ => (x : ℝ)) he
    push_cast at e
    exact e
  have hb : ∏ p ∈ S, (1-(p:ℝ)⁻¹) ≤ Real.exp (-(∑ p ∈ S, (p:ℝ)⁻¹)) := by
    rw [← Finset.sum_neg_distrib,Real.exp_sum]
    refine Finset.prod_le_prod (fun p hp => ?_) (fun p _ => ?_)
    · have hp' : (1:ℝ) ≤ p := by exact_mod_cast (hs p hp).1.one_lt.le
      exact sub_nonneg.mpr ((inv_le_one₀ (by positivity : 0<(p:ℝ))).mpr hp')
    · linarith [Real.add_one_le_exp (-(p:ℝ)⁻¹)]
  have he : 16 ≤ Real.exp 4 := by
    have h := Real.add_one_le_exp 1
    rw [show (4:ℝ)=((4:ℕ):ℝ)*1 by norm_num,Real.exp_nat_mul]
    calc
      (16:ℝ) = 2^4 := by norm_num
      _ ≤ _ := by gcongr; linarith
  simp only [one_div] at hbig
  have hb' : ∏ p ∈ S, (1-(p:ℝ)⁻¹) ≤ 1/16 := by
    rw [Real.exp_neg] at hb
    rw [one_div]
    exact hb.trans ((inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr
      (he.trans (Real.exp_le_exp.mpr hbig.le)))
  change 16*P.totient ≤ P
  have he' : 16*(P.totient:ℝ) ≤ P := by
    rw [hφ]
    nlinarith [mul_le_mul_of_nonneg_left hb' (Nat.cast_nonneg P : (0:ℝ)≤P)]
  exact_mod_cast he'

open Classical in
lemma countLower {S : Finset ℕ} (hs : ∀ p∈S, AP p) (hbig : 4 < ∑ p ∈ S, (1/(p:ℝ)))
    (u : ℕ) (hu : 0<u) :
    5*(u*(∏ p ∈ S, p)) ≤ 8*Nat.count isTerm (u*(∏ p ∈ S, p)+1) := by
  let P := ∏ p ∈ S, p
  let N := u*P
  let C := (Finset.Ico 1 (1+N)).filter P.Coprime
  let T := (Finset.range (N+1)).filter isTerm
  let M := fun p : ℕ => (Finset.range (N+1)).filter fun x => x≠0 ∧ p^2 ∣ x
  have pos : 0<P := Finset.prod_pos (fun p hp => (hs p hp).1.pos)
  have hf : P.primeFactors=S := Nat.primeFactors_prod (fun p hp => (hs p hp).1)
  have cov : Finset.Ico 1 (1+N) ⊆ T ∪ (C ∪ S.biUnion M) := by
    intro x hx
    obtain ⟨h1,h2⟩ := Finset.mem_Ico.mp hx
    have hxr : x ∈ Finset.range (N+1) := Finset.mem_range.mpr (by omega)
    by_cases ht : isTerm x
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxr,ht⟩)
    apply Finset.mem_union_right
    by_cases hc : P.Coprime x
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,hc⟩)
    apply Finset.mem_union_right
    obtain ⟨p,hp,hpP,hpx⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hm : p ∈ S := hf ▸ hp.mem_primeFactors hpP pos.ne'
    have hpd : p^2 ∣ x := by
      by_contra h
      exact ht (term_of_exact (hs _ hm) h1 hpx h)
    exact Finset.mem_biUnion.mpr ⟨p,hm,Finset.mem_filter.mpr ⟨hxr,by omega,hpd⟩⟩
  have hc := Finset.card_le_card cov
  rw [Nat.card_Ico] at hc
  have count : N ≤ T.card + C.card + ∑ p ∈ S, N/p^2 := by
    have hM : (S.biUnion M).card ≤ ∑ p ∈ S, N/p^2 := by
      exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun p _ => (Nat.card_multiples' N (p^2)).le)
    have := Finset.card_union_le T (C ∪ S.biUnion M)
    have := Finset.card_union_le C (S.biUnion M)
    omega
  have ht : 16*P.totient ≤ P := smallTotient hs hbig
  have hc' : C.card ≤ P.totient*(u+1) := by
    simpa [C,N,Nat.mul_div_cancel _ pos] using Nat.Ico_filter_coprime_le (a:=P) 1 N pos.ne'
  have h8 : 8*C.card ≤ N := by
    dsimp [N]
    nlinarith [Nat.mul_le_mul_right u ht, Nat.mul_le_mul_right P.totient hu,
      Nat.mul_le_mul_right 8 hc']
  have hsq : (∑ p ∈ S, N/p^2 : ℕ) ≤ (N:ℝ)/4 := by
    push_cast
    calc
      _ ≤ ∑ p ∈ S, (N:ℝ) * (1/(p:ℝ)^2) := by
        apply Finset.sum_le_sum
        intro p _
        have hp := Nat.cast_div_le (α := ℝ) (m := N) (n := p^2)
        rw [Nat.cast_pow] at hp
        simpa [div_eq_mul_inv] using hp
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        have hh := invSqBound S (fun p hp => five_le (hs p hp))
        nlinarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg N : (0:ℝ)≤N)]
  have hsq' : 4*(∑ p ∈ S, N/p^2) ≤ N := by exact_mod_cast (show (4:ℝ)*(∑ p ∈ S, N/p^2 : ℕ) ≤ N by linarith)
  change 5*N ≤ 8*Nat.count isTerm (N+1)
  rw [Nat.count_eq_card_filter_range]
  change 5*N ≤ 8*T.card
  omega

end OMAproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a274397.main) := by
  classical
  intro h
  obtain ⟨S,hs,hbig⟩ := OMAproof.finitePrimes
  let P := ∏ p ∈ S, p
  have hP : 0<P := Finset.prod_pos (fun p hp => (hs p hp).1.pos)
  obtain ⟨B,hB⟩ := Filter.eventually_atTop.mp
    (h.eventually (eventually_gt_nhds (show (7/4:ℝ)<2 by norm_num)))
  let u := 16*(B+1)
  let N := u*P
  let k := Nat.count OMA.S_oeis_a274397.isTerm (N+1)
  have hcount : 5*N ≤ 8*k := OMAproof.countLower hs hbig u (by dsimp [u]; omega)
  have huN : u ≤ N := Nat.le_mul_of_pos_right u hP
  have hk : B≤k ∧ 0<k := by dsimp [u] at huN; omega
  have hsmall : OMA.S_oeis_a274397.a k < N+1 := Nat.nth_lt_of_lt_count (by change k-1<k; omega)
  have hf : 7/4 < (OMA.S_oeis_a274397.a k : ℝ)/k := hB k hk.1
  have hk' : (0:ℝ)<k := by exact_mod_cast hk.2
  have hh := (lt_div_iff₀ hk').mp hf
  have ht : (7:ℝ)*k < 4*OMA.S_oeis_a274397.a k := by linarith
  have ht' : 7*k < 4*OMA.S_oeis_a274397.a k := by exact_mod_cast ht
  omega
