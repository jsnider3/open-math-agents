import OMAStatements.S_oeis_a379049
import Mathlib

-- Credit: @jsnider3

/-!
Every integer m >= 2 occurs in A379049. A pair of coprime squarefree positive integers (x, y) is
realized by the balanced-ternary index whose digit 1 marks the primes of x and digit T the primes
of y (swapping x and y if needed so that the leading digit is 1), so it suffices to write
m = x + y with x, y squarefree and coprime. For m >= 65536 this follows from a sieve count over
reduced residues x mod m, bounding those with p^2 dividing x or m - x by inclusion-exclusion
for small p and trivially for large p; for 2 <= m < 65536 a kernel-checked bitset certificate
gives x = 1 or a small prime x not dividing m with m - x squarefree.
-/

namespace OMAproof

open OMA.S_oeis_a379049


def Enc (k x y : ℕ) : Prop :=
  ∃ n : ℕ, ∀ f > n, g f k n = (x, y)

def PairEnc (k x y : ℕ) : Prop := Enc k x y ∨ Enc k y x

lemma enc_unit (k : ℕ) : Enc k 1 1 := by
  refine ⟨0, fun f hf => ?_⟩
  cases f <;> simp_all [g]

lemma enc_zero {k x y : ℕ} (h : Enc (k+1) x y) : Enc k x y := by
  obtain ⟨n, hn⟩ := h
  use 3*n
  intro f hf
  cases f with
  | zero => omega
  | succ f =>
    by_cases hz : n = 0
    · subst n
      simpa [g] using hn 1 (by decide)
    · simpa [g, hz, Nat.mul_comm] using hn f (by omega)

lemma enc_plus {k x y : ℕ} (h : Enc (k+1) x y) : Enc k (x * (Nat.nth Nat.Prime k)) y := by
  obtain ⟨n, hn⟩ := h
  use 3*n+1
  intro f hf
  cases f with
  | zero => omega
  | succ f =>
    have he := hn f (by omega)
    simp [g, show (3*n+1)%3 = 1 by omega, show (3*n+1)/3 = n by omega, he]

lemma enc_other {k x y : ℕ} (h : Enc (k+1) x y) : PairEnc k x (y * (Nat.nth Nat.Prime k)) := by
  obtain ⟨n, hn⟩ := h
  cases n with
  | zero =>
    have he := hn 1 (by decide)
    simp [g] at he
    obtain ⟨rfl,rfl⟩ := he
    exact Or.inr (enc_plus (enc_unit _))
  | succ n =>
    left
    use 3*n+2
    intro f hf
    cases f with
    | zero => omega
    | succ f =>
      have he := hn f (by omega)
      simp [g, show (3*n+2)%3 = 2 by omega, show (3*n+2+1)/3 = n+1 by omega, he]

lemma pair_lift {k x y : ℕ} (h : PairEnc (k+1) x y) :
    PairEnc k x y ∧ PairEnc k (x * (Nat.nth Nat.Prime k)) y ∧ PairEnc k x (y * (Nat.nth Nat.Prime k)) := by
  rcases h with h | h
  · exact ⟨Or.inl (enc_zero h), Or.inl (enc_plus h), enc_other h⟩
  · exact ⟨Or.inr (enc_zero h), (enc_other h).symm, Or.inr (enc_plus h)⟩

lemma encode_sets (len k : ℕ) (s t : Finset ℕ) (hd : Disjoint s t)
    (hb : ∀ p ∈ s ∪ t, ∃ j, k ≤ j ∧ j < k+len ∧ (Nat.nth Nat.Prime j) = p) :
    PairEnc k (∏ p ∈ s, p) (∏ p ∈ t, p) := by
  classical
  induction len generalizing k s t with
  | zero =>
    have he : s ∪ t = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp => by
      obtain ⟨j, hj, hj', -⟩ := hb p hp
      omega
    simp only [Finset.union_eq_empty] at he
    simp [he.1, he.2, PairEnc, enc_unit]
  | succ len ih =>
    have he := ih (k+1) (s.erase ((Nat.nth Nat.Prime k))) (t.erase ((Nat.nth Nat.Prime k)))
      (hd.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) (by
        intro p hp
        simp only [Finset.mem_union, Finset.mem_erase] at hp
        obtain ⟨j,hj,hj',rfl⟩ := hb p (Finset.mem_union.mpr (hp.imp And.right And.right))
        refine ⟨j, ?_, by omega, rfl⟩
        by_contra! hh
        have : j = k := by omega
        subst j
        simp at hp)
    obtain ⟨h0,h1,h2⟩ := pair_lift he
    by_cases hs : (Nat.nth Nat.Prime k) ∈ s
    · have ht := Finset.disjoint_left.mp hd hs
      simpa [Finset.erase_eq_of_notMem ht, Finset.prod_erase_mul _ _ hs] using h1
    · by_cases ht : (Nat.nth Nat.Prime k) ∈ t
      · simpa [Finset.erase_eq_of_notMem hs, Finset.prod_erase_mul _ _ ht] using h2
      · simpa [Finset.erase_eq_of_notMem hs, Finset.erase_eq_of_notMem ht] using h0

lemma split_mem {x y : ℕ} (hx : Squarefree x) (hy : Squarefree y) (hc : x.Coprime y) :
    ∃ n, a n = x+y := by
  have he := encode_sets (x+y+1) 0 x.primeFactors y.primeFactors
    (Finset.disjoint_left.mpr fun p hp hq =>
      (Nat.prime_of_mem_primeFactors hp).not_dvd_one
        (hc ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hq) :
          p ∣ 1)) (by
      intro p hp
      rcases Finset.mem_union.mp hp with hp | hp
      all_goals
        refine ⟨Nat.count Nat.Prime p, Nat.zero_le _, ?_, Nat.nth_count (Nat.prime_of_mem_primeFactors hp)⟩
        have hh := Nat.le_of_mem_primeFactors hp
        have hh' : Nat.count Nat.Prime p ≤ p := Nat.count_le Nat.Prime
        omega)
  rw [Nat.prod_primeFactors_of_squarefree hx, Nat.prod_primeFactors_of_squarefree hy] at he
  rcases he with ⟨n,hh⟩ | ⟨n,hh⟩ <;> exact ⟨n, by simp [a, hh _ (Nat.lt_succ_self _), Nat.add_comm]⟩

def sift (s : Finset ℕ) (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter fun x => ∀ p ∈ s, ¬ p ∣ x

def den (s : Finset ℕ) : ℚ := ∏ p ∈ s, (1 - 1 / (p : ℚ))

lemma den_bounds {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) :
    0 < den s ∧ den s ≤ 1 := by
  constructor
  · apply Finset.prod_pos
    intro p hp
    have h : (1:ℚ) < p := by exact_mod_cast (hs p hp).one_lt
    simpa using sub_pos.mpr ((div_lt_one (by positivity)).mpr h)
  · apply Finset.prod_le_one
    · intro p hp
      have h : (1:ℚ) < p := by exact_mod_cast (hs p hp).one_lt
      exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr h.le)
    · intro p hp
      exact sub_le_self _ (by positivity)

lemma sift_multiples (s : Finset ℕ) (n d : ℕ) (hd : 0 < d)
    (hcop : ∀ p ∈ s, Nat.Coprime p d) :
    ((sift s n).filter (d ∣ ·)).card = (sift s (n/d)).card := by
  classical
  symm
  apply Finset.card_nbij' (d * ·) (· / d)
  · intro x hx
    change x ∈ sift s (n/d) at hx
    change d*x ∈ (sift s n).filter (d ∣ ·)
    simp only [sift, Finset.mem_filter, Finset.mem_Icc] at *
    refine ⟨⟨⟨by nlinarith [hx.1.1], ?_⟩, ?_⟩, dvd_mul_right _ _⟩
    · simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hd).mp hx.1.2
    · intro p hp hpx
      exact hx.2 p hp ((hcop p hp).dvd_of_dvd_mul_left hpx)
  · intro x hx
    change x ∈ (sift s n).filter (d ∣ ·) at hx
    change x/d ∈ sift s (n/d)
    simp only [sift, Finset.mem_filter, Finset.mem_Icc] at *
    obtain ⟨v,rfl⟩ := hx.2
    simp only [Nat.mul_div_cancel_left _ hd] at *
    exact ⟨⟨by nlinarith [hx.1.1.1],
      (Nat.le_div_iff_mul_le hd).mpr (by simpa [Nat.mul_comm] using hx.1.1.2)⟩,
      fun p hp hpv => hx.1.2 p hp (dvd_mul_of_dvd_right hpv d)⟩
  · intro x _
    exact Nat.mul_div_cancel_left _ hd
  · intro x hx
    exact Nat.mul_div_cancel' (Finset.mem_filter.mp hx).2

lemma sift_error (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (n : ℕ) :
    |((sift s n).card : ℚ) - n * den s| ≤ 2^s.card - 1 := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty => simp [sift, den, Nat.card_Icc]
  | @insert p s hp ih =>
    have hP := hs p (Finset.mem_insert_self ..)
    have hS : ∀ q ∈ s, Nat.Prime q := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have hcop : ∀ q ∈ s, Nat.Coprime q p := fun q hq =>
      (hS q hq).coprime_iff_not_dvd.mpr fun hd =>
        hp (((Nat.dvd_prime hP).mp hd).resolve_left (hS q hq).ne_one ▸ hq)
    have he : sift (insert p s) n = (sift s n).filter (fun x => ¬ p ∣ x) := by
      ext x
      simp [sift, and_assoc, and_left_comm, and_comm]
    have hadd := Finset.card_filter_add_card_filter_not (s := sift s n) (p ∣ ·)
    rw [sift_multiples _ _ _ hP.pos hcop, ← he] at hadd
    have hcast : ((sift (insert p s) n).card : ℚ) =
        (sift s n).card - (sift s (n/p)).card := by exact_mod_cast (show
          ((sift (insert p s) n).card : ℤ) = (sift s n).card - (sift s (n/p)).card by omega)
    have hden : den (insert p s) = (1-1/(p:ℚ)) * den s := Finset.prod_insert hp
    have hfloor : ((n/p:ℕ):ℚ) ≤ n/(p:ℚ) := Nat.cast_div_le
    have hfloor' : (n:ℚ)/(p:ℚ) ≤ (n/p:ℕ)+1 := by
      apply (div_le_iff₀ (by exact_mod_cast hP.pos)).mpr
      exact_mod_cast (show n ≤ (n/p+1)*p by have := Nat.mod_lt n hP.pos; have := Nat.div_add_mod n p; nlinarith)
    obtain ⟨hD,hD'⟩ := den_bounds hS
    have herr : 0 ≤ ((n:ℚ)/p-(n/p:ℕ))*den s := mul_nonneg (sub_nonneg.mpr hfloor) hD.le
    have herr' : ((n:ℚ)/p-(n/p:ℕ))*den s ≤ 1 :=
      (mul_le_mul_of_nonneg_right (by linarith : (n:ℚ)/p-(n/p:ℕ) ≤ 1) hD.le).trans (by simpa using hD')
    have hA := abs_le.mp (ih hS n)
    have hB := abs_le.mp (ih hS (n/p))
    rw [hcast,hden,Finset.card_insert_of_notMem hp,pow_succ,abs_le]
    simp only [div_eq_mul_inv, one_mul] at *
    constructor <;> linarith only [hA.1,hA.2,hB.1,hB.2,herr,herr']

lemma tail_sq (P n : ℕ) (hP : 0 < P) :
    (∑ i ∈ Finset.Icc (P+1) n, 1 / (i:ℚ)^2) ≤ 1 / (P:ℚ) := by
  by_cases hn : n < P
  · simp [Finset.Icc_eq_empty_of_lt (by omega : n < P+1)]
  suffices h : (∑ i ∈ Finset.Icc (P+1) n, 1 / (i:ℚ)^2) ≤ 1 / (P:ℚ) - 1 / (n:ℚ) by
    linarith [show (0:ℚ) ≤ 1/(n:ℚ) by positivity]
  induction n, Nat.le_of_not_gt hn using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    push_cast
    have hn' : 0 < (n:ℚ) := by exact_mod_cast (show 0 < n by omega)
    have hterm : 1/((n:ℚ)+1)^2 ≤ 1/n - 1/(n+1) := by
      field_simp
      nlinarith
    linarith [ih (by omega)]

def primesTo (n : ℕ) := (Finset.Icc 1 n).filter Nat.Prime

lemma prime_sq_sum (n : ℕ) : (∑ p ∈ primesTo n, 1/(p:ℚ)^2) ≤ 46/100 := by
  have hf : (∑ p ∈ primesTo 256, 1/(p:ℚ)^2) ≤ 452/1000 := by decide +kernel
  have hsub : primesTo n ⊆ primesTo 256 ∪ Finset.Icc 257 n := by
    intro p hp
    simp only [primesTo, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc] at *
    by_cases h : p ≤ 256 <;> grind
  have hh := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun p : ℕ => 1/(p:ℚ)^2) (by intros; positivity)
  have hdis : Disjoint (primesTo 256) (Finset.Icc 257 n) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    simp [primesTo] at hp hq
    omega
  rw [Finset.sum_union hdis] at hh
  linarith [tail_sq 256 n (by decide)]

lemma mem_sift_factors {m x : ℕ} (hm : 0 < m) :
    x ∈ sift m.primeFactors m ↔ 1 ≤ x ∧ x ≤ m ∧ x.Coprime m := by
  simp only [sift, Finset.mem_filter, Finset.mem_Icc]
  rw [Nat.coprime_iff_gcd_eq_one]
  constructor
  · rintro ⟨⟨hx,hxm⟩,hc⟩
    refine ⟨hx,hxm, ?_⟩
    by_contra h
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd h
    obtain ⟨ha,hb⟩ := Nat.dvd_gcd_iff.mp hpd
    exact hc p (Nat.mem_primeFactors.mpr ⟨hp,hb,hm.ne'⟩) ha
  · rintro ⟨hx,hxm,hc⟩
    refine ⟨⟨hx,hxm⟩,fun p hp hpx => ?_⟩
    exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one
      (hc ▸ Nat.dvd_gcd hpx (Nat.dvd_of_mem_primeFactors hp) : p ∣ 1)

def bad (m : ℕ) := (sift m.primeFactors m).filter fun x => ¬ Squarefree x

lemma reflect_bad (m : ℕ) (hm : 2 ≤ m)
    (hn : ¬ ∃ x y : ℕ, Squarefree x ∧ Squarefree y ∧ x.Coprime y ∧ m = x+y) :
    (sift m.primeFactors m).card ≤ 2*(bad m).card := by
  classical
  let A := sift m.primeFactors m
  have hsub : A ⊆ bad m ∪ (bad m).image (m - ·) := by
    intro x hx
    obtain ⟨hxpos,hxm,hc⟩ := (mem_sift_factors (by omega)).mp hx
    by_cases hsq : Squarefree x
    · apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      have hlt : x < m := by
        by_contra! h
        have : x = m := by omega
        subst x
        simp at hc
        omega
      have hc' : x.Coprime (m-x) := (Nat.coprime_sub_self_right hxm).mpr hc
      have hsub' : (m-x).Coprime m := by
        have he := Nat.coprime_add_self_right.mpr hc'.symm
        rwa [show x+(m-x) = m by omega] at he
      refine ⟨m-x, Finset.mem_filter.mpr ⟨(mem_sift_factors (by omega)).mpr
        ⟨by omega, by omega, hsub'⟩, fun hy => hn ⟨x,m-x,hsq,hy,hc',by omega⟩⟩, by omega⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,hsq⟩)
  have h := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h' := Finset.card_image_le (f := (m - ·)) (s := bad m)
  change A.card ≤ _
  omega

def hasSq (m p : ℕ) := (sift m.primeFactors m).filter (p*p ∣ ·)

lemma hasSq_small {m p : ℕ} (hp : p.Prime) :
    ((hasSq m p).card : ℚ) ≤ (m * den m.primeFactors) * (1/(p:ℚ)^2) + 2^m.primeFactors.card := by
  have hs := fun q (hq : q ∈ m.primeFactors) => Nat.prime_of_mem_primeFactors hq
  have hd := (den_bounds hs).1
  by_cases hpm : p ∈ m.primeFactors
  · have h : hasSq m p = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hx,hx'⟩ := Finset.mem_filter.mp hx
      exact (Finset.mem_filter.mp hx).2 p hpm (dvd_trans (dvd_mul_right p p) hx')
    rw [h]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  have hcop : ∀ q ∈ m.primeFactors, q.Coprime (p*p) := by
    intro q hq
    have he : q ≠ p := by rintro rfl; contradiction
    exact Nat.Coprime.mul_right ((Nat.coprime_primes (hs q hq) hp).mpr he) ((Nat.coprime_primes (hs q hq) hp).mpr he)
  rw [hasSq,sift_multiples _ _ _ (Nat.mul_pos hp.pos hp.pos) hcop]
  have he := (abs_le.mp (sift_error _ hs (m/(p*p)))).2
  have hf := Nat.cast_div_le (α := ℚ) (m := m) (n := p*p)
  push_cast at hf
  have hh := mul_le_mul_of_nonneg_right hf hd.le
  simp only [sq, div_eq_mul_inv, one_mul] at *
  linarith

lemma hasSq_large (m p : ℕ) :
    ((hasSq m p).card : ℚ) ≤ m * (1/(p:ℚ)^2) := by
  have h : hasSq m p ⊆ (sift ∅ m).filter (p*p ∣ ·) := by
    intro x hx
    simp [hasSq,sift] at hx ⊢
    tauto
  have hc := Finset.card_le_card h
  by_cases hz : p = 0
  · subst p
    have he : hasSq m 0 = ∅ := by
      ext x
      simp [hasSq,sift]
      omega
    simp [he]
  rw [sift_multiples _ _ _ (by positivity) (by simp),sift] at hc
  simp [Nat.card_Icc] at hc
  have hf := Nat.cast_div_le (α := ℚ) (m := m) (n := p*p)
  push_cast at hf
  calc
    _ ≤ ((m/(p*p):ℕ):ℚ) := by exact_mod_cast hc
    _ ≤ _ := by simpa [sq, div_eq_mul_inv] using hf

lemma bad_bound (m P e : ℕ) (he : e = 0 ∨ e ∈ m.primeFactors) (hP : 0 < P) :
    ((bad m).card : ℚ) ≤ m * den m.primeFactors * (∑ p ∈ (primesTo P).erase e, 1/(p:ℚ)^2) +
      (((primesTo P).erase e).card:ℚ) * 2^m.primeFactors.card + m / (P:ℚ) := by
  classical
  let s := (primesTo P).erase e
  let t := Finset.Icc (P+1) m
  have hsub : bad m ⊆ s.biUnion (hasSq m) ∪ t.biUnion (hasSq m) := by
    intro x hx
    obtain ⟨hxs,hbad⟩ := Finset.mem_filter.mp hx
    have hh := Nat.squarefree_iff_prime_squarefree.not.mp hbad
    push Not at hh
    obtain ⟨p,hp,hd⟩ := hh
    have hxp := (Finset.mem_Icc.mp (Finset.mem_filter.mp hxs).1)
    have hpx := Nat.le_of_dvd hxp.1 ((dvd_mul_right p p).trans hd)
    have hmem : x ∈ hasSq m p := Finset.mem_filter.mpr ⟨hxs,hd⟩
    have hne : p ≠ e := by
      rintro rfl
      rcases he with he | he
      · exact hp.ne_zero he
      · exact (Finset.mem_filter.mp hxs).2 p he ((dvd_mul_right p p).trans hd)
    by_cases h : p ≤ P
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p,Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hp.pos,h⟩,hp⟩⟩,hmem⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p,Finset.mem_Icc.mpr
        ⟨by omega,by omega⟩,hmem⟩)
  have hcard := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (add_le_add Finset.card_biUnion_le Finset.card_biUnion_le))
  have hrat : ((bad m).card : ℚ) ≤ (∑ p ∈ s, ((hasSq m p).card : ℚ)) +
      ∑ p ∈ t, ((hasSq m p).card : ℚ) := by exact_mod_cast hcard
  have hsmall := Finset.sum_le_sum (s := s) (fun p hp =>
    hasSq_small (m := m) (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)).2)
  have hbig := Finset.sum_le_sum (s := t) (fun p _ => hasSq_large m p)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsmall
  rw [← Finset.mul_sum] at hbig
  have hbig' := mul_le_mul_of_nonneg_left (tail_sq P m hP) (Nat.cast_nonneg m : (0:ℚ) ≤ m)
  simp only [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv,one_mul] at *
  dsimp only [s,t] at *
  linarith

lemma large_split (m : ℕ) (hm : 2 ≤ m)
    (hsize : 4000 * (2:ℚ)^m.primeFactors.card < m * (den m.primeFactors)^2) :
    ∃ x y : ℕ, Squarefree x ∧ Squarefree y ∧ x.Coprime y ∧ m = x+y := by
  by_contra hn
  let D := den m.primeFactors
  let E := (2:ℚ)^m.primeFactors.card
  have hD := den_bounds (s := m.primeFactors) fun _ h => Nat.prime_of_mem_primeFactors h
  change 0 < D ∧ D ≤ 1 at hD
  have hD0 := hD.1
  let P : ℕ := ⌈64/D⌉₊
  have hlo : 64/D ≤ (P:ℚ) := Nat.le_ceil _
  have hhi : (P:ℚ) < 64/D+1 := Nat.ceil_lt_add_one (by positivity)
  have hP : 0 < P := by exact_mod_cast ((show (0:ℚ) < 64/D by positivity).trans_le hlo)
  have hpd : 64 ≤ (P:ℚ)*D := (div_le_iff₀ hD.1).mp hlo
  have hpd' : (P:ℚ)*D ≤ 65 := by
    have := mul_lt_mul_of_pos_right hhi hD.1
    rw [add_mul,div_mul_cancel₀ _ hD.1.ne'] at this
    linarith [hD.2]
  have htail : (m:ℚ)/P ≤ m*D/64 := by
    apply (div_le_iff₀ (by exact_mod_cast hP)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hpd (Nat.cast_nonneg m : (0:ℚ) ≤ m)]
  have hA := (abs_le.mp (sift_error m.primeFactors (fun _ h => Nat.prime_of_mem_primeFactors h) m)).1
  have hB := bad_bound m P 0 (Or.inl rfl) hP
  rw [Finset.erase_eq_of_notMem (by simp [primesTo] : 0 ∉ primesTo P)] at hB
  have hR : ((sift m.primeFactors m).card : ℚ) ≤ 2*(bad m).card := by exact_mod_cast reflect_bad m hm hn
  change -(E-1) ≤ _ - (m:ℚ)*D at hA
  have hc : (primesTo P).card ≤ P := by
    simpa [primesTo,Nat.card_Icc] using Finset.card_filter_le (Finset.Icc 1 P) Nat.Prime
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hB' : ((bad m).card:ℚ) ≤ m*D*(46/100) + P*E + m/(P:ℚ) := by
    refine hB.trans (add_le_add (add_le_add ?_ ?_) le_rfl)
    · exact mul_le_mul_of_nonneg_left (prime_sq_sum P) (by positivity)
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hE
  have hh : (m:ℚ)*D*(39/800) ≤ (2*P:ℚ)*E+E := by linarith
  have hh' := mul_le_mul_of_nonneg_right hh hD.1.le
  change 4000*E < m*D^2 at hsize
  nlinarith only [hh',hsize,mul_le_mul_of_nonneg_right hpd' hE,
    mul_le_mul_of_nonneg_right hD.2 hE,hE]

lemma prod_lower (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (lo : ℕ) (hlo : ∀ p ∈ s, lo ≤ p)
    (f : ℕ → ℚ) (B : ℚ) (hB : 0 < B)
    (hf : ∀ p, Nat.Prime p → 0 ≤ f p)
    (hbig : ∀ p, Nat.Prime p → 22 < p → B ≤ f p) :
    B^s.card * (∏ p ∈ (primesTo 22).filter (lo ≤ ·), min 1 (f p/B)) ≤ ∏ p ∈ s, f p := by
  classical
  let w := fun p => min 1 (f p/B)
  have hw : ∀ p, Nat.Prime p → 0 ≤ w p := fun p hp =>
    le_min (by norm_num) (div_nonneg (hf p hp) hB.le)
  have hsub : s.filter (· ≤ 22) ⊆ (primesTo 22).filter (lo ≤ ·) := by
    intro p hp
    obtain ⟨hps,h22⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(hs _ hps).pos,h22⟩,hs _ hps⟩,hlo _ hps⟩
  have hle := Finset.prod_le_prod_of_subset_of_le_one (f := w) hsub
    (fun p hp => hw p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2) (fun p _ _ => min_le_left ..)
  have he : (∏ p ∈ s.filter (· ≤ 22), w p) = ∏ p ∈ s, w p := by
    apply Finset.prod_subset (Finset.filter_subset _ _)
    intro p hp hskip
    have hh : 22 < p := by simpa [hp] using hskip
    exact min_eq_left ((le_div_iff₀ hB).mpr (by simpa using hbig p (hs _ hp) hh))
  rw [he] at hle
  calc
    _ ≤ B^s.card * ∏ p ∈ s, w p := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = ∏ p ∈ s, (B*w p) := by simp [Finset.prod_mul_distrib]
    _ ≤ _ := Finset.prod_le_prod (fun p hp => mul_nonneg hB.le (hw _ (hs _ hp))) fun p _ =>
      (mul_le_mul_of_nonneg_left (min_le_right 1 (f p/B)) hB.le).trans (by rw [mul_div_cancel₀ _ hB.ne'])

lemma size_many (m : ℕ) (hm : 2 ≤ m) (hk : 9 ≤ m.primeFactors.card) :
    4000 * (2:ℚ)^m.primeFactors.card < m * (den m.primeFactors)^2 := by
  let f := fun p : ℕ => (p:ℚ)*(1-1/(p:ℚ))^2
  let c := ∏ p ∈ primesTo 22, min 1 (f p/20)
  have hc : (4001:ℚ) ≤ 10^9*c := by decide +kernel
  have hs := fun p (hp : p ∈ m.primeFactors) => Nat.prime_of_mem_primeFactors hp
  have hh := prod_lower m.primeFactors hs 0 (by simp) f 20 (by norm_num) (fun p _ => by dsimp [f]; positivity)
    (fun p _ hp => by
      have hp' : (23:ℚ) ≤ p := by exact_mod_cast hp
      dsimp [f]
      field_simp
      nlinarith [sq_nonneg ((p:ℚ)-23)])
  simp only [Nat.zero_le] at hh
  have hpow := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 10) hk
  have hrad : (∏ p ∈ m.primeFactors, (p:ℚ)) ≤ m := by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd (by omega : 0 < m) m.prod_primeFactors_dvd
  have hrew : (∏ p ∈ m.primeFactors, f p) = (∏ p ∈ m.primeFactors, (p:ℚ))*(den m.primeFactors)^2 := by
    simp [f,den,Finset.prod_mul_distrib,Finset.prod_pow]
  rw [hrew] at hh
  have hc0 : 0 ≤ c := by linarith
  have h1 := mul_le_mul_of_nonneg_right hpow hc0
  have h2 := mul_lt_mul_of_pos_left (show (4000:ℚ) < 10^m.primeFactors.card*c by linarith)
    (show (0:ℚ) < 2^m.primeFactors.card by positivity)
  rw [← mul_assoc, ← mul_pow] at h2
  norm_num1 at h2
  exact (by linarith only [h2] : 4000 * (2:ℚ)^m.primeFactors.card <
    20^m.primeFactors.card*c).trans_le (hh.trans (mul_le_mul_of_nonneg_right hrad (sq_nonneg _)))

def denMin (lo k : ℕ) : ℚ :=
  (22/23:ℚ)^k * ∏ p ∈ (primesTo 22).filter (lo ≤ ·), min 1 ((1-1/(p:ℚ))/(22/23))

def valueMin (lo k : ℕ) : ℚ :=
  (23:ℚ)^k * ∏ p ∈ (primesTo 22).filter (lo ≤ ·), min 1 ((p:ℚ)/23)

def coeff (e : ℕ) : ℚ := 1 - 2* ∑ p ∈ (primesTo 96).erase e, 1/(p:ℚ)^2

def checkEstimate (lo e k : ℕ) : Bool :=
  let v := denMin lo k * coeff e - 2/96
  decide (0 < coeff e ∧ 0 < v ∧
    (1 + 2*((primesTo 96).erase e).card:ℚ)*2^k < max 65536 (valueMin lo k)*v)

lemma estimate_table (i : Fin 9) :
    checkEstimate 2 2 i ∧ checkEstimate 3 3 i ∧ checkEstimate 5 0 i := by
  exact (show ∀ j : Fin 9, checkEstimate 2 2 j ∧ checkEstimate 3 3 j ∧ checkEstimate 5 0 j by
    decide +kernel) i

lemma split_table {m lo e : ℕ} (hm : 65536 ≤ m) (hlo : ∀ p ∈ m.primeFactors, lo ≤ p)
    (he : e = 0 ∨ e ∈ m.primeFactors) (ht : checkEstimate lo e m.primeFactors.card) :
    ∃ x y : ℕ, Squarefree x ∧ Squarefree y ∧ x.Coprime y ∧ m = x+y := by
  by_contra hn
  let k := m.primeFactors.card
  have hs := fun p (hp : p ∈ m.primeFactors) => Nat.prime_of_mem_primeFactors hp
  have hf (p : ℕ) (hp : Nat.Prime p) : 0 ≤ (1:ℚ)-1/p := by
    have h : (2:ℚ) ≤ p := by exact_mod_cast hp.two_le
    rw [sub_nonneg, div_le_iff₀ (by positivity)]
    linarith
  have hD : denMin lo k ≤ den m.primeFactors :=
    prod_lower m.primeFactors hs lo hlo (fun p => (1:ℚ)-1/p) (22/23) (by norm_num) hf
      (fun p _ hp => by
        have h : (23:ℚ) ≤ p := by exact_mod_cast hp
        field_simp
        linarith)
  have hr : valueMin lo k ≤ ∏ p ∈ m.primeFactors, (p:ℚ) := prod_lower m.primeFactors hs lo hlo
    (fun p => (p:ℚ)) 23 (by norm_num) (fun _ _ => by positivity) (fun p _ hp => by exact_mod_cast hp)
  have hrad : (∏ p ∈ m.primeFactors, (p:ℚ)) ≤ m := by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd (by omega : 0 < m) m.prod_primeFactors_dvd
  have hM : max 65536 (valueMin lo k) ≤ (m:ℚ) := max_le (by exact_mod_cast hm) (hr.trans hrad)
  simp only [checkEstimate,decide_eq_true_eq] at ht
  obtain ⟨hc,hv,ht⟩ := ht
  have hl := ht.trans_le (mul_le_mul_of_nonneg_right hM hv.le)
  have hM' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hD hc.le)
    (Nat.cast_nonneg m : (0:ℚ) ≤ m)
  have hR : ((sift m.primeFactors m).card : ℚ) ≤ 2*(bad m).card := by
    exact_mod_cast reflect_bad m (by omega) hn
  have hA := (abs_le.mp (sift_error m.primeFactors hs m)).1
  have hB := bad_bound m 96 e he (by decide)
  dsimp only [k,coeff] at *
  linarith

lemma analytic_split {m : ℕ} (hm : 65536 ≤ m) :
    ∃ x y : ℕ, Squarefree x ∧ Squarefree y ∧ x.Coprime y ∧ m = x+y := by
  by_cases hk : 9 ≤ m.primeFactors.card
  · exact large_split m (by omega) (size_many m (by omega) hk)
  obtain ⟨ha,hb,hc⟩ := estimate_table ⟨m.primeFactors.card,by omega⟩
  by_cases h2 : 2 ∈ m.primeFactors
  · exact split_table hm (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le) (Or.inr h2) ha
  by_cases h3 : 3 ∈ m.primeFactors
  · exact split_table hm (fun p hp => by
      have := (Nat.prime_of_mem_primeFactors hp).two_le
      have : p ≠ 2 := fun hh => h2 (hh ▸ hp)
      omega) (Or.inr h3) hb
  exact split_table hm (fun p hp => by
    have h := Nat.prime_of_mem_primeFactors hp
    have : p ≠ 2 := fun hh => h2 (hh ▸ hp)
    have : p ≠ 3 := fun hh => h3 (hh ▸ hp)
    have : p ≠ 4 := fun hh => (by decide : ¬ Nat.Prime 4) (hh ▸ h)
    have := h.two_le
    omega) (Or.inl rfl) hc

def grid (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 =>
    let lo := grid d k
    lo ||| (lo <<< (d*2^k))

lemma grid_hit (d k j : ℕ) (hj : j < 2^k) : (grid d k).testBit (d*j) = true := by
  induction k generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [this, grid]
  | succ k ih =>
    simp only [grid,Nat.testBit_or,Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true,decide_eq_true_eq]
    by_cases h : j < 2^k
    · exact Or.inl (ih j h)
    · right
      refine ⟨Nat.mul_le_mul_left _ (by omega), ?_⟩
      rw [← Nat.mul_sub]
      apply ih
      rw [pow_succ] at hj
      omega

def lim : ℕ := 65536
def ones : ℕ := (1 <<< lim) - 1
def marks (d : ℕ) := grid d (Nat.log 2 (lim/d)+1)

lemma marks_hit {d n : ℕ} (hd : 0 < d) (h : d ∣ n) (hn : n < lim) :
    (marks d).testBit n = true := by
  obtain ⟨j,rfl⟩ := h
  apply grid_hit
  exact ((Nat.le_div_iff_mul_le hd).mpr (by simpa [Nat.mul_comm] using hn.le)).trans_lt
    (Nat.lt_pow_succ_log_self (by decide) _)

def joinBits (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | p::ps => f p ||| joinBits f ps

lemma joinBits_iff (f : ℕ → ℕ) (l : List ℕ) (i : ℕ) :
    (joinBits f l).testBit i = true ↔ ∃ p ∈ l, (f p).testBit i = true := by
  induction l with
  | nil => simp [joinBits]
  | cons p ps ih => simp [joinBits,ih]

def sievingPrimes := (List.range 257).filter fun p => decide p.Prime
def squareBits := ones ^^^ joinBits (fun p => marks (p*p)) sievingPrimes

lemma ones_hit {n : ℕ} (h : n < lim) : ones.testBit n = true := by
  simp [ones,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one,h]

lemma squareBits_ok {n : ℕ} (hn : n < lim) (h : squareBits.testBit n = true) :
    Squarefree n := by
  rw [squareBits,Nat.testBit_xor,ones_hit hn] at h
  have notHit (p : ℕ) (hp : p ∈ sievingPrimes) : ¬ p*p ∣ n := by
    intro hd
    have hP : p.Prime := by simpa [sievingPrimes] using (List.mem_filter.mp hp).2
    have hb := (joinBits_iff (fun q => marks (q*q)) sievingPrimes n).mpr
      ⟨p,hp,marks_hit (Nat.mul_pos hP.pos hP.pos) hd hn⟩
    simp [hb] at h
  have hpos : 0 < n := by
    by_contra! hz
    exact notHit 2 (by simp [sievingPrimes,Nat.prime_two]) (by simp [show n = 0 by omega])
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hd
  have hle := Nat.le_of_dvd hpos hd
  have hr : p < 257 := by
    change n < 65536 at hn
    by_contra! hh
    nlinarith
  exact notHit p (by simp [sievingPrimes,hr,hp]) hd

def candidates := [1,2,3,5,7,11,13,17,19,23,29,31,37,41,43]

def witnessBits (p : ℕ) : ℕ :=
  if p = 1 then squareBits <<< 1
  else (squareBits <<< p) &&& (ones ^^^ marks p)

lemma witness_ok {p m : ℕ} (hm : m < lim) (hp : p ∈ candidates)
    (hb : (witnessBits p).testBit m = true) :
    ∃ x y : ℕ, Squarefree x ∧ Squarefree y ∧ x.Coprime y ∧ m = x+y := by
  have hcases : ∀ q ∈ candidates, q = 1 ∨ Nat.Prime q := by decide +kernel
  rcases hcases p hp with rfl | hP
  · simp [witnessBits,Nat.testBit_shiftLeft] at hb
    exact ⟨1,m-1,squarefree_one,squareBits_ok (by omega) hb.2,by simp,by omega⟩
  · simp [witnessBits,hP.ne_one,Nat.testBit_shiftLeft,Nat.testBit_xor,ones_hit hm] at hb
    have hnd : ¬ p ∣ m := fun hd => by
      have hh := marks_hit hP.pos hd hm
      simp_all
    have hc := hP.coprime_iff_not_dvd.mpr hnd
    exact ⟨p,m-p,hP.squarefree,squareBits_ok (by omega) hb.1.2,
      (Nat.coprime_sub_self_right hb.1.1).mpr hc,by omega⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma certificate : (joinBits witnessBits candidates ||| 3) &&& ones = ones := by
  decide +kernel

lemma finite_split {m : ℕ} (hm : 2 ≤ m) (hlt : m < lim) :
    ∃ x y : ℕ, Squarefree x ∧ Squarefree y ∧ x.Coprime y ∧ m = x+y := by
  have hh := congrArg (fun b : ℕ => b.testBit m) certificate
  have h3 : Nat.testBit 3 m = false := by
    change Nat.testBit (2^2-1) m = false
    exact (Nat.testBit_two_pow_sub_one 2 m).trans (decide_eq_false (by omega))
  simp [Nat.testBit_and,Nat.testBit_or,h3,ones_hit hlt] at hh
  obtain ⟨p,hp,hb⟩ := (joinBits_iff _ _ _).mp hh
  exact witness_ok hlt hp hb

end OMAproof

theorem OMA.solution : type_of% @OMA.S_oeis_a379049.main := by
  intro m hm
  have h := if h : m < OMAproof.lim then OMAproof.finite_split hm h
    else OMAproof.analytic_split (m := m) (Nat.le_of_not_lt h)
  obtain ⟨x,y,hx,hy,hc,rfl⟩ := h
  exact OMAproof.split_mem hx hy hc
