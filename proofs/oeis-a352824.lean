import OMAStatements.S_oeis_a352824
import Mathlib

-- Credit: @jsnider3

/-!
Refutation of the conjectured mean 1/4. Since the partition is weakly decreasing, `a n` is 0 or 1.
If position `i` is a fixed point then the `i`-th prime divides `n`, and removing it gives `m`; two
different fixed positions cannot come from the same `m`, so the `n` up to `N` with a fixed point at a
position `i` of at least 3 number at most `N / 5`. Positions 1 and 2 force all but at most one prime
factor to be 2 or 3, which happens for `o(N)` values. Hence the upper density is at most 1/5. (The
empirical mean decreases slowly: about 0.240 at `N = 10^5`, 0.226 at `10^6`, 0.221 at `3 * 10^6`.)
-/

namespace OMAproof
open OMA.S_oeis_a352824 Finset Filter

def positions (n : ℕ) := (range (part n).length).filter (fun i => (part n).getD i 0 = i + 1)

lemma raw {n i : ℕ} (h : i ∈ positions n) :
    ∃ hi : i < n.primeFactorsList.reverse.length,
      Nat.primeCounting (n.primeFactorsList.reverse[i]) = i+1 := by
  obtain ⟨h1,h2⟩ := mem_filter.mp h
  have hi : i < n.primeFactorsList.reverse.length := by
    simpa [part] using mem_range.mp h1
  refine ⟨hi, ?_⟩
  rw [List.getD_eq_getElem _ _ (mem_range.mp h1)] at h2
  simpa [part] using h2

lemma position_unique {n i j : ℕ} (hi : i ∈ positions n) (hj : j ∈ positions n) : i = j := by
  wlog hl : i ≤ j generalizing i j
  · exact (this hj hi (by omega)).symm
  obtain ⟨_,ei⟩ := raw hi
  obtain ⟨_,ej⟩ := raw hj
  have hs := (Nat.primeFactorsList_sorted n).pairwise.reverse
  have hh := List.pairwise_iff_getElem.mp hs
  by_contra! hn
  have he := Nat.monotone_primeCounting (hh i j (by assumption) (by assumption) (by omega))
  omega

structure Cut (n p : ℕ) where
  left : List ℕ
  right : List ℕ
  decomp : n.primeFactorsList.reverse = left ++ p :: right
  index : p.primeCounting = left.length + 1
  lower : ∀ q ∈ left, p ≤ q
  upper : ∀ q ∈ right, q ≤ p

lemma exists_cut {n i : ℕ} (h : i ∈ positions n) : ∃ p, Nonempty (Cut n p) := by
  obtain ⟨hi,he⟩ := raw h
  let l := n.primeFactorsList.reverse
  have hd : l = l.take i ++ l[i] :: l.drop (i+1) := by
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  have hs := (Nat.primeFactorsList_sorted n).pairwise.reverse
  change l.Pairwise (fun a b => b ≤ a) at hs
  rw [hd,List.pairwise_append,List.pairwise_cons] at hs
  refine ⟨l[i], ⟨⟨l.take i,l.drop (i+1),hd,?_,?_,?_⟩⟩⟩
  · rw [List.length_take, min_eq_left (show i ≤ l.length from hi.le)]
    exact he
  · intro q hq
    exact hs.2.2 q hq _ List.mem_cons_self
  · exact hs.2.1.1

lemma Cut.primes {n p} (c : Cut n p) : ∀ q ∈ c.left ++ p :: c.right, Nat.Prime q := by
  intro q h
  rw [← c.decomp,List.mem_reverse] at h
  exact Nat.prime_of_mem_primeFactorsList h

lemma Cut.fac {n p} (c : Cut n p) (hn : 0 < n) : n = p * (c.left ++ c.right).prod := by
  calc n = n.primeFactorsList.reverse.prod := by simp [Nat.prod_primeFactorsList hn.ne']
       _ = _ := by rw [c.decomp]; simp; ring

lemma Cut.remperm {n p} (c : Cut n p) :
    (c.left ++ c.right).Perm ((c.left ++ c.right).prod.primeFactorsList) := by
  apply Nat.primeFactorsList_unique rfl
  intro q hq
  exact c.primes q (by simpa using (show q ∈ c.left ∨ q = p ∨ q ∈ c.right from by
    simpa using (List.mem_append.mp hq).imp_right Or.inr))

lemma no_collision {n m p q} (c : Cut n p) (d : Cut m q)
    (h : (c.left ++ c.right).prod = (d.left ++ d.right).prod) : p = q := by
  wlog hle : p ≤ q generalizing n m p q
  · exact (this d c h.symm (by omega)).symm
  by_contra! hn
  have hp := c.remperm
  rw [h] at hp
  have hf := (hp.trans d.remperm.symm).filter (fun x => decide (q ≤ x))
  have hem : c.right.filter (fun x => decide (q ≤ x)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    simp; have := c.upper x hx; omega
  have hall : d.left.filter (fun x => decide (q ≤ x)) = d.left := by
    apply List.filter_eq_self.mpr
    simpa using d.lower
  have hl := hf.length_eq
  simp [List.filter_append, hem, hall] at hl
  have hlen := List.length_filter_le (fun x => decide (q ≤ x)) c.left
  have hprime := d.primes q (by simp)
  have hcnt : p.primeCounting < q.primeCounting := by
    have hle' : p+1 ≤ q := by omega
    have hu := Nat.monotone_primeCounting' hle'
    change Nat.primeCounting' (p+1) < Nat.count Nat.Prime (q+1)
    rw [Nat.count_succ]; simp [hprime, Nat.primeCounting'] at *
    omega
  have := c.index
  have := d.index
  omega

lemma smooth (s : List ℕ) (h : ∀ q ∈ s, q = 2 ∨ q = 3) :
    ∃ x y : ℕ, s.prod = 2^x * 3^y := by
  induction s with
  | nil => exact ⟨0,0,rfl⟩
  | cons q t ih =>
    obtain ⟨x,y,e⟩ := ih (by intro k hk; exact h k (by simp [hk]))
    rcases h q (by simp) with rfl | rfl
    · exact ⟨x+1,y,by simp [e,pow_succ]; ring⟩
    · exact ⟨x,y+1,by simp [e,pow_succ]; ring⟩

lemma small_cut {n p} (c : Cut n p) (hn : 0 < n) (hp : p < 5) :
    ∃ q x y : ℕ, Nat.Prime q ∧ n = q * (2^x * 3^y) := by
  have hr : ∀ q ∈ c.right, q = 2 ∨ q = 3 := by
    intro q hq
    have hh := c.primes q (by simp [hq])
    have hl := c.upper q hq
    have hq' := hh.two_le
    have h4 : q ≠ 4 := by rintro rfl; norm_num at hh
    omega
  obtain ⟨x,y,he⟩ := smooth _ hr
  have hprime := c.primes p (by simp)
  have hpp : p = 2 ∨ p = 3 := by
    have := hprime.two_le
    have h4 : p ≠ 4 := by rintro rfl; norm_num at hprime
    omega
  have hpi : Nat.primeCounting p ≤ 2 := Nat.monotone_primeCounting (show p ≤ 3 by omega) |>.trans (by decide)
  have hl := c.index
  have hn' := c.fac hn
  rw [List.prod_append,he] at hn'
  cases hd : c.left with
  | nil =>
    exact ⟨p,x,y,hprime,by simpa [hd] using hn'⟩
  | cons q l =>
    have hh : l = [] := by
      simp [hd] at hl
      apply List.length_eq_zero_iff.mp
      omega
    subst l
    have hq := c.primes q (by simp [hd])
    simp [hd] at hn'
    rcases hpp with rfl | rfl
    · exact ⟨q,x+1,y,hq,by rw [hn',pow_succ]; ring⟩
    · exact ⟨q,x,y+1,hq,by rw [hn',pow_succ]; ring⟩

def BigCut (n : ℕ) := ∃ p, 5 ≤ p ∧ Nonempty (Cut n p)

lemma big_card (N : ℕ) : open Classical in
    ((Icc 1 N).filter BigCut).card ≤ N/5+1 := by
  classical
  let s := (Icc 1 N).filter BigCut
  have hw (n : ℕ) (hn : n ∈ s) : ∃ m, m ≤ N/5 ∧ ∃ p, Nonempty (Cut n p) ∧ n = p*m := by
    obtain ⟨hi,p,hp,⟨c⟩⟩ := mem_filter.mp hn
    obtain ⟨h1,h2⟩ := mem_Icc.mp hi
    have e := c.fac h1
    refine ⟨_, Nat.le_div_iff_mul_le (by decide) |>.mpr ?_, p, ⟨c⟩, e⟩
    calc (c.left ++ c.right).prod * 5 ≤ p * (c.left ++ c.right).prod := by
           rw [mul_comm]; gcongr
         _ ≤ N := e ▸ h2
  let f (n : ℕ) := if h : n ∈ s then (hw n h).choose else 0
  have spec (n : ℕ) (hn : n ∈ s) := (hw n hn).choose_spec
  have hspec (n : ℕ) (hn : n ∈ s) : f n ≤ N/5 ∧ ∃ p, Nonempty (Cut n p) ∧ n = p*f n := by
    simpa [f,hn] using spec n hn
  have hc : s.card ≤ (range (N/5+1)).card := by
    apply card_le_card_of_injOn f
    · intro n hn
      exact mem_range.mpr (by have := (hspec n hn).1; omega)
    · intro n hn m hm he
      obtain ⟨p,⟨c⟩,ec⟩ := (hspec n hn).2
      obtain ⟨q,⟨d⟩,ed⟩ := (hspec m hm).2
      have pos {k} (hk : k ∈ s) : 0 < k := (mem_Icc.mp (mem_filter.mp hk).1).1
      have eqc := Nat.eq_of_mul_eq_mul_left (c.primes p (by simp)).pos ((c.fac (pos hn)).symm.trans ec)
      have eqd := Nat.eq_of_mul_eq_mul_left (d.primes q (by simp)).pos ((d.fac (pos hm)).symm.trans ed)
      have hq := no_collision c d (eqc.trans (he.trans eqd.symm))
      exact ec.trans ((congrArg₂ (· * ·) hq he).trans ed.symm)
  simpa using hc

def multiples (d N : ℕ) := (range (N/d+1)).image (fun k => d*k)

lemma in_multiples {d n N : ℕ} (h : d ∣ n) (hn : n ≤ N) (hd : 0 < d) : n ∈ multiples d N := by
  obtain ⟨k,rfl⟩ := h
  exact mem_image.mpr ⟨k,mem_range.mpr (by
    have := (Nat.le_div_iff_mul_le hd).mpr (mul_comm d k ▸ hn)
    omega),rfl⟩

set_option maxRecDepth 4096 in
lemma estimate (N : ℕ) : (∑ n ∈ Icc 1 N, a n) ≤ N/5 + N/64 + N/729 + 3 + 36*N.primeCounting := by
  classical
  let B := (Icc 1 N).filter BigCut
  let P := ((range 6 ×ˢ range 6) ×ˢ (Nat.primesLE N)).image (fun t => t.2*(2^t.1.1*3^t.1.2))
  let s := (Icc 1 N).filter (fun n => (positions n).Nonempty)
  have hsub : s ⊆ B ∪ multiples 64 N ∪ multiples 729 N ∪ P := by
    intro n hn
    simp only [mem_union]
    change n ∈ (Icc 1 N).filter (fun k => (positions k).Nonempty) at hn
    have hnI : n ∈ Icc 1 N := (mem_filter.mp hn).1
    have hh : (positions n).Nonempty := (mem_filter.mp hn).2
    have hi := hh.choose_spec
    obtain ⟨h1,h2⟩ := mem_Icc.mp hnI
    obtain ⟨p,⟨c⟩⟩ := exists_cut hi
    by_cases h : 5 ≤ p
    · exact Or.inl (Or.inl (Or.inl (mem_filter.mpr ⟨hnI,p,h,⟨c⟩⟩)))
    obtain ⟨q,x,y,hq,e⟩ := small_cut c h1 (by omega)
    by_cases hx : 6 ≤ x
    · apply Or.inl ∘ Or.inl ∘ Or.inr
      apply in_multiples _ h2 (by decide)
      rw [e]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow 2 hx) _) _
    by_cases hy : 6 ≤ y
    · apply Or.inl ∘ Or.inr
      apply in_multiples _ h2 (by decide)
      rw [e]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (pow_dvd_pow 3 hy) _) _
    apply Or.inr
    apply mem_image.mpr
    exact ⟨((x,y),q), mem_product.mpr ⟨mem_product.mpr ⟨mem_range.mpr (show x < 6 by omega),
      mem_range.mpr (show y < 6 by omega)⟩, Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd h1 ⟨_,e⟩).trans h2,hq⟩⟩, e.symm⟩
  have ha (n : ℕ) : a n = if (positions n).Nonempty then 1 else 0 := by
    change (positions n).card = _
    have hh : (positions n).card ≤ 1 := card_le_one.mpr (fun _ hi _ hj => position_unique hi hj)
    split_ifs with h
    · have := card_pos.mpr h; omega
    · simp [not_nonempty_iff_eq_empty.mp h]
  have hs : (∑ n ∈ Icc 1 N, a n) = s.card := by simp [ha,s]
  have hb := big_card N
  change B.card ≤ _ at hb
  have hm (d : ℕ) : (multiples d N).card ≤ N/d+1 := by
    simpa [multiples] using (card_image_le (s := range (N/d+1)) (f := fun k => d*k))
  have hp : P.card ≤ 36*N.primeCounting := by
    simpa [P,Nat.primesLE_card_eq_primeCounting] using
      (card_image_le (s := (range 6 ×ˢ range 6) ×ˢ Nat.primesLE N) (f := fun t => t.2*(2^t.1.1*3^t.1.2)))
  have hu := card_le_card hsub
  have u1 := card_union_le B (multiples 64 N)
  have u2 := card_union_le (B ∪ multiples 64 N) (multiples 729 N)
  have u3 := card_union_le (B ∪ multiples 64 N ∪ multiples 729 N) P
  have := hm 64
  have := hm 729
  omega

end OMAproof

open Filter OMA.S_oeis_a352824 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a352824.main) := by
  intro ht
  have hlarge := ht.eventually (lt_mem_nhds (show (24:ℝ)/100 < 1/4 by norm_num))
  have hc := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Chebyshev.eventually_primeCounting_le (ε := 1) (by norm_num))
  have hlog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (10000000 : ℝ)
  obtain ⟨N,hN,hc,hl,hs⟩ := (hlarge.and (hc.and (hlog.and (eventually_ge_atTop (1000:ℕ))))).exists
  change (24:ℝ)/100 < (∑ n ∈ Finset.Icc 1 N, (a n : ℝ)) / N at hN
  change (Nat.primeCounting ⌊(N:ℝ)⌋₊ : ℝ) ≤ _ at hc
  rw [Nat.floor_natCast] at hc
  change 10000000 ≤ Real.log (N:ℝ) at hl
  have hn : (1000:ℝ) ≤ N := by exact_mod_cast hs
  have hp := (le_div_iff₀ (show 0 < Real.log (N:ℝ) by linarith)).mp hc
  have h4 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
  have hpi : (N.primeCounting : ℝ) * 10000000 ≤ 4*N := by
    calc _ ≤ (N.primeCounting : ℝ) * Real.log N := by gcongr
         _ ≤ _ := hp.trans (by gcongr; linarith)
  have hh := OMAproof.estimate N
  have h5 := Nat.div_mul_le_self N 5
  have h64 := Nat.div_mul_le_self N 64
  have h729 := Nat.div_mul_le_self N 729
  rw [lt_div_iff₀ (by linarith : (0:ℝ) < N)] at hN
  rw [← Nat.cast_sum] at hN
  have bound : ((∑ n ∈ Finset.Icc 1 N, a n : ℕ) : ℝ) ≤
      (↑(N/5) : ℝ) + ↑(N/64) + ↑(N/729) + 3 + 36 * N.primeCounting := by exact_mod_cast hh
  have b5 : (↑(N/5) : ℝ)*5 ≤ N := by exact_mod_cast h5
  have b64 : (↑(N/64) : ℝ)*64 ≤ N := by exact_mod_cast h64
  have b729 : (↑(N/729) : ℝ)*729 ≤ N := by exact_mod_cast h729
  linarith
