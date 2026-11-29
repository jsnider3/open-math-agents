import OMAStatements.S_oeis_a135908
import Mathlib

-- Credit: @jsnider3

/-!
A135908: the maximum size of a set of pairwise commuting noncentral permutations of `Fin n`.

For `n >= 3` the answer is `b n - 1`, where `b n` is the maximal product of a partition of `n`.
Upper bound: the set together with `1` lies in the abelian group it generates, and an element
of an abelian permutation group is determined by the images of one chosen point per orbit, so
the group has order at most the product of the orbit sizes. Lower bound: products of
commuting cycles on disjoint blocks of sizes `3` (and one block of size `2` or `4`). For
`n <= 2` every permutation is central, so the value is `0`.
-/

namespace OMAa135908

open OMA.S_oeis_a135908 Equiv

/-- The maximal product of a partition of `n` (with `b 0 = b 1 = 1`). -/
def b : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | n + 5 => 3 * b (n + 2)

lemma b_add5 (n : ℕ) : b (n + 5) = 3 * b (n + 2) := rfl

lemma le_b : ∀ n, n ≤ b n
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide
  | 4 => by decide
  | n + 5 => by
    have := le_b (n + 2)
    rw [b_add5]; omega

lemma b_pos : ∀ n, 0 < b n
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide
  | 4 => by decide
  | n + 5 => by
    have := b_pos (n + 2)
    rw [b_add5]; omega

lemma b_mul_small (m : ℕ) (hm : m ≤ 4) : ∀ k, b m * b k ≤ b (m + k)
  | 0 => by interval_cases m <;> decide
  | 1 => by interval_cases m <;> decide
  | 2 => by interval_cases m <;> decide
  | 3 => by interval_cases m <;> decide
  | 4 => by interval_cases m <;> decide
  | k + 5 => by
    have := b_mul_small m hm (k + 2)
    rw [show m + (k + 5) = (m + k) + 5 by omega, b_add5, b_add5,
      show m + k + 2 = m + (k + 2) by omega]
    nlinarith

lemma b_mul : ∀ m k, b m * b k ≤ b (m + k)
  | 0, k => b_mul_small 0 (by omega) k
  | 1, k => b_mul_small 1 (by omega) k
  | 2, k => b_mul_small 2 (by omega) k
  | 3, k => b_mul_small 3 (by omega) k
  | 4, k => b_mul_small 4 (by omega) k
  | m + 5, k => by
    have := b_mul (m + 2) k
    rw [show m + 5 + k = (m + k) + 5 by omega, b_add5, b_add5,
      show m + k + 2 = m + 2 + k by omega]
    nlinarith

lemma prod_le_b {ι : Type*} (s : Finset ι) (c : ι → ℕ) :
    ∏ i ∈ s, c i ≤ b (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [b]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (Nat.mul_le_mul (le_b _) ih).trans (b_mul _ _)

/-- A commutative group of permutations of `Fin n` has order at most `b n`: choosing a
point in each orbit, an element is determined by the images of these points. -/
lemma card_le_b {n : ℕ} (A : Subgroup (Perm (Fin n)))
    (hA : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x) : Nat.card A ≤ b n := by
  classical
  let Ω := MulAction.orbitRel.Quotient A (Fin n)
  haveI : Fintype Ω := Fintype.ofFinite _
  let φ : A → ((ω : Ω) → MulAction.orbit A ω.out) :=
    fun a ω => ⟨a • ω.out, MulAction.mem_orbit _ a⟩
  have hφ : Function.Injective φ := by
    intro a c hac
    have hout : ∀ ω : Ω, a • ω.out = c • ω.out := fun ω =>
      congrArg Subtype.val (congrFun hac ω)
    apply Subtype.ext
    apply Equiv.ext
    intro x
    obtain ⟨g, hg⟩ : (Quotient.mk'' x : Ω).out ∈ MulAction.orbit A x :=
      (MulAction.orbitRel_apply).1 (Quotient.mk_out' x)
    have hx : x = g⁻¹ • (Quotient.mk'' x : Ω).out := by rw [← hg, inv_smul_smul]
    have hca : ∀ d : A, d * g⁻¹ = g⁻¹ * d := fun d =>
      Subtype.ext (hA d d.2 (g⁻¹ : A) (g⁻¹ : A).2)
    show a • x = c • x
    rw [hx, smul_smul, smul_smul, hca, hca, mul_smul, mul_smul, hout]
  have h1 := Nat.card_le_card_of_injective φ hφ
  rw [Nat.card_pi] at h1
  have h2 : n = ∑ ω : Ω, Nat.card (MulAction.orbit A ω.out) := by
    have := Nat.card_congr (MulAction.selfEquivSigmaOrbits A (Fin n))
    rwa [Nat.card_sigma, Nat.card_eq_fintype_card, Fintype.card_fin] at this
  calc Nat.card A ≤ ∏ ω : Ω, Nat.card (MulAction.orbit A ω.out) := h1
    _ ≤ b (∑ ω : Ω, Nat.card (MulAction.orbit A ω.out)) := prod_le_b _ _
    _ = b n := by rw [← h2]

lemma closure_comm {G : Type*} [Group G] {k : Set G}
    (hk : ∀ x ∈ k, ∀ y ∈ k, x * y = y * x) :
    ∀ x ∈ Subgroup.closure k, ∀ y ∈ Subgroup.closure k, x * y = y * x := by
  intro x hx y hy
  letI := Subgroup.closureCommGroupOfComm hk
  exact congrArg Subtype.val (mul_comm (⟨x, hx⟩ : Subgroup.closure k) ⟨y, hy⟩)

/-- For `n ≥ 3` every nontrivial permutation of `Fin n` is noncentral. -/
lemma noncentral {n : ℕ} (hn : 3 ≤ n) (g : Perm (Fin n)) (hg : g ≠ 1) :
    ∃ h : Perm (Fin n), g * h ≠ h * g := by
  obtain ⟨i, hi⟩ : ∃ i, g i ≠ i := by
    by_contra hc
    push_neg at hc
    exact hg (Equiv.ext hc)
  obtain ⟨k, hki, hkg⟩ : ∃ k : Fin n, k ≠ i ∧ k ≠ g i := by
    by_contra hc
    push_neg at hc
    have hsub : (Finset.univ : Finset (Fin n)) ⊆ {i, g i} := fun k _ => by
      by_cases h : k = i
      · simp [h]
      · simp [hc k h]
    have := (Finset.card_le_card hsub).trans (Finset.card_le_two)
    simp only [Finset.card_univ, Fintype.card_fin] at this
    omega
  refine ⟨swap i k, fun h => ?_⟩
  have h' := congrArg (fun f : Perm (Fin n) => f i) h
  simp only [Perm.mul_apply, swap_apply_left] at h'
  rw [swap_apply_of_ne_of_ne hi hkg.symm] at h'
  exact hki (g.injective h')

/-- Combine permutation families on two blocks. -/
def comb {m k : ℕ} (A : Finset (Perm (Fin m))) (B : Finset (Perm (Fin k))) :
    Finset (Perm (Fin (m + k))) :=
  (A ×ˢ B).image fun p => finSumFinEquiv.permCongr (Perm.sumCongr p.1 p.2)

lemma comb_mul {m k : ℕ} (p p' : Perm (Fin m)) (q q' : Perm (Fin k)) :
    finSumFinEquiv.permCongr (Perm.sumCongr p q) * finSumFinEquiv.permCongr (Perm.sumCongr p' q') =
      finSumFinEquiv.permCongr (Perm.sumCongr (p * p') (q * q')) := by
  ext x
  simp [Perm.mul_apply, Equiv.permCongr_apply]

def Good {n : ℕ} (S : Finset (Perm (Fin n))) : Prop :=
  1 ∈ S ∧ ∀ g ∈ S, ∀ h ∈ S, g * h = h * g

lemma comb_good {m k : ℕ} {A : Finset (Perm (Fin m))} {B : Finset (Perm (Fin k))}
    (hA : Good A) (hB : Good B) : Good (comb A B) ∧ (comb A B).card = A.card * B.card := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine Finset.mem_image.2 ⟨(1, 1), Finset.mem_product.2 ⟨hA.1, hB.1⟩, ?_⟩
    ext x
    simp [Equiv.permCongr_apply]
  · intro g hg h hh
    obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.1 hg
    obtain ⟨⟨p', q'⟩, hpq', rfl⟩ := Finset.mem_image.1 hh
    rw [Finset.mem_product] at hpq hpq'
    rw [comb_mul, comb_mul, hA.2 p hpq.1 p' hpq'.1, hB.2 q hpq.2 q' hpq'.2]
  · rw [comb, Finset.card_image_of_injective, Finset.card_product]
    intro x y hxy
    have := (Equiv.permCongr finSumFinEquiv).injective hxy
    exact Perm.sumCongrHom_injective this

def S2 : Finset (Perm (Fin 2)) := {1, swap 0 1}

def S3 : Finset (Perm (Fin 3)) :=
  {1, swap 0 1 * swap 1 2, (swap 0 1 * swap 1 2) * (swap 0 1 * swap 1 2)}

lemma S2_good : Good S2 ∧ S2.card = 2 := by
  unfold Good S2; decide

lemma S3_good : Good S3 ∧ S3.card = 3 := by
  unfold Good S3; decide

lemma exists_good : ∀ n, 2 ≤ n → ∃ S : Finset (Perm (Fin n)), Good S ∧ S.card = b n
  | 0, h => absurd h (by omega)
  | 1, h => absurd h (by omega)
  | 2, _ => ⟨S2, S2_good⟩
  | 3, _ => ⟨S3, S3_good⟩
  | 4, _ => by
    obtain ⟨hg, hc⟩ := comb_good S2_good.1 S2_good.1
    exact ⟨comb S2 S2, hg, by rw [hc, S2_good.2]; rfl⟩
  | n + 5, _ => by
    obtain ⟨S, hS, hSc⟩ := exists_good (n + 2) (by omega)
    obtain ⟨hg, hc⟩ := comb_good hS S3_good.1
    show ∃ S : Finset (Perm (Fin (n + 2 + 3))), Good S ∧ S.card = b (n + 5)
    exact ⟨comb (m := n + 2) (k := 3) S S3, hg, by rw [hc, hSc, S3_good.2, b_add5, mul_comm]⟩

lemma a_eq (n : ℕ) (hn : 3 ≤ n) : a n = b n - 1 := by
  classical
  unfold a
  apply le_antisymm
  · apply Finset.sup_le
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    obtain ⟨hnc, hc⟩ := hs
    have h1 : (1 : Perm (Fin n)) ∉ s := fun h => by
      obtain ⟨h', hh⟩ := hnc 1 h
      simp at hh
    let A := Subgroup.closure (s : Set (Perm (Fin n)))
    have hA := card_le_b A (closure_comm (by simpa using hc))
    have hsub : ∀ x ∈ insert 1 s, x ∈ A := by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact A.one_mem
      · exact Subgroup.subset_closure hx
    have hle := Nat.card_le_card_of_injective
      (fun x : (insert 1 s : Finset (Perm (Fin n))) => (⟨x.1, hsub x.1 x.2⟩ : A))
      (fun x y h => Subtype.ext (by have := congrArg Subtype.val h; exact this))
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_insert_of_notMem h1] at hle
    omega
  · obtain ⟨S, ⟨h1, hc⟩, hcard⟩ := exists_good n (by omega)
    have hmem : S.erase 1 ∈ (Finset.univ : Finset (Finset (Perm (Fin n)))).filter (fun s =>
        (∀ g ∈ s, ∃ h : Perm (Fin n), g * h ≠ h * g) ∧ ∀ g ∈ s, ∀ h ∈ s, g * h = h * g) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun g hg => noncentral hn g (Finset.ne_of_mem_erase hg),
        fun g hg h hh => hc g (Finset.mem_of_mem_erase hg) h (Finset.mem_of_mem_erase hh)⟩
    have := Finset.le_sup (f := Finset.card) hmem
    rwa [Finset.card_erase_of_mem h1, hcard] at this

lemma a_small (n : ℕ) (hn : n ≤ 2) : a n = 0 := by
  classical
  have hcomm : ∀ g h : Perm (Fin n), g * h = h * g := by
    interval_cases n <;> decide
  unfold a
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro s hs
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
  rcases s.eq_empty_or_nonempty with rfl | ⟨g, hg⟩
  · simp
  · obtain ⟨h, hh⟩ := hs.1 g hg
    exact absurd (hcomm g h) hh

lemma aval (n : ℕ) : (a n : ℤ) = if n ≤ 2 then 0 else (b n : ℤ) - 1 := by
  split_ifs with h
  · rw [a_small n h]; rfl
  · rw [a_eq n (by omega)]
    have := b_pos n
    omega

end OMAa135908

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a135908.main := by
  have hrec : ∀ n : ℕ, 7 < n → (OMA.S_oeis_a135908.a n : ℤ) =
      OMA.S_oeis_a135908.a (n - 1) + 3 * OMA.S_oeis_a135908.a (n - 3) -
        3 * OMA.S_oeis_a135908.a (n - 4) := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
    rw [show m + 8 - 1 = m + 7 by omega, show m + 8 - 3 = m + 5 by omega,
      show m + 8 - 4 = m + 4 by omega]
    simp only [OMAa135908.aval, show ¬ (m + 8 ≤ 2) by omega, show ¬ (m + 7 ≤ 2) by omega,
      show ¬ (m + 5 ≤ 2) by omega, show ¬ (m + 4 ≤ 2) by omega, if_false]
    have e1 : OMAa135908.b (m + 8) = 3 * OMAa135908.b (m + 5) := OMAa135908.b_add5 (m + 3)
    have e2 : OMAa135908.b (m + 7) = 3 * OMAa135908.b (m + 4) := OMAa135908.b_add5 (m + 2)
    rw [e1, e2]
    push_cast
    ring
  refine ⟨hrec, ?_⟩
  ext n
  have hL : (mk fun n => (OMA.S_oeis_a135908.a n : ℤ)) * ((X - 1) * (3 * X ^ 3 - 1)) =
      C 3 * ((mk fun n => (OMA.S_oeis_a135908.a n : ℤ)) * X ^ 4) -
        C 3 * ((mk fun n => (OMA.S_oeis_a135908.a n : ℤ)) * X ^ 3) -
        (mk fun n => (OMA.S_oeis_a135908.a n : ℤ)) * X ^ 1 +
        (mk fun n => (OMA.S_oeis_a135908.a n : ℤ)) := by
    simp only [map_ofNat]; ring
  have hR : (-X ^ 3 * (3 * X ^ 3 - 2 * X ^ 2 - X - 2) : ℤ⟦X⟧) =
      C (-3) * X ^ 6 + C 2 * X ^ 5 + C 1 * X ^ 4 + C 2 * X ^ 3 := by
    simp only [map_neg, map_ofNat, map_one]; ring
  rw [hL, hR]
  simp only [map_add, map_sub, coeff_C_mul_X_pow]
  simp only [coeff_C_mul, coeff_mul_X_pow', coeff_mk]
  rcases (show n ≤ 7 ∨ 7 < n by omega) with h | h
  · interval_cases n <;> (simp only [OMAa135908.aval]; decide)
  · rw [if_pos (by omega : 4 ≤ n), if_pos (by omega : 3 ≤ n), if_pos (by omega : 1 ≤ n),
      if_neg (by omega : ¬ n = 6), if_neg (by omega : ¬ n = 5), if_neg (by omega : ¬ n = 4),
      if_neg (by omega : ¬ n = 3), hrec n h]
    ring
