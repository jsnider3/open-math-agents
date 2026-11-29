import OMAStatements.S_oeis_a371737
import Mathlib

-- Credit: @jsnider3

namespace OMAproof
open Finset OMA.S_oeis_a371737

def Factors (n : ℕ) := ∃ k s : ℕ, 2 ≤ k ∧ 2*k ≤ s+1 ∧ k*s = n

def Witness (n : ℕ) := ∃ T : Finset ℕ, 2 ≤ T.card ∧ (∀ x ∈ T, 0 < x) ∧ T.sum id = n ∧
    ∃ L ∈ T, (∀ x ∈ T, x ≤ L) ∧ L ∣ n

lemma triangle {T : Finset ℕ} {k s : ℕ} (hs : 0 < s)
    (hmax : ∀ x ∈ T, x ≤ s) (hsum : T.sum id = k*s) : 2*k ≤ s+1 := by
  have hsub : T ⊆ range (s+1) := fun x hx => mem_range.mpr (Nat.lt_succ_of_le (hmax x hx))
  have h := sum_le_sum_of_subset (f := id) hsub
  have ht := sum_range_id_mul_two (s+1)
  simp only [Nat.add_sub_cancel] at ht
  change T.sum id ≤ ∑ i ∈ range (s+1), i at h
  rw [hsum] at h
  exact Nat.le_of_mul_le_mul_right (by nlinarith : (2*k)*s ≤ (s+1)*s) hs

lemma fromWitness {n : ℕ} (h : Witness n) : Factors n := by
  obtain ⟨T,hc,hpos,ht,L,hL,hm,k,hk⟩ := h
  have hn : L < n := by
    obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hc
    have ⟨x,hx,hne⟩ : ∃ x ∈ T, x ≠ L := by grind
    have hsub : ({x,L} : Finset ℕ) ⊆ T := by intro z hz; simp only [mem_insert,mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
    have hh := sum_le_sum_of_subset (f := id) hsub
    rw [ht] at hh
    simp [hne] at hh
    have := hpos x hx
    omega
  have he : k*L = n := by simpa [Nat.mul_comm] using hk.symm
  refine ⟨k,L,?_,triangle (hpos L hL) hm (ht.trans he.symm),he⟩
  by_contra! hsmall
  interval_cases k <;> simp_all

lemma fromBlocks {n : ℕ} {y : Finset ℕ} (hy : y ∈ strictPartitions n)
    (hq : Quanimous y) (hn : 1 ≤ n) : Factors n := by
  obtain ⟨B,hc,_,hd,hu,s,hs⟩ := hq
  obtain ⟨_,ht⟩ := mem_filter.mp hy
  have he : B.card*s = n := by
    rw [← ht, ← hu, sum_biUnion (by exact hd)]
    change B.card*s = ∑ b ∈ B, b.sum id
    rw [sum_congr rfl hs]
    simp
  have hm : ∀ x ∈ y, x ≤ s := by
    intro x hx
    rw [← hu, mem_biUnion] at hx
    obtain ⟨b,hb,hx⟩ := hx
    rw [← hs b hb]
    exact single_le_sum (f := id) (by simp) hx
  have hp : 0 < s := by
    by_contra! hz
    have hzero : s = 0 := by omega
    rw [hzero, Nat.mul_zero] at he
    omega
  exact ⟨_,_,hc,triangle hp hm (ht.trans he.symm),he⟩

lemma construct {n : ℕ} (hf : Factors n) :
    (∃ y ∈ strictPartitions n, Quanimous y) ∧ Witness n := by
  obtain ⟨k,s,hk,hs,rfl⟩ := hf
  let f (i : ℕ) : Finset ℕ := if i = 0 then {s} else {i,s-i}
  have memf (i x : ℕ) : x ∈ f i ↔ (i = 0 ∧ x = s) ∨ (i ≠ 0 ∧ (x = i ∨ x = s-i)) := by
    by_cases h : i = 0 <;> simp [f,h]
  have dis (i j : ℕ) (hi : i < k) (hj : j < k) (hne : i ≠ j) : Disjoint (f i) (f j) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    rw [memf] at hx hx'
    omega
  have ne (i : ℕ) : (f i).Nonempty := by by_cases h : i = 0 <;> simp [f,h]
  let B := (range k).image f
  have bij : B.card = k := by
    rw [Finset.card_image_of_injOn, card_range]
    intro i hi j hj hij
    by_contra h
    obtain ⟨x,hx⟩ := ne i
    exact Finset.disjoint_left.mp (dis i j (mem_range.mp hi) (mem_range.mp hj) h) hx (hij ▸ hx)
  have hd : ∀ b ∈ B, ∀ c ∈ B, b ≠ c → Disjoint b c := by
    simp only [B,mem_image,mem_range,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂]
    intro i hi j hj h
    exact dis i j hi hj (fun e => h (congrArg f e))
  have total : ∀ b ∈ B, b.sum id = s := by
    intro b hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
    have := mem_range.mp hi
    by_cases h : i = 0
    · simp [f,h]
    · have hh : i ≠ s-i := by omega
      simp [f,h,hh]
      omega
  let y := B.biUnion id
  have sy : y.sum id = k*s := by
    change (B.biUnion id).sum id = _
    rw [sum_biUnion (by exact hd)]
    change (∑ b ∈ B, b.sum id) = _
    rw [sum_congr rfl total]
    simp [bij]
  have bounds (x : ℕ) (hx : x ∈ y) : 1 ≤ x ∧ x ≤ s := by
    obtain ⟨b,hb,hx⟩ := mem_biUnion.mp hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
    have := mem_range.mp hi
    have := (memf i x).mp hx
    omega
  have member (i x : ℕ) (hi : i < k) (hx : x ∈ f i) : x ∈ y :=
    mem_biUnion.mpr ⟨_,mem_image_of_mem f (mem_range.mpr hi),hx⟩
  have hS := member 0 s (by omega) (by simp [f])
  have hone := member 1 1 (by omega) (by simp [f])
  have hsn : s ≤ k*s := by nlinarith
  refine ⟨⟨y,mem_filter.mpr ⟨mem_powerset.mpr (fun x hx => mem_Icc.mpr
    ⟨(bounds x hx).1,le_trans (bounds x hx).2 hsn⟩),sy⟩,B,by omega,?_,hd,rfl,s,total⟩,
    y,one_lt_card.mpr ⟨1,hone,s,hS,by omega⟩,fun x hx => (bounds x hx).1,sy,s,hS,
    fun x hx => (bounds x hx).2,dvd_mul_left s k⟩
  intro b hb
  obtain ⟨i,_,rfl⟩ := mem_image.mp hb
  exact ne i

end OMAproof

open OMAproof OMA.S_oeis_a371737 in
theorem OMA.solution : type_of% @OMA.S_oeis_a371737.main := by
  classical
  intro n hn
  have ha : a n ≠ 0 ↔ ∃ y ∈ strictPartitions n, Quanimous y := by
    simp [a]
  change a n = 0 ↔ 1 ≤ n ∧ ¬ Witness n
  constructor
  · intro h
    exact ⟨hn,fun w => (ha.mpr (construct (fromWitness w)).1) h⟩
  · intro h
    by_contra hne
    obtain ⟨y,hy,hq⟩ := ha.mp hne
    exact h.2 (construct (fromBlocks hy hq hn)).2
