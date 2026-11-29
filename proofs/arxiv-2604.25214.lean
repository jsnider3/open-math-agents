import OMAStatements.S_arxiv_2604_25214
import Mathlib

-- Credit: @jsnider3

namespace OMAproof

def label (v a b : ℕ) := min ((v+a-b)%v) ((v+b-a)%v)

abbrev Candidate := ℕ × ℕ

def extend (v used : ℕ) (x y : Candidate) : Option Candidate :=
  let bit := 2 ^ label v x.1 y.1
  if (x.2 &&& y.2) = 0 ∧ (bit &&& (used ||| x.2 ||| y.2)) = 0 then
    some (y.1, y.2 ||| bit)
  else none

def scan (f : Candidate → List Candidate → Bool) : List Candidate → Bool
  | [] => false
  | x :: ys => f x ys || scan f ys

def search (v : ℕ) : ℕ → ℕ → List Candidate → Bool
  | 0, _, _ => true
  | rem + 1, used, xs =>
    scan (fun x ys => decide (rem ≤ ys.length) &&
      search v rem (used ||| x.2) (ys.filterMap (extend v used x))) xs
termination_by structural n _ _ => n

def seeded (v rem : ℕ) : ℕ → ℕ → List Candidate → List Candidate → Bool
  | 0, used, _, xs => search v rem used xs
  | _ + 1, _, [], _ => false
  | n + 1, used, x :: ys, xs =>
    let next := ys.filterMap (extend v used x)
    next.length == ys.length &&
      seeded v rem n (used ||| x.2) next (xs.filterMap (extend v used x))

def run (v k : ℕ) (seed : List ℕ) :=
  seeded v (k-seed.length) seed.length 0 (seed.map (fun x => (x,0)))
    (((List.range v).filter (fun x => x ∉ seed)).map (fun x => (x,0)))

def tag (v : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: pre, y => tag v pre y ||| 2 ^ label v x y

def taken (v : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: pre => taken v pre ||| tag v pre x

def encode (v : ℕ) (pre ys : List ℕ) : List Candidate :=
  ys.map (fun y => (y, tag v pre y))

def Good (v : ℕ) (S : Finset ℕ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a ≠ b → c ≠ d →
    label v a b = label v c d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

lemma tag_bit {v y i : ℕ} {pre : List ℕ} (h : (tag v pre y).testBit i = true) :
    ∃ a ∈ pre, label v a y = i := by
  induction pre with
  | nil => simp [tag] at h
  | cons a pre ih =>
    simp only [tag, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at h
    rcases h with h | h
    · obtain ⟨b, hb, hi⟩ := ih h
      exact ⟨b, List.mem_cons_of_mem _ hb, hi⟩
    · exact ⟨a, List.mem_cons_self, h⟩

lemma taken_bit {v i : ℕ} {pre : List ℕ} (hn : pre.Nodup)
    (h : (taken v pre).testBit i = true) :
    ∃ a ∈ pre, ∃ b ∈ pre, a ≠ b ∧ label v a b = i := by
  induction pre with
  | nil => simp [taken] at h
  | cons x pre ih =>
    simp only [taken, Nat.testBit_or, Bool.or_eq_true] at h
    rw [List.nodup_cons] at hn
    rcases h with h | h
    · obtain ⟨a, ha, b, hb, hn, hi⟩ := ih hn.2 h
      exact ⟨a, .tail _ ha, b, .tail _ hb, hn, hi⟩
    · obtain ⟨a, ha, hi⟩ := tag_bit h
      exact ⟨a, .tail _ ha, x, .head _, fun e => hn.1 (e ▸ ha), hi⟩

lemma and_zero {a b : ℕ} (h : ∀ i, a.testBit i = true → b.testBit i = true → False) :
    a &&& b = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all

lemma extend_good {v : ℕ} {S : Finset ℕ} (good : Good v S)
    {pre : List ℕ} (hp : ∀ a ∈ pre, a ∈ S) (hn : pre.Nodup)
    {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S) (hxp : x ∉ pre) (hyp : y ∉ pre) (hne : x ≠ y) :
    extend v (taken v pre) (x, tag v pre x) (y, tag v pre y) =
      some (y, tag v (x :: pre) y) := by
  have h₁ : tag v pre x &&& tag v pre y = 0 := by
    apply and_zero
    intro i hi hj
    obtain ⟨a, ha, h⟩ := tag_bit hi
    obtain ⟨b, hb, h'⟩ := tag_bit hj
    have e := good a (hp _ ha) x hx b (hp _ hb) y hy
      (fun e => hxp (e ▸ ha)) (fun e => hyp (e ▸ hb)) (h.trans h'.symm)
    grind
  have h₂ : 2 ^ label v x y &&& (taken v pre ||| tag v pre x ||| tag v pre y) = 0 := by
    apply and_zero
    intro i hi hj
    simp only [Nat.testBit_two_pow, decide_eq_true_eq] at hi
    subst i
    simp only [Nat.testBit_or, Bool.or_eq_true] at hj
    rcases hj with (h | h) | h
    · obtain ⟨a, ha, b, hb, hab, hv⟩ := taken_bit hn h
      have := good a (hp _ ha) b (hp _ hb) x hx y hy hab hne hv
      grind
    · obtain ⟨a, ha, hv⟩ := tag_bit h
      have := good a (hp _ ha) x hx x hx y hy (fun e => hxp (e ▸ ha)) hne hv
      grind
    · obtain ⟨a, ha, hv⟩ := tag_bit h
      have := good a (hp _ ha) y hy x hx y hy (fun e => hyp (e ▸ ha)) hne hv
      grind
  simp [extend, h₁, h₂, tag]

lemma encode_step {v : ℕ} {S : Finset ℕ} (good : Good v S) {pre : List ℕ}
    (hp : ∀ a ∈ pre, a ∈ S) (hn : pre.Nodup) {x : ℕ} (hx : x ∈ S) (hxp : x ∉ pre)
    {ys : List ℕ} (hy : ∀ y ∈ ys, y ∈ S ∧ y ∉ pre ∧ x ≠ y) :
    (encode v pre ys).filterMap (extend v (taken v pre) (x, tag v pre x)) =
      encode v (x :: pre) ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨hS, hpre, hne⟩ := hy y (.head _)
    simp only [encode, List.map_cons, List.filterMap_cons]
    rw [extend_good good hp hn hx hS hxp hpre hne]
    exact congrArg (_ :: ·) (ih fun z hz => hy z (.tail _ hz))

lemma scan_of_sublist {f : Candidate → List Candidate → Bool} {x : Candidate} {ys xs : List Candidate}
    (hs : (x :: ys).Sublist xs) (h : ∀ tail, ys.Sublist tail → f x tail = true) :
    scan f xs = true := by
  induction xs with
  | nil => simp at hs
  | cons a xs ih =>
    cases hs with
    | cons _ hs => simp [scan, ih hs]
    | cons_cons _ hs => simp [scan, h _ hs]

lemma search_complete {v : ℕ} {S : Finset ℕ} (good : Good v S) (ys : List ℕ)
    {pre : List ℕ} (hp : ∀ a ∈ pre, a ∈ S) (hn : pre.Nodup)
    (hy : ∀ y ∈ ys, y ∈ S ∧ y ∉ pre) (hd : ys.Nodup)
    {xs : List Candidate} (hs : (encode v pre ys).Sublist xs) :
    search v ys.length (taken v pre) xs = true := by
  induction ys generalizing pre xs with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨hyS, hyp⟩ := hy y (.head _)
    obtain ⟨hyn, hys⟩ := List.nodup_cons.mp hd
    have rest : ∀ z ∈ ys, z ∈ S ∧ z ∉ pre ∧ y ≠ z := by
      intro z hz
      obtain ⟨a,b⟩ := hy z (.tail _ hz)
      exact ⟨a,b,fun e => hyn (e ▸ hz)⟩
    change scan _ xs = true
    apply scan_of_sublist hs
    intro tail ht
    change (encode v pre ys).Sublist tail at ht
    have len := ht.length_le
    simp only [encode, List.length_map] at len
    have hh := ht.filterMap (extend v (taken v pre) (y, tag v pre y))
    rw [encode_step good hp hn hyS hyp rest] at hh
    have hr :=  ih (pre := y :: pre) (by simpa using And.intro hyS hp)
      (List.nodup_cons.mpr ⟨hyp,hn⟩) (by
        intro z hz
        obtain ⟨a,b,c⟩ := rest z hz
        exact ⟨a, by simp [b, Ne.symm c]⟩) hys hh
    simpa [len, taken] using hr

lemma seeded_complete {v : ℕ} {S : Finset ℕ} (good : Good v S)
    (fixed ys : List ℕ) {pre : List ℕ} (hp : ∀ a ∈ pre, a ∈ S) (hn : pre.Nodup)
    (hf : ∀ z ∈ fixed, z ∈ S ∧ z ∉ pre) (hd : fixed.Nodup)
    (hy : ∀ y ∈ ys, y ∈ S ∧ y ∉ pre ∧ y ∉ fixed) (hyd : ys.Nodup)
    {xs : List Candidate} (hs : (encode v pre ys).Sublist xs) :
    seeded v ys.length fixed.length (taken v pre) (encode v pre fixed) xs = true := by
  induction fixed generalizing pre xs with
  | nil => exact search_complete good ys hp hn (fun y h => ⟨(hy y h).1,(hy y h).2.1⟩) hyd hs
  | cons x fixed ih =>
    obtain ⟨hx,hxp⟩ := hf x (.head _)
    obtain ⟨hxf,hfd⟩ := List.nodup_cons.mp hd
    have fstep : ∀ z ∈ fixed, z ∈ S ∧ z ∉ pre ∧ x ≠ z := by
      intro z hz
      obtain ⟨a,b⟩ := hf z (.tail _ hz)
      exact ⟨a,b,fun e => hxf (e ▸ hz)⟩
    have ystep : ∀ y ∈ ys, y ∈ S ∧ y ∉ pre ∧ x ≠ y := by
      intro y h
      obtain ⟨a,b,c⟩ := hy y h
      exact ⟨a,b,fun e => c (List.mem_cons.mpr (Or.inl e.symm))⟩
    have ht := hs.filterMap (extend v (taken v pre) (x, tag v pre x))
    rw [encode_step good hp hn hx hxp ystep] at ht
    have hr :=  ih (pre := x :: pre) (by simpa using And.intro hx hp)
      (List.nodup_cons.mpr ⟨hxp,hn⟩) (by
        intro z hz
        obtain ⟨a,b,c⟩ := fstep z hz
        exact ⟨a,by simp [b, Ne.symm c]⟩) hfd (by
          intro y h
          obtain ⟨a,b,c⟩ := hy y h
          simp only [List.mem_cons, not_or] at c
          exact ⟨a, by simp [b,c.1], c.2⟩) ht
    change (_ == (encode v pre fixed).length && _) = true
    have he := encode_step good hp hn hx hxp fstep
    unfold encode at he
    rw [he]
    simpa [encode, taken] using hr

lemma run_complete {v : ℕ} {seed : List ℕ} {S : Finset ℕ} (good : Good v S)
    (hb : ∀ x ∈ S, x < v) (hseed : ∀ x ∈ seed, x ∈ S)
    (hd : seed.Nodup) : run v S.card seed = true := by
  let pool := (List.range v).filter (fun x => x ∉ seed)
  let ys := pool.filter (fun x => x ∈ S)
  have mem : ∀ x, x ∈ ys ↔ x ∈ S ∧ x ∉ seed := by
    intro x
    simp only [ys,pool,List.mem_filter,List.mem_range,decide_eq_true_eq]
    exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨hb x h.1,h.2⟩,h.1⟩⟩
  have hyd : ys.Nodup := (List.nodup_range.filter _).filter _
  have heq : (seed ++ ys).toFinset = S := by
    ext x
    simp only [List.mem_toFinset,List.mem_append,mem]
    specialize hseed x
    change (x ∈ seed → x ∈ S) at hseed
    tauto
  have length : S.card = seed.length + ys.length := by
    rw [← heq, List.toFinset_card_of_nodup, List.length_append]
    apply List.Nodup.append hd hyd
    intro x hx hy
    exact (mem x |>.mp hy).2 hx
  have h := seeded_complete good seed ys (pre := []) (by simp) (by simp)
    (by simpa using hseed) hd (by simp [mem]) hyd
    ((show ys.Sublist pool from List.filter_sublist).map (fun x => (x,tag v [] x)))
  simpa [run, length, encode, taken, tag, ys, pool] using h


lemma of_ordered {v : ℕ} {S : Finset ℕ} (bound : ∀ a ∈ S, a < v)
    (h : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a ≠ b → c ≠ d →
      (a : ZMod v) - b = (c : ZMod v) - d → a = c ∧ b = d) : Good v S := by
  have castDiff {a b : ℕ} (hb : b < v) :
      (((v+a-b)%v : ℕ) : ZMod v) = (a : ZMod v) - b := by
    rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, zero_add]
  intro a ha b hb c hc d hd hab hcd he
  unfold label at he
  rcases le_total ((v+a-b)%v) ((v+b-a)%v) with h₁ | h₁ <;>
    rcases le_total ((v+c-d)%v) ((v+d-c)%v) with h₂ | h₂ <;>
    simp only [min_eq_left h₁, min_eq_right h₁, min_eq_left h₂, min_eq_right h₂] at he <;>
    have hv := congrArg (fun z : ℕ => (z : ZMod v)) he <;>
    simp only [castDiff (bound _ ha), castDiff (bound _ hb),
      castDiff (bound _ hc), castDiff (bound _ hd)] at hv <;> grind

open OMA.S_arxiv_2604_25214

def Hits {v : ℕ} (E : Finset (ZMod v)) (t z : ZMod v) :=
  E.filter (fun a => t*a-z ∈ E)

lemma residue_set {v : ℕ} (hv : 0 < v) {D : Set ℕ} (h : IsPerfectDifferenceSet D v) :
    ∃ E : Finset (ZMod v), (∀ x ∈ D, (x : ZMod v) ∈ E) ∧
      (∀ z : ZMod v, z ≠ 0 → (Hits E 1 z).card = 1) ∧
      E.card * E.card - E.card = v - 1 ∧ E.card = D.ncard ∧ D.Finite := by
  classical
  let : NeZero v := ⟨by omega⟩
  have inj : Set.InjOn (fun a : ℕ => (a : ZMod v)) D := by
    intro a ha b hb he
    by_contra hn
    have H : (a : ZMod v) - b ≠ 0 := h.1 (show (a,b) ∈ D.offDiag from ⟨ha,hb,hn⟩)
    exact H (sub_eq_zero.mpr he)
  have hf := Set.Finite.of_finite_image (Set.toFinite ((fun a : ℕ => (a : ZMod v)) '' D)) inj
  let F := hf.toFinset
  let E := F.image (fun a : ℕ => (a : ZMod v))
  have card : E.card = F.card := by
    apply Finset.card_image_of_injOn
    simpa [F] using inj
  have mem {z : ZMod v} : z ∈ E ↔ ∃ a ∈ D, (a : ZMod v) = z := by simp [E,F]
  refine ⟨E, fun x hx => mem.mpr ⟨x,hx,rfl⟩, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨⟨a,b⟩, hab, he⟩ := h.2.2 hz
    change (a : ZMod v) - b = z at he
    have one : Hits E 1 z = {(a : ZMod v)} := by
      ext w
      simp only [Hits, Finset.mem_filter, one_mul, Finset.mem_singleton]
      constructor
      · rintro ⟨hw,hw'⟩
        obtain ⟨c,hc,rfl⟩ := mem.mp hw
        obtain ⟨d,hd,he'⟩ := mem.mp hw'
        have eq : (c : ZMod v) - d = z := by rw [he']; abel
        have cd : c ≠ d := by rintro rfl; exact hz (by simpa using eq.symm)
        have hp : (c,d) = (a,b) := h.2.1
          (show (c,d) ∈ D.offDiag from ⟨hc,hd,cd⟩) hab (eq.trans he.symm)
        cases hp
        rfl
      · rintro rfl
        exact ⟨mem.mpr ⟨a,hab.1,rfl⟩, mem.mpr ⟨b,hab.2.1,by rw [← he]; abel⟩⟩
    simp [one]
  · have hh := h.ncard_eq
    change D.offDiag.ncard = ({(0 : ZMod v)}ᶜ : Set (ZMod v)).ncard at hh
    have hF : (F : Set ℕ) = D := hf.coe_toFinset
    rw [← hF, ← Finset.coe_offDiag, Set.ncard_coe_finset, Finset.offDiag_card,
      Set.ncard_compl] at hh
    simpa [card, Nat.card_eq_fintype_card, ZMod.card] using hh
  · rw [card]
    exact ⟨(Set.ncard_eq_toFinset_card D hf).symm,hf⟩

abbrev RingOf (v p : ℕ) := AddMonoidAlgebra (ZMod p) (ZMod v)

lemma hits_coeff {v p : ℕ} (E : Finset (ZMod v)) (t z : ZMod v) :
    ((∑ a ∈ E, AddMonoidAlgebra.single (t*a) 1 : RingOf v p) *
      (∑ a ∈ E, AddMonoidAlgebra.single ((-1)*a) 1)).coeff z = ((Hits E t z).card : ZMod p) := by
  classical
  simp only [Finset.sum_mul, Finset.mul_sum, AddMonoidAlgebra.single_mul_single,
    one_mul, neg_one_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  have iff (a b : ZMod v) : t*a + -b = z ↔ b = t*a-z := by constructor <;> intro h <;> linear_combination -h
  rw [Finset.sum_comm]
  simp [iff, Hits, Finset.sum_boole]

lemma frobenius_hits {v p : ℕ} [NeZero v] [Fact p.Prime] (E : Finset (ZMod v))
    (h : ∀ z : ZMod v, z ≠ 0 → (Hits E 1 z).card = 1)
    (hk : (E.card : ZMod p) = 1) (e : ℕ) (z : ZMod v) :
    ((Hits E ((p^e : ℕ) : ZMod v) z).card : ZMod p) = 1 := by
  classical
  let series (p : ℕ) (E : Finset (ZMod v)) (t : ZMod v) : RingOf v p :=
    ∑ a ∈ E, AddMonoidAlgebra.single (t*a) 1
  let J := series p (Finset.univ : Finset (ZMod v)) 1
  have hj (z : ZMod v) : J.coeff z = 1 := by
    simp [J, series, AddMonoidAlgebra.coeff_sum, Finsupp.single_apply]
  have hprod : series p E 1 * series p E (-1) = J := by
    ext z
    rw [hits_coeff, hj]
    by_cases hz : z = 0
    · simpa [hz, Hits] using hk
    · simp [h z hz]
  have mulJ : series p E 1 * J = J := by
    ext z
    simp [series, Finset.sum_mul, AddMonoidAlgebra.coeff_sum,
      AddMonoidAlgebra.coeff_single_mul_apply, hj, hk]
  have powers (j : ℕ) : series p E 1 ^ j * J = J := by
    induction j with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_assoc, mulJ, ih]
  let : CharP (RingOf v p) p := charP_of_injective_algebraMap
    (algebraMap (ZMod p) (RingOf v p)).injective p
  have hf : series p E 1 ^ (p^e) = series p E ((p^e : ℕ) : ZMod v) := by
    simp [series, sum_pow_char_pow, nsmul_eq_mul]
  have ne : 0 < p^e := pow_pos (Fact.out : Nat.Prime p).pos _
  have hh := hits_coeff (p := p) E ((p^e : ℕ) : ZMod v) z
  change (series p E _ * series p E (-1)).coeff z = _ at hh
  rw [← hh, ← hf, show p^e = (p^e-1)+1 by omega, pow_succ, mul_assoc, hprod, powers, hj]

lemma check_from_hits {v : ℕ} [NeZero v] (E : Finset (ZMod v))
    (h : ∀ z : ZMod v, z ≠ 0 → (Hits E 1 z).card = 1)
    (seed : List ℕ) (hb : ∀ a ∈ seed, a < v) (hs : ∀ a ∈ seed, (a : ZMod v) ∈ E)
    (hd : seed.Nodup) : run v E.card seed = true := by
  let S := E.image ZMod.val
  have hc : S.card = E.card := Finset.card_image_of_injective _ (ZMod.val_injective v)
  rw [← hc]
  have mem {a : ℕ} (ha : a ∈ S) : a < v ∧ (a : ZMod v) ∈ E := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ha
    exact ⟨z.val_lt, by simpa using hz⟩
  apply run_complete (S := S) _ (fun _ hx => (mem hx).1) _ hd
  · apply of_ordered (fun _ hx => (mem hx).1)
    intro a ha b hB c hc d hd hab hcd he
    have inj {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S) (he : (a : ZMod v) = b) : a = b := by
      simpa only [ZMod.val_natCast_of_lt (mem ha).1, ZMod.val_natCast_of_lt (mem hb).1]
        using congrArg ZMod.val he
    let z : ZMod v := a - b
    have hz : z ≠ 0 := fun hh => hab (inj ha hB (sub_eq_zero.mp hh))
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (h z hz)
    have ma : (a : ZMod v) ∈ Hits E 1 z := Finset.mem_filter.mpr
      ⟨(mem ha).2, by simpa [z] using (mem hB).2⟩
    have mc : (c : ZMod v) ∈ Hits E 1 z := Finset.mem_filter.mpr
      ⟨(mem hc).2, by simpa [z, he] using (mem hd).2⟩
    rw [hw, Finset.mem_singleton] at ma mc
    have eq := ma.trans mc.symm
    exact ⟨inj ha hc eq, inj hB hd (by simpa [eq] using he)⟩
  · intro a ha
    exact Finset.mem_image.mpr ⟨(a : ZMod v), hs _ ha, ZMod.val_natCast_of_lt (hb _ ha)⟩

def grow (v t b : ℕ) (seed : List ℕ) : List ℕ :=
  (seed ++ seed.map (fun a => (t*a+b)%v)).eraseDups

lemma grow_mem {v t b : ℕ} {E : Finset (ZMod v)} (seed : List ℕ)
    (hs : ∀ a ∈ seed, (a : ZMod v) ∈ E)
    (step : ∀ a ∈ E, (t : ZMod v)*a+b ∈ E) :
    ∀ a ∈ grow v t b seed, (a : ZMod v) ∈ E := by
  intro a ha
  simp only [grow, List.mem_eraseDups, List.mem_append, List.mem_map] at ha
  rcases ha with ha | ⟨c,hc,rfl⟩
  · exact hs _ ha
  · simpa only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul] using step _ (hs _ hc)

lemma mod_hits {v p : ℕ} [NeZero v] [Fact p.Prime] (E : Finset (ZMod v))
    (h : ∀ z : ZMod v, z ≠ 0 → (Hits E 1 z).card = 1)
    (hk : (E.card : ZMod p) = 1) (e : ℕ) (t z : ZMod v) (ht : (p^e : ℕ) = (t : ZMod v)) :
    (Hits E t z).card % p = 1 % p := by
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
  simpa only [ht, Nat.cast_one] using frobenius_hits E h hk e z

lemma hits_step {v t b : ℕ} (E : Finset (ZMod v)) (a c : ZMod v) (hne : a ≠ c)
    (ha : a ∈ E) (hc : c ∈ E) (ha' : (t : ZMod v)*a+b ∈ E) (hc' : (t : ZMod v)*c+b ∈ E)
    (size : ∀ n : ℕ, n = (Hits E t (-b)).card → 2 ≤ n → n ≤ E.card → n = E.card) :
    ∀ a ∈ E, (t : ZMod v)*a+b ∈ E := by
  let R := Hits E t (-b)
  have hr : R ⊆ E := Finset.filter_subset _ _
  have hm : {a,c} ⊆ R := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_filter.mpr ⟨ha,by simpa using ha'⟩
    · obtain rfl := Finset.mem_singleton.mp hx
      exact Finset.mem_filter.mpr ⟨hc,by simpa using hc'⟩
  have lb := Finset.card_le_card hm
  have eq : E = R := (Finset.eq_of_subset_of_card_le hr
    (size R.card rfl (by simpa [hne] using lb) (Finset.card_le_card hr)).ge).symm
  intro u hu
  have hu' : u ∈ R := eq ▸ hu
  simpa using (Finset.mem_filter.mp hu').2

lemma extra11 (E : Finset (ZMod 111)) (k : E.card = 11)
    (h : ∀ z : ZMod 111, z ≠ 0 → (Hits E 1 z).card = 1)
    (t b e f : ℕ) (ht : ((2^e : ℕ) : ZMod 111) = t) (ht' : ((5^f : ℕ) : ZMod 111) = t)
    (a c : ZMod 111) (ne : a ≠ c) (ha : a ∈ E) (hc : c ∈ E)
    (ha' : (t : ZMod 111)*a+b ∈ E) (hc' : (t : ZMod 111)*c+b ∈ E) :
    ∀ x ∈ E, (t : ZMod 111)*x+b ∈ E := by
  apply hits_step E a c ne ha hc ha' hc'
  intro n hn hlow hhigh
  have h₂ := mod_hits (p := 2) E h (by rw [k]; decide) e t (-b) ht
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h₅ := mod_hits (p := 5) E h (by rw [k]; decide) f t (-b) ht'
  omega

lemma extra12 (E : Finset (ZMod 133)) (k : E.card = 12)
    (h : ∀ z : ZMod 133, z ≠ 0 → (Hits E 1 z).card = 1)
    (h₀ : 0 ∈ E) (h₁ : 1 ∈ E) (h₁₁ : 11 ∈ E) :
    ∀ x ∈ E, (11 : ZMod 133)*x+(0 : ℕ) ∈ E := by
  apply hits_step (t := 11) (b := 0) E 0 1 (by decide) h₀ h₁
    (by simpa using h₀) (by simpa using h₁₁)
  intro n hn hlow hhigh
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  have h₁₁ := mod_hits (p := 11) E h (by rw [k]; decide) 1 11 0 (by decide)
  norm_num at hn
  omega

lemma enlarged {v t b : ℕ} [NeZero v] (E : Finset (ZMod v))
    (h : ∀ z : ZMod v, z ≠ 0 → (Hits E 1 z).card = 1) (seed : List ℕ)
    (hs : ∀ a ∈ seed, (a : ZMod v) ∈ E)
    (step : ∀ x ∈ E, (t : ZMod v)*x+b ∈ E)
    (hb : ∀ a ∈ grow v t b (grow v t b seed), a < v)
    (hd : (grow v t b (grow v t b seed)).Nodup) :
    run v E.card (grow v t b (grow v t b seed)) = true :=
  check_from_hits E h _ hb (grow_mem _ (grow_mem _ hs step) step) hd

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma impossible11 {v : ℕ} (hv : v = 111) (s : ℕ) (hs : s = 3 ∨ s = 4) (E : Finset (ZMod v)) (hk : E.card = 11)
    (h : ∀ z : ZMod v, z ≠ 0 → (Hits E 1 z).card = 1)
    (seed : ∀ a ∈ [0,1,s,11], (a : ZMod v) ∈ E) : False := by
  subst v
  rcases hs with rfl | rfl
  · have step := extra11 E hk h 5 107 23 1 (by decide) (by decide) 1 3 (by decide)
      (seed 1 (by decide)) (seed 3 (by decide))
      (by convert seed 1 (by decide) using 1; decide)
      (by convert seed 11 (by decide) using 1; decide)
    have yes := enlarged E h _ seed step (by decide) (by decide)
    rw [hk] at yes
    exact (by decide +kernel : run 111 11 (grow 111 5 107 (grow 111 5 107 [0,1,3,11])) ≠ true) yes
  · have step := extra11 E hk h 25 11 10 2 (by decide) (by decide) 0 4 (by decide)
      (seed 0 (by decide)) (seed 4 (by decide))
      (by convert seed 11 (by decide) using 1; decide)
      (by convert seed 0 (by decide) using 1; decide)
    have yes := enlarged E h _ seed step (by decide) (by decide)
    rw [hk] at yes
    exact (by decide +kernel : run 111 11 (grow 111 25 11 (grow 111 25 11 [0,1,4,11])) ≠ true) yes

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma impossible12 {v : ℕ} (hv : v = 133) (s : ℕ) (hs : s = 3 ∨ s = 4) (E : Finset (ZMod v)) (hk : E.card = 12)
    (h : ∀ z : ZMod v, z ≠ 0 → (Hits E 1 z).card = 1)
    (seed : ∀ a ∈ [0,1,s,11], (a : ZMod v) ∈ E) : False := by
  subst v
  have step := extra12 E hk h (seed 0 (by simp)) (seed 1 (by simp)) (seed 11 (by simp))
  rcases hs with rfl | rfl <;>
    have yes := enlarged (t := 11) (b := 0) E h _ seed step (by decide) (by decide) <;>
    rw [hk] at yes <;>
    exact (by decide +kernel : ¬ _) yes

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma rejectSmall (k s : ℕ) (lo : 4 ≤ k) (hi : k ≤ 10) (hs : s = 3 ∨ s = 4) :
    run (k*k-k+1) k [0,1,s,11] ≠ true := by
  interval_cases k <;> rcases hs with rfl | rfl <;> decide +kernel

lemma no_extension {s v : ℕ} (hs : s = 3 ∨ s = 4) (hv : 0 < v) (upper : v ≤ 133)
    {D : Set ℕ} (sub : ({0,1,s,11} : Set ℕ) ⊆ D) (h : IsPerfectDifferenceSet D v) : False := by
  obtain ⟨E, mem, hits, size, card, finite⟩ := residue_set hv h
  have cs : ({0,1,s,11} : Set ℕ).ncard = 4 := by rcases hs with rfl | rfl <;> simp
  have lower := Set.ncard_le_ncard sub finite
  let k := E.card
  have lo : 4 ≤ k := by dsimp [k]; omega
  have big := Nat.le_mul_self k
  have size' : v = k*k-k+1 := by change k*k-k = v-1 at size; omega
  have hi : k ≤ 12 := by
    by_contra! hlarge
    have := Nat.mul_le_mul_right k (show 13 ≤ k by omega)
    omega
  have seed : ∀ a ∈ [0,1,s,11], (a : ZMod v) ∈ E := by
    intro a ha
    exact mem a (sub (by simpa using ha))
  by_cases h₁ : k = 11
  · have hv' : v = 111 := by rw [size',h₁]
    exact impossible11 hv' s hs E h₁ hits seed
  by_cases h₂ : k = 12
  · have hv' : v = 133 := by rw [size',h₂]
    exact impossible12 hv' s hs E h₂ hits seed
  have vbound : 11 < v := by
    have := Nat.mul_le_mul_right k lo
    omega
  let : NeZero v := ⟨by omega⟩
  have accepted := check_from_hits E hits [0,1,s,11]
    (by rcases hs with rfl | rfl <;> simp <;> omega) seed
    (by rcases hs with rfl | rfl <;> decide)
  exact rejectSmall k s lo (by omega) hs (size' ▸ accepted)

end OMAproof

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_25214.main := by
  intro A ha D v hv upper sub perfect
  rcases Set.mem_insert_iff.mp ha with rfl | h
  · exact OMAproof.no_extension (Or.inl rfl) hv upper sub perfect
  · obtain rfl := Set.mem_singleton_iff.mp h
    exact OMAproof.no_extension (Or.inr rfl) hv upper sub perfect
