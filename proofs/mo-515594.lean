import OMAStatements.S_mo_515594
import Mathlib

-- Credit: @jsnider3

/-!
Hadamard powers of separated Pascal minors `det (C(a_i, b_j) ^ r)`.

* Conjuncts 1 and 2: for `a = (3,4,5)`, `b = (0,1,2)` the minor is
  `40^r - 2 * 30^r + 18^r + 15^r - 12^r`, negative at `r = 1/10` (rational bounds on tenth roots)
  and equal to `1` at `r = 1`, so it vanishes somewhere in between.
* Conjunct 4: in the permutation expansion the identity term strictly dominates, because
  binomial coefficients on separated indices are strictly log-supermodular, so swapping an
  inversion strictly increases the weight; hence the identity is the unique maximiser.
* Conjunct 3 (`3 x 3`, `r >= 1`): after normalising rows and columns the sign is that of
  `(U-1) V W (Z-1) - (V-1)(W-1)` for the adjacent cross ratios `U, V, W, Z > 1` raised to the
  power `r`. Bernoulli inequalities reduce `r >= 1` to `r = 1`, and the `r = 1` case follows from
  writing the cross ratios as products `prod (1 - c_t)^-1`, `prod (1 + kappa c_t)` with a constant
  `kappa`, together with `1 + sum c <= prod (1 + c)`, `1 - prod (1 - c) <= sum c` and
  `1 - 1/Q <= log Q`.
-/

namespace OMAmo515594

open OMA.S_mo_515594 Filter Topology

/-! The explicit `3 × 3` example -/

lemma f_eq (r : ℝ) : minor ![3, 4, 5] ![0, 1, 2] r =
    (40 : ℝ) ^ r - 2 * (30 : ℝ) ^ r + (18 : ℝ) ^ r + (15 : ℝ) ^ r - (12 : ℝ) ^ r := by
  have h40 : (40 : ℝ) ^ r = (4 : ℝ) ^ r * (10 : ℝ) ^ r := by
    rw [← Real.mul_rpow] <;> norm_num
  have h30a : (30 : ℝ) ^ r = (6 : ℝ) ^ r * (5 : ℝ) ^ r := by
    rw [← Real.mul_rpow] <;> norm_num
  have h30b : (30 : ℝ) ^ r = (3 : ℝ) ^ r * (10 : ℝ) ^ r := by
    rw [← Real.mul_rpow] <;> norm_num
  have h18 : (18 : ℝ) ^ r = (3 : ℝ) ^ r * (6 : ℝ) ^ r := by
    rw [← Real.mul_rpow] <;> norm_num
  have h15 : (15 : ℝ) ^ r = (3 : ℝ) ^ r * (5 : ℝ) ^ r := by
    rw [← Real.mul_rpow] <;> norm_num
  have h12 : (12 : ℝ) ^ r = (3 : ℝ) ^ r * (4 : ℝ) ^ r := by
    rw [← Real.mul_rpow] <;> norm_num
  unfold minor
  rw [Matrix.det_fin_three]
  simp [Nat.choose_two_right]
  norm_num
  linear_combination -h40 + h30a + h30b - h18 - h15 + h12

lemma tenth_lt {x u : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) (h : x < u ^ 10) : x ^ (1 / 10 : ℝ) < u := by
  calc x ^ (1 / 10 : ℝ) < (u ^ 10) ^ (1 / 10 : ℝ) := Real.rpow_lt_rpow hx h (by norm_num)
    _ = u := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu]
      norm_num

lemma lt_tenth {x l : ℝ} (hl : 0 ≤ l) (h : l ^ 10 < x) : l < x ^ (1 / 10 : ℝ) := by
  calc l = (l ^ 10) ^ (1 / 10 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hl]
        norm_num
    _ < x ^ (1 / 10 : ℝ) := Real.rpow_lt_rpow (by positivity) h (by norm_num)

lemma f_tenth : minor ![3, 4, 5] ![0, 1, 2] (1 / 10) < 0 := by
  rw [f_eq]
  have e1 := tenth_lt (x := 40) (u := 1807657 / 1250000) (by norm_num) (by norm_num) (by norm_num)
  have e2 := tenth_lt (x := 18) (u := 6675707 / 5000000) (by norm_num) (by norm_num) (by norm_num)
  have e3 := tenth_lt (x := 15) (u := 2622039 / 2000000) (by norm_num) (by norm_num) (by norm_num)
  have e4 := lt_tenth (x := 30) (l := 7025579 / 5000000) (by norm_num) (by norm_num)
  have e5 := lt_tenth (x := 12) (l := 1602611 / 1250000) (by norm_num) (by norm_num)
  linarith

lemma f_one : minor ![3, 4, 5] ![0, 1, 2] 1 = 1 := by
  rw [f_eq]; norm_num

lemma f_cont : Continuous fun r : ℝ => minor ![3, 4, 5] ![0, 1, 2] r := by
  have hc : ∀ c : ℝ, 0 < c → Continuous fun r : ℝ => c ^ r := fun c hc =>
    continuous_const.rpow continuous_id (fun _ => Or.inl hc.ne')
  simp only [f_eq]
  exact ((((hc 40 (by norm_num)).sub (continuous_const.mul (hc 30 (by norm_num)))).add
    (hc 18 (by norm_num))).add (hc 15 (by norm_num))).sub (hc 12 (by norm_num))

lemma part2 : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ minor ![3, 4, 5] ![0, 1, 2] r < 0 ∧
    ∃ s ∈ Set.Ioo r 1, minor ![3, 4, 5] ![0, 1, 2] s = 0 := by
  refine ⟨1 / 10, by norm_num, by norm_num, f_tenth, ?_⟩
  have := intermediate_value_Ioo (show (1 / 10 : ℝ) ≤ 1 by norm_num) f_cont.continuousOn
    (show (0 : ℝ) ∈ Set.Ioo (minor ![3, 4, 5] ![0, 1, 2] (1 / 10))
      (minor ![3, 4, 5] ![0, 1, 2] 1) from ⟨f_tenth, by rw [f_one]; norm_num⟩)
  obtain ⟨s, hs, hs0⟩ := this
  exact ⟨s, hs, hs0⟩

lemma part1 : ¬ ∀ (k : ℕ) (a b : Fin k → ℕ), StrictMono a → StrictMono b →
      (∀ i j, b j < a i) → ∀ r : ℝ, 0 < r → 0 < minor a b r := by
  intro h
  have := h 3 ![3, 4, 5] ![0, 1, 2] (Fin.strictMono_iff_lt_succ.2 (by decide))
    (Fin.strictMono_iff_lt_succ.2 (by decide)) (by decide) (1 / 10) (by norm_num)
  linarith [f_tenth]

/-! Large exponents -/

/-- Strict log-supermodularity of binomial coefficients on separated indices. -/
lemma choose_supermod {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ < a₂) (hb : b₁ < b₂) (h : b₂ < a₁) :
    a₁.choose b₂ * a₂.choose b₁ < a₁.choose b₁ * a₂.choose b₂ := by
  have key : ∀ a : ℕ, b₂ ≤ a → a.choose b₂ * b₂.factorial =
      (a - b₁).descFactorial (b₂ - b₁) * (b₁.factorial * a.choose b₁) := by
    intro a _
    rw [mul_comm (a.choose b₂), ← Nat.descFactorial_eq_factorial_mul_choose,
      ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_mul_descFactorial hb.le]
  have hD : (a₁ - b₁).descFactorial (b₂ - b₁) < (a₂ - b₁).descFactorial (b₂ - b₁) := by
    have gen : ∀ d m n : ℕ, d ≤ m → m < n → 0 < d →
        m.descFactorial d < n.descFactorial d := by
      intro d
      induction d with
      | zero => intro m n _ _ h; omega
      | succ d ih =>
        intro m n hdm hmn _
        rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
        rcases Nat.eq_zero_or_pos d with rfl | hd
        · simp; omega
        · have := ih m n (by omega) hmn hd
          have h1 : m - d < n - d := by omega
          have h2 : 0 < m.descFactorial d := Nat.descFactorial_pos.2 (by omega)
          calc (m - d) * m.descFactorial d < (n - d) * m.descFactorial d :=
                Nat.mul_lt_mul_of_pos_right h1 h2
            _ ≤ (n - d) * n.descFactorial d := Nat.mul_le_mul_left _ this.le
    exact gen _ _ _ (by omega) (by omega) (by omega)
  have hK : 0 < b₁.factorial * a₁.choose b₁ * a₂.choose b₁ :=
    Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.choose_pos (by omega)))
      (Nat.choose_pos (by omega))
  apply Nat.lt_of_mul_lt_mul_right (a := b₂.factorial)
  have e1 : a₁.choose b₂ * a₂.choose b₁ * b₂.factorial =
      (a₁ - b₁).descFactorial (b₂ - b₁) * (b₁.factorial * a₁.choose b₁ * a₂.choose b₁) := by
    rw [mul_right_comm, key a₁ (by omega)]; ring
  have e2 : a₁.choose b₁ * a₂.choose b₂ * b₂.factorial =
      (a₂ - b₁).descFactorial (b₂ - b₁) * (b₁.factorial * a₁.choose b₁ * a₂.choose b₁) := by
    rw [mul_assoc, key a₂ (by omega)]; ring
  rw [e1, e2]
  exact Nat.mul_lt_mul_of_pos_right hD hK

section large

variable {k : ℕ} (a b : Fin k → ℕ)

/-- The weight of a permutation in the determinant expansion. -/
noncomputable def P (σ : Equiv.Perm (Fin k)) : ℝ := ∏ i, ((a (σ i)).choose (b i) : ℝ)

variable {a b}

lemma P_pos (hab : ∀ i j, b j < a i) (σ : Equiv.Perm (Fin k)) : 0 < P a b σ :=
  Finset.prod_pos fun i _ => by exact_mod_cast Nat.choose_pos (hab _ _).le

lemma exists_inversion (σ : Equiv.Perm (Fin k)) (h : σ ≠ 1) : ∃ l m, l < m ∧ σ m < σ l := by
  by_contra hc
  push_neg at hc
  have hmono : StrictMono σ := fun l m hlm =>
    lt_of_le_of_ne (hc l m hlm) (fun e => (ne_of_lt hlm) (σ.injective e))
  apply h
  have := Subsingleton.elim (StrictMono.orderIsoOfSurjective σ hmono σ.surjective)
    (OrderIso.refl (Fin k))
  ext x
  have hx := congrArg (fun f : Fin k ≃o Fin k => f x) this
  have hx' : σ x = x := by simpa using hx
  simp [hx']

lemma swap_gt (ha : StrictMono a) (hb : StrictMono b) (hab : ∀ i j, b j < a i)
    (σ : Equiv.Perm (Fin k)) {l m : Fin k} (hlm : l < m) (hσ : σ m < σ l) :
    P a b σ < P a b (σ * Equiv.swap l m) := by
  classical
  set M : Fin k → Fin k → ℝ := fun i j => ((a i).choose (b j) : ℝ) with hM
  have hne : m ≠ l := ne_of_gt hlm
  have split : ∀ g : Fin k → ℝ, ∏ x, g x = g l * (g m * ∏ x ∈ (Finset.univ.erase l).erase m, g x) :=
    fun g => by
      rw [Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩),
        Finset.mul_prod_erase _ _ (Finset.mem_univ _)]
  have hrest : ∏ x ∈ (Finset.univ.erase l).erase m, M (σ x) x =
      ∏ x ∈ (Finset.univ.erase l).erase m, M ((σ * Equiv.swap l m) x) x := by
    apply Finset.prod_congr rfl
    intro x hx
    have hxm : x ≠ m := Finset.ne_of_mem_erase hx
    have hxl : x ≠ l := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
    simp [Equiv.swap_apply_of_ne_of_ne hxl hxm]
  have hsup : M (σ l) l * M (σ m) m < M (σ m) l * M (σ l) m := by
    have := choose_supermod (ha hσ) (hb hlm) (hab (σ m) m)
    simp only [hM]
    exact_mod_cast (by linarith [this] : (a (σ l)).choose (b l) * (a (σ m)).choose (b m) <
      (a (σ m)).choose (b l) * (a (σ l)).choose (b m))
  have hR : 0 < ∏ x ∈ (Finset.univ.erase l).erase m, M (σ x) x :=
    Finset.prod_pos fun i _ => by simp only [hM]; exact_mod_cast Nat.choose_pos (hab _ _).le
  have e1 : P a b σ = M (σ l) l * M (σ m) m * ∏ x ∈ (Finset.univ.erase l).erase m, M (σ x) x := by
    unfold P; rw [split]; ring
  have e2 : P a b (σ * Equiv.swap l m) =
      M (σ m) l * M (σ l) m * ∏ x ∈ (Finset.univ.erase l).erase m, M (σ x) x := by
    unfold P; rw [split, hrest]
    simp [Equiv.swap_apply_left, Equiv.swap_apply_right]
    ring
  rw [e1, e2]
  exact mul_lt_mul_of_pos_right hsup hR

lemma P_lt_one (ha : StrictMono a) (hb : StrictMono b) (hab : ∀ i j, b j < a i)
    (σ : Equiv.Perm (Fin k)) (hσ : σ ≠ 1) : P a b σ < P a b 1 := by
  obtain ⟨τ, -, hτ⟩ := Finset.exists_max_image Finset.univ (P a b) Finset.univ_nonempty
  have hτ1 : τ = 1 := by
    by_contra hne
    obtain ⟨l, m, hlm, hlt⟩ := exists_inversion τ hne
    have := swap_gt ha hb hab τ hlm hlt
    linarith [hτ (τ * Equiv.swap l m) (Finset.mem_univ _)]
  obtain ⟨l, m, hlm, hlt⟩ := exists_inversion σ hσ
  have := swap_gt ha hb hab σ hlm hlt
  have := hτ (σ * Equiv.swap l m) (Finset.mem_univ _)
  rw [hτ1] at this
  linarith

lemma minor_eq_sum (r : ℝ) : minor a b r =
    ∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : ℝ) * P a b σ ^ r := by
  unfold minor
  rw [Matrix.det_apply]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Units.smul_def, zsmul_eq_mul]
  congr 1
  unfold P
  simp only [Matrix.of_apply]
  exact Real.finsetProd_rpow _ _ (fun i _ => by positivity) r

lemma part4 (ha : StrictMono a) (hb : StrictMono b) (hab : ∀ i j, b j < a i) :
    ∀ᶠ r : ℝ in atTop, 0 < minor a b r := by
  classical
  have hP1 := P_pos hab (1 : Equiv.Perm (Fin k))
  set S := (Finset.univ : Finset (Equiv.Perm (Fin k))).erase 1 with hS
  have hlim : Tendsto (fun r : ℝ => ∑ σ ∈ S, (P a b σ / P a b 1) ^ r) atTop (𝓝 0) := by
    have := tendsto_finsetSum S (fun σ hσ =>
      tendsto_rpow_atTop_of_base_lt_one (P a b σ / P a b 1)
        (by have := P_pos hab σ; have := div_pos this hP1; linarith)
        ((div_lt_one hP1).2 (P_lt_one ha hb hab σ (Finset.ne_of_mem_erase hσ))))
    simpa using this
  filter_upwards [(hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)))] with r hr
  rw [minor_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Equiv.Perm (Fin k))),
    ← hS]
  simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul]
  have hlow : ∀ σ ∈ S, -(P a b 1 ^ r * (P a b σ / P a b 1) ^ r) ≤
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * P a b σ ^ r := by
    intro σ _
    have hpos : 0 ≤ P a b σ ^ r := (Real.rpow_pos_of_pos (P_pos hab σ) r).le
    have e : P a b 1 ^ r * (P a b σ / P a b 1) ^ r = P a b σ ^ r := by
      rw [Real.div_rpow (P_pos hab σ).le hP1.le]
      field_simp
    rw [e]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h] <;> linarith
  have hsum := Finset.sum_le_sum hlow
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum] at hsum
  have h1 : 0 < P a b 1 ^ r := Real.rpow_pos_of_pos hP1 r
  nlinarith

end large

/-! The `3 × 3` case for `r ≥ 1` -/

section three

open Finset

noncomputable def rhoR (a b s : ℕ) : ℝ := ((a : ℝ) - (b + s)) / ((b : ℝ) + s + 1)

noncomputable def piR (a b d : ℕ) : ℝ := ∏ s ∈ range d, rhoR a b s

lemma ratio_step (a t : ℕ) (h : t < a) :
    ((a.choose (t + 1) : ℕ) : ℝ) = (a.choose t : ℝ) * (((a : ℝ) - t) / ((t : ℝ) + 1)) := by
  have e := congrArg (fun n : ℕ => (n : ℝ)) (Nat.choose_succ_right_eq a t)
  push_cast [Nat.cast_sub h.le] at e
  rw [mul_div_assoc', eq_div_iff (by positivity)]
  exact e

lemma ratio_prod (a b : ℕ) : ∀ d, b + d ≤ a →
    ((a.choose (b + d) : ℕ) : ℝ) = (a.choose b : ℝ) * piR a b d
  | 0, _ => by simp [piR]
  | d + 1, h => by
    rw [show b + (d + 1) = (b + d) + 1 by ring, ratio_step a (b + d) (by omega),
      ratio_prod a b d (by omega)]
    simp only [piR, prod_range_succ, rhoR]
    push_cast
    ring

lemma piR_pos (a b d : ℕ) (h : b + d ≤ a) : 0 < piR a b d := by
  unfold piR
  apply prod_pos
  intro s hs
  rw [mem_range] at hs
  unfold rhoR
  have : ((b + s : ℕ) : ℝ) < a := by exact_mod_cast (by omega : b + s < a)
  push_cast at this
  apply div_pos <;> [linarith; positivity]

lemma quot1 (a a' b d : ℕ) (h : b + d ≤ a) (ha : a < a') :
    piR a' b d / piR a b d =
      (∏ s ∈ range d, (1 - ((a' : ℝ) - a) / ((a' : ℝ) - (b + s))))⁻¹ := by
  rw [← prod_inv_distrib]
  unfold piR
  rw [← prod_div_distrib]
  apply prod_congr rfl
  intro s hs
  rw [mem_range] at hs
  have h1 : (0 : ℝ) < (a : ℝ) - (b + s) := by
    have : ((b + s : ℕ) : ℝ) < a := by exact_mod_cast (by omega : b + s < a)
    push_cast at this; linarith
  have h2 : (0 : ℝ) < (a' : ℝ) - (b + s) := by
    have : (a : ℝ) < a' := by exact_mod_cast ha
    linarith
  have e : 1 - ((a' : ℝ) - a) / ((a' : ℝ) - (b + s)) = ((a : ℝ) - (b + s)) / ((a' : ℝ) - (b + s)) := by
    field_simp; ring
  rw [e, inv_div]
  unfold rhoR
  field_simp

lemma quot2 (a a' b d : ℕ) (h : b + d ≤ a) (ha : a < a') :
    piR a' b d / piR a b d = ∏ s ∈ range d, (1 + ((a' : ℝ) - a) / ((a : ℝ) - (b + s))) := by
  unfold piR
  rw [← prod_div_distrib]
  apply prod_congr rfl
  intro s hs
  rw [mem_range] at hs
  have h1 : (0 : ℝ) < (a : ℝ) - (b + s) := by
    have : ((b + s : ℕ) : ℝ) < a := by exact_mod_cast (by omega : b + s < a)
    push_cast at this; linarith
  unfold rhoR
  field_simp
  ring

lemma prod_add_ge (T : Finset ℕ) (x : ℕ → ℝ) (hx : ∀ s ∈ T, 0 ≤ x s) :
    1 + ∑ s ∈ T, x s ≤ ∏ s ∈ T, (1 + x s) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert i T hi ih =>
    rw [sum_insert hi, prod_insert hi]
    have h1 := ih (fun s hs => hx s (mem_insert_of_mem hs))
    have h2 := hx i (mem_insert_self _ _)
    have h3 : 0 ≤ ∑ s ∈ T, x s := sum_nonneg fun s hs => hx s (mem_insert_of_mem hs)
    nlinarith

lemma prod_sub_ge (T : Finset ℕ) (x : ℕ → ℝ) (hx : ∀ s ∈ T, 0 ≤ x s ∧ x s ≤ 1) :
    1 - ∑ s ∈ T, x s ≤ ∏ s ∈ T, (1 - x s) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert i T hi ih =>
    rw [sum_insert hi, prod_insert hi]
    have h1 := ih (fun s hs => hx s (mem_insert_of_mem hs))
    have h2 := hx i (mem_insert_self _ _)
    have h3 : 0 ≤ ∑ s ∈ T, x s := sum_nonneg fun s hs => (hx s (mem_insert_of_mem hs)).1
    have h4 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 1 - x i)
    nlinarith

lemma prod_sq_lt (T : Finset ℕ) (hT : T.Nonempty) (c : ℕ → ℝ) (hc : ∀ s ∈ T, 0 < c s ∧ c s < 1) :
    (∏ s ∈ T, (1 - c s)) * ∏ s ∈ T, (1 + c s) < 1 := by
  rw [← prod_mul_distrib]
  obtain ⟨i, hi⟩ := hT
  rw [← mul_prod_erase _ _ hi]
  have hle : ∏ x ∈ T.erase i, (1 - c x) * (1 + c x) ≤ 1 := by
    apply prod_le_one
    · intro s hs
      have := hc s (mem_of_mem_erase hs)
      nlinarith
    · intro s hs
      have := hc s (mem_of_mem_erase hs)
      nlinarith
  have hnn : 0 ≤ ∏ x ∈ T.erase i, (1 - c x) * (1 + c x) := by
    apply prod_nonneg
    intro s hs
    have := hc s (mem_of_mem_erase hs)
    nlinarith
  have := hc i hi
  have h5 : (1 - c i) * (1 + c i) < 1 := by nlinarith
  have h6 : 0 < (1 - c i) * (1 + c i) := by nlinarith
  calc (1 - c i) * (1 + c i) * ∏ x ∈ T.erase i, (1 - c x) * (1 + c x)
      ≤ (1 - c i) * (1 + c i) * 1 := mul_le_mul_of_nonneg_left hle h6.le
    _ < 1 := by linarith

lemma one_sub_inv_le (T : Finset ℕ) (x : ℕ → ℝ) (hx : ∀ s ∈ T, 0 ≤ x s) :
    1 - (∏ s ∈ T, (1 + x s))⁻¹ ≤ ∑ s ∈ T, x s := by
  have hpos : 0 < ∏ s ∈ T, (1 + x s) := prod_pos fun s hs => by linarith [hx s hs]
  calc 1 - (∏ s ∈ T, (1 + x s))⁻¹ ≤ Real.log (∏ s ∈ T, (1 + x s)) :=
        Real.one_sub_inv_le_log_of_pos hpos
    _ = ∑ s ∈ T, Real.log (1 + x s) :=
        Real.log_prod (fun s hs => (by linarith [hx s hs] : (0 : ℝ) < 1 + x s).ne')
    _ ≤ ∑ s ∈ T, x s := sum_le_sum fun s hs => by
        have := Real.log_le_sub_one_of_pos (by linarith [hx s hs] : 0 < 1 + x s)
        linarith

/-- The `r = 1` inequality, in product form. -/
lemma stepA (κ : ℝ) (hκ : 0 < κ) (c d : ℕ → ℝ) (p q : ℕ) (hp : 0 < p) (hq : 0 < q)
    (hc : ∀ s ∈ range p, 0 < c s ∧ c s < 1) (hd : ∀ s ∈ range q, 0 < d s ∧ d s < 1) :
    1 < (∏ s ∈ range p, (1 - c s))⁻¹ ∧ 1 < (∏ s ∈ range q, (1 - d s))⁻¹ ∧
    1 < ∏ s ∈ range p, (1 + κ * c s) ∧ 1 < ∏ s ∈ range q, (1 + κ * d s) ∧
    ((∏ s ∈ range q, (1 - d s))⁻¹ - 1) * ((∏ s ∈ range p, (1 + κ * c s)) - 1) <
      ((∏ s ∈ range p, (1 - c s))⁻¹ - 1) * ((∏ s ∈ range q, (1 + κ * d s)) - 1) *
        (∏ s ∈ range q, (1 - d s))⁻¹ * (∏ s ∈ range p, (1 + κ * c s)) := by
  set P1 := ∏ s ∈ range p, (1 - c s) with hP1
  set P2 := ∏ s ∈ range q, (1 - d s) with hP2
  set Q1 := ∏ s ∈ range p, (1 + κ * c s) with hQ1
  set Q2 := ∏ s ∈ range q, (1 + κ * d s) with hQ2
  set S1 := ∑ s ∈ range p, c s with hS1
  set S2 := ∑ s ∈ range q, d s with hS2
  have hne1 : (range p).Nonempty := nonempty_range_iff.2 (by omega)
  have hne2 : (range q).Nonempty := nonempty_range_iff.2 (by omega)
  have hS1pos : 0 < S1 := sum_pos (fun s hs => (hc s hs).1) hne1
  have hS2pos : 0 < S2 := sum_pos (fun s hs => (hd s hs).1) hne2
  have hP1pos : 0 < P1 := prod_pos fun s hs => by linarith [(hc s hs).2]
  have hP2pos : 0 < P2 := prod_pos fun s hs => by linarith [(hd s hs).2]
  have hsq1 := prod_sq_lt _ hne1 c hc
  have hsq2 := prod_sq_lt _ hne2 d hd
  have hadd1 := prod_add_ge (range p) c (fun s hs => (hc s hs).1.le)
  have hadd2 := prod_add_ge (range q) d (fun s hs => (hd s hs).1.le)
  have hP1S : P1 * (1 + S1) < 1 := by
    have := mul_le_mul_of_nonneg_left hadd1 hP1pos.le
    linarith
  have hP2S : P2 * (1 + S2) < 1 := by
    have := mul_le_mul_of_nonneg_left hadd2 hP2pos.le
    linarith
  have hP1lt : P1 < 1 := by nlinarith
  have hP2lt : P2 < 1 := by nlinarith
  have hQ1ge : 1 + κ * S1 ≤ Q1 := by
    have := prod_add_ge (range p) (fun s => κ * c s) (fun s hs => by
      have := (hc s hs).1; positivity)
    rwa [← mul_sum] at this
  have hQ2ge : 1 + κ * S2 ≤ Q2 := by
    have := prod_add_ge (range q) (fun s => κ * d s) (fun s hs => by
      have := (hd s hs).1; positivity)
    rwa [← mul_sum] at this
  have hQ1pos : 0 < Q1 := by nlinarith
  have hW2 : 1 - S2 ≤ P2 := prod_sub_ge _ d (fun s hs => ⟨(hd s hs).1.le, (hd s hs).2.le⟩)
  have hinv1 : 1 - Q1⁻¹ ≤ κ * S1 := by
    have := one_sub_inv_le (range p) (fun s => κ * c s) (fun s hs => by
      have := (hc s hs).1; positivity)
    rwa [← mul_sum] at this
  have hP1inv : 1 + S1 < P1⁻¹ := by
    rw [lt_inv_comm₀ (by positivity) hP1pos]
    rw [inv_eq_one_div, lt_div_iff₀ (by positivity)]
    linarith
  have hP2inv : 1 < P2⁻¹ := by
    rw [lt_inv_comm₀ one_pos hP2pos]; simpa using hP2lt
  refine ⟨by linarith, hP2inv, by nlinarith, by nlinarith, ?_⟩
  have key : (1 - P2) * (1 - Q1⁻¹) < (P1⁻¹ - 1) * (Q2 - 1) := by
    have e1 : κ * (1 - P2) ≤ Q2 - 1 := by nlinarith
    have e2 : 0 < 1 - P2 := by linarith
    have e3 : 0 < P1⁻¹ - 1 := by linarith
    calc (1 - P2) * (1 - Q1⁻¹) ≤ (1 - P2) * (κ * S1) := mul_le_mul_of_nonneg_left hinv1 e2.le
      _ < (1 - P2) * (κ * (P1⁻¹ - 1)) := by
          apply mul_lt_mul_of_pos_left _ e2
          apply mul_lt_mul_of_pos_left _ hκ
          linarith
      _ = (P1⁻¹ - 1) * (κ * (1 - P2)) := by ring
      _ ≤ (P1⁻¹ - 1) * (Q2 - 1) := mul_le_mul_of_nonneg_left e1 e3.le
  have iden : ((P1⁻¹ - 1) * (Q2 - 1) * P2⁻¹ * Q1) - ((P2⁻¹ - 1) * (Q1 - 1)) =
      P2⁻¹ * Q1 * ((P1⁻¹ - 1) * (Q2 - 1) - (1 - P2) * (1 - Q1⁻¹)) := by
    field_simp <;> ring
  have : 0 < P2⁻¹ * Q1 * ((P1⁻¹ - 1) * (Q2 - 1) - (1 - P2) * (1 - Q1⁻¹)) := by
    apply mul_pos (mul_pos (inv_pos.2 hP2pos) hQ1pos)
    linarith
  linarith

lemma det_iden (x00 x01 x02 x10 x11 x12 x20 x21 x22 : ℝ) (h00 : x00 ≠ 0) (h01 : x01 ≠ 0)
    (h02 : x02 ≠ 0) (h10 : x10 ≠ 0) (h11 : x11 ≠ 0) (h12 : x12 ≠ 0) (h20 : x20 ≠ 0)
    (h21 : x21 ≠ 0) :
    x00 * x11 * x22 - x00 * x12 * x21 - x01 * x10 * x22 + x01 * x12 * x20 +
      x02 * x10 * x21 - x02 * x11 * x20 =
      (x10 * x20 * x01 * x02 / x00) * (x11 * x00 / (x10 * x01)) *
        ((x11 * x00 / (x10 * x01) - 1) * (x12 * x01 / (x02 * x11)) * (x21 * x10 / (x20 * x11)) *
          (x22 * x11 / (x12 * x21) - 1) -
          (x12 * x01 / (x02 * x11) - 1) * (x21 * x10 / (x20 * x11) - 1)) := by
  field_simp <;> ring

/-- Passing from `r = 1` to `r ≥ 1` by Bernoulli's inequality. -/
lemma stepB (u v w z r : ℝ) (hr : 1 ≤ r) (hu : 1 < u) (hv : 1 < v) (hw : 1 < w) (hz : 1 < z)
    (hA : (v - 1) * (w - 1) < (u - 1) * (z - 1) * v * w) :
    0 < (u ^ r - 1) * v ^ r * w ^ r * (z ^ r - 1) - (v ^ r - 1) * (w ^ r - 1) := by
  have bern : ∀ y : ℝ, 0 < y → 1 + r * (y - 1) ≤ y ^ r := fun y hy => by
    have := one_add_mul_self_le_rpow_one_add (by linarith : (-1 : ℝ) ≤ y - 1) hr
    simpa using this
  have bU := bern u (by linarith)
  have bZ := bern z (by linarith)
  have bV := bern v⁻¹ (by positivity)
  have bW := bern w⁻¹ (by positivity)
  rw [Real.inv_rpow (by linarith)] at bV bW
  have hV1 : 1 < v ^ r := Real.one_lt_rpow hv (by linarith)
  have hW1 : 1 < w ^ r := Real.one_lt_rpow hw (by linarith)
  have hU1 : 1 < u ^ r := Real.one_lt_rpow hu (by linarith)
  have hZ1 : 1 < z ^ r := Real.one_lt_rpow hz (by linarith)
  have hvpos : 0 < v := by linarith
  have hwpos : 0 < w := by linarith
  have hA' : (1 - v⁻¹) * (1 - w⁻¹) < (u - 1) * (z - 1) := by
    have e : (1 - v⁻¹) * (1 - w⁻¹) = (v - 1) * (w - 1) / (v * w) := by field_simp
    rw [e, div_lt_iff₀ (by positivity)]
    linarith
  have i1 : r * (u - 1) ≤ u ^ r - 1 := by linarith
  have i2 : r * (z - 1) ≤ z ^ r - 1 := by linarith
  have i3 : 1 - (v ^ r)⁻¹ ≤ r * (1 - v⁻¹) := by linarith
  have i4 : 1 - (w ^ r)⁻¹ ≤ r * (1 - w⁻¹) := by linarith
  have j3 : 0 ≤ 1 - (v ^ r)⁻¹ := by
    have := inv_lt_one_of_one_lt₀ hV1; linarith
  have j4 : 0 ≤ 1 - (w ^ r)⁻¹ := by
    have := inv_lt_one_of_one_lt₀ hW1; linarith
  have k1 : 0 ≤ 1 - v⁻¹ := by
    have := inv_lt_one_of_one_lt₀ hv; linarith
  have main_ineq : (1 - (v ^ r)⁻¹) * (1 - (w ^ r)⁻¹) < (u ^ r - 1) * (z ^ r - 1) := by
    calc (1 - (v ^ r)⁻¹) * (1 - (w ^ r)⁻¹) ≤ (r * (1 - v⁻¹)) * (r * (1 - w⁻¹)) :=
          mul_le_mul i3 i4 j4 (mul_nonneg (by linarith) k1)
      _ = (r * r) * ((1 - v⁻¹) * (1 - w⁻¹)) := by ring
      _ < (r * r) * ((u - 1) * (z - 1)) := mul_lt_mul_of_pos_left hA' (by nlinarith)
      _ = (r * (u - 1)) * (r * (z - 1)) := by ring
      _ ≤ (u ^ r - 1) * (z ^ r - 1) :=
          mul_le_mul i1 i2 (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hVpos : 0 < v ^ r := by linarith
  have hWpos : 0 < w ^ r := by linarith
  have e2 : (u ^ r - 1) * v ^ r * w ^ r * (z ^ r - 1) - (v ^ r - 1) * (w ^ r - 1) =
      v ^ r * w ^ r * ((u ^ r - 1) * (z ^ r - 1) - (1 - (v ^ r)⁻¹) * (1 - (w ^ r)⁻¹)) := by
    field_simp <;> ring
  rw [e2]
  exact mul_pos (mul_pos hVpos hWpos) (by linarith)

/-- The determinant inequality for `r ≥ 1`, from the cross ratios at `r = 1`. -/
lemma core (m00 m01 m02 m10 m11 m12 m20 m21 m22 r : ℝ)
    (p00 : 0 < m00) (p01 : 0 < m01) (p02 : 0 < m02) (p10 : 0 < m10) (p11 : 0 < m11)
    (p12 : 0 < m12) (p20 : 0 < m20) (p21 : 0 < m21) (p22 : 0 < m22) (hr : 1 ≤ r)
    (hu : 1 < m11 * m00 / (m10 * m01)) (hv : 1 < m12 * m01 / (m02 * m11))
    (hw : 1 < m21 * m10 / (m20 * m11)) (hz : 1 < m22 * m11 / (m12 * m21))
    (hA : (m12 * m01 / (m02 * m11) - 1) * (m21 * m10 / (m20 * m11) - 1) <
      (m11 * m00 / (m10 * m01) - 1) * (m22 * m11 / (m12 * m21) - 1) *
        (m12 * m01 / (m02 * m11)) * (m21 * m10 / (m20 * m11))) :
    0 < m00 ^ r * m11 ^ r * m22 ^ r - m00 ^ r * m12 ^ r * m21 ^ r - m01 ^ r * m10 ^ r * m22 ^ r +
      m01 ^ r * m12 ^ r * m20 ^ r + m02 ^ r * m10 ^ r * m21 ^ r - m02 ^ r * m11 ^ r * m20 ^ r := by
  have hpow : ∀ x y z' t : ℝ, 0 < x → 0 < y → 0 < z' → 0 < t →
      (x * y / (z' * t)) ^ r = x ^ r * y ^ r / (z' ^ r * t ^ r) := by
    intro x y z' t hx hy hz' ht
    rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow hx.le hy.le,
      Real.mul_rpow hz'.le ht.le]
  have q : ∀ x : ℝ, 0 < x → x ^ r ≠ 0 := fun x hx => (Real.rpow_pos_of_pos hx r).ne'
  rw [det_iden _ _ _ _ _ _ _ _ _ (q _ p00) (q _ p01) (q _ p02) (q _ p10) (q _ p11) (q _ p12)
    (q _ p20) (q _ p21), ← hpow m11 m00 m10 m01 p11 p00 p10 p01,
    ← hpow m12 m01 m02 m11 p12 p01 p02 p11, ← hpow m21 m10 m20 m11 p21 p10 p20 p11,
    ← hpow m22 m11 m12 m21 p22 p11 p12 p21]
  have hK : 0 < m10 ^ r * m20 ^ r * m01 ^ r * m02 ^ r / m00 ^ r := by positivity
  have hU : 0 < (m11 * m00 / (m10 * m01)) ^ r := Real.rpow_pos_of_pos (by linarith) r
  exact mul_pos (mul_pos hK hU) (stepB _ _ _ _ r hr hu hv hw hz hA)

lemma part3 : ∀ a b : Fin 3 → ℕ, StrictMono a → StrictMono b → (∀ i j, b j < a i) →
    ∀ r : ℝ, 1 ≤ r → 0 < minor a b r := by
  intro a b ha hb hab r hr
  have h01 : a 0 < a 1 := ha (by decide)
  have h12 : a 1 < a 2 := ha (by decide)
  have g01 : b 0 < b 1 := hb (by decide)
  have g12 : b 1 < b 2 := hb (by decide)
  have sep : b 2 < a 0 := hab 0 2
  obtain ⟨p, hp⟩ : ∃ p, b 1 = b 0 + p := ⟨b 1 - b 0, by omega⟩
  obtain ⟨q, hq⟩ : ∃ q, b 2 = b 1 + q := ⟨b 2 - b 1, by omega⟩
  have hpos : ∀ i j, 0 < ((a i).choose (b j) : ℝ) := fun i j => by
    exact_mod_cast Nat.choose_pos (hab i j).le
  have row1 : ∀ i, ((a i).choose (b 1) : ℝ) = ((a i).choose (b 0) : ℝ) * piR (a i) (b 0) p :=
    fun i => by
      rw [hp]; exact ratio_prod _ _ _ (by have := hab i 1; omega)
  have row2 : ∀ i, ((a i).choose (b 2) : ℝ) = ((a i).choose (b 1) : ℝ) * piR (a i) (b 1) q :=
    fun i => by
      rw [hq]; exact ratio_prod _ _ _ (by have := hab i 2; omega)
  have pp : ∀ i, 0 < piR (a i) (b 0) p := fun i => piR_pos _ _ _ (by have := hab i 1; omega)
  have pq : ∀ i, 0 < piR (a i) (b 1) q := fun i => piR_pos _ _ _ (by have := hab i 2; omega)
  set c : ℕ → ℝ := fun s => ((a 1 : ℝ) - a 0) / ((a 1 : ℝ) - (b 0 + s)) with hc
  set d : ℕ → ℝ := fun s => ((a 1 : ℝ) - a 0) / ((a 1 : ℝ) - (b 1 + s)) with hd
  set κ : ℝ := ((a 2 : ℝ) - a 1) / ((a 1 : ℝ) - a 0) with hκ
  have A01 : (a 0 : ℝ) < a 1 := by exact_mod_cast h01
  have A12 : (a 1 : ℝ) < a 2 := by exact_mod_cast h12
  have hκpos : 0 < κ := div_pos (by linarith) (by linarith)
  have cb : ∀ s ∈ range p, 0 < c s ∧ c s < 1 := by
    intro s hs
    rw [mem_range] at hs
    have : ((b 0 + s : ℕ) : ℝ) < a 0 := by exact_mod_cast (by omega : b 0 + s < a 0)
    push_cast at this
    simp only [hc]
    exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
  have db : ∀ s ∈ range q, 0 < d s ∧ d s < 1 := by
    intro s hs
    rw [mem_range] at hs
    have : ((b 1 + s : ℕ) : ℝ) < a 0 := by exact_mod_cast (by omega : b 1 + s < a 0)
    push_cast at this
    simp only [hd]
    exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
  have kc : ∀ s ∈ range p, 1 + ((a 2 : ℝ) - a 1) / ((a 1 : ℝ) - (b 0 + s)) = 1 + κ * c s := by
    intro s hs
    rw [mem_range] at hs
    have : ((b 0 + s : ℕ) : ℝ) < a 0 := by exact_mod_cast (by omega : b 0 + s < a 0)
    push_cast at this
    simp only [hc, hκ]
    have h1 : (a 1 : ℝ) - a 0 ≠ 0 := by linarith
    have h2 : (a 1 : ℝ) - (b 0 + s) ≠ 0 := by linarith
    field_simp
  have kd : ∀ s ∈ range q, 1 + ((a 2 : ℝ) - a 1) / ((a 1 : ℝ) - (b 1 + s)) = 1 + κ * d s := by
    intro s hs
    rw [mem_range] at hs
    have : ((b 1 + s : ℕ) : ℝ) < a 0 := by exact_mod_cast (by omega : b 1 + s < a 0)
    push_cast at this
    simp only [hd, hκ]
    have h1 : (a 1 : ℝ) - a 0 ≠ 0 := by linarith
    have h2 : (a 1 : ℝ) - (b 1 + s) ≠ 0 := by linarith
    field_simp
  have eu : ((a 1).choose (b 1) : ℝ) * ((a 0).choose (b 0) : ℝ) /
      (((a 1).choose (b 0) : ℝ) * ((a 0).choose (b 1) : ℝ)) = (∏ s ∈ range p, (1 - c s))⁻¹ := by
    rw [← quot1 (a 0) (a 1) (b 0) p (by omega) h01, row1 1, row1 0]
    have := pp 0; have := pp 1; have := hpos 0 0; have := hpos 1 0
    field_simp
  have ev : ((a 1).choose (b 2) : ℝ) * ((a 0).choose (b 1) : ℝ) /
      (((a 0).choose (b 2) : ℝ) * ((a 1).choose (b 1) : ℝ)) = (∏ s ∈ range q, (1 - d s))⁻¹ := by
    rw [← quot1 (a 0) (a 1) (b 1) q (by omega) h01, row2 1, row2 0]
    have := pq 0; have := pq 1; have := hpos 0 1; have := hpos 1 1
    field_simp
  have ew : ((a 2).choose (b 1) : ℝ) * ((a 1).choose (b 0) : ℝ) /
      (((a 2).choose (b 0) : ℝ) * ((a 1).choose (b 1) : ℝ)) = ∏ s ∈ range p, (1 + κ * c s) := by
    rw [← prod_congr rfl kc, ← quot2 (a 1) (a 2) (b 0) p (by omega) h12, row1 2, row1 1]
    have := pp 1; have := pp 2; have := hpos 1 0; have := hpos 2 0
    field_simp
  have ez : ((a 2).choose (b 2) : ℝ) * ((a 1).choose (b 1) : ℝ) /
      (((a 1).choose (b 2) : ℝ) * ((a 2).choose (b 1) : ℝ)) = ∏ s ∈ range q, (1 + κ * d s) := by
    rw [← prod_congr rfl kd, ← quot2 (a 1) (a 2) (b 1) q (by omega) h12, row2 2, row2 1]
    have := pq 1; have := pq 2; have := hpos 1 1; have := hpos 2 1
    field_simp
  obtain ⟨su, sv, sw, sz, sA⟩ := stepA κ hκpos c d p q (by omega) (by omega) cb db
  unfold minor
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply]
  exact core _ _ _ _ _ _ _ _ _ r (hpos 0 0) (hpos 0 1) (hpos 0 2) (hpos 1 0) (hpos 1 1)
    (hpos 1 2) (hpos 2 0) (hpos 2 1) (hpos 2 2) hr (by rw [eu]; exact su) (by rw [ev]; exact sv)
    (by rw [ew]; exact sw) (by rw [ez]; exact sz) (by rw [eu, ev, ew, ez]; exact sA)

end three

end OMAmo515594

theorem OMA.solution : type_of% @OMA.S_mo_515594.main := by
  exact ⟨OMAmo515594.part1, OMAmo515594.part2, OMAmo515594.part3, fun k a b ha hb hab =>
    OMAmo515594.part4 ha hb hab⟩
