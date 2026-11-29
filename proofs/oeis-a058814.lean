import OMAStatements.S_oeis_a058814
import Mathlib

-- Credit: @jsnider3

namespace OMAproof
open OMA.S_oeis_a058814

def R (b n : ℕ) : ℚ := n.factorial / (b : ℚ)^n

lemma step (b n : ℕ) (_hb : 0 < b) : R b (n+1) = R b n * ((n+1 : ℕ) / (b : ℚ)) := by
  simp [R, Nat.factorial_succ, pow_succ]
  ring

lemma pos (b n : ℕ) (hb : 0 < b) : 0 < R b n := by
  unfold R
  positivity

lemma inc {b n m : ℕ} (hb : 0 < b) (hn : b ≤ n) (hm : n ≤ m) : R b n ≤ R b m := by
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [step _ _ hb]
    apply ih.trans
    apply le_mul_of_one_le_right (pos _ _ hb).le
    exact (one_le_div (by positivity)).mpr (by exact_mod_cast (by omega : b ≤ m+1))

lemma dec {b n m : ℕ} (hb : 0 < b) (hn : n ≤ m) (hm : m ≤ b) : R b m ≤ R b n := by
  induction m, hn using Nat.le_induction with
  | base => rfl
  | succ m hmn ih =>
    rw [step _ _ hb]
    exact (mul_le_of_le_one_right (pos _ _ hb).le ((div_le_one (by positivity)).mpr
      (by exact_mod_cast hm))).trans (ih (by omega))

lemma window (k n : ℕ) (hk : 0 < k) (hn : 0 < n) :
    hasQuotient k n ↔ 1/10 ≤ R (10^k) n ∧ R (10^k) n < 1 := by
  have hkn : 0 < k*n := Nat.mul_pos hk hn
  have hl := Nat.digits_length_le_iff (b := 10) (k := k*n) (by decide) n.factorial
  have hh := Nat.lt_digits_length_iff (b := 10) (k := k*n-1) (by decide) n.factorial
  have hpow : 10^(k*n) = 10^(k*n-1)*10 := by
    conv_lhs => rw [show k*n = (k*n-1)+1 by omega, pow_succ]
  unfold hasQuotient digitCount R
  rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, le_div_iff₀ (by positivity),
    div_lt_iff₀ (by positivity), one_mul]
  have hc : (1/10 : ℚ) * 10^(k*n) = (10^(k*n-1) : ℕ) := by
    push_cast
    have he : (10 : ℚ)^(k*n) = 10^(k*n-1)*10 := by exact_mod_cast hpow
    linarith
  rw [hc]
  norm_cast
  omega

lemma upper_step (B n t : ℕ) (hB : 0 < B) (j : ℕ) (hj : n+t ≤ j*B) :
    R (10*B) (n+t) ≤ R (10*B) n * ((j : ℚ)/10)^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← Nat.add_assoc, step _ _ (by positivity), pow_succ, ← mul_assoc]
    apply mul_le_mul (ih (by omega)) _ (by positivity) (by positivity [pos (10*B) n (by positivity)])
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
    push_cast
    have : (n : ℚ)+t+1 ≤ j*B := by exact_mod_cast hj
    linarith

lemma scaled (B j : ℕ) (hB : 0 < B) :
    R (10*B) (j*B) ≤ (R 10 j)^B := by
  induction j with
  | zero => simp [R]
  | succ j ih =>
    rw [Nat.succ_mul j B, step 10 j (by decide), mul_pow]
    exact (upper_step B (j*B) B hB (j+1) (by rw [Nat.succ_mul])).trans
      (mul_le_mul_of_nonneg_right ih (by positivity))

lemma high (b : ℕ) (hb : 0 < b) : 1 ≤ R b (3*b) := by
  let n := 3*b
  have hn : 1 ≤ n := by dsimp [n]; omega
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have he : (b : ℝ) ≤ n / Real.exp 1 := by
    apply (le_div_iff₀ (Real.exp_pos _)).mpr
    dsimp [n]
    push_cast
    nlinarith [Real.exp_one_lt_three, (by positivity : (0:ℝ) < b)]
  have hs : 1 ≤ Real.sqrt (2 * Real.pi * n) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith [Real.pi_gt_three, mul_le_mul_of_nonneg_left hn' (by positivity : 0 ≤ 2*Real.pi)]
  apply (one_le_div (by positivity : 0 < (b : ℚ)^n)).mpr
  suffices h : (b : ℝ)^n ≤ (n.factorial : ℝ) by exact_mod_cast h
  exact (pow_le_pow_left₀ (by positivity) he n).trans
    ((le_mul_of_one_le_left (by positivity) hs).trans (Stirling.le_factorial_stirling n))

lemma low_bound {B n : ℕ} (hB : 0 < B) (hn : 2 ≤ n)
    (h : 1/10 ≤ R (10*B) n) : 22*B ≤ n := by
  have hb : 0 < 10*B := by positivity
  by_cases hbn : n ≤ 10*B
  · have hle := dec hb hn hbn
    have h₂ : R (10*B) 2 < 1/10 := by
      unfold R
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      norm_num [Nat.factorial_succ, pow_two]
      have hB' : (1:ℚ) ≤ B := by exact_mod_cast hB
      nlinarith [sq_nonneg ((B:ℚ)-1)]
    linarith
  by_contra! hn'
  by_cases h1 : B = 1
  · subst B
    have hle := inc (b := 10) (by decide) (n := n) (by omega) (m := 21) (by omega)
    norm_num at h
    have hx : R 10 21 < 1/10 := by norm_num [R, Nat.factorial_succ]
    linarith
  · have hle := inc hb (by omega : 10*B ≤ n) (by omega : n ≤ 22*B)
    have hs := scaled B 22 hB
    have ht : (R 10 22)^B ≤ (R 10 22)^2 :=
      pow_le_pow_of_le_one (pos _ _ (by decide)).le (by norm_num [R, Nat.factorial_succ]) (by omega)
    have hx : (R 10 22)^2 < 1/10 := by norm_num [R, Nat.factorial_succ]
    linarith

lemma pair (k : ℕ) (hk : 0 < k) : ∃ n, hasQuotient k n ∧ hasQuotient k (n+1) := by
  let b := 10^k
  have hb : 10 ≤ b := by exact Nat.le_self_pow (by omega) _
  have hbpos : 0 < b := by omega
  have hex : ∃ n, b ≤ n ∧ 1/10 ≤ R b n :=
    ⟨3*b, by omega, (by norm_num : (1:ℚ)/10 ≤ 1).trans (high b hbpos)⟩
  let n := Nat.find hex
  obtain ⟨hn, hw⟩ := Nat.find_spec hex
  change b ≤ n at hn
  change 1/10 ≤ R b n at hw
  have hu : n ≤ 3*b := Nat.find_min' hex ⟨by omega, (by norm_num : (1:ℚ)/10 ≤ 1).trans (high _ hbpos)⟩
  have hstart : R b b < 1/10 := by
    have hi := dec hbpos (n := 2) (m := b) (by omega) le_rfl
    apply lt_of_le_of_lt hi
    unfold R
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    norm_num [Nat.factorial_succ]
    have : (10:ℚ) ≤ b := by exact_mod_cast hb
    nlinarith [sq_nonneg ((b:ℚ)-10)]
  have hlt : b < n := by
    by_contra! hh
    have he : b = n := by omega
    rw [← he] at hw
    linarith
  have hp : R b (n-1) < 1/10 := by
    apply lt_of_not_ge
    intro h
    exact Nat.find_min hex (m := n-1) (by omega) ⟨by omega, h⟩
  have hs := step b (n-1) hbpos
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hs
  have hfac : (n : ℚ)/b ≤ 3 := by
    apply (div_le_iff₀ (by positivity)).mpr
    exact_mod_cast hu
  have hu' : R b n < 3/10 := by
    rw [hs]
    calc
      _ ≤ R b (n-1) * 3 := mul_le_mul_of_nonneg_left hfac (pos _ _ hbpos).le
      _ < _ := by linarith
  refine ⟨n, (window _ _ hk (by omega)).mpr ⟨hw, by linarith⟩,
    (window _ _ hk (by omega)).mpr ⟨hw.trans (inc hbpos hn (by omega : n ≤ n+1)), ?_⟩⟩
  change R b (n+1) < 1
  rw [step _ _ hbpos]
  have hfac' : ((n+1 : ℕ) : ℚ)/b ≤ 31/10 := by
    apply (div_le_iff₀ (by positivity)).mpr
    push_cast
    have : (10:ℚ) ≤ b := by exact_mod_cast hb
    have : (n:ℚ) ≤ 3*b := by exact_mod_cast hu
    linarith
  calc
    _ ≤ R b n * (31/10) := mul_le_mul_of_nonneg_left hfac' (pos _ _ hbpos).le
    _ < _ := by linarith

lemma get_k {n : ℕ} (hn : 0 < n) (hd : n ∣ digitCount n) :
    ∃ k, 0 < k ∧ hasQuotient k n := by
  obtain ⟨k,hk⟩ := hd
  have hpos : 0 < digitCount n :=
    (Nat.lt_digits_length_iff (by decide : 1 < 10) _).mpr (by rw [pow_zero]; exact Nat.factorial_pos n)
  exact ⟨k, Nat.pos_of_ne_zero (by rintro rfl; simp_all), hn, hk.trans (Nat.mul_comm ..)⟩

lemma limits {n k : ℕ} (hn : 2 ≤ n) (hk : 0 < k) (hw : hasQuotient k n) :
    22 * 10^(k-1) ≤ n ∧ n < 3 * 10^k := by
  obtain ⟨hl,hr⟩ := (window k n hk (by omega)).mp hw
  have he : 10^k = 10*10^(k-1) := by
    conv_lhs => rw [show k = k-1+1 by omega, pow_succ']
  refine ⟨low_bound (by positivity) hn (he ▸ hl), ?_⟩
  by_contra! hh
  have hi := inc (by positivity : 0 < 10^k) (by omega : 10^k ≤ 3*10^k) hh
  linarith [high (10^k) (by positivity)]

lemma no_four : ¬ ∃ n : ℕ, 0 < n ∧ ∀ i < 4, (n+i) ∣ digitCount (n+i) := by
  rintro ⟨n, hn, hv⟩
  by_cases h₁ : n = 1
  · subst n
    exact (by decide : ¬ 2 ∣ digitCount 2) (hv 1 (by decide))
  obtain ⟨k,hk,hw⟩ := get_k hn (by simpa using hv 0 (by decide))
  obtain ⟨l,hl,hw'⟩ := get_k (show 0 < n+3 by omega) (hv 3 (by decide))
  obtain ⟨hlo,hhi⟩ := limits (by omega) hk hw
  obtain ⟨hlo',_⟩ := limits (by omega) hl hw'
  have hle : l ≤ k := by
    by_contra! h
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 10) (show k ≤ l-1 by omega)
    have hp : 0 < 10^k := by positivity
    omega
  have hb : 0 < 10^k := by positivity
  have hbb : 10^k = 10 * 10^(k-1) := by
    conv_lhs => rw [show k = k-1+1 by omega, pow_succ']
  have hg (i : ℕ) : 11/5 ≤ (↑(n+i+1) : ℚ) / (10^k : ℕ) := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [hbb]
    push_cast
    have : (22:ℚ)*10^(k-1) ≤ n := by exact_mod_cast hlo
    linarith
  have grow (i : ℕ) : R (10^k) n * (11/5)^i ≤ R (10^k) (n+i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [← Nat.add_assoc, step _ _ hb, pow_succ, ← mul_assoc]
      exact mul_le_mul ih (hg i) (by norm_num) (pos _ _ hb).le
  have H := grow 3
  have H₀ := ((window _ _ hk hn).mp hw).1
  have H₁ := ((window _ _ hl (by omega)).mp hw').2
  have hcomp : R (10^k) (n+3) ≤ R (10^l) (n+3) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 10) hle) _
  norm_num at H
  linarith

end OMAproof

open OMA.S_oeis_a058814 OMAproof

theorem OMA.solution : type_of% @OMA.S_oeis_a058814.main := by
  refine ⟨pair, ⟨1, 22, by decide, ?_⟩, no_four⟩
  intro i hi
  interval_cases i <;> unfold hasQuotient <;> decide
