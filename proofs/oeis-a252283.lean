import OMAStatements.S_oeis_a252283
import Mathlib

-- Credit: @jsnider3

/-!
The weaker conjecture of A252283 says that {2, 5} is the intersection of all the sequences, so in
particular 5 should pass the test for every prime q at least 5. It fails for q = 43: the odd part of
the digit sum of 5^k is not divisible by 43 for 1 <= k <= 56, and at k = 57 the digit sum of 5^57 is
215 = 5 * 43, which is odd, so the first value divisible by 43 is 215 and not 43.
-/

namespace OMAproof
open OMA.S_oeis_a252283

lemma early (k : ℕ) (hk : 1 ≤ k) (hlt : k < 57) : ¬ 43 ∣ s 5 k := by
  have h : ∀ j : Fin 57, j ≠ 0 → ¬ 43 ∣ (Nat.digits 10 (5 ^ (j : ℕ))).sum := by
    decide
  intro hd
  exact h ⟨k, hlt⟩ (by intro he; have := congrArg Fin.val he; simp at this; omega)
    (dvd_trans hd (Nat.div_dvd_of_dvd (by
      apply pow_padicValNat_dvd)))

lemma lastValue : s 5 57 = 215 := by
  unfold s
  have h : (Nat.digits 10 (5 ^ 57)).sum = 215 := by decide
  rw [h]
  change 215 / 2 ^ padicValNat 2 215 = 215
  rw [padicValNat.eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 215)]
  decide

end OMAproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a252283.main) := by
  intro h
  obtain ⟨k, hk, hd, hfirst, heq⟩ :=
    (h 5 (by decide)).2 (Or.inr rfl) 43 (by decide) (by decide)
  rcases lt_trichotomy k 57 with hlt | rfl | hgt
  · exact OMAproof.early k hk hlt hd
  · rw [OMAproof.lastValue] at heq
    contradiction
  · apply hfirst 57 (by decide) hgt
    rw [OMAproof.lastValue]
    decide
