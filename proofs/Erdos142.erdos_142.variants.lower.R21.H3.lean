import OMAReductions.R_Erdos142_erdos_142_variants_lower_R21

-- Step Erdos142.erdos_142.variants.lower.R21.H3: hypothesis H3 of reduction Erdos142.erdos_142.variants.lower.R21
-- Credit: @jsnider3
-- H3 := ∀ N : ℕ, r 2 N ≤ 1

/-- A set free of 2-term progressions has at most one element: two elements `a < b` form the
progression `{a, b}` with difference `b - a`. -/
theorem card_le_one_of_free (S : Finset ℕ) (h : (S : Set ℕ).IsAPOfLengthFree ((2 : ℕ) : ℕ∞)) :
    S.card ≤ 1 := by
  by_contra hc
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_le hc)
  have key : ∀ x y : ℕ, x ∈ S → y ∈ S → x < y → False := by
    intro x y hx hy hxy
    have hsub : ({x, y} : Set ℕ) ⊆ (S : Set ℕ) := by
      intro z hz
      rcases hz with rfl | rfl
      · exact hx
      · exact hy
    have h2 := h {x, y} hsub ⟨x, y - x, by simpa using Nat.isAPOfLengthWith_pair hxy⟩
    norm_num at h2
  rcases Nat.lt_or_gt_of_ne hab with h' | h'
  · exact key a b ha hb h'
  · exact key b a hb ha h'

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R21.H3 := by
  intro N
  apply csSup_le'
  rintro n ⟨S, -, hfree, rfl⟩
  exact card_le_one_of_free S hfree
