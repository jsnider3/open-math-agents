import Mathlib

/-!
# OEIS A227604: lattice paths from {7}^n to {0}^n with p_1 ≤ ... ≤ p_n

Source: https://oeis.org/A227604
Credit: @max-otc

Claim: a(n) ~ 2^4 * 5^2 * 7^(7*n + 85/2) / (6^37 * Pi^3 * n^24) as n → ∞ (Kotesovec's conjecture).
Conventions: offset 0. Points are tuples Fin n → ℕ. Each step lowers one coordinate to any
smaller value (as in the OEIS Maple program, which gives a(1) = 64), and every visited point must
satisfy p_1 ≤ ... ≤ p_n. Each step lowers the coordinate sum, so a path has at most 7*n steps, and
`a n` sums the counts over all step numbers k ≤ 7*n. This reproduces the OEIS terms
1, 64, 65445, 312077474, 3848596333400.
-/

namespace OMA.S_oeis_a227604

/-- `paths n k p` is the number of k-step paths from `p` to the zero tuple, where each step lowers
one coordinate to a smaller value and every visited point is weakly increasing. -/
def paths (n : ℕ) : ℕ → (Fin n → ℕ) → ℕ
  | 0, p => if p = (fun _ => 0) then 1 else 0
  | k+1, p => ∑ i : Fin n, ∑ j ∈ Finset.range (p i),
      if (∀ a b : Fin n, a ≤ b → Function.update p i j a ≤ Function.update p i j b)
      then paths n k (Function.update p i j) else 0

/-- A227604: number of paths from (7,...,7) to (0,...,0), of any length. -/
def a (n : ℕ) : ℕ := ∑ k ∈ Finset.range (7 * n + 1), paths n k (fun _ => 7)

theorem main : Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
    (fun n : ℕ => (2:ℝ)^4 * 5^2 * (7:ℝ)^((7 * (n:ℝ)) + 85/2) / (6^37 * Real.pi^3 * (n:ℝ)^24)) := by
  sorry

end OMA.S_oeis_a227604
