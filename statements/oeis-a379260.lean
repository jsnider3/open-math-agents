import Mathlib

/-!
# A379260: index of first appearance of n in A379049 (defined for every n > 1)

Source: https://oeis.org/A379260

Credit: @jsnider3

A379260(n) is the index of the first appearance of n in A379049. The entry conjectures that a(n) is
defined for all integers n > 1, that is, every integer n > 1 appears in A379049; we state exactly
this (the index of the first appearance then exists by well-ordering).

A379049: write `n >= 0` in balanced ternary with digits `1, 0, T` (`T = -1`), the `i`-th digit (`i >= 1`,
from the least significant end) being paired with `prime(i)`. A379049(n) is `P + Q`, where `P` is
the product of the primes paired with digits `1` and `Q` is the product of the primes paired with
digits `T` (empty products are `1`, so A379049(0) = 2). The definition below is the same as in the
statement of A379049.

Conventions: `g fuel k n` returns `(P, Q)` for the balanced-ternary digits of `n`, the least
significant one paired with the prime `Nat.nth Nat.Prime k` (so `k = 0` gives `2`). The digit is
`n % 3` (`2` meaning `T`); the remaining number is `n / 3`, or `(n + 1) / 3` after a digit `T`.
Since that remaining number is smaller than `n` when `n > 0`, fuel `n + 1` suffices.
-/

namespace OMA.S_oeis_a379260

/-- `(P, Q)`: products of the primes paired with the digits `1` and `T` of `n` in balanced
ternary, the least significant digit paired with `Nat.nth Nat.Prime k`. -/
noncomputable def g : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, _ => (1, 1)
  | fuel + 1, k, n =>
    if n = 0 then (1, 1)
    else if n % 3 = 0 then g fuel (k + 1) (n / 3)
    else if n % 3 = 1 then
      ((g fuel (k + 1) (n / 3)).1 * Nat.nth Nat.Prime k, (g fuel (k + 1) (n / 3)).2)
    else ((g fuel (k + 1) ((n + 1) / 3)).1, (g fuel (k + 1) ((n + 1) / 3)).2 * Nat.nth Nat.Prime k)

/-- A379049(n) for `n ≥ 0`. -/
noncomputable def a (n : ℕ) : ℕ := (g (n + 1) 0 n).1 + (g (n + 1) 0 n).2

theorem main : ∀ m : ℕ, 2 ≤ m → ∃ n : ℕ, a n = m := by
  sorry

end OMA.S_oeis_a379260
