import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.HahnSeries.Summable

open scoped BigOperators

/-- OEIS A391810, revision 39, Formula (4). -/
def wishpool_target_prop : Prop :=
  let monomial (j : ℤ) : LaurentSeries ℚ := HahnSeries.single j 1
  let rowEntry (n k : ℕ) : ℚ :=
    ∑ᶠ j : ℤ, (monomial j * (1 - monomial j) ^ ((n : ℤ) + j)).coeff (-(k : ℤ))
  ∀ n : ℕ, 2 ≤ n →
    (∑ k ∈ Finset.range (((n + 1) / 2)^2 + 1), (k : ℚ)^2 * rowEntry n k) =
      ((-(2 * (n : ℤ) - 5) : ℤ) : ℚ)
