import Mathlib

open PowerSeries
open scoped BigOperators

def wishpool_target_prop : Prop :=
  let geom (d : ℕ) : PowerSeries ℤ :=
    PowerSeries.mk fun t => if d ∣ t then 1 else 0
  let cTrunc (k n : ℕ) : PowerSeries ℤ :=
    ∑ j ∈ Finset.range (n + 1), X ^ (2 * j + 1) *
      ∏ i ∈ Finset.range (n + 1),
        ((1 - X ^ (2 * j + 2 + 2 * i)) * (1 - X ^ (2 * j + 2 * k + 2 * i)) *
          geom (2 * j + 1 + 2 * i) ^ 2)
  ∀ k n : ℕ, 0 ≤ PowerSeries.coeff n (cTrunc k n)
