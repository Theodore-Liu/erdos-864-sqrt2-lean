/-
Copyright 2026 Jingze Liu. Released under the Apache License, Version 2.0
(see the LICENSE file).
-/
module

public import Erdos864Sqrt2Lean

/-!
# Erdős Problem 864, upper bound `√2`: proof

Comparator checks that the theorem has the same statement as in `Challenge.lean`.
-/

@[expose] public section

open Filter
open scoped Finset

namespace Erdos864

theorem erdos_864.variants.upper_bound :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ A ⊆ Finset.Icc 1 N,
      HasAtMostOneRepeatedSum A →
        (#A : ℝ) ≤ (1 + ε) * Real.sqrt 2 * Real.sqrt (N : ℝ) :=
  Erdos864Sqrt2Proof.erdos_864_upper_sqrt_two'

end Erdos864
