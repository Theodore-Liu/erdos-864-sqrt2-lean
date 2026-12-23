/-
Copyright 2026 Jingze Liu. Released under the Apache License, Version 2.0
(see the LICENSE file).
-/
module

public import Mathlib

/-!
# Definitions for Erdős Problem 864

The same text as the definitions part of `Challenge.lean`.
-/

@[expose] public section

/-! ## Definitions

Copied verbatim from google-deepmind/formal-conjectures at commit
`f7c94ead8e854bbbda427bf4d1238d3a6074a66a` (Apache-2.0, Copyright 2026 The Formal Conjectures
Authors): `sumRepresentations` and `HasAtMostOneRepeatedSum` from
`FormalConjectures/ErdosProblems/864.lean`.
-/

open Filter
open scoped Finset

namespace Erdos864

/-- The representations of $n$ as a sum $n = a + b$ with $a \leq b$ and $a, b \in A$, recorded as
the pairs $(a, b)$. The case $a = b$ is allowed. -/
def sumRepresentations (A : Finset ℕ) (n : ℕ) : Finset (ℕ × ℕ) :=
  {p ∈ A ×ˢ A | p.1 ≤ p.2 ∧ p.1 + p.2 = n}

/-- There is at most one $n$ with more than one representation $n = a + b$, where $a \leq b$ and
$a, b \in A$. That is, any two integers with more than one representation are equal.

Every Sidon set satisfies this condition, since then no $n$ has more than one representation. -/
def HasAtMostOneRepeatedSum (A : Finset ℕ) : Prop :=
  ∀ n m : ℕ, 1 < #(sumRepresentations A n) → 1 < #(sumRepresentations A m) → n = m

end Erdos864
