/-
Copyright 2026 Jingze Liu. Released under the Apache License, Version 2.0
(see the LICENSE file).
-/
module

public import Mathlib

/-!
# Erdős Problem 864: the upper bound `√2`

The definitions below are verbatim copies of `sumRepresentations` and `HasAtMostOneRepeatedSum`
in formal-conjectures `FormalConjectures/ErdosProblems/864.lean` at commit
`f7c94ead8e854bbbda427bf4d1238d3a6074a66a`. The theorem `erdos_864.variants.upper_bound` is the
statement of `erdos_864` there with the constant `2 / Real.sqrt 3` replaced by `Real.sqrt 2`; it
is not a formal-conjectures declaration. Reference: <https://www.erdosproblems.com/864>.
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

/--
Every $A\subseteq \{1,\ldots,N\}$ with at most one $n$ having more than one representation
$n = a + b$ ($a \leq b \in A$) satisfies $|A| \leq (1+o(1))\sqrt{2}\,N^{1/2}$: for every
$\varepsilon > 0$ and all large $N$, $|A| \leq (1+\varepsilon)\sqrt{2}\,N^{1/2}$.

This is `erdos_864` of formal-conjectures with $2/\sqrt{3}$ replaced by $\sqrt{2}$. The bound is
due to D. Weisenberg (comment on erdosproblems.com/864, 11 August 2025).
-/
theorem erdos_864.variants.upper_bound :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ A ⊆ Finset.Icc 1 N,
      HasAtMostOneRepeatedSum A →
        (#A : ℝ) ≤ (1 + ε) * Real.sqrt 2 * Real.sqrt (N : ℝ) := by
  sorry

end Erdos864
