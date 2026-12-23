# Erdős Problem 864: the √2 upper bound in Lean


A Lean 4 proof that every `A ⊆ {1, …, N}` with at most one repeated sum satisfies
`|A| ≤ (1 + o(1)) √2 √N`. [Erdős Problem 864](https://www.erdosproblems.com/864) (Erdős and
Freud) asks whether `|A| ≤ (1 + o(1)) (2/√3) √N`; this repository does **not** prove that. The
conjectured constant `2/√3` is not reached, and the problem stays open.

The statement, `Erdos864.erdos_864.variants.upper_bound`, is
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/f7c94ead8e854bbbda427bf4d1238d3a6074a66a/FormalConjectures/ErdosProblems/864.lean)
`Erdos864.erdos_864` (commit `f7c94ead`) with the constant `2 / Real.sqrt 3` replaced by
`Real.sqrt 2`, over the upstream definitions `sumRepresentations` and `HasAtMostOneRepeatedSum`
(copied verbatim). formal-conjectures has no declaration of this name.

**Source of the argument.** The √2 bound is due to Desmond Weisenberg, in a
[comment on the erdosproblems.com forum](https://www.erdosproblems.com/forum/thread/864#post-75)
(11 August 2025): if `n` is the one repeated sum, then `A ∩ [1, n/2]` and `A ∩ (n/2, N]` are
each Sidon sets, so `|A| ≤ max_k h(k) + h(N - k) ≤ (√2 + o(1)) √N`, where `h` is the largest size
of a Sidon set. (The comment writes the second part as `A ∩ (n/2, n]`; it should be
`(n/2, N]`.) The same bound is also derived in the
[plasma-ai/erdos wiki](https://github.com/plasma-ai/erdos/blob/6a6a08b80e6d7e63f10fdddbd408e008b3c73be4/wiki/research/erdos_864/established_bounds.md)
(`M(N) ≤ √(2N) + O(N^{1/4})`). The mathematics is not ours.

For the Sidon step the proof uses Lindström's bound (Lindström, J. Combin. Theory 6 (1969)),
proved here in the form `|A| ≤ (m+1)/2 + √((1 + 1/m) D)` for a Sidon set of diameter at most `D`
and every `m ≥ 1`. A Lean proof of Lindström's bound already exists: the
[Palomar entry](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-29-000061&version=1)
linked from formal-conjectures `erdos_30.variants.lindstrom`. This repository does not use it.

What this repository adds is narrow: a Lean proof of the √2 upper bound, packaged for Palomar.
It is the first Lean proof of that bound we could find.

## Related Lean work

- [Palomar PALOMAR-2026-11-29-000061](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-29-000061&version=1):
  Lindström's bound `h(N) ≤ N^{1/2} + N^{1/4} + 1` (`erdos_30.variants.lindstrom`). Not used.
- [laughingbear/erdos-sidon-constructions-lean](https://github.com/laughingbear/erdos-sidon-constructions-lean):
  the Erdős-Freud lower bound `erdos_864.variants.lower_bound`, the opposite direction.

No code is shared with either.

| statement | proof here |
|---|---|
| `Erdos864.erdos_864.variants.upper_bound` | `Erdos864Sqrt2Proof.erdos_864_upper_sqrt_two'` (`Erdos864Sqrt2Lean/Basic.lean`) |

## Layout

- `Challenge.lean`: the definitions copied verbatim from formal-conjectures and the statement
  (with `sorry`).
- `Solution.lean`: the same statement, proved.
- `Erdos864Sqrt2Lean/Defs.lean`: the same definitions as `Challenge.lean`.
- `Erdos864Sqrt2Lean/Basic.lean`: the proof (Weisenberg's split, Lindström's bound, the estimate).
- `comparator.json`, `formalization.yaml`, `upstream-check.json`.

## Build and check

Requirements: [elan](https://github.com/leanprover/elan) (the toolchain is pinned in
`lean-toolchain`: Lean v4.36.0, Mathlib v4.36.0), Python 3, and `bwrap` for Comparator.

```sh
lake exe cache get
lake build
python3 scripts/check-lean-sources.py     # module headers, <= 10,000 lines per file
./scripts/verify-comparator.sh            # Solution proves exactly the Challenge statement
ruby scripts/validate-formalization.rb    # formalization.yaml (needs Ruby)
```

Check against formal-conjectures (definitions, statement and axioms):

```sh
git clone https://github.com/google-deepmind/formal-conjectures fc
git -C fc checkout f7c94ead8e854bbbda427bf4d1238d3a6074a66a
(cd fc && lake exe cache get && lake build FormalConjectures.ErdosProblems.«864»)
python3 scripts/check_upstream.py fc
```

`check_upstream.py` compiles the proof module inside the formal-conjectures checkout with this
repository's copy of the definitions replaced by the upstream file. It checks by `rfl` that
`type_of% @Erdos864.erdos_864` is the statement with constant `2 / Real.sqrt 3`, that the proof
has the same statement with constant `Real.sqrt 2`, and `#print axioms`.

## Verification output

See `VERIFICATION.md`.

## AI use

All Lean code in this repository was written by Claude Opus 5.5 agents in Claude Code. A
deterministic gate (compile, forbidden-token scan, `#print axioms`, statement match against
formal-conjectures) accepted each file; no model judged its own output. Agreement of
the statements with formal-conjectures was checked mechanically; Jingze Liu reviewed the proof
repository and the verification results but did not audit the statements line by line by hand,
and is responsible for this repository. Details are in `formalization.yaml`.

## Licence

Apache-2.0. The copied definitions and the statement they are taken from are from
formal-conjectures (Apache-2.0, The Formal Conjectures Authors).

To submit to Palomar, use the [submission form](https://submit.palomar-registry.org/).
