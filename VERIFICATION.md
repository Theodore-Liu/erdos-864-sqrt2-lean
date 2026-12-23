# Verification output (2026-12-22, WSL2, Lean v4.36.0, Mathlib v4.36.0)

Commands from README.md, run on this repository's tree; formal-conjectures checkout at
`f7c94ead8e854bbbda427bf4d1238d3a6074a66a`.

```text
$ python3 scripts/check-lean-sources.py
$ wc -l (all .lean files)
    4 ./Erdos864Sqrt2Lean.lean
   28 ./Solution.lean
   60 ./Challenge.lean
   42 ./Erdos864Sqrt2Lean/Defs.lean
  416 ./Erdos864Sqrt2Lean/Basic.lean
  550 total
$ formalization.yaml against the formalization.yaml v0.4 JSON schema
schema errors: 0
$ lake build
warning: Challenge.lean:54:8: declaration uses `sorry`
Build completed successfully (18262 jobs).
$ ./scripts/verify-comparator.sh
con-ron kernel accepts the solution
nanoda kernel accepts the solution
Lean default kernel accepts the solution
Your solution is okay!
exit 0
$ python3 scripts/check_upstream.py <formal-conjectures>
formal-conjectures f7c94ead8e854bbbda427bf4d1238d3a6074a66a: clean
PASS Erdos864Sqrt2Lean/Basic.lean: rc=0
  #print axioms Erdos864Sqrt2Proof.erdos_864_upper_sqrt_two': [propext, Classical.choice, Quot.sound]
  checked: example : type_of% @Erdos864.erdos_864 = Erdos864Sqrt2Check.stmt (2 / Real.sqrt 3) := rfl
  checked: example : Erdos864Sqrt2Check.stmt (Real.sqrt 2) := @Erdos864Sqrt2Proof.erdos_864_upper_sqrt_two'
UPSTREAM CHECK PASS
```

`Erdos864Sqrt2Check.stmt c` is the statement of `erdos_864` with the constant `c` in place of
`2 / Real.sqrt 3`; its definition is in `upstream-check.json`.
