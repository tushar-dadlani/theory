# TDLean.PureReal — toward the reals with no axioms

The constructive reals in `TDLean/Constructive` use no `Classical.choice`, but they use `propext`
and `Quot.sound`. They do not come from the definitions, which already carry their witnesses as
data and use equality as a relation. They come from the integers and from tactics: every core
`Int` lemma uses `propext` (even `Int.add_comm`), and the rational laws are proved with Mathlib's
`ring`. This directory rebuilds the slice that Factor wave 5 (e from multiplicative flows) needs,
with **no axioms at all**. The plan (R1–R8) is in the session memory; status below.

| Wave | Module | Content | Status |
|---|---|---|---|
| R2a | `NatRing` | `nring`: semiring identities on `Nat` by normal forms (sorted monomial lists over the axiom-free exponent vectors), soundness proved once, a reifying tactic | **done** |
| R1 | `Int` | `Z` = pairs `(p, n)` read `p − n`; `Eqv` (decidable equivalence), `+ − ×`, congruence, order (`≤` from a witness `c` with `b = a + c`), `ℕ` inside, `natAbs` | **done** |
| R2b | `ZRing` | `zring`: integer identities translated to `Nat` ones (each atom becomes its two parts), and the ring laws of `Z` | **done** |
| R2c | `PRing` | **`pring`**: normal forms directly over `Z` with signed canonical coefficients; sound up to `Z.Eqv` | **done** |
| R2 bench | `RingBench` | the 21 integer identities behind `Rat.lean`'s `ring` calls, all by `pring` | **done**: 0.35 s kernel time in total (the translating `zring` needed > 10 min, from the `2^k` blow-up of degree-`k` monomials) |
| R3–R8 | — | rationals, reals, exp, derivatives, flows, bridge | planned |

The tactics are meta-code: only the proof terms they build (`nring_sound … rfl ρ`,
`pring_sound … rfl σ`) reach the kernel, which recomputes the normal-form check.

Pitfalls (each brings in `propext`): `omega`, `simp`, `ring`, every `Int` lemma, `Nat.mul_assoc`,
`Nat.pow_one`, `Nat.succ_ne_zero`, `rw` with an `↔` lemma, overlapping `match` patterns.
