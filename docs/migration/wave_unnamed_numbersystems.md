# Unnamed-results wave: `number-systems/` and `crypto/`

Phase 2 of the Coq migration (brief: every Coq Theorem/Lemma/Corollary/Proposition/Fact/Remark
not named by a Lean `ORACLE:` line gets a checked or recorded outcome). This write-up covers
`number-systems/` (480 results) and `crypto/` (76 results). Material for one summary section of
`lean/LEDGER.md`.

* Modules: `lean/TDLean/NumberTheory/CoqCover{1,2,3,4}.lean` (namespaces
  `TDLean.NumberTheory.CoqCover<N>`). 1–3 are `number-systems/`, 4 is `crypto/`.
  * CoqCover1: `BitwiseArbitraryInt.v`, `BigIntArith.v`, `NaturalNumbersPyramid.v` (core Lean,
    no mathlib; the LSB-first `list bool` library is transcribed definition by definition).
  * CoqCover2: `arithmetic_field_conjecture.v`, `NaturalField.v`, `div_mod_field.v`,
    `QInterval.v`, `RInterval.v`, `LinAlgInterval.v`.
  * CoqCover3: the remaining sixteen `number-systems/` files.
* Guards: `lean/TDLean/Audit/NumberTheoryCover{1,2,3,4}.lean`, registered in `lean/TDLean.lean`
  together with the four CoqCover modules. Every new theorem has a `#print axioms` guard.
  Tier: L1 at most (`propext`, `Classical.choice`, `Quot.sound` or fewer). CoqCover1 (bit lists)
  is entirely choice-free; CoqCover4 (`crypto/`) uses mathlib's `Nat.minFac` and is L1; the ℚ/ℝ
  sections of CoqCover2/3 use mathlib's ordered fields and therefore `Classical.choice`, like all
  of mathlib's `ℝ`. Some `omega`-proved ℕ lemmas in CoqCover2's `AFC` section also pick up
  `Classical.choice` through `omega`; they could be made choice-free by isolating the `omega`
  steps, which was not done. No `sorry`, `axiom`, `opaque`, `unsafe` or `native_decide`.
* Records: `docs/migration/dispositions/{number-systems,crypto}.tsv`, one row per result
  (`file, line, coq_name, VERDICT, lean_decl_or_reason`). Every (file, line, name) row of the
  unnamed list appears exactly once (480/480 and 76/76, checked at merge time; no mismatches).

## Verdict counts

| directory | COVERED | TABLE | PORTED | FALSE | DUPLICATE | NOT-PORTED | total |
|---|---|---|---|---|---|---|---|
| number-systems | 98 | 85 | 236 | 9 | 29 | 23 | 480 |
| crypto | 34 | 9 | 0 | 1 | 3 | 29 | 76 |
| **total** | 132 | 94 | 236 | 10 | 32 | 52 | 556 |

Per file (number-systems): BigIntArith 23 COVERED / 3 TABLE / 12 PORTED / 3 FALSE / 1 NOT-PORTED;
BitwiseArbitraryInt 3/5/33/0/0/7 (COVERED/TABLE/PORTED/FALSE/DUP/NOT-PORTED);
NaturalNumbersPyramid 0/32/10/0/0/1; arithmetic_field_conjecture 3/0/30/0/0/0;
NaturalField 0/4/22/0/1/2; div_mod_field 3/14/9/0/2/0; QInterval 13/5/7/0/0/0;
RInterval 12/0/12/0/3/0; LinAlgInterval 8/0/24/0/1/0; FieldInverse 0/0/0/0/22/0;
BezoutIdempotents 15 COVERED; OneCompositionalRing 7 PORTED; MetricInvariantRings 0/0/4/3/0/1;
set_field_closure 2/3/7/3/0/0; tdfloat_ieee_resolution 8/5/1/0/0/1; tdfloat_dot_encoding 3/3/3;
CyclomaticIdempotents 1/9/0/0/0/1; UnitInvariantBound 0/2/6; GeometryInterval 1/0/19;
NatInterval 19 PORTED; IntervalEquiv 2 PORTED; BinarySearchOfMath 9 PORTED;
octree_canonical_encoding 3 COVERED / 2 NOT-PORTED; nat_as_gen_obj 3 NOT-PORTED;
octonion_kernel_octree 4 NOT-PORTED.

Per file (crypto): triadic_semiprime_factorizer 20 COVERED / 4 TABLE / 2 NOT-PORTED;
triadic_sqrt_factor 9 COVERED / 1 FALSE / 1 NOT-PORTED; PrimeFactorizationTriadic 3 COVERED /
5 TABLE / 2 NOT-PORTED; triadic_factorizer_classical 2 COVERED / 2 DUP / 1 NOT-PORTED;
RSA 1 DUP / 5 NOT-PORTED; triadic_sha256_break 12 NOT-PORTED; triadic_sha256_analysis 3 NOT-PORTED;
EigenMerkle 3 NOT-PORTED.

## `crypto/` contains no cryptography

Confirms LEDGER §3.5. The genuine mathematics is elementary number theory: trial division
(= `Nat.minFac`), square/divisibility identities, integer square roots, a mod-3/mod-2 residue
classification, and a 3-element "triadic phase" monoid `{F, I, N}` with `N·N = I`.

* `RSA.v`: the tower theorems (`FACTORING_WITNESS_EXISTS`, `ALL_FACTORS_RESOLVED`,
  `NO_HIDDEN_FACTORS`, `RSA_THEORETICAL`) restate definitions of the trivial
  `TowerConstruction` tower (`tower_limit.kernel := fun _ => False`). `composite_has_factor`
  and its verbatim duplicate `RSA_DECIDABLE` are bounded excluded middle proved by `classic`:
  the ∀-branch is the negation of the ∃-branch. Nothing about factoring.
* `triadic_sha256_break.v`: all 12 results only change a phase tag on values of
  `SHA256_val`, an uninterpreted `Parameter`. "Collisions", "preimage space doubled",
  `simultaneous_fta_break` are re-taggings of the same value. NOT-PORTED, with that reason.
  `triadic_sha256_analysis.v : phantom_requires_mult_structure` is Admitted and contradicts the
  break file's own lemmas.
* `triadic_sqrt_factor.v : sqrt_3step_correct` is FALSE: `n = 27` gives `(5, 5)`
  (`CoqCover4.sqrt_3step_correct_false`). `three_step_bound` is trivially true with 0 steps
  (`(p*q)^2` is already a perfect square); the Admitted Coq proof aims at a stronger bound the
  statement never requires.

## `number-systems/`: new false results (9 FALSE rows)

* `BigIntArith.v`: `sub_bits_via_twos_complement`, `sub_uses_n_strand` and
  `div_step_remainder_bound` (all Admitted) are FALSE (`CoqCover1.*_false`). The last fails at
  the first step of a long division: partial remainder 1, next bit 1, divisor 1 gives
  remainder 1. Also: `sub_bits_nat` is not subtraction (`1 − 0` evaluates to `0`,
  `subBitsNat_one_zero`), and `compare_bits_lsb_first` does not compare values on non-trimmed
  lists (`compareBits_not_value`).
* `MetricInvariantRings.v`: `cyclic_dist_rotation_invariant` (counterexample `n=2, a=0, b=3`),
  `torus_dist_rotation_invariant` and the capstone `METRIC_INVARIANT_THREE_RINGS_MODEL_SPHERE`
  are FALSE as stated (truncated subtraction on unreduced inputs). The true reduced-coordinate
  versions are proved.
* `set_field_closure.v`: `fermat_maps_to_diagonal`, `fermat_is_unit`,
  `fermat_permanently_diagonal` are FALSE at `n = 0` (`F_0 = 3`); true for `n ≥ 1`, proved
  (`*_of_pos`).

## `number-systems/`: Admitted/Aborted results proved, real mathematics ported

* `BigIntArith.v : sub_self_zero` (Admitted, "requires a careful MSB-drop lemma") is TRUE:
  `a + twos_complement a` is always the list `0…01` (`add_twosComplement_self`).
* `BigIntArith.v : big_mul_pos`: Rocq never proves that it multiplies; `mulAux_value` does.
* `OneCompositionalRing.v`: the translation invariance of the prime-structured metrics is proved
  from the corrected, reduced-input `CyclicDistance.cyclic_dist_shift_invariant`, without the
  Admitted, FALSE `cyclic_dist_shift_invariant` Rocq relies on. Rocq's `p_prime`/`q_prime`/
  `r_prime` and coprimality axioms are not needed.
* `tdfloat_ieee_resolution.v : ieee_add_not_associative` (Admitted) follows from the file's own
  two rounding axioms, taken as hypotheses on an arbitrary `fl`.
* `BinarySearchOfMath.v : midpoint_is_dyadic` (Aborted) is proved.
* `arithmetic_field_conjecture.v`: the "conjecture" `AFC_I` is a theorem: primes `> 3` are
  `≡ 1, 5, 7, 11 (mod 12)` and that residue set is closed under multiplication. All 33 results
  true; ported.
* `RInterval.v : Axiom Q_dense_in_R` is true; `Q_dense_in_interval` is proved from mathlib's
  `exists_rat_btwn`.
* `QInterval.v` / `RInterval.v` / `LinAlgInterval.v` (facts about `(0,1]` over ℚ and ℝ) are
  entirely true and ported, contrary to LEDGER §3.5's suggestion. The only other axioms are
  `classic_q`/`classic_r` (excluded middle, used only for `P ∪ Pᶜ = univ`). Several headlines
  restate each other (`axiom_justified` = `interval_predicates_eq_derived`, …; DUPLICATE rows).
* `div_mod_field.v`: division with remainder by 2 and 8 read off `n mod 6` and `n mod 72`; all
  true (`omega`).
* `BezoutIdempotents.v`: the CRT idempotents of `ℤ/pq`, restated from
  `NumberTheory.CRTIdempotents` (where Rocq's two assumed modular inverses are constructed).

## Overclaims and non-ports

* `NaturalField.v`: the "field" is `ℤ/1 × ℤ/2 × ℤ/3 ≅ ℤ/6`, not a field; its lemmas are finite
  checks, ported by case analysis. `conat_bisim_refl`/`conat_bisim_sym` (bisimulation on the
  coinductive `CoNat`) are not ported: Lean has no coinductive `Prop`.
* `NaturalNumbersPyramid.v`: the "square observer" `cell_of` does not determine `n mod 6`
  (`cell_of 0 = cell_of 2`), though the file says the square reads the full CRT position; the
  symbol `sym_of` does carry it.
* `FieldInverse.v` is byte-identical to `ai-ml/FieldDerivedClassifier.v`: all 22 rows DUPLICATE.
* NOT-PORTED (23 rows), each with its reason in the TSV: `library_closure_*` (7, `∃ c, c = f a`),
  `spec_mod2_is_field_parity` (conclusions `True`), `octonion_kernel_octree.v` (`7 = 7`, a norm
  defined as the constant 1, no octonion multiplication), `octree_canonical_encoding.v`
  (`True`, `2^3 = 8`), `nat_as_gen_obj.v` (rests on `Axiom zero_witness`, inhabiting a type
  empty in the set model), `tdfloat_add_is_exact` and `discrete_sphere_embeds_isometrically`
  (restated definitions), `diagonal_self_intersection` (`x ≥ 0` on ℕ), `square_has_four_cells`,
  and the two CoNat bisimulation lemmas.
