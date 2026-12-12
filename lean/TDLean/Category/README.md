# TDLean.Category — what `category-topos/` actually contains

A port of the content of `category-topos/` (19 Rocq files). Every headline is axiom-guarded
in `TDLean/Audit/CategoryWave1.lean` (tier L1 or better). The disposition of every file is in
`docs/migration/wave_packages_category_higher.md`.

**What this is not.** No Rocq file in the directory instantiates a category, a functor, a
lawful monad beyond `rfl`, a limit or a topos. `CategoryInterval.v`'s `Category` record is
never instantiated; the "categories" of `FormalCategory.v`/`ComputationCategory.v` are the
monoid of functions on one type; "Ω" is `Prop` with funext and propext; no pullback square is
ever stated. So there is nothing to identify with mathlib's `CategoryTheory`. What there is:
Lawvere and Cantor, a two-dimensional cylindric algebra on grids, and a list of axioms, five
of them inconsistent or false.

| Module | Rocq | Content |
|---|---|---|
| `Lawvere` | `CategoryInterval.v`, `SelfReferentialTopos.v`, `TriadicToposArithmetic.v`, `triadic_predicate_algebra.v` | Lawvere's fixed-point theorem, Cantor; no element of a nontrivial Heyting algebra is its own negation, so no three-valued "Ω" here is a truth-value object; the wheel mod 30; the triadic "lattice" is two `max`es on different chains, and its admitted absorption laws are false; `SelfReferentialTopos`'s admitted lemmas are false |
| `Cylindric` | `CylindricAlgebra.v`, `CategoryExtension.v`, `SecondOrderExtension.v` | `Set (U × U)` is a 2-dimensional cylindric algebra; Rocq's bounded C2 fails out of bounds; `d4_compose` is not associative; the rotation moves the diagonal; the transpose swaps `c0`, `c1`; **`pullback_c1_naturality` and `bridge_completeness` (Admitted) proved** |
| `FormalTower` | `FormalCategory.v`, `Limit.v`, `Limit2.v`, `DiffFunctor.v`, `SOL.v`, `CapsuleCorrespondence.v` | **`godel_sentence` inconsistent**; `finite_kernel_halts` proved; **the `G` axioms of `Limit.v` inconsistent**; the DiffFunctor monoid laws derivable and its soundness axiom degenerate; `confirmed_iff_explains` false; `unanimous_agreement` proved |

## Rocq statements found false or inconsistent

| Rocq | Status | Lean |
|---|---|---|
| `FormalCategory.v:239 Axiom godel_sentence` | **inconsistent** | `FormalTower.godel_sentence_inconsistent` |
| `Limit.v:306–315` (`G_in_01`, `G_is_limit`, `G_not_formal`) | **inconsistent** | `FormalTower.limit_axioms_inconsistent` |
| `triadic_predicate_algebra.v:84, :89` (Admitted) | **false** | `Lawvere.absorption_false` |
| `SelfReferentialTopos.v:350, :496, :581` (Admitted / capstone) | **false** | `Lawvere.map_is_endo_false`, `fwd_bwd_cancel_false` |
| `SOL.v:101 confirmed_iff_explains` (Admitted) | **false** | `FormalTower.confirmed_iff_explains_false` |
| `CylindricAlgebra.v` header "C0–C7 hold" | C2 **false** off the grid | `Cylindric.bounded_C2_false` |
| `CategoryExtension.v` "group structure", "D₄ acts by automorphisms" | **false** | `Cylindric.d4_compose_not_assoc`, `rot90_moves_diagonal` |
| `TriadicToposArithmetic.v:123` "IS a subobject classifier" | **false** | `Lawvere.om_not_not_heyting` |
| `DiffFunctor.v:160 sound_diff_preserves_layer` | degenerate (sound diffs are identities) | `FormalTower.sound_diffs_trivial` |
