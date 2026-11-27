# TypeSys: one sound type system and one unsound one, in the same rules

Pure type systems (PTS) as object languages inside Lean. Every system shares one syntax, one
conversion relation (full untyped β-conversion) and one typing judgement `Der sp Γ t T`
(Barendregt's rules); a system is a `Spec`, its axioms and rules. Lean itself is never made
unsound: both systems are data, and the theorems are about their derivations.

| Module | What it proves |
|---|---|
| `Pts.lean` | Terms with de Bruijn indices, `lift`/`inst`, `Step`, `Conv`, `Spec`, `Der`; a type checker `infer` (fuel, bounded normaliser) and its soundness `infer_sound`, `checks_sound` (a kernel-evaluated check gives a derivation) |
| `Church.lean` | The de Bruijn lemmas (`lift_fuse`, `lift_comm`, `lift_inst`, `inst_inst`, …), parallel reduction, the complete development and the triangle; **`conv_join`**: Church–Rosser |
| `SystemF.lean` | `lam2` (System F: `* : □`, rules `(*,*)`, `(□,*)`) and `lamStar` (the same with `* : *`); the types of System F are normal, so convertible shapes are equal (`sh_conv`); a truth-value model; **`lam2_consistent`**: no closed term of `⊥ = Π P : *. P` |
| `Hurkens.lean` | Hurkens' paradox, written with named binders and compiled to de Bruijn form; **`lamStar_bot`**: `⊢ paradox : ⊥` in `lamStar`, by the checker run in the kernel; `lamStar_all`: every closed type is inhabited; **`one_axiom`**: the two systems differ only in the axiom of `*`, and exactly one of them proves `⊥` |
| `Defs.lean` | Definitions as a conservative extension: terms with constants `dc k`, typing with δ-conversion (`DerD`); derivable terms are well scoped (`der_scoped`), unfolding commutes with `lift`/`inst` and preserves conversion and derivations (`der_unf`); **`conservative`**: a judgement of the old language derivable with typed definitions is derivable without them, so `lam2` with any definitions stays consistent (`lam2_defs_consistent`); **`size_unf`**, **`promote_pays`**: unfolding adds `|b| − 1` per use, and a definition used `n` times shortens the proof exactly when `|b| < n·(|b| − 1)` |
| `Library.lean` | `KSys`: a Boolean kernel sound for label extensions; **`KSys.lib_sound`**: every entry of a library grown by admitting kernel-accepted pairs is in its label, whoever proposed it; `KSys.end_to_end`: plus a faithful label, it is in the intent; `ptsSys`, `pts_lib_sound`: the PTS checker as such a kernel; `lamStar_lib`: a sound kernel for an inconsistent system admits `⊢ paradox : ⊥` |
| `Numerals.lean` | Numbers from types: in System F a term is a number when the checker derives `⊢ t : Nat`, `Nat = Π X : *. (X → X) → X → X`; convertible normal forms are equal (`conv_nf`, by Church–Rosser), so distinct numerals are not convertible (`num_inj`); **`num_typed`**: every numeral `λX f x. fⁿ x` has type `Nat`; **`num_app`**: a numeral is its own iterator; `succ`, `add`, `mul`, `iszero`, `pred` (through pairs), `sub` and `leq`, each typed by the kernel-run checker, compute correctly for all inputs (`add_conv`, `mul_conv`, `pred_conv`, `sub_conv`, `leq_conv`); **`leq_decides`**: `leq m̄ n̄ : Bool` converts to `tt` exactly when `m ≤ n`. Order is a separate definition, not part of `Nat` |

## The point

`one_axiom` states, in one theorem, that soundness is a property of the rule set and not of the
checker or of the conversion relation: replacing `* : □` by `* : *` turns a consistent system
into one in which every closed type is inhabited.

`Defs.lean` and `Library.lean` check the core of *A Theory of Definition: Search, Verification,
and the Cost of Precision* (draft, Nov 2026) for pure type systems: Corollary 8.10 (definitions
change cost, not truth) as `conservative` beside `one_axiom` (an axiom changes truth), Proposition
7.4 with proof size as the cost (`promote_pays`), and Theorems 8.1 and 8.3 (`KSys.lib_sound`,
`KSys.end_to_end`). `lamStar_lib` separates the two trust conditions: a sound kernel guarantees
that entries are derivable, not that the rules are consistent.

## Limits

* Consistency is proved only for System F (`lam2`), a system much weaker than Lean, by a
  two-valued model. By Gödel's second theorem no such proof exists inside Lean for a system as
  strong as Lean itself.
* The checker is incomplete by design (fuel, bounded normalisation); it is used only to produce
  derivations, and no theorem depends on its completeness.
* Axioms: `propext` and `Quot.sound` (from `simp` and `omega`); no `Classical.choice`.
