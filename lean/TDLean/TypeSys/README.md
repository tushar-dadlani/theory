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

## The point

`one_axiom` states, in one theorem, that soundness is a property of the rule set and not of the
checker or of the conversion relation: replacing `* : □` by `* : *` turns a consistent system
into one in which every closed type is inhabited.

## Limits

* Consistency is proved only for System F (`lam2`), a system much weaker than Lean, by a
  two-valued model. By Gödel's second theorem no such proof exists inside Lean for a system as
  strong as Lean itself.
* The checker is incomplete by design (fuel, bounded normalisation); it is used only to produce
  derivations, and no theorem depends on its completeness.
* Axioms: `propext` and `Quot.sound` (from `simp` and `omega`); no `Classical.choice`.
