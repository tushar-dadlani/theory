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
| `Canon.lean` | Thinning at any depth (`thin`), generation lemmas (`gen_var`, `gen_app`, `gen_lam`, `gen_sp`); in System F a type convertible to a normal term is that term (`conv_sh_nf`); **`nat_canonical`**: a β-normal closed term of type `Nat` is a numeral `λX f x. fⁿ x` or `λX f. f` (the η-short `1`, not β-convertible to `1̄`, `etaOne_ne_one`); **`nat_counts`**, `count_unique`: every such term acts as `Fⁿ x` for exactly one `n` |
| `Eta.lean` | η and βη-conversion (`EStep`, `ConvE`); βη is not Church–Rosser on annotated terms (`annot_not_cr`, Nederpelt: `λx:*. (λy:□. y) x`); on terms with erased annotations β and η commute (`be_comm`), η is subcommutative (`eta_local`), and by Hindley–Rosen **`cr_er`**: βη-confluence; `convE_join`: βη-convertible terms have erasures with a common reduct; **`convE_num_inj`**: distinct numerals are not βη-convertible; **`nat_exact`**: a β-normal closed term of type `Nat` is βη-convertible to `n̄` for exactly one `n`; **`nat_canonical_bn`**, `cnum_bn`, `cnum_inj`: the βη-normal closed terms of type `Nat` are exactly `cnum n` (`λX f. f` for `1`, `n̄` otherwise), one for each `n` |
| `Subred.lean` | The substitution lemma for any PTS at any depth of the context (`der_subst`); **`subred`**: subject reduction for System F (Π-injectivity from Church–Rosser; types are normal and never step); **`typed_nf`**: a typed term with no β-step is β-normal; `SN` (strong normalisation, an inductive predicate) and `sn_nf`; canonicity for strongly normalising closed terms of type `Nat` (`nat_sn_canonical`, `nat_sn_exact`) |
| `Sn.lean` | **Strong normalisation of System F** (Girard) by reducibility candidates: `Cand` (CR1–CR3), the interpretation `interp` of types (an arrow is a function space, `Π X : *. B` the intersection over all candidates, an impredicative quantifier over `Tm → Prop`), `interp_cand`, `interp_lift`, `interp_inst`, `interp_mask`; parallel substitution `sub`; **`fund`**: the fundamental theorem; **`lam2_sn`**: every typed term in any context is strongly normalising; `lam2_wn`: it reduces to a β-normal term of its type; **`nat_all_canonical`**, **`nat_all_exact`**: every closed term of type `Nat` is β-convertible to a numeral or `λX f. f`, and βη-convertible to `n̄` for exactly one `n` |
| `Frege.lean` | Induction made internal: `lamP2` (System F plus families `Nat → *`: rules `(*,*)`, `(□,*)`, `(*,□)`), containing `lam2` (`der_mono`, `lam2_le`); Frege–Dedekind numbers `Ind n = Π P : Nat → *. P 0 → (Π m. P m → P (S m)) → P n`; **`indPrin_check`**: the induction principle `Π P. P 0 → (Π m. P m → P (S m)) → Π n. Ind n → P n` is a closed term, checked by the kernel-run checker; `ind0_check`, `indS_check`, **`num_ind`**: every numeral is inductive; **`addZero_check`**: `Π n. Ind n → add n 0 = n` (Leibniz) proved inside `λP2` by induction, while `add x 0` and `x` are not β-convertible (`addZero_not_conv`) |
| `LamP2.lean` | **`lamP2_consistent`**: `λP2` has no closed term of `⊥`, so its internal induction is not vacuous; a truth-value model that forgets term dependencies (`evP`), with classes of constructors and kinds (`CK`); types of `λP2` are not normal, so conversion goes through `ck_par` (a parallel step keeps class and value) and Church–Rosser (`ck_conv`); `lamP2_main` |
| `SnP2.lean` | **`lamP2_sn`**: strong normalisation of `λP2`, for every typed term, type, family and kind in any context; the candidates of `Sn.lean` with an interpretation `ip` that forgets term dependencies as `evP` does (`T a` is `T`, `λx:A. T` is `T`, `Π X : K. B` ranges over the candidate of the kind `K` and all candidates for `X`); `ip_cand`, `ip_lift`, `ip_inst`, `ip_mask`; **`ip_conv`**: convertible classified types have the same candidate (through `ck_par` and Church–Rosser); **`fundP`**: the fundamental theorem |
| `Leibniz.lean` | **`subred_ctx`**: subject reduction for every PTS, for a step in the subject or in the context (`pi_inj`: Π-injectivity; `gen_pi`; `der_ty`: correctness of types); **`leibniz_neq`**: for distinct closed normal `a`, `b`, no closed term of `λP2` has type `Π Q : Nat → *. Q a → Q b` (normal form by `lamP2_sn`, kept typed by `subred_pts_star`; a normal `c : Q b` under `x : Q a` can only be `x`); **`zero_ne_one`**, `num_neq`: `λP2` does not prove `0 = 1`, nor `m = n` for `m ≠ n`; `Eq_db`: this is `Fr.Eq` of `Frege.lean` |
| `NatSyn.lean` | Terms with a primitive `nat`, `zero`, `succ` and the dependent recursor `nrec P a f n` (namespace `PN`); ι-rules `nrec P a f zero → a`, `nrec P a f (succ n) → f n (nrec P a f n)`; the de Bruijn lemmas with the new cases; parallel βι-reduction, the complete development and the triangle; **`conv_join`**: Church–Rosser for βι; **`num_inj`**: distinct numerals `succⁿ zero` are not convertible |
| `NatTy.lean` | Typing with `nat : *`, `zero`, `succ` and the recursor rule (`P : nat → *`, `a : P zero`, `f : Π m. P m → P (succ m)`, `n : nat` give `nrec P a f n : P n`); a βι-checker, **`infer_sound`**, **`checks_sound`**; `lamPN`: `λP2` with this `nat` |
| `NatInd.lean` | Induction for every number: **`ind_check`**: `Π P : nat → *. P 0 → (Π m. P m → P (S m)) → Π n : nat. P n` is a closed term; **`indAll_check`**: `Π n : nat. Ind n`, which `Frege.lean` cannot have for Church numerals; `add` by recursion (`add_check`) and **`add_conv`**: `add m̄ n̄` converts to `m + n` for all `m`, `n`; **`addZero_check`**: `Π n : nat. add n 0 = n` (Leibniz) by internal induction, with no hypothesis on `n`; all checks run in the kernel |
| `NatCons.lean` | **`lamPN_consistent`**: `λP2` with `nat` has no closed term of `⊥`; the model of `LamP2.lean` with `nat` a constructor of value `true` and `zero`, `succ`, `nrec` terms (forgotten); ι-steps act on terms, so `ck_par` keeps class and value; **`internal_induction`**: the induction principle and `Π n : nat. Ind n` are derivable, `⊥` is not |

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

## Numbers from types, and what the type does not give

`Numerals.lean` and `Canon.lean` take nothing as a number by assumption: `Nat` is a System F type, a number is a
term the checker gives that type, and `nat_canonical` shows the type means exactly the counts (up to one
η-variant; with η, `nat_exact` and `nat_canonical_bn` make it exact: one βη-class, and one βη-normal form, per `n`). With strong normalisation (`lam2_sn`) and subject reduction (`subred`) this holds for every closed term of type `Nat`, normal or not (`nat_all_exact`). Counting (`succ`, `add`, `mul`) comes with the type; order (`leq`) is a separate definition checked
against it. Induction does not come with the type: for Church numerals, `P 0 → (∀ n, P n → P (succ n)) → ∀ n, P n`
is not provable inside System F (or the Calculus of Constructions; Geuvers 2001, cited from memory). Here
induction is used only in the meta-theory (Lean's `Nat`, e.g. `num_typed`, `iter_pred`); inside the object system
it would have to be added as a rule, as Lean does with inductive types. `Frege.lean` makes it internal the other way, by definition: in `λP2` a number is a term `n` with a proof of `Ind n` (every property closed under `0` and `S` holds of `n`), and induction is then a closed term of the system; `num_ind` shows every numeral qualifies, `LamP2.lean` shows the system is consistent, and `Leibniz.lean` that it does not prove `0 = 1`. The cost: `Π n : Nat. Ind n` is not provable, so the proof of `Ind n` travels with `n`. `NatInd.lean` removes the cost the way Lean does, by a rule: a primitive `nat` with a dependent recursor makes induction a closed term for every `n` (`ind_check`, `indAll_check`, `addZero_check`), and `NatCons.lean` shows the extended system consistent.

## Limits

* Consistency is proved only for System F (`lam2`), a system much weaker than Lean, by a
  two-valued model. By Gödel's second theorem no such proof exists inside Lean for a system as
  strong as Lean itself.
* The model of `λP2` forgets terms, so it shows `⊥` unprovable but cannot refute `0 = 1`; that needs strong normalisation (`lamP2_sn`) and subject reduction, which give `zero_ne_one`. It is a fact about `λP2`, proved in Lean: `λP2` cannot prove `0 ≠ 1` itself (there is no large elimination).
* Strong normalisation is proved for System F (`lam2_sn`) and `λP2` (`lamP2_sn`) only, not yet for `λP2` with `nat` (`lamPN`), whose consistency comes from the truth-value model; so `0 ≠ 1` is not yet proved for `lamPN`. Each stronger system (e.g. the Calculus of
  Constructions) needs its own proof. By Gödel's second theorem no such proof exists inside Lean for a system as
  strong as Lean itself.
* The checker is incomplete by design (fuel, bounded normalisation); it is used only to produce
  derivations, and no theorem depends on its completeness.
* Axioms: `propext` and `Quot.sound` (from `simp` and `omega`); no `Classical.choice`.
