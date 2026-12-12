# TDLean.Foundations — the honest core of `00-foundations/`

`00-foundations/` is the conceptual base of the repo: witnessing, observers, collapse, Gödelian
spaces. Of its 48 files, 204 `Axiom`/`Parameter` declarations and 72 admits, **none derives a
diagonal, fixed-point or incompleteness fact**; each is postulated. What those postulates are about
is a handful of short classical theorems, proved here; the axiom sets themselves are stated as
hypotheses (structures, never asserted) and refuted or shown vacuous. Guards:
`TDLean/Audit/FoundationsWave1.lean` (tier L1 or below; most are axiom-free). Write-up:
`docs/migration/wave_synthesis_ladder.md`.

| Module | Content |
|---|---|
| `Diagonal` | **Lawvere's fixed-point theorem** (not in mathlib) and its consequences: a reflexive type (`cascade_conservation.v` A3, `holonomy_conjecture.v` `DiagonalCondition`) is at most a point, so `holonomy_axiom_reduction.v`'s "unprovable" `Axiom ReflexiveType` is just `Unit`; naive comprehension (`triadic_set_theory.v`) is Russell; the diagonal sentence of a sound predicate is true and unprovable, of an explosive one false; retractions ⇔ surjections (refutes `GodelianSpace.v`'s `permanent_wall` once P ⊆ NP); idempotent range = fixed points; a boundary theorem is an `↔`; `A → B` is contractible iff `A` empty or `B` a point |
| `AxiomSets` | The axiom sets of `declared_contradiction.v` (inconsistent), `godelian_space.v` (every system inconsistent), `CollapseStability.v` (`consistent F_C` refutable), `collapse_axiom.v` (a collapse-founded system proves nothing), `ObserverInstability.v` (three axioms each prove `False`), `PhilosopherGap.v:322` (false) |
| `Tables` | `foldcollapse.v` (`the_law3` is `ℤ/3` with identity C; `gap_close_step` false), `collapse.v` (corrected), `closed_info_system.v` (false lemma), `WitnessLemma.v` (both admits true), `PoleCollapse.v` (closed form, convergence), golden-ratio facts, the Hopf map `S³ → S²`, `cas_core.v` (no injective finite hash) |
