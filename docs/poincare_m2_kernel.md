# Poincaré M2: a choice-free kernel for combinatorial 3-manifolds

**Status (2026-12-05):** milestone M2 of `docs/poincare_scoping.md` (§1, §6), landed as
`lean/TDLean/Topology3D/` plus `lean/TDLean/Audit/Topology3DGuards.lean`. Everything is choice-free:
165 `#guard_msgs` axiom guards, each at most `[propext, Quot.sound]`. No `sorry`, `axiom`, `opaque`,
`unsafe` or `native_decide`. The kernel imports only Lean core (no mathlib).

**This does not prove the Poincaré conjecture or any case of it.** It states the combinatorial form
choice-free, builds the checkers that M3 certificates will feed, and checks them on three examples.

**Merge note:** `lean/lakefile.toml` builds by glob, and `TDLean.Topology3D.+` is not in the globs yet.
Add `"TDLean.Topology3D.+"` at merge, and register `TDLean.Audit.Topology3DGuards` in
`lean/TDLean.lean`. Until then the modules were compiled by explicit `lake env lean -o` calls in
dependency order (Complex, Closed, EdgePath, SC, SCComplete, Homology, Pachner, Statement), and the
guard file was built with `lake build TDLean.Audit.Topology3DGuards`.

## 1. The statement

```lean
def bdry4simplex : Cx := ⟨5, [[0,1,2,3], [0,1,2,4], [0,1,3,4], [0,2,3,4], [1,2,3,4]]⟩

def PoincareComb : Prop := ∀ T : Cx, Closed3 T → SC T → PLEquiv T bdry4simplex

def PoincareCombUpTo (N : Nat) : Prop :=
  ∀ T : Cx, T.facets.length ≤ N → Closed3 T → SC T → PLEquiv T bdry4simplex
```

- `Closed3 T := closed3 T = true` is a Boolean check, so it is Δ⁰₀.
- `SC T := ∃ W : SCWitness, checkSC T W = true` is Σ⁰₁.
- `PLEquiv` is the reflexive–transitive closure of single Pachner moves. It is Σ⁰₁ through `checkPL`.
- So `PoincareComb` is Π⁰₂, as in scoping §1.3. The Π⁰₁ form, with a Mijatović bound on the move count,
  is not stated. It needs a bound function, which is M5′.

Proved about the statement (`Statement.lean`):

| theorem | content |
|---|---|
| `poincareComb_iff_upTo` | `PoincareComb ↔ ∀ N, PoincareCombUpTo N` |
| `PoincareCombUpTo.mono` | monotone in `N` |
| `PoincareCombSem.toComb` | CP with `SCsem` (word-problem semantics) implies CP |
| `upTo_of_dichotomy` | if every closed `T` with `≤ N` tetrahedra has `PLEquiv T ∂Δ⁴ ∨ ¬SC T`, then `PoincareCombUpTo N` (the shape of M3) |
| `dichotomy_of_checkPL`, `dichotomy_of_h1z2`, `dichotomy_of_permRep` | each kind of certificate gives one side of that dichotomy |

## 2. Definitions chosen

### Complexes (`Complex.lean`, 310 lines)
- `structure Cx where n : Nat; facets : List (List Nat)`: vertices `0 … n-1`, facets are strictly
  increasing lists. Faces are implicit.
- Faces come from `subs k` (the `k`-sublists), and `faces`, `edges`, `triangles` deduplicate with
  `dedupL`. Also `verts`, `star v`, `link v`, and `degree s` (the number of facets containing `s`).
- Membership, subset, equality and sorting are hand-rolled on `List Nat`: `memN`, `subN`, `eqL`,
  `memL`, `sortN`, `sortL`, `lexLe`.
- Each Boolean test has a reflection lemma: `memN_iff`, `subN_iff`, `eqL_iff`, `memL_iff`, `mem_dedupL`,
  `mem_faces`, `mem_link`, `mem_star`, `mem_rangeL`, `wellFormed_facet`, ….

### The closed-3-manifold check (`Closed.lean`, 231 lines)
- `connectedOn es vs` grows a tree from the first vertex. `findCross` picks the first edge with exactly
  one endpoint visited, so the search is deterministic and needs no choice.
  - Soundness: `connectedOn_sound` gives `Reach es r v` for every listed vertex, where `Reach` is
    inductive edge-path reachability.
- `closedSurface K` checks four things:
  - the facets are increasing triples, with no repeats;
  - every edge lies in exactly 2 triangles;
  - every vertex link (a graph) is connected, so with the edge condition it is a single cycle;
  - `K` is connected.
- `sphere2 K := closedSurface K && V + F == E + 2`, i.e. `χ = 2`.
  - The M1 2-D pilot (`TDLean/Topology2D/`, not merged) proves that a closed connected surface with
    χ = 2 is a combinatorial sphere. Until it is connected, `sphere2` is the definition of the link
    condition.
- `closed3 T` checks four things:
  - `wellFormed T 3`;
  - every triangle has degree 2;
  - `sphere2 (T.link v)` holds for every `v < n`, so every vertex is used;
  - `connectedOn T.edges (rangeL n)`.
- `closed3_sound : Closed3 T → Closed3Spec T` unpacks the check into propositions: facet shape,
  triangle degree 2, each link satisfies `ClosedSurfaceSpec` with `euler2 = 2`, and `Reach T.edges 0 v`
  for all `v < n`.

### The edge-path presentation (`EdgePath.lean`, 192 lines)
- Words are `List Int`: the letter `i+1` is `gᵢ`, and `-(i+1)` is its inverse.
- The semantics is defined inductively. `Step R` is either a free reduction `u x x⁻¹ v → u v` or a
  relator insertion `u v → u r v`. `Equiv R` is the equivalence relation `Step R` generates.
  - Proved: `congr_mul`, `mul`, `mul_inv`, `conj_rel`, `conj_relInv`.
- `freeRed` is a stack-based free reduction. `freeRed_equiv : Equiv R w (freeRed w)`.
- The spanning tree `Cx.tree` is `growTree` run from vertex 0.
  - Generators (`genEdges`) are the edges not in the tree, in edge order.
  - Each triangle `a<b<c` gives the relator `e(ab) e(bc) e(ac)⁻¹`, with tree edges deleted.
  - `Cx.pres : Pres := ⟨#genEdges, triangles.map triRel⟩`.

### SC as a witness (`SC.lean`, 394 lines; `SCComplete.lean`, 229 lines)
- `SCWitness := List (List (Word × Nat × Bool))`. For each generator it lists conjugated relators
  `(w, j, ε)`, meaning `w r_j^{±1} w⁻¹`.
- `checkSC` checks the witness: the product of each list freely reduces to `gᵢ`.
- **Soundness** (`checkSC_sound`): a checked witness gives `SCsem T.pres := ∀ i < ngen, Equiv R (gen i) []`.
- **Completeness** (`SC_iff_SCsem : SC T ↔ SCsem T.pres`). The Σ⁰₁ witness loses nothing relative to
  the inductive semantics. The proof has two parts:
  - `freeRed` is a complete invariant of free equality (`free_iff_freeRed`). This uses a reduced-stack
    fold, and one cancellation does not change the result.
  - Every derivation yields a product of conjugates (`equiv_cert`), by induction on `Equiv`.
- **`¬SC` certificates** (`PermRep`): each generator gets a permutation of `0 … m-1` and a claimed
  inverse.
  - `check` verifies three things: the inverses, that every relator acts trivially, and that some
    generator acts nontrivially.
  - `permRep_not_SC : ρ.check T.pres = true → ¬ SC T`.
  - This is the M3 refutation format: `ℤ/k`, or `A₅` for the Poincaré homology sphere.
- Witness search is computational and unverified, because its output is checked anyway:
  - `naiveWitness` handles the case where each generator is a single relator, as for `∂Δ⁴`;
  - `greedyWitness` solves one relator with a single unknown letter at a time:
    `x = (u⁻¹ r u)·u⁻¹v⁻¹`.

### Homology (`Homology.lean`, 442 lines)
- ℤ/2 linear algebra on `List Bool`, with `xor` as addition. No `ZMod`.
- `par φ w` is the mod-2 pairing of a word with `φ ∈ (ℤ/2)^gens`. It is invariant under `Equiv` when
  `φ` kills every relator (`par_equiv`).
- `H1Z2Nonzero P := ∃ φ, φ.length = ngen ∧ nz φ ∧ cocycle φ P.rels`, i.e. a nonzero homomorphism to ℤ/2.
- `hasNZ` eliminates column by column: pick a pivot row, eliminate, recurse. `hasNZ_iff` proves it
  correct in both directions (true iff there is a nonzero null vector).
- `h1z2Zero P := !hasNZ …`.
  - `h1z2Zero_iff : h1z2Zero P = false ↔ H1Z2Nonzero P`.
  - `SC_h1z2Zero : SC T → h1z2Zero T.pres = true`: SC ⇒ the abelianisation mod 2 is trivial.
  - `not_SC_of_h1z2`.
- `betti1Z2 T = E − rank ∂₁ − rank ∂₂` is the simplicial Betti number, and `presBetti1Z2` is the
  presentation's.
  - Both are computational only. The examples check that they agree.
  - That they agree in general (Hurewicz mod 2, via tree contraction) is **not proved** here.
- `nullVec` and `z2Cert` turn a null vector into a ℤ/2 `PermRep` certificate.

### Pachner moves (`Pachner.lean`, 147 lines)
- The moves:
  - `Move.m14 t`: the new vertex is `n`;
  - `m41 q`: removes vertex `n-1`, which keeps the vertex set contiguous;
  - `m23 f d e`;
  - `m32 [d,e] f`;
  - `swap i j`: relabelling;
  - `sort`.
- `applyMove` checks each move's combinatorial preconditions and returns the canonical form
  (`canon`: each facet sorted, then the facet list lex-sorted).
- `PLStep T T' := ∃ m, applyMove m T = some T'`.
- `PLEquiv` is an inductive reflexive–transitive closure. `PLEquiv.trans` is proved.
- `checkPL T ms U` runs the moves and compares. `checkPL_sound` is proved.

## 3. Examples (all `decide +kernel`, `Statement.lean`)

| complex | facts |
|---|---|
| `∂Δ⁴` (5 tets) | `Closed3`; SC with `naiveWitness` (6 generators); `h1z2Zero = true`; `betti1Z2 = 0` |
| `subdiv13`: `∂Δ⁴` after 1–4, 2–3, 1–4, 2–3 (13 tets, 7 vertices) | `checkPL ∂Δ⁴ [4 moves] subdiv13`; `Closed3`; SC with `greedyWitness` (14 generators); `checkPL subdiv13 [3–2, 4–1, 3–2, 4–1] ∂Δ⁴`, hence `PLEquiv subdiv13 ∂Δ⁴` |
| `s2xs1 = ∂Δ³ × C₃`, staircase prisms (36 tets, 12 vertices) | `Closed3`; `h1z2Zero = false` (37 generators, 72 relators); `betti1Z2 = presBetti1Z2 = 1`; `¬SC` twice: by `not_SC_of_h1z2`, and by an explicit ℤ/2 `PermRep` certificate (`z2Cert`) |

The whole of `Statement.lean` elaborates in about 15 s and 1.4 GB.

## 4. Where choice tried to enter, and how it was avoided

- **`Finset`/`Fintype`/`decide` on `Fintype`.** Never used. Everything is `List` with structural
  recursion. The search loops (tree growth, greedy witness) use fuel, so the kernel reduces them.
- **mathlib.** Not imported at all. Core `List`/`Nat`/`Int`/`Bool` lemmas were enough.
- **`beq_self_eq_true` leaks `Classical.choice`.** This is new: `(x == x) = true` for `Int` or
  `List Int` through `beq_self_eq_true`, and also a bare `simp`, depend on choice. Fix: `beqSelf x :=
  beq_iff_eq.2 rfl` (`SCComplete.lean`). `beq_iff_eq` and `eq_of_beq` are clean.
- **`simp at h` on a length mismatch leaks.** Closing `h : [].length = (a :: l).length` with
  `simp at h` leaks (new). `Nat.noConfusion h` is clean. Also clean: `simpa using h` for
  `(a::l).length = (b::m).length ⊢ l.length = m.length`, and `Nat.succ.inj h`.
- **Bool case analysis.** Done with `cases b <;> rfl` and `revert h; cases … <;> simp`, which were
  clean here. Every theorem was checked with `#print axioms`.
- **`omega`.** Used only on plain `Nat`/`Int` (in)equalities. No `↔` or `∃` goals, and no `∃`
  hypotheses in context at the call.
- **`by_cases`.** Used only on decidable `Int` equality and order and on `Bool` equations.

## 5. Line counts

| file | lines |
|---|---|
| `Topology3D/Complex.lean` | 310 |
| `Topology3D/Closed.lean` | 231 |
| `Topology3D/EdgePath.lean` | 192 |
| `Topology3D/SC.lean` | 394 |
| `Topology3D/SCComplete.lean` | 229 |
| `Topology3D/Homology.lean` | 442 |
| `Topology3D/Pachner.lean` | 147 |
| `Topology3D/Statement.lean` | 139 |
| **kernel total** | **2 084** |
| `Audit/Topology3DGuards.lean` (165 guards) | 685 |

This is below the 4–8 kloc estimate. The list-only design keeps proofs short, and the large items in
§6 (and the deferred items in §7) are not done.

## 6. What M3 ("Poincaré up to n tetrahedra by certificate") needs next

1. **Relabelling invariance**, which is the main missing lemma. `PoincareCombUpTo N` quantifies over
   all labelled complexes. M3 can enumerate only up to isomorphism, so it needs two things:
   - `Closed3`, `SC` and `PLEquiv` are invariant under vertex permutations (and facet reordering).
     `PLEquiv` already has `swap`/`sort` moves, but the invariance of `closed3` and of the edge-path
     group (a different spanning tree gives an isomorphic group) is not proved.
     - The cheapest route may be to prove `SC T ↔ SC (relabel T)` by transporting witnesses through a
       map of presentations (Tietze moves for a change of tree).
   - An enumeration of canonical representatives with a completeness proof: every closed `T` with
     `≤ N` facets is isomorphic to a listed one. Alternatively, reduce to a decidable search over
     labelled complexes with `n ≤ 4N`. That is finite but large; it is fine for `N ≤ 6` or so.
2. **Certificates generated offline.** Pachner sequences to `∂Δ⁴` would come from a simplicial
   (not pseudo-simplicial) bistellar search, e.g. Lutz's BISTELLAR or Regina's `simplify` restricted to
   simplicial moves [unc]. `¬SC` certificates would be `PermRep`s; `h1z2Zero = false` covers
   ℤ/2-homology. Lens spaces with odd order need ℤ/k `PermRep`s, and homology spheres need `A₅`-type
   ones. `greedyWitness` is not needed for M3, since the `SC` side comes as a hypothesis.
3. **Kernel cost.** `closed3` on 36 tets plus the ℤ/2 elimination on 37×72 takes seconds. A census with
   thousands of complexes should split certificates across declarations (memory note: the kernel keeps
   intermediate values per declaration).
4. **Optional strengthenings.**
   - Prove `betti1Z2 = presBetti1Z2` (Hurewicz mod 2 by tree contraction), so homology certificates
     can be stated simplicially.
   - Completeness of `connectedOn` (so that `Closed3Spec → Closed3`).
   - A ℤ-homology Smith normal form, with a proof that `SC ⇒ H₁(T; ℤ) = 0`. Only the ℤ/2 version is
     done; ℤ/k quotients are covered by `PermRep`.
5. **Connect M1.** Replace the `χ = 2` link condition by M1's theorem that a closed connected surface
   with `χ = 2` is PL-homeomorphic to `∂Δ³`. `sphere2` is already exactly the hypothesis shape M1 needs.

## 7. Not done (deliberately deferred)

- Pachner moves preserving `Closed3` (true, and a large case analysis).
- Smith normal form over ℤ.
- A lens space example. No small simplicial lens space triangulation was at hand. Equivariant
  quotients of joins of cycles are not simplicial without subdivision. `S² × S¹` fills the "closed
  with `H₁ ≠ 0`" role.
- The Π⁰₁ form of CP (needs Mijatović's bound, M5′).
