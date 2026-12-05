/-
  TDLean.Topology3D.Statement -- the combinatorial Poincaré conjecture, stated choice-free (M2 of
  docs/poincare_scoping.md, §1.1–1.3), with kernel-checked sanity examples.

      PoincareComb : ∀ T, Closed3 T → SC T → PLEquiv T bdry4simplex

  * `Closed3` is a decidable (Δ⁰₀) check (`Closed`); the vertex-link condition is "closed connected
    surface with χ = 2", which the 2-D pilot (M1) identifies with "combinatorial 2-sphere";
  * `SC T` is Σ⁰₁: a checked witness that every edge-path generator is a product of conjugated relators
    (`SC`), sound for the inductive word-problem semantics (`checkSC_sound`);
  * `PLEquiv` is Σ⁰₁: a finite sequence of Pachner moves (`Pachner`), checked by `checkPL`.
  So `PoincareComb` is Π⁰₂. `PoincareCombUpTo N` restricts to at most `N` tetrahedra; M3 proves it for
  small `N` from certificates via `upTo_of_dichotomy`.

  Examples (all by `decide +kernel`, no `native_decide`):
  * `∂Δ⁴` is closed, has an SC witness, `H₁(∂Δ⁴; ℤ/2) = 0`;
  * a 13-tetrahedron subdivision of `∂Δ⁴` (obtained by 1–4, 2–3, 1–4, 2–3) is closed, SC, and a
    3–2, 4–1, 3–2, 4–1 sequence takes it back to `∂Δ⁴`;
  * `S² × S¹` (36 tetrahedra, 12 vertices, the product of `∂Δ³` with a 3-cycle) is closed with
    `H₁(·; ℤ/2) ≠ 0`, hence not SC, also refuted by an explicit `ℤ/2` permutation certificate.
-/
import TDLean.Topology3D.Pachner

namespace TDLean.Topology3D

/-! ### The statement -/

/-- The boundary of the 4-simplex, the standard combinatorial 3-sphere. -/
def bdry4simplex : Cx := ⟨5, [[0, 1, 2, 3], [0, 1, 2, 4], [0, 1, 3, 4], [0, 2, 3, 4], [1, 2, 3, 4]]⟩

/-- **The combinatorial Poincaré conjecture** (CP): every closed, simply connected combinatorial
3-manifold is PL-homeomorphic (by Pachner moves) to `∂Δ⁴`. -/
def PoincareComb : Prop := ∀ T : Cx, Closed3 T → SC T → PLEquiv T bdry4simplex

/-- CP for complexes with at most `N` tetrahedra. -/
def PoincareCombUpTo (N : Nat) : Prop :=
  ∀ T : Cx, T.facets.length ≤ N → Closed3 T → SC T → PLEquiv T bdry4simplex

/-- CP with simple connectivity in the word-problem semantics (a priori stronger hypothesis-side
weakening; it implies `PoincareComb`). -/
def PoincareCombSem : Prop := ∀ T : Cx, Closed3 T → SCsem T.pres → PLEquiv T bdry4simplex

theorem poincareComb_iff_upTo : PoincareComb ↔ ∀ N, PoincareCombUpTo N :=
  ⟨fun h _ T _ hc hs => h T hc hs, fun h T hc hs => h T.facets.length T (Nat.le_refl _) hc hs⟩

theorem PoincareCombUpTo.mono {N M : Nat} (hNM : N ≤ M) (h : PoincareCombUpTo M) : PoincareCombUpTo N :=
  fun T hT hc hs => h T (Nat.le_trans hT hNM) hc hs

theorem PoincareCombSem.toComb (h : PoincareCombSem) : PoincareComb := fun T hc hs => h T hc hs.sem

/-- **The shape of M3.** A dichotomy for every closed complex with at most `N` tetrahedra — a Pachner
certificate to `∂Δ⁴`, or a refutation of `SC` (e.g. `H₁(·; ℤ/2) ≠ 0`, a finite permutation quotient) —
gives CP up to `N`. -/
theorem upTo_of_dichotomy (N : Nat)
    (h : ∀ T : Cx, T.facets.length ≤ N → Closed3 T → PLEquiv T bdry4simplex ∨ ¬ SC T) :
    PoincareCombUpTo N := by
  intro T hT hc hs
  cases h T hT hc with
  | inl hp => exact hp
  | inr hn => exact absurd hs hn

/-- The certificate-level form of the dichotomy, one complex at a time. -/
theorem dichotomy_of_checkPL (T : Cx) (ms : List Move) (h : checkPL T ms bdry4simplex = true) :
    PLEquiv T bdry4simplex ∨ ¬ SC T := Or.inl (checkPL_sound T ms bdry4simplex h)

theorem dichotomy_of_h1z2 (T : Cx) (h : h1z2Zero T.pres = false) :
    PLEquiv T bdry4simplex ∨ ¬ SC T := Or.inr (not_SC_of_h1z2 T h)

theorem dichotomy_of_permRep (T : Cx) (ρ : PermRep) (h : ρ.check T.pres = true) :
    PLEquiv T bdry4simplex ∨ ¬ SC T := Or.inr (permRep_not_SC T ρ h)

/-! ### `∂Δ⁴` -/

theorem bdry4simplex_closed : Closed3 bdry4simplex := by decide +kernel

theorem bdry4simplex_checkSC : checkSC bdry4simplex (naiveWitness bdry4simplex.pres) = true := by
  decide +kernel

theorem bdry4simplex_SC : SC bdry4simplex := ⟨_, bdry4simplex_checkSC⟩

theorem bdry4simplex_h1z2 : h1z2Zero bdry4simplex.pres = true := by decide +kernel

theorem bdry4simplex_betti1 : betti1Z2 bdry4simplex = 0 := by decide +kernel

theorem bdry4simplex_PL : PLEquiv bdry4simplex bdry4simplex := PLEquiv.refl _

/-! ### A subdivision of `∂Δ⁴` and a Pachner sequence back -/

/-- `∂Δ⁴` after the moves 1–4 on `0123`, 2–3 on `012 | 5 4`, 1–4 on `1245`, 2–3 on `124 | 6 3`. -/
def subdiv13 : Cx :=
  ⟨7, [[0, 1, 3, 4], [0, 1, 3, 5], [0, 1, 4, 5], [0, 2, 3, 4], [0, 2, 3, 5], [0, 2, 4, 5], [1, 2, 3, 5],
    [1, 2, 3, 6], [1, 2, 5, 6], [1, 3, 4, 6], [1, 4, 5, 6], [2, 3, 4, 6], [2, 4, 5, 6]]⟩

theorem subdiv13_from_bdry :
    checkPL bdry4simplex [.m14 [0, 1, 2, 3], .m23 [0, 1, 2] 5 4, .m14 [1, 2, 4, 5], .m23 [1, 2, 4] 6 3]
      subdiv13 = true := by decide +kernel

/-- The inverse sequence: 3–2, 4–1, 3–2, 4–1. -/
def subdiv13_moves : List Move := [.m32 [3, 6] [1, 2, 4], .m41 [1, 2, 4, 5], .m32 [4, 5] [0, 1, 2], .m41 [0, 1, 2, 3]]

theorem subdiv13_checkPL : checkPL subdiv13 subdiv13_moves bdry4simplex = true := by decide +kernel

theorem subdiv13_PL : PLEquiv subdiv13 bdry4simplex := checkPL_sound _ _ _ subdiv13_checkPL

theorem subdiv13_closed : Closed3 subdiv13 := by decide +kernel

theorem subdiv13_checkSC : checkSC subdiv13 (greedyWitness subdiv13.pres) = true := by decide +kernel

theorem subdiv13_SC : SC subdiv13 := ⟨_, subdiv13_checkSC⟩

/-- CP holds for `subdiv13` (an instance of the conclusion, with all three predicates checked). -/
theorem subdiv13_instance : Closed3 subdiv13 ∧ SC subdiv13 ∧ PLEquiv subdiv13 bdry4simplex :=
  ⟨subdiv13_closed, subdiv13_SC, subdiv13_PL⟩

/-! ### `S² × S¹`: closed, `H₁ ≠ 0`, not simply connected -/

/-- `∂Δ³ × C₃`: layers `4i + v` (`v < 4`, `i < 3`), each prism `Δ² × [i, i+1]` cut into three
tetrahedra by the staircase rule. -/
def s2xs1 : Cx :=
  ⟨12, [[0, 1, 2, 6], [0, 1, 2, 8], [0, 1, 3, 7], [0, 1, 3, 8], [0, 1, 5, 6], [0, 1, 5, 7], [0, 2, 3, 7],
    [0, 2, 3, 8], [0, 2, 6, 7], [0, 4, 5, 6], [0, 4, 5, 7], [0, 4, 6, 7], [1, 2, 3, 7], [1, 2, 3, 9],
    [1, 2, 6, 7], [1, 2, 8, 9], [1, 3, 8, 9], [1, 5, 6, 7], [2, 3, 8, 10], [2, 3, 9, 10], [2, 8, 9, 10],
    [3, 8, 9, 11], [3, 8, 10, 11], [3, 9, 10, 11], [4, 5, 6, 10], [4, 5, 7, 11], [4, 5, 9, 10],
    [4, 5, 9, 11], [4, 6, 7, 11], [4, 6, 10, 11], [4, 8, 9, 10], [4, 8, 9, 11], [4, 8, 10, 11],
    [5, 6, 7, 11], [5, 6, 10, 11], [5, 9, 10, 11]]⟩

theorem s2xs1_closed : Closed3 s2xs1 := by decide +kernel

theorem s2xs1_h1z2 : h1z2Zero s2xs1.pres = false := by decide +kernel

theorem s2xs1_betti1 : betti1Z2 s2xs1 = 1 ∧ presBetti1Z2 s2xs1.pres = 1 := by decide +kernel

theorem s2xs1_not_SC : ¬ SC s2xs1 := not_SC_of_h1z2 s2xs1 s2xs1_h1z2

theorem s2xs1_z2Cert : (z2Cert s2xs1.pres).check s2xs1.pres = true := by decide +kernel

theorem s2xs1_not_SC' : ¬ SC s2xs1 := permRep_not_SC s2xs1 _ s2xs1_z2Cert

end TDLean.Topology3D
