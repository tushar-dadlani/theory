/-
  TDLean.Physics.ThreeBody -- `physics/TriadicThreeBody.v`: a seven-letter lookup table under
  three-body vocabulary, whose admitted capstone is false; plus the one conservation law of
  the actual (Newtonian) n-body problem, which the file never states.

  ORACLE: physics/TriadicThreeBody.v

  WHAT THE ROCQ FILE DOES. Bodies are letters of a 7-letter alphabet, "classification" is
  `n mod 3, n mod 2`, the "interaction table" is six lookups in a magma `compose`, "dynamics"
  is "table lookup, not integration". No position, mass, force or time evolution is defined.
  Banner: "ALL PROOFS CLOSED. ZERO Admitted." -- two results are Admitted.

  FINDINGS.
  * `:289 stable_cells_count` (Admitted) and the capstone `:463 TRIADIC_THREE_BODY_MASTER`
    (Admitted, item 7) are **false**: the 3×3 domain table has **four** `I_in` cells
    (`I∘I`, `I∘N`, `N∘I`, `N∘N`), not two; "stability probability = 2/9" is `4/9`
    (`stable_cells_count_false`, `stable_cells_count`). Both are closed statements, so
    each Admitted lemma is an inconsistent assumption.
  * `:62` "Direct transcription from sym7_compose ... Zero approximations" is **false**:
    `compose` differs from `sym7_compose` (`GHS.compose7`) at `(Map, F_in)` and
    `(Map, F_out)` (`compose_ne_compose7`, `compose_eq_compose7_off`).
  * `compose` is not associative (24 of 343 triples fail; `compose_not_assoc`), so "the
    resonance period is 2" (`N∘N∘N∘N`) is a bracketing-dependent lookup.
  * `stability_of` never returns `Resonant`, so `system_stability` never does either: the
    three `Resonant` branches are dead code (`system_stability_ne_resonant`).
  * Gauge invariance (`gauge_invariant_stability`, `gauge_invariant_table`) holds because no
    function reads the `gauge` field (not ported: definitional).
  * **Absent in Coq**: for Newtonian gravity on `n` bodies in any real inner-product space, the
    total internal force vanishes (`total_force_zero`), i.e. total momentum is conserved --
    the one first integral common to every three-body configuration.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import TDLean.Packages.GHS
import TDLean.Core.ListDecide

namespace TDLean.Physics.ThreeBody

open TDLean.Packages.GHS (Sym7 compose7)

-- choice-free enumeration for `decide` (TDLean.Core.ListDecide)
private instance : TDLean.Core.ListDecide.Enum Sym7 :=
  ⟨TDLean.Packages.GHS.Sym7.enumList, fun x =>
    List.mem_of_getElem? (TDLean.Packages.GHS.Sym7.enumList_getElem?_ctorIdx_eq x)⟩

/-- `TriadicThreeBody.v:67 compose`, verbatim (first match wins; F absorbs first). -/
def compose : Sym7 → Sym7 → Sym7
  | .Fin, _ => .Fin
  | _, .Fin => .Fin
  | .Fout, _ => .Fout
  | _, .Fout => .Fout
  | .Iin, .Iin => .Iin
  | .Nin, .Nin => .Iin
  | .Iout, .Iout => .Iout
  | .Nout, .Nout => .Iout
  | .Map, .Map => .Iin
  | .Map, .Iin => .Iout
  | .Map, .Nin => .Nout
  | .Map, .Iout => .Iin
  | .Map, .Nout => .Nin
  | _, _ => .Iin

/-- The flat 3×3 domain table of `stable_cells_count`, in its order. -/
def domainCells : List Sym7 :=
  [compose .Iin .Iin, compose .Iin .Nin, compose .Iin .Fin,
   compose .Nin .Iin, compose .Nin .Nin, compose .Nin .Fin,
   compose .Fin .Iin, compose .Fin .Nin, compose .Fin .Fin]

/-- **`stable_cells_count` and item 7 of `TRIADIC_THREE_BODY_MASTER` are false** (both
  Admitted): the number of `I_in` cells is not `2`.
  ORACLE: physics/TriadicThreeBody.v : stable_cells_count, TRIADIC_THREE_BODY_MASTER -/
theorem stable_cells_count_false : (domainCells.filter (· == .Iin)).length ≠ 2 := by decide

/-- **The true count is `4`** (`I∘I`, `I∘N`, `N∘I`, `N∘N`): "probability of stability" `4/9`.
  ORACLE: physics/TriadicThreeBody.v : stable_cells_count -/
theorem stable_cells_count : (domainCells.filter (· == .Iin)).length = 4 := by decide

/-- **`compose` is not `sym7_compose`**, contrary to "direct transcription ... zero
  approximations": they differ at `(Map, F_in)` and `(Map, F_out)`.
  ORACLE: physics/TriadicThreeBody.v : compose -/
theorem compose_ne_compose7 :
    compose .Map .Fin = .Fin ∧ compose7 .Map .Fin = .Fout ∧
    compose .Map .Fout = .Fout ∧ compose7 .Map .Fout = .Fin := by decide

section
-- choice-free `decide` over enumerated types (TDLean.Core.ListDecide, LEDGER §2)
attribute [local instance high] TDLean.Core.ListDecide.decForall
  TDLean.Core.ListDecide.decExists

/-- ... and those are the only two differences.
  ORACLE: physics/TriadicThreeBody.v : compose -/
theorem compose_eq_compose7_off :
    ∀ a b : Sym7, (a, b) ≠ (.Map, .Fin) → (a, b) ≠ (.Map, .Fout) → compose a b = compose7 a b := by
  decide

end

/-- **`compose` is not associative**: `(Map ∘ I_in) ∘ I_in = I_in` but
  `Map ∘ (I_in ∘ I_in) = I_out`.
  ORACLE: physics/TriadicThreeBody.v : resonance_period_is_2, compose -/
theorem compose_not_assoc :
    compose (compose .Map .Iin) .Iin ≠ compose .Map (compose .Iin .Iin) := by decide

/-- `TriadicThreeBody.v:154 Stability`. -/
inductive Stability | Stable | Resonant | Absorbed | Transient
  deriving DecidableEq

/-- `TriadicThreeBody.v:254 stability_of`. -/
def stabilityOf : Sym7 → Stability
  | .Iin | .Iout | .Map => .Stable
  | .Nin | .Nout => .Transient
  | .Fin | .Fout => .Absorbed

/-- `TriadicThreeBody.v:272 system_stability` on the three body letters (the `gauge` and
  `table` fields are not read). -/
def systemStability (a b c : Sym7) : Stability :=
  match stabilityOf a, stabilityOf b, stabilityOf c with
  | .Absorbed, _, _ => .Absorbed
  | _, .Absorbed, _ => .Absorbed
  | _, _, .Absorbed => .Absorbed
  | .Stable, .Stable, .Stable => .Stable
  | .Resonant, _, _ => .Resonant
  | _, .Resonant, _ => .Resonant
  | _, _, .Resonant => .Resonant
  | _, _, _ => .Transient

section
-- choice-free `decide` over enumerated types (TDLean.Core.ListDecide, LEDGER §2)
attribute [local instance high] TDLean.Core.ListDecide.decForall
  TDLean.Core.ListDecide.decExists

/-- **No system is ever classified `Resonant`**: `stabilityOf` never returns it, so the
  resonance branches of `system_stability` are dead. "Resonance" lives only in the separate
  predicate `is_resonance`.
  ORACLE: physics/TriadicThreeBody.v : gauge_invariant_stability, two_N_bodies_resonate -/
theorem system_stability_ne_resonant (a b c : Sym7) : systemStability a b c ≠ .Resonant := by
  revert a b c; decide

end

/-- `TriadicThreeBody.v:201 field_classify_body`. -/
def classify (n : ℕ) : Sym7 :=
  if n % 3 = 0 then .Fin else if n % 2 = 0 then .Iin else .Nin

/-- **Classification is total onto `{F_in, I_in, N_in}`** (confirmed-but-trivial), and each
  value occurs (`3 ↦ F_in`, `2 ↦ I_in`, `1 ↦ N_in`).
  ORACLE: physics/TriadicThreeBody.v : classify_total, classify_deterministic,
  not_all_times_equal, all_identity_is_closed, all_absorbing_is_closed -/
theorem classify_total (n : ℕ) :
    (classify n = .Fin ∨ classify n = .Iin ∨ classify n = .Nin) ∧
    classify 3 = .Fin ∧ classify 2 = .Iin ∧ classify 1 = .Nin := by
  refine ⟨?_, rfl, rfl, rfl⟩
  unfold classify
  split_ifs <;> simp

/-! ## The actual n-body problem: Newton's third law -/

section Newton

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

/-- The Newtonian gravitational force exerted on body `i` by body `j`
  (`G mᵢ mⱼ (xⱼ − xᵢ) / ‖xⱼ − xᵢ‖³`; it is `0` for `i = j`). -/
noncomputable def force (G : ℝ) (m : Fin n → ℝ) (x : Fin n → E) (i j : Fin n) : E :=
  (G * m i * m j / ‖x j - x i‖ ^ 3) • (x j - x i)

theorem force_antisymm (G : ℝ) (m : Fin n → ℝ) (x : Fin n → E) (i j : Fin n) :
    force G m x j i = -force G m x i j := by
  simp only [force]
  rw [norm_sub_rev (x i) (x j), ← smul_neg, neg_sub]
  congr 1
  ring

/-- **The total internal gravitational force on an `n`-body system vanishes**, for every
  configuration and all masses: `Σᵢ Σⱼ Fᵢⱼ = 0`. With Newton's second law this is
  conservation of total momentum, a genuine first integral of the three-body problem; the
  Rocq file has no positions, masses or forces at all.
  ORACLE: physics/TriadicThreeBody.v : TRIADIC_THREE_BODY_MASTER -/
theorem total_force_zero (G : ℝ) (m : Fin n → ℝ) (x : Fin n → E) :
    ∑ i, ∑ j, force G m x i j = 0 := by
  set S := ∑ i, ∑ j, force G m x i j with hS
  have h : S = -S := by
    conv_rhs => rw [hS, Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [force_antisymm]
  have h2 : (2 : ℝ) • S = 0 := by rw [two_smul]; nth_rewrite 2 [h]; exact add_neg_cancel S
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

end Newton

end TDLean.Physics.ThreeBody
