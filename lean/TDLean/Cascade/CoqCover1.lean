/-
  TDLean.Cascade.CoqCover1 -- unnamed-results wave (agAB), cascade.

  The indicator vector `delta` of `cascade/Tower.v` and the unfolding equation of `cohb`.
  The other unnamed cascade results (`chk_aux_true`, `chk_aux_false`, `wf_supp_lt`,
  `wf_healthy`, `wf_cancer`) already exist in `TDLean.Cascade.Tower` / `.Observable` under
  their own names.

  Tier: L0 for `delta_self`/`delta_other`/`cohb_S` (no axioms expected beyond `propext`).
-/
import TDLean.Cascade.Tower

namespace TDLean.Cascade.CoqCover1

open TDLean.Cascade

/-- ORACLE (definition): cascade/Tower.v : delta. -/
def delta (g : ℕ) : Vec := fun i => if i = g then 1 else 0

/-- ORACLE: cascade/Tower.v : delta_self -/
theorem delta_self (g : ℕ) : delta g g = 1 := if_pos rfl

/-- ORACLE: cascade/Tower.v : delta_other -/
theorem delta_other {g i : ℕ} (h : i ≠ g) : delta g i = 0 := if_neg h

/-- ORACLE: cascade/Tower.v : cohb_S -/
theorem cohb_S (T : Tower) (l g : ℕ) :
    cohb T (l + 1) g =
      match T.br (l + 1) g with
      | none => false
      | some v => chkAux (cohb T l) v (T.size l) := rfl

end TDLean.Cascade.CoqCover1
