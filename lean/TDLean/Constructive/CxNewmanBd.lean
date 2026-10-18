/-
  TDLean.Constructive.CxNewmanBd -- **explicit bounds for Newman's function** on the zero-free
  rectangle.

  On `|σ − 1| ≤ δ(T)`, `|t| ≤ T`: `‖η‖ ≤ etaB`, `‖η'‖ ≤ etaDB`, `‖s − 1‖ ≤ S + 1`,
  `‖1/(1 + (s−1)η)‖ ≤ 2(K(T)+1)`, `‖R‖ ≤ dlim`, `‖1/s‖ ≤ 4`, so
  **`‖g_θ‖ ≤ gThB T`** and **`‖g_ψ‖ ≤ gPsB T`** with explicit natural numbers
  (`Cx.gTheta_bd`, `Cx.gPsi_bd`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxNewmanG

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The bound of `Q = −ζ'/ζ − 1/(s−1)` on the rectangle. -/
def nQB (T : Nat) : Nat :=
  (etaB 1 (lineS T) + (lineS T + 1) * etaDB 1 (lineS T)) * (2 * (nK T + 1))

/-- The bound of `R` on `Re s ≥ 1/2 + 1/4`. -/
def nRB : Nat := 10 * (2 * (8 * 3 + 8)) + 10 * (2 * (8 * 3 + 8)) * (2 * 3 + 1 + 1) + 2

/-- **The bound of `g_θ`** on the rectangle. -/
def gThB (T : Nat) : Nat := (nQB T + nRB + 1) * (2 * (1 + 1))

/-- **The bound of `g_ψ`** on the rectangle. -/
def gPsB (T : Nat) : Nat := (nQB T + 1) * (2 * (1 + 1))

theorem nrect_sub1 {T : Nat} {s : Cx} (hs : NRect T s) :
    R.Le (norm (s + -ofR (R.ofQ 1))) (R.ofQ (mq (lineS T + 1))) :=
  bd_add (nrect_edom hs).2 (bd_neg one_le_mq1)

theorem nQ_bd {T : Nat} {s : Cx} (hs : NRect T s) : R.Le (norm (nQ T s hs)) (R.ofQ (mq (nQB T))) :=
  bd_neg (bd_mul (bd_add (eta_norm_le _ _) (bd_mul (nrect_sub1 hs) (etaD_norm_le _ _)))
    (inv_bdK ⟨nK T, nden_apart T s hs⟩ rfl))

theorem nRh_bd {T : Nat} {s : Cx} (hs : NRect T s) :
    R.Le (norm (Rh 3 s (nrect_rhalf hs))) (R.ofQ (mq nRB)) :=
  dlim_norm_le (rTh_bound (nrect_rhalf hs))

/-- **`‖g_θ(s−1)‖ ≤ gThB T`** on the rectangle. -/
theorem gTheta_bd {T : Nat} {s : Cx} (hs : NRect T s) :
    R.Le (norm (gTheta T s hs)) (R.ofQ (mq (gThB T))) :=
  bd_mul (bd_add (bd_add (nQ_bd hs) (bd_neg (nRh_bd hs))) (bd_neg one_le_mq1))
    (inv_bdK ⟨1, nrect_half hs⟩ rfl)

/-- **`‖g_ψ(s−1)‖ ≤ gPsB T`** on the rectangle. -/
theorem gPsi_bd {T : Nat} {s : Cx} (hs : NRect T s) :
    R.Le (norm (gPsi T s hs)) (R.ofQ (mq (gPsB T))) :=
  bd_mul (bd_add (nQ_bd hs) (bd_neg one_le_mq1)) (inv_bdK ⟨1, nrect_half hs⟩ rfl)

end Cx

end TDLean.Constructive
