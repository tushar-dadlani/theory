/-
  TDLean.Constructive.CxTabSplit -- **the table check of the polynomial model from stored moments.**

  `tabOK ps tab tol` checks `B_ρ(P_b − T) ≤ tol` for the degree-40 polynomial `P_b = pratCoef ps 40`, whose
  coefficients are built from the moment sums `Σ (6j+3)^k f(piece j)` over the 2000 pieces. As one kernel call it
  evaluates all 41 degrees × 6 sums × 2000 pieces at once, which no longer fits under an 8 GB cap. Here the
  moments are stored in a table `M` (`pratCoefM`), each moment sum is checked by its own kernel call
  (`Cx.momT_lit`), `P_b = pratCoefM M 40` follows degree by degree (`Cx.pratCoef_stepM`), and the final check runs
  on the table (`Cx.tabOK_ofM`). The same split as the PureReal tower's `C.tabOK_ofM` (CXiCover).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxXiPoly

namespace TDLean.Constructive

open Q

namespace Cx

/-- One term of `P_b` from given moments `(M₀, M₁, M₂)`. -/
abbrev termPm (k : Nat) (m : CQ × CQ × CQ) : List CQ :=
  zerosP k (cx3 (tm (mq 1) k) qW2 qW3 m.1 m.2.1 m.2.2)

/-- The three stored moments of degree `k`. -/
abbrev momT (k : Nat) (ps : List PD) : CQ × CQ × CQ := (mq0 k ps, mq1 k ps, mq2 k ps)

theorem termP_eqM (k : Nat) (ps : List PD) : termP k ps = termPm k (momT k ps) := rfl

/-- **`P_b` from a moment table** `M k`, `k ≤ K`. -/
def pratCoefM (M : Nat → CQ × CQ × CQ) : Nat → List CQ
  | 0 => termPm 0 (M 0)
  | K + 1 => addP (pratCoefM M K) (termPm (K + 1) (M (K + 1)))

theorem pratCoef_zeroM {ps : List PD} {M : Nat → CQ × CQ × CQ} (hm : momT 0 ps = M 0) :
    pratCoef ps 0 = pratCoefM M 0 := by
  show termP 0 ps = termPm 0 (M 0)
  rw [termP_eqM, hm]

theorem pratCoef_stepM {ps : List PD} {M : Nat → CQ × CQ × CQ} {K : Nat} (h : pratCoef ps K = pratCoefM M K)
    (hm : momT (K + 1) ps = M (K + 1)) : pratCoef ps (K + 1) = pratCoefM M (K + 1) := by
  show addP (pratCoef ps K) (termP (K + 1) ps) = addP (pratCoefM M K) (termPm (K + 1) (M (K + 1)))
  rw [h, termP_eqM, hm]

/-- The `k`-th entry of a moment table (zero past its end). -/
def nthM : List (CQ × CQ × CQ) → Nat → CQ × CQ × CQ
  | [], _ => (qc0, qc0, qc0)
  | a :: _, 0 => a
  | _ :: L, k + 1 => nthM L k

/-- **Stored moments** from six checked sums. -/
theorem momT_lit {k : Nat} {ps : List PD} {z0 z1 z2 z3 z4 z5 : Int}
    (h0 : decide (momS k (fun p => p.2.1.1) ps = z0) = true) (h1 : decide (momS k (fun p => p.2.1.2) ps = z1) = true)
    (h2 : decide (momS k (fun p => p.2.2.1.1) ps = z2) = true) (h3 : decide (momS k (fun p => p.2.2.1.2) ps = z3) = true)
    (h4 : decide (momS k (fun p => p.2.2.2.1) ps = z4) = true) (h5 : decide (momS k (fun p => p.2.2.2.2) ps = z5) = true) :
    momT k ps = ((momQ k z0, momQ k z1), (momQ k z2, momQ k z3), (momQ k z4, momQ k z5)) := by
  show ((momQ k (momS k (fun p => p.2.1.1) ps), momQ k (momS k (fun p => p.2.1.2) ps)),
    (momQ k (momS k (fun p => p.2.2.1.1) ps), momQ k (momS k (fun p => p.2.2.1.2) ps)),
    (momQ k (momS k (fun p => p.2.2.2.1) ps), momQ k (momS k (fun p => p.2.2.2.2) ps))) = _
  rw [of_decide_eq_true h0, of_decide_eq_true h1, of_decide_eq_true h2, of_decide_eq_true h3,
    of_decide_eq_true h4, of_decide_eq_true h5]

/-- **The table check from a moment table**: once `P_b = pratCoefM M 40` is established, the check runs on `M`. -/
theorem tabOK_ofM {ps : List PD} {M : Nat → CQ × CQ × CQ} {tab : List CQ} {tol : Q}
    (h : pratCoef ps 40 = pratCoefM M 40)
    (hc : decide (Q.Le (bndP rhoM (addP (pratCoefM M 40) (negP tab))) tol) = true) : tabOK ps tab tol = true := by
  unfold tabOK; rw [h]; exact hc

end Cx

end TDLean.Constructive
