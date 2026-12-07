import TDLean.Millennium.BSDQTheta1
import TDLean.Millennium.BSDQMellin
import TDLean.Millennium.BSDQTable

/-!
# Quartic twists: the completed `L`-function of `y² = x³ − Dx` is entire, for every `D ≠ 0`,
choice-free

With `p = pQ D = 2|D|`, `N = 4p = 8|D|`, the weight table `TQ D` on `(ℤ/N)²` (`BSDQTable`) has
lattice coefficients `cUP N (TQ D) n = thetaCoeffQ D n = aₙ(W_D)` (`cUP_TQ`, `QT.aN_WD`). The
two-table theta transformation (`PhiU_feq`, no Gauss-sum hypothesis) gives `ThetaFE2` with dual
weights `κ_{kl} = kap (N − 1) (TQ D) k l` and dual coefficient sequences `csI p k l`, and the Mellin
fold (`LamQ_continuation`) gives

    Λ_D(w) = I_{a}(w) + Σ_{k,l<N} κ_{kl} I^{(2p)}_{csI p k l}(2 − w)

* entire (holomorphic on every disk),
* equal to `e^{−w(lB − log p)} Γ(w) Σ_{n≥1} aₙ(W_D) n^{−w}` on `Re w > 3`
  (the Dirichlet series `LB` of `thetaCoeffQ D`, whose coefficients are `aₙ(W_D)`).

**`L_WD_cont`** packages: coefficients `= CF.aN (WD D)`, `Λ_D` entire, and the Mellin identity.
No functional equation `Λ_D(2 − w) = ε Λ_D(w)` is claimed: that would need the dual table to be
proportional to the original one (a Gauss-sum identity for `χ_D`), which is not proved here.
-/

namespace TDLean.Millennium.BSD.QTh

open TDLean.Constructive TDLean.Constructive.Cx Q MCx

theorem pQ_pos {D : ℤ} (hD0 : D ≠ 0) : 0 < QT.pQ D := by
  have := Int.natAbs_pos.mpr hD0
  show 0 < 2 * D.natAbs
  omega

/-- `aₙ(W_D)` is `O(n)`: `|thetaCoeffQ D n| ≤ 6n`. -/
theorem tcQ_bd {D : ℤ} (hD0 : D ≠ 0) : CBd (QT.thetaCoeffQ D) 6 := fun m => by
  rw [← QT.cUP_TQ D hD0 (m + 1)]
  exact cUP_lin (by have := pQ_pos hD0; omega) (fun r _ s _ => QT.TQ_bd D r s) (m + 1)

/-- The dual weights `κ_{kl}` of `Λ_D`. -/
def kapD (D : ℤ) : Nat → Nat → Cx := kap (4 * QT.pQ D - 1) (QT.TQ D)

/-- **The completed `L`-function of `y² = x³ − Dx`**. -/
def LamD (D : ℤ) (hD0 : D ≠ 0) (w : Cx) : Cx :=
  LamQ (QT.pQ D) (QT.thetaCoeffQ D) (tcQ_bd hD0) (4 * QT.pQ D) (kapD D) (csI (QT.pQ D))
    (fun k l => csI_bd (QT.pQ D) k l (pQ_pos hD0)) w

/-- **The theta transformation of `ψ_D`** (two-table form). -/
theorem thetaFE_D (D : ℤ) (hD0 : D ≠ 0) :
    ThetaFE2 (QT.pQ D) (QT.thetaCoeffQ D) (tcQ_bd hD0) (4 * QT.pQ D) (kapD D) (csI (QT.pQ D))
      (fun k l => csI_bd (QT.pQ D) k l (pQ_pos hD0)) := by
  have hp := pQ_pos hD0
  have hP : 4 * QT.pQ D = (4 * QT.pQ D - 1) + 1 := by omega
  intro u
  have h := PhiU_feq (p := QT.pQ D) (P := 4 * QT.pQ D - 1) hp hP
    (U := QT.TQ D) (fun r _ s _ => QT.TQ_bd D r s) (c := QT.thetaCoeffQ D)
    (fun m => (QT.cUP_TQ D hD0 (m + 1)).symm) (tcQ_bd hD0) u
  rw [← hP] at h
  exact h

/-- **`L(y² = x³ − Dx, s)`: coefficients, entire continuation, Mellin identity**, for every
`D ≠ 0`, choice-free. -/
theorem L_WD_cont (D : ℤ) (hD0 : D ≠ 0) :
    (∀ m, QT.thetaCoeffQ D (m + 1) = CF.aN (QT.WD D) (m + 1)) ∧
    (∀ S : Nat, HoloOn (Ball S) (fun w _ => LamD D hD0 w)) ∧
    ∀ {j S : Nat} {w : Cx} (hσ : SigB j w) (hS : R.Le (norm w) (R.ofQ (mq S))),
      Eqv (LamD D hD0 w)
        ((exp (-(w * ofR (lB + -R.lnat (QT.pQ D - 1)))) * Gam 1 S w (zstripB hσ) hS) *
          LB (QT.thetaCoeffQ D) (tcQ_bd hD0) hσ) :=
  ⟨fun m => (QT.aN_WD D hD0 (m + 1) (Nat.succ_pos m)).symm,
    LamQ_continuation _ _ _ _ _ _ _ (thetaFE_D D hD0)⟩

theorem LamD_respects (D : ℤ) (hD0 : D ≠ 0) {z w : Cx} (e : Eqv z w) :
    Eqv (LamD D hD0 z) (LamD D hD0 w) :=
  LamQ_respects _ _ _ _ _ _ _ e

end TDLean.Millennium.BSD.QTh

/-- info: 'TDLean.Millennium.BSD.QTh.thetaFE_D' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.QTh.thetaFE_D

/-- info: 'TDLean.Millennium.BSD.QTh.L_WD_cont' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.QTh.L_WD_cont

/-- info: 'TDLean.Millennium.BSD.QTh.LamD_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.QTh.LamD_respects
