import TDLean.Millennium.BSDSXHecke
import TDLean.Millennium.BSDSCont

/-!
# Sextic twists, `D ≡ 16 (mod 64)`: the completed `L`-function of `y² + y = x³ + k` is entire,
for every `k`, choice-free

With `D = 16(4k + 1)`, `M = MS D = 18|D|`, `N = NS D = 8M`, the table `TG (chiX (4k + 1))` of the
Hecke character unramified at `2` (`BSDSXChar`, `BSDSXTable`) has lattice coefficients
`cUK 0 2 N TG (4m) = thetaG (chiX (4k + 1)) m = 2 aₘ(WX k)` (`cUK_TG`, `thetaX_eq_aN`) and
vanishes off `4ℕ`. The two-table theta transformation `PhiS_feq` (through `SXT.fe_aux`) gives
`ThetaFE3` at scales `2M`, `3M`, and the Mellin fold `LamS_continuation` gives `Λ_k`:

* entire (holomorphic on every disk),
* equal to `e^{−w(lB − log 2M)} Γ(w) Σ_{n≥1} 2aₙ(WX k) n^{−w}` on `Re w > 3`.

The modulus `N` is that of `E_D` (not the conductor): any multiple of the period works.
**`L_WX_cont`** packages coefficients, entireness and the Mellin identity.
-/

namespace TDLean.Millennium.BSD.SXT

open TDLean.Constructive TDLean.Constructive.Cx Q
open TDLean.Millennium.BSD.MCx TDLean.Millennium.BSD.QTh

/-- `D = 16(4k + 1)`. -/
abbrev DX (k : ℤ) : ℤ := 16 * (4 * k + 1)

theorem DX_ne (k : ℤ) : DX k ≠ 0 := by unfold DX; omega

/-- `2aₙ(WX k)` is `O(n)`: `|P(n)| ≤ 24n`. -/
theorem tX_bd (k : ℤ) : CBd (SX.thetaG (SX.chiX (4 * k + 1))) 24 := fun m => by
  rw [← SX.cUK_TG (SX.chiX_ok (4 * k + 1)) (DX_ne k) (m + 1)]
  refine Nat.le_trans (cUK_lin (SX.NS_pos (DX_ne k)) 0 2 (fun r _ s _ => SX.TG_bd _ r s) _) ?_
  rw [show 6 * (4 * (m + 1)) = 24 * (m + 1) by ring]

/-- The dual weights `κ_{kl}`. -/
def kapX (k : ℤ) : Nat → Nat → Cx :=
  kapS (SX.MS (DX k)) (SX.NS (DX k) - 1) (SX.TG (SX.chiX (4 * k + 1)))

/-- **The completed `L`-function of `y² + y = x³ + k`** (of `2 aₙ`). -/
def LamX (k : ℤ) (w : Cx) : Cx :=
  LamS (2 * SX.MS (DX k)) (3 * SX.MS (DX k)) (SX.thetaG (SX.chiX (4 * k + 1))) (tX_bd k)
    (SX.NS (DX k)) (kapX k) (csS (SX.NS (DX k))) (fun a b => csS_bd (SX.NS_pos (DX_ne k)) a b) w

/-- **The theta transformation of `ψ̃`** (two-table form, scales `2M`, `3M`). -/
theorem thetaFE_X (k : ℤ) :
    ThetaFE3 (2 * SX.MS (DX k)) (3 * SX.MS (DX k)) (SX.thetaG (SX.chiX (4 * k + 1))) (tX_bd k)
      (SX.NS (DX k)) (kapX k) (csS (SX.NS (DX k)))
      (fun a b => csS_bd (SX.NS_pos (DX_ne k)) a b) := by
  have hN := SX.NS_pos (DX_ne k)
  have e : SX.NS (DX k) = 8 * SX.MS (DX k) := rfl
  exact fe_aux (MS_pos (DX_ne k)) (show 8 * SX.MS (DX k) = SX.NS (DX k) - 1 + 1 by omega)
    (by omega) hN (fun r _ s _ => SX.TG_bd _ r s)
    (fun m => (SX.cUK_TG (SX.chiX_ok (4 * k + 1)) (DX_ne k) (m + 1)).symm)
    (fun n hn => SX.cUK_TG_off (SX.chiX_ok (4 * k + 1)) (DX_ne k) n hn) (tX_bd k)

/-- **`L(y² + y = x³ + k, s)`: coefficients, entire continuation, Mellin identity**, for every
`k`, choice-free. -/
theorem L_WX_cont (k : ℤ) :
    (∀ m, SX.thetaG (SX.chiX (4 * k + 1)) (m + 1) = 2 * CF.aN (SX.WXc k) (m + 1)) ∧
    (∀ S : Nat, HoloOn (Ball S) (fun w _ => LamX k w)) ∧
    ∀ {j S : Nat} {w : Cx} (hσ : SigB j w) (hS : R.Le (norm w) (R.ofQ (mq S))),
      Eqv (LamX k w)
        ((exp (-(w * ofR (lB + -R.lnat (2 * SX.MS (DX k) - 1)))) * Gam 1 S w (zstripB hσ) hS) *
          LB (SX.thetaG (SX.chiX (4 * k + 1))) (tX_bd k) hσ) :=
  ⟨fun m => SX.thetaX_eq_aN k (m + 1) (Nat.succ_pos m),
    LamS_continuation _ _ _ _ _ _ _ _ (thetaFE_X k)⟩

theorem LamX_respects (k : ℤ) {z w : Cx} (e : Eqv z w) : Eqv (LamX k z) (LamX k w) :=
  LamS_respects _ _ _ _ _ _ _ _ e

end TDLean.Millennium.BSD.SXT

/-- info: 'TDLean.Millennium.BSD.SXT.thetaFE_X' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SXT.thetaFE_X

/-- info: 'TDLean.Millennium.BSD.SXT.L_WX_cont' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SXT.L_WX_cont

/-- info: 'TDLean.Millennium.BSD.SXT.LamX_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SXT.LamX_respects
