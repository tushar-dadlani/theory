import TDLean.Millennium.BSDpThetaGlue
import TDLean.Millennium.BSD41ThetaGlue

/-!
# BSD for `E_p : y² = x³ − p²x`: consistency check of the uniform theta functional equation at `p = 41`,
choice-free

At `p = 41` the generic tables of `CxBSDpDefs` are the tables of `CxBSD41Defs` (`TP_41`, `TqP_41`, `LatP_41`,
`cPL_41`), and the residue-class Poisson identity `Cx.Lat41_transform` (`CxBSD41Ft`, proved) is exactly the
hypothesis `LatPoissonP 41 1` of `BSDpThetaGlue` (`latPoisson41`). So the uniform theorem `L_Wp_continuation`
specialises, **unconditionally**, to the entire continuation of `L(y² = x³ − 1681x, s)` with root number
`1 · χ₄₁(2) = +1` (**`L_W41_viaP`**).

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q
open TDLean.Factor.EuclidLoop (IsPrime)

theorem isPrime41P : IsPrime 41 := ⟨by decide, fun d hd => by
  have hle := Nat.le_of_dvd (by decide) hd
  have key : ∀ d, d < 42 → d ∣ 41 → d = 1 ∨ d = 41 := by decide
  exact key d (by omega) hd⟩

theorem TP_41 (r s : Nat) : TP 41 r s = T41 r s := by
  unfold TP T41 CP C41
  rw [chiP_41 _ (Nat.mod_lt _ (by decide))]

theorem TqP_41 (k l : Nat) : TqP 41 k l = Tq41 k l := by
  unfold TqP Tq41
  rw [chiP_41 _ (Nat.mod_lt _ (by decide))]

theorem LatP_41 (U : Nat → Nat → Int) (t : R) : LatP 41 U t = Lat41 U t := rfl

theorem chiP_41_2 : chiP 41 2 = 1 := by decide

/-- **The lattice Poisson identity at `p = 41`** is `Cx.Lat41_transform`. -/
theorem latPoisson41 : LatPoissonP 41 1 := fun u => by
  have eT : TP 41 = T41 := funext fun r => funext fun s => TP_41 r s
  have eTq : TqP 41 = Tq41 := funext fun r => funext fun s => TqP_41 r s
  have e8 : (1 : Int) * (8 * ((41 : Nat) : Int) * ((41 : Nat) : Int)) = ((13448 : Nat) : Int) := by decide
  rw [eT, eTq, LatP_41, LatP_41, e8]
  exact Lat41_transform u

theorem cPL_41 (n : Nat) : cPL 41 n = c41L n := by
  unfold cPL c41L
  have eT : TP 41 = T41 := funext fun r => funext fun s => TP_41 r s
  rw [eT]
  rfl

/-- **`L(y² = x³ − 1681x, s)` via the uniform theorem**: entire continuation, `Λ(2 − w) = Λ(w)` (root number
  `1·χ₄₁(2) = +1`), and the Euler-product form, unconditionally. -/
theorem L_W41_viaP :
    (∀ S : Nat, HoloOn (Ball S) (fun w _ => LamP 41 (1 * chiP 41 2) c41 c41_bd w)) ∧
    (∀ w : Cx, Eqv (LamP 41 (1 * chiP 41 2) c41 c41_bd (two + -w))
      (ofZ (1 * chiP 41 2) * LamP 41 (1 * chiP 41 2) c41 c41_bd w)) ∧
    ∀ {j S : Nat} {w : Cx} (hσ : SigB j w) (hS : R.Le (norm w) (R.ofQ (mq S))),
      Eqv (LamP 41 (1 * chiP 41 2) c41 c41_bd w)
        ((exp (-(w * ofR (lB + -R.lnat (41 - 1)))) * Gam 1 S w (zstripB hσ) hS) * LB c41 c41_bd hσ) :=
  L_Wp_continuation isPrime41P (by decide) (by decide) latPoisson41
    (fun m => by rw [c41_eq_L, cPL_41]) c41_bd

/-- The root number at `p = 41` is `+1`. -/
theorem root41_viaP : (1 : Int) * chiP 41 2 = 1 := by decide

end TDLean.Millennium.BSD.MCx
