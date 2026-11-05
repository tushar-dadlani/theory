/-
  TDLean.PureReal.PiDef -- **D2c: `π`, the half and full turns, and the brackets of the certificates, with
  no axioms at all.**

  * **`π = z + z`** with `z` the zero of `cos` in `[1, 2]` (D2b);
  * **`cos π = −1`, `sin π = 0`** (`R.cos_pi`, `R.sin_pi`): `cos(z + z) = cos² z − sin² z = 2cos² z − 1 = −1`
    and `sin(z + z) = 2 sin z cos z = 0`, from `cos z = 0` and `cos² + sin² = 1` alone;
  * **`rot π = −1`, `rot 2π = 1`** and **periodicity** `rot(t + k·2π) = rot t` (`C.rot_period`), so
    `cos(t + k·2π) = cos t`, `sin(t + k·2π) = sin t`;
  * **the brackets of the certificates**: `1.570796326794896619 ≤ π/2 ≤ 1.570796326794896620`
    (`PiT.z_lo`, `PiT.z_hi`), two kernel checks of the Taylor sum of `cos` of degree `30` at those
    rationals (the bounds `qpiL2`, `qpiU2` of `gen692.py`); hence `2π ∈ [4·qpiL2, 4·qpiU2]` (`R.twoPi_lo`,
    `R.twoPi_hi`).

  Guards: `TDLean/Audit/PureRealWave21.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.Pi

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

/-- **`π`**: twice the zero of `cos` in `[1, 2]`. -/
def R.pi : R := PiT.z + PiT.z

/-- `2π`. -/
def R.twoPi : R := R.pi + R.pi

theorem sq_zero_of {c : R} (h : R.Eqv c (R.ofQ 0)) : R.Eqv (c * c) (R.ofQ 0) :=
  R.eqv_trans (R.mul_respects h h) (RE.eqv [] (e1 := .mul (.const 0) (.const 0)) (e2 := .const 0) fun _ => by pring)

/-- **`cos π = −1`.** -/
theorem R.cos_pi : R.Eqv (R.cos R.pi) (-R.ofQ 1) := by
  have a := R.cos_add PiT.z PiT.z
  have p := R.cos_sq_add_sin_sq PiT.z
  have cz := sq_zero_of PiT.cos_z
  refine R.eqv_trans a ?_
  -- `c² − s² = (c² + c²) − (c² + s²)`
  refine R.eqv_trans (RE.eqv [R.cos PiT.z, R.sin PiT.z]
    (e1 := .add (.mul (.var 0) (.var 0)) (.neg (.mul (.var 1) (.var 1))))
    (e2 := .add (.add (.mul (.var 0) (.var 0)) (.mul (.var 0) (.var 0)))
      (.neg (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))))) fun _ => by pring) ?_
  refine R.eqv_trans (R.add_respects (R.add_respects cz cz) (R.neg_respects p)) ?_
  exact RE.eqv [] (e1 := .add (.add (.const 0) (.const 0)) (.neg (.const 1))) (e2 := .neg (.const 1)) fun _ => by pring

/-- **`sin π = 0`.** -/
theorem R.sin_pi : R.Eqv (R.sin R.pi) (R.ofQ 0) := by
  refine R.eqv_trans (R.sin_add PiT.z PiT.z) ?_
  refine R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) PiT.cos_z) (R.mul_respects PiT.cos_z (R.eqv_refl _))) ?_
  exact RE.eqv [R.sin PiT.z] (e1 := .add (.mul (.var 0) (.const 0)) (.mul (.const 0) (.var 0))) (e2 := .const 0)
    fun _ => by pring

namespace C

/-- **`rot π = −1`.** -/
theorem rot_pi : Eqv (rot R.pi) (-one) :=
  ⟨R.cos_pi, R.eqv_trans R.sin_pi (RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun _ => by pring)⟩

/-- **`rot 2π = 1`.** -/
theorem rot_twoPi : Eqv (rot R.twoPi) one :=
  eqv_trans (rot_add _ _) (eqv_trans (mul_respects rot_pi rot_pi)
    (CE.eqv [] (e1 := .mul (.neg (.ofQ 1)) (.neg (.ofQ 1))) (e2 := .ofQ 1) (fun _ => by cpart) (fun _ => by cpart)))

/-- **Periodicity**: `rot(t + k·2π) = rot t`. -/
theorem rot_period (t : R) : ∀ k : Nat, Eqv (rot (t + R.ofQ (qn k) * R.twoPi)) (rot t)
  | 0 => rot_respects (RE.eqv [t, R.twoPi] (e1 := .add (.var 0) (.mul (.const (qn 0)) (.var 1))) (e2 := .var 0)
      fun v => show Q.Eqv (v 0 + qn 0 * v 1) (v 0) by generalize v 0 = a; generalize v 1 = b; pring)
  | k + 1 => by
    have e : R.Eqv (t + R.ofQ (qn (k + 1)) * R.twoPi) ((t + R.ofQ (qn k) * R.twoPi) + R.twoPi) :=
      RE.eqv [t, R.twoPi] (e1 := .add (.var 0) (.mul (.const (qn (k + 1))) (.var 1)))
        (e2 := .add (.add (.var 0) (.mul (.const (qn k)) (.var 1))) (.var 1))
        fun v => show Q.Eqv (v 0 + qn (k + 1) * v 1) ((v 0 + qn k * v 1) + v 1) by
          generalize v 0 = a; generalize v 1 = b; pring
    exact eqv_trans (rot_respects e) (eqv_trans (rot_add _ _) (eqv_trans (mul_respects (rot_period t k) rot_twoPi)
      (mul_one _)))

end C

theorem R.cos_period (t : R) (k : Nat) : R.Eqv (R.cos (t + R.ofQ (qn k) * R.twoPi)) (R.cos t) := (C.rot_period t k).1
theorem R.sin_period (t : R) (k : Nat) : R.Eqv (R.sin (t + R.ofQ (qn k) * R.twoPi)) (R.sin t) := (C.rot_period t k).2

/-! ### The brackets of the certificates -/

/-- `π/2 ≥ 1.570796326794896619` (`qpiL2`). -/
def qpiL2 : Q := Q.frac (Z.ofNat 1570796326794896619) 999999999999999999
/-- `π/2 ≤ 1.570796326794896620` (`qpiU2`). -/
def qpiU2 : Q := Q.frac (Z.ofNat 1570796326794896620) 999999999999999999

theorem PiT.z_lo : R.Le (R.ofQ qpiL2) PiT.z :=
  PiT.le_z (by decide) (by decide) (Kc := 30) (by decide) (by decide +kernel)

theorem PiT.z_hi : R.Le PiT.z (R.ofQ qpiU2) :=
  PiT.z_le (by decide) (by decide) (Kc := 30) (by decide) (by decide +kernel)

theorem R.twoPi_lo : R.Le (R.ofQ (qpiL2 + qpiL2 + (qpiL2 + qpiL2))) R.twoPi :=
  R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (qpiL2 + qpiL2 + (qpiL2 + qpiL2)))
      (e2 := .add (.add (.const qpiL2) (.const qpiL2)) (.add (.const qpiL2) (.const qpiL2))) fun _ => Q.eqv_refl' _)
    (R.add_le_add (R.add_le_add PiT.z_lo PiT.z_lo) (R.add_le_add PiT.z_lo PiT.z_lo))

theorem R.twoPi_hi : R.Le R.twoPi (R.ofQ (qpiU2 + qpiU2 + (qpiU2 + qpiU2))) :=
  R.le_of_le_of_eqv (R.add_le_add (R.add_le_add PiT.z_hi PiT.z_hi) (R.add_le_add PiT.z_hi PiT.z_hi))
    (RE.eqv [] (e1 := .add (.add (.const qpiU2) (.const qpiU2)) (.add (.const qpiU2) (.const qpiU2)))
      (e2 := .const (qpiU2 + qpiU2 + (qpiU2 + qpiU2))) fun _ => Q.eqv_refl' _)

end TDLean.PureReal
