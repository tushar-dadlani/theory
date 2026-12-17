/-
  TDLean.Constructive.CxEntire -- **entire functions as data, and the derivative tower.**

  `Cx.Ent F F'` records that `F` has the derivative `F'` on every disk `‖w‖ ≤ S`, with a modulus and bounds
  for each `S`, and that both respect equality. The second derivative is then *constructed*:

  * `Cx.Ent.dd`: a total second derivative `F''`, read off the Taylor series of `F` around the point itself
    (`Cx.Sdd`, radius-`1` disk, bounds at the level of the canonical bound `Cx.cxM` of the point);
  * `Cx.deriv_unique2`: derivatives are unique across two domains, at two equal points;
  * `Cx.Ent.dd_eq`: `F''` does not depend on the centre or the level used (within `1/64` of the centre);
  * **`Cx.Ent.next : Ent F' F''`**: the derivative of an entire function is entire, with explicit data, so
    the construction iterates (`E.next.next`, ...);
  * `Cx.Ent.holo`: on every rectangle, `HoloR r F F'`, the form used by the winding-number counts.

  Instances: `Cx.xiEnt : Ent Xi Xid`, **`Cx.Xidd`** (the second derivative of `ξ`), `Cx.xidEnt : Ent Xid Xidd`
  and **`Cx.xidHolo : HoloR r Xid Xidd`**, so that zeros of `ξ'` in a rectangle can be counted by the same
  winding integral as zeros of `ξ` (`Cx.xidCount`, an integer by `Cx.xid_count_int` once `|ξ'|` is bounded
  below on the boundary).

  Scope: analytic infrastructure. No zero of `ξ'` is located or counted here.
-/
import TDLean.Constructive.CxXiData
import TDLean.Constructive.CxDeriv2
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

namespace Cx

/-- **Derivatives are unique across two domains**: two derivatives of the same `G`, on sets that both
contain small real shifts of the (equal) base points, agree there. -/
theorem deriv_unique2 {D1 D2 : Cx → Prop} {G : Cx → Cx} (hGe : ∀ {a b : Cx}, Eqv a b → Eqv (G a) (G b))
    {G1 : (z : Cx) → D1 z → Cx} {G2 : (z : Cx) → D2 z → Cx} {ω1 ω2 : Nat → Nat}
    (h1 : HasDerivOnD D1 (fun z _ => G z) G1 ω1) (h2 : HasDerivOnD D2 (fun z _ => G z) G2 ω2)
    {p q : Cx} (e : Eqv p q) (hp : D1 p) (hq : D2 q) {M0 : Nat}
    (hs1 : ∀ M, M0 ≤ M → D1 (p + ofR (R.ofQ (invSucc M))))
    (hs2 : ∀ M, M0 ≤ M → D2 (q + ofR (R.ofQ (invSucc M)))) : Eqv (G1 p hp) (G2 q hq) := by
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := 2) fun k => ?_)
  have hph := hs1 (ω1 k + ω2 k + M0) (Nat.le_add_left _ _)
  have hqh := hs2 (ω1 k + ω2 k + M0) (Nat.le_add_left _ _)
  have hn1 : R.Le (norm (ofR (R.ofQ (invSucc (ω1 k + ω2 k + M0))))) (R.ofQ (invSucc (ω1 k))) :=
    R.le_of_eqv_of_le (norm_ofR _) (R.le_of_eqv_of_le (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg _)))
      (R.ofQ_le (invSucc_anti (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))))
  have hn2 : R.Le (norm (ofR (R.ofQ (invSucc (ω1 k + ω2 k + M0))))) (R.ofQ (invSucc (ω2 k))) :=
    R.le_of_eqv_of_le (norm_ofR _) (R.le_of_eqv_of_le (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg _)))
      (R.ofQ_le (invSucc_anti (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)))))
  have r := deriv_unique_core (h1 k p _ hp hph hn1) (h2 k q _ hq hqh hn2) (hGe (add_respects e (eqv_refl _))) (hGe e)
  exact R.le_trans r (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc k + invSucc k))
    (e2 := .add (.const 0) (.const (ofInt ((2 : Nat) : Int) * invSucc k))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)))

theorem self64 (z : Cx) : R.Le (norm (z + -z)) (R.ofQ (invSucc 63)) :=
  R.le_trans (R.le_of_eqv (norm_zero_eqv (sub_self_zero _))) (R.ofQ_le (invSucc_nonneg _))

/-- Within `1/64` of the centre, real shifts by at most `1/64` stay in the disk of radius `1/32`. -/
theorem d8_shift {z0 z : Cx} (hz : R.Le (norm (z + -z0)) (R.ofQ (invSucc 63))) {M : Nat} (hM : 63 ≤ M) :
    D8 z0 3 (z + ofR (R.ofQ (invSucc M))) :=
  R.le_of_eqv_of_le (norm_respects (sh_alg z _ z0)) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add hz
    (R.le_of_eqv_of_le (norm_ofR _) (R.le_of_eqv_of_le (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg _)))
      (R.ofQ_le (invSucc_anti hM)))))
    (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (invSucc 63)) (.const (invSucc 63)))
      (e2 := .const (invSucc (8 * 3 + 7))) fun v => by simp only [RE.ev]; unfold Q.Eqv; decide))))

/-- **An entire function with its derivative, as data**: on every disk `‖w‖ ≤ S` a modulus of
differentiability and bounds for `F` and `F'`. -/
structure Ent (F F' : Cx → Cx) where
  /-- the modulus of differentiability on `‖w‖ ≤ S` -/
  ω : Nat → Nat → Nat
  /-- the bound of `F` on `‖w‖ ≤ S` -/
  B : Nat → Nat
  /-- the bound of `F'` on `‖w‖ ≤ S` -/
  B' : Nat → Nat
  der : ∀ S, HasDerivOnD (Ball S) (fun w _ => F w) (fun w _ => F' w) (ω S)
  bF : ∀ S w, Ball S w → R.Le (norm (F w)) (R.ofQ (mq (B S)))
  bF' : ∀ S w, Ball S w → R.Le (norm (F' w)) (R.ofQ (mq (B' S)))
  eF : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b)
  eF' : ∀ {a b : Cx}, Eqv a b → Eqv (F' a) (F' b)

namespace Ent

variable {F F' : Cx → Cx} (E : Ent F F')

/-- The modulus of uniform continuity of `F` on `‖w‖ ≤ S`. -/
abbrev ωu (S : Nat) (k : Nat) : Nat := E.ω S 0 + (E.B' S + 1) * (k + 1)

/-- **`F` is uniformly continuous on every disk.** -/
theorem uc (S : Nat) : UCS (Ball S) F (E.ωu S) :=
  deriv_ucF (fun e ha => Ball_respects S e ha) (E.der S) (fun w hw => E.bF' S w hw) (fun e => E.eF e)

theorem uc_at {S : Nat} {z0 : Cx} (h0 : Ball S z0) : ∀ n a b, DS z0 3 a → DS z0 3 b →
    R.Le (norm (a + -b)) (R.ofQ (invSucc (E.ωu (S + 1) n))) → R.Le (norm (F a + -F b)) (R.ofQ (invSucc n)) :=
  fun n a b ha hb hab => E.uc (S + 1) n a b (db_ball h0 (DS_sub z0 3 ha)) (db_ball h0 (DS_sub z0 3 hb)) hab

theorem bd_at {S : Nat} {z0 : Cx} (h0 : Ball S z0) : ∀ a, DS z0 3 a → R.Le (norm (F a)) (R.ofQ (mq (E.B (S + 1)))) :=
  fun a ha => E.bF (S + 1) a (db_ball h0 (DS_sub z0 3 ha))

/-- The second derivative from the Taylor series around `z0` (`‖z0‖ ≤ S`), on `‖z − z0‖ ≤ 1/32`. -/
abbrev sdd {S : Nat} {z0 : Cx} (h0 : Ball S z0) (z : Cx) (hz : D8 z0 3 z) : Cx := Sdd (E.uc_at h0) (E.bd_at h0) z hz

/-- The modulus of differentiability of `F'` near a point of `‖w‖ ≤ S`. -/
abbrev ω2 (S k : Nat) : Nat := dC (2 * (E.B (S + 1) * 2) * (3 + 1) * (2 * 1 + 2)) (2 * 3 + 1) (2 * 1) * (k + 1)

theorem sdd_der {S : Nat} {z0 : Cx} (h0 : Ball S z0) :
    HasDerivOnD (D8 z0 3) (fun z _ => F' z) (fun z hz => E.sdd h0 z hz) (E.ω2 S) :=
  holo_deriv (F := F) (F' := F') (z0 := z0) (m := 3)
    (fun n a h ha hah hh => E.der (S + 1) n a h (db_ball h0 ha) (db_ball h0 hah) hh) (fun e => E.eF e)
    (fun e => E.eF' e) (fun a ha => E.bF (S + 1) a (db_ball h0 ha)) (fun a ha => E.bF' (S + 1) a (db_ball h0 ha))
    (E.uc_at h0) (E.bd_at h0)

theorem sdd_bd {S : Nat} {z0 : Cx} (h0 : Ball S z0) (z : Cx) (hz : D8 z0 3 z) :
    R.Le (norm (E.sdd h0 z hz)) (R.ofQ (mq (BSddG (E.B (S + 1)) 3))) := SddG_bd (E.uc_at h0) (E.bd_at h0) z hz

/-- **The second derivative**, total: the Taylor series of `F` around the point itself, with the bounds of
the disk given by the canonical bound of the point. -/
def dd (z : Cx) : Cx := E.sdd (S := cxM z) (norm_le_cxM z) z (D8_self z 3)

/-- **`F''` does not depend on the centre or the level**, within `1/64` of the centre. -/
theorem dd_eq {S : Nat} {z0 z : Cx} (h0 : Ball S z0) (hz : R.Le (norm (z + -z0)) (R.ofQ (invSucc 63)))
    (hz8 : D8 z0 3 z) : Eqv (E.dd z) (E.sdd h0 z hz8) :=
  deriv_unique2 (fun e => E.eF' e) (E.sdd_der (S := cxM z) (norm_le_cxM z)) (E.sdd_der h0) (eqv_refl z)
    (D8_self z 3) hz8 (M0 := 63) (fun _ hM => d8_shift (self64 z) hM) (fun _ hM => d8_shift hz hM)

theorem dd_respects {a b : Cx} (e : Eqv a b) : Eqv (E.dd a) (E.dd b) :=
  deriv_unique2 (fun e => E.eF' e) (E.sdd_der (S := cxM a) (norm_le_cxM a)) (E.sdd_der (S := cxM b) (norm_le_cxM b)) e
    (D8_self a 3) (D8_self b 3) (M0 := 63) (fun _ hM => d8_shift (self64 a) hM) (fun _ hM => d8_shift (self64 b) hM)

/-- **The derivative of an entire function is entire**, with explicit data. -/
def next : Ent F' E.dd where
  ω := fun S k => E.ω2 S k + 31
  B := E.B'
  B' := fun S => BSddG (E.B (S + 1)) 3
  der := fun S k z h hz hzh hh => by
    have h31 : R.Le (norm h) (R.ofQ (invSucc 31)) := R.le_trans hh (R.ofQ_le (invSucc_anti (Nat.le_add_left _ _)))
    have hzh8 : D8 z 3 (z + h) := R.le_of_eqv_of_le (norm_respects (zh_sub z h)) h31
    have hD := E.sdd_der hz k z h (D8_self z 3) hzh8 (R.le_trans hh (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _))))
    exact R.le_of_eqv_of_le (norm_respects (add_respects (eqv_refl _) (neg_respects (mul_respects
      (E.dd_eq hz (self64 z) (D8_self z 3)) (eqv_refl _))))) hD
  bF := E.bF'
  bF' := fun S w hw => R.le_of_eqv_of_le (norm_respects (E.dd_eq hw (self64 w) (D8_self w 3))) (E.sdd_bd hw w _)
  eF := E.eF'
  eF' := E.dd_respects

/-- **On every rectangle** in `[−M, M]²`, `F` is holomorphic in the form used by the winding counts. -/
def holo {r : Rct} {M : Nat} (hM : r.Bd M) : HoloR r F F' where
  ωd := E.ω (2 * M)
  ωF := E.ωu (2 * M)
  ωF' := E.next.ωu (2 * M)
  B := E.B (2 * M)
  B' := E.B' (2 * M)
  der := fun n z h hz hzh hh => E.der (2 * M) n z h (in_ballR hM hz) (in_ballR hM hzh) hh
  uF := fun n z w hz hw h => E.uc (2 * M) n z w (in_ballR hM hz) (in_ballR hM hw) h
  uF' := fun n z w hz hw h => E.next.uc (2 * M) n z w (in_ballR hM hz) (in_ballR hM hw) h
  bF := fun z hz => E.bF (2 * M) z (in_ballR hM hz)
  bF' := fun z hz => E.bF' (2 * M) z (in_ballR hM hz)
  eF := E.eF
  eF' := E.eF'

end Ent

/-! ## `ξ` and its derivatives -/

/-- **`ξ` as an entire function with data.** -/
def xiEnt : Ent Xi Xid where
  ω := fun S => (Xi_hasDeriv S).1
  B := XB
  B' := XB'
  der := fun S => (Xi_hasDeriv S).2
  bF := fun _ _ hw => Xi_bd hw
  bF' := fun _ _ hw => Xid_bd hw
  eF := fun e => Xi_respects e
  eF' := fun e => Xid_respects e

/-- **The second derivative of `ξ`.** -/
def Xidd (w : Cx) : Cx := xiEnt.dd w

/-- **`ξ'` as an entire function with data**: its derivative is `ξ''`. -/
def xidEnt : Ent Xid Xidd := xiEnt.next

theorem Xidd_respects {a b : Cx} (h : Eqv a b) : Eqv (Xidd a) (Xidd b) := xiEnt.dd_respects h

/-- **`ξ'` on a rectangle** in `[−M, M]²` as `HoloR`. -/
def xidHolo {r : Rct} {M : Nat} (hM : r.Bd M) : HoloR r Xid Xidd := xidEnt.holo hM

/-- **The zero count of `ξ'`** in a rectangle: `∮_{∂r} ξ''/ξ' / 2πi`. -/
abbrev xidCount {r : Rct} {M : Nat} (hM : r.Bd M) (c : Nat) : Cx := windI (xidHolo hM) (2 * (2 * c + 1) + 1 + 1) hM

/-- **The zero count of `ξ'` is an integer** once `|ξ'| ≥ 1/(c+1)` on the boundary. -/
theorem xid_count_int {r : Rct} {M c : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) (hlow : BdLowF r Xid c) :
    ∃ n : Int, Eqv (xidCount hM c) (c2pi * ofR (R.ofQ (ofInt n))) :=
  windI_int (xidHolo hM) (Nat.le_refl _) hM hM1 hlow

end Cx

end TDLean.Constructive

