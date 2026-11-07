/-
  TDLean.PureReal.CXiData -- **H101: `ξ` with explicit derivative data, with no axioms at all** (the parts of
  `TDLean.Constructive.CxXiData` the RH chain uses): `ξ'(w) = 2(2w − 1/2)Λ₀(w) + 2w(w − 1/2)(I'(w) − I'(1/2 − w))`
  (`C.Xid`) with **`C.Xi_hasDeriv`** on every disk (the modulus as data), explicit bounds `n1 ξ ≤ XB S`,
  `n1 ξ' ≤ XB' S` on `n1 w ≤ S` (`C.Xi_bd`, `C.Xid_bd`), and `ξ` uniformly continuous on every disk (`C.Xi_ucs`).
  Changed from the original: `Λ₀'`'s bound uses `x ≤ (x+1)²` (`C.sq_succ_ge`) instead of `Nat.le_mul_of_pos_right`.

  Guards: `TDLean/Audit/PureRealWave141.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CPoly

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

def xd0L : CE := .add (.mul (.ofQ 1) (.add (.var 0) (.neg (.var 1)))) (.mul (.var 0) (.add (.ofQ 1) (.ofQ 0)))
def xd0R : CE := .add (.add (.var 0) (.neg (.var 1))) (.var 0)

theorem xd0 (w h : C) : Eqv (ofR (R.ofQ 1) * (w + -h) + w * (ofR (R.ofQ 1) + ofR (R.ofQ 0))) ((w + -h) + w) := by
  have e : Eqv (xd0L.toC [w, h]) (xd0R.toC [w, h]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def xd1L : CE := .add (.var 0) (.mul (.var 1) (.neg (.mul (.ofQ 1) (.ofQ 1))))
def xd1R : CE := .add (.var 0) (.neg (.var 1))

theorem xd1 (a b : C) : Eqv (a + b * -(ofR (R.ofQ 1) * ofR (R.ofQ 1))) (a + -b) := by
  have e : Eqv (xd1L.toC [a, b]) (xd1R.toC [a, b]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

/-- `2w(w − 1/2)`. -/
abbrev Pw (w : C) : C := ofR (R.ofQ 2) * (w * (w + -hf))
/-- Its derivative `2((w − 1/2) + w)`. -/
abbrev Pwd (w : C) : C := ofR (R.ofQ 2) * ((w + -hf) + w)
/-- `Λ₀'(w) = I'(w) − I'(1/2 − w)`. -/
abbrev Lzd (w : C) : C := Iw' w + -Iw' (hf + -w)
/-- **`ξ'`**. -/
abbrev Xid (w : C) : C := Pwd w * Lz w + Pw w * Lzd w

abbrev BP (S : Nat) : Nat := 2 * (S * (S + 1))
abbrev BP' (S : Nat) : Nat := 2 * ((S + 1) + S)
abbrev BL (S : Nat) : Nat := IB S + IB (1 + S)
abbrev BL' (S : Nat) : Nat := IB' S + (IB' (1 + S) + 1) * (IB' (1 + S) + 1)
/-- The bound of `ξ` on `n1 w ≤ S`. -/
abbrev XB (S : Nat) : Nat := BP S * BL S + 1
/-- The bound of `ξ'` on `n1 w ≤ S`. -/
abbrev XB' (S : Nat) : Nat := BP' S * BL S + BP S * BL' S

theorem Pw_hasDeriv (S : Nat) : HasDerivOnD (Ball S) (fun w _ => Pw w) (fun w _ => Pwd w)
    (fun k => ((fun k => 0 + 0 + (1 + 0) * (1 + 1) * (3 * k + 2 + 1)) (2 * (k + 1)))) := by
  have h := cmulD (mulD (D := Ball S) (BF := S) (BF' := 1) (BG := S + 1) (BG' := 1 + 0) (id_hasDerivOnD _)
    (addD (id_hasDerivOnD _) (const_hasDerivOnD _ (-hf))) (fun z hz => hz) (fun _ _ => one_le_mq1)
    (fun z hz => bd_add hz (bd_neg norm_hf_le)) (fun _ _ => bd_add one_le_mq1 zero_le_mq0)) (ofR (R.ofQ 2)) norm_two_le
  exact hasDerivOnD_congrG h fun z _ => mul_respects (eqv_refl _) (xd0 z hf)

/-- `Λ₀ = I(w) + I(1/2 − w)` with derivative `Λ₀'`, the modulus as data. -/
def Lz_hasDeriv (S : Nat) : {ω : Nat → Nat // HasDerivOnD (Ball S) (fun w _ => Lz w) (fun w _ => Lzd w) ω} :=
  ⟨_, hasDerivOnD_congrG (addD (Iw_hasDeriv S) (compD (D := Ball S) (E := Ball (1 + S))
    (fun e ha => R.le_of_eqv_of_le (n1_respects (eqv_symm e)) ha) (Iw_hasDeriv (1 + S))
    (fun e => Iw_respects e) (reflD S) (fun z hz => norm_hfw hz) (B := IB' (1 + S) + 1)
    (fun z hz => R.le_mq (Iw'_bd (norm_hfw hz)) (Nat.le_succ (IB' (1 + S))))
    (fun _ _ => R.le_mq norm_m11 (Nat.le_add_left 1 (IB' (1 + S)))))) fun z _ => xd1 _ _⟩

theorem Pw_bd {S : Nat} {w : C} (hw : Ball S w) : R.Le (n1 (Pw w)) (R.ofQ (qn (BP S))) :=
  bd_mul norm_two_le (bd_mul hw (bd_add hw (bd_neg norm_hf_le)))

theorem Pwd_bd {S : Nat} {w : C} (hw : Ball S w) : R.Le (n1 (Pwd w)) (R.ofQ (qn (BP' S))) :=
  bd_mul norm_two_le (bd_add (bd_add hw (bd_neg norm_hf_le)) hw)

theorem Lz_bd {S : Nat} {w : C} (hw : Ball S w) : R.Le (n1 (Lz w)) (R.ofQ (qn (BL S))) :=
  bd_add (Iw_bd hw) (Iw_bd (norm_hfw hw))

theorem sq_succ_ge (x : Nat) : x ≤ (x + 1) * (x + 1) := le_of_eq_add (c := x * x + x + 1) (by nring)

theorem Lzd_bd {S : Nat} {w : C} (hw : Ball S w) : R.Le (n1 (Lzd w)) (R.ofQ (qn (BL' S))) :=
  bd_add (Iw'_bd hw) (bd_neg (R.le_mq (Iw'_bd (norm_hfw hw)) (sq_succ_ge (IB' (1 + S)))))

/-- **`ξ` with its derivative `ξ'`** on `n1 w ≤ S`, the modulus as data. -/
def Xi_hasDeriv (S : Nat) : {ω : Nat → Nat // HasDerivOnD (Ball S) (fun w _ => Xi w) (fun w _ => Xid w) ω} :=
  ⟨_, hasDerivOnD_congrG (addD (mulD (Pw_hasDeriv S) (Lz_hasDeriv S).2 (fun _ hw => Pw_bd hw) (fun _ hw => Pwd_bd hw)
    (fun _ hw => Lz_bd hw) (fun _ hw => Lzd_bd hw)) (const_hasDerivOnD _ hf)) fun z _ => pi6 _⟩

theorem Xi_bd {S : Nat} {w : C} (hw : Ball S w) : R.Le (n1 (Xi w)) (R.ofQ (qn (XB S))) :=
  bd_add (bd_mul (Pw_bd hw) (Lz_bd hw)) norm_hf_le

theorem Xid_bd {S : Nat} {w : C} (hw : Ball S w) : R.Le (n1 (Xid w)) (R.ofQ (qn (XB' S))) :=
  bd_add (bd_mul (Pwd_bd hw) (Lz_bd hw)) (bd_mul (Pw_bd hw) (Lzd_bd hw))

theorem gPd_respects {v v' : C} (e : Eqv v v') (n : Nat) : Eqv (gPd v n) (gPd v' n) :=
  intI_congr _ _ _ _ _ _ fun τ => mul_respects (eqv_refl _) (Gv_congr e _ _ _)

theorem Iw'_respects {v v' : C} (e : Eqv v v') : Eqv (Iw' v) (Iw' v') :=
  dLim_congr _ _ fun n => gPd_respects e n

theorem Xid_respects {a b : C} (h : Eqv a b) : Eqv (Xid a) (Xid b) :=
  add_respects (mul_respects (mul_respects (eqv_refl _) (add_respects (add_respects h (eqv_refl _)) h)) (Lz_respects h))
    (mul_respects (mul_respects (eqv_refl _) (mul_respects h (add_respects h (eqv_refl _))))
      (add_respects (Iw'_respects h) (neg_respects (Iw'_respects (add_respects (eqv_refl _) (neg_respects h))))))

theorem Ball_respects (S : Nat) {a b : C} (h : Eqv a b) (ha : Ball S a) : Ball S b :=
  R.le_of_eqv_of_le (n1_respects (eqv_symm h)) ha

/-- `ξ` is uniformly continuous on `n1 w ≤ S`. -/
theorem Xi_ucs (S : Nat) : UCS (Ball S) Xi (fun k => (Xi_hasDeriv S).1 0 + (XB' S + 1) * (k + 1)) :=
  deriv_ucF (fun e ha => Ball_respects S e ha) (Xi_hasDeriv S).2 (fun _ hz => Xid_bd hz) (fun e => Xi_respects e)

end C

end TDLean.PureReal
