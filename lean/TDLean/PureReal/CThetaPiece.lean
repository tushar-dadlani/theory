/-
  TDLean.PureReal.CThetaPiece -- **H127: the third-order midpoint rule on every piece, for every `w` in the box, with
  no axioms at all** (the parts of `TDLean.Constructive.CxThetaPiece` the RH chain uses). For `Re w ≤ 1/2`,
  `‖w‖ ≤ 121/8` and a piece `[6j/4000, (6j+6)/4000]` with midpoint `m = (6j+3)/4000`:
  `|∫_piece g_w − T_j(w)| ≤ e_j` (**`C.piece_w`**), `T_j(w) = 2δ·g_w(m) + (δ³/3)·Σ_c ((w − y_c)² − y_c)Φ_c,w(m)`, where
  `e_j` is a stored integer (scale `10²⁰`, as `Z`) checked by the kernel (`C.errOK`) against `(2/5)δ⁵` times the
  quartic remainder constant of both theta terms; runs of pieces glue (**`C.runE_int`**).

  Guards: `TDLean/Audit/PureRealWave167.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CThetaTrunc
import TDLean.PureReal.CThetaQuart
import TDLean.PureReal.CMidpoint3

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-! ## The piece data -/

/-- Half-width `3/4000` and the piece ends `6j/4000`. -/
abbrev pdel : Q := Q.frac 3 3999
def pEnd (j : Nat) : Q := Q.frac (Z.ofNat (6 * j)) 3999

/-- `e^δ ≤ eD`. -/
abbrev eD : Q := expHi pdel 20
/-- The n1 bound of `w`: `|1/4| + |b| + ρ ≤ 121/8` for the four centres (`b ≤ 101/8`, `ρ = 9/4`). -/
abbrev wN : Q := Q.frac 121 7
/-- `‖Φ_c,w(m)‖ ≤ 2 e^{m/4} e^{m/4} e^{−y_c}`. -/
abbrev pFm (c : Nat) (m : Q) : Q := qn 2 * (ze4H m * (ze4H m * negHi (zyL c m)))
/-- The argument of `e^{Aδ}` and its bound. -/
abbrev pAarg (c : Nat) (m : Q) : Q := (wN + zyU c m * eD) * pdel
abbrev pEAw (c : Nat) (m : Q) : Q := expHi (pAarg c m) 30
/-- **The quartic remainder constant of the piece**, both terms. -/
abbrev pKw (m : Q) : Q :=
  quartK wN (zyU 0 m) (pFm 0 m) eD (pEAw 0 m) + quartK wN (zyU 1 m) (pFm 1 m) eD (pEAw 1 m)


/-- **The check of the error `e` of piece `j`.** -/
def errOK (p : Nat × Z) : Bool :=
  decide (p.1 < 2000) && ptOK (pMid p.1) && expOK pdel 20 && expOK (pAarg 0 (pMid p.1)) 30 &&
    expOK (pAarg 1 (pMid p.1)) 30 &&
    decide (Q.Le (pKw (pMid p.1) * (pdel * pdel * pdel * pdel * pdel) * (invSucc 4 + invSucc 4)) (qS p.2))

theorem errOK_parts {p : Nat × Z} (h : errOK p = true) :
    p.1 < 2000 ∧ ptOK (pMid p.1) = true ∧ expOK pdel 20 = true ∧ expOK (pAarg 0 (pMid p.1)) 30 = true ∧
      expOK (pAarg 1 (pMid p.1)) 30 = true ∧
      Q.Le (pKw (pMid p.1) * (pdel * pdel * pdel * pdel * pdel) * (invSucc 4 + invSucc 4)) (qS p.2) := by
  unfold errOK at h
  have a6 := xe_band h
  have a5 := xe_band a6.1
  have a4 := xe_band a5.1
  have a3 := xe_band a4.1
  have a2 := xe_band a3.1
  exact ⟨of_decide_eq_true a2.1, a2.2, a3.2, a4.2, a5.2, of_decide_eq_true a6.2⟩

/-! ## Grid facts -/

theorem pEnd_le {i j : Nat} (h : i ≤ j) : Q.Le (pEnd i) (pEnd j) :=
  Q.frac_le_frac (Z.ofNat_le (Nat.mul_le_mul_left 6 h)) 3999

theorem pEnd_nonneg (j : Nat) : Q.Le 0 (pEnd j) :=
  Q.le_trans (show Q.Le 0 (pEnd 0) by decide) (pEnd_le (Nat.zero_le j))

theorem pEnd_abs {j : Nat} (hj : j ≤ 2000) : Q.Le (Q.abs (pEnd j)) (qn 3) :=
  Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_of_nonneg (pEnd_nonneg j))) (Q.le_trans (pEnd_le hj) (by decide))

theorem pm_lo (j : Nat) : Q.Eqv (pMid j + -pdel) (pEnd j) := by unfold pMid pEnd; pring

theorem pm_hi (j : Nat) : Q.Eqv (pMid j + pdel) (pEnd (j + 1)) := by unfold pMid pEnd; pring

theorem pEnd_lt {i j : Nat} (h : i < j) : Q.Lt (pEnd i) (pEnd j) :=
  Z.mul_lt_mul_pos_right (show Z.Lt (Z.ofNat (6 * i)) (Z.ofNat (6 * j)) from Nat.mul_lt_mul_of_pos_left h (by decide))
    (Z.ofNat_succ_pos 3999)

theorem pMid_abs {j : Nat} (hj : j < 2000) : Q.Le (Q.abs (pMid j)) (qn 3) :=
  Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_of_nonneg (pMid_nonneg j))) (pMid_le3 hj)

/-! ## Bounds at the midpoint -/

/-- The term `Φ_c,w(m)`. -/
abbrev Φw (w : C) (c : Nat) (m : Q) : C := thPhi w (R.exp (R.Lm c)) (R.ofQ m)
/-- The two Taylor data of the piece. -/
abbrev D1w (w : C) (m : Q) : C :=
  (w + -ofR (tY 0 m)) * Φw w 0 m + (w + -ofR (tY 1 m)) * Φw w 1 m
abbrev D2w (w : C) (m : Q) : C :=
  ((w + -ofR (tY 0 m)) * (w + -ofR (tY 0 m)) + -ofR (tY 0 m)) * Φw w 0 m +
    ((w + -ofR (tY 1 m)) * (w + -ofR (tY 1 m)) + -ofR (tY 1 m)) * Φw w 1 m
/-- The third Taylor datum, `Σ_c (a_c³ − 3a_c y_c − y_c)Φ_c,w(m)`, `a_c = w − y_c`. -/
abbrev D3w (w : C) (m : Q) : C :=
  ((w + -ofR (tY 0 m)) * (w + -ofR (tY 0 m)) * (w + -ofR (tY 0 m)) +
      -((w + -ofR (tY 0 m)) * ofR (tY 0 m) + (w + -ofR (tY 0 m)) * ofR (tY 0 m) + (w + -ofR (tY 0 m)) * ofR (tY 0 m)) +
      -ofR (tY 0 m)) * Φw w 0 m +
    ((w + -ofR (tY 1 m)) * (w + -ofR (tY 1 m)) * (w + -ofR (tY 1 m)) +
      -((w + -ofR (tY 1 m)) * ofR (tY 1 m) + (w + -ofR (tY 1 m)) * ofR (tY 1 m) + (w + -ofR (tY 1 m)) * ofR (tY 1 m)) +
      -ofR (tY 1 m)) * Φw w 1 m

/-- `Re(wx − Ce^x) ≤ x/2 − Ce^x` for `Re w ≤ 1/2`, `x ≥ 0`. -/
theorem re_thC {w : C} (hv : R.Le w.re (R.ofQ (invSucc 1))) {x : R} (hx0 : R.Le (R.ofQ 0) x) (Cc : R) :
    R.Le (w * ofR x + -ofR (Cc * R.exp x)).re (R.ofQ (invSucc 1) * x + -(Cc * R.exp x)) := by
  show R.Le (w.re * x + -(w.im * R.ofQ 0) + -(Cc * R.exp x)) _
  refine R.le_trans (R.add_le_add (R.add_le_add (R.mul_le_mul_right_r hv hx0) (R.le_refl _)) (R.le_refl _))
    (R.le_of_eqv ?_)
  exact RE.eqvQ [x, w.im, Cc * R.exp x]
    (e1 := .add (.add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.var 1) (.const 0)))) (.neg (.var 2)))
    (e2 := .add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.var 2))) (by decide +kernel)

/-- **`‖Φ_c,w(m)‖ ≤ pFm`.** -/
theorem pc_re1 (v0 m : Q) :
    Q.Eqv (((invSucc 1) * (m)) + (-(v0))) ((m * invSucc 3) + ((m * invSucc 3) + (-(v0)))) := by pring

theorem Fm_bound {w : C} (hv : R.Le w.re (R.ofQ (invSucc 1))) {m : Q} (h : ptOK m = true) {c : Nat}
    (hhi : negHiOK (zyL c m) = true) : R.Le (n1 (Φw w c m)) (R.ofQ (pFm c m)) := by
  obtain ⟨h0, h2, _⟩ := ptOK_parts h
  have e4 := (expEnc_spec h2).2
  have y1 := (y_bounds h c).1
  have n2 : R.Le (R.exp (-tY c m)) (R.ofQ (negHi (zyL c m))) :=
    R.le_trans (R.exp_mono (R.neg_le_neg y1)) (negHi_spec hhi)
  have hre := re_thC hv (R.ofQ_le h0) (R.exp (R.Lm c)) (x := R.ofQ m)
  have earg : R.Eqv (R.ofQ (invSucc 1) * R.ofQ m + -(R.exp (R.Lm c) * R.exp (R.ofQ m)))
      (R.ofQ (m * invSucc 3) + (R.ofQ (m * invSucc 3) + -tY c m)) :=
    RE.eqv [tY c m] (e1 := .add (.mul (.const (invSucc 1)) (.const m)) (.neg (.var 0)))
      (e2 := .add (.const (m * invSucc 3)) (.add (.const (m * invSucc 3)) (.neg (.var 0)))) fun v => pc_re1 (v 0) m
  have ee : R.Eqv (R.exp (R.ofQ (invSucc 1) * R.ofQ m + -(R.exp (R.Lm c) * R.exp (R.ofQ m))))
      (R.exp (R.ofQ (m * invSucc 3)) * (R.exp (R.ofQ (m * invSucc 3)) * R.exp (-tY c m))) :=
    R.eqv_trans (R.exp_respects earg) (R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.eqv_refl _) (R.exp_add _ _)))
  have inner := prod_hi e4 n2 (R.exp_nonneg _) (R.exp_nonneg _)
  have outer := prod_hi e4 inner (R.exp_nonneg _) (R.mul_nonneg (R.exp_nonneg _) (R.exp_nonneg _))
  refine R.le_trans (norm_exp_le2 _) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg 2))
    (R.le_trans (R.exp_mono hre) (R.le_of_eqv_of_le ee outer))) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .mul (.const (qn 2)) (.const (ze4H m * (ze4H m * negHi (zyL c m)))))
    (e2 := .const (pFm c m)) fun _ => Q.eqv_refl' _

theorem split2_alg (A0 A1 B0 B1 a0 a1 s0 s1 Y Z : C) :
    Eqv ((A0 + A1) + -(B0 + B1) + -((a0 * B0 + a1 * B1) * Y) + -((s0 * B0 + s1 * B1) * Z))
      ((A0 + -B0 + -((a0 * B0) * Y) + -((s0 * B0) * Z)) + (A1 + -B1 + -((a1 * B1) * Y) + -((s1 * B1) * Z))) :=
  ⟨RE.eqvQ [(A0).re, (A0).im, (A1).re, (A1).im, (B0).re, (B0).im, (B1).re, (B1).im, (a0).re, (a0).im, (a1).re, (a1).im, (s0).re, (s0).im, (s1).re, (s1).im, (Y).re, (Y).im, (Z).re, (Z).im]
      (e1 := (.add (.add (.add (.add (.var 0) (.var 2)) (.neg (.add (.var 4) (.var 6)))) (.neg (.add (.mul (.add (.add (.mul (.var 8) (.var 4)) (.neg (.mul (.var 9) (.var 5)))) (.add (.mul (.var 10) (.var 6)) (.neg (.mul (.var 11) (.var 7))))) (.var 16)) (.neg (.mul (.add (.add (.mul (.var 8) (.var 5)) (.mul (.var 9) (.var 4))) (.add (.mul (.var 10) (.var 7)) (.mul (.var 11) (.var 6)))) (.var 17)))))) (.neg (.add (.mul (.add (.add (.mul (.var 12) (.var 4)) (.neg (.mul (.var 13) (.var 5)))) (.add (.mul (.var 14) (.var 6)) (.neg (.mul (.var 15) (.var 7))))) (.var 18)) (.neg (.mul (.add (.add (.mul (.var 12) (.var 5)) (.mul (.var 13) (.var 4))) (.add (.mul (.var 14) (.var 7)) (.mul (.var 15) (.var 6)))) (.var 19)))))))
      (e2 := (.add (.add (.add (.add (.var 0) (.neg (.var 4))) (.neg (.add (.mul (.add (.mul (.var 8) (.var 4)) (.neg (.mul (.var 9) (.var 5)))) (.var 16)) (.neg (.mul (.add (.mul (.var 8) (.var 5)) (.mul (.var 9) (.var 4))) (.var 17)))))) (.neg (.add (.mul (.add (.mul (.var 12) (.var 4)) (.neg (.mul (.var 13) (.var 5)))) (.var 18)) (.neg (.mul (.add (.mul (.var 12) (.var 5)) (.mul (.var 13) (.var 4))) (.var 19)))))) (.add (.add (.add (.var 2) (.neg (.var 6))) (.neg (.add (.mul (.add (.mul (.var 10) (.var 6)) (.neg (.mul (.var 11) (.var 7)))) (.var 16)) (.neg (.mul (.add (.mul (.var 10) (.var 7)) (.mul (.var 11) (.var 6))) (.var 17)))))) (.neg (.add (.mul (.add (.mul (.var 14) (.var 6)) (.neg (.mul (.var 15) (.var 7)))) (.var 18)) (.neg (.mul (.add (.mul (.var 14) (.var 7)) (.mul (.var 15) (.var 6))) (.var 19))))))))
      (by decide +kernel),
    RE.eqvQ [(A0).re, (A0).im, (A1).re, (A1).im, (B0).re, (B0).im, (B1).re, (B1).im, (a0).re, (a0).im, (a1).re, (a1).im, (s0).re, (s0).im, (s1).re, (s1).im, (Y).re, (Y).im, (Z).re, (Z).im]
      (e1 := (.add (.add (.add (.add (.var 1) (.var 3)) (.neg (.add (.var 5) (.var 7)))) (.neg (.add (.mul (.add (.add (.mul (.var 8) (.var 4)) (.neg (.mul (.var 9) (.var 5)))) (.add (.mul (.var 10) (.var 6)) (.neg (.mul (.var 11) (.var 7))))) (.var 17)) (.mul (.add (.add (.mul (.var 8) (.var 5)) (.mul (.var 9) (.var 4))) (.add (.mul (.var 10) (.var 7)) (.mul (.var 11) (.var 6)))) (.var 16))))) (.neg (.add (.mul (.add (.add (.mul (.var 12) (.var 4)) (.neg (.mul (.var 13) (.var 5)))) (.add (.mul (.var 14) (.var 6)) (.neg (.mul (.var 15) (.var 7))))) (.var 19)) (.mul (.add (.add (.mul (.var 12) (.var 5)) (.mul (.var 13) (.var 4))) (.add (.mul (.var 14) (.var 7)) (.mul (.var 15) (.var 6)))) (.var 18))))))
      (e2 := (.add (.add (.add (.add (.var 1) (.neg (.var 5))) (.neg (.add (.mul (.add (.mul (.var 8) (.var 4)) (.neg (.mul (.var 9) (.var 5)))) (.var 17)) (.mul (.add (.mul (.var 8) (.var 5)) (.mul (.var 9) (.var 4))) (.var 16))))) (.neg (.add (.mul (.add (.mul (.var 12) (.var 4)) (.neg (.mul (.var 13) (.var 5)))) (.var 19)) (.mul (.add (.mul (.var 12) (.var 5)) (.mul (.var 13) (.var 4))) (.var 18))))) (.add (.add (.add (.var 3) (.neg (.var 7))) (.neg (.add (.mul (.add (.mul (.var 10) (.var 6)) (.neg (.mul (.var 11) (.var 7)))) (.var 17)) (.mul (.add (.mul (.var 10) (.var 7)) (.mul (.var 11) (.var 6))) (.var 16))))) (.neg (.add (.mul (.add (.mul (.var 14) (.var 6)) (.neg (.mul (.var 15) (.var 7)))) (.var 19)) (.mul (.add (.mul (.var 14) (.var 7)) (.mul (.var 15) (.var 6))) (.var 18)))))))
      (by decide +kernel)⟩

theorem gT_resp (w : C) : ∀ x y, R.Eqv x y → Eqv (gT w x) (gT w y) := fun _ _ h =>
  add_respects (thT_respects_u w 0 (R.rpos_respects h)) (thT_respects_u w 1 (R.rpos_respects h))

theorem gT_at {w : C} {x : R} (hx : R.Le (R.ofQ 0) x) :
    Eqv (gT w x) (thPhi w (R.exp (R.Lm 0)) x + thPhi w (R.exp (R.Lm 1)) x) :=
  add_respects (thT_respects_u w 0 (R.rpos_of_nonneg hx)) (thT_respects_u w 1 (R.rpos_of_nonneg hx))

theorem split3T_alg (A0 A1 B0 B1 a0 a1 s0 s1 t0 t1 Y Z W : C) :
    Eqv ((((((A0 + A1) + (-(B0 + B1))) + (-(((a0 * B0) + (a1 * B1)) * Y))) + (-(((s0 * B0) + (s1 * B1)) * Z))) + (-(((t0 * B0) + (t1 * B1)) * W)))) ((((((A0 + (-B0)) + (-((a0 * B0) * Y))) + (-((s0 * B0) * Z))) + (-((t0 * B0) * W))) + ((((A1 + (-B1)) + (-((a1 * B1) * Y))) + (-((s1 * B1) * Z))) + (-((t1 * B1) * W))))) :=
  ⟨RE.eqvQ [(A0).re, (A0).im, (A1).re, (A1).im, (B0).re, (B0).im, (B1).re, (B1).im, (a0).re, (a0).im, (a1).re, (a1).im, (s0).re, (s0).im, (s1).re, (s1).im, (t0).re, (t0).im, (t1).re, (t1).im, (Y).re, (Y).im, (Z).re, (Z).im, (W).re, (W).im]
      (e1 := (.add (.add (.add (.add (.add (.var 0) (.var 2)) (.neg (.add (.var 4) (.var 6)))) (.neg (.add (.mul (.add (.add (.mul (.var 8) (.var 4)) (.neg (.mul (.var 9) (.var 5)))) (.add (.mul (.var 10) (.var 6)) (.neg (.mul (.var 11) (.var 7))))) (.var 20)) (.neg (.mul (.add (.add (.mul (.var 8) (.var 5)) (.mul (.var 9) (.var 4))) (.add (.mul (.var 10) (.var 7)) (.mul (.var 11) (.var 6)))) (.var 21)))))) (.neg (.add (.mul (.add (.add (.mul (.var 12) (.var 4)) (.neg (.mul (.var 13) (.var 5)))) (.add (.mul (.var 14) (.var 6)) (.neg (.mul (.var 15) (.var 7))))) (.var 22)) (.neg (.mul (.add (.add (.mul (.var 12) (.var 5)) (.mul (.var 13) (.var 4))) (.add (.mul (.var 14) (.var 7)) (.mul (.var 15) (.var 6)))) (.var 23)))))) (.neg (.add (.mul (.add (.add (.mul (.var 16) (.var 4)) (.neg (.mul (.var 17) (.var 5)))) (.add (.mul (.var 18) (.var 6)) (.neg (.mul (.var 19) (.var 7))))) (.var 24)) (.neg (.mul (.add (.add (.mul (.var 16) (.var 5)) (.mul (.var 17) (.var 4))) (.add (.mul (.var 18) (.var 7)) (.mul (.var 19) (.var 6)))) (.var 25)))))))
      (e2 := (.add (.add (.add (.add (.add (.var 0) (.neg (.var 4))) (.neg (.add (.mul (.add (.mul (.var 8) (.var 4)) (.neg (.mul (.var 9) (.var 5)))) (.var 20)) (.neg (.mul (.add (.mul (.var 8) (.var 5)) (.mul (.var 9) (.var 4))) (.var 21)))))) (.neg (.add (.mul (.add (.mul (.var 12) (.var 4)) (.neg (.mul (.var 13) (.var 5)))) (.var 22)) (.neg (.mul (.add (.mul (.var 12) (.var 5)) (.mul (.var 13) (.var 4))) (.var 23)))))) (.neg (.add (.mul (.add (.mul (.var 16) (.var 4)) (.neg (.mul (.var 17) (.var 5)))) (.var 24)) (.neg (.mul (.add (.mul (.var 16) (.var 5)) (.mul (.var 17) (.var 4))) (.var 25)))))) (.add (.add (.add (.add (.var 2) (.neg (.var 6))) (.neg (.add (.mul (.add (.mul (.var 10) (.var 6)) (.neg (.mul (.var 11) (.var 7)))) (.var 20)) (.neg (.mul (.add (.mul (.var 10) (.var 7)) (.mul (.var 11) (.var 6))) (.var 21)))))) (.neg (.add (.mul (.add (.mul (.var 14) (.var 6)) (.neg (.mul (.var 15) (.var 7)))) (.var 22)) (.neg (.mul (.add (.mul (.var 14) (.var 7)) (.mul (.var 15) (.var 6))) (.var 23)))))) (.neg (.add (.mul (.add (.mul (.var 18) (.var 6)) (.neg (.mul (.var 19) (.var 7)))) (.var 24)) (.neg (.mul (.add (.mul (.var 18) (.var 7)) (.mul (.var 19) (.var 6))) (.var 25))))))))
      (by decide +kernel),
    RE.eqvQ [(A0).re, (A0).im, (A1).re, (A1).im, (B0).re, (B0).im, (B1).re, (B1).im, (a0).re, (a0).im, (a1).re, (a1).im, (s0).re, (s0).im, (s1).re, (s1).im, (t0).re, (t0).im, (t1).re, (t1).im, (Y).re, (Y).im, (Z).re, (Z).im, (W).re, (W).im]
      (e1 := (.add (.add (.add (.add (.add (.var 1) (.var 3)) (.neg (.add (.var 5) (.var 7)))) (.neg (.add (.mul (.add (.add (.mul (.var 8) (.var 4)) (.neg (.mul (.var 9) (.var 5)))) (.add (.mul (.var 10) (.var 6)) (.neg (.mul (.var 11) (.var 7))))) (.var 21)) (.mul (.add (.add (.mul (.var 8) (.var 5)) (.mul (.var 9) (.var 4))) (.add (.mul (.var 10) (.var 7)) (.mul (.var 11) (.var 6)))) (.var 20))))) (.neg (.add (.mul (.add (.add (.mul (.var 12) (.var 4)) (.neg (.mul (.var 13) (.var 5)))) (.add (.mul (.var 14) (.var 6)) (.neg (.mul (.var 15) (.var 7))))) (.var 23)) (.mul (.add (.add (.mul (.var 12) (.var 5)) (.mul (.var 13) (.var 4))) (.add (.mul (.var 14) (.var 7)) (.mul (.var 15) (.var 6)))) (.var 22))))) (.neg (.add (.mul (.add (.add (.mul (.var 16) (.var 4)) (.neg (.mul (.var 17) (.var 5)))) (.add (.mul (.var 18) (.var 6)) (.neg (.mul (.var 19) (.var 7))))) (.var 25)) (.mul (.add (.add (.mul (.var 16) (.var 5)) (.mul (.var 17) (.var 4))) (.add (.mul (.var 18) (.var 7)) (.mul (.var 19) (.var 6)))) (.var 24))))))
      (e2 := (.add (.add (.add (.add (.add (.var 1) (.neg (.var 5))) (.neg (.add (.mul (.add (.mul (.var 8) (.var 4)) (.neg (.mul (.var 9) (.var 5)))) (.var 21)) (.mul (.add (.mul (.var 8) (.var 5)) (.mul (.var 9) (.var 4))) (.var 20))))) (.neg (.add (.mul (.add (.mul (.var 12) (.var 4)) (.neg (.mul (.var 13) (.var 5)))) (.var 23)) (.mul (.add (.mul (.var 12) (.var 5)) (.mul (.var 13) (.var 4))) (.var 22))))) (.neg (.add (.mul (.add (.mul (.var 16) (.var 4)) (.neg (.mul (.var 17) (.var 5)))) (.var 25)) (.mul (.add (.mul (.var 16) (.var 5)) (.mul (.var 17) (.var 4))) (.var 24))))) (.add (.add (.add (.add (.var 3) (.neg (.var 7))) (.neg (.add (.mul (.add (.mul (.var 10) (.var 6)) (.neg (.mul (.var 11) (.var 7)))) (.var 21)) (.mul (.add (.mul (.var 10) (.var 7)) (.mul (.var 11) (.var 6))) (.var 20))))) (.neg (.add (.mul (.add (.mul (.var 14) (.var 6)) (.neg (.mul (.var 15) (.var 7)))) (.var 23)) (.mul (.add (.mul (.var 14) (.var 7)) (.mul (.var 15) (.var 6))) (.var 22))))) (.neg (.add (.mul (.add (.mul (.var 18) (.var 6)) (.neg (.mul (.var 19) (.var 7)))) (.var 25)) (.mul (.add (.mul (.var 18) (.var 7)) (.mul (.var 19) (.var 6))) (.var 24)))))))
      (by decide +kernel)⟩

theorem xmP_alg1 (m d : Q) : Q.Eqv (m + d + -m) d := by pring

theorem xmP_alg2 (m d : Q) : Q.Eqv (-d) (m + -d + -m) := by pring

theorem abs_xmP {m δ : Q} {x : R} (h1 : R.Le (R.ofQ (m + -δ)) x) (h2 : R.Le x (R.ofQ (m + δ))) :
    R.Le (R.abs (x + -R.ofQ m)) (R.ofQ δ) := by
  refine R.abs_le_of_two ?_ ?_
  · refine R.le_trans (R.le_of_eqv ?_) (R.add_le_add h1 (R.le_refl (-R.ofQ m)))
    exact RE.eqv [] (e1 := .const (-δ)) (e2 := .add (.const (m + -δ)) (.neg (.const m))) fun _ => xmP_alg2 m δ
  · refine R.le_trans (R.add_le_add h2 (R.le_refl _)) (R.le_of_eqv ?_)
    exact RE.eqv [] (e1 := .add (.const (m + δ)) (.neg (.const m))) (e2 := .const δ) fun _ => xmP_alg1 m δ

theorem addmul_alg (a b v : Q) : Q.Eqv (a * v + b * v) ((a + b) * v) := by pring

/-- **The quartic remainder of `g_w` on the piece**: the cubic Taylor polynomial is off by at most
`pKw(m)·(x − m)⁴`. -/
theorem piece_remW {w : C} (hv : R.Le w.re (R.ofQ (invSucc 1))) (hN : R.Le (n1 w) (R.ofQ wN)) {p : Nat × Z}
    (h : errOK p = true) (x : R) (h1 : R.Le (R.ofQ (pMid p.1 + -pdel)) x) (h2 : R.Le x (R.ofQ (pMid p.1 + pdel))) :
    R.Le (n1 (gT w x + -gT w (R.ofQ (pMid p.1)) + -(D1w w (pMid p.1) * ofR (x + -R.ofQ (pMid p.1))) +
      -sqG (D2w w (pMid p.1)) (pMid p.1) x + -cubG (D3w w (pMid p.1)) (pMid p.1) x))
      (R.ofQ (pKw (pMid p.1)) * ((x + -R.ofQ (pMid p.1)) * (x + -R.ofQ (pMid p.1)) * (x + -R.ofQ (pMid p.1)) *
        (x + -R.ofQ (pMid p.1)))) := by
  obtain ⟨_, hpt, h3, h4, h5, _⟩ := errOK_parts h
  generalize hm : pMid p.1 = m at hpt h4 h5 h1 h2 ⊢
  have hlo : Q.Le 0 (m + -pdel) := by rw [← hm]; exact Q.le_of_le_of_eqv (pEnd_nonneg _) (Q.eqv_symm' (pm_lo _))
  have hx0 : R.Le (R.ofQ 0) x := R.le_trans (R.ofQ_le hlo) h1
  have hm0 : Q.Le 0 m := (ptOK_parts hpt).1
  have hh : R.Le (R.abs (x + -R.ofQ m)) (R.ofQ pdel) := abs_xmP h1 h2
  have eD_spec := (expEnc_spec h3).2
  have hp := ptOK_parts hpt
  have F0 := Fm_bound hv hpt (c := 0) hp.2.2.2.2.1
  have F1 := Fm_bound hv hpt (c := 1) hp.2.2.2.2.2.2.1
  have C0 := quart_rem (v := w) (Cc := R.exp (R.Lm 0)) (R.exp_nonneg _) (x := x) (m := R.ofQ m) hh hN
    (y_bounds hpt 0).2 F0 eD_spec (expEnc_spec h4).2
  have C1 := quart_rem (v := w) (Cc := R.exp (R.Lm 1)) (R.exp_nonneg _) (x := x) (m := R.ofQ m) hh hN
    (y_bounds hpt 1).2 F1 eD_spec (expEnc_spec h5).2
  refine R.le_of_eqv_of_le (n1_respects ?_) (R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add C0 C1)
    (R.le_of_eqv ?_)))
  · exact eqv_trans (add_respects (add_respects (add_respects (add_respects (gT_at hx0)
      (neg_respects (gT_at (R.ofQ_le hm0)))) (eqv_refl _)) (eqv_refl _)) (eqv_refl _))
      (split3T_alg _ _ _ _ _ _ _ _ _ _ _ _ _)
  · exact RE.eqv [(x + -R.ofQ m) * (x + -R.ofQ m) * (x + -R.ofQ m) * (x + -R.ofQ m)]
      (e1 := .add (.mul (.const (quartK wN (zyU 0 m) (pFm 0 m) eD (pEAw 0 m))) (.var 0))
        (.mul (.const (quartK wN (zyU 1 m) (pFm 1 m) eD (pEAw 1 m))) (.var 0)))
      (e2 := .mul (.const (pKw m)) (.var 0)) fun v => addmul_alg _ _ (v 0)

theorem pEnd_le_pMid (j : Nat) : Q.Le (pMid j + -pdel) (pMid j) :=
  Q.le_of_eqv_of_le (Q.eqv_symm' (pm_lo j)) (Q.frac_le_frac (Z.ofNat_le (Nat.le_add_right (6 * j) 3)) 3999)

theorem pMid_le_pEnd (j : Nat) : Q.Le (pMid j) (pMid j + pdel) :=
  Q.le_of_le_of_eqv (Q.frac_le_frac (Z.ofNat_le (Nat.add_le_add_left (show 3 ≤ 6 by decide) (6 * j))) 3999)
    (Q.eqv_symm' (pm_hi j))

/-- **The midpoint term of piece `j`.** -/
abbrev Tj (w : C) (j : Nat) : C :=
  gT w (R.ofQ (pMid j)) * ofR (R.ofQ (pdel + pdel)) + D2w w (pMid j) * ofR (R.ofQ (pdel * pdel * pdel * invSucc 2))

/-- **One certified piece.** -/
theorem piece_w {w : C} (hv : R.Le w.re (R.ofQ (invSucc 1))) (hN : R.Le (n1 w) (R.ofQ wN)) {p : Nat × Z}
    (h : errOK p = true) (hj : p.1 + 1 ≤ 2000) :
    R.Le (n1 (intI (gT w) (gT_uci w) (pEnd_abs (Nat.le_of_succ_le hj)) (pEnd_abs hj) + -Tj w p.1))
      (R.ofQ (qS p.2)) := by
  obtain ⟨hlt, _, _, _, _, h6⟩ := errOK_parts h
  have ha : Q.Le (Q.abs (pMid p.1 + -pdel)) (qn 3) :=
    Q.le_of_eqv_of_le (Q.abs_respects (Q.eqv_symm' (pm_lo _))) (pEnd_abs (Nat.le_of_succ_le hj))
  have hb : Q.Le (Q.abs (pMid p.1 + pdel)) (qn 3) :=
    Q.le_of_eqv_of_le (Q.abs_respects (Q.eqv_symm' (pm_hi _))) (pEnd_abs hj)
  have mp := midpt3 (gT_uci w) (gT_resp w) (by decide) (by decide : Q.Le 0 pdel) (pMid_abs hlt) ha hb
    (D1w w (pMid p.1)) (D2w w (pMid p.1)) (D3w w (pMid p.1)) (piece_remW hv hN h)
  have e := intI_endpoints (gT_uci w) (gT_uci w) (gT_resp w) (pm_lo _) (pm_hi _) ha hb
    (pEnd_abs (Nat.le_of_succ_le hj)) (pEnd_abs hj)
  exact R.le_trans (R.le_of_eqv_of_le (n1_respects (add_respects (eqv_symm e) (eqv_refl _))) mp) (R.ofQ_le h6)

/-! ## Runs of pieces -/

/-- **A run of errors**: consecutive pieces `a, a+1, …`, each checked. -/
noncomputable def runE (ps : List (Nat × Z)) : Nat → Bool :=
  List.rec (fun _ => true) (fun p _ ih a => decide (p.1 = a) && errOK p && ih (a + 1)) ps
noncomputable def sumEr (ps : List (Nat × Z)) : Z := List.rec 0 (fun p _ s => p.2 + s) ps

theorem runE_nil (a : Nat) : runE [] a = true := rfl

theorem runE_cons {p : Nat × Z} {ps : List (Nat × Z)} {a : Nat} (h1 : p.1 = a) (h2 : errOK p = true)
    (h3 : runE ps (a + 1) = true) : runE (p :: ps) a = true := by
  show (decide (p.1 = a) && errOK p && runE ps (a + 1)) = true
  rw [h2, h3, decide_eq_true h1]
  rfl

theorem len_succ_eq (a : Nat) {α : Type} (p : α) (ps : List α) : a + 1 + ps.length = a + (p :: ps).length := by
  rw [Nat.add_assoc, Nat.add_comm 1]; rfl

theorem runE_append (l1 l2 : List (Nat × Z)) : ∀ a, runE l1 a = true → runE l2 (a + l1.length) = true →
    runE (l1 ++ l2) a = true := by
  induction l1 with
  | nil => intro a _ h2; exact h2
  | cons p ps ih =>
    intro a h1 h2
    have h1' : (decide (p.1 = a) && errOK p && runE ps (a + 1)) = true := h1
    have b1 := xe_band h1'
    have b2 := xe_band b1.1
    refine runE_cons (of_decide_eq_true b2.1) b2.2 (ih (a + 1) b1.2 ?_)
    rw [len_succ_eq a p ps]; exact h2

/-- **The midpoint sum** `Σ_{j=a}^{a+n−1} T_j(w)`. -/
def TsumW (w : C) : Nat → Nat → C
  | _, 0 => ofR (R.ofQ 0)
  | a, n + 1 => Tj w a + TsumW w (a + 1) n

theorem intI_pEnd {w : C} {i j i' j' : Nat} (hi : i = i') (hj : j = j') (ha : Q.Le (Q.abs (pEnd i)) (qn 3))
    (hb : Q.Le (Q.abs (pEnd j)) (qn 3)) (ha' : Q.Le (Q.abs (pEnd i')) (qn 3)) (hb' : Q.Le (Q.abs (pEnd j')) (qn 3)) :
    Eqv (intI (gT w) (gT_uci w) ha hb) (intI (gT w) (gT_uci w) ha' hb') := by
  subst hi; subst hj; exact eqv_refl _

theorem sum2_alg (X Y T S : C) : Eqv ((X + Y) + -(T + S)) ((X + -T) + (Y + -S)) :=
  ⟨RE.eqvQ [(X).re, (X).im, (Y).re, (Y).im, (T).re, (T).im, (S).re, (S).im]
      (e1 := (.add (.add (.var 0) (.var 2)) (.neg (.add (.var 4) (.var 6)))))
      (e2 := (.add (.add (.var 0) (.neg (.var 4))) (.add (.var 2) (.neg (.var 6)))))
      (by decide +kernel),
    RE.eqvQ [(X).re, (X).im, (Y).re, (Y).im, (T).re, (T).im, (S).re, (S).im]
      (e1 := (.add (.add (.var 1) (.var 3)) (.neg (.add (.var 5) (.var 7)))))
      (e2 := (.add (.add (.var 1) (.neg (.var 5))) (.add (.var 3) (.neg (.var 7)))))
      (by decide +kernel)⟩

theorem add0_algW (X T : C) : Eqv (X + -(T + ofR (R.ofQ 0))) (X + -T) :=
  ⟨RE.eqvQ [(X).re, (X).im, (T).re, (T).im]
      (e1 := (.add (.var 0) (.neg (.add (.var 2) (.const 0)))))
      (e2 := (.add (.var 0) (.neg (.var 2))))
      (by decide +kernel),
    RE.eqvQ [(X).re, (X).im, (T).re, (T).im]
      (e1 := (.add (.var 1) (.neg (.add (.var 3) (.const 0)))))
      (e2 := (.add (.var 1) (.neg (.var 3))))
      (by decide +kernel)⟩

theorem qS_add (n s : Z) : Q.Eqv (qS n + qS s) (qS (n + s)) := by unfold qS; pring

theorem qS_add0 (n : Z) : Q.Eqv (qS n) (qS (n + 0)) := by unfold qS; pring

/-- **A certified run**: `|∫ g_w − Σ T_j(w)| ≤ Σ e_j`. -/
theorem runE_int {w : C} (hv : R.Le w.re (R.ofQ (invSucc 1))) (hN : R.Le (n1 w) (R.ofQ wN)) :
    ∀ (ps : List (Nat × Z)) (a : Nat), ps ≠ [] → (h : a + ps.length ≤ 2000) → runE ps a = true →
      R.Le (n1 (intI (gT w) (gT_uci w) (pEnd_abs (Nat.le_trans (Nat.le_add_right a _) h)) (pEnd_abs h) +
        -TsumW w a ps.length)) (R.ofQ (qS (sumEr ps))) := by
  intro ps
  induction ps with
  | nil => intro _ h0; exact absurd rfl h0
  | cons p ps ihn =>
    intro a _ h hok
    have hok' : (decide (p.1 = a) && errOK p && runE ps (a + 1)) = true := hok
    have b1 := xe_band hok'
    have b2 := xe_band b1.1
    have he : p.1 = a := of_decide_eq_true b2.1
    have hc := b2.2
    have hr := b1.2
    have h1 : p.1 + 1 ≤ 2000 := by
      rw [he]; exact Nat.le_trans (Nat.add_le_add_left (Nat.le_add_left 1 ps.length) a) h
    have pg := piece_w hv hN hc h1
    have hs : sumEr (p :: ps) = p.2 + sumEr ps := rfl
    rw [hs]
    have eT : Eqv (-Tj w a) (-Tj w p.1) := by rw [he]; exact eqv_refl _
    cases ps with
    | nil =>
      have eI := intI_pEnd (w := w) he (show p.1 + 1 = a + [p].length by rw [he]; rfl)
        (pEnd_abs (Nat.le_of_succ_le h1)) (pEnd_abs h1) (pEnd_abs (Nat.le_trans (Nat.le_add_right a _) h)) (pEnd_abs h)
      have hT : TsumW w a [p].length = Tj w a + ofR (R.ofQ 0) := rfl
      rw [hT]
      refine R.le_trans (R.le_of_eqv_of_le (n1_respects ?_) pg) (R.ofQ_le (Q.le_of_eqv ?_))
      · exact eqv_trans (add0_algW _ _) (add_respects (eqv_symm eI) eT)
      · exact qS_add0 p.2
    | cons p' ps' =>
      have h2 : a + 1 + (p' :: ps').length ≤ 2000 := by rw [len_succ_eq a p (p' :: ps')]; exact h
      have ih := ihn (a + 1) (List.cons_ne_nil _ _) h2 hr
      have hlt1 : a < a + 1 := Nat.lt_succ_self a
      have hlt2 : a + 1 < a + 1 + (p' :: ps').length := Nat.lt_succ_of_le (Nat.le_add_right (a + 1) ps'.length)
      have sp := intI_split (gT_uci w) (fun h => gT_resp w _ _ h) (pEnd_abs (Nat.le_trans (Nat.le_add_right a _) h))
        (pEnd_abs (Nat.le_trans (Nat.le_add_right (a + 1) _) h2)) (pEnd_abs h2) (pEnd_lt hlt1) (pEnd_lt hlt2)
      have eB := intI_pEnd (w := w) (i := a) (j := a + 1 + (p' :: ps').length) (i' := a)
        (j' := a + (p :: p' :: ps').length) rfl (len_succ_eq a p (p' :: ps'))
        (pEnd_abs (Nat.le_trans (Nat.le_add_right a _) h)) (pEnd_abs h2)
        (pEnd_abs (Nat.le_trans (Nat.le_add_right a _) h)) (pEnd_abs h)
      have eP := intI_pEnd (w := w) he (show p.1 + 1 = a + 1 by rw [he]) (pEnd_abs (Nat.le_of_succ_le h1)) (pEnd_abs h1)
        (pEnd_abs (Nat.le_trans (Nat.le_add_right a _) h)) (pEnd_abs (Nat.le_trans (Nat.le_add_right (a + 1) _) h2))
      have pg' := R.le_of_eqv_of_le (n1_respects (add_respects (eqv_symm eP) eT)) pg
      have hT : TsumW w a (p :: p' :: ps').length = Tj w a + TsumW w (a + 1) (p' :: ps').length := rfl
      rw [hT]
      refine R.le_trans (R.le_of_eqv_of_le (n1_respects ?_) (normAddB pg' ih)) (R.ofQ_le (Q.le_of_eqv (qS_add _ _)))
      exact eqv_trans (add_respects (eqv_trans (eqv_symm eB) sp) (eqv_refl _)) (sum2_alg _ _ _ _)

end C

end TDLean.PureReal
