/-
  TDLean.Constructive.CxThetaPiece -- **W281b / W564c / W566: the third-order midpoint rule on every piece,
  for every `w` in the box**.

  For `Re w ≤ 1/2`, `‖w‖ ≤ 121/8` and a piece `[6j/4000, (6j+6)/4000]` with midpoint `m = (6j+3)/4000`:

      |∫_piece g_w − T_j(w)| ≤ e_j,   T_j(w) = 2δ·g_w(m) + (δ³/3)·Σ_c ((w − y_c)² − y_c)Φ_c,w(m)

  (`Cx.piece_w`), where `e_j` is a stored integer (scale `10²⁰`) checked by the kernel against
  `(2/5)δ⁵` times the quartic remainder constant `Cx.quart_rem` of both theta terms, with rational
  data that depend only on `m` (`Cx.errOK`): `‖w‖ ≤ 121/8` covers the four centres of the model, so one
  certificate serves all. W566 doubled the grid to 2000 pieces (half-width `3/4000`). The midpoint term is that of W281 (the cubic Taylor term integrates to `0`);
  only the bound changed, from the second-order rule with the cubic remainder (`Σe_j ≈ 6.8·10⁻⁸` at
  `‖w‖ ≤ 9`) to the weighted third-order rule (`Σe_j ≈ 8·10⁻¹¹` at `‖w‖ ≤ 12`).
  Runs of pieces glue: `|∫_{6a/4000}^{6(a+n)/4000} g_w − Σⱼ T_j(w)| ≤ Σⱼ e_j` (`Cx.runE_int`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxThetaTrunc
import TDLean.Constructive.CxThetaQuart
import TDLean.Constructive.CxMidpoint3
import TDLean.Core.Ring
import TDLean.Core.CompileRec

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The piece data -/

/-- Half-width `3/4000` and the piece ends `6j/4000`. -/
abbrev pdel : Q := ⟨3, 4000, by decide⟩
def pEnd (j : Nat) : Q := ⟨((6 * j : Nat) : Int), 4000, by decide⟩

/-- `e^δ ≤ eD`. -/
abbrev eD : Q := expHi pdel 20
/-- The norm bound of `w`: `|1/4| + |b| + ρ ≤ 121/8` for the four centres (`b ≤ 101/8`, `ρ = 9/4`). -/
abbrev wN : Q := ⟨121, 8, by decide⟩
/-- `‖Φ_c,w(m)‖ ≤ 2 e^{m/4} e^{m/4} e^{−y_c}`. -/
abbrev pFm (c : Nat) (m : Q) : Q := mq 2 * (ze4H m * (ze4H m * negHi (zyL c m)))
/-- The argument of `e^{Aδ}` and its bound. -/
abbrev pAarg (c : Nat) (m : Q) : Q := (wN + zyU c m * eD) * pdel
abbrev pEAw (c : Nat) (m : Q) : Q := expHi (pAarg c m) 30
/-- **The quartic remainder constant of the piece**, both terms. -/
abbrev pKw (m : Q) : Q :=
  quartK wN (zyU 0 m) (pFm 0 m) eD (pEAw 0 m) + quartK wN (zyU 1 m) (pFm 1 m) eD (pEAw 1 m)


/-- **The check of the error `e` of piece `j`.** -/
def errOK (p : Nat × Int) : Bool :=
  decide (p.1 < 2000) && ptOK (pMid p.1) && expOK pdel 20 && expOK (pAarg 0 (pMid p.1)) 30 &&
    expOK (pAarg 1 (pMid p.1)) 30 &&
    decide (Q.Le (pKw (pMid p.1) * (pdel * pdel * pdel * pdel * pdel) * (invSucc 4 + invSucc 4)) (qS p.2))

theorem errOK_parts {p : Nat × Int} (h : errOK p = true) :
    p.1 < 2000 ∧ ptOK (pMid p.1) = true ∧ expOK pdel 20 = true ∧ expOK (pAarg 0 (pMid p.1)) 30 = true ∧
      expOK (pAarg 1 (pMid p.1)) 30 = true ∧
      Q.Le (pKw (pMid p.1) * (pdel * pdel * pdel * pdel * pdel) * (invSucc 4 + invSucc 4)) (qS p.2) := by
  unfold errOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-! ## Grid facts -/

theorem pEnd_abs {j : Nat} (hj : j ≤ 2000) : Q.Le (Q.abs (pEnd j)) (mq 3) := by
  show ((6 * j : Nat) : Int) * 1 ≤ 3 * 4000
  omega

theorem pm_lo (j : Nat) : Q.Eqv (pMid j + -pdel) (pEnd j) := by
  unfold Q.Eqv pMid pEnd
  simp only [add_num, add_den, neg_num, neg_den, Int.natCast_mul]
  iring

theorem pm_hi (j : Nat) : Q.Eqv (pMid j + pdel) (pEnd (j + 1)) := by
  unfold Q.Eqv pMid pEnd
  simp only [add_num, add_den, Int.natCast_mul]
  iring

theorem pEnd_nonneg (j : Nat) : Q.Le 0 (pEnd j) := by
  show (0 : Int) * 4000 ≤ ((6 * j : Nat) : Int) * 1
  omega

theorem pEnd_lt {i j : Nat} (h : i < j) : Q.Lt (pEnd i) (pEnd j) := by
  show ((6 * i : Nat) : Int) * ((4000 : Nat) : Int) < ((6 * j : Nat) : Int) * ((4000 : Nat) : Int)
  omega

theorem pMid_abs {j : Nat} (hj : j < 2000) : Q.Le (Q.abs (pMid j)) (mq 3) := by
  show ((6 * j + 3 : Nat) : Int) * 1 ≤ 3 * 4000
  omega

/-! ## Bounds at the midpoint -/

/-- The term `Φ_c,w(m)`. -/
abbrev Φw (w : Cx) (c : Nat) (m : Q) : Cx := thPhi w (R.exp (R.Lm c)) (R.ofQ m)
/-- The two Taylor data of the piece. -/
abbrev D1w (w : Cx) (m : Q) : Cx :=
  (w + -ofR (tY 0 m)) * Φw w 0 m + (w + -ofR (tY 1 m)) * Φw w 1 m
abbrev D2w (w : Cx) (m : Q) : Cx :=
  ((w + -ofR (tY 0 m)) * (w + -ofR (tY 0 m)) + -ofR (tY 0 m)) * Φw w 0 m +
    ((w + -ofR (tY 1 m)) * (w + -ofR (tY 1 m)) + -ofR (tY 1 m)) * Φw w 1 m
/-- The third Taylor datum, `Σ_c (a_c³ − 3a_c y_c − y_c)Φ_c,w(m)`, `a_c = w − y_c`. -/
abbrev D3w (w : Cx) (m : Q) : Cx :=
  ((w + -ofR (tY 0 m)) * (w + -ofR (tY 0 m)) * (w + -ofR (tY 0 m)) +
      -((w + -ofR (tY 0 m)) * ofR (tY 0 m) + (w + -ofR (tY 0 m)) * ofR (tY 0 m) + (w + -ofR (tY 0 m)) * ofR (tY 0 m)) +
      -ofR (tY 0 m)) * Φw w 0 m +
    ((w + -ofR (tY 1 m)) * (w + -ofR (tY 1 m)) * (w + -ofR (tY 1 m)) +
      -((w + -ofR (tY 1 m)) * ofR (tY 1 m) + (w + -ofR (tY 1 m)) * ofR (tY 1 m) + (w + -ofR (tY 1 m)) * ofR (tY 1 m)) +
      -ofR (tY 1 m)) * Φw w 1 m

/-- `Re(wx − Ce^x) ≤ x/2 − Ce^x` for `Re w ≤ 1/2`, `x ≥ 0`. -/
theorem re_thC {w : Cx} (hv : R.Le w.re (R.ofQ (invSucc 1))) {x : R} (hx0 : R.Le (R.ofQ 0) x) (C : R) :
    R.Le (w * ofR x + -ofR (C * R.exp x)).re (R.ofQ (invSucc 1) * x + -(C * R.exp x)) := by
  show R.Le (w.re * x + -(w.im * R.ofQ 0) + -(C * R.exp x)) _
  refine R.le_trans (R.add_le_add (R.add_le_add (R.mul_le_mul_nonneg hv hx0) (R.le_refl _)) (R.le_refl _))
    (R.le_of_eqv ?_)
  exact RE.eqv [x, w.im, C * R.exp x]
    (e1 := .add (.add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.var 1) (.const 0)))) (.neg (.var 2)))
    (e2 := .add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.var 2))) fun v => by qrh2

/-- **`‖Φ_c,w(m)‖ ≤ pFm`.** -/
theorem Fm_bound {w : Cx} (hv : R.Le w.re (R.ofQ (invSucc 1))) {m : Q} (h : ptOK m = true) {c : Nat}
    (hhi : negHiOK (zyL c m) = true) : R.Le (norm (Φw w c m)) (R.ofQ (pFm c m)) := by
  obtain ⟨h0, h2, _⟩ := ptOK_parts h
  have e4 := (expEnc_spec h2).2
  have y1 := (y_bounds h c).1
  have n2 : R.Le (R.exp (-tY c m)) (R.ofQ (negHi (zyL c m))) :=
    R.le_trans (R.exp_mono (R.neg_le_neg y1)) (negHi_spec hhi)
  have hre := re_thC hv (R.ofQ_le h0) (R.exp (R.Lm c)) (x := R.ofQ m)
  have earg : R.Eqv (R.ofQ (invSucc 1) * R.ofQ m + -(R.exp (R.Lm c) * R.exp (R.ofQ m)))
      (R.ofQ (m * invSucc 3) + (R.ofQ (m * invSucc 3) + -tY c m)) :=
    RE.eqv [tY c m] (e1 := .add (.mul (.const (invSucc 1)) (.const m)) (.neg (.var 0)))
      (e2 := .add (.const (m * invSucc 3)) (.add (.const (m * invSucc 3)) (.neg (.var 0)))) fun v => by qrc
  have ee : R.Eqv (R.exp (R.ofQ (invSucc 1) * R.ofQ m + -(R.exp (R.Lm c) * R.exp (R.ofQ m))))
      (R.exp (R.ofQ (m * invSucc 3)) * (R.exp (R.ofQ (m * invSucc 3)) * R.exp (-tY c m))) :=
    R.eqv_trans (R.exp_respects earg) (R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.eqv_refl _) (R.exp_add _ _)))
  have inner := prod_hi e4 n2 (R.exp_nonneg _) (R.exp_nonneg _)
  have outer := prod_hi e4 inner (R.exp_nonneg _) (R.mul_nonneg (R.exp_nonneg _) (R.exp_nonneg _))
  refine R.le_trans (norm_exp_le2 _) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2))
    (R.le_trans (R.exp_mono hre) (R.le_of_eqv_of_le ee outer))) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .mul (.const (mq 2)) (.const (ze4H m * (ze4H m * negHi (zyL c m)))))
    (e2 := .const (pFm c m)) fun _ => Q.eqv_refl _

theorem split2_alg (A0 A1 B0 B1 a0 a1 s0 s1 Y Z : Cx) :
    Eqv ((A0 + A1) + -(B0 + B1) + -((a0 * B0 + a1 * B1) * Y) + -((s0 * B0 + s1 * B1) * Z))
      ((A0 + -B0 + -((a0 * B0) * Y) + -((s0 * B0) * Z)) + (A1 + -B1 + -((a1 * B1) * Y) + -((s1 * B1) * Z))) :=
  ⟨RE.eqv [(A0).re, (A0).im, (A1).re, (A1).im, (B0).re, (B0).im, (B1).re, (B1).im, (a0).re, (a0).im, (a1).re, (a1).im, (s0).re, (s0).im, (s1).re, (s1).im, (Y).re, (Y).im, (Z).re, (Z).im]
      (e1 := (.add (.add (.add (.add (.var 0) (.var 2)) (.neg (.add (.var 4) (.var 6)))) (.neg (.add (.mul (.add (.add (.mul (.var 8) (.var 4)) (.neg (.mul (.var 9) (.var 5)))) (.add (.mul (.var 10) (.var 6)) (.neg (.mul (.var 11) (.var 7))))) (.var 16)) (.neg (.mul (.add (.add (.mul (.var 8) (.var 5)) (.mul (.var 9) (.var 4))) (.add (.mul (.var 10) (.var 7)) (.mul (.var 11) (.var 6)))) (.var 17)))))) (.neg (.add (.mul (.add (.add (.mul (.var 12) (.var 4)) (.neg (.mul (.var 13) (.var 5)))) (.add (.mul (.var 14) (.var 6)) (.neg (.mul (.var 15) (.var 7))))) (.var 18)) (.neg (.mul (.add (.add (.mul (.var 12) (.var 5)) (.mul (.var 13) (.var 4))) (.add (.mul (.var 14) (.var 7)) (.mul (.var 15) (.var 6)))) (.var 19)))))))
      (e2 := (.add (.add (.add (.add (.var 0) (.neg (.var 4))) (.neg (.add (.mul (.add (.mul (.var 8) (.var 4)) (.neg (.mul (.var 9) (.var 5)))) (.var 16)) (.neg (.mul (.add (.mul (.var 8) (.var 5)) (.mul (.var 9) (.var 4))) (.var 17)))))) (.neg (.add (.mul (.add (.mul (.var 12) (.var 4)) (.neg (.mul (.var 13) (.var 5)))) (.var 18)) (.neg (.mul (.add (.mul (.var 12) (.var 5)) (.mul (.var 13) (.var 4))) (.var 19)))))) (.add (.add (.add (.var 2) (.neg (.var 6))) (.neg (.add (.mul (.add (.mul (.var 10) (.var 6)) (.neg (.mul (.var 11) (.var 7)))) (.var 16)) (.neg (.mul (.add (.mul (.var 10) (.var 7)) (.mul (.var 11) (.var 6))) (.var 17)))))) (.neg (.add (.mul (.add (.mul (.var 14) (.var 6)) (.neg (.mul (.var 15) (.var 7)))) (.var 18)) (.neg (.mul (.add (.mul (.var 14) (.var 7)) (.mul (.var 15) (.var 6))) (.var 19))))))))
      fun v => by qrc,
    RE.eqv [(A0).re, (A0).im, (A1).re, (A1).im, (B0).re, (B0).im, (B1).re, (B1).im, (a0).re, (a0).im, (a1).re, (a1).im, (s0).re, (s0).im, (s1).re, (s1).im, (Y).re, (Y).im, (Z).re, (Z).im]
      (e1 := (.add (.add (.add (.add (.var 1) (.var 3)) (.neg (.add (.var 5) (.var 7)))) (.neg (.add (.mul (.add (.add (.mul (.var 8) (.var 4)) (.neg (.mul (.var 9) (.var 5)))) (.add (.mul (.var 10) (.var 6)) (.neg (.mul (.var 11) (.var 7))))) (.var 17)) (.mul (.add (.add (.mul (.var 8) (.var 5)) (.mul (.var 9) (.var 4))) (.add (.mul (.var 10) (.var 7)) (.mul (.var 11) (.var 6)))) (.var 16))))) (.neg (.add (.mul (.add (.add (.mul (.var 12) (.var 4)) (.neg (.mul (.var 13) (.var 5)))) (.add (.mul (.var 14) (.var 6)) (.neg (.mul (.var 15) (.var 7))))) (.var 19)) (.mul (.add (.add (.mul (.var 12) (.var 5)) (.mul (.var 13) (.var 4))) (.add (.mul (.var 14) (.var 7)) (.mul (.var 15) (.var 6)))) (.var 18))))))
      (e2 := (.add (.add (.add (.add (.var 1) (.neg (.var 5))) (.neg (.add (.mul (.add (.mul (.var 8) (.var 4)) (.neg (.mul (.var 9) (.var 5)))) (.var 17)) (.mul (.add (.mul (.var 8) (.var 5)) (.mul (.var 9) (.var 4))) (.var 16))))) (.neg (.add (.mul (.add (.mul (.var 12) (.var 4)) (.neg (.mul (.var 13) (.var 5)))) (.var 19)) (.mul (.add (.mul (.var 12) (.var 5)) (.mul (.var 13) (.var 4))) (.var 18))))) (.add (.add (.add (.var 3) (.neg (.var 7))) (.neg (.add (.mul (.add (.mul (.var 10) (.var 6)) (.neg (.mul (.var 11) (.var 7)))) (.var 17)) (.mul (.add (.mul (.var 10) (.var 7)) (.mul (.var 11) (.var 6))) (.var 16))))) (.neg (.add (.mul (.add (.mul (.var 14) (.var 6)) (.neg (.mul (.var 15) (.var 7)))) (.var 19)) (.mul (.add (.mul (.var 14) (.var 7)) (.mul (.var 15) (.var 6))) (.var 18)))))))
      fun v => by qrc⟩

theorem gT_resp (w : Cx) : ∀ x y, R.Eqv x y → Eqv (gT w x) (gT w y) := fun _ _ h =>
  add_respects (thT_respects_u w 0 (R.rpos_respects h)) (thT_respects_u w 1 (R.rpos_respects h))

theorem gT_at {w : Cx} {x : R} (hx : R.Le (R.ofQ 0) x) :
    Eqv (gT w x) (thPhi w (R.exp (R.Lm 0)) x + thPhi w (R.exp (R.Lm 1)) x) :=
  add_respects (thT_respects_u w 0 (R.rpos_of_nonneg hx)) (thT_respects_u w 1 (R.rpos_of_nonneg hx))

theorem split3T_alg (A0 A1 B0 B1 a0 a1 s0 s1 t0 t1 Y Z W : Cx) :
    Eqv ((((((A0 + A1) + (-(B0 + B1))) + (-(((a0 * B0) + (a1 * B1)) * Y))) + (-(((s0 * B0) + (s1 * B1)) * Z))) + (-(((t0 * B0) + (t1 * B1)) * W)))) ((((((A0 + (-B0)) + (-((a0 * B0) * Y))) + (-((s0 * B0) * Z))) + (-((t0 * B0) * W))) + ((((A1 + (-B1)) + (-((a1 * B1) * Y))) + (-((s1 * B1) * Z))) + (-((t1 * B1) * W))))) :=
  ⟨RE.eqv [(A0).re, (A0).im, (A1).re, (A1).im, (B0).re, (B0).im, (B1).re, (B1).im, (a0).re, (a0).im, (a1).re, (a1).im, (s0).re, (s0).im, (s1).re, (s1).im, (t0).re, (t0).im, (t1).re, (t1).im, (Y).re, (Y).im, (Z).re, (Z).im, (W).re, (W).im]
      (e1 := (.add (.add (.add (.add (.add (.var 0) (.var 2)) (.neg (.add (.var 4) (.var 6)))) (.neg (.add (.mul (.add (.add (.mul (.var 8) (.var 4)) (.neg (.mul (.var 9) (.var 5)))) (.add (.mul (.var 10) (.var 6)) (.neg (.mul (.var 11) (.var 7))))) (.var 20)) (.neg (.mul (.add (.add (.mul (.var 8) (.var 5)) (.mul (.var 9) (.var 4))) (.add (.mul (.var 10) (.var 7)) (.mul (.var 11) (.var 6)))) (.var 21)))))) (.neg (.add (.mul (.add (.add (.mul (.var 12) (.var 4)) (.neg (.mul (.var 13) (.var 5)))) (.add (.mul (.var 14) (.var 6)) (.neg (.mul (.var 15) (.var 7))))) (.var 22)) (.neg (.mul (.add (.add (.mul (.var 12) (.var 5)) (.mul (.var 13) (.var 4))) (.add (.mul (.var 14) (.var 7)) (.mul (.var 15) (.var 6)))) (.var 23)))))) (.neg (.add (.mul (.add (.add (.mul (.var 16) (.var 4)) (.neg (.mul (.var 17) (.var 5)))) (.add (.mul (.var 18) (.var 6)) (.neg (.mul (.var 19) (.var 7))))) (.var 24)) (.neg (.mul (.add (.add (.mul (.var 16) (.var 5)) (.mul (.var 17) (.var 4))) (.add (.mul (.var 18) (.var 7)) (.mul (.var 19) (.var 6)))) (.var 25)))))))
      (e2 := (.add (.add (.add (.add (.add (.var 0) (.neg (.var 4))) (.neg (.add (.mul (.add (.mul (.var 8) (.var 4)) (.neg (.mul (.var 9) (.var 5)))) (.var 20)) (.neg (.mul (.add (.mul (.var 8) (.var 5)) (.mul (.var 9) (.var 4))) (.var 21)))))) (.neg (.add (.mul (.add (.mul (.var 12) (.var 4)) (.neg (.mul (.var 13) (.var 5)))) (.var 22)) (.neg (.mul (.add (.mul (.var 12) (.var 5)) (.mul (.var 13) (.var 4))) (.var 23)))))) (.neg (.add (.mul (.add (.mul (.var 16) (.var 4)) (.neg (.mul (.var 17) (.var 5)))) (.var 24)) (.neg (.mul (.add (.mul (.var 16) (.var 5)) (.mul (.var 17) (.var 4))) (.var 25)))))) (.add (.add (.add (.add (.var 2) (.neg (.var 6))) (.neg (.add (.mul (.add (.mul (.var 10) (.var 6)) (.neg (.mul (.var 11) (.var 7)))) (.var 20)) (.neg (.mul (.add (.mul (.var 10) (.var 7)) (.mul (.var 11) (.var 6))) (.var 21)))))) (.neg (.add (.mul (.add (.mul (.var 14) (.var 6)) (.neg (.mul (.var 15) (.var 7)))) (.var 22)) (.neg (.mul (.add (.mul (.var 14) (.var 7)) (.mul (.var 15) (.var 6))) (.var 23)))))) (.neg (.add (.mul (.add (.mul (.var 18) (.var 6)) (.neg (.mul (.var 19) (.var 7)))) (.var 24)) (.neg (.mul (.add (.mul (.var 18) (.var 7)) (.mul (.var 19) (.var 6))) (.var 25))))))))
      fun v => by qrc; try simp,
    RE.eqv [(A0).re, (A0).im, (A1).re, (A1).im, (B0).re, (B0).im, (B1).re, (B1).im, (a0).re, (a0).im, (a1).re, (a1).im, (s0).re, (s0).im, (s1).re, (s1).im, (t0).re, (t0).im, (t1).re, (t1).im, (Y).re, (Y).im, (Z).re, (Z).im, (W).re, (W).im]
      (e1 := (.add (.add (.add (.add (.add (.var 1) (.var 3)) (.neg (.add (.var 5) (.var 7)))) (.neg (.add (.mul (.add (.add (.mul (.var 8) (.var 4)) (.neg (.mul (.var 9) (.var 5)))) (.add (.mul (.var 10) (.var 6)) (.neg (.mul (.var 11) (.var 7))))) (.var 21)) (.mul (.add (.add (.mul (.var 8) (.var 5)) (.mul (.var 9) (.var 4))) (.add (.mul (.var 10) (.var 7)) (.mul (.var 11) (.var 6)))) (.var 20))))) (.neg (.add (.mul (.add (.add (.mul (.var 12) (.var 4)) (.neg (.mul (.var 13) (.var 5)))) (.add (.mul (.var 14) (.var 6)) (.neg (.mul (.var 15) (.var 7))))) (.var 23)) (.mul (.add (.add (.mul (.var 12) (.var 5)) (.mul (.var 13) (.var 4))) (.add (.mul (.var 14) (.var 7)) (.mul (.var 15) (.var 6)))) (.var 22))))) (.neg (.add (.mul (.add (.add (.mul (.var 16) (.var 4)) (.neg (.mul (.var 17) (.var 5)))) (.add (.mul (.var 18) (.var 6)) (.neg (.mul (.var 19) (.var 7))))) (.var 25)) (.mul (.add (.add (.mul (.var 16) (.var 5)) (.mul (.var 17) (.var 4))) (.add (.mul (.var 18) (.var 7)) (.mul (.var 19) (.var 6)))) (.var 24))))))
      (e2 := (.add (.add (.add (.add (.add (.var 1) (.neg (.var 5))) (.neg (.add (.mul (.add (.mul (.var 8) (.var 4)) (.neg (.mul (.var 9) (.var 5)))) (.var 21)) (.mul (.add (.mul (.var 8) (.var 5)) (.mul (.var 9) (.var 4))) (.var 20))))) (.neg (.add (.mul (.add (.mul (.var 12) (.var 4)) (.neg (.mul (.var 13) (.var 5)))) (.var 23)) (.mul (.add (.mul (.var 12) (.var 5)) (.mul (.var 13) (.var 4))) (.var 22))))) (.neg (.add (.mul (.add (.mul (.var 16) (.var 4)) (.neg (.mul (.var 17) (.var 5)))) (.var 25)) (.mul (.add (.mul (.var 16) (.var 5)) (.mul (.var 17) (.var 4))) (.var 24))))) (.add (.add (.add (.add (.var 3) (.neg (.var 7))) (.neg (.add (.mul (.add (.mul (.var 10) (.var 6)) (.neg (.mul (.var 11) (.var 7)))) (.var 21)) (.mul (.add (.mul (.var 10) (.var 7)) (.mul (.var 11) (.var 6))) (.var 20))))) (.neg (.add (.mul (.add (.mul (.var 14) (.var 6)) (.neg (.mul (.var 15) (.var 7)))) (.var 23)) (.mul (.add (.mul (.var 14) (.var 7)) (.mul (.var 15) (.var 6))) (.var 22))))) (.neg (.add (.mul (.add (.mul (.var 18) (.var 6)) (.neg (.mul (.var 19) (.var 7)))) (.var 25)) (.mul (.add (.mul (.var 18) (.var 7)) (.mul (.var 19) (.var 6))) (.var 24)))))))
      fun v => by qrc; try simp⟩

/-- `qrc` without `push_cast` (core `push_cast` loops on large constants here). -/
local macro "qrcN" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; try iring))

/-- `K₀X + K₁X = (K₀ + K₁)X`, with the constants kept abstract (so the kernel never unfolds
the large `quartK` values). -/
private theorem distK (K0 K1 : Q) (X : R) :
    R.Eqv (R.ofQ K0 * X + R.ofQ K1 * X) (R.ofQ (K0 + K1) * X) :=
  RE.eqv [X] (e1 := .add (.mul (.const K0) (.var 0)) (.mul (.const K1) (.var 0)))
    (e2 := .mul (.const (K0 + K1)) (.var 0)) fun v => by qrcN

/-- **The quartic remainder of `g_w` on the piece**: the cubic Taylor polynomial is off by at most
`pKw(m)·(x − m)⁴`. -/
theorem piece_remW {w : Cx} (hv : R.Le w.re (R.ofQ (invSucc 1))) (hN : R.Le (norm w) (R.ofQ wN)) {p : Nat × Int}
    (h : errOK p = true) (x : R) (h1 : R.Le (R.ofQ (pMid p.1 + -pdel)) x) (h2 : R.Le x (R.ofQ (pMid p.1 + pdel))) :
    R.Le (norm (gT w x + -gT w (R.ofQ (pMid p.1)) + -(D1w w (pMid p.1) * ofR (x + -R.ofQ (pMid p.1))) +
      -sqG (D2w w (pMid p.1)) (pMid p.1) x + -cubG (D3w w (pMid p.1)) (pMid p.1) x))
      (R.ofQ (pKw (pMid p.1)) * ((x + -R.ofQ (pMid p.1)) * (x + -R.ofQ (pMid p.1)) * (x + -R.ofQ (pMid p.1)) *
        (x + -R.ofQ (pMid p.1)))) := by
  obtain ⟨_, hpt, h3, h4, h5, _⟩ := errOK_parts h
  generalize hm : pMid p.1 = m at hpt h4 h5 h1 h2 ⊢
  have hlo : Q.Le 0 (m + -pdel) := by rw [← hm]; exact Q.le_of_le_of_eqv (pEnd_nonneg _) (Q.eqv_symm (pm_lo _))
  have hx0 : R.Le (R.ofQ 0) x := R.le_trans (R.ofQ_le hlo) h1
  have hm0 : Q.Le 0 m := (ptOK_parts hpt).1
  have hh : R.Le (R.abs (x + -R.ofQ m)) (R.ofQ pdel) := by
    refine R.abs_le_of_both ?_ ?_
    · refine R.le_trans (R.add_le_add h2 (R.le_refl _)) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const (m + pdel)) (.neg (.const m))) (e2 := .const pdel) fun v => by qrcN))
    · refine R.le_trans (R.le_of_eqv (RE.eqv [x] (e1 := .neg (.add (.var 0) (.neg (.const m))))
        (e2 := .add (.const m) (.neg (.var 0))) fun v => by qrcN))
        (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg h1)) (R.le_of_eqv (RE.eqv []
          (e1 := .add (.const m) (.neg (.const (m + -pdel)))) (e2 := .const pdel) fun v => by qrcN)))
  have eD_spec := (expEnc_spec h3).2
  have hp := ptOK_parts hpt
  have F0 := Fm_bound hv hpt (c := 0) hp.2.2.2.2.1
  have F1 := Fm_bound hv hpt (c := 1) hp.2.2.2.2.2.2.1
  have C0 := quart_rem (v := w) (C := R.exp (R.Lm 0)) (R.exp_nonneg _) (x := x) (m := R.ofQ m) hh hN
    (y_bounds hpt 0).2 F0 eD_spec (expEnc_spec h4).2
  have C1 := quart_rem (v := w) (C := R.exp (R.Lm 1)) (R.exp_nonneg _) (x := x) (m := R.ofQ m) hh hN
    (y_bounds hpt 1).2 F1 eD_spec (expEnc_spec h5).2
  refine R.le_of_eqv_of_le (norm_respects ?_) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add C0 C1)
    (R.le_of_eqv ?_)))
  · exact eqv_trans (add_respects (add_respects (add_respects (add_respects (gT_at hx0)
      (neg_respects (gT_at (R.ofQ_le hm0)))) (eqv_refl _)) (eqv_refl _)) (eqv_refl _))
      (split3T_alg _ _ _ _ _ _ _ _ _ _ _ _ _)
  · exact distK _ _ _

theorem pEnd_le_pMid (j : Nat) : Q.Le (pMid j + -pdel) (pMid j) :=
  Q.le_of_eqv_of_le (Q.eqv_symm (pm_lo j)) (by
    show ((6 * j : Nat) : Int) * ((4000 : Nat) : Int) ≤ ((6 * j + 3 : Nat) : Int) * ((4000 : Nat) : Int)
    omega)

theorem pMid_le_pEnd (j : Nat) : Q.Le (pMid j) (pMid j + pdel) :=
  Q.le_of_le_of_eqv (by
    show ((6 * j + 3 : Nat) : Int) * ((4000 : Nat) : Int) ≤ ((6 * (j + 1) : Nat) : Int) * ((4000 : Nat) : Int)
    omega) (Q.eqv_symm (pm_hi j))

/-- **The midpoint term of piece `j`.** -/
abbrev Tj (w : Cx) (j : Nat) : Cx :=
  gT w (R.ofQ (pMid j)) * ofR (R.ofQ (pdel + pdel)) + D2w w (pMid j) * ofR (R.ofQ (pdel * pdel * pdel * invSucc 2))

/-- **One certified piece.** -/
theorem piece_w {w : Cx} (hv : R.Le w.re (R.ofQ (invSucc 1))) (hN : R.Le (norm w) (R.ofQ wN)) {p : Nat × Int}
    (h : errOK p = true) (hj : p.1 + 1 ≤ 2000) :
    R.Le (norm (intI (gT w) (gT_uci w) (pEnd_abs (Nat.le_of_succ_le hj)) (pEnd_abs hj) + -Tj w p.1))
      (R.ofQ (qS p.2)) := by
  obtain ⟨hlt, _, _, _, _, h6⟩ := errOK_parts h
  have ha : Q.Le (Q.abs (pMid p.1 + -pdel)) (mq 3) :=
    Q.le_of_eqv_of_le (Q.abs_respects (Q.eqv_symm (pm_lo _))) (pEnd_abs (Nat.le_of_succ_le hj))
  have hb : Q.Le (Q.abs (pMid p.1 + pdel)) (mq 3) :=
    Q.le_of_eqv_of_le (Q.abs_respects (Q.eqv_symm (pm_hi _))) (pEnd_abs hj)
  have mp := midpt3 (gT_uci w) (gT_resp w) (by decide) (by decide : Q.Le 0 pdel) (pMid_abs hlt) ha hb
    (D1w w (pMid p.1)) (D2w w (pMid p.1)) (D3w w (pMid p.1)) (piece_remW hv hN h)
  have e := intI_endpoints (gT_uci w) (gT_uci w) (gT_resp w) (pm_lo _) (pm_hi _) ha hb
    (pEnd_abs (Nat.le_of_succ_le hj)) (pEnd_abs hj)
  exact R.le_trans (R.le_of_eqv_of_le (norm_respects (add_respects (eqv_symm e) (eqv_refl _))) mp) (R.ofQ_le h6)

/-! ## Runs of pieces -/

/-- **A run of errors**: consecutive pieces `a, a+1, …`, each checked. -/
def runE (ps : List (Nat × Int)) : Nat → Bool :=
  List.rec (fun _ => true) (fun p _ ih a => decide (p.1 = a) && errOK p && ih (a + 1)) ps
def sumE (ps : List (Nat × Int)) : Int := List.rec 0 (fun p _ s => p.2 + s) ps

theorem runE_nil (a : Nat) : runE [] a = true := rfl

theorem runE_cons {p : Nat × Int} {ps : List (Nat × Int)} {a : Nat} (h1 : p.1 = a) (h2 : errOK p = true)
    (h3 : runE ps (a + 1) = true) : runE (p :: ps) a = true := by
  show (decide (p.1 = a) && errOK p && runE ps (a + 1)) = true
  rw [h2, h3]
  simp only [h1, decide_true, Bool.and_self]

theorem runE_append (l1 l2 : List (Nat × Int)) : ∀ a, runE l1 a = true → runE l2 (a + l1.length) = true →
    runE (l1 ++ l2) a = true := by
  induction l1 with
  | nil => intro a _ h2; simpa using h2
  | cons p ps ih =>
    intro a h1 h2
    have h1' : (decide (p.1 = a) && errOK p && runE ps (a + 1)) = true := h1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1'
    obtain ⟨⟨he, hc⟩, hr⟩ := h1'
    refine runE_cons he hc (ih (a + 1) hr ?_)
    have e : a + 1 + ps.length = a + (p :: ps).length := by simp only [List.length_cons]; omega
    rw [e]; exact h2

/-- **The midpoint sum** `Σ_{j=a}^{a+n−1} T_j(w)`. -/
def Tsum (w : Cx) : Nat → Nat → Cx
  | _, 0 => ofR (R.ofQ 0)
  | a, n + 1 => Tj w a + Tsum w (a + 1) n

theorem intI_pEnd {w : Cx} {i j i' j' : Nat} (hi : i = i') (hj : j = j') (ha : Q.Le (Q.abs (pEnd i)) (mq 3))
    (hb : Q.Le (Q.abs (pEnd j)) (mq 3)) (ha' : Q.Le (Q.abs (pEnd i')) (mq 3)) (hb' : Q.Le (Q.abs (pEnd j')) (mq 3)) :
    Eqv (intI (gT w) (gT_uci w) ha hb) (intI (gT w) (gT_uci w) ha' hb') := by
  subst hi; subst hj; exact eqv_refl _

theorem sum2_alg (X Y T S : Cx) : Eqv ((X + Y) + -(T + S)) ((X + -T) + (Y + -S)) :=
  ⟨RE.eqv [(X).re, (X).im, (Y).re, (Y).im, (T).re, (T).im, (S).re, (S).im]
      (e1 := (.add (.add (.var 0) (.var 2)) (.neg (.add (.var 4) (.var 6)))))
      (e2 := (.add (.add (.var 0) (.neg (.var 4))) (.add (.var 2) (.neg (.var 6)))))
      fun v => by qrc,
    RE.eqv [(X).re, (X).im, (Y).re, (Y).im, (T).re, (T).im, (S).re, (S).im]
      (e1 := (.add (.add (.var 1) (.var 3)) (.neg (.add (.var 5) (.var 7)))))
      (e2 := (.add (.add (.var 1) (.neg (.var 5))) (.add (.var 3) (.neg (.var 7)))))
      fun v => by qrc⟩

theorem add0_algW (X T : Cx) : Eqv (X + -(T + ofR (R.ofQ 0))) (X + -T) :=
  ⟨RE.eqv [(X).re, (X).im, (T).re, (T).im]
      (e1 := (.add (.var 0) (.neg (.add (.var 2) (.const 0)))))
      (e2 := (.add (.var 0) (.neg (.var 2))))
      fun v => by qrc,
    RE.eqv [(X).re, (X).im, (T).re, (T).im]
      (e1 := (.add (.var 1) (.neg (.add (.var 3) (.const 0)))))
      (e2 := (.add (.var 1) (.neg (.var 3))))
      fun v => by qrc⟩

theorem qS_add (n s : Int) : Q.Eqv (qS n + qS s) (qS (n + s)) := by
  unfold Q.Eqv qS; simp only [add_num, add_den]; iring

/-- **A certified run**: `|∫ g_w − Σ T_j(w)| ≤ Σ e_j`. -/
theorem runE_int {w : Cx} (hv : R.Le w.re (R.ofQ (invSucc 1))) (hN : R.Le (norm w) (R.ofQ wN)) :
    ∀ (ps : List (Nat × Int)) (a : Nat), ps ≠ [] → (h : a + ps.length ≤ 2000) → runE ps a = true →
      R.Le (norm (intI (gT w) (gT_uci w) (pEnd_abs (Nat.le_trans (Nat.le_add_right a _) h)) (pEnd_abs h) +
        -Tsum w a ps.length)) (R.ofQ (qS (sumE ps))) := by
  intro ps
  induction ps with
  | nil => intro _ h0; exact absurd rfl h0
  | cons p ps ihn =>
    intro a _ h hok
    have hok' : (decide (p.1 = a) && errOK p && runE ps (a + 1)) = true := hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok'
    obtain ⟨⟨he, hc⟩, hr⟩ := hok'
    have h1 : p.1 + 1 ≤ 2000 := by simp only [List.length_cons] at h; omega
    have pg := piece_w hv hN hc h1
    have hs : sumE (p :: ps) = p.2 + sumE ps := rfl
    rw [hs]
    have eT : Eqv (-Tj w a) (-Tj w p.1) := by rw [he]; exact eqv_refl _
    cases ps with
    | nil =>
      have eI := intI_pEnd (w := w) he (show p.1 + 1 = a + [p].length by simp only [List.length_cons, List.length_nil]; omega)
        (pEnd_abs (Nat.le_of_succ_le h1)) (pEnd_abs h1) (pEnd_abs (Nat.le_trans (Nat.le_add_right a _) h)) (pEnd_abs h)
      have hT : Tsum w a [p].length = Tj w a + ofR (R.ofQ 0) := rfl
      rw [hT]
      refine R.le_trans (R.le_of_eqv_of_le (norm_respects ?_) pg) (R.ofQ_le (Q.le_of_eqv ?_))
      · exact eqv_trans (add0_algW _ _) (add_respects (eqv_symm eI) eT)
      · show Q.Eqv (qS p.2) (qS (p.2 + 0))
        unfold Q.Eqv qS; simp
    | cons p' ps' =>
      have h2 : a + 1 + (p' :: ps').length ≤ 2000 := by simp only [List.length_cons] at h ⊢; omega
      have ih := ihn (a + 1) (by simp) h2 hr
      have hlt1 : a < a + 1 := Nat.lt_succ_self a
      have hlt2 : a + 1 < a + 1 + (p' :: ps').length := by simp only [List.length_cons]; omega
      have sp := intI_split (gT_uci w) (gT_resp w) (pEnd_abs (Nat.le_trans (Nat.le_add_right a _) h))
        (pEnd_abs (Nat.le_trans (Nat.le_add_right (a + 1) _) h2)) (pEnd_abs h2) (pEnd_lt hlt1) (pEnd_lt hlt2)
      have eB := intI_pEnd (w := w) (i := a) (j := a + 1 + (p' :: ps').length) (i' := a)
        (j' := a + (p :: p' :: ps').length) rfl (by simp only [List.length_cons]; omega)
        (pEnd_abs (Nat.le_trans (Nat.le_add_right a _) h)) (pEnd_abs h2)
        (pEnd_abs (Nat.le_trans (Nat.le_add_right a _) h)) (pEnd_abs h)
      have eP := intI_pEnd (w := w) he (show p.1 + 1 = a + 1 by omega) (pEnd_abs (Nat.le_of_succ_le h1)) (pEnd_abs h1)
        (pEnd_abs (Nat.le_trans (Nat.le_add_right a _) h)) (pEnd_abs (Nat.le_trans (Nat.le_add_right (a + 1) _) h2))
      have pg' := R.le_of_eqv_of_le (norm_respects (add_respects (eqv_symm eP) eT)) pg
      have hT : Tsum w a (p :: p' :: ps').length = Tj w a + Tsum w (a + 1) (p' :: ps').length := rfl
      rw [hT]
      refine R.le_trans (R.le_of_eqv_of_le (norm_respects ?_) (normAddB pg' ih)) (R.ofQ_le (Q.le_of_eqv (qS_add _ _)))
      exact eqv_trans (add_respects (eqv_trans (eqv_symm eB) sp) (eqv_refl _)) (sum2_alg _ _ _ _)

end Cx

end TDLean.Constructive
