/-
  TDLean.Constructive.CxLamEval1 -- **W1400b: the midpoint-rule certificate of `Λ(s, χ₅)` for `Re w ≤ 1`** (move 21,
  explicit formula, step E7c-ii-4).

  UNCONDITIONAL. The error certificate of W1399 (`Cx.errOK5`, `Cx.piece5`, `Cx.runE5_int`) is for `Re w ≤ 1/2`,
  `‖w‖ ≤ 9` on 500 pieces. The counting rectangle has its right edge at `Re w = 1`, so here:
  * **`Cx.gF_bound1`**: `‖e^{wm − Ce^m}‖ ≤ 2 (e^{m/4})⁴ e^{−yL}` for `Re w ≤ 1`;
  * a grid of `1000` pieces of half-width `1/400` on `[0, 5]` (`Cx.kMid`, `Cx.kEnd`), the norm bound `‖w‖ ≤ 10`
    (`Cx.wNk`), the piece check `Cx.errOKk`, and **`Cx.pieceK`**: `|∫_piece gL_w − T_j(w)| ≤ e_j` for every
    `Re w ≤ 1`, `‖w‖ ≤ 10`; **`Cx.runEk_int`**: the errors of a checked run add.
  The finer grid keeps the summed error near `2·10⁻⁸` (floating-point estimate), against `|Λ| ≥ 2.6·10⁻⁶` on the
  boundary path of the count.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLamEval
import TDLean.Constructive.CxLamTrunc1
import TDLean.Core.Ring
import TDLean.Core.CompileRec

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- push_cast-free copy (core `push_cast` loops here). -/
local macro "qrcN" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; try iring))


section
variable {C : R} {CL CU : Q} (hCL : R.Le (R.ofQ CL) C) (hCU : R.Le C (R.ofQ CU))
include hCL hCU

/-- **`‖e^{wm − Ce^m}‖ ≤ 2 (e^{m/4})⁴ e^{−yL}`** for `Re w ≤ 1`. -/
theorem gF_bound1 {w : Cx} (hv : R.Le w.re (R.ofQ 1)) {m : Q} (h : mOK CL CU m = true) :
    R.Le (norm (thPhi w C (R.ofQ m)))
      (R.ofQ (mq 2 * (ze4H m * (ze4H m * (ze4H m * (ze4H m * negHi (gyL CL m))))))) := by
  obtain ⟨h0, h2, _, _, hhi, _⟩ := mOK_parts h
  have e4 := (expEnc_spec h2).2
  have y1 := (gy_bounds hCL hCU h).1
  have n2 : R.Le (R.exp (-(C * R.exp (R.ofQ m)))) (R.ofQ (negHi (gyL CL m))) :=
    R.le_trans (R.exp_mono (R.neg_le_neg y1)) (negHi_spec hhi)
  have hre : R.Le (w * ofR (R.ofQ m) + -ofR (C * R.exp (R.ofQ m))).re (R.ofQ 1 * R.ofQ m + -(C * R.exp (R.ofQ m))) := by
    show R.Le (w.re * R.ofQ m + -(w.im * R.ofQ 0) + -(C * R.exp (R.ofQ m))) _
    refine R.le_trans (R.add_le_add (R.add_le_add (R.mul_le_mul_nonneg hv (R.ofQ_le h0)) (R.le_refl _)) (R.le_refl _))
      (R.le_of_eqv ?_)
    exact RE.eqv [R.ofQ m, w.im, C * R.exp (R.ofQ m)]
      (e1 := .add (.add (.mul (.const 1) (.var 0)) (.neg (.mul (.var 1) (.const 0)))) (.neg (.var 2)))
      (e2 := .add (.mul (.const 1) (.var 0)) (.neg (.var 2))) fun v => by qrh2
  have earg : R.Eqv (R.ofQ 1 * R.ofQ m + -(C * R.exp (R.ofQ m)))
      (R.ofQ (m * invSucc 3) + (R.ofQ (m * invSucc 3) + (R.ofQ (m * invSucc 3) + (R.ofQ (m * invSucc 3) +
        -(C * R.exp (R.ofQ m)))))) :=
    RE.eqv [C * R.exp (R.ofQ m)] (e1 := .add (.mul (.const 1) (.const m)) (.neg (.var 0)))
      (e2 := .add (.const (m * invSucc 3)) (.add (.const (m * invSucc 3)) (.add (.const (m * invSucc 3))
        (.add (.const (m * invSucc 3)) (.neg (.var 0)))))) fun v => by qrc
  have ee : R.Eqv (R.exp (R.ofQ 1 * R.ofQ m + -(C * R.exp (R.ofQ m))))
      (R.exp (R.ofQ (m * invSucc 3)) * (R.exp (R.ofQ (m * invSucc 3)) * (R.exp (R.ofQ (m * invSucc 3)) *
        (R.exp (R.ofQ (m * invSucc 3)) * R.exp (-(C * R.exp (R.ofQ m))))))) :=
    R.eqv_trans (R.exp_respects earg) (R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.eqv_refl _)
      (R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.exp_add _ _)
        (R.mul_respects (R.eqv_refl _) (R.exp_add _ _)))))))
  have p1 := prod_hi e4 n2 (R.exp_nonneg _) (R.exp_nonneg _)
  have p2 := prod_hi e4 p1 (R.exp_nonneg _) (R.mul_nonneg (R.exp_nonneg _) (R.exp_nonneg _))
  have p3 := prod_hi e4 p2 (R.exp_nonneg _)
    (R.mul_nonneg (R.exp_nonneg _) (R.mul_nonneg (R.exp_nonneg _) (R.exp_nonneg _)))
  have p4 := prod_hi e4 p3 (R.exp_nonneg _)
    (R.mul_nonneg (R.exp_nonneg _) (R.mul_nonneg (R.exp_nonneg _) (R.mul_nonneg (R.exp_nonneg _) (R.exp_nonneg _))))
  refine R.le_trans (norm_exp_le2 _) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2))
    (R.le_trans (R.exp_mono hre) (R.le_of_eqv_of_le ee p4))) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .mul (.const (mq 2)) (.const (ze4H m * (ze4H m * (ze4H m * (ze4H m * negHi (gyL CL m)))))))
    (e2 := .const (mq 2 * (ze4H m * (ze4H m * (ze4H m * (ze4H m * negHi (gyL CL m))))))) fun _ => Q.eqv_refl _

end

/-! ## The grid on `[0, 5]` and the piece check -/

/-- `1000` pieces of half-width `1/400`: midpoints `(2j+1)/400`, ends `2j/400`. -/
abbrev kdel : Q := ⟨1, 400, by decide⟩
def kMid (j : Nat) : Q := ⟨((2 * j + 1 : Nat) : Int), 400, by decide⟩
def kEnd (j : Nat) : Q := ⟨((2 * j : Nat) : Int), 400, by decide⟩

/-- The norm bound of `w` used by the error certificate: `‖w‖ ≤ 10`. -/
abbrev wNk : Q := mq 10
abbrev eDk : Q := expHi kdel 20
abbrev kCe (c : Nat) (m : Q) : Q := gyU (c5U c) m
abbrev kFm (c : Nat) (m : Q) : Q := mq 2 * (ze4H m * (ze4H m * (ze4H m * (ze4H m * negHi (gyL (c5L c) m)))))
abbrev kAarg (c : Nat) (m : Q) : Q := (wNk + kCe c m * eDk) * kdel
abbrev kEA (c : Nat) (m : Q) : Q := expHi (kAarg c m) 50
abbrev kKq (m : Q) (c : Nat) : Q := quartK wNk (kCe c m) (kFm c m) eDk (kEA c m)
/-- **The quartic remainder constant of the piece**, all six terms. -/
abbrev pKk (m : Q) : Q := qdsum (kKq m) 5

/-- The conditions of term `c` at `m`. -/
def termOKk (m : Q) (c : Nat) : Bool := mOK (c5L c) (c5U c) m && expOK (kAarg c m) 50
/-- **The check of the error `e` of piece `j`.** -/
def errOKk (p : Nat × Int) : Bool :=
  decide (p.1 < 1000) && expOK kdel 20 && all6 (termOKk (kMid p.1)) &&
    decide (Q.Le (pKk (kMid p.1) * (kdel * kdel * kdel * kdel * kdel) * (invSucc 4 + invSucc 4)) (qS p.2))

theorem errOKk_parts {p : Nat × Int} (h : errOKk p = true) :
    p.1 < 1000 ∧ expOK kdel 20 = true ∧ (∀ c, c ≤ 5 → termOKk (kMid p.1) c = true) ∧
      Q.Le (pKk (kMid p.1) * (kdel * kdel * kdel * kdel * kdel) * (invSucc 4 + invSucc 4)) (qS p.2) := by
  unfold errOKk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨h1, h2, all6_spec h3, h4⟩

theorem termOKk_parts {m : Q} {c : Nat} (h : termOKk m c = true) :
    mOK (c5L c) (c5U c) m = true ∧ expOK (kAarg c m) 50 = true := by
  unfold termOKk at h
  simp only [Bool.and_eq_true] at h
  exact h

theorem kEnd_abs {j : Nat} (hj : j ≤ 1000) : Q.Le (Q.abs (kEnd j)) (mq 5) := by
  show ((2 * j : Nat) : Int) * 1 ≤ 5 * 400
  omega

theorem km_lo (j : Nat) : Q.Eqv (kMid j + -kdel) (kEnd j) := by
  unfold Q.Eqv kMid kEnd
  simp only [add_num, add_den, neg_num, neg_den, Int.natCast_mul]
  iring

theorem km_hi (j : Nat) : Q.Eqv (kMid j + kdel) (kEnd (j + 1)) := by
  unfold Q.Eqv kMid kEnd
  simp only [add_num, add_den, Int.natCast_mul]
  iring

theorem kEnd_nonneg (j : Nat) : Q.Le 0 (kEnd j) := by
  show (0 : Int) * 400 ≤ ((2 * j : Nat) : Int) * 1
  omega

theorem kMid_abs {j : Nat} (hj : j < 1000) : Q.Le (Q.abs (kMid j)) (mq 5) := by
  show ((2 * j + 1 : Nat) : Int) * 1 ≤ 5 * 400
  omega

/-- **The quartic remainder of the integrand on a piece.** -/
theorem piece_remK {w : Cx} (hv : R.Le w.re (R.ofQ 1)) (hN : R.Le (norm w) (R.ofQ wNk))
    {p : Nat × Int} (h : errOKk p = true) (x : R) (h1 : R.Le (R.ofQ (kMid p.1 + -kdel)) x)
    (h2 : R.Le x (R.ofQ (kMid p.1 + kdel))) :
    R.Le (norm (gLv ch5 w x + -gLv ch5 w (R.ofQ (kMid p.1)) + -(L1 w (kMid p.1) * ofR (x + -R.ofQ (kMid p.1))) +
      -sqG (L2 w (kMid p.1)) (kMid p.1) x + -cubG (L3 w (kMid p.1)) (kMid p.1) x))
      (R.ofQ (pKk (kMid p.1)) * ((x + -R.ofQ (kMid p.1)) * (x + -R.ofQ (kMid p.1)) * (x + -R.ofQ (kMid p.1)) *
        (x + -R.ofQ (kMid p.1)))) := by
  obtain ⟨_, h3, hT, _⟩ := errOKk_parts h
  generalize hm : kMid p.1 = m at hT h1 h2 ⊢
  have hlo : Q.Le 0 (m + -kdel) := by rw [← hm]; exact Q.le_of_le_of_eqv (kEnd_nonneg _) (Q.eqv_symm (km_lo _))
  have hx0 : R.Le (R.ofQ 0) x := R.le_trans (R.ofQ_le hlo) h1
  have hm0 : Q.Le 0 m := (mOK_parts (termOKk_parts (hT 0 (by decide))).1).1
  have hh : R.Le (R.abs (x + -R.ofQ m)) (R.ofQ kdel) := by
    refine R.abs_le_of_both ?_ ?_
    · refine R.le_trans (R.add_le_add h2 (R.le_refl _)) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const (m + kdel)) (.neg (.const m))) (e2 := .const kdel) fun v => by qrcN))
    · refine R.le_trans (R.le_of_eqv (RE.eqv [x] (e1 := .neg (.add (.var 0) (.neg (.const m))))
        (e2 := .add (.const m) (.neg (.var 0))) fun v => by qrc))
        (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg h1)) (R.le_of_eqv (RE.eqv []
          (e1 := .add (.const m) (.neg (.const (m + -kdel)))) (e2 := .const kdel) fun v => by qrcN)))
  have eD_spec := (expEnc_spec h3).2
  have term : ∀ c, c ≤ 5 → R.Le (norm (wt5 c * Φ5 w c x + -(wt5 c * Φ5 w c (R.ofQ m)) +
      -((wt5 c * e1T w c m) * ofR (x + -R.ofQ m)) +
      -((wt5 c * e2T w c m) * ofR ((x + -R.ofQ m) * (x + -R.ofQ m) * R.ofQ (invSucc 1))) +
      -((wt5 c * e3T w c m) * ofR ((x + -R.ofQ m) * (x + -R.ofQ m) * (x + -R.ofQ m) * R.ofQ (invSucc 5)))))
      (R.ofQ (kKq m c) * ((x + -R.ofQ m) * (x + -R.ofQ m) * (x + -R.ofQ m) * (x + -R.ofQ m))) := by
    intro c hc
    obtain ⟨hmo, hA⟩ := termOKk_parts (hT c hc)
    obtain ⟨cl, cu⟩ := C5_bounds c
    have F := gF_bound1 cl cu hv hmo
    have q := quart_rem (v := w) (C := C5 c) (R.le_trans (R.ofQ_le (mOK_parts hmo).2.2.2.2.2.2.2.2) cl)
      (x := x) (m := R.ofQ m) hh hN (gy_bounds cl cu hmo).2 F eD_spec (expEnc_spec hA).2
    exact R.le_of_eqv_of_le (norm_respects (wrem_alg _ _ _ _ _ _ _ _ _))
      (R.le_trans (ofZ_norm_le _ (chi5_bd1 c) _) q)
  have S := rem_dsum (fun c => wt5 c * Φ5 w c x) (fun c => wt5 c * Φ5 w c (R.ofQ m))
    (fun c => wt5 c * e1T w c m) (fun c => wt5 c * e2T w c m) (fun c => wt5 c * e3T w c m) _ _ _ (kKq m) _ 5 term
  refine R.le_of_eqv_of_le (norm_respects ?_) S
  exact add_respects (add_respects (add_respects (add_respects (gL_g5 w hx0)
    (neg_respects (gL_g5 w (R.ofQ_le hm0)))) (eqv_refl _)) (eqv_refl _)) (eqv_refl _)

/-- **The midpoint term of piece `j`.** -/
abbrev TLk (w : Cx) (j : Nat) : Cx :=
  gLv ch5 w (R.ofQ (kMid j)) * ofR (R.ofQ (kdel + kdel)) +
    L2 w (kMid j) * ofR (R.ofQ (kdel * kdel * kdel * invSucc 2))

/-- **One certified piece**: `|∫_piece gL_w − T_j(w)| ≤ e_j`. -/
theorem pieceK {w : Cx} (hv : R.Le w.re (R.ofQ 1)) (hN : R.Le (norm w) (R.ofQ wNk)) {p : Nat × Int}
    (h : errOKk p = true) (hj : p.1 + 1 ≤ 1000) :
    R.Le (norm (intI (gLv ch5 w) (gL_uci ch5 w) (kEnd_abs (Nat.le_of_succ_le hj)) (kEnd_abs hj) +
      -TLk w p.1)) (R.ofQ (qS p.2)) := by
  obtain ⟨hlt, _, _, h6⟩ := errOKk_parts h
  have ha : Q.Le (Q.abs (kMid p.1 + -kdel)) (mq 5) :=
    Q.le_of_eqv_of_le (Q.abs_respects (Q.eqv_symm (km_lo _))) (kEnd_abs (Nat.le_of_succ_le hj))
  have hb : Q.Le (Q.abs (kMid p.1 + kdel)) (mq 5) :=
    Q.le_of_eqv_of_le (Q.abs_respects (Q.eqv_symm (km_hi _))) (kEnd_abs hj)
  have mp := midpt3 (gL_uci ch5 w) (gL_resp w) (by decide) (by decide : Q.Le 0 kdel) (kMid_abs hlt) ha hb
    (L1 w (kMid p.1)) (L2 w (kMid p.1)) (L3 w (kMid p.1)) (piece_remK hv hN h)
  have e := intI_endpoints (gL_uci ch5 w) (gL_uci ch5 w) (gL_resp w) (km_lo _) (km_hi _) ha hb
    (kEnd_abs (Nat.le_of_succ_le hj)) (kEnd_abs hj)
  exact R.le_trans (R.le_of_eqv_of_le (norm_respects (add_respects (eqv_symm e) (eqv_refl _))) mp) (R.ofQ_le h6)

/-! ## Runs of pieces -/

/-- **A run of errors**: consecutive pieces `a, a+1, …`, each checked. -/
def runEk (ps : List (Nat × Int)) : Nat → Bool :=
  List.rec (fun _ => true) (fun p _ ih a => decide (p.1 = a) && errOKk p && ih (a + 1)) ps

theorem runEk_nil (a : Nat) : runEk [] a = true := rfl

theorem runEk_cons {p : Nat × Int} {ps : List (Nat × Int)} {a : Nat} (h1 : p.1 = a) (h2 : errOKk p = true)
    (h3 : runEk ps (a + 1) = true) : runEk (p :: ps) a = true := by
  show (decide (p.1 = a) && errOKk p && runEk ps (a + 1)) = true
  rw [h2, h3]
  simp only [h1, decide_true, Bool.and_self]

theorem runEk_append (l1 l2 : List (Nat × Int)) : ∀ a, runEk l1 a = true → runEk l2 (a + l1.length) = true →
    runEk (l1 ++ l2) a = true := by
  induction l1 with
  | nil => intro a _ h2; simpa using h2
  | cons p ps ih =>
    intro a h1 h2
    have h1' : (decide (p.1 = a) && errOKk p && runEk ps (a + 1)) = true := h1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1'
    obtain ⟨⟨he, hc⟩, hr⟩ := h1'
    refine runEk_cons he hc (ih (a + 1) hr ?_)
    have e : a + 1 + ps.length = a + (p :: ps).length := by simp only [List.length_cons]; omega
    rw [e]; exact h2

/-- **The midpoint sum** `Σ_{j=a}^{a+n−1} T_j(w)`. -/
def Tksum (w : Cx) : Nat → Nat → Cx
  | _, 0 => ofR (R.ofQ 0)
  | a, n + 1 => TLk w a + Tksum w (a + 1) n

theorem kEnd_lt {i j : Nat} (h : i < j) : Q.Lt (kEnd i) (kEnd j) := by
  show ((2 * i : Nat) : Int) * ((400 : Nat) : Int) < ((2 * j : Nat) : Int) * ((400 : Nat) : Int)
  omega

theorem intI_kEnd {w : Cx} {i j i' j' : Nat} (hi : i = i') (hj : j = j') (ha : Q.Le (Q.abs (kEnd i)) (mq 5))
    (hb : Q.Le (Q.abs (kEnd j)) (mq 5)) (ha' : Q.Le (Q.abs (kEnd i')) (mq 5)) (hb' : Q.Le (Q.abs (kEnd j')) (mq 5)) :
    Eqv (intI (gLv ch5 w) (gL_uci ch5 w) ha hb) (intI (gLv ch5 w) (gL_uci ch5 w) ha' hb') := by
  subst hi; subst hj; exact eqv_refl _

/-- **A certified run**: `|∫ gL_w − Σ T_j(w)| ≤ Σ e_j`. -/
theorem runEk_int {w : Cx} (hv : R.Le w.re (R.ofQ 1)) (hN : R.Le (norm w) (R.ofQ wNk)) :
    ∀ (ps : List (Nat × Int)) (a : Nat), ps ≠ [] → (h : a + ps.length ≤ 1000) → runEk ps a = true →
      R.Le (norm (intI (gLv ch5 w) (gL_uci ch5 w) (kEnd_abs (Nat.le_trans (Nat.le_add_right a _) h)) (kEnd_abs h) +
        -Tksum w a ps.length)) (R.ofQ (qS (sumE ps))) := by
  intro ps
  induction ps with
  | nil => intro _ h0; exact absurd rfl h0
  | cons p ps ihn =>
    intro a _ h hok
    have hok' : (decide (p.1 = a) && errOKk p && runEk ps (a + 1)) = true := hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok'
    obtain ⟨⟨he, hc⟩, hr⟩ := hok'
    have h1 : p.1 + 1 ≤ 1000 := by simp only [List.length_cons] at h; omega
    have pg := pieceK hv hN hc h1
    have hs : sumE (p :: ps) = p.2 + sumE ps := rfl
    rw [hs]
    have eT : Eqv (-TLk w a) (-TLk w p.1) := by rw [he]; exact eqv_refl _
    cases ps with
    | nil =>
      have eI := intI_kEnd (w := w) he (show p.1 + 1 = a + [p].length by simp only [List.length_cons, List.length_nil]; omega)
        (kEnd_abs (Nat.le_of_succ_le h1)) (kEnd_abs h1) (kEnd_abs (Nat.le_trans (Nat.le_add_right a _) h)) (kEnd_abs h)
      have hT : Tksum w a [p].length = TLk w a + ofR (R.ofQ 0) := rfl
      rw [hT]
      refine R.le_trans (R.le_of_eqv_of_le (norm_respects ?_) pg) (R.ofQ_le (Q.le_of_eqv ?_))
      · exact eqv_trans (add0_algW _ _) (add_respects (eqv_symm eI) eT)
      · show Q.Eqv (qS p.2) (qS (p.2 + 0))
        unfold Q.Eqv qS; simp
    | cons p' ps' =>
      have h2 : a + 1 + (p' :: ps').length ≤ 1000 := by simp only [List.length_cons] at h ⊢; omega
      have ih := ihn (a + 1) (by simp) h2 hr
      have hlt1 : a < a + 1 := Nat.lt_succ_self a
      have hlt2 : a + 1 < a + 1 + (p' :: ps').length := by simp only [List.length_cons]; omega
      have sp := intI_split (gL_uci ch5 w) (gL_resp w) (kEnd_abs (Nat.le_trans (Nat.le_add_right a _) h))
        (kEnd_abs (Nat.le_trans (Nat.le_add_right (a + 1) _) h2)) (kEnd_abs h2) (kEnd_lt hlt1) (kEnd_lt hlt2)
      have eB := intI_kEnd (w := w) (i := a) (j := a + 1 + (p' :: ps').length) (i' := a)
        (j' := a + (p :: p' :: ps').length) rfl (by simp only [List.length_cons]; omega)
        (kEnd_abs (Nat.le_trans (Nat.le_add_right a _) h)) (kEnd_abs h2)
        (kEnd_abs (Nat.le_trans (Nat.le_add_right a _) h)) (kEnd_abs h)
      have eP := intI_kEnd (w := w) he (show p.1 + 1 = a + 1 by omega) (kEnd_abs (Nat.le_of_succ_le h1)) (kEnd_abs h1)
        (kEnd_abs (Nat.le_trans (Nat.le_add_right a _) h)) (kEnd_abs (Nat.le_trans (Nat.le_add_right (a + 1) _) h2))
      have pg' := R.le_of_eqv_of_le (norm_respects (add_respects (eqv_symm eP) eT)) pg
      have hT : Tksum w a (p :: p' :: ps').length = TLk w a + Tksum w (a + 1) (p' :: ps').length := rfl
      rw [hT]
      refine R.le_trans (R.le_of_eqv_of_le (norm_respects ?_) (normAddB pg' ih)) (R.ofQ_le (Q.le_of_eqv (qS_add _ _)))
      exact eqv_trans (add_respects (eqv_trans (eqv_symm eB) sp) (eqv_refl _)) (sum2_alg _ _ _ _)

/-! ## The integral `I(w)` from a checked error run, `Re w ≤ 1` -/

theorem tri2K_alg (A I1 I2 T : Cx) (e : Eqv I1 I2) : Eqv (A + -T) ((A + -I1) + (I2 + -T)) :=
  eqv_trans (CE.eqv [A, I1, T] (e1 := .add (.var 0) (.neg (.var 2)))
      (e2 := .add (.add (.var 0) (.neg (.var 1))) (.add (.var 1) (.neg (.var 2))))
      (fun v => by cering) (fun v => by cering))
    (add_respects (eqv_refl _) (add_respects e (eqv_refl _)))

/-- **`I(w)` is the midpoint sum on 1000 pieces**, within `56·U28 + Σ e_j`, for every `Re w ≤ 1`, `‖w‖ ≤ 10`. -/
theorem lamI_runK {w : Cx} (hv : R.Le w.re (R.ofQ 1)) (hN : R.Le (norm w) (R.ofQ wNk)) (psE : List (Nat × Int))
    (hE : runEk psE 0 = true) (hlE : psE.length = 1000) :
    R.Le (norm (IvC ch5 hc5 4 w + -Tksum w 0 1000)) (R.ofQ ((mq 16 * U28 + mq 40 * U28) + qS (sumE psE))) := by
  have t := IvL_trunc1 ch5 hc5 hv
  have hne : psE ≠ [] := by intro h0; rw [h0] at hlE; exact absurd hlE (by decide)
  have h5 : 0 + psE.length ≤ 1000 := by rw [hlE]
  have r := runEk_int hv hN psE 0 hne h5 hE
  have eL : Q.Eqv (mq 5) (kEnd (0 + psE.length)) := by rw [hlE]; decide
  have eI := intI_endpoints (gL_uci ch5 w) (gL_uci ch5 w) (gL_resp w)
    (show Q.Eqv 0 (kEnd 0) by decide) eL (zero_abs_le 5) (mq_abs_le 5)
    (kEnd_abs (Nat.le_trans (Nat.le_add_right 0 _) h5)) (kEnd_abs h5)
  have eT : Tksum w 0 psE.length = Tksum w 0 1000 := by rw [hlE]
  rw [eT] at r
  exact R.le_of_eqv_of_le (norm_respects (tri2K_alg _ _ _ _ eI)) (normAddB t r)

end Cx

end TDLean.Constructive
