/-
  TDLean.Constructive.CxLamLine -- **W1397: `Λ(s, χ)` is real on the critical line, and its line function** (move 21,
  explicit formula, step E7c-ii-1: the first piece of one certified instance).

  UNCONDITIONAL. For a real character with root number `ε = 1` (in the even normalisation of `Cx.LamE`,
  `Λ(w) = I(w) + ε I(½ − w)`, critical line `Re w = ¼`, `s = 2w`):
  * conjugation passes through the theta integral: `Cx.cj_hT`, `Cx.cj_Hv`, **`Cx.cj_IvC`**, so
    **`Cx.cj_LamE`**: `Λ(w̄) = conj Λ(w)` (the coefficients are integers, the theta factors real);
  * with `Λ(½ − w) = Λ(w)` (`Cx.lamE_refl`) and `w̄ = ½ − w` on the line: **`Cx.LamE_line_im`**: `Λ(¼ + it/2)` is real.
    Unlike `ζ`, the completed `Λ` needs no rotation: it is its own Hardy function;
  * **`Cx.LineFn.ofReal`**: any entire function (`Cx.Ent`) real on `Re w = ¼` gives a line function (`Cx.LineFn`:
    `|f| ≤ ‖F‖ ≤ 2|f|` and a modulus of uniform continuity from `Ent.uc`), the input of the sign-change and full-count
    machinery built for `ξ` (`CxLineFn`, `CxLineCount`, `CxCountFull`);
  * **`Cx.lamLine`**, **`Cx.lam_sgn_zero`**: for `Λ(s, χ)`, a sign change of `RLam(t) = Λ(¼ + it/2)` on `[a, b]` is an
    exact zero of `Λ` on the critical line in `[a, b]`, given one point where `RLam ≠ 0`; **`Cx.lamLine5`**: the
    instance for the even character mod 5 (`ε = 1` from `eps_one_chi5'`).
  The instance is the even character mod 5, not χ₋₄ as first planned: the odd normalisation has its line at
  `Re w = ¾`, while the certificate machinery is written for `Re w = ¼`.
  Still to come for the certified instance: certified values of `Λ(¼ + it/2, χ₅)` at sample points (sign sample and
  starting datum), a winding count with a good bottom height, and the full-list theorem `full_listed` applied.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBeurlingNice
import TDLean.Constructive.CxCountFull

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Conjugation through the theta integral of `Λ(s, χ)` -/

theorem cj_ofZ (z : Int) (X : Cx) : Eqv (conj (ofZ z * X)) (ofZ z * conj X) := cj_Rmul _ _

theorem cj_hT (c : Nat → Int) (v : Cx) (P m : Nat) (u : R) :
    Eqv (conj (hT c v P m u)) (hT c (conj v) P m u) :=
  eqv_trans (cj_mul _ _) (mul_respects (eqv_trans (eqv_symm (exp_conj _)) (exp_respects (cj_mulR _ _)))
    (eqv_trans (cj_ofZ _ _) (mul_respects (eqv_refl _) (cj_thT v m _))))

theorem cj_Hv (c : Nat → Int) (hc : ∀ i, -1 ≤ c i ∧ c i ≤ 1) (v : Cx) {S S' : Nat}
    (hS : R.Le (norm v) (R.ofQ (mq S))) (hS' : R.Le (norm (conj v)) (R.ofQ (mq S'))) (P : Nat) (u : R) :
    Eqv (conj (Hv c hc v hS P u)) (Hv c hc (conj v) hS' P u) :=
  cj_dLim (fun m => cj_hT c v P m u) _ _

theorem cj_IvC (c : Nat → Int) (hc : ∀ i, -1 ≤ c i ∧ c i ≤ 1) (P : Nat) (v : Cx) :
    Eqv (conj (IvC c hc P v)) (IvC c hc P (conj v)) :=
  cj_HInt _ (Hv_rdecay c hc v (norm_le_cxM v) P) _ (Hv_rdecay c hc (conj v) (norm_le_cxM (conj v)) P)
    fun u => cj_Hv c hc v _ _ P u

section Lam

variable (P : Nat) (v : Nat → Int) (hb : ∀ r, r < P + 1 → -1 ≤ v r ∧ v r ≤ 1)
  (hε : Eqv (epsT P v) (ofR (R.ofQ 1)))

include hε in
/-- **`Λ(w̄) = conj Λ(w)`** for a real character with `ε = 1`. -/
theorem cj_LamE (w : Cx) : Eqv (conj (LamE P v hb w)) (LamE P v hb (conj w)) := by
  have hεc : Eqv (conj (epsT P v)) (epsT P v) :=
    eqv_trans (cj_respects hε) (eqv_trans (cj_ofR _) (eqv_symm hε))
  exact eqv_trans (cj_add _ _) (add_respects (cj_IvC _ _ _ w) (eqv_trans (cj_mul _ _) (mul_respects hεc
    (eqv_trans (cj_IvC _ _ _ _) (IvC_respects _ _ _ (cj_hfw w))))))

include hε in
/-- **`Λ` is real on the critical line** `w = ¼ + it/2`. -/
theorem LamE_line_im (t : R) : R.Eqv (LamE P v hb (wLine t)).im (R.ofQ 0) :=
  eqv_zero_of_neg (R.eqv_symm (eqv_trans (cj_LamE P v hb hε (wLine t))
    (eqv_trans (add_respects (IvC_respects _ _ _ (wLine_conj t)) (mul_respects (eqv_refl _)
      (IvC_respects _ _ _ (add_respects (eqv_refl _) (neg_respects (wLine_conj t)))))) (lamE_refl P v hb hε (wLine t)))).2)

end Lam

/-! ## A line function from any entire function that is real on the line -/

/-- **`F` entire and real on `Re w = ¼` gives the line function `t ↦ Re F(¼ + it/2)`.** -/
def LineFn.ofReal {F F' : Cx → Cx} (E : Ent F F') (him : ∀ t, R.Eqv (F (wLine t)).im (R.ofQ 0)) :
    LineFn F F' (fun t => (F (wLine t)).re) where
  E := E
  lo t := abs_re_le _
  hi t := by
    have e : Eqv (F (wLine t)) (ofR (F (wLine t)).re) := ⟨R.eqv_refl _, him t⟩
    exact R.le_trans (R.le_of_eqv (R.eqv_trans (R.eqv_trans (norm_respects e) (norm_ofR _))
      (RE.eqv [R.abs (F (wLine t)).re] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0)) fun v => by qringc)))
      (R.mul_le_mul_nonneg (R.ofQ_le (by decide)) (R.abs_nonneg _))
  W T k := E.ωu (T + 1) k
  uc T k x y hx hy hh := R.le_trans (abs_re_le (F (wLine x) + -F (wLine y)))
    (E.uc (T + 1) k (wLine x) (wLine y) (wLine_ball hx) (wLine_ball hy) (R.le_trans (wLine_sub_le x y) hh))

section LamL

variable (P : Nat) (v : Nat → Int) (hb : ∀ r, r < P + 1 → -1 ≤ v r ∧ v r ≤ 1)
  (hε : Eqv (epsT P v) (ofR (R.ofQ 1)))

/-- `Λ(¼ + it/2, χ)`, real. -/
abbrev RLam (t : R) : R := (LamE P v hb (wLine t)).re

include hε in
/-- **The line function of `Λ(s, χ)`** for a real character with `ε = 1`: the input of the sign-change certificates
  (`Cx.LineFn.sgnZero`: a sign change of `RLam` is a zero of `Λ` on the critical line). -/
def lamLine : LineFn (LamE P v hb) (LamE' P v hb) (RLam P v hb) :=
  LineFn.ofReal (lamEnt P v hb) (LamE_line_im P v hb hε)

include hε in
/-- **A sign change of `Λ(¼ + it/2, χ)` on `[a, b]` is a zero of `Λ(s, χ)` on the critical line**, given one point where
  it is non-zero. -/
theorem lam_sgn_zero (st : LStart (RLam P v hb)) (dn : Bool) (a b : Q) (hab : Q.Lt 0 (b + -a))
    (h : FChg (RLam P v hb) dn a b) :
    R.Eqv (RLam P v hb ((lamLine P v hb hε).sgnZero st dn a b hab h)) (R.ofQ 0) ∧
      Eqv (LamE P v hb (wLine ((lamLine P v hb hε).sgnZero st dn a b hab h))) (ofR (R.ofQ 0)) ∧
      R.Le (R.ofQ a) ((lamLine P v hb hε).sgnZero st dn a b hab h) ∧
      R.Le ((lamLine P v hb hε).sgnZero st dn a b hab h) (R.ofQ b) :=
  ⟨((lamLine P v hb hε).sgnZero_spec st dn a b hab h).1, (lamLine P v hb hε).sgnZero_F st dn a b hab h,
    ((lamLine P v hb hε).sgnZero_spec st dn a b hab h).2⟩

end LamL

/-- **The instance mod 5**: `Λ(s, χ₅)` is real on the critical line and has a line function. -/
def lamLine5 : LineFn (LamE 4 chi5v chi5_bd) (LamE' 4 chi5v chi5_bd) (RLam 4 chi5v chi5_bd) :=
  lamLine 4 chi5v chi5_bd eps_one_chi5'

end Cx

end TDLean.Constructive
