/-
  TDLean.Constructive.CxPhiFast -- **W952: a faster interval checker for the dual-certificate weight** (move 11).

  Same weight `Cx.pxR` (W939), a sharper and cheaper rational lower bound than `Cx.pxChkI` (W940).
  * **Blocks.** The cover of `[0, T]` is cut into blocks; a block starting at `x_b` pays once for `cos θ_b`,
    `sin θ_b` at `θ_b = 2a·x_b` (Taylor depth `NT`, working precision `2^{−PB}`, then rounded to `2^{−P}`;
    `Cx.py_blk`) and for the far Weierstrass terms `k = K₀+1, …, K` evaluated at `u² ≥ x_b²` (each term is monotone in
    `u²`: `Cx.pyWt`, `Cx.py_ws_split`, `Cx.py_wt`).
  * **Small angles.** An interval `[x₀, x₁]` of the block needs `cos r`, `sin r` at `r = 2a(x₀ − x_b)` only (Taylor depth
    `NR`, `|r| ≤ MR`), combined by the addition formulas (`Cx.py_addtrig`, `R.cos_add`, `R.sin_add`) with rounded interval
    products (`Cx.qmulLo`, `Cx.py_mulLo`), and the `K₀ + 1` first Weierstrass terms.
  * **Grouping.** The weight is `R₀(u) + A(u)·cos θ + B(u)·u sin θ` with `A = e^{a}w_{1/2} + Σ c β w_β`,
    `B = 2e^{a}w_{1/2} − Σ c w_β` (`Cx.py_xs_grp`, `Cx.py_AB`); enclosing `A`, `B` first and multiplying once keeps the
    cancellation between the pole and the extension atoms (the per-atom bound of W940 loses `Σ|c|`).
  **`Cx.py_int`**: a passing interval check gives `ε ≤ Re W(u)` on `[x₀, x₁]`; **`Cx.py_block`**, **`Cx.py_cov`**
  (chains of blocks), **`Cx.py_all`**: `ε ≤ Re W(u)` for all real `u`. Certificates of the second generation:
  `Cx.PyCert`, checker **`Cx.pyCertChk`**, soundness **`Cx.py_cert_sound`** (as `Cx.px_cert_sound`, W951).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWeilCert

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Rounded interval products -/

/-- Lower bound of `c·Y` for `Y ∈ [lo, hi]`. -/
def pyLin (c lo hi : Q) : Q := if Q.Le 0 c then c * lo else c * hi

theorem py_lin {c lo hi : Q} {Y : R} (h1 : R.Le (R.ofQ lo) Y) (h2 : R.Le Y (R.ofQ hi)) :
    R.Le (R.ofQ (pyLin c lo hi)) (R.ofQ c * Y) := by
  unfold pyLin
  by_cases hc : Q.Le 0 c
  · rw [if_pos hc]
    exact R.le_trans (R.le_of_eqv (ofQ_mul2 _ _)) (R.mul_le_mul_left' (R.ofQ_le hc) h1)
  · rw [if_neg hc]
    have hc' : Q.Le c 0 := Q.le_of_lt (Q.lt_of_not_le hc)
    have hn : R.Le (R.ofQ 0) (R.ofQ (-c)) := R.ofQ_le (Q.le_trans (Q.le_of_eqv (show Q.Eqv 0 (-0) by decide)) (Q.neg_le_neg' hc'))
    have m := R.mul_le_mul_left' hn h2
    refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.neg_le_neg m) (R.le_of_eqv ?_))
    · exact RE.eqv [] (e1 := .const (c * hi)) (e2 := .neg (.mul (.const (-c)) (.const hi))) fun v => by qrc
    · exact RE.eqv [Y] (e1 := .neg (.mul (.const (-c)) (.var 0))) (e2 := .mul (.const c) (.var 0)) fun v => by qrc

/-- Lower bound of `X·Y` from `(X − a_L)(Y − b_L) ≥ 0`. -/
def qmulLo (aL aH bL bH : Q) : Q := pyLin aL bL bH + pyLin bL aL aH + -(aL * bL)
/-- Upper bound of `X·Y`. -/
def qmulHi (aL aH bL bH : Q) : Q := -qmulLo aL aH (-bH) (-bL)

theorem py_dnn {X : R} {a : Q} (h : R.Le (R.ofQ a) X) : R.Le (R.ofQ 0) (X + -R.ofQ a) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const a) (.neg (.const a))) fun v => by qrc))
    (R.add_le_add h (R.le_refl _))

theorem py_mulLo {X Y : R} {aL aH bL bH : Q} (ha1 : R.Le (R.ofQ aL) X) (ha2 : R.Le X (R.ofQ aH))
    (hb1 : R.Le (R.ofQ bL) Y) (hb2 : R.Le Y (R.ofQ bH)) : R.Le (R.ofQ (qmulLo aL aH bL bH)) (X * Y) := by
  have p := R.mul_nonneg (py_dnn ha1) (py_dnn hb1)
  have l1 := py_lin (c := aL) hb1 hb2
  have l2 := py_lin (c := bL) ha1 ha2
  show R.Le (R.ofQ (pyLin aL bL bH + pyLin bL aL aH + -(aL * bL))) (X * Y)
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (pyLin aL bL bH + pyLin bL aL aH + -(aL * bL)))
    (e2 := .add (.add (.const (pyLin aL bL bH)) (.const (pyLin bL aL aH))) (.neg (.mul (.const aL) (.const bL)))) fun v => Q.eqv_refl _))
    (R.le_trans (R.add_le_add (R.add_le_add l1 l2) (R.le_refl _)) ?_)
  refine R.le_trans (R.le_of_eqv (RE.eqv [X, Y] (e1 := .add (.add (.mul (.const aL) (.var 1)) (.mul (.const bL) (.var 0)))
      (.neg (.mul (.const aL) (.const bL))))
    (e2 := .add (.add (.add (.mul (.const aL) (.var 1)) (.mul (.const bL) (.var 0))) (.neg (.mul (.const aL) (.const bL))))
      (.const 0)) fun v => by qrc)) (R.le_trans (R.add_le_add (R.le_refl _) p) (R.le_of_eqv ?_))
  exact RE.eqv [X, Y] (e1 := .add (.add (.add (.mul (.const aL) (.var 1)) (.mul (.const bL) (.var 0))) (.neg (.mul (.const aL) (.const bL))))
      (.mul (.add (.var 0) (.neg (.const aL))) (.add (.var 1) (.neg (.const bL))))) (e2 := .mul (.var 0) (.var 1)) fun v => by qrc

theorem py_negb {Y : R} {b : Q} (h : R.Le Y (R.ofQ b)) : R.Le (R.ofQ (-b)) (-Y) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-b)) (e2 := .neg (.const b)) fun v => Q.eqv_refl _)) (R.neg_le_neg h)

theorem py_negb' {Y : R} {b : Q} (h : R.Le (R.ofQ b) Y) : R.Le (-Y) (R.ofQ (-b)) :=
  R.le_trans (R.neg_le_neg h) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const b)) (e2 := .const (-b)) fun v => Q.eqv_refl _))

theorem py_mulHi {X Y : R} {aL aH bL bH : Q} (ha1 : R.Le (R.ofQ aL) X) (ha2 : R.Le X (R.ofQ aH))
    (hb1 : R.Le (R.ofQ bL) Y) (hb2 : R.Le Y (R.ofQ bH)) : R.Le (X * Y) (R.ofQ (qmulHi aL aH bL bH)) := by
  have l := py_mulLo ha1 ha2 (py_negb hb2) (py_negb' hb1)
  refine R.le_trans (R.le_of_eqv (RE.eqv [X, Y] (e1 := .mul (.var 0) (.var 1)) (e2 := .neg (.mul (.var 0) (.neg (.var 1))))
    fun v => by qrc)) (py_negb' l)

/-! ## Addition formulas with enclosures -/

abbrev pyCL (cbL cbH sbL sbH crL crH srL srH : Q) : Q := qmulLo cbL cbH crL crH + -qmulHi sbL sbH srL srH
abbrev pyCH (cbL cbH sbL sbH crL crH srL srH : Q) : Q := qmulHi cbL cbH crL crH + -qmulLo sbL sbH srL srH
abbrev pySL (cbL cbH sbL sbH crL crH srL srH : Q) : Q := qmulLo sbL sbH crL crH + qmulLo cbL cbH srL srH
abbrev pySH (cbL cbH sbL sbH crL crH srL srH : Q) : Q := qmulHi sbL sbH crL crH + qmulHi cbL cbH srL srH

theorem py_addR {A B : R} {a b : Q} (ha : R.Le (R.ofQ a) A) (hb : R.Le (R.ofQ b) B) : R.Le (R.ofQ (a + b)) (A + B) :=
  R.le_trans (R.le_of_eqv (R.eqv_symm R.ofQ_add)) (R.add_le_add ha hb)

theorem py_addR' {A B : R} {a b : Q} (ha : R.Le A (R.ofQ a)) (hb : R.Le B (R.ofQ b)) : R.Le (A + B) (R.ofQ (a + b)) :=
  R.le_trans (R.add_le_add ha hb) (R.le_of_eqv R.ofQ_add)

theorem py_addtrig {x y : R} {cbL cbH sbL sbH crL crH srL srH : Q}
    (hc1 : R.Le (R.ofQ cbL) (R.cos x)) (hc2 : R.Le (R.cos x) (R.ofQ cbH))
    (hs1 : R.Le (R.ofQ sbL) (R.sin x)) (hs2 : R.Le (R.sin x) (R.ofQ sbH))
    (hr1 : R.Le (R.ofQ crL) (R.cos y)) (hr2 : R.Le (R.cos y) (R.ofQ crH))
    (hq1 : R.Le (R.ofQ srL) (R.sin y)) (hq2 : R.Le (R.sin y) (R.ofQ srH)) :
    R.Le (R.ofQ (pyCL cbL cbH sbL sbH crL crH srL srH)) (R.cos (x + y)) ∧
    R.Le (R.cos (x + y)) (R.ofQ (pyCH cbL cbH sbL sbH crL crH srL srH)) ∧
    R.Le (R.ofQ (pySL cbL cbH sbL sbH crL crH srL srH)) (R.sin (x + y)) ∧
    R.Le (R.sin (x + y)) (R.ofQ (pySH cbL cbH sbL sbH crL crH srL srH)) := by
  have ec := R.cos_add x y
  have es := R.sin_add x y
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact R.le_trans (py_addR (py_mulLo hc1 hc2 hr1 hr2) (py_negb (py_mulHi hs1 hs2 hq1 hq2))) (R.le_of_eqv (R.eqv_symm ec))
  · exact R.le_trans (R.le_of_eqv ec) (py_addR' (py_mulHi hc1 hc2 hr1 hr2) (py_negb' (py_mulLo hs1 hs2 hq1 hq2)))
  · exact R.le_trans (py_addR (py_mulLo hs1 hs2 hr1 hr2) (py_mulLo hc1 hc2 hq1 hq2)) (R.le_of_eqv (R.eqv_symm es))
  · exact R.le_trans (R.le_of_eqv es) (py_addR' (py_mulHi hs1 hs2 hr1 hr2) (py_mulHi hc1 hc2 hq1 hq2))

/-! ## Splitting the Weierstrass sum -/

/-- The Weierstrass terms `k = K₀+1, …, K₀+n`. -/
def pyWt (K0 : Nat) : Nat → R → R
  | 0 => fun _ => R.ofQ 0
  | n + 1 => fun u => pyWt K0 n u + (R.ofQ (invSucc (K0 + n + 1)) + R.ofQ (-(mq (4 * (K0 + n + 1)) + 1)) * pxw (psy (K0 + n + 1)) (1 + 1) u)

theorem py_ws_split (K0 : Nat) (u : R) : ∀ n, R.Eqv (pxWs (K0 + n) u) (pxWs K0 u + pyWt K0 n u)
  | 0 => RE.eqv [pxWs K0 u] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qrc
  | n + 1 => by
    show R.Eqv (pxWs (K0 + n) u + (R.ofQ (invSucc (K0 + n + 1)) + R.ofQ (-(mq (4 * (K0 + n + 1)) + 1)) * pxw (psy (K0 + n + 1)) (1 + 1) u))
      (pxWs K0 u + (pyWt K0 n u + (R.ofQ (invSucc (K0 + n + 1)) + R.ofQ (-(mq (4 * (K0 + n + 1)) + 1)) * pxw (psy (K0 + n + 1)) (1 + 1) u)))
    refine R.eqv_trans (R.add_respects (py_ws_split K0 u n) (R.eqv_refl _)) ?_
    exact RE.eqv [pxWs K0 u, pyWt K0 n u, R.ofQ (invSucc (K0 + n + 1)) + R.ofQ (-(mq (4 * (K0 + n + 1)) + 1)) * pxw (psy (K0 + n + 1)) (1 + 1) u]
      (e1 := .add (.add (.var 0) (.var 1)) (.var 2)) (e2 := .add (.var 0) (.add (.var 1) (.var 2))) fun v => by qrc

theorem py_ws_eq {K K0 : Nat} (h : K0 ≤ K) (u : R) : R.Eqv (pxWs K u) (pxWs K0 u + pyWt K0 (K - K0) u) := by
  have e := py_ws_split K0 u (K - K0)
  rwa [Nat.add_sub_of_le h] at e

def pyWtLB (P : Nat) (s : Q) (K0 : Nat) : Nat → Q
  | 0 => 0
  | n + 1 => pyWtLB P s K0 n + rdn P (invSucc (K0 + n + 1) + -((mq (4 * (K0 + n + 1)) + 1) * pxWH P s (psy (K0 + n + 1))))

def pyWtOK (P : Nat) (s : Q) (K0 : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => pyWtOK P s K0 n && (decide (Q.Le 1 (pxWH P s (psy (K0 + n + 1)) * (s + psy (K0 + n + 1) * psy (K0 + n + 1)))) &&
      decide (Q.Le 0 (pxWH P s (psy (K0 + n + 1)))))

/-- **The far Weierstrass terms from one evaluation at `s ≤ u²`.** -/
theorem py_wt (P : Nat) (s : Q) (K0 : Nat) {u : R} (h1 : R.Le (R.ofQ s) (u * u)) :
    ∀ n, pyWtOK P s K0 n = true → R.Le (R.ofQ (pyWtLB P s K0 n)) (pyWt K0 n u)
  | 0, _ => R.le_refl _
  | n + 1, h => by
    simp only [pyWtOK, Bool.and_eq_true, decide_eq_true_eq] at h
    exact R.le_trans (R.le_of_eqv (R.eqv_symm R.ofQ_add)) (R.add_le_add (py_wt P s K0 h1 n h.1)
      (px_ws_term P s (K0 + n + 1) h1 h.2.1 h.2.2))

/-! ## Lipschitz step from enclosures at `θ₀` -/

theorem py_lip {D : PxPar} (hG : PxGood D) {x0 x1 : Q} {u : R} (h0 : Q.Le 0 x0) (hu0 : R.Le (R.ofQ x0) u)
    (hu1 : R.Le u (R.ofQ x1)) (hM : Q.Le (Q.abs ((D.a + D.a) * x1)) (mq D.M')) (hth' : Q.Le (Q.abs (pxTh D x0)) (mq D.M'))
    {cL cH sL sH : Q} (c1 : R.Le (R.ofQ cL) (R.cos (R.ofQ (pxTh D x0)))) (c2 : R.Le (R.cos (R.ofQ (pxTh D x0))) (R.ofQ cH))
    (s1 : R.Le (R.ofQ sL) (R.sin (R.ofQ (pxTh D x0)))) (s2 : R.Le (R.sin (R.ofQ (pxTh D x0))) (R.ofQ sH)) :
    R.Le (R.ofQ (cL + -pxRad D x0 x1)) (pxc D.a u) ∧ R.Le (pxc D.a u) (R.ofQ (cH + pxRad D x0 x1)) ∧
    R.Le (R.ofQ (sL + -pxRad D x0 x1)) (pxs D.a u) ∧ R.Le (pxs D.a u) (R.ofQ (sH + pxRad D x0 x1)) := by
  have ld := px_lipdiff hG h0 hu0 hu1
  have ax := px_absarg hG h0 hu0 hu1 hM
  have at0 := px_absth hth'
  have lc := cos_lip1 hG.hM' at0 ax
  have ls := sin_lip1 hG.hM' at0 ax
  have gen_lo : ∀ (fy fx : R) (lo : Q), R.Le (R.ofQ lo) fx →
      R.Le (R.abs (fy + -fx)) (R.ofQ 1 * R.abs (R.ofQ (D.a + D.a) * u + -R.ofQ (pxTh D x0))) →
      R.Le (R.ofQ (lo + -pxRad D x0 x1)) fy := by
    intro fy fx lo h1 h2
    have h4 : R.Le (-(fy + -fx)) (R.ofQ (pxRad D x0 x1)) := R.le_trans (R.neg_le_abs _) (R.le_trans h2 ld)
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (lo + -pxRad D x0 x1))
      (e2 := .add (.const lo) (.neg (.const (pxRad D x0 x1)))) fun v => Q.eqv_refl _)) ?_
    refine R.le_trans (R.add_le_add h1 (R.neg_le_neg h4)) (R.le_of_eqv ?_)
    exact RE.eqv [fy, fx] (e1 := .add (.var 1) (.neg (.neg (.add (.var 0) (.neg (.var 1)))))) (e2 := .var 0) fun v => by qrc
  have gen_hi : ∀ (fy fx : R) (hi : Q), R.Le fx (R.ofQ hi) →
      R.Le (R.abs (fy + -fx)) (R.ofQ 1 * R.abs (R.ofQ (D.a + D.a) * u + -R.ofQ (pxTh D x0))) →
      R.Le fy (R.ofQ (hi + pxRad D x0 x1)) := by
    intro fy fx hi h1 h2
    have h4 : R.Le (fy + -fx) (R.ofQ (pxRad D x0 x1)) := R.le_trans (R.le_abs_self' _) (R.le_trans h2 ld)
    refine R.le_trans (R.le_of_eqv (RE.eqv [fy, fx] (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1)))) fun v => by qrc))
      (R.le_trans (R.add_le_add h1 h4) (R.le_of_eqv ?_))
    exact RE.eqv [] (e1 := .add (.const hi) (.const (pxRad D x0 x1))) (e2 := .const (hi + pxRad D x0 x1)) fun v => Q.eqv_refl _
  exact ⟨gen_lo _ _ _ c1 lc, gen_hi _ _ _ c2 lc, gen_lo _ _ _ s1 ls, gen_hi _ _ _ s2 ls⟩

/-! ## Grouping by `cos θ` and `u sin θ` -/

/-- Coefficient of `cos θ` in the extension part. -/
def pyXA : List WbX → R → R
  | [] => fun _ => R.ofQ 0
  | e :: L => fun u => R.ofQ (e.c * -e.py) * pxw e.py (e.E + 1) u + pyXA L u

/-- Coefficient of `u sin θ` in the extension part. -/
def pyXB : List WbX → R → R
  | [] => fun _ => R.ofQ 0
  | e :: L => fun u => R.ofQ (-e.c) * pxw e.py (e.E + 1) u + pyXB L u

theorem py_xs_grp (a : Q) (u : R) : ∀ L : List WbX, R.Eqv (pxXs a L u) (pyXA L u * pxc a u + pyXB L u * (u * pxs a u))
  | [] => RE.eqv [pxc a u, u * pxs a u] (e1 := .const 0) (e2 := .add (.mul (.const 0) (.var 0)) (.mul (.const 0) (.var 1)))
      fun v => by qrc
  | e :: L => by
    show R.Eqv (R.ofQ e.c * (pxw e.py (e.E + 1) u * (R.ofQ (-e.py) * pxc a u + -(u * pxs a u))) + pxXs a L u)
      ((R.ofQ (e.c * -e.py) * pxw e.py (e.E + 1) u + pyXA L u) * pxc a u + (R.ofQ (-e.c) * pxw e.py (e.E + 1) u + pyXB L u) * (u * pxs a u))
    refine R.eqv_trans (R.add_respects (R.eqv_refl _) (py_xs_grp a u L)) ?_
    exact RE.eqv [pxw e.py (e.E + 1) u, pxc a u, u * pxs a u, pyXA L u, pyXB L u]
      (e1 := .add (.mul (.const e.c) (.mul (.var 0) (.add (.mul (.const (-e.py)) (.var 1)) (.neg (.var 2)))))
        (.add (.mul (.var 3) (.var 1)) (.mul (.var 4) (.var 2))))
      (e2 := .add (.mul (.add (.mul (.const (e.c * -e.py)) (.var 0)) (.var 3)) (.var 1))
        (.mul (.add (.mul (.const (-e.c)) (.var 0)) (.var 4)) (.var 2))) fun v => by qrc

/-- Upper bound of `c·Y` for `Y ∈ [lo, hi]`. -/
abbrev pyLinU (c lo hi : Q) : Q := -pyLin (-c) lo hi

theorem py_linU {c lo hi : Q} {Y : R} (h1 : R.Le (R.ofQ lo) Y) (h2 : R.Le Y (R.ofQ hi)) :
    R.Le (R.ofQ c * Y) (R.ofQ (pyLinU c lo hi)) := by
  have l := py_lin (c := -c) h1 h2
  refine R.le_trans (R.le_of_eqv (RE.eqv [Y] (e1 := .mul (.const c) (.var 0)) (e2 := .neg (.mul (.const (-c)) (.var 0)))
    fun v => by qrc)) (py_negb' l)

def pyXAlo (P : Nat) (s2L s2H : Q) : List WbX → Q
  | [] => 0
  | e :: L => pyLin (e.c * -e.py) (pxWL P s2H e.py) (pxWH P s2L e.py) + pyXAlo P s2L s2H L
def pyXAhi (P : Nat) (s2L s2H : Q) : List WbX → Q
  | [] => 0
  | e :: L => pyLinU (e.c * -e.py) (pxWL P s2H e.py) (pxWH P s2L e.py) + pyXAhi P s2L s2H L
def pyXBlo (P : Nat) (s2L s2H : Q) : List WbX → Q
  | [] => 0
  | e :: L => pyLin (-e.c) (pxWL P s2H e.py) (pxWH P s2L e.py) + pyXBlo P s2L s2H L
def pyXBhi (P : Nat) (s2L s2H : Q) : List WbX → Q
  | [] => 0
  | e :: L => pyLinU (-e.c) (pxWL P s2H e.py) (pxWH P s2L e.py) + pyXBhi P s2L s2H L

theorem py_xab (P : Nat) {s2L s2H : Q} {u : R} (hs1 : R.Le (R.ofQ s2L) (u * u)) (hs2 : R.Le (u * u) (R.ofQ s2H)) :
    ∀ L : List WbX, pxXsOK P s2L s2H L = true →
    (R.Le (R.ofQ (pyXAlo P s2L s2H L)) (pyXA L u) ∧ R.Le (pyXA L u) (R.ofQ (pyXAhi P s2L s2H L))) ∧
    (R.Le (R.ofQ (pyXBlo P s2L s2H L)) (pyXB L u) ∧ R.Le (pyXB L u) (R.ofQ (pyXBhi P s2L s2H L)))
  | [], _ => ⟨⟨R.le_refl _, R.le_refl _⟩, ⟨R.le_refl _, R.le_refl _⟩⟩
  | e :: L, h => by
    simp only [pxXsOK, Bool.and_eq_true] at h
    have ih := py_xab P hs1 hs2 L h.2
    have h1 := h.1
    simp only [pxXaOK, Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨hm, cH, cL, hwL, hwH⟩ := h1
    have hw := px_w (P := P) hm hs1 hs2 cH cL hwL hwH
    exact ⟨⟨py_addR (py_lin hw.1 hw.2) ih.1.1, py_addR' (py_linU hw.1 hw.2) ih.1.2⟩,
      ⟨py_addR (py_lin hw.1 hw.2) ih.2.1, py_addR' (py_linU hw.1 hw.2) ih.2.2⟩⟩

/-- The grouped coefficient intervals (pole plus extensions), rounded. -/
abbrev pyAlo (P : Nat) (eL eH s2L s2H : Q) (L : List WbX) : Q :=
  rdn P (qmulLo eL eH (pxWL P s2H (invSucc 1)) (pxWH P s2L (invSucc 1)) + pyXAlo P s2L s2H L)
abbrev pyAhi (P : Nat) (eL eH s2L s2H : Q) (L : List WbX) : Q :=
  rup P (qmulHi eL eH (pxWL P s2H (invSucc 1)) (pxWH P s2L (invSucc 1)) + pyXAhi P s2L s2H L)
abbrev pyBlo (P : Nat) (eL eH s2L s2H : Q) (L : List WbX) : Q :=
  rdn P (mq 2 * qmulLo eL eH (pxWL P s2H (invSucc 1)) (pxWH P s2L (invSucc 1)) + pyXBlo P s2L s2H L)
abbrev pyBhi (P : Nat) (eL eH s2L s2H : Q) (L : List WbX) : Q :=
  rup P (mq 2 * qmulHi eL eH (pxWL P s2H (invSucc 1)) (pxWH P s2L (invSucc 1)) + pyXBhi P s2L s2H L)

theorem py_m2 {X : R} {q : Q} (h : R.Le (R.ofQ q) X) : R.Le (R.ofQ (mq 2 * q)) (R.ofQ (mq 2) * X) :=
  R.le_trans (R.le_of_eqv (ofQ_mul2 _ _)) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) h)

theorem py_m2' {X : R} {q : Q} (h : R.Le X (R.ofQ q)) : R.Le (R.ofQ (mq 2) * X) (R.ofQ (mq 2 * q)) :=
  R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) h) (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _)))

/-- **Enclosures of the grouped coefficients** `A = e^{a} w_{1/2} + Σ c β w_β`, `B = 2 e^{a} w_{1/2} − Σ c w_β`. -/
theorem py_AB (a : Q) (P : Nat) {eL eH s2L s2H : Q} {u : R} (hE1 : R.Le (R.ofQ eL) (R.exp (R.ofQ a)))
    (hE2 : R.Le (R.exp (R.ofQ a)) (R.ofQ eH)) (hs1 : R.Le (R.ofQ s2L) (u * u)) (hs2 : R.Le (u * u) (R.ofQ s2H))
    (L : List WbX) (hpo : pxPoleOK P s2L s2H = true) (hxs : pxXsOK P s2L s2H L = true) :
    (R.Le (R.ofQ (pyAlo P eL eH s2L s2H L)) (R.exp (R.ofQ a) * pxw (invSucc 1) (3 + 1) u + pyXA L u) ∧
      R.Le (R.exp (R.ofQ a) * pxw (invSucc 1) (3 + 1) u + pyXA L u) (R.ofQ (pyAhi P eL eH s2L s2H L))) ∧
    (R.Le (R.ofQ (pyBlo P eL eH s2L s2H L)) (R.ofQ (mq 2) * (R.exp (R.ofQ a) * pxw (invSucc 1) (3 + 1) u) + pyXB L u) ∧
      R.Le (R.ofQ (mq 2) * (R.exp (R.ofQ a) * pxw (invSucc 1) (3 + 1) u) + pyXB L u) (R.ofQ (pyBhi P eL eH s2L s2H L))) := by
  simp only [pxPoleOK, Bool.and_eq_true, decide_eq_true_eq] at hpo
  obtain ⟨cH, cL, hwL, hwH⟩ := hpo
  have hw := px_w (P := P) (m := 3 + 1) (by decide) hs1 hs2 cH cL hwL hwH
  have pl := py_mulLo hE1 hE2 hw.1 hw.2
  have ph := py_mulHi hE1 hE2 hw.1 hw.2
  have X := py_xab P hs1 hs2 L hxs
  exact ⟨⟨R.le_trans (R.ofQ_le (rdn_le P _)) (py_addR pl X.1.1), R.le_trans (py_addR' ph X.1.2) (R.ofQ_le (rup_ge P _))⟩,
    ⟨R.le_trans (R.ofQ_le (rdn_le P _)) (py_addR (py_m2 pl) X.2.1), R.le_trans (py_addR' (py_m2' ph) X.2.2) (R.ofQ_le (rup_ge P _))⟩⟩

/-! ## Parameters and the interval check -/

/-- Parameters of the fast checker: `K₀` near Weierstrass terms; Taylor depth `NR` for `|r| ≤ MR`, error `eR`. -/
structure PyPar where
  K0 : Nat
  NR : Nat
  MR : Nat
  eR : Q
  PB : Nat

def pyGoodB (D : PxPar) (G : PyPar) : Bool :=
  decide (G.K0 ≤ D.K) && (decide (2 * G.MR ≤ G.NR) && decide (Q.Le (tm (mq G.MR) G.NR) G.eR))

/-- Enclosures at the block start `θ_b = 2a·x_b` (Taylor sums rounded at `2^{−PB}`, then at `2^{−P}`). -/
abbrev pyBcL (D : PxPar) (G : PyPar) (xb : Q) : Q := rdn D.P ((cpStep G.PB (pxTh D xb) D.NT).2.1 + -D.eT)
abbrev pyBcH (D : PxPar) (G : PyPar) (xb : Q) : Q := rup D.P ((cpStep G.PB (pxTh D xb) D.NT).2.2 + D.eT)
abbrev pyBsL (D : PxPar) (G : PyPar) (xb : Q) : Q := rdn D.P ((spStep G.PB (pxTh D xb) D.NT).2.1 + -D.eT)
abbrev pyBsH (D : PxPar) (G : PyPar) (xb : Q) : Q := rup D.P ((spStep G.PB (pxTh D xb) D.NT).2.2 + D.eT)

/-- The small angle `r = 2a x₀ − 2a x_b` and its enclosures. -/
abbrev pyR (D : PxPar) (xb x0 : Q) : Q := pxTh D x0 + -pxTh D xb
abbrev pyrcL (D : PxPar) (G : PyPar) (xb x0 : Q) : Q := (cpStep D.P (pyR D xb x0) G.NR).2.1 + -G.eR
abbrev pyrcH (D : PxPar) (G : PyPar) (xb x0 : Q) : Q := (cpStep D.P (pyR D xb x0) G.NR).2.2 + G.eR
abbrev pyrsL (D : PxPar) (G : PyPar) (xb x0 : Q) : Q := (spStep D.P (pyR D xb x0) G.NR).2.1 + -G.eR
abbrev pyrsH (D : PxPar) (G : PyPar) (xb x0 : Q) : Q := (spStep D.P (pyR D xb x0) G.NR).2.2 + G.eR

abbrev pyC0L (D : PxPar) (G : PyPar) (xb x0 : Q) : Q :=
  pyCL (pyBcL D G xb) (pyBcH D G xb) (pyBsL D G xb) (pyBsH D G xb) (pyrcL D G xb x0) (pyrcH D G xb x0) (pyrsL D G xb x0) (pyrsH D G xb x0)
abbrev pyC0H (D : PxPar) (G : PyPar) (xb x0 : Q) : Q :=
  pyCH (pyBcL D G xb) (pyBcH D G xb) (pyBsL D G xb) (pyBsH D G xb) (pyrcL D G xb x0) (pyrcH D G xb x0) (pyrsL D G xb x0) (pyrsH D G xb x0)
abbrev pyS0L (D : PxPar) (G : PyPar) (xb x0 : Q) : Q :=
  pySL (pyBcL D G xb) (pyBcH D G xb) (pyBsL D G xb) (pyBsH D G xb) (pyrcL D G xb x0) (pyrcH D G xb x0) (pyrsL D G xb x0) (pyrsH D G xb x0)
abbrev pyS0H (D : PxPar) (G : PyPar) (xb x0 : Q) : Q :=
  pySH (pyBcL D G xb) (pyBcH D G xb) (pyBsL D G xb) (pyBsH D G xb) (pyrcL D G xb x0) (pyrcH D G xb x0) (pyrsL D G xb x0) (pyrsH D G xb x0)

abbrev pyCLi (D : PxPar) (G : PyPar) (xb x0 x1 : Q) : Q := pyC0L D G xb x0 + -pxRad D x0 x1
abbrev pyCHi (D : PxPar) (G : PyPar) (xb x0 x1 : Q) : Q := pyC0H D G xb x0 + pxRad D x0 x1
abbrev pySLi (D : PxPar) (G : PyPar) (xb x0 x1 : Q) : Q := pyS0L D G xb x0 + -pxRad D x0 x1
abbrev pySHi (D : PxPar) (G : PyPar) (xb x0 x1 : Q) : Q := pyS0H D G xb x0 + pxRad D x0 x1

/-- The lower bound on `[x₀, x₁]` (block start `x_b`, far Weierstrass bound `tb`). -/
def pyLBI (D : PxPar) (G : PyPar) (xb tb x0 x1 : Q) : Q :=
  (D.c0L + (pxWsLB D.P (x0 * x0) G.K0 + tb)) +
  (qmulLo (pyAlo D.P D.eL D.eH (x0 * x0) (x1 * x1) D.L) (pyAhi D.P D.eL D.eH (x0 * x0) (x1 * x1) D.L)
      (pyCLi D G xb x0 x1) (pyCHi D G xb x0 x1) +
    qmulLo (pyBlo D.P D.eL D.eH (x0 * x0) (x1 * x1) D.L) (pyBhi D.P D.eL D.eH (x0 * x0) (x1 * x1) D.L)
      (encLo x0 x1 (pySLi D G xb x0 x1)) (encHi x0 x1 (pySHi D G xb x0 x1)))

/-- **The fast interval check.** -/
def pyChkI (D : PxPar) (G : PyPar) (xb tb x0 x1 : Q) : Bool :=
  decide (Q.Le 0 xb) && (decide (Q.Le xb x0) && (decide (Q.Le x0 x1) && (decide (Q.Le 0 (pyR D xb x0)) &&
  (decide (Q.Le (Q.abs (pyR D xb x0)) (mq G.MR)) && (decide (Q.Le (Q.abs ((D.a + D.a) * x1)) (mq D.M')) &&
  (decide (Q.Le (Q.abs (pxTh D x0)) (mq D.M')) && (pxPoleOK D.P (x0 * x0) (x1 * x1) && (pxWsOK D.P (x0 * x0) G.K0 &&
  (pxXsOK D.P (x0 * x0) (x1 * x1) D.L && decide (Q.Le D.ε (pyLBI D G xb tb x0 x1)))))))))))

theorem py_eTadj {c e e' : Q} {X : R} (h : Q.Le e e') (hX : R.Le (R.ofQ (c + -e)) X) : R.Le (R.ofQ (c + -e')) X :=
  R.le_trans (R.ofQ_le (Q.add_le_add (Q.le_refl _) (Q.neg_le_neg' h))) hX

theorem py_eTadj' {c e e' : Q} {X : R} (h : Q.Le e e') (hX : R.Le X (R.ofQ (c + e))) : R.Le X (R.ofQ (c + e')) :=
  R.le_trans hX (R.ofQ_le (Q.add_le_add (Q.le_refl _) h))

/-- Block-start enclosures. -/
theorem py_blk {D : PxPar} (G : PyPar) (hG : PxGood D) {xb : Q} (h0 : Q.Le 0 xb) (hθ : Q.Le (Q.abs (pxTh D xb)) (mq D.M)) :
    R.Le (R.ofQ (pyBcL D G xb)) (R.cos (R.ofQ (pxTh D xb))) ∧ R.Le (R.cos (R.ofQ (pxTh D xb))) (R.ofQ (pyBcH D G xb)) ∧
    R.Le (R.ofQ (pyBsL D G xb)) (R.sin (R.ofQ (pxTh D xb))) ∧ R.Le (R.sin (R.ofQ (pxTh D xb))) (R.ofQ (pyBsH D G xb)) := by
  have hq : Q.Le 0 (pxTh D xb) := Q.mul_nonneg (Q.le_trans (Q.le_of_eqv (show Q.Eqv 0 (0 + 0) by decide)) (Q.add_le_add hG.ha hG.ha)) h0
  exact ⟨R.le_trans (R.ofQ_le (rdn_le D.P _)) (py_eTadj hG.heT (cos_lo_step hq hθ G.PB hG.hNT)),
    R.le_trans (py_eTadj' hG.heT (cos_hi_step hq hθ G.PB hG.hNT)) (R.ofQ_le (rup_ge D.P _)),
    R.le_trans (R.ofQ_le (rdn_le D.P _)) (py_eTadj hG.heT (sin_lo_step hq hθ G.PB hG.hNT)),
    R.le_trans (py_eTadj' hG.heT (sin_hi_step hq hθ G.PB hG.hNT)) (R.ofQ_le (rup_ge D.P _))⟩

/-- **The fast interval lemma.** -/
theorem py_int {D : PxPar} {G : PyPar} (hG : PxGood D) (hP : pyGoodB D G = true) {xb tb x0 x1 : Q}
    (hθ : Q.Le (Q.abs (pxTh D xb)) (mq D.M))
    (htb : ∀ u : R, R.Le (R.ofQ (xb * xb)) (u * u) → R.Le (R.ofQ tb) (pyWt G.K0 (D.K - G.K0) u))
    (hchk : pyChkI D G xb tb x0 x1 = true) {u : R} (hu0 : R.Le (R.ofQ x0) u) (hu1 : R.Le u (R.ofQ x1)) :
    R.Le (R.ofQ D.ε) (pxR D.a D.K D.L u) := by
  simp only [pyGoodB, Bool.and_eq_true, decide_eq_true_eq] at hP
  obtain ⟨hK0, hNR, heR⟩ := hP
  simp only [pyChkI, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hb0, hb1, h01, hr0, hrM, hM, hth', hpo, hws, hxs, hε⟩ := hchk
  have h0 : Q.Le 0 x0 := Q.le_trans hb0 hb1
  have hu : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le h0) hu0
  -- trig at `θ₀ = θ_b + r`
  have B := py_blk G hG hb0 hθ
  have rc1 := py_eTadj heR (cos_lo_step hr0 hrM D.P hNR)
  have rc2 := py_eTadj' heR (cos_hi_step hr0 hrM D.P hNR)
  have rs1 := py_eTadj heR (sin_lo_step hr0 hrM D.P hNR)
  have rs2 := py_eTadj' heR (sin_hi_step hr0 hrM D.P hNR)
  have A := py_addtrig B.1 B.2.1 B.2.2.1 B.2.2.2 rc1 rc2 rs1 rs2
  have eθ : R.Eqv (R.ofQ (pxTh D xb) + R.ofQ (pyR D xb x0)) (R.ofQ (pxTh D x0)) :=
    RE.eqv [] (e1 := .add (.const (pxTh D xb)) (.const (pxTh D x0 + -pxTh D xb))) (e2 := .const (pxTh D x0)) fun v => by qrc
  have ec := R.cos_respects eθ
  have es := R.sin_respects eθ
  have L := py_lip hG h0 hu0 hu1 hM hth' (R.le_trans A.1 (R.le_of_eqv ec)) (R.le_trans (R.le_of_eqv (R.eqv_symm ec)) A.2.1)
    (R.le_trans A.2.2.1 (R.le_of_eqv es)) (R.le_trans (R.le_of_eqv (R.eqv_symm es)) A.2.2.2)
  have s1 : R.Le (R.ofQ (x0 * x0)) (u * u) :=
    R.le_trans (R.le_of_eqv (ofQ_mul2 _ _)) (rmul_le2 hu0 hu0 hu (R.ofQ_le h0))
  have s2 : R.Le (u * u) (R.ofQ (x1 * x1)) :=
    R.le_trans (rmul_le2 hu1 hu1 (R.ofQ_le (Q.le_trans h0 h01)) hu) (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _)))
  have hxbu : R.Le (R.ofQ xb) u := R.le_trans (R.ofQ_le hb1) hu0
  have sb : R.Le (R.ofQ (xb * xb)) (u * u) :=
    R.le_trans (R.le_of_eqv (ofQ_mul2 _ _)) (rmul_le2 hxbu hxbu hu (R.ofQ_le hb0))
  have u1 := lo_enc hu0 hu1 h0 L.2.2.1
  have u2 := hi_enc hu0 hu1 h0 L.2.2.2
  have AB := py_AB D.a D.P hG.hE1 hG.hE2 s1 s2 D.L hpo hxs
  have mA := py_mulLo AB.1.1 AB.1.2 L.1 L.2.1
  have mB := py_mulLo AB.2.1 AB.2.2 u1 u2
  have ws := px_ws D.P (x0 * x0) s1 G.K0 hws
  have wt := htb u sb
  refine R.le_trans (R.ofQ_le hε) (R.le_trans (py_addR (py_addR hG.hc0 (py_addR ws wt)) (py_addR mA mB)) (R.le_of_eqv ?_))
  refine R.eqv_trans ?_ (R.add_respects (R.eqv_refl _) (R.add_respects (R.eqv_refl _)
    (R.add_respects (R.eqv_symm (py_ws_eq hK0 u)) (R.eqv_symm (py_xs_grp D.a u D.L)))))
  exact RE.eqv [R.exp (R.ofQ D.a), pxw (invSucc 1) (3 + 1) u, pxc D.a u, u * pxs D.a u, wbc0 D.K, pxWs G.K0 u,
      pyWt G.K0 (D.K - G.K0) u, pyXA D.L u, pyXB D.L u]
    (e1 := .add (.add (.var 4) (.add (.var 5) (.var 6))) (.add (.mul (.add (.mul (.var 0) (.var 1)) (.var 7)) (.var 2))
      (.mul (.add (.mul (.const (mq 2)) (.mul (.var 0) (.var 1))) (.var 8)) (.var 3))))
    (e2 := .add (.mul (.var 0) (.mul (.var 1) (.add (.var 2) (.mul (.const (mq 2)) (.var 3)))))
      (.add (.var 4) (.add (.add (.var 5) (.var 6)) (.add (.mul (.var 7) (.var 2)) (.mul (.var 8) (.var 3)))))) fun v => by qrc

/-! ## Blocks and chains of blocks -/

def pyChkL (D : PxPar) (G : PyPar) (xb tb : Q) (k : Nat) : List Q → Bool
  | [] => true
  | [_] => true
  | x :: y :: r => pyChkI D G xb tb x (y + invSucc k + invSucc k) && pyChkL D G xb tb k (y :: r)

/-- The far Weierstrass bound of a block. -/
abbrev pyTB (D : PxPar) (G : PyPar) (xb : Q) : Q := pyWtLB D.P (xb * xb) G.K0 (D.K - G.K0)

/-- **The block check**: block start `x`, further breakpoints `xs`. -/
def pyChkB (D : PxPar) (G : PyPar) (k : Nat) (x : Q) (xs : List Q) : Bool :=
  decide (Q.Le 0 x) && (decide (Q.Le (Q.abs (pxTh D x)) (mq D.M)) && (pyWtOK D.P (x * x) G.K0 (D.K - G.K0) &&
  pyChkL D G x (pyTB D G x) k (x :: xs)))

theorem py_chkL {D : PxPar} {G : PyPar} (hG : PxGood D) (hP : pyGoodB D G = true) {xb tb : Q} (k : Nat)
    (hθ : Q.Le (Q.abs (pxTh D xb)) (mq D.M))
    (htb : ∀ u : R, R.Le (R.ofQ (xb * xb)) (u * u) → R.Le (R.ofQ tb) (pyWt G.K0 (D.K - G.K0) u)) :
    ∀ (xs : List Q) (x : Q), pyChkL D G xb tb k (x :: xs) = true →
    ∀ u : R, R.Le (R.ofQ x) u → (R.Le (R.ofQ (pxLast x xs)) u → R.Le (R.ofQ D.ε) (pxR D.a D.K D.L u)) →
      R.Le (R.ofQ D.ε) (pxR D.a D.K D.L u)
  | [], x, _, u, hx, ht => ht hx
  | y :: r, x, h, u, hx, ht => by
    simp only [pyChkL, Bool.and_eq_true] at h
    rcases shDich u y k with h1 | h1
    · exact py_int hG hP hθ htb h.1 hx h1
    · exact py_chkL hG hP k hθ htb r y h.2 u h1 ht

/-- **A passing block covers `[x, pxLast x xs]`.** -/
theorem py_block {D : PxPar} {G : PyPar} (hG : PxGood D) (hP : pyGoodB D G = true) (k : Nat) {x : Q} {xs : List Q}
    (h : pyChkB D G k x xs = true) (u : R) (hx : R.Le (R.ofQ x) u)
    (ht : R.Le (R.ofQ (pxLast x xs)) u → R.Le (R.ofQ D.ε) (pxR D.a D.K D.L u)) : R.Le (R.ofQ D.ε) (pxR D.a D.K D.L u) := by
  simp only [pyChkB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨_, hθ, hwt, hL⟩ := h
  exact py_chkL hG hP k hθ (fun v hv => py_wt D.P (x * x) G.K0 hv (D.K - G.K0) hwt) xs x hL u hx ht

/-- Chains of blocks: block `b` starts at the end of the previous one. -/
def pyChkC (D : PxPar) (G : PyPar) (k : Nat) : Q → List (List Q) → Bool
  | _, [] => true
  | x, b :: bs => pyChkB D G k x b && pyChkC D G k (pxLast x b) bs

def pyEnd : Q → List (List Q) → Q
  | x, [] => x
  | x, b :: bs => pyEnd (pxLast x b) bs

theorem py_cov {D : PxPar} {G : PyPar} (hG : PxGood D) (hP : pyGoodB D G = true) (k : Nat) :
    ∀ (bs : List (List Q)) (x : Q), pyChkC D G k x bs = true →
    ∀ u : R, R.Le (R.ofQ x) u → (R.Le (R.ofQ (pyEnd x bs)) u → R.Le (R.ofQ D.ε) (pxR D.a D.K D.L u)) →
      R.Le (R.ofQ D.ε) (pxR D.a D.K D.L u)
  | [], x, _, u, hx, ht => ht hx
  | b :: bs, x, h, u, hx, ht => by
    simp only [pyChkC, Bool.and_eq_true] at h
    exact py_block hG hP k h.1 u hx (fun h2 => py_cov hG hP k bs (pxLast x b) h.2 u h2 ht)

theorem py_chkC_cons {D : PxPar} {G : PyPar} {k : Nat} {x : Q} {b : List Q} {bs : List (List Q)}
    (h1 : pyChkB D G k x b = true) (h2 : pyChkC D G k (pxLast x b) bs = true) : pyChkC D G k x (b :: bs) = true := by
  simp only [pyChkC, h1, h2, Bool.and_self]

/-- **The certificate inequality on `ℝ`** from a chain of blocks. -/
theorem py_all {D : PxPar} {G : PyPar} (hG : PxGood D) (hP : pyGoodB D G = true) {k : Nat} (bs : List (List Q))
    (h0 : pxChk0 D k = true) (hL : pyChkC D G k 0 bs = true) (hT : pxTailOK D (pyEnd 0 bs) = true) (u : R) :
    R.Le (R.ofQ D.ε) (pxR D.a D.K D.L u) := by
  have main : ∀ v : R, R.Le (R.ofQ 0) v → R.Le (R.ofQ D.ε) (pxR D.a D.K D.L v) := fun v hv =>
    py_cov hG hP k bs 0 hL v hv (fun h => px_tail hG hT h)
  rcases shDich u 0 k with h1 | h1
  · rcases shDich (-u) 0 k with h2 | h2
    · refine px_zero hG h0 (R.le_trans h1 (R.le_of_eqv (RE.eqv [] (e1 := .const (0 + invSucc k + invSucc k))
        (e2 := .const (pxDel k)) fun v => by qrc))) (R.le_trans h2 (R.le_of_eqv (RE.eqv [] (e1 := .const (0 + invSucc k + invSucc k))
        (e2 := .const (pxDel k)) fun v => by qrc)))
    · exact R.le_trans (main (-u) h2) (R.le_of_eqv (px_even D.a D.K D.L u))
  · exact main u h1

/-! ## Certificates of the second generation -/

/-- **A dual certificate of the second generation**: parameters, fast-checker parameters, the Taylor degree for
  `e^{a}`, `e^{2a}`, an upper bound for `log π`, the near-zero index and the blocks of the cover of `[0, T]`. -/
structure PyCert where
  D : PxPar
  G : PyPar
  KE : Nat
  lpiU : Q
  k : Nat
  bs : List (List Q)

def pyCertChk (q : Q) (C : PyCert) : Bool :=
  decide (Q.Le q C.D.a) && (decide (Q.Le C.D.a q) && (decide (Q.Lt 0 C.D.ε) && (pxGoodB C.D C.KE C.lpiU &&
  (pyGoodB C.D C.G && (pxHbB C.D.a C.KE && (pxChk0 C.D C.k && (pyChkC C.D C.G C.k 0 C.bs && pxTailOK C.D (pyEnd 0 C.bs))))))))

/-- **Soundness of a certificate of the second generation.** -/
theorem py_cert_sound {q : Q} {C : PyCert} (h : pyCertChk q C = true) (f : PWL q)
    (hpos : ∀ p, p ∈ f.spec.L → Q.Le 0 p.1) :
    R.Le (R.ofQ C.D.ε * (wfI0 f).re) (R.ofQ (qr 2 0) * (gWArith f.spec.adm).re) := by
  simp only [pyCertChk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hq1, _, _, hG, hP, hb, h0, hL, hT⟩ := h
  have G := px_goodB hG
  exact wb_pos (f.liftW hq1) G.ha hpos (px_hbB hb) C.D.K C.D.L C.D.ε
    (fun u => R.le_trans (py_all G hP C.bs h0 hL hT u) (R.le_of_eqv (R.eqv_symm (px_expl C.D.a C.D.K C.D.L u))))

theorem py_cert_eps {q : Q} {C : PyCert} (h : pyCertChk q C = true) : Q.Lt 0 C.D.ε := by
  simp only [pyCertChk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2.2.1

end Cx

end TDLean.Constructive
