/-
  TDLean.PureReal.CZetaBox308 -- **H222: rational boxes for the Dirichlet terms at a rational point, with no axioms at
  all** (the parts of `TDLean.Constructive.CxZetaBox` the height-308 chain uses, on the tower's term check).

  Boxes are the term-check boxes of D5 (`ZBox = TC.PBox`, `InZB = TC.InPB`). They add, rounded outwards to `2^{−80}`
  (`C.inZB_add`), multiply by rational complex constants (`C.inZB_mulC`), contain a point of small norm
  (`C.inZB_of_norm`) and shrink to sub-boxes (`C.inZB_sub`). Periods of `cos`, `sin` are removed (`C.cos_sub_per`,
  `C.sin_sub_per`). The per-term check `C.tchk σ τ n d b` is the tower's `TC.TermOK σ σ τ n d b`, decided by the kernel
  one term per call; under it `(n+1)^{−s} ∈ b` at `s = σ + iτ` (`C.tchk_spec`, through `TC.term_spec` and
  `C.npowN_eqv_zt`), and the partial sum `Σ_{n ≤ N} (n+1)^{−s}` lies in the rational sum `C.zbSumB` of the boxes
  (`C.zsum_boxB`). The term data are the tower's `TC.TDP`; the certificates built on them are regenerated for the
  tower rather than read from the constructive `Cx.TD`.

  Guards: `TDLean/Audit/PureRealWave262.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CHardyFin308
import TDLean.PureReal.ZCertN
import TDLean.PureReal.CXiEval
import TDLean.PureReal.CPolyQ
import TDLean.PureReal.CTrig308
import TDLean.PureReal.CPiCert

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-! ## Rational boxes -/

/-- A dyadic rational `n/2^80`, for the generated certificate data. -/
abbrev dy (n : Z) : Q := ⟨n, Z.ofNat 1208925819614629174706176, by decide⟩

/-- A box `[reLo, reHi] × [imLo, imHi]` (the term-check box of D5). -/
abbrev ZBox := TC.PBox

/-- `z` lies in the box `b`. -/
abbrev InZB (z : C) (b : ZBox) : Prop := TC.InPB z b

theorem inZB_eqv {z w : C} {b : ZBox} (h : Eqv z w) (hz : InZB z b) : InZB w b :=
  ⟨R.le_of_le_of_eqv hz.1 h.1, R.le_of_eqv_of_le (R.eqv_symm h.1) hz.2.1,
    R.le_of_le_of_eqv hz.2.2.1 h.2, R.le_of_eqv_of_le (R.eqv_symm h.2) hz.2.2.2⟩

/-- Sum of boxes, rounded outwards to `2^{−PRC}`. -/
def zbAdd (a b : ZBox) : ZBox :=
  ((rdn PRC (a.1.1 + b.1.1), rup PRC (a.1.2 + b.1.2)), (rdn PRC (a.2.1 + b.2.1), rup PRC (a.2.2 + b.2.2)))

theorem iv_add_lo {x y : R} {a b : Q} (hx : R.Le (R.ofQ a) x) (hy : R.Le (R.ofQ b) y) :
    R.Le (R.ofQ (rdn PRC (a + b))) (x + y) :=
  R.le_trans (R.ofQ_le (rdn_le _ _)) (R.le_of_eqv_of_le (R.eqv_symm R.ofQ_add) (R.add_le_add hx hy))

theorem iv_add_hi {x y : R} {a b : Q} (hx : R.Le x (R.ofQ a)) (hy : R.Le y (R.ofQ b)) :
    R.Le (x + y) (R.ofQ (rup PRC (a + b))) :=
  R.le_trans (R.le_of_le_of_eqv (R.add_le_add hx hy) R.ofQ_add) (R.ofQ_le (rup_ge _ _))

theorem inZB_add {z w : C} {a b : ZBox} (hz : InZB z a) (hw : InZB w b) : InZB (z + w) (zbAdd a b) :=
  ⟨iv_add_lo hz.1 hw.1, iv_add_hi hz.2.1 hw.2.1, iv_add_lo hz.2.2.1 hw.2.2.1, iv_add_hi hz.2.2.2 hw.2.2.2⟩

/-- `c · [a, b]` for a rational `c` of either sign. -/
def ivS (c : Q) (i : Q × Q) : Q × Q := if Q.Le 0 c then (c * i.1, c * i.2) else (c * i.2, c * i.1)

theorem ivS_neg_alg (c : Q) (x : R) : R.Eqv (-(R.ofQ (-c) * x)) (R.ofQ c * x) :=
  RE.eqv [x] (e1 := .neg (.mul (.const (-c)) (.var 0))) (e2 := .mul (.const c) (.var 0)) fun v => by
    show Q.Eqv (-(-c * v 0)) (c * v 0); generalize v 0 = a; pring

theorem ivS_neg_alg' (c : Q) (x : R) : R.Eqv (R.ofQ (-c) * x) (-(R.ofQ c * x)) :=
  RE.eqv [x] (e1 := .mul (.const (-c)) (.var 0)) (e2 := .neg (.mul (.const c) (.var 0))) fun v => by
    show Q.Eqv (-c * v 0) (-(c * v 0)); generalize v 0 = a; pring

theorem ivS_c1 (c a : Q) : R.Eqv (R.ofQ (c * a)) (-(R.ofQ (-c) * R.ofQ a)) :=
  RE.eqv [] (e1 := .const (c * a)) (e2 := .neg (.mul (.const (-c)) (.const a))) fun _ => by
    show Q.Eqv (c * a) (-(-c * a)); pring

theorem ivS_lo {x : R} {c : Q} {i : Q × Q} (h1 : R.Le (R.ofQ i.1) x) (h2 : R.Le x (R.ofQ i.2)) :
    R.Le (R.ofQ (ivS c i).1) (R.ofQ c * x) := by
  unfold ivS; split
  · rename_i hc
    exact R.le_of_eqv_of_le (ofQ_mul2 _ _) (R.mul_le_mul_left' (R.ofQ_le hc) h1)
  · rename_i hc
    have hc' : Q.Le 0 (-c) := Q.neg_le_neg' (Q.le_of_lt (Q.lt_of_not_le hc))
    have h : R.Le (R.ofQ (-c) * x) (R.ofQ (-c) * R.ofQ i.2) := R.mul_le_mul_left' (R.ofQ_le hc') h2
    exact R.le_trans (R.le_of_eqv (ivS_c1 c i.2)) (R.le_of_le_of_eqv (R.neg_le_neg h) (ivS_neg_alg c x))

theorem ivS_hi {x : R} {c : Q} {i : Q × Q} (h1 : R.Le (R.ofQ i.1) x) (h2 : R.Le x (R.ofQ i.2)) :
    R.Le (R.ofQ c * x) (R.ofQ (ivS c i).2) := by
  unfold ivS; split
  · rename_i hc
    exact R.le_of_le_of_eqv (R.mul_le_mul_left' (R.ofQ_le hc) h2) (R.eqv_symm (ofQ_mul2 _ _))
  · rename_i hc
    have hc' : Q.Le 0 (-c) := Q.neg_le_neg' (Q.le_of_lt (Q.lt_of_not_le hc))
    have h : R.Le (R.ofQ (-c) * R.ofQ i.1) (R.ofQ (-c) * x) := R.mul_le_mul_left' (R.ofQ_le hc') h1
    exact R.le_trans (R.le_of_eqv_of_le (R.eqv_symm (ivS_neg_alg c x)) (R.neg_le_neg h))
      (R.le_of_eqv (R.eqv_symm (ivS_c1 c i.1)))

/-- `(u + iv) · b`. -/
def zbMulC (c : CQ) (b : ZBox) : ZBox := zbAdd (ivS c.1 b.1, ivS c.1 b.2) (ivS (-c.2) b.2, ivS c.2 b.1)

theorem inZB_mulC {z : C} {b : ZBox} (c : CQ) (hz : InZB z b) : InZB (cqc c * z) (zbMulC c b) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact iv_add_lo (ivS_lo hz.1 hz.2.1) (R.le_of_le_of_eqv (ivS_lo hz.2.2.1 hz.2.2.2) (ivS_neg_alg' _ _))
  · exact iv_add_hi (ivS_hi hz.1 hz.2.1) (R.le_of_eqv_of_le (R.eqv_symm (ivS_neg_alg' _ _)) (ivS_hi hz.2.2.1 hz.2.2.2))
  · exact iv_add_lo (ivS_lo hz.2.2.1 hz.2.2.2) (ivS_lo hz.1 hz.2.1)
  · exact iv_add_hi (ivS_hi hz.2.2.1 hz.2.2.2) (ivS_hi hz.1 hz.2.1)

/-- `‖z‖ ≤ e` puts `z` in the box `[−e, e]²`. -/
theorem inZB_of_norm {z : C} {e : Q} (h : R.Le (n1 z) (R.ofQ e)) : InZB z ((-e, e), (-e, e)) :=
  ⟨R.neg_le_of_abs_le (R.le_trans (abs_re_le z) h), R.le_trans (R.le_abs_self' _) (R.le_trans (abs_re_le z) h),
    R.neg_le_of_abs_le (R.le_trans (abs_im_le z) h), R.le_trans (R.le_abs_self' _) (R.le_trans (abs_im_le z) h)⟩

/-- `a ⊆ b`. -/
def zbSub (a b : ZBox) : Bool :=
  decide (Q.Le b.1.1 a.1.1) && decide (Q.Le a.1.2 b.1.2) && decide (Q.Le b.2.1 a.2.1) && decide (Q.Le a.2.2 b.2.2)

theorem inZB_sub {z : C} {a b : ZBox} (h : zbSub a b = true) (hz : InZB z a) : InZB z b := by
  unfold zbSub at h
  obtain ⟨h123, h4⟩ := xe_band h
  obtain ⟨h12, h3⟩ := xe_band h123
  obtain ⟨h1, h2⟩ := xe_band h12
  exact ⟨R.le_trans (R.ofQ_le (of_decide_eq_true h1)) hz.1, R.le_trans hz.2.1 (R.ofQ_le (of_decide_eq_true h2)),
    R.le_trans (R.ofQ_le (of_decide_eq_true h3)) hz.2.2.1, R.le_trans hz.2.2.2 (R.ofQ_le (of_decide_eq_true h4))⟩

/-! ## Removing periods -/

/-- `k · 2π`. -/
abbrev perK (k : Nat) : R := R.ofQ (qn k) * (R.pi + R.pi)

theorem perK_alg (k : Nat) (P : R) : R.Eqv (R.ofQ (qn (k + 1)) * (P + P)) (R.ofQ (qn k) * (P + P) + (P + P)) :=
  RE.eqv [P] (e1 := .mul (.const (qn (k + 1))) (.add (.var 0) (.var 0)))
    (e2 := .add (.mul (.const (qn k)) (.add (.var 0) (.var 0))) (.add (.var 0) (.var 0))) fun v => by
    show Q.Eqv (qn (k + 1) * (v 0 + v 0)) (qn k * (v 0 + v 0) + (v 0 + v 0))
    generalize v 0 = a; pring

theorem perK_succ (k : Nat) : R.Eqv (perK (k + 1)) (perK k + (R.pi + R.pi)) := perK_alg k R.pi

theorem per_step_alg (x B P : R) : R.Eqv ((x + -(B + P)) + P) (x + -B) :=
  RE.eqv [x, B, P] (e1 := .add (.add (.var 0) (.neg (.add (.var 1) (.var 2)))) (.var 2))
    (e2 := .add (.var 0) (.neg (.var 1))) fun v => by
    show Q.Eqv ((v 0 + -(v 1 + v 2)) + v 2) (v 0 + -v 1)
    generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; pring

theorem per_zero_alg (x : R) : R.Eqv (x + -perK 0) x :=
  RE.eqv [x, R.pi] (e1 := .add (.var 0) (.neg (.mul (.const (qn 0)) (.add (.var 1) (.var 1))))) (e2 := .var 0)
    fun v => by
    show Q.Eqv (v 0 + -(qn 0 * (v 1 + v 1))) (v 0)
    generalize v 0 = a; generalize v 1 = b; pring

/-- **`cos(x − 2πk) = cos x`.** -/
theorem cos_sub_per (x : R) : ∀ k, R.Eqv (R.cos (x + -perK k)) (R.cos x)
  | 0 => R.cos_respects (per_zero_alg x)
  | k + 1 => R.eqv_trans (R.eqv_symm (R.cos_periodic _)) (R.eqv_trans (R.cos_respects
      (R.eqv_trans (R.add_respects (R.add_respects (R.eqv_refl _) (R.neg_respects (perK_succ k))) (R.eqv_refl _))
        (per_step_alg x (perK k) _))) (cos_sub_per x k))

theorem sin_sub_per (x : R) : ∀ k, R.Eqv (R.sin (x + -perK k)) (R.sin x)
  | 0 => R.sin_respects (per_zero_alg x)
  | k + 1 => R.eqv_trans (R.eqv_symm (R.sin_periodic _)) (R.eqv_trans (R.sin_respects
      (R.eqv_trans (R.add_respects (R.add_respects (R.eqv_refl _) (R.neg_respects (perK_succ k))) (R.eqv_refl _))
        (per_step_alg x (perK k) _))) (sin_sub_per x k))

theorem two_pi_le : R.Le (R.pi + R.pi) (R.ofQ tpU) :=
  R.le_trans (R.le_of_le_of_eqv (R.add_le_add pi_le_cert2 pi_le_cert2) R.ofQ_add) (R.ofQ_le (Q.le_refl _))

theorem two_pi_ge : R.Le (R.ofQ tpL) (R.pi + R.pi) :=
  R.le_trans (R.ofQ_le (Q.le_refl _)) (R.le_of_eqv_of_le (R.eqv_symm R.ofQ_add) (R.add_le_add pi_ge_cert2 pi_ge_cert2))

theorem perK_le (k : Nat) : R.Le (perK k) (R.ofQ (qn k * tpU)) :=
  R.le_of_le_of_eqv (R.mul_le_mul_left' (R.ofQ_le (Q.ofNat_nonneg _)) two_pi_le) (R.eqv_symm (ofQ_mul2 _ _))

theorem perK_ge (k : Nat) : R.Le (R.ofQ (qn k * tpL)) (perK k) :=
  R.le_of_eqv_of_le (ofQ_mul2 _ _) (R.mul_le_mul_left' (R.ofQ_le (Q.ofNat_nonneg _)) two_pi_ge)

/-! ## Brackets near a rational point -/

/-- Series length for the trigonometric enclosures. -/
abbrev KT : Nat := 48
/-- The reduced argument lies in `[0, MT]`. -/
abbrev MT : Nat := 7

theorem absq_le_MT {y1 y2 : Q} (h0 : Q.Le 0 y1) (h12 : Q.Le y1 y2) (h7 : Q.Le y2 (qn MT)) :
    Q.Le (Q.abs y1) (qn MT) :=
  Q.le_trans (Q.le_of_eqv (Q.abs_of_nonneg h0)) (Q.le_trans h12 h7)

theorem sub_c (a b : Q) : R.Eqv (R.ofQ a + -R.ofQ b) (R.ofQ (a + -b)) :=
  RE.eqv [] (e1 := .add (.const a) (.neg (.const b))) (e2 := .const (a + -b)) fun _ => Q.eqv_refl' _

/-- `|y − y₁| ≤ y₂ − y₁` for `y₁ ≤ y ≤ y₂`. -/
theorem abs_sub_in {y : R} {y1 y2 : Q} (h12 : Q.Le y1 y2) (h1 : R.Le (R.ofQ y1) y) (h2 : R.Le y (R.ofQ y2)) :
    R.Le (R.abs (y + -R.ofQ y1)) (R.ofQ (y2 + -y1)) := by
  refine R.abs_le_of_two ?_ (R.le_of_le_of_eqv (R.add_le_add h2 (R.le_refl _)) (sub_c y2 y1))
  have e : R.Eqv (R.ofQ (-(y2 + -y1))) (R.ofQ y1 + -R.ofQ y2) :=
    RE.eqv [] (e1 := .const (-(y2 + -y1))) (e2 := .add (.const y1) (.neg (.const y2))) fun _ => by
      show Q.Eqv (-(y2 + -y1)) (y1 + -y2); pring
  have hy2 : R.Le (R.ofQ y1 + -R.ofQ y2) (R.ofQ y1 + -R.ofQ y1) :=
    R.add_le_add (R.le_refl _) (R.neg_le_neg (R.ofQ_le h12))
  have t2 : R.Le (R.ofQ y1 + -R.ofQ y1) (y + -R.ofQ y1) := R.add_le_add h1 (R.le_refl _)
  exact R.le_of_eqv_of_le e (R.le_trans hy2 t2)

theorem abs_in_MT {y : R} {y1 y2 : Q} (h0 : Q.Le 0 y1) (h7 : Q.Le y2 (qn MT)) (h1 : R.Le (R.ofQ y1) y)
    (h2 : R.Le y (R.ofQ y2)) : R.Le (R.abs y) (R.ofQ (qn MT)) :=
  R.abs_le_of_two (R.le_trans (R.ofQ_le (Q.le_trans (by decide : Q.Le (-qn MT) 0) h0)) h1)
    (R.le_trans h2 (R.ofQ_le h7))

theorem zx_sub_lo {x y : R} {a b : Q} (hx : R.Le (R.ofQ a) x) (hy : R.Le y (R.ofQ b)) : R.Le (R.ofQ (a + -b)) (x + -y) :=
  R.le_of_eqv_of_le (R.eqv_symm (sub_c a b)) (R.add_le_add hx (R.neg_le_neg hy))

theorem zx_sub_hi {x y : R} {a b : Q} (hx : R.Le x (R.ofQ a)) (hy : R.Le (R.ofQ b) y) : R.Le (x + -y) (R.ofQ (a + -b)) :=
  R.le_of_le_of_eqv (R.add_le_add hx (R.neg_le_neg hy)) (sub_c a b)

/-! ## The term check -/

/-- The term datum (the tower's `TC.TDP`). -/
abbrev TD := TC.TDP

def td0 : TD := ⟨0, 0, 0, 0, 0⟩

/-- `(n+1)^{−s}` in the tower's two forms: `cexp (−s log(n+1))` and the character `zt`. -/
theorem npowN_eqv_zt (s : C) (n : Nat) : Eqv (npowN s n) (zt s n) := by
  have e1 : R.Eqv (-(s.re * R.lnat n + -(s.im * R.ofQ 0))) (-(s.re * R.lnatP n)) :=
    RE.eqv [s.re, s.im, R.lnatP n] (e1 := .neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0)))))
      (e2 := .neg (.mul (.var 0) (.var 2))) fun v => by
      show Q.Eqv (-(v 0 * v 2 + -(v 1 * 0))) (-(v 0 * v 2))
      generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; pring
  have e2 : R.Eqv (-(s.re * R.ofQ 0 + s.im * R.lnat n)) (-(s.im * R.lnatP n)) :=
    RE.eqv [s.re, s.im, R.lnatP n] (e1 := .neg (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.var 2))))
      (e2 := .neg (.mul (.var 1) (.var 2))) fun v => by
      show Q.Eqv (-(v 0 * 0 + v 1 * v 2)) (-(v 1 * v 2))
      generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; pring
  exact mul_respects (ofR_respects (R.exp_respects e1)) (rot_respects e2)

/-- **The per-term check**: the tower's term check at the single abscissa `σ`. One kernel call per term. -/
abbrev tchk (σ τ : Q) (n : Nat) (d : TD) (b : ZBox) : Prop := TC.TermOK σ σ τ n d b

theorem tchk_spec {s : C} {σ τ : Q} (hre : R.Eqv s.re (R.ofQ σ)) (him : R.Eqv s.im (R.ofQ τ)) {n : Nat} {d : TD}
    {b : ZBox} (h : tchk σ τ n d b) : InZB (npowN s n) b := by
  have hp := TC.term_spec h (R.le_refl (R.ofQ σ)) (R.le_refl (R.ofQ σ))
  have es : Eqv s (⟨R.ofQ σ, R.ofQ τ⟩ : C) := ⟨hre, him⟩
  exact inZB_eqv (eqv_symm (eqv_trans (npowN_respects es n) (npowN_eqv_zt _ n))) hp

def zb0 : ZBox := ((0, 0), (0, 0))

/-- The `n`-th box (`zb0` beyond); core's `List.getD` depends on `propext`. -/
def getB : List ZBox → Nat → ZBox
  | [], _ => zb0
  | b :: _, 0 => b
  | _ :: bs, n + 1 => getB bs n

/-- The sum of the given term boxes, `Σ_{n ≤ N}`. -/
def zbSumB (bs : List ZBox) : Nat → ZBox
  | 0 => getB bs 0
  | N + 1 => zbAdd (zbSumB bs N) (getB bs (N + 1))

/-- **The partial sum lies in `zbSumB`** once every term lies in its box. -/
theorem zsum_boxB {s : C} (bs : List ZBox) : ∀ N, (∀ n, n ≤ N → InZB (npowN s n) (getB bs n)) →
    InZB (zsum s N) (zbSumB bs N)
  | 0, h => h 0 (Nat.le_refl 0)
  | N + 1, h => inZB_add (zsum_boxB bs N fun n hn => h n (Nat.le_succ_of_le hn)) (h (N + 1) (Nat.le_refl _))

end C

end TDLean.PureReal
