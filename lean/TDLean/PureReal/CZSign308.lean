/-
  TDLean.PureReal.CZSign308 -- **H225: the sign of `Ξ` on the critical line from the `ζ` and phase boxes, with no axioms at
  all** (the parts of `TDLean.Constructive.CxZSign` the height-308 chain uses).

  `cos`, `sin` of the phase `B(t) ∈ [B₁, B₂]` are bracketed after adding `m` and removing `k` periods (`C.cos_add_per`,
  `C.cos_sub_per`), by the series at the lower end plus the width (Lipschitz constant `1`, `C.cos_near1`,
  `C.sin_near1`); products of intervals (`C.ivMul_lo`, `C.ivMul_hi`) give the interval `C.phXBox` of
  `phX = cos B · Re ζ − sin B · Im ζ` (`C.phX_box`), and **its sign is the sign of `−Ξ(t)`**
  (`C.xi_nonpos_of_boxes`, `C.xi_nonneg_of_boxes`).

  Guards: `TDLean/Audit/PureRealWave265.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CPhaseCert308

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-! ## Brackets of `cos`, `sin` on an interval -/

theorem sgn_lo {A B : R} {w : Q} (h : R.Le (R.abs (A + -B)) (R.ofQ w)) : R.Le (B + -R.ofQ w) A := by
  have h1 : R.Le (R.ofQ (-w)) (A + -B) := R.neg_le_of_abs_le h
  have e1 : R.Eqv (B + -R.ofQ w) (B + R.ofQ (-w)) :=
    RE.eqv [B] (e1 := .add (.var 0) (.neg (.const w))) (e2 := .add (.var 0) (.const (-w))) fun v => by
      show Q.Eqv (v 0 + -w) (v 0 + -w); exact Q.eqv_refl' _
  have e2 : R.Eqv (B + (A + -B)) A :=
    RE.eqv [A, B] (e1 := .add (.var 1) (.add (.var 0) (.neg (.var 1)))) (e2 := .var 0) fun v => by
      show Q.Eqv (v 1 + (v 0 + -v 1)) (v 0); generalize v 0 = a; generalize v 1 = b; pring
  exact R.le_of_eqv_of_le e1 (R.le_of_le_of_eqv (R.add_le_add (R.le_refl B) h1) e2)

theorem sgn_hi {A B : R} {w : Q} (h : R.Le (R.abs (A + -B)) (R.ofQ w)) : R.Le A (B + R.ofQ w) := by
  have h1 : R.Le (A + -B) (R.ofQ w) := R.le_trans (R.le_abs_self' _) h
  have e2 : R.Eqv A (B + (A + -B)) :=
    RE.eqv [A, B] (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1)))) fun v => by
      show Q.Eqv (v 0) (v 1 + (v 0 + -v 1)); generalize v 0 = a; generalize v 1 = b; pring
  exact R.le_of_eqv_of_le e2 (R.add_le_add (R.le_refl B) h1)

theorem one_mul_ofQ (c : Q) : R.Eqv (R.ofQ 1 * R.ofQ c) (R.ofQ c) :=
  RE.eqv [] (e1 := .mul (.const 1) (.const c)) (e2 := .const c) fun _ => by show Q.Eqv (1 * c) c; pring

theorem add3_c (a b c : Q) : R.Eqv (R.ofQ (a + b) + R.ofQ c) (R.ofQ (a + b + c)) := R.ofQ_add

theorem sub3_c (a b c : Q) : R.Eqv (R.ofQ (a + -b) + -R.ofQ c) (R.ofQ (a + -b + -c)) := sub_c _ _

/-- `cos`, `sin` enclosures of `y ∈ [y₁, y₂] ⊂ [0, MT]`: the series at `y₁` plus the width. -/
def sgCos (y1 y2 : Q) : Q × Q :=
  ((cpStep PRC y1 KT).2.1 + -(tm (qn MT) KT) + -(y2 + -y1), (cpStep PRC y1 KT).2.2 + tm (qn MT) KT + (y2 + -y1))
def sgSin (y1 y2 : Q) : Q × Q :=
  ((spStep PRC y1 KT).2.1 + -(tm (qn MT) KT) + -(y2 + -y1), (spStep PRC y1 KT).2.2 + tm (qn MT) KT + (y2 + -y1))

theorem cos_near1 {y : R} {y1 y2 : Q} (h0 : Q.Le 0 y1) (h12 : Q.Le y1 y2) (h7 : Q.Le y2 (qn MT))
    (h1 : R.Le (R.ofQ y1) y) (h2 : R.Le y (R.ofQ y2)) :
    R.Le (R.ofQ (sgCos y1 y2).1) (R.cos y) ∧ R.Le (R.cos y) (R.ofQ (sgCos y1 y2).2) := by
  have hM := absq_le_MT h0 h12 h7
  have lip : R.Le (R.abs (R.cos y + -R.cos (R.ofQ y1))) (R.ofQ (y2 + -y1)) :=
    R.le_trans (R.cos_lip1 (M := MT) (by decide) (R.abs_ofQ_le hM) (abs_in_MT h0 h7 h1 h2))
      (R.le_of_le_of_eqv (R.mul_le_mul_left' (R.ofQ_le (by decide)) (abs_sub_in h12 h1 h2)) (one_mul_ofQ _))
  have c1 : R.Le (R.ofQ ((cpStep PRC y1 KT).2.1 + -(tm (qn MT) KT))) (R.cos (R.ofQ y1)) :=
    cos_lo_step h0 hM PRC (K := KT) (by decide)
  have c2 : R.Le (R.cos (R.ofQ y1)) (R.ofQ ((cpStep PRC y1 KT).2.2 + tm (qn MT) KT)) :=
    cos_hi_step h0 hM PRC (K := KT) (by decide)
  have L1 : R.Le (R.ofQ ((cpStep PRC y1 KT).2.1 + -(tm (qn MT) KT)) + -R.ofQ (y2 + -y1)) (R.cos y) :=
    R.le_trans (R.add_le_add c1 (R.le_refl (-R.ofQ (y2 + -y1)))) (sgn_lo lip)
  have L : R.Le (R.ofQ ((cpStep PRC y1 KT).2.1 + -(tm (qn MT) KT) + -(y2 + -y1))) (R.cos y) :=
    R.le_trans (R.le_of_eqv (R.eqv_symm (sub3_c ((cpStep PRC y1 KT).2.1) (tm (qn MT) KT) (y2 + -y1)))) L1
  have U1 : R.Le (R.cos y) (R.ofQ ((cpStep PRC y1 KT).2.2 + tm (qn MT) KT) + R.ofQ (y2 + -y1)) :=
    R.le_trans (sgn_hi lip) (R.add_le_add c2 (R.le_refl (R.ofQ (y2 + -y1))))
  have U : R.Le (R.cos y) (R.ofQ ((cpStep PRC y1 KT).2.2 + tm (qn MT) KT + (y2 + -y1))) :=
    R.le_of_le_of_eqv U1 (add3_c ((cpStep PRC y1 KT).2.2) (tm (qn MT) KT) (y2 + -y1))
  exact ⟨L, U⟩

theorem sin_near1 {y : R} {y1 y2 : Q} (h0 : Q.Le 0 y1) (h12 : Q.Le y1 y2) (h7 : Q.Le y2 (qn MT))
    (h1 : R.Le (R.ofQ y1) y) (h2 : R.Le y (R.ofQ y2)) :
    R.Le (R.ofQ (sgSin y1 y2).1) (R.sin y) ∧ R.Le (R.sin y) (R.ofQ (sgSin y1 y2).2) := by
  have hM := absq_le_MT h0 h12 h7
  have lip : R.Le (R.abs (R.sin y + -R.sin (R.ofQ y1))) (R.ofQ (y2 + -y1)) :=
    R.le_trans (R.sin_lip1 (M := MT) (by decide) (R.abs_ofQ_le hM) (abs_in_MT h0 h7 h1 h2))
      (R.le_of_le_of_eqv (R.mul_le_mul_left' (R.ofQ_le (by decide)) (abs_sub_in h12 h1 h2)) (one_mul_ofQ _))
  have c1 : R.Le (R.ofQ ((spStep PRC y1 KT).2.1 + -(tm (qn MT) KT))) (R.sin (R.ofQ y1)) :=
    sin_lo_step h0 hM PRC (K := KT) (by decide)
  have c2 : R.Le (R.sin (R.ofQ y1)) (R.ofQ ((spStep PRC y1 KT).2.2 + tm (qn MT) KT)) :=
    sin_hi_step h0 hM PRC (K := KT) (by decide)
  have L1 : R.Le (R.ofQ ((spStep PRC y1 KT).2.1 + -(tm (qn MT) KT)) + -R.ofQ (y2 + -y1)) (R.sin y) :=
    R.le_trans (R.add_le_add c1 (R.le_refl (-R.ofQ (y2 + -y1)))) (sgn_lo lip)
  have L : R.Le (R.ofQ ((spStep PRC y1 KT).2.1 + -(tm (qn MT) KT) + -(y2 + -y1))) (R.sin y) :=
    R.le_trans (R.le_of_eqv (R.eqv_symm (sub3_c ((spStep PRC y1 KT).2.1) (tm (qn MT) KT) (y2 + -y1)))) L1
  have U1 : R.Le (R.sin y) (R.ofQ ((spStep PRC y1 KT).2.2 + tm (qn MT) KT) + R.ofQ (y2 + -y1)) :=
    R.le_trans (sgn_hi lip) (R.add_le_add c2 (R.le_refl (R.ofQ (y2 + -y1))))
  have U : R.Le (R.sin y) (R.ofQ ((spStep PRC y1 KT).2.2 + tm (qn MT) KT + (y2 + -y1))) :=
    R.le_of_le_of_eqv U1 (add3_c ((spStep PRC y1 KT).2.2) (tm (qn MT) KT) (y2 + -y1))
  exact ⟨L, U⟩

/-! ## Products of intervals -/

/-- `x·y` for `x ∈ a`, `y ∈ b`: `x y = a₁ y + (x − a₁) y`, the second term bracketed by the sign of `b`. -/
def ivMul (a b : Q × Q) : Q × Q :=
  ((ivS a.1 b).1 + (if Q.Le 0 b.1 then 0 else (a.2 + -a.1) * b.1),
   (ivS a.1 b).2 + (if Q.Le 0 b.2 then (a.2 + -a.1) * b.2 else 0))

theorem ivMul_alg (x y : R) (a1 : Q) : R.Eqv (x * y) (R.ofQ a1 * y + (x + -R.ofQ a1) * y) :=
  RE.eqv [x, y] (e1 := .mul (.var 0) (.var 1))
    (e2 := .add (.mul (.const a1) (.var 1)) (.mul (.add (.var 0) (.neg (.const a1))) (.var 1))) fun v => by
    show Q.Eqv (v 0 * v 1) (a1 * v 1 + (v 0 + -a1) * v 1); generalize v 0 = p; generalize v 1 = q; pring

theorem sub_nonneg_of_le {x : R} {a : Q} (h : R.Le (R.ofQ a) x) : R.Le (R.ofQ 0) (x + -R.ofQ a) :=
  R.le_of_eqv_of_le (RE.eqv [] (e1 := .const 0) (e2 := .add (.const a) (.neg (.const a))) fun _ => by
    show Q.Eqv 0 (a + -a); pring) (R.add_le_add h (R.le_refl _))

theorem ivm_c1 (d b : Q) : R.Eqv (R.ofQ (d * b)) (-(R.ofQ d * R.ofQ (-b))) :=
  RE.eqv [] (e1 := .const (d * b)) (e2 := .neg (.mul (.const d) (.const (-b)))) fun _ => by
    show Q.Eqv (d * b) (-(d * -b)); pring

theorem ivm_c2 (x : R) (a b : Q) : R.Eqv (-((x + -R.ofQ a) * R.ofQ (-b))) ((x + -R.ofQ a) * R.ofQ b) :=
  RE.eqv [x] (e1 := .neg (.mul (.add (.var 0) (.neg (.const a))) (.const (-b))))
    (e2 := .mul (.add (.var 0) (.neg (.const a))) (.const b)) fun v => by
    show Q.Eqv (-((v 0 + -a) * -b)) ((v 0 + -a) * b); generalize v 0 = p; pring

theorem ivm_c3 (x : R) (a b : Q) : R.Eqv ((x + -R.ofQ a) * R.ofQ b) (-((x + -R.ofQ a) * R.ofQ (-b))) :=
  R.eqv_symm (ivm_c2 x a b)

theorem neg0_c : R.Eqv (-R.ofQ 0) (R.ofQ 0) :=
  RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun _ => by show Q.Eqv (-0) 0; decide

theorem ivMul_lo {x y : R} {a b : Q × Q} (hx : R.Le (R.ofQ a.1) x ∧ R.Le x (R.ofQ a.2))
    (hy : R.Le (R.ofQ b.1) y ∧ R.Le y (R.ofQ b.2)) : R.Le (R.ofQ (ivMul a b).1) (x * y) := by
  have hd0 := sub_nonneg_of_le hx.1
  have hd1 : R.Le (x + -R.ofQ a.1) (R.ofQ (a.2 + -a.1)) := zx_sub_hi hx.2 (R.le_refl _)
  have h1 : R.Le (R.ofQ (ivS a.1 b).1) (R.ofQ a.1 * y) := ivS_lo hy.1 hy.2
  have h2 : R.Le ((x + -R.ofQ a.1) * R.ofQ b.1) ((x + -R.ofQ a.1) * y) := R.mul_le_mul_left' hd0 hy.1
  have h3 : R.Le (R.ofQ (if Q.Le 0 b.1 then 0 else (a.2 + -a.1) * b.1)) ((x + -R.ofQ a.1) * R.ofQ b.1) := by
    split
    · rename_i hb; exact R.mul_nonneg hd0 (R.ofQ_le hb)
    · rename_i hb
      have hb' : Q.Le 0 (-b.1) := Q.neg_le_neg' (Q.le_of_lt (Q.lt_of_not_le hb))
      have hm := R.mul_le_mul_right_r hd1 (R.ofQ_le hb')
      exact R.le_trans (R.le_of_eqv (ivm_c1 _ _)) (R.le_of_le_of_eqv (R.neg_le_neg hm) (ivm_c2 x a.1 b.1))
  exact R.le_of_le_of_eqv (R.le_of_eqv_of_le (R.eqv_symm R.ofQ_add) (R.add_le_add h1 (R.le_trans h3 h2)))
    (R.eqv_symm (ivMul_alg x y a.1))

theorem ivMul_hi {x y : R} {a b : Q × Q} (hx : R.Le (R.ofQ a.1) x ∧ R.Le x (R.ofQ a.2))
    (hy : R.Le (R.ofQ b.1) y ∧ R.Le y (R.ofQ b.2)) : R.Le (x * y) (R.ofQ (ivMul a b).2) := by
  have hd0 := sub_nonneg_of_le hx.1
  have hd1 : R.Le (x + -R.ofQ a.1) (R.ofQ (a.2 + -a.1)) := zx_sub_hi hx.2 (R.le_refl _)
  have h1 : R.Le (R.ofQ a.1 * y) (R.ofQ (ivS a.1 b).2) := ivS_hi hy.1 hy.2
  have h2 : R.Le ((x + -R.ofQ a.1) * y) ((x + -R.ofQ a.1) * R.ofQ b.2) := R.mul_le_mul_left' hd0 hy.2
  have h3 : R.Le ((x + -R.ofQ a.1) * R.ofQ b.2) (R.ofQ (if Q.Le 0 b.2 then (a.2 + -a.1) * b.2 else 0)) := by
    split
    · rename_i hb
      exact R.le_of_le_of_eqv (R.mul_le_mul_right_r hd1 (R.ofQ_le hb)) (R.eqv_symm (ofQ_mul2 _ _))
    · rename_i hb
      have hb' : Q.Le 0 (-b.2) := Q.neg_le_neg' (Q.le_of_lt (Q.lt_of_not_le hb))
      have hm := R.mul_nonneg hd0 (R.ofQ_le hb')
      exact R.le_trans (R.le_of_eqv (ivm_c3 x a.1 b.2)) (R.le_of_le_of_eqv (R.neg_le_neg hm) neg0_c)
  exact R.le_of_eqv_of_le (ivMul_alg x y a.1) (R.le_of_le_of_eqv (R.add_le_add h1 (R.le_trans h2 h3)) R.ofQ_add)

abbrev ivNeg (i : Q × Q) : Q × Q := (-i.2, -i.1)

theorem iv_in_neg {x : R} {i : Q × Q} (hx : R.Le (R.ofQ i.1) x ∧ R.Le x (R.ofQ i.2)) :
    R.Le (R.ofQ (ivNeg i).1) (-x) ∧ R.Le (-x) (R.ofQ (ivNeg i).2) :=
  ⟨R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (-i.2)) (e2 := .neg (.const i.2)) fun _ => Q.eqv_refl' _) (R.neg_le_neg hx.2),
    R.le_of_le_of_eqv (R.neg_le_neg hx.1) (RE.eqv [] (e1 := .neg (.const i.1)) (e2 := .const (-i.1)) fun _ => Q.eqv_refl' _)⟩

/-! ## The sign of `Ξ(t)` -/

theorem add_per_alg (x : R) (k : Nat) (P : R) : R.Eqv (x + R.ofQ (qn (k + 1)) * (P + P)) ((x + R.ofQ (qn k) * (P + P)) + (P + P)) :=
  RE.eqv [x, P] (e1 := .add (.var 0) (.mul (.const (qn (k + 1))) (.add (.var 1) (.var 1))))
    (e2 := .add (.add (.var 0) (.mul (.const (qn k)) (.add (.var 1) (.var 1)))) (.add (.var 1) (.var 1))) fun v => by
    show Q.Eqv (v 0 + qn (k + 1) * (v 1 + v 1)) ((v 0 + qn k * (v 1 + v 1)) + (v 1 + v 1))
    generalize v 0 = a; generalize v 1 = b; pring

theorem add_per0_alg (x : R) : R.Eqv (x + perK 0) x :=
  RE.eqv [x, R.pi] (e1 := .add (.var 0) (.mul (.const (qn 0)) (.add (.var 1) (.var 1)))) (e2 := .var 0) fun v => by
    show Q.Eqv (v 0 + qn 0 * (v 1 + v 1)) (v 0); generalize v 0 = a; generalize v 1 = b; pring

/-- **`cos(x + 2πm) = cos x`.** -/
theorem cos_add_per (x : R) : ∀ m, R.Eqv (R.cos (x + perK m)) (R.cos x)
  | 0 => R.cos_respects (add_per0_alg x)
  | m + 1 => R.eqv_trans (R.cos_respects (add_per_alg x m R.pi)) (R.eqv_trans (R.cos_periodic _) (cos_add_per x m))

theorem sin_add_per (x : R) : ∀ m, R.Eqv (R.sin (x + perK m)) (R.sin x)
  | 0 => R.sin_respects (add_per0_alg x)
  | m + 1 => R.eqv_trans (R.sin_respects (add_per_alg x m R.pi)) (R.eqv_trans (R.sin_periodic _) (sin_add_per x m))

/-- The reduced argument `B + 2πm − 2πk` lies in `[sgY1, sgY2]`. -/
abbrev sgY1 (B1 : Q) (m k : Nat) : Q := B1 + qn m * tpL + -(qn k * tpU)
abbrev sgY2 (B2 : Q) (m k : Nat) : Q := B2 + qn m * tpU + -(qn k * tpL)

/-- `m` periods added and `k` removed bring `[B₁, B₂]` into `[0, MT]`. -/
abbrev sgOK (B1 B2 : Q) (m k : Nat) : Prop :=
  Q.Le 0 (sgY1 B1 m k) ∧ Q.Le (sgY1 B1 m k) (sgY2 B2 m k) ∧ Q.Le (sgY2 B2 m k) (qn MT)

/-- The interval of `phX = cos B·Re ζ − sin B·Im ζ`. -/
def phXBox (B1 B2 : Q) (m k : Nat) (zb : ZBox) : Q × Q :=
  ivAdd (ivMul (sgCos (sgY1 B1 m k) (sgY2 B2 m k)) zb.1) (ivNeg (ivMul (sgSin (sgY1 B1 m k) (sgY2 B2 m k)) zb.2))

theorem sgY1_le {B : R} {B1 : Q} (m k : Nat) (hB : R.Le (R.ofQ B1) B) : R.Le (R.ofQ (sgY1 B1 m k)) ((B + perK m) + -perK k) :=
  zx_sub_lo (R.le_of_eqv_of_le (R.eqv_symm R.ofQ_add) (R.add_le_add hB (perK_ge m))) (perK_le k)

theorem sgY2_ge {B : R} {B2 : Q} (m k : Nat) (hB : R.Le B (R.ofQ B2)) : R.Le ((B + perK m) + -perK k) (R.ofQ (sgY2 B2 m k)) :=
  zx_sub_hi (R.le_of_le_of_eqv (R.add_le_add hB (perK_le m)) R.ofQ_add) (perK_ge k)

/-- **`phX t ∈ phXBox`** from the phase bracket and the `ζ` box. -/
theorem phX_box {t : R} {B1 B2 : Q} {m k : Nat} {zb : ZBox} (hB : R.Le (R.ofQ B1) (phE t).im ∧ R.Le (phE t).im (R.ofQ B2))
    (hz : InZB (zLine t) zb) (h : sgOK B1 B2 m k) :
    R.Le (R.ofQ (phXBox B1 B2 m k zb).1) (phX t) ∧ R.Le (phX t) (R.ofQ (phXBox B1 B2 m k zb).2) := by
  obtain ⟨h0, h12, h7⟩ := h
  have hc := cos_near1 h0 h12 h7 (sgY1_le m k hB.1) (sgY2_ge m k hB.2)
  have hs := sin_near1 h0 h12 h7 (sgY1_le m k hB.1) (sgY2_ge m k hB.2)
  have ec : R.Eqv (R.cos (((phE t).im + perK m) + -perK k)) (R.cos (phE t).im) :=
    R.eqv_trans (cos_sub_per _ _) (cos_add_per _ _)
  have es : R.Eqv (R.sin (((phE t).im + perK m) + -perK k)) (R.sin (phE t).im) :=
    R.eqv_trans (sin_sub_per _ _) (sin_add_per _ _)
  have hc' : R.Le (R.ofQ (sgCos (sgY1 B1 m k) (sgY2 B2 m k)).1) (R.cos (phE t).im) ∧
      R.Le (R.cos (phE t).im) (R.ofQ (sgCos (sgY1 B1 m k) (sgY2 B2 m k)).2) :=
    ⟨R.le_of_le_of_eqv hc.1 ec, R.le_of_eqv_of_le (R.eqv_symm ec) hc.2⟩
  have hs' : R.Le (R.ofQ (sgSin (sgY1 B1 m k) (sgY2 B2 m k)).1) (R.sin (phE t).im) ∧
      R.Le (R.sin (phE t).im) (R.ofQ (sgSin (sgY1 B1 m k) (sgY2 B2 m k)).2) :=
    ⟨R.le_of_le_of_eqv hs.1 es, R.le_of_eqv_of_le (R.eqv_symm es) hs.2⟩
  exact iv_in_add ⟨ivMul_lo hc' ⟨hz.1, hz.2.1⟩, ivMul_hi hc' ⟨hz.1, hz.2.1⟩⟩
    (iv_in_neg ⟨ivMul_lo hs' ⟨hz.2.2.1, hz.2.2.2⟩, ivMul_hi hs' ⟨hz.2.2.1, hz.2.2.2⟩⟩)

/-- **`Ξ(t) ≤ 0`** when the interval of `phX` is nonnegative. -/
theorem xi_nonpos_of_boxes {t : R} {B1 B2 : Q} {m k : Nat} {zb : ZBox}
    (hB : R.Le (R.ofQ B1) (phE t).im ∧ R.Le (phE t).im (R.ofQ B2)) (hz : InZB (zLine t) zb) (h : sgOK B1 B2 m k)
    (hpos : Q.Le 0 (phXBox B1 B2 m k zb).1) : R.Le (RXi t) (R.ofQ 0) :=
  xi_nonpos_of_phase t (R.le_trans (R.ofQ_le hpos) (phX_box hB hz h).1)

/-- **`Ξ(t) ≥ 0`** when the interval of `phX` is nonpositive. -/
theorem xi_nonneg_of_boxes {t : R} {B1 B2 : Q} {m k : Nat} {zb : ZBox}
    (hB : R.Le (R.ofQ B1) (phE t).im ∧ R.Le (phE t).im (R.ofQ B2)) (hz : InZB (zLine t) zb) (h : sgOK B1 B2 m k)
    (hneg : Q.Le (phXBox B1 B2 m k zb).2 0) : R.Le (R.ofQ 0) (RXi t) :=
  xi_nonneg_of_phase t (R.le_trans (phX_box hB hz h).2 (R.ofQ_le hneg))

end C

end TDLean.PureReal
