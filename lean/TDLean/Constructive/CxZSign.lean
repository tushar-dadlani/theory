/-
  TDLean.Constructive.CxZSign -- **the sign of `Ξ(t)` from the two certificates** (W573): with `B(t) ∈ [B₁, B₂]`
  (`CxPhaseCert`) and `ζ(½ + it)` in a box (`CxZetaCert`), the quantity `phX t = cos B·Re ζ − sin B·Im ζ` of
  `Cx.xi_phase` lies in a rational interval (`Cx.phX_box`), and its sign gives the sign of `Ξ(t)` by
  `Cx.xi_nonneg_of_phase`/`Cx.xi_nonpos_of_phase` (`Cx.xi_nonneg_of_boxes`, `Cx.xi_nonpos_of_boxes`).

  Tools: `cos`, `sin` are Lipschitz with constant `1` (`Cx.cos_lip1`, `Cx.sin_lip1`, by the mean value bound with
  `|sin|, |cos| ≤ 1` -- `R.cos_lip` has the constant `Cbd (M+2) ≈ e^{M+2}`, useless for a bracket of width `0.02`),
  so the enclosure at the lower end of `[y₁, y₂]` moves to the whole interval at the cost of its width
  (`Cx.cos_near1`, `Cx.sin_near1`, after adding `m` and removing `k` periods); and the product of two rational intervals of
  arbitrary signs, `x·y = a₁y + (x − a₁)y` (`Cx.ivMul`, `Cx.ivMul_lo`, `Cx.ivMul_hi`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZetaCert
import TDLean.Constructive.CxPhaseCert
import TDLean.Constructive.CxHardyFin

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Lipschitz constant `1` -/

theorem cos_lip1 {M : Nat} (hM : 1 ≤ M) {x y : R} (hx : R.Le (R.abs x) (R.ofQ (mq M)))
    (hy : R.Le (R.abs y) (R.ofQ (mq M))) : R.Le (R.abs (R.cos y + -R.cos x)) (R.ofQ 1 * R.abs (y + -x)) :=
  R.mean_value_le (R.cos_hasDerivR M) R.cos_respects
    (fun z _ => R.le_of_eqv_of_le (R.abs_neg_eqv _) (R.abs_sin_le_one z)) (by decide) hM hx hy

theorem sin_lip1 {M : Nat} (hM : 1 ≤ M) {x y : R} (hx : R.Le (R.abs x) (R.ofQ (mq M)))
    (hy : R.Le (R.abs y) (R.ofQ (mq M))) : R.Le (R.abs (R.sin y + -R.sin x)) (R.ofQ 1 * R.abs (y + -x)) :=
  R.mean_value_le (R.sin_hasDerivR M) R.sin_respects (fun z _ => R.abs_cos_le_one z) (by decide) hM hx hy

theorem one_mul_ofQ (c : Q) : R.Eqv (R.ofQ 1 * R.ofQ c) (R.ofQ c) :=
  RE.eqv [] (e1 := .mul (.const 1) (.const c)) (e2 := .const c) fun v => by zq

/-- `cos`, `sin` enclosures of `y ∈ [y₁, y₂] ⊂ [0, MT]`: the series at `y₁` plus the width. -/
abbrev sgCos (y1 y2 : Q) : Q × Q :=
  ((cpStep PRC y1 KT).2.1 + -(tm (mq MT) KT) + -(y2 + -y1), (cpStep PRC y1 KT).2.2 + tm (mq MT) KT + (y2 + -y1))
abbrev sgSin (y1 y2 : Q) : Q × Q :=
  ((spStep PRC y1 KT).2.1 + -(tm (mq MT) KT) + -(y2 + -y1), (spStep PRC y1 KT).2.2 + tm (mq MT) KT + (y2 + -y1))

theorem cos_near1 {y : R} {y1 y2 : Q} (h0 : Q.Le 0 y1) (h12 : Q.Le y1 y2) (h7 : Q.Le y2 (mq MT))
    (h1 : R.Le (R.ofQ y1) y) (h2 : R.Le y (R.ofQ y2)) :
    R.Le (R.ofQ (sgCos y1 y2).1) (R.cos y) ∧ R.Le (R.cos y) (R.ofQ (sgCos y1 y2).2) := by
  have hM := absq_le_MT h0 h12 h7
  have lip : R.Le (R.abs (R.cos y + -R.cos (R.ofQ y1))) (R.ofQ (y2 + -y1)) :=
    R.le_trans (cos_lip1 (M := MT) (by decide) (R.abs_ofQ_le hM) (abs_in_MT h0 h7 h1 h2))
      (R.le_of_le_of_eqv (R.mul_le_mul_left' (R.ofQ_le (by decide)) (abs_sub_in h12 h1 h2)) (one_mul_ofQ _))
  have lip' := R.le_of_eqv_of_le (R.abs_sub_comm' _ _) lip
  exact ⟨R.le_trans (R.le_of_eqv (ofQ_sub3 _ _ _)) (R.le_trans (R.add_le_add (cos_lo_step h0 hM PRC (by decide))
      (R.le_refl _)) (le_shift_lo (R.le_of_abs_add lip'))),
    R.le_trans (R.le_of_abs_add lip) (R.le_of_le_of_eqv (R.add_le_add (cos_hi_step h0 hM PRC (by decide)) (R.le_refl _))
      (ofQ_add3 _ _ _))⟩

theorem sin_near1 {y : R} {y1 y2 : Q} (h0 : Q.Le 0 y1) (h12 : Q.Le y1 y2) (h7 : Q.Le y2 (mq MT))
    (h1 : R.Le (R.ofQ y1) y) (h2 : R.Le y (R.ofQ y2)) :
    R.Le (R.ofQ (sgSin y1 y2).1) (R.sin y) ∧ R.Le (R.sin y) (R.ofQ (sgSin y1 y2).2) := by
  have hM := absq_le_MT h0 h12 h7
  have lip : R.Le (R.abs (R.sin y + -R.sin (R.ofQ y1))) (R.ofQ (y2 + -y1)) :=
    R.le_trans (sin_lip1 (M := MT) (by decide) (R.abs_ofQ_le hM) (abs_in_MT h0 h7 h1 h2))
      (R.le_of_le_of_eqv (R.mul_le_mul_left' (R.ofQ_le (by decide)) (abs_sub_in h12 h1 h2)) (one_mul_ofQ _))
  have lip' := R.le_of_eqv_of_le (R.abs_sub_comm' _ _) lip
  exact ⟨R.le_trans (R.le_of_eqv (ofQ_sub3 _ _ _)) (R.le_trans (R.add_le_add (sin_lo_step h0 hM PRC (by decide))
      (R.le_refl _)) (le_shift_lo (R.le_of_abs_add lip'))),
    R.le_trans (R.le_of_abs_add lip) (R.le_of_le_of_eqv (R.add_le_add (sin_hi_step h0 hM PRC (by decide)) (R.le_refl _))
      (ofQ_add3 _ _ _))⟩

/-! ## Products of intervals -/

/-- `x·y` for `x ∈ a`, `y ∈ b`: `x y = a₁ y + (x − a₁) y`, the second term bracketed by the sign of `b`. -/
def ivMul (a b : Q × Q) : Q × Q :=
  ((ivS a.1 b).1 + (if Q.Le 0 b.1 then 0 else (a.2 + -a.1) * b.1),
   (ivS a.1 b).2 + (if Q.Le 0 b.2 then (a.2 + -a.1) * b.2 else 0))

theorem ivMul_alg (x y : R) (a1 : Q) : R.Eqv (x * y) (R.ofQ a1 * y + (x + -R.ofQ a1) * y) :=
  RE.eqv [x, y] (e1 := .mul (.var 0) (.var 1))
    (e2 := .add (.mul (.const a1) (.var 1)) (.mul (.add (.var 0) (.neg (.const a1))) (.var 1))) fun v => by zq

theorem sub_nonneg_of_le {x : R} {a : Q} (h : R.Le (R.ofQ a) x) : R.Le (R.ofQ 0) (x + -R.ofQ a) :=
  R.le_of_eqv_of_le (RE.eqv [] (e1 := .const 0) (e2 := .add (.const a) (.neg (.const a))) fun v => by zq)
    (R.add_le_add h (R.le_refl _))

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
      have hm := R.mul_le_mul_nonneg hd1 (R.ofQ_le hb')
      exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const ((a.2 + -a.1) * b.1))
        (e2 := .neg (.mul (.const (a.2 + -a.1)) (.const (-b.1)))) fun v => by zq))
        (R.le_of_le_of_eqv (R.neg_le_neg hm) (RE.eqv [x] (e1 := .neg (.mul (.add (.var 0) (.neg (.const a.1))) (.const (-b.1))))
          (e2 := .mul (.add (.var 0) (.neg (.const a.1))) (.const b.1)) fun v => by zq))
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
      exact R.le_of_le_of_eqv (R.mul_le_mul_nonneg hd1 (R.ofQ_le hb)) (R.eqv_symm (ofQ_mul2 _ _))
    · rename_i hb
      have hb' : Q.Le 0 (-b.2) := Q.neg_le_neg' (Q.le_of_lt (Q.lt_of_not_le hb))
      have hm := R.mul_nonneg hd0 (R.ofQ_le hb')
      exact R.le_trans (R.le_of_eqv (RE.eqv [x] (e1 := .mul (.add (.var 0) (.neg (.const a.1))) (.const b.2))
        (e2 := .neg (.mul (.add (.var 0) (.neg (.const a.1))) (.const (-b.2)))) fun v => by zq))
        (R.le_of_le_of_eqv (R.neg_le_neg hm) (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by zq))
  exact R.le_of_eqv_of_le (ivMul_alg x y a.1) (R.le_of_le_of_eqv (R.add_le_add h1 (R.le_trans h2 h3)) R.ofQ_add)

abbrev ivNeg (i : Q × Q) : Q × Q := (-i.2, -i.1)

theorem iv_in_neg {x : R} {i : Q × Q} (hx : R.Le (R.ofQ i.1) x ∧ R.Le x (R.ofQ i.2)) :
    R.Le (R.ofQ (ivNeg i).1) (-x) ∧ R.Le (-x) (R.ofQ (ivNeg i).2) :=
  ⟨R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (-i.2)) (e2 := .neg (.const i.2)) fun v => by zq) (R.neg_le_neg hx.2),
    R.le_of_le_of_eqv (R.neg_le_neg hx.1) (RE.eqv [] (e1 := .neg (.const i.1)) (e2 := .const (-i.1)) fun v => by zq)⟩

/-! ## The sign of `Ξ(t)` -/

/-- **`cos(x + 2πm) = cos x`.** -/
theorem cos_add_per (x : R) : ∀ m, R.Eqv (R.cos (x + perK m)) (R.cos x)
  | 0 => R.cos_respects (RE.eqv [x, R.pi] (e1 := .add (.var 0) (.mul (.const (mq 0)) (.add (.var 1) (.var 1))))
      (e2 := .var 0) fun v => by qrh2)
  | m + 1 => R.eqv_trans (R.cos_respects (R.eqv_trans (R.add_respects (R.eqv_refl _) (perK_succ m))
      (RE.eqv [x, perK m, R.pi + R.pi] (e1 := .add (.var 0) (.add (.var 1) (.var 2)))
        (e2 := .add (.add (.var 0) (.var 1)) (.var 2)) fun v => by zq)))
      (R.eqv_trans (R.cos_periodic _) (cos_add_per x m))

theorem sin_add_per (x : R) : ∀ m, R.Eqv (R.sin (x + perK m)) (R.sin x)
  | 0 => R.sin_respects (RE.eqv [x, R.pi] (e1 := .add (.var 0) (.mul (.const (mq 0)) (.add (.var 1) (.var 1))))
      (e2 := .var 0) fun v => by qrh2)
  | m + 1 => R.eqv_trans (R.sin_respects (R.eqv_trans (R.add_respects (R.eqv_refl _) (perK_succ m))
      (RE.eqv [x, perK m, R.pi + R.pi] (e1 := .add (.var 0) (.add (.var 1) (.var 2)))
        (e2 := .add (.add (.var 0) (.var 1)) (.var 2)) fun v => by zq)))
      (R.eqv_trans (R.sin_periodic _) (sin_add_per x m))

/-- The reduced argument `B + 2πm − 2πk` lies in `[sgY1, sgY2]`. -/
abbrev sgY1 (B1 : Q) (m k : Nat) : Q := B1 + mq m * tpL + -(mq k * tpU)
abbrev sgY2 (B2 : Q) (m k : Nat) : Q := B2 + mq m * tpU + -(mq k * tpL)

/-- `m` periods added and `k` removed bring `[B₁, B₂]` into `[0, MT]`. -/
def sgOK (B1 B2 : Q) (m k : Nat) : Bool :=
  decide (Q.Le 0 (sgY1 B1 m k)) && decide (Q.Le (sgY1 B1 m k) (sgY2 B2 m k)) && decide (Q.Le (sgY2 B2 m k) (mq MT))

/-- The interval of `phX = cos B·Re ζ − sin B·Im ζ`. -/
def phXBox (B1 B2 : Q) (m k : Nat) (zb : ZBox) : Q × Q :=
  ivAdd (ivMul (sgCos (sgY1 B1 m k) (sgY2 B2 m k)) zb.1) (ivNeg (ivMul (sgSin (sgY1 B1 m k) (sgY2 B2 m k)) zb.2))

theorem sgY1_le {B : R} {B1 : Q} (m k : Nat) (hB : R.Le (R.ofQ B1) B) : R.Le (R.ofQ (sgY1 B1 m k)) ((B + perK m) + -perK k) :=
  zx_sub_lo (R.le_of_eqv_of_le (R.eqv_symm R.ofQ_add) (R.add_le_add hB (perK_ge m))) (perK_le k)

theorem sgY2_ge {B : R} {B2 : Q} (m k : Nat) (hB : R.Le B (R.ofQ B2)) : R.Le ((B + perK m) + -perK k) (R.ofQ (sgY2 B2 m k)) :=
  zx_sub_hi (R.le_of_le_of_eqv (R.add_le_add hB (perK_le m)) R.ofQ_add) (perK_ge k)

/-- **`phX t ∈ phXBox`** from the phase bracket and the `ζ` box. -/
theorem phX_box {t : R} {B1 B2 : Q} {m k : Nat} {zb : ZBox} (hB : R.Le (R.ofQ B1) (phE t).im ∧ R.Le (phE t).im (R.ofQ B2))
    (hz : InZB (zLine t) zb) (h : sgOK B1 B2 m k = true) :
    R.Le (R.ofQ (phXBox B1 B2 m k zb).1) (phX t) ∧ R.Le (phX t) (R.ofQ (phXBox B1 B2 m k zb).2) := by
  simp only [sgOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h0, h12⟩, h7⟩ := h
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
    (hB : R.Le (R.ofQ B1) (phE t).im ∧ R.Le (phE t).im (R.ofQ B2)) (hz : InZB (zLine t) zb) (h : sgOK B1 B2 m k = true)
    (hpos : Q.Le 0 (phXBox B1 B2 m k zb).1) : R.Le (RXi t) (R.ofQ 0) :=
  xi_nonpos_of_phase t (R.le_trans (R.ofQ_le hpos) (phX_box hB hz h).1)

/-- **`Ξ(t) ≥ 0`** when the interval of `phX` is nonpositive. -/
theorem xi_nonneg_of_boxes {t : R} {B1 B2 : Q} {m k : Nat} {zb : ZBox}
    (hB : R.Le (R.ofQ B1) (phE t).im ∧ R.Le (phE t).im (R.ofQ B2)) (hz : InZB (zLine t) zb) (h : sgOK B1 B2 m k = true)
    (hneg : Q.Le (phXBox B1 B2 m k zb).2 0) : R.Le (R.ofQ 0) (RXi t) :=
  xi_nonneg_of_phase t (R.le_trans (phX_box hB hz h).2 (R.ofQ_le hneg))

end Cx

end TDLean.Constructive
