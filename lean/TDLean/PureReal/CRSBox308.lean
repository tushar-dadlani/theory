/-
  TDLean.PureReal.CRSBox308 -- **H231: box arithmetic for the Riemann–Siegel certificate, with no axioms at all** (the
  parts of `TDLean.Constructive.CxRSBox` the height-308 chain uses).

  The rational boxes of `C.ZBox` (H222) are extended by the product of two intervals `C.ivMulR`
  (`xy = ac + a(y−c) + c(x−a) + (x−a)(y−c)`, `C.ivMulR_spec`) and of two boxes `C.zbMulR` (`C.inZB_mulR`), and by the
  exponential of a box with nonpositive real part `C.expBox re im k`: the modulus from `C.negLo`/`C.negHi`, the
  argument reduced by `k` periods and the trigonometric enclosures `C.cos_near1`/`C.sin_near1` (`C.expBox_spec`,
  `C.expBoxN_spec`, `C.expBoxS_spec`). The side conditions are one `Prop` decided by the kernel (`C.expBoxOK`).

  Guards: `TDLean/Audit/PureRealWave271.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CPhaseCert308
import TDLean.PureReal.CZSign308
import TDLean.PureReal.CKnData308
import TDLean.PureReal.CHoloCalc
import TDLean.PureReal.CThetaEval

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-! ## Intervals -/

/-- `x ∈ [i.1, i.2]`. -/
abbrev InIv (x : R) (i : Q × Q) : Prop := R.Le (R.ofQ i.1) x ∧ R.Le x (R.ofQ i.2)

theorem ofQ_sub_eqvQ (a b : Q) : R.Eqv (R.ofQ a + -R.ofQ b) (R.ofQ (a + -b)) :=
  RE.eqv [] (e1 := .add (.const a) (.neg (.const b))) (e2 := .const (a + -b)) fun _ => Q.eqv_refl' _

theorem ofQ_neg_eqvR (a : Q) : R.Eqv (R.ofQ (-a)) (-R.ofQ a) :=
  RE.eqv [] (e1 := .const (-a)) (e2 := .neg (.const a)) fun _ => Q.eqv_refl' _

/-- `−[a, b] = [−b, −a]`. -/
abbrev ivNegR (i : Q × Q) : Q × Q := (-i.2, -i.1)

theorem iv_in_negR {x : R} {i : Q × Q} (hx : InIv x i) : InIv (-x) (ivNegR i) :=
  ⟨R.le_of_eqv_of_le (ofQ_neg_eqvR _) (R.neg_le_neg hx.2), R.le_of_le_of_eqv (R.neg_le_neg hx.1) (R.eqv_symm (ofQ_neg_eqvR _))⟩

/-- `[a, b]·[c, d]` by `xy = ac + a(y−c) + c(x−a) + (x−a)(y−c)`. -/
def ivMulR (i j : Q × Q) : Q × Q :=
  ivAdd (ivAdd (ivAdd (i.1 * j.1, i.1 * j.1) (ivS i.1 (0, j.2 + -j.1))) (ivS j.1 (0, i.2 + -i.1)))
    (0, (i.2 + -i.1) * (j.2 + -j.1))

theorem ivmul_alg (a c x y : R) : R.Eqv (x * y) (a * c + a * (y + -c) + c * (x + -a) + (x + -a) * (y + -c)) :=
  RE.eqvQ [a, c, x, y] (e1 := .mul (.var 2) (.var 3))
    (e2 := .add (.add (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.add (.var 3) (.neg (.var 1)))))
      (.mul (.var 1) (.add (.var 2) (.neg (.var 0))))) (.mul (.add (.var 2) (.neg (.var 0))) (.add (.var 3) (.neg (.var 1)))))
    (by decide +kernel)

theorem sub_in {x : R} {a b : Q} (h1 : R.Le (R.ofQ a) x) (h2 : R.Le x (R.ofQ b)) :
    InIv (x + -R.ofQ a) (0, b + -a) :=
  ⟨R.sub_nonneg h1, R.le_of_le_of_eqv (R.add_le_add h2 (R.le_refl _)) (ofQ_sub_eqvQ b a)⟩

/-- **The product of intervals.** -/
theorem ivMulR_spec {x y : R} {i j : Q × Q} (hx : InIv x i) (hy : InIv y j) : InIv (x * y) (ivMulR i j) := by
  unfold ivMulR
  have e := ivmul_alg (R.ofQ i.1) (R.ofQ j.1) x y
  have h0 : InIv (R.ofQ i.1 * R.ofQ j.1) (i.1 * j.1, i.1 * j.1) :=
    ⟨R.le_of_eqv (ofQ_mul2 _ _), R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _))⟩
  have h1 : InIv (R.ofQ i.1 * (y + -R.ofQ j.1)) (ivS i.1 (0, j.2 + -j.1)) := iv_in_S _ (sub_in hy.1 hy.2)
  have h2 : InIv (R.ofQ j.1 * (x + -R.ofQ i.1)) (ivS j.1 (0, i.2 + -i.1)) := iv_in_S _ (sub_in hx.1 hx.2)
  have hu := sub_in hx.1 hx.2
  have hv := sub_in hy.1 hy.2
  have hb : R.Le (R.ofQ 0) (R.ofQ (i.2 + -i.1)) :=
    R.le_of_le_of_eqv (R.sub_nonneg (R.le_trans hx.1 hx.2)) (ofQ_sub_eqvQ _ _)
  have h3 : InIv ((x + -R.ofQ i.1) * (y + -R.ofQ j.1)) (0, (i.2 + -i.1) * (j.2 + -j.1)) :=
    ⟨R.mul_nonneg hu.1 hv.1, R.le_trans (rmul_le2 hu.2 hv.2 hb hv.1) (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _)))⟩
  exact iv_in_eqv (R.eqv_symm e) (iv_in_add (iv_in_add (iv_in_add h0 h1) h2) h3)

/-! ## Boxes -/

/-- The product of boxes. -/
def zbMulR (a b : ZBox) : ZBox :=
  (ivAdd (ivMulR a.1 b.1) (ivNegR (ivMulR a.2 b.2)), ivAdd (ivMulR a.1 b.2) (ivMulR a.2 b.1))

/-- **The product of boxes.** -/
theorem inZB_mulR {z w : C} {a b : ZBox} (hz : InZB z a) (hw : InZB w b) : InZB (z * w) (zbMulR a b) := by
  have hre : InIv (z.re * w.re + -(z.im * w.im)) (ivAdd (ivMulR a.1 b.1) (ivNegR (ivMulR a.2 b.2))) :=
    iv_in_add (ivMulR_spec ⟨hz.1, hz.2.1⟩ ⟨hw.1, hw.2.1⟩) (iv_in_negR (ivMulR_spec ⟨hz.2.2.1, hz.2.2.2⟩ ⟨hw.2.2.1, hw.2.2.2⟩))
  have him : InIv (z.re * w.im + z.im * w.re) (ivAdd (ivMulR a.1 b.2) (ivMulR a.2 b.1)) :=
    iv_in_add (ivMulR_spec ⟨hz.1, hz.2.1⟩ ⟨hw.2.2.1, hw.2.2.2⟩) (ivMulR_spec ⟨hz.2.2.1, hz.2.2.2⟩ ⟨hw.1, hw.2.1⟩)
  exact ⟨hre.1, hre.2, him.1, him.2⟩

/-- `−box`. -/
def zbNeg (a : ZBox) : ZBox := (ivNegR a.1, ivNegR a.2)

theorem inZB_neg {z : C} {a : ZBox} (hz : InZB z a) : InZB (-z) (zbNeg a) :=
  have h1 := iv_in_negR (x := z.re) ⟨hz.1, hz.2.1⟩
  have h2 := iv_in_negR (x := z.im) ⟨hz.2.2.1, hz.2.2.2⟩
  ⟨h1.1, h1.2, h2.1, h2.2⟩

/-- A real number in an interval, as a box. -/
theorem inZB_ofR {x : R} {i : Q × Q} (hx : InIv x i) : InZB (ofR x) (i, (0, 0)) :=
  ⟨hx.1, hx.2, R.le_refl _, R.le_refl _⟩

/-! ## The exponential of a box -/

/-- The argument reduced by `k` periods: `[im.1 − k·2πU, im.2 − k·2πL]`. -/
abbrev ebY1 (im : Q × Q) (k : Nat) : Q := im.1 + -(qn k * tpU)
abbrev ebY2 (im : Q × Q) (k : Nat) : Q := im.2 + -(qn k * tpL)

/-- The cosine and sine enclosures on the reduced argument (Lipschitz constant `1`). -/
def ebCos (im : Q × Q) (k : Nat) : Q × Q := sgCos (ebY1 im k) (ebY2 im k)
def ebSin (im : Q × Q) (k : Nat) : Q × Q := sgSin (ebY1 im k) (ebY2 im k)

/-- `e^{Re z}` for `Re z ∈ re`, `re.2 ≤ 0`: `[negLo(−re.1), negHi(−re.2)]`. -/
def ebMod (re : Q × Q) : Q × Q := (negLo (-re.1), negHi (-re.2))

/-- **The exponential of a box** (real part nonpositive, argument reduced by `k` periods). -/
def expBox (re im : Q × Q) (k : Nat) : ZBox := (ivMulR (ebMod re) (ebCos im k), ivMulR (ebMod re) (ebSin im k))

/-- The side conditions of `expBox`, one proposition for the kernel. -/
abbrev expBoxOK (re im : Q × Q) (k : Nat) : Prop :=
  negLoOK (-re.1) = true ∧ negHiOK (-re.2) = true ∧ Q.Le 0 (ebY1 im k) ∧ Q.Le (ebY1 im k) (ebY2 im k) ∧
  Q.Le (ebY2 im k) (qn MT)

/-- The modulus. -/
theorem ebMod_spec {x : R} {re : Q × Q} (h1 : negLoOK (-re.1) = true) (h2 : negHiOK (-re.2) = true) (hx : InIv x re) :
    InIv (R.exp x) (ebMod re) := by
  have e1 : R.Eqv (-R.ofQ (-re.1)) (R.ofQ re.1) :=
    RE.eqv [] (e1 := .neg (.const (-re.1))) (e2 := .const re.1) fun _ => by
      show Q.Eqv (-(-re.1)) re.1; generalize re.1 = a; pring
  have e2 : R.Eqv (-R.ofQ (-re.2)) (R.ofQ re.2) :=
    RE.eqv [] (e1 := .neg (.const (-re.2))) (e2 := .const re.2) fun _ => by
      show Q.Eqv (-(-re.2)) re.2; generalize re.2 = a; pring
  exact ⟨R.le_trans (negLo_spec h1) (R.le_trans (R.le_of_eqv (R.exp_respects e1)) (R.exp_mono hx.1)),
    R.le_trans (R.exp_mono hx.2) (R.le_trans (R.le_of_eqv (R.exp_respects (R.eqv_symm e2))) (negHi_spec h2))⟩

/-- **`exp z ∈ expBox re im k`** for `Re z ∈ re`, `Im z ∈ im`. -/
theorem expBox_spec {z : C} {re im : Q × Q} {k : Nat} (h : expBoxOK re im k)
    (hre : InIv z.re re) (him : InIv z.im im) : InZB (cexp z) (expBox re im k) := by
  obtain ⟨h1, h2, h0, h12, h7⟩ := h
  have hm := ebMod_spec h1 h2 hre
  have hy1 : R.Le (R.ofQ (ebY1 im k)) (z.im + -perK k) := zx_sub_lo him.1 (perK_le _)
  have hy2 : R.Le (z.im + -perK k) (R.ofQ (ebY2 im k)) := zx_sub_hi him.2 (perK_ge _)
  have hc := cos_near1 h0 h12 h7 hy1 hy2
  have hs := sin_near1 h0 h12 h7 hy1 hy2
  have hc' : InIv (R.cos z.im) (ebCos im k) :=
    ⟨R.le_of_le_of_eqv hc.1 (cos_sub_per _ _), R.le_of_eqv_of_le (R.eqv_symm (cos_sub_per _ _)) hc.2⟩
  have hs' : InIv (R.sin z.im) (ebSin im k) :=
    ⟨R.le_of_le_of_eqv hs.1 (sin_sub_per _ _), R.le_of_eqv_of_le (R.eqv_symm (sin_sub_per _ _)) hs.2⟩
  have hre' := iv_in_eqv (R.eqv_symm (cexp_re_eqv z)) (ivMulR_spec hm hc')
  have him' := iv_in_eqv (R.eqv_symm (cexp_im_eqv z)) (ivMulR_spec hm hs')
  exact ⟨hre'.1, hre'.2, him'.1, him'.2⟩

/-- **The exponential of a box with a nonpositive imaginary part**: `im` is the box of `−Im z`. -/
def expBoxN (re im : Q × Q) (k : Nat) : ZBox :=
  (ivMulR (ebMod re) (ebCos im k), ivNegR (ivMulR (ebMod re) (ebSin im k)))

theorem expBoxN_spec {z : C} {re im : Q × Q} {k : Nat} (h : expBoxOK re im k)
    (hre : InIv z.re re) (him : InIv (-z.im) im) : InZB (cexp z) (expBoxN re im k) := by
  obtain ⟨h1, h2, h0, h12, h7⟩ := h
  have hm := ebMod_spec h1 h2 hre
  have hy1 : R.Le (R.ofQ (ebY1 im k)) (-z.im + -perK k) := zx_sub_lo him.1 (perK_le _)
  have hy2 : R.Le (-z.im + -perK k) (R.ofQ (ebY2 im k)) := zx_sub_hi him.2 (perK_ge _)
  have hc := cos_near1 h0 h12 h7 hy1 hy2
  have hs := sin_near1 h0 h12 h7 hy1 hy2
  have hc' : InIv (R.cos z.im) (ebCos im k) :=
    ⟨R.le_of_le_of_eqv hc.1 (R.eqv_trans (cos_sub_per _ _) (R.cos_neg _)),
     R.le_of_eqv_of_le (R.eqv_symm (R.eqv_trans (cos_sub_per _ _) (R.cos_neg _))) hc.2⟩
  have hs' : InIv (-R.sin z.im) (ebSin im k) :=
    ⟨R.le_of_le_of_eqv hs.1 (R.eqv_trans (sin_sub_per _ _) (R.sin_neg _)),
     R.le_of_eqv_of_le (R.eqv_symm (R.eqv_trans (sin_sub_per _ _) (R.sin_neg _))) hs.2⟩
  have hre' := iv_in_eqv (R.eqv_symm (cexp_re_eqv z)) (ivMulR_spec hm hc')
  have him' : InIv (cexp z).im (ivNegR (ivMulR (ebMod re) (ebSin im k))) := by
    have h := iv_in_negR (ivMulR_spec hm hs')
    refine iv_in_eqv (R.eqv_trans (RE.eqvQ [R.exp z.re, R.sin z.im] (e1 := .neg (.mul (.var 0) (.neg (.var 1))))
      (e2 := .mul (.var 0) (.var 1)) (by decide +kernel)) (R.eqv_symm (cexp_im_eqv z))) h
  exact ⟨hre'.1, hre'.2, him'.1, him'.2⟩

/-- Both signs: `neg = true` means `im` boxes `−Im z`. -/
def expBoxS (neg : Bool) (re im : Q × Q) (k : Nat) : ZBox :=
  if neg then expBoxN re im k else expBox re im k

theorem expBoxS_spec {z : C} {neg : Bool} {re im : Q × Q} {k : Nat} (h : expBoxOK re im k)
    (hre : InIv z.re re) (him : if neg then InIv (-z.im) im else InIv z.im im) :
    InZB (cexp z) (expBoxS neg re im k) := by
  unfold expBoxS
  cases neg with
  | true => exact expBoxN_spec h hre him
  | false => exact expBox_spec h hre him

end C

end TDLean.PureReal
