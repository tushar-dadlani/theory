/-
  TDLean.Constructive.CxRH51 -- **the Riemann hypothesis up to height 51.5** (W581).

  The twenty zeros of `ξ` in `[-1/2, 1] × [-103/4, 103/4]` (`w = s/2`) known from W574 -- `ξ(1/4 + iγ_j/2) = 0`
  with `γ_j` in the ten intervals of `ten_zeros_50`, and their conjugates -- are turned into `Cx.ZPt` data
  (`Cx.lzPt`, `Cx.lzPtC`): the approximant `(1/4, ±(a+b)/4)`, radius `(b−a)/4`, margin `1/2`, Rouché constant `7`.
  They are pairwise `1/4` apart (imaginary parts in disjoint intervals, `Cx.hap20`). A further zero `w` with
  `|Re w − 1/4| ≥ 1/(A'+1)` is apart from all of them, keeps a margin from the boundary (`Cx.margin_sides`), so
  it is a twenty-first `ZPt` (`Cx.ZPt.ofMargin`), and `Cx.wind_ge` gives winding number `≥ 21`, against the exact
  count `20` of W576 (`Cx.count_515`, `Cx.no_extra_zero`). Cotransitivity on `Re w` then gives
  **`Re w = 1/4` for every zero of `ξ` in the rectangle** (`Cx.rh_upto_51`): every zero of `ζ` with
  `|Im s| ≤ 51.5` in the strip `-1 ≤ Re s ≤ 2` lies on the critical line.
  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZPtGen
import TDLean.Constructive.CxWindSimple
import TDLean.Constructive.CxZeroList50
import TDLean.Constructive.CxCount515
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

set_option linter.style.longLine false

/-! ## A located zero on the line -/

/-- A zero `ζ(½ + iγ) = 0` with `γ ∈ [a, b]`. -/
structure LZ (a b : Q) where
  γ : R
  h1 : R.Le (R.ofQ a) γ
  h2 : R.Le γ (R.ofQ b)
  h0 : Eqv (zLine γ) (ofR (R.ofQ 0))

theorem conj_zero_w : Eqv (conj (ofR (R.ofQ 0))) (ofR (R.ofQ 0)) :=
  ⟨R.eqv_refl _, RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun _ => by simp only [RE.ev]; decide⟩

/-- `ξ(¼ + iγ/2) = 0`. -/
theorem xi_zero_lz {a b : Q} (L : LZ a b) : Eqv (Xi (wLine L.γ)) (ofR (R.ofQ 0)) :=
  eqv_trans (Xi_zGam L.γ) (eqv_trans (mul_respects (eqv_refl _) (eqv_trans (mul_respects (eqv_refl _) L.h0)
    (mul_zero_eqv _))) (mul_zero_eqv _))

/-- `ξ(¼ − iγ/2) = 0`. -/
theorem xi_zero_lzC {a b : Q} (L : LZ a b) : Eqv (Xi (conj (wLine L.γ))) (ofR (R.ofQ 0)) :=
  eqv_trans (eqv_symm (cj_Xi _)) (eqv_trans (conj_resp (xi_zero_lz L)) conj_zero_w)

theorem halfw_nonneg : R.Le (R.ofQ 0) (R.ofQ (invSucc 1)) := R.ofQ_le (invSucc_nonneg 1)

/-- `a/2 ≤ Im(¼ + iγ/2) ≤ b/2`. -/
theorem lz_im_lo {a b : Q} (L : LZ a b) : R.Le (R.ofQ (a * invSucc 1)) (wLine L.γ).im :=
  R.le_of_eqv_of_le (R.eqv_trans (R.eqv_symm (ofQ_mulW _ _)) (R.mul_comm _ _)) (R.mul_le_mul_left' halfw_nonneg L.h1)
theorem lz_im_hi {a b : Q} (L : LZ a b) : R.Le (wLine L.γ).im (R.ofQ (b * invSucc 1)) :=
  R.le_of_le_of_eqv (R.mul_le_mul_left' halfw_nonneg L.h2) (R.eqv_trans (R.mul_comm _ _) (ofQ_mulW _ _))
theorem lzC_im_lo {a b : Q} (L : LZ a b) : R.Le (R.ofQ (-(b * invSucc 1))) (conj (wLine L.γ)).im :=
  R.le_of_eqv_of_le (R.eqv_symm (negq _)) (R.neg_le_neg (lz_im_hi L))
theorem lzC_im_hi {a b : Q} (L : LZ a b) : R.Le (conj (wLine L.γ)).im (R.ofQ (-(a * invSucc 1))) :=
  R.le_of_le_of_eqv (R.neg_le_neg (lz_im_lo L)) (negq _)

theorem lz_re {a b : Q} (L : LZ a b) : (wLine L.γ).re = R.ofQ (invSucc 3) := rfl
theorem lzC_re {a b : Q} (L : LZ a b) : (conj (wLine L.γ)).re = R.ofQ (invSucc 3) := rfl

theorem r515_x1 : Q.Eqv r515.x1 (invSucc 3 + -(mq 3 * invSucc 3)) := by decide
theorem r515_x2 : Q.Eqv r515.x2 (invSucc 3 + mq 3 * invSucc 3) := by decide
theorem r515_y1 : Q.Eqv r515.y1 (0 + -(mq 103 * invSucc 3)) := by decide
theorem r515_y2 : Q.Eqv r515.y2 (0 + mq 103 * invSucc 3) := by decide

/-- Membership of a point with `Re = ¼` and `|Im| ≤ 25` in `r₅₁₅`. -/
theorem in_r515 {z : Cx} (hre : z.re = R.ofQ (invSucc 3)) (h1 : R.Le (R.ofQ (-mq 25)) z.im) (h2 : R.Le z.im (R.ofQ (mq 25))) :
    r515.In z :=
  ⟨⟨hre ▸ R.ofQ_le (by decide), hre ▸ R.ofQ_le (by decide)⟩,
   ⟨R.le_trans (R.ofQ_le (by decide)) h1, R.le_trans h2 (R.ofQ_le (by decide))⟩⟩

/-- `|Im z − (a+b)/4| ≤ (b−a)/4` from `a/2 ≤ Im z ≤ b/2`. -/
theorem im_dev {y : R} {a b : Q} (h1 : R.Le (R.ofQ (a * invSucc 1)) y) (h2 : R.Le y (R.ofQ (b * invSucc 1))) :
    R.Le (R.abs (y + -R.ofQ ((a + b) * invSucc 3))) (R.ofQ ((b + -a) * invSucc 3)) := by
  refine R.abs_le_of_both ?_ ?_
  · exact R.le_of_le_of_eqv (R.add_le_add h2 (R.le_refl _)) (R.eqv_trans (R.add_respects (R.eqv_refl _) (negq _))
      (R.eqv_trans R.ofQ_add (R.ofQ_eqv (by unfold Q.Eqv invSucc; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; push_cast; iring))))
  · refine R.le_of_eqv_of_le (RE.eqv [y, R.ofQ ((a + b) * invSucc 3)] (e1 := .neg (.add (.var 0) (.neg (.var 1))))
      (e2 := .add (.var 1) (.neg (.var 0))) fun v => by qringc) ?_
    exact R.le_of_le_of_eqv (R.add_le_add (R.le_refl _) (R.neg_le_neg h1)) (R.eqv_trans (R.add_respects (R.eqv_refl _) (negq _))
      (R.eqv_trans R.ofQ_add (R.ofQ_eqv (by unfold Q.Eqv invSucc; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; push_cast; iring))))

/-- **The `ZPt` of a located zero on the line.** -/
def lzPt {a b : Q} (L : LZ a b) (ha : Q.Le 0 (a * invSucc 1)) (hb : Q.Le (b * invSucc 1) (mq 25)) (δ : Q)
    (hδq : Q.Le ((b + -a) * invSucc 3) δ) (hdc : Q.Le (δ + invSucc 7) (invSucc 1))
    (hpy : Q.Le (Q.abs ((a + b) * invSucc 3)) (mq 26))
    (hy1 : Q.Lt r515.y1 ((a + b) * invSucc 3 + -invSucc 1)) (hy2 : Q.Lt ((a + b) * invSucc 3 + invSucc 1) r515.y2) :
    ZPt r515 26 :=
  { z := wLine L.γ,
    hz := in_r515 (lz_re L) (R.le_trans (R.ofQ_le (Q.le_trans (by decide) ha)) (lz_im_lo L)) (R.le_trans (lz_im_hi L) (R.ofQ_le hb)),
    px := invSucc 3, py := (a + b) * invSucc 3, E0 := 1, δ := δ, c' := 7,
    hpx := by decide, hpy := hpy, hx1 := by decide, hx2 := by decide, hy1 := hy1, hy2 := hy2,
    hδ := R.le_trans (R.add_le_add (R.le_of_eqv (R.eqv_trans (R.abs_respects (RE.eqv [] (e1 := .add (.const (invSucc 3))
      (.neg (.const (invSucc 3)))) (e2 := .const 0) fun _ => by simp only [RE.ev]; decide)) (R.abs_of_nonneg (R.le_refl _))))
      (im_dev (lz_im_lo L) (lz_im_hi L))) (R.le_trans (R.le_of_eqv (zero_addW _)) (R.ofQ_le hδq)),
    hdc := hdc }

/-- **The `ZPt` of the conjugate zero.** -/
def lzPtC {a b : Q} (L : LZ a b) (ha : Q.Le 0 (a * invSucc 1)) (hb : Q.Le (b * invSucc 1) (mq 25)) (δ : Q)
    (hδq : Q.Le ((b + -a) * invSucc 3) δ) (hdc : Q.Le (δ + invSucc 7) (invSucc 1))
    (hpy : Q.Le (Q.abs (-((a + b) * invSucc 3))) (mq 26))
    (hy1 : Q.Lt r515.y1 (-((a + b) * invSucc 3) + -invSucc 1)) (hy2 : Q.Lt (-((a + b) * invSucc 3) + invSucc 1) r515.y2) :
    ZPt r515 26 :=
  { z := conj (wLine L.γ),
    hz := in_r515 (lzC_re L) (R.le_trans (R.ofQ_le (Q.neg_le_neg' hb)) (lzC_im_lo L))
      (R.le_trans (lzC_im_hi L) (R.ofQ_le (Q.le_trans (Q.neg_le_neg' ha) (by decide)))),
    px := invSucc 3, py := -((a + b) * invSucc 3), E0 := 1, δ := δ, c' := 7,
    hpx := by decide, hpy := hpy, hx1 := by decide, hx2 := by decide, hy1 := hy1, hy2 := hy2,
    hδ := R.le_trans (R.add_le_add (R.le_of_eqv (R.eqv_trans (R.abs_respects (RE.eqv [] (e1 := .add (.const (invSucc 3))
      (.neg (.const (invSucc 3)))) (e2 := .const 0) fun _ => by simp only [RE.ev]; decide)) (R.abs_of_nonneg (R.le_refl _))))
      (R.le_of_eqv_of_le (R.abs_respects (R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects (negq _)))
        (RE.eqv [(wLine L.γ).im, R.ofQ ((a + b) * invSucc 3)] (e1 := .add (.neg (.var 0)) (.neg (.neg (.var 1))))
          (e2 := .neg (.add (.var 0) (.neg (.var 1)))) fun v => by qringc)))
        (R.le_of_eqv_of_le (R.abs_neg_eqv _) (im_dev (lz_im_lo L) (lz_im_hi L)))))
      (R.le_trans (R.le_of_eqv (zero_addW _)) (R.ofQ_le hδq)),
    hdc := hdc }

/-! ## Apartness from the imaginary parts -/

theorem apart_of_im_gap {z w : Cx} {hi lo : Q} (hz : R.Le z.im (R.ofQ hi)) (hw : R.Le (R.ofQ lo) w.im)
    (h : Q.Le (hi + invSucc 3) lo) : R.Le (R.ofQ (invSucc 3)) (norm (z + -w)) :=
  R.le_trans (R.le_of_eqv_of_le (RE.eqv [R.ofQ hi, R.ofQ lo] (e1 := .const (invSucc 3)) (e2 := .add (.add (.var 0) (.const (invSucc 3))) (.neg (.var 0))) fun v => by qringc)
    (R.le_trans (R.add_le_add (R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le h)) (R.le_refl _))
      (R.le_trans (R.add_le_add hw (R.neg_le_neg hz)) (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.eqv_trans (R.abs_respects
        (RE.eqv [w.im, z.im] (e1 := .add (.var 0) (.neg (.var 1))) (e2 := .neg (.add (.var 1) (.neg (.var 0)))) fun v => by qringc))
        (R.abs_neg_eqv _))))))) (abs_im_le (z + -w))

/-! ## The twenty zeros as a table -/

/-- The imaginary parts: `[a/2, b/2]` for the ten zeros on the line, `[−b/2, −a/2]` for the conjugates. -/
def ivLo : Nat → Q
  | 0 => t14 * invSucc 1
  | 1 => t21 * invSucc 1
  | 2 => t25 * invSucc 1
  | 3 => t30 * invSucc 1
  | 4 => t32 * invSucc 1
  | 5 => t37 * invSucc 1
  | 6 => t40 * invSucc 1
  | 7 => t43 * invSucc 1
  | 8 => t47 * invSucc 1
  | 9 => t49 * invSucc 1
  | 10 => -(t15 * invSucc 1)
  | 11 => -(t22 * invSucc 1)
  | 12 => -(t26 * invSucc 1)
  | 13 => -(t31 * invSucc 1)
  | 14 => -(t33 * invSucc 1)
  | 15 => -(t38 * invSucc 1)
  | 16 => -(t41 * invSucc 1)
  | 17 => -(t44 * invSucc 1)
  | 18 => -(t485 * invSucc 1)
  | 19 => -(t50 * invSucc 1)
  | _ => 0

def ivHi : Nat → Q
  | 0 => t15 * invSucc 1
  | 1 => t22 * invSucc 1
  | 2 => t26 * invSucc 1
  | 3 => t31 * invSucc 1
  | 4 => t33 * invSucc 1
  | 5 => t38 * invSucc 1
  | 6 => t41 * invSucc 1
  | 7 => t44 * invSucc 1
  | 8 => t485 * invSucc 1
  | 9 => t50 * invSucc 1
  | 10 => -(t14 * invSucc 1)
  | 11 => -(t21 * invSucc 1)
  | 12 => -(t25 * invSucc 1)
  | 13 => -(t30 * invSucc 1)
  | 14 => -(t32 * invSucc 1)
  | 15 => -(t37 * invSucc 1)
  | 16 => -(t40 * invSucc 1)
  | 17 => -(t43 * invSucc 1)
  | 18 => -(t47 * invSucc 1)
  | 19 => -(t49 * invSucc 1)
  | _ => 0

/-- The intervals are pairwise `1/4` apart. -/
theorem key20 : ∀ i, i < 20 → ∀ j, j < 20 → i ≠ j →
    Q.Le (ivHi i + invSucc 3) (ivLo j) ∨ Q.Le (ivHi j + invSucc 3) (ivLo i) := by decide

/-- **The twenty zeros** (index `< 10`: on the line; `10 ≤ index < 20`: conjugates). -/
def zs20 (L1 : LZ t14 t15) (L2 : LZ t21 t22) (L3 : LZ t25 t26) (L4 : LZ t30 t31) (L5 : LZ t32 t33) (L6 : LZ t37 t38) (L7 : LZ t40 t41) (L8 : LZ t43 t44) (L9 : LZ t47 t485) (L10 : LZ t49 t50) : Nat → ZPt r515 26
  | 0 => lzPt L1 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 1 => lzPt L2 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 2 => lzPt L3 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 3 => lzPt L4 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 4 => lzPt L5 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 5 => lzPt L6 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 6 => lzPt L7 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 7 => lzPt L8 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 8 => lzPt L9 (by decide) (by decide) ⟨3, 8, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 9 => lzPt L10 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 10 => lzPtC L1 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 11 => lzPtC L2 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 12 => lzPtC L3 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 13 => lzPtC L4 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 14 => lzPtC L5 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 15 => lzPtC L6 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 16 => lzPtC L7 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 17 => lzPtC L8 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 18 => lzPtC L9 (by decide) (by decide) ⟨3, 8, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 19 => lzPtC L10 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | _ => lzPt L1 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem h0s20 (L1 : LZ t14 t15) (L2 : LZ t21 t22) (L3 : LZ t25 t26) (L4 : LZ t30 t31) (L5 : LZ t32 t33) (L6 : LZ t37 t38) (L7 : LZ t40 t41) (L8 : LZ t43 t44) (L9 : LZ t47 t485) (L10 : LZ t49 t50) : ∀ i, i < 20 → Eqv (Xi (zs20 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 i).z) (ofR (R.ofQ 0))
  | 0, _ => xi_zero_lz L1
  | 1, _ => xi_zero_lz L2
  | 2, _ => xi_zero_lz L3
  | 3, _ => xi_zero_lz L4
  | 4, _ => xi_zero_lz L5
  | 5, _ => xi_zero_lz L6
  | 6, _ => xi_zero_lz L7
  | 7, _ => xi_zero_lz L8
  | 8, _ => xi_zero_lz L9
  | 9, _ => xi_zero_lz L10
  | 10, _ => xi_zero_lzC L1
  | 11, _ => xi_zero_lzC L2
  | 12, _ => xi_zero_lzC L3
  | 13, _ => xi_zero_lzC L4
  | 14, _ => xi_zero_lzC L5
  | 15, _ => xi_zero_lzC L6
  | 16, _ => xi_zero_lzC L7
  | 17, _ => xi_zero_lzC L8
  | 18, _ => xi_zero_lzC L9
  | 19, _ => xi_zero_lzC L10
  | n + 20, h => absurd h (by omega)

theorem im20 (L1 : LZ t14 t15) (L2 : LZ t21 t22) (L3 : LZ t25 t26) (L4 : LZ t30 t31) (L5 : LZ t32 t33) (L6 : LZ t37 t38) (L7 : LZ t40 t41) (L8 : LZ t43 t44) (L9 : LZ t47 t485) (L10 : LZ t49 t50) : ∀ i, i < 20 → R.Le (R.ofQ (ivLo i)) (zs20 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 i).z.im ∧ R.Le (zs20 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 i).z.im (R.ofQ (ivHi i))
  | 0, _ => ⟨lz_im_lo L1, lz_im_hi L1⟩
  | 1, _ => ⟨lz_im_lo L2, lz_im_hi L2⟩
  | 2, _ => ⟨lz_im_lo L3, lz_im_hi L3⟩
  | 3, _ => ⟨lz_im_lo L4, lz_im_hi L4⟩
  | 4, _ => ⟨lz_im_lo L5, lz_im_hi L5⟩
  | 5, _ => ⟨lz_im_lo L6, lz_im_hi L6⟩
  | 6, _ => ⟨lz_im_lo L7, lz_im_hi L7⟩
  | 7, _ => ⟨lz_im_lo L8, lz_im_hi L8⟩
  | 8, _ => ⟨lz_im_lo L9, lz_im_hi L9⟩
  | 9, _ => ⟨lz_im_lo L10, lz_im_hi L10⟩
  | 10, _ => ⟨lzC_im_lo L1, lzC_im_hi L1⟩
  | 11, _ => ⟨lzC_im_lo L2, lzC_im_hi L2⟩
  | 12, _ => ⟨lzC_im_lo L3, lzC_im_hi L3⟩
  | 13, _ => ⟨lzC_im_lo L4, lzC_im_hi L4⟩
  | 14, _ => ⟨lzC_im_lo L5, lzC_im_hi L5⟩
  | 15, _ => ⟨lzC_im_lo L6, lzC_im_hi L6⟩
  | 16, _ => ⟨lzC_im_lo L7, lzC_im_hi L7⟩
  | 17, _ => ⟨lzC_im_lo L8, lzC_im_hi L8⟩
  | 18, _ => ⟨lzC_im_lo L9, lzC_im_hi L9⟩
  | 19, _ => ⟨lzC_im_lo L10, lzC_im_hi L10⟩
  | n + 20, h => absurd h (by omega)

theorem re20 (L1 : LZ t14 t15) (L2 : LZ t21 t22) (L3 : LZ t25 t26) (L4 : LZ t30 t31) (L5 : LZ t32 t33) (L6 : LZ t37 t38) (L7 : LZ t40 t41) (L8 : LZ t43 t44) (L9 : LZ t47 t485) (L10 : LZ t49 t50) : ∀ i, i < 20 → (zs20 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 i).z.re = R.ofQ (invSucc 3)
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | 8, _ => rfl
  | 9, _ => rfl
  | 10, _ => rfl
  | 11, _ => rfl
  | 12, _ => rfl
  | 13, _ => rfl
  | 14, _ => rfl
  | 15, _ => rfl
  | 16, _ => rfl
  | 17, _ => rfl
  | 18, _ => rfl
  | 19, _ => rfl
  | n + 20, h => absurd h (by omega)

theorem hap20 (L1 : LZ t14 t15) (L2 : LZ t21 t22) (L3 : LZ t25 t26) (L4 : LZ t30 t31) (L5 : LZ t32 t33) (L6 : LZ t37 t38) (L7 : LZ t40 t41) (L8 : LZ t43 t44) (L9 : LZ t47 t485) (L10 : LZ t49 t50) : ∀ i j, i < 20 → j < 20 → i ≠ j →
    R.Le (R.ofQ (invSucc 3)) (norm ((zs20 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 i).z + -(zs20 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 j).z)) := fun i j hi hj hij => by
  rcases key20 i hi j hj hij with h | h
  · exact apart_of_im_gap (im20 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 i hi).2 (im20 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 j hj).1 h
  · exact R.le_of_le_of_eqv (apart_of_im_gap (im20 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 j hj).2 (im20 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 i hi).1 h) (norm_sub_comm _ _)


/-! ## The twenty-first zero, and the contradiction -/

local notation "c515" => 2048 * (GLA (26 + 26) + 1)

/-- `r₅₁₅` lies in the disc `‖z − 1/4‖ ≤ 106/4`. -/
theorem hin515 : ∀ z, r515.In z → R.Le (norm (z + -ctr (invSucc 3) 0)) (R.ofQ (mq (105 + 1) * invSucc 3)) := fun z hz =>
  R.le_trans (R.add_le_add (abs_le_half_width (c := invSucc 3) (e := mq 3 * invSucc 3)
    (R.le_of_eqv_of_le (R.eqv_symm (R.ofQ_eqv r515_x1)) hz.1.1) (R.le_of_le_of_eqv hz.1.2 (R.ofQ_eqv r515_x2)))
    (abs_le_half_width (c := 0) (e := mq 103 * invSucc 3) (R.le_of_eqv_of_le (R.eqv_symm (R.ofQ_eqv r515_y1)) hz.2.1)
      (R.le_of_le_of_eqv hz.2.2 (R.ofQ_eqv r515_y2))))
    (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (by decide))))

/-- Adding a twenty-first point at index `20`. -/
def zs21 (zs : Nat → ZPt r515 26) (p : ZPt r515 26) (i : Nat) : ZPt r515 26 := if i = 20 then p else zs i

theorem zs21_last (zs : Nat → ZPt r515 26) (p : ZPt r515 26) : zs21 zs p 20 = p := by simp [zs21]
theorem zs21_lt (zs : Nat → ZPt r515 26) (p : ZPt r515 26) {i : Nat} (h : i < 20) : zs21 zs p i = zs i := by
  simp [zs21, Nat.ne_of_lt h]

/-- **No zero of `ξ` in `r₅₁₅` is apart from the line**: with the twenty known zeros it would give winding
  number `≥ 21`, against the exact count `20`. -/
theorem no_extra_zero (L1 : LZ t14 t15) (L2 : LZ t21 t22) (L3 : LZ t25 t26) (L4 : LZ t30 t31) (L5 : LZ t32 t33) (L6 : LZ t37 t38) (L7 : LZ t40 t41) (L8 : LZ t43 t44) (L9 : LZ t47 t485) (L10 : LZ t49 t50) {w : Cx} (hw : r515.In w) (h0 : Eqv (Xi w) (ofR (R.ofQ 0))) {A' : Nat}
    (hre : R.Le (R.ofQ (invSucc A')) (R.abs (w.re + -R.ofQ (invSucc 3)))) : False := by
  have hmar := margin_sides (xiHolo r515_bd) low515 hw h0
  have h0s : ∀ i, i < 21 → Eqv (Xi (zs21 (zs20 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10) (ZPt.ofMargin r515_bd hw hmar) i).z) (ofR (R.ofQ 0)) := by
    intro i hi
    by_cases h : i = 20
    · subst h; rw [zs21_last]; exact h0
    · rw [zs21_lt _ _ (by omega)]; exact h0s20 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 i (by omega)
  have hre' : ∀ j, j < 20 → R.Le (R.ofQ (invSucc (A' + 3))) (norm (w + -(zs20 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 j).z)) := fun j hj => by
    have e : (zs20 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 j).z.re = R.ofQ (invSucc 3) := re20 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 j hj
    refine R.le_trans (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _))) (R.le_trans hre
      (R.le_trans ?_ (abs_re_le (w + -(zs20 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 j).z))))
    show R.Le (R.abs (w.re + -R.ofQ (invSucc 3))) (R.abs (w.re + -(zs20 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 j).z.re))
    rw [e]; exact R.le_refl _
  have hap : ∀ i j, i < 21 → j < 21 → i ≠ j →
      R.Le (R.ofQ (invSucc (A' + 3))) (norm ((zs21 (zs20 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10) (ZPt.ofMargin r515_bd hw hmar) i).z +
        -(zs21 (zs20 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10) (ZPt.ofMargin r515_bd hw hmar) j).z)) := by
    intro i j hi hj hij
    by_cases h1 : i = 20
    · subst h1; rw [zs21_last, zs21_lt _ _ (by omega)]; exact hre' j (by omega)
    · by_cases h2 : j = 20
      · subst h2; rw [zs21_last, zs21_lt _ _ (by omega)]
        exact R.le_of_le_of_eqv (hre' i (by omega)) (norm_sub_comm _ _)
      · rw [zs21_lt _ _ (by omega), zs21_lt _ _ (by omega)]
        exact R.le_trans (R.ofQ_le (invSucc_anti (by omega))) (hap20 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 i j (by omega) (by omega) hij)
  have hB : HoloR (bigSq (invSucc 3) 0 (4 * pw32 21 105 - 1)) Xi Xid := xiHolo (bigSq_bd (B0 := 1) (by decide) (by decide) _)
  obtain ⟨m, hm, hwind⟩ := wind_ge r515_bd (by decide) hin515 21 (xiHolo r515_bd) hB _ h0s hap low515
  have e : Eqv (c2pi * ofR (R.ofQ (ofInt (m : Int)))) (c2pi * ofR (R.ofQ (ofInt 20))) := eqv_trans (eqv_symm hwind) count_515
  have := int_close (R.le_trans (R.le_of_eqv (norm_zero_eqv (eqv_trans (add_respects e (eqv_refl _)) (sub_self_zero _))))
    (R.ofQ_le (by decide)))
  omega

/-! ## The theorem -/

theorem q_two_quarter (k : Nat) : Q.Eqv (invSucc (4 * k + 3) + invSucc (4 * k + 3)) (invSucc (2 * k + 1)) := by
  unfold Q.Eqv invSucc; simp only [add_num, add_den]; push_cast; iring

theorem q_small_one (k : Nat) : Q.Eqv (invSucc k) (0 + ofInt ((1 : Nat) : Int) * invSucc k) := by
  unfold Q.Eqv ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring

/-- **The Riemann hypothesis up to height `51.5`**: every zero `w` of `ξ` in `[-1/2, 1] × [-103/4, 103/4]`
  (`s = 2w`: `-1 ≤ Re s ≤ 2`, `|Im s| ≤ 51.5`) has `Re w = 1/4`, i.e. `Re s = 1/2`. -/
theorem rh_upto_51 {w : Cx} (hw : r515.In w) (h0 : Eqv (Xi w) (ofR (R.ofQ 0))) : R.Eqv w.re (R.ofQ (invSucc 3)) := by
  obtain ⟨⟨γ1, h11, h12, h10⟩, ⟨γ2, h21, h22, h20⟩, ⟨γ3, h31, h32, h30⟩, ⟨γ4, h41, h42, h40⟩, ⟨γ5, h51, h52, h50⟩,
    ⟨γ6, h61, h62, h60⟩, ⟨γ7, h71, h72, h70⟩, ⟨γ8, h81, h82, h80⟩, ⟨γ9, h91, h92, h90⟩, ⟨γ10, h101, h102, h100⟩⟩ := ten_zeros_50
  refine R.eqv_of_abs_sub_le_zero (R.le_of_le_add_small (c := 1) (Y := R.ofQ 0) fun k => ?_)
  have hq := abs_seq_le w.re (4 * k + 3)
  have eq1 : R.Eqv (R.abs (R.ofQ (w.re.seq (4 * k + 3)) + -R.ofQ (invSucc 3))) (R.ofQ (Q.abs (w.re.seq (4 * k + 3) + -invSucc 3))) :=
    R.eqv_trans (R.abs_respects (R.eqv_trans (R.add_respects (R.eqv_refl _) (negq _)) R.ofQ_add)) (R.abs_ofQ_eqv _)
  cases (inferInstance : Decidable (Q.Le (Q.abs (w.re.seq (4 * k + 3) + -invSucc 3)) (invSucc (2 * k + 1)))) with
  | isTrue h =>
    refine R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [w.re, R.ofQ (w.re.seq (4 * k + 3)), R.ofQ (invSucc 3)]
      (e1 := .add (.var 0) (.neg (.var 2))) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.add (.var 1) (.neg (.var 2)))) fun v => by qringc)))
      (R.le_trans (R.abs_add_le _ _) ?_)
    refine R.le_trans (R.add_le_add (R.le_of_eqv_of_le (R.abs_sub_comm' _ _) hq) (R.le_of_eqv_of_le eq1 (R.ofQ_le h))) ?_
    exact R.le_of_le_of_eqv (R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le (q_rou k))) (R.eqv_trans (R.ofQ_eqv (q_small_one k)) (R.eqv_symm R.ofQ_add))
  | isFalse h =>
    exfalso
    have hlt := Q.lt_of_not_le h
    have T : R.Le (R.ofQ (Q.abs (w.re.seq (4 * k + 3) + -invSucc 3)))
        (R.abs (R.ofQ (w.re.seq (4 * k + 3)) + -w.re) + R.abs (w.re + -R.ofQ (invSucc 3))) :=
      R.le_trans (R.le_of_eqv (R.eqv_symm eq1)) (R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [w.re, R.ofQ (w.re.seq (4 * k + 3)), R.ofQ (invSucc 3)]
        (e1 := .add (.var 1) (.neg (.var 2))) (e2 := .add (.add (.var 1) (.neg (.var 0))) (.add (.var 0) (.neg (.var 2)))) fun v => by qringc)))
        (R.abs_add_le _ _))
    refine no_extra_zero ⟨γ1, h11, h12, h10⟩ ⟨γ2, h21, h22, h20⟩ ⟨γ3, h31, h32, h30⟩ ⟨γ4, h41, h42, h40⟩ ⟨γ5, h51, h52, h50⟩
      ⟨γ6, h61, h62, h60⟩ ⟨γ7, h71, h72, h70⟩ ⟨γ8, h81, h82, h80⟩ ⟨γ9, h91, h92, h90⟩ ⟨γ10, h101, h102, h100⟩ hw h0 (A' := 4 * k + 3) ?_
    refine R.le_of_add_le_add_r (Y := R.ofQ (invSucc (4 * k + 3))) ?_
    refine R.le_trans (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (q_two_quarter k)))) ?_
    refine R.le_trans (R.ofQ_le (Q.le_of_lt hlt)) (R.le_trans T ?_)
    exact R.le_of_le_of_eqv (R.add_le_add hq (R.le_refl _)) (R.add_commW _ _)

/-! ## The twenty zeros are simple -/

/-- **Every one of the twenty zeros is simple**, with an explicit positive rational lower bound on `|ξ'|`
  (indices `< 10`: `ξ'(¼ + iγⱼ/2)`; `10 ≤ index < 20`: the conjugates), from the exact count `20`
  (`count_515`) and the quantitative minimum-modulus argument (`simple_of_count`, W582). -/
theorem simple_51 (L1 : LZ t14 t15) (L2 : LZ t21 t22) (L3 : LZ t25 t26) (L4 : LZ t30 t31) (L5 : LZ t32 t33) (L6 : LZ t37 t38) (L7 : LZ t40 t41) (L8 : LZ t43 t44) (L9 : LZ t47 t485) (L10 : LZ t49 t50) : ∀ j, j < 20 → ∃ q : Q, Q.Lt 0 q ∧ R.Le (R.ofQ q) (norm (Xid (zs20 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 j).z)) :=
  simple_of_count r515_bd (by decide) hin515 (A := 3) 20 (xiHolo r515_bd)
    (xiHolo (bigSq_bd (B0 := 1) (by decide) (by decide) _)) (zs20 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10) (h0s20 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10) (hap20 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10) low515 count_515

/-- The first zero `ρ₁ = ½ + iγ₁`, `γ₁ ∈ [14, 15]`, is simple: `ξ'(¼ + iγ₁/2)` is apart from `0`. -/
theorem simple_51_first (L1 : LZ t14 t15) (L2 : LZ t21 t22) (L3 : LZ t25 t26) (L4 : LZ t30 t31) (L5 : LZ t32 t33) (L6 : LZ t37 t38) (L7 : LZ t40 t41) (L8 : LZ t43 t44) (L9 : LZ t47 t485) (L10 : LZ t49 t50) : ∃ q : Q, Q.Lt 0 q ∧ R.Le (R.ofQ q) (norm (Xid (wLine L1.γ))) :=
  simple_51 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 0 (by decide)

end Cx

end TDLean.Constructive
