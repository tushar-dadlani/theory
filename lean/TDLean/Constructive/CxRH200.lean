/-
  TDLean.Constructive.CxRH200 -- **the Riemann hypothesis up to height 200, and the simplicity of the zeros** (W584).

  The seventy-nine zeros of `ζ(½ + iγ)` located below `200` (`ten_zeros_50`, `zeros_new_100`, `zeros_new_200`) and their conjugates are
  one hundred fifty-eight pairwise apart zeros of `ξ` in `[-1/2, 1] × [-100, 100]` (`w = s/2`), as `Cx.ZPt` data; the exact count at
  height `200` is `158` (`count_200`). A further zero apart from the line would give winding number `≥ 159`
  (`Cx.wind_ge`), so **every zero of `ζ` with `|Im s| ≤ 200` lies on the critical line** (`Cx.rh_upto_200`), and the
  one hundred fifty-eight zeros are simple with explicit positive lower bounds on `|ξ'|` (`Cx.simple_200`). The method is that
  of `CxRH51` and `CxRH100` (W581–W583); only the data changed.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRH100
import TDLean.Constructive.CxZeroList200
import TDLean.Constructive.CxCount200

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

set_option linter.style.longLine false

/-! ## Located zeros as `ZPt` data on `r₁₀₀` -/

theorem r200_x1 : Q.Eqv r200.x1 (invSucc 3 + -(mq 3 * invSucc 3)) := by decide
theorem r200_x2 : Q.Eqv r200.x2 (invSucc 3 + mq 3 * invSucc 3) := by decide
theorem r200_y1 : Q.Eqv r200.y1 (0 + -(mq 400 * invSucc 3)) := by decide
theorem r200_y2 : Q.Eqv r200.y2 (0 + mq 400 * invSucc 3) := by decide

/-- Membership of a point with `Re = ¼` and `|Im| ≤ 50` in `r₁₀₀`. -/
theorem in_r200 {z : Cx} (hre : z.re = R.ofQ (invSucc 3)) (h1 : R.Le (R.ofQ (-mq 100)) z.im) (h2 : R.Le z.im (R.ofQ (mq 100))) :
    r200.In z :=
  ⟨⟨hre ▸ R.ofQ_le (by decide), hre ▸ R.ofQ_le (by decide)⟩,
   ⟨R.le_trans (R.ofQ_le (by decide)) h1, R.le_trans h2 (R.ofQ_le (by decide))⟩⟩

/-- The `ZPt` of a located zero on the line, for `r₁₀₀`. -/
def lzPt200 {a b : Q} (L : LZ a b) (ha : Q.Le 0 (a * invSucc 1)) (hb : Q.Le (b * invSucc 1) (mq 100)) (δ : Q)
    (hδq : Q.Le ((b + -a) * invSucc 3) δ) (hdc : Q.Le (δ + invSucc 7) (invSucc 1))
    (hpy : Q.Le (Q.abs ((a + b) * invSucc 3)) (mq 100))
    (hy1 : Q.Lt r200.y1 ((a + b) * invSucc 3 + -invSucc 1)) (hy2 : Q.Lt ((a + b) * invSucc 3 + invSucc 1) r200.y2) :
    ZPt r200 100 :=
  { z := wLine L.γ,
    hz := in_r200 (lz_re L) (R.le_trans (R.ofQ_le (Q.le_trans (by decide) ha)) (lz_im_lo L)) (R.le_trans (lz_im_hi L) (R.ofQ_le hb)),
    px := invSucc 3, py := (a + b) * invSucc 3, E0 := 1, δ := δ, c' := 7,
    hpx := by decide, hpy := hpy, hx1 := by decide, hx2 := by decide, hy1 := hy1, hy2 := hy2,
    hδ := R.le_trans (R.add_le_add (R.le_of_eqv (R.eqv_trans (R.abs_respects (RE.eqv [] (e1 := .add (.const (invSucc 3))
      (.neg (.const (invSucc 3)))) (e2 := .const 0) fun _ => by simp only [RE.ev]; decide)) (R.abs_of_nonneg (R.le_refl _))))
      (im_dev (lz_im_lo L) (lz_im_hi L))) (R.le_trans (R.le_of_eqv (zero_addW _)) (R.ofQ_le hδq)),
    hdc := hdc }

/-- The `ZPt` of the conjugate zero, for `r₁₀₀`. -/
def lzPtC200 {a b : Q} (L : LZ a b) (ha : Q.Le 0 (a * invSucc 1)) (hb : Q.Le (b * invSucc 1) (mq 100)) (δ : Q)
    (hδq : Q.Le ((b + -a) * invSucc 3) δ) (hdc : Q.Le (δ + invSucc 7) (invSucc 1))
    (hpy : Q.Le (Q.abs (-((a + b) * invSucc 3))) (mq 100))
    (hy1 : Q.Lt r200.y1 (-((a + b) * invSucc 3) + -invSucc 1)) (hy2 : Q.Lt (-((a + b) * invSucc 3) + invSucc 1) r200.y2) :
    ZPt r200 100 :=
  { z := conj (wLine L.γ),
    hz := in_r200 (lzC_re L) (R.le_trans (R.ofQ_le (Q.neg_le_neg' hb)) (lzC_im_lo L))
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

/-! ## The one hundred fifty-eight zeros as a table -/

def ivLo200 : Nat → Q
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
  | 10 => t52 * invSucc 1
  | 11 => t555 * invSucc 1
  | 12 => t585 * invSucc 1
  | 13 => t605 * invSucc 1
  | 14 => t645 * invSucc 1
  | 15 => t665 * invSucc 1
  | 16 => t69 * invSucc 1
  | 17 => t715 * invSucc 1
  | 18 => t75 * invSucc 1
  | 19 => t77 * invSucc 1
  | 20 => t785 * invSucc 1
  | 21 => t825 * invSucc 1
  | 22 => t845 * invSucc 1
  | 23 => t87 * invSucc 1
  | 24 => t885 * invSucc 1
  | 25 => t92 * invSucc 1
  | 26 => t94 * invSucc 1
  | 27 => t955 * invSucc 1
  | 28 => t98 * invSucc 1
  | 29 => t101 * invSucc 1
  | 30 => t1035 * invSucc 1
  | 31 => t10525 * invSucc 1
  | 32 => t107 * invSucc 1
  | 33 => t11075 * invSucc 1
  | 34 => t11175 * invSucc 1
  | 35 => t114 * invSucc 1
  | 36 => t116 * invSucc 1
  | 37 => t1185 * invSucc 1
  | 38 => t121 * invSucc 1
  | 39 => t12275 * invSucc 1
  | 40 => t124 * invSucc 1
  | 41 => t12725 * invSucc 1
  | 42 => t1295 * invSucc 1
  | 43 => t131 * invSucc 1
  | 44 => t13325 * invSucc 1
  | 45 => t1345 * invSucc 1
  | 46 => t138 * invSucc 1
  | 47 => t1395 * invSucc 1
  | 48 => t141 * invSucc 1
  | 49 => t143 * invSucc 1
  | 50 => t14575 * invSucc 1
  | 51 => t147 * invSucc 1
  | 52 => t14975 * invSucc 1
  | 53 => t15075 * invSucc 1
  | 54 => t15275 * invSucc 1
  | 55 => t156 * invSucc 1
  | 56 => t1575 * invSucc 1
  | 57 => t1585 * invSucc 1
  | 58 => t161 * invSucc 1
  | 59 => t163 * invSucc 1
  | 60 => t1655 * invSucc 1
  | 61 => t167 * invSucc 1
  | 62 => t16875 * invSucc 1
  | 63 => t16975 * invSucc 1
  | 64 => t173 * invSucc 1
  | 65 => t1745 * invSucc 1
  | 66 => t176 * invSucc 1
  | 67 => t178 * invSucc 1
  | 68 => t1795 * invSucc 1
  | 69 => t182 * invSucc 1
  | 70 => t1845 * invSucc 1
  | 71 => t1855 * invSucc 1
  | 72 => t187 * invSucc 1
  | 73 => t18925 * invSucc 1
  | 74 => t19175 * invSucc 1
  | 75 => t19275 * invSucc 1
  | 76 => t195 * invSucc 1
  | 77 => t1965 * invSucc 1
  | 78 => t19775 * invSucc 1
  | 79 => -(t15 * invSucc 1)
  | 80 => -(t22 * invSucc 1)
  | 81 => -(t26 * invSucc 1)
  | 82 => -(t31 * invSucc 1)
  | 83 => -(t33 * invSucc 1)
  | 84 => -(t38 * invSucc 1)
  | 85 => -(t41 * invSucc 1)
  | 86 => -(t44 * invSucc 1)
  | 87 => -(t485 * invSucc 1)
  | 88 => -(t50 * invSucc 1)
  | 89 => -(t535 * invSucc 1)
  | 90 => -(t57 * invSucc 1)
  | 91 => -(t60 * invSucc 1)
  | 92 => -(t615 * invSucc 1)
  | 93 => -(t66 * invSucc 1)
  | 94 => -(t68 * invSucc 1)
  | 95 => -(t705 * invSucc 1)
  | 96 => -(t73 * invSucc 1)
  | 97 => -(t765 * invSucc 1)
  | 98 => -(t78 * invSucc 1)
  | 99 => -(t80 * invSucc 1)
  | 100 => -(t84 * invSucc 1)
  | 101 => -(t855 * invSucc 1)
  | 102 => -(t88 * invSucc 1)
  | 103 => -(t895 * invSucc 1)
  | 104 => -(t935 * invSucc 1)
  | 105 => -(t95 * invSucc 1)
  | 106 => -(t965 * invSucc 1)
  | 107 => -(t995 * invSucc 1)
  | 108 => -(t1015 * invSucc 1)
  | 109 => -(t104 * invSucc 1)
  | 110 => -(t10575 * invSucc 1)
  | 111 => -(t1075 * invSucc 1)
  | 112 => -(t11125 * invSucc 1)
  | 113 => -(t11225 * invSucc 1)
  | 114 => -(t1145 * invSucc 1)
  | 115 => -(t1165 * invSucc 1)
  | 116 => -(t119 * invSucc 1)
  | 117 => -(t1215 * invSucc 1)
  | 118 => -(t12325 * invSucc 1)
  | 119 => -(t1245 * invSucc 1)
  | 120 => -(t12775 * invSucc 1)
  | 121 => -(t130 * invSucc 1)
  | 122 => -(t1315 * invSucc 1)
  | 123 => -(t13375 * invSucc 1)
  | 124 => -(t135 * invSucc 1)
  | 125 => -(t1385 * invSucc 1)
  | 126 => -(t140 * invSucc 1)
  | 127 => -(t1415 * invSucc 1)
  | 128 => -(t1435 * invSucc 1)
  | 129 => -(t14625 * invSucc 1)
  | 130 => -(t1475 * invSucc 1)
  | 131 => -(t15025 * invSucc 1)
  | 132 => -(t15125 * invSucc 1)
  | 133 => -(t15325 * invSucc 1)
  | 134 => -(t1565 * invSucc 1)
  | 135 => -(t158 * invSucc 1)
  | 136 => -(t159 * invSucc 1)
  | 137 => -(t1615 * invSucc 1)
  | 138 => -(t1635 * invSucc 1)
  | 139 => -(t166 * invSucc 1)
  | 140 => -(t1675 * invSucc 1)
  | 141 => -(t16925 * invSucc 1)
  | 142 => -(t17025 * invSucc 1)
  | 143 => -(t1735 * invSucc 1)
  | 144 => -(t175 * invSucc 1)
  | 145 => -(t1765 * invSucc 1)
  | 146 => -(t1785 * invSucc 1)
  | 147 => -(t180 * invSucc 1)
  | 148 => -(t1825 * invSucc 1)
  | 149 => -(t185 * invSucc 1)
  | 150 => -(t186 * invSucc 1)
  | 151 => -(t1875 * invSucc 1)
  | 152 => -(t18975 * invSucc 1)
  | 153 => -(t19225 * invSucc 1)
  | 154 => -(t1935 * invSucc 1)
  | 155 => -(t19575 * invSucc 1)
  | 156 => -(t19725 * invSucc 1)
  | 157 => -(t19825 * invSucc 1)
  | _ => 0

def ivHi200 : Nat → Q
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
  | 10 => t535 * invSucc 1
  | 11 => t57 * invSucc 1
  | 12 => t60 * invSucc 1
  | 13 => t615 * invSucc 1
  | 14 => t66 * invSucc 1
  | 15 => t68 * invSucc 1
  | 16 => t705 * invSucc 1
  | 17 => t73 * invSucc 1
  | 18 => t765 * invSucc 1
  | 19 => t78 * invSucc 1
  | 20 => t80 * invSucc 1
  | 21 => t84 * invSucc 1
  | 22 => t855 * invSucc 1
  | 23 => t88 * invSucc 1
  | 24 => t895 * invSucc 1
  | 25 => t935 * invSucc 1
  | 26 => t95 * invSucc 1
  | 27 => t965 * invSucc 1
  | 28 => t995 * invSucc 1
  | 29 => t1015 * invSucc 1
  | 30 => t104 * invSucc 1
  | 31 => t10575 * invSucc 1
  | 32 => t1075 * invSucc 1
  | 33 => t11125 * invSucc 1
  | 34 => t11225 * invSucc 1
  | 35 => t1145 * invSucc 1
  | 36 => t1165 * invSucc 1
  | 37 => t119 * invSucc 1
  | 38 => t1215 * invSucc 1
  | 39 => t12325 * invSucc 1
  | 40 => t1245 * invSucc 1
  | 41 => t12775 * invSucc 1
  | 42 => t130 * invSucc 1
  | 43 => t1315 * invSucc 1
  | 44 => t13375 * invSucc 1
  | 45 => t135 * invSucc 1
  | 46 => t1385 * invSucc 1
  | 47 => t140 * invSucc 1
  | 48 => t1415 * invSucc 1
  | 49 => t1435 * invSucc 1
  | 50 => t14625 * invSucc 1
  | 51 => t1475 * invSucc 1
  | 52 => t15025 * invSucc 1
  | 53 => t15125 * invSucc 1
  | 54 => t15325 * invSucc 1
  | 55 => t1565 * invSucc 1
  | 56 => t158 * invSucc 1
  | 57 => t159 * invSucc 1
  | 58 => t1615 * invSucc 1
  | 59 => t1635 * invSucc 1
  | 60 => t166 * invSucc 1
  | 61 => t1675 * invSucc 1
  | 62 => t16925 * invSucc 1
  | 63 => t17025 * invSucc 1
  | 64 => t1735 * invSucc 1
  | 65 => t175 * invSucc 1
  | 66 => t1765 * invSucc 1
  | 67 => t1785 * invSucc 1
  | 68 => t180 * invSucc 1
  | 69 => t1825 * invSucc 1
  | 70 => t185 * invSucc 1
  | 71 => t186 * invSucc 1
  | 72 => t1875 * invSucc 1
  | 73 => t18975 * invSucc 1
  | 74 => t19225 * invSucc 1
  | 75 => t1935 * invSucc 1
  | 76 => t19575 * invSucc 1
  | 77 => t19725 * invSucc 1
  | 78 => t19825 * invSucc 1
  | 79 => -(t14 * invSucc 1)
  | 80 => -(t21 * invSucc 1)
  | 81 => -(t25 * invSucc 1)
  | 82 => -(t30 * invSucc 1)
  | 83 => -(t32 * invSucc 1)
  | 84 => -(t37 * invSucc 1)
  | 85 => -(t40 * invSucc 1)
  | 86 => -(t43 * invSucc 1)
  | 87 => -(t47 * invSucc 1)
  | 88 => -(t49 * invSucc 1)
  | 89 => -(t52 * invSucc 1)
  | 90 => -(t555 * invSucc 1)
  | 91 => -(t585 * invSucc 1)
  | 92 => -(t605 * invSucc 1)
  | 93 => -(t645 * invSucc 1)
  | 94 => -(t665 * invSucc 1)
  | 95 => -(t69 * invSucc 1)
  | 96 => -(t715 * invSucc 1)
  | 97 => -(t75 * invSucc 1)
  | 98 => -(t77 * invSucc 1)
  | 99 => -(t785 * invSucc 1)
  | 100 => -(t825 * invSucc 1)
  | 101 => -(t845 * invSucc 1)
  | 102 => -(t87 * invSucc 1)
  | 103 => -(t885 * invSucc 1)
  | 104 => -(t92 * invSucc 1)
  | 105 => -(t94 * invSucc 1)
  | 106 => -(t955 * invSucc 1)
  | 107 => -(t98 * invSucc 1)
  | 108 => -(t101 * invSucc 1)
  | 109 => -(t1035 * invSucc 1)
  | 110 => -(t10525 * invSucc 1)
  | 111 => -(t107 * invSucc 1)
  | 112 => -(t11075 * invSucc 1)
  | 113 => -(t11175 * invSucc 1)
  | 114 => -(t114 * invSucc 1)
  | 115 => -(t116 * invSucc 1)
  | 116 => -(t1185 * invSucc 1)
  | 117 => -(t121 * invSucc 1)
  | 118 => -(t12275 * invSucc 1)
  | 119 => -(t124 * invSucc 1)
  | 120 => -(t12725 * invSucc 1)
  | 121 => -(t1295 * invSucc 1)
  | 122 => -(t131 * invSucc 1)
  | 123 => -(t13325 * invSucc 1)
  | 124 => -(t1345 * invSucc 1)
  | 125 => -(t138 * invSucc 1)
  | 126 => -(t1395 * invSucc 1)
  | 127 => -(t141 * invSucc 1)
  | 128 => -(t143 * invSucc 1)
  | 129 => -(t14575 * invSucc 1)
  | 130 => -(t147 * invSucc 1)
  | 131 => -(t14975 * invSucc 1)
  | 132 => -(t15075 * invSucc 1)
  | 133 => -(t15275 * invSucc 1)
  | 134 => -(t156 * invSucc 1)
  | 135 => -(t1575 * invSucc 1)
  | 136 => -(t1585 * invSucc 1)
  | 137 => -(t161 * invSucc 1)
  | 138 => -(t163 * invSucc 1)
  | 139 => -(t1655 * invSucc 1)
  | 140 => -(t167 * invSucc 1)
  | 141 => -(t16875 * invSucc 1)
  | 142 => -(t16975 * invSucc 1)
  | 143 => -(t173 * invSucc 1)
  | 144 => -(t1745 * invSucc 1)
  | 145 => -(t176 * invSucc 1)
  | 146 => -(t178 * invSucc 1)
  | 147 => -(t1795 * invSucc 1)
  | 148 => -(t182 * invSucc 1)
  | 149 => -(t1845 * invSucc 1)
  | 150 => -(t1855 * invSucc 1)
  | 151 => -(t187 * invSucc 1)
  | 152 => -(t18925 * invSucc 1)
  | 153 => -(t19175 * invSucc 1)
  | 154 => -(t19275 * invSucc 1)
  | 155 => -(t195 * invSucc 1)
  | 156 => -(t1965 * invSucc 1)
  | 157 => -(t19775 * invSucc 1)
  | _ => 0

/-- The intervals are pairwise `1/4` apart. -/
theorem key200 : ∀ i, i < 158 → ∀ j, j < 158 → i ≠ j →
    Q.Le (ivHi200 i + invSucc 3) (ivLo200 j) ∨ Q.Le (ivHi200 j + invSucc 3) (ivLo200 i) := by decide +kernel

/-- **The one hundred fifty-eight zeros** (index `< 79`: on the line; `79 ≤ index < 158`: conjugates). -/
def zs200 (L1 : LZ t14 t15) (L2 : LZ t21 t22) (L3 : LZ t25 t26) (L4 : LZ t30 t31) (L5 : LZ t32 t33) (L6 : LZ t37 t38) (L7 : LZ t40 t41) (L8 : LZ t43 t44) (L9 : LZ t47 t485) (L10 : LZ t49 t50) (L11 : LZ t52 t535) (L12 : LZ t555 t57) (L13 : LZ t585 t60) (L14 : LZ t605 t615) (L15 : LZ t645 t66) (L16 : LZ t665 t68) (L17 : LZ t69 t705) (L18 : LZ t715 t73) (L19 : LZ t75 t765) (L20 : LZ t77 t78) (L21 : LZ t785 t80) (L22 : LZ t825 t84) (L23 : LZ t845 t855) (L24 : LZ t87 t88) (L25 : LZ t885 t895) (L26 : LZ t92 t935) (L27 : LZ t94 t95) (L28 : LZ t955 t965) (L29 : LZ t98 t995) (L30 : LZ t101 t1015) (L31 : LZ t1035 t104) (L32 : LZ t10525 t10575) (L33 : LZ t107 t1075) (L34 : LZ t11075 t11125) (L35 : LZ t11175 t11225) (L36 : LZ t114 t1145) (L37 : LZ t116 t1165) (L38 : LZ t1185 t119) (L39 : LZ t121 t1215) (L40 : LZ t12275 t12325) (L41 : LZ t124 t1245) (L42 : LZ t12725 t12775) (L43 : LZ t1295 t130) (L44 : LZ t131 t1315) (L45 : LZ t13325 t13375) (L46 : LZ t1345 t135) (L47 : LZ t138 t1385) (L48 : LZ t1395 t140) (L49 : LZ t141 t1415) (L50 : LZ t143 t1435) (L51 : LZ t14575 t14625) (L52 : LZ t147 t1475) (L53 : LZ t14975 t15025) (L54 : LZ t15075 t15125) (L55 : LZ t15275 t15325) (L56 : LZ t156 t1565) (L57 : LZ t1575 t158) (L58 : LZ t1585 t159) (L59 : LZ t161 t1615) (L60 : LZ t163 t1635) (L61 : LZ t1655 t166) (L62 : LZ t167 t1675) (L63 : LZ t16875 t16925) (L64 : LZ t16975 t17025) (L65 : LZ t173 t1735) (L66 : LZ t1745 t175) (L67 : LZ t176 t1765) (L68 : LZ t178 t1785) (L69 : LZ t1795 t180) (L70 : LZ t182 t1825) (L71 : LZ t1845 t185) (L72 : LZ t1855 t186) (L73 : LZ t187 t1875) (L74 : LZ t18925 t18975) (L75 : LZ t19175 t19225) (L76 : LZ t19275 t1935) (L77 : LZ t195 t19575) (L78 : LZ t1965 t19725) (L79 : LZ t19775 t19825) : Nat → ZPt r200 100
  | 0 => lzPt200 L1 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 1 => lzPt200 L2 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 2 => lzPt200 L3 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 3 => lzPt200 L4 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 4 => lzPt200 L5 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 5 => lzPt200 L6 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 6 => lzPt200 L7 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 7 => lzPt200 L8 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 8 => lzPt200 L9 (by decide) (by decide) ⟨3, 8, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 9 => lzPt200 L10 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 10 => lzPt200 L11 (by decide) (by decide) ⟨3, 8, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 11 => lzPt200 L12 (by decide) (by decide) ⟨3, 8, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 12 => lzPt200 L13 (by decide) (by decide) ⟨3, 8, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 13 => lzPt200 L14 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 14 => lzPt200 L15 (by decide) (by decide) ⟨3, 8, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 15 => lzPt200 L16 (by decide) (by decide) ⟨3, 8, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 16 => lzPt200 L17 (by decide) (by decide) ⟨3, 8, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 17 => lzPt200 L18 (by decide) (by decide) ⟨3, 8, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 18 => lzPt200 L19 (by decide) (by decide) ⟨3, 8, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 19 => lzPt200 L20 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 20 => lzPt200 L21 (by decide) (by decide) ⟨3, 8, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 21 => lzPt200 L22 (by decide) (by decide) ⟨3, 8, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 22 => lzPt200 L23 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 23 => lzPt200 L24 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 24 => lzPt200 L25 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 25 => lzPt200 L26 (by decide) (by decide) ⟨3, 8, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 26 => lzPt200 L27 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 27 => lzPt200 L28 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 28 => lzPt200 L29 (by decide) (by decide) ⟨3, 8, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 29 => lzPt200 L30 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 30 => lzPt200 L31 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 31 => lzPt200 L32 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 32 => lzPt200 L33 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 33 => lzPt200 L34 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 34 => lzPt200 L35 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 35 => lzPt200 L36 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 36 => lzPt200 L37 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 37 => lzPt200 L38 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 38 => lzPt200 L39 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 39 => lzPt200 L40 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 40 => lzPt200 L41 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 41 => lzPt200 L42 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 42 => lzPt200 L43 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 43 => lzPt200 L44 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 44 => lzPt200 L45 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 45 => lzPt200 L46 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 46 => lzPt200 L47 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 47 => lzPt200 L48 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 48 => lzPt200 L49 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 49 => lzPt200 L50 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 50 => lzPt200 L51 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 51 => lzPt200 L52 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 52 => lzPt200 L53 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 53 => lzPt200 L54 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 54 => lzPt200 L55 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 55 => lzPt200 L56 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 56 => lzPt200 L57 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 57 => lzPt200 L58 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 58 => lzPt200 L59 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 59 => lzPt200 L60 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 60 => lzPt200 L61 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 61 => lzPt200 L62 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 62 => lzPt200 L63 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 63 => lzPt200 L64 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 64 => lzPt200 L65 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 65 => lzPt200 L66 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 66 => lzPt200 L67 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 67 => lzPt200 L68 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 68 => lzPt200 L69 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 69 => lzPt200 L70 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 70 => lzPt200 L71 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 71 => lzPt200 L72 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 72 => lzPt200 L73 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 73 => lzPt200 L74 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 74 => lzPt200 L75 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 75 => lzPt200 L76 (by decide) (by decide) ⟨3, 16, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 76 => lzPt200 L77 (by decide) (by decide) ⟨3, 16, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 77 => lzPt200 L78 (by decide) (by decide) ⟨3, 16, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 78 => lzPt200 L79 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 79 => lzPtC200 L1 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 80 => lzPtC200 L2 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 81 => lzPtC200 L3 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 82 => lzPtC200 L4 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 83 => lzPtC200 L5 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 84 => lzPtC200 L6 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 85 => lzPtC200 L7 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 86 => lzPtC200 L8 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 87 => lzPtC200 L9 (by decide) (by decide) ⟨3, 8, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 88 => lzPtC200 L10 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 89 => lzPtC200 L11 (by decide) (by decide) ⟨3, 8, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 90 => lzPtC200 L12 (by decide) (by decide) ⟨3, 8, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 91 => lzPtC200 L13 (by decide) (by decide) ⟨3, 8, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 92 => lzPtC200 L14 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 93 => lzPtC200 L15 (by decide) (by decide) ⟨3, 8, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 94 => lzPtC200 L16 (by decide) (by decide) ⟨3, 8, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 95 => lzPtC200 L17 (by decide) (by decide) ⟨3, 8, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 96 => lzPtC200 L18 (by decide) (by decide) ⟨3, 8, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 97 => lzPtC200 L19 (by decide) (by decide) ⟨3, 8, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 98 => lzPtC200 L20 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 99 => lzPtC200 L21 (by decide) (by decide) ⟨3, 8, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 100 => lzPtC200 L22 (by decide) (by decide) ⟨3, 8, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 101 => lzPtC200 L23 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 102 => lzPtC200 L24 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 103 => lzPtC200 L25 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 104 => lzPtC200 L26 (by decide) (by decide) ⟨3, 8, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 105 => lzPtC200 L27 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 106 => lzPtC200 L28 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 107 => lzPtC200 L29 (by decide) (by decide) ⟨3, 8, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 108 => lzPtC200 L30 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 109 => lzPtC200 L31 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 110 => lzPtC200 L32 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 111 => lzPtC200 L33 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 112 => lzPtC200 L34 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 113 => lzPtC200 L35 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 114 => lzPtC200 L36 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 115 => lzPtC200 L37 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 116 => lzPtC200 L38 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 117 => lzPtC200 L39 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 118 => lzPtC200 L40 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 119 => lzPtC200 L41 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 120 => lzPtC200 L42 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 121 => lzPtC200 L43 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 122 => lzPtC200 L44 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 123 => lzPtC200 L45 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 124 => lzPtC200 L46 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 125 => lzPtC200 L47 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 126 => lzPtC200 L48 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 127 => lzPtC200 L49 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 128 => lzPtC200 L50 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 129 => lzPtC200 L51 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 130 => lzPtC200 L52 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 131 => lzPtC200 L53 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 132 => lzPtC200 L54 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 133 => lzPtC200 L55 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 134 => lzPtC200 L56 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 135 => lzPtC200 L57 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 136 => lzPtC200 L58 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 137 => lzPtC200 L59 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 138 => lzPtC200 L60 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 139 => lzPtC200 L61 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 140 => lzPtC200 L62 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 141 => lzPtC200 L63 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 142 => lzPtC200 L64 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 143 => lzPtC200 L65 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 144 => lzPtC200 L66 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 145 => lzPtC200 L67 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 146 => lzPtC200 L68 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 147 => lzPtC200 L69 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 148 => lzPtC200 L70 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 149 => lzPtC200 L71 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 150 => lzPtC200 L72 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 151 => lzPtC200 L73 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 152 => lzPtC200 L74 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 153 => lzPtC200 L75 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 154 => lzPtC200 L76 (by decide) (by decide) ⟨3, 16, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 155 => lzPtC200 L77 (by decide) (by decide) ⟨3, 16, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 156 => lzPtC200 L78 (by decide) (by decide) ⟨3, 16, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 157 => lzPtC200 L79 (by decide) (by decide) (invSucc 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  | _ => lzPt200 L1 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem h0s200 (L1 : LZ t14 t15) (L2 : LZ t21 t22) (L3 : LZ t25 t26) (L4 : LZ t30 t31) (L5 : LZ t32 t33) (L6 : LZ t37 t38) (L7 : LZ t40 t41) (L8 : LZ t43 t44) (L9 : LZ t47 t485) (L10 : LZ t49 t50) (L11 : LZ t52 t535) (L12 : LZ t555 t57) (L13 : LZ t585 t60) (L14 : LZ t605 t615) (L15 : LZ t645 t66) (L16 : LZ t665 t68) (L17 : LZ t69 t705) (L18 : LZ t715 t73) (L19 : LZ t75 t765) (L20 : LZ t77 t78) (L21 : LZ t785 t80) (L22 : LZ t825 t84) (L23 : LZ t845 t855) (L24 : LZ t87 t88) (L25 : LZ t885 t895) (L26 : LZ t92 t935) (L27 : LZ t94 t95) (L28 : LZ t955 t965) (L29 : LZ t98 t995) (L30 : LZ t101 t1015) (L31 : LZ t1035 t104) (L32 : LZ t10525 t10575) (L33 : LZ t107 t1075) (L34 : LZ t11075 t11125) (L35 : LZ t11175 t11225) (L36 : LZ t114 t1145) (L37 : LZ t116 t1165) (L38 : LZ t1185 t119) (L39 : LZ t121 t1215) (L40 : LZ t12275 t12325) (L41 : LZ t124 t1245) (L42 : LZ t12725 t12775) (L43 : LZ t1295 t130) (L44 : LZ t131 t1315) (L45 : LZ t13325 t13375) (L46 : LZ t1345 t135) (L47 : LZ t138 t1385) (L48 : LZ t1395 t140) (L49 : LZ t141 t1415) (L50 : LZ t143 t1435) (L51 : LZ t14575 t14625) (L52 : LZ t147 t1475) (L53 : LZ t14975 t15025) (L54 : LZ t15075 t15125) (L55 : LZ t15275 t15325) (L56 : LZ t156 t1565) (L57 : LZ t1575 t158) (L58 : LZ t1585 t159) (L59 : LZ t161 t1615) (L60 : LZ t163 t1635) (L61 : LZ t1655 t166) (L62 : LZ t167 t1675) (L63 : LZ t16875 t16925) (L64 : LZ t16975 t17025) (L65 : LZ t173 t1735) (L66 : LZ t1745 t175) (L67 : LZ t176 t1765) (L68 : LZ t178 t1785) (L69 : LZ t1795 t180) (L70 : LZ t182 t1825) (L71 : LZ t1845 t185) (L72 : LZ t1855 t186) (L73 : LZ t187 t1875) (L74 : LZ t18925 t18975) (L75 : LZ t19175 t19225) (L76 : LZ t19275 t1935) (L77 : LZ t195 t19575) (L78 : LZ t1965 t19725) (L79 : LZ t19775 t19825) : ∀ i, i < 158 → Eqv (Xi (zs200 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15 L16 L17 L18 L19 L20 L21 L22 L23 L24 L25 L26 L27 L28 L29 L30 L31 L32 L33 L34 L35 L36 L37 L38 L39 L40 L41 L42 L43 L44 L45 L46 L47 L48 L49 L50 L51 L52 L53 L54 L55 L56 L57 L58 L59 L60 L61 L62 L63 L64 L65 L66 L67 L68 L69 L70 L71 L72 L73 L74 L75 L76 L77 L78 L79 i).z) (ofR (R.ofQ 0))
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
  | 10, _ => xi_zero_lz L11
  | 11, _ => xi_zero_lz L12
  | 12, _ => xi_zero_lz L13
  | 13, _ => xi_zero_lz L14
  | 14, _ => xi_zero_lz L15
  | 15, _ => xi_zero_lz L16
  | 16, _ => xi_zero_lz L17
  | 17, _ => xi_zero_lz L18
  | 18, _ => xi_zero_lz L19
  | 19, _ => xi_zero_lz L20
  | 20, _ => xi_zero_lz L21
  | 21, _ => xi_zero_lz L22
  | 22, _ => xi_zero_lz L23
  | 23, _ => xi_zero_lz L24
  | 24, _ => xi_zero_lz L25
  | 25, _ => xi_zero_lz L26
  | 26, _ => xi_zero_lz L27
  | 27, _ => xi_zero_lz L28
  | 28, _ => xi_zero_lz L29
  | 29, _ => xi_zero_lz L30
  | 30, _ => xi_zero_lz L31
  | 31, _ => xi_zero_lz L32
  | 32, _ => xi_zero_lz L33
  | 33, _ => xi_zero_lz L34
  | 34, _ => xi_zero_lz L35
  | 35, _ => xi_zero_lz L36
  | 36, _ => xi_zero_lz L37
  | 37, _ => xi_zero_lz L38
  | 38, _ => xi_zero_lz L39
  | 39, _ => xi_zero_lz L40
  | 40, _ => xi_zero_lz L41
  | 41, _ => xi_zero_lz L42
  | 42, _ => xi_zero_lz L43
  | 43, _ => xi_zero_lz L44
  | 44, _ => xi_zero_lz L45
  | 45, _ => xi_zero_lz L46
  | 46, _ => xi_zero_lz L47
  | 47, _ => xi_zero_lz L48
  | 48, _ => xi_zero_lz L49
  | 49, _ => xi_zero_lz L50
  | 50, _ => xi_zero_lz L51
  | 51, _ => xi_zero_lz L52
  | 52, _ => xi_zero_lz L53
  | 53, _ => xi_zero_lz L54
  | 54, _ => xi_zero_lz L55
  | 55, _ => xi_zero_lz L56
  | 56, _ => xi_zero_lz L57
  | 57, _ => xi_zero_lz L58
  | 58, _ => xi_zero_lz L59
  | 59, _ => xi_zero_lz L60
  | 60, _ => xi_zero_lz L61
  | 61, _ => xi_zero_lz L62
  | 62, _ => xi_zero_lz L63
  | 63, _ => xi_zero_lz L64
  | 64, _ => xi_zero_lz L65
  | 65, _ => xi_zero_lz L66
  | 66, _ => xi_zero_lz L67
  | 67, _ => xi_zero_lz L68
  | 68, _ => xi_zero_lz L69
  | 69, _ => xi_zero_lz L70
  | 70, _ => xi_zero_lz L71
  | 71, _ => xi_zero_lz L72
  | 72, _ => xi_zero_lz L73
  | 73, _ => xi_zero_lz L74
  | 74, _ => xi_zero_lz L75
  | 75, _ => xi_zero_lz L76
  | 76, _ => xi_zero_lz L77
  | 77, _ => xi_zero_lz L78
  | 78, _ => xi_zero_lz L79
  | 79, _ => xi_zero_lzC L1
  | 80, _ => xi_zero_lzC L2
  | 81, _ => xi_zero_lzC L3
  | 82, _ => xi_zero_lzC L4
  | 83, _ => xi_zero_lzC L5
  | 84, _ => xi_zero_lzC L6
  | 85, _ => xi_zero_lzC L7
  | 86, _ => xi_zero_lzC L8
  | 87, _ => xi_zero_lzC L9
  | 88, _ => xi_zero_lzC L10
  | 89, _ => xi_zero_lzC L11
  | 90, _ => xi_zero_lzC L12
  | 91, _ => xi_zero_lzC L13
  | 92, _ => xi_zero_lzC L14
  | 93, _ => xi_zero_lzC L15
  | 94, _ => xi_zero_lzC L16
  | 95, _ => xi_zero_lzC L17
  | 96, _ => xi_zero_lzC L18
  | 97, _ => xi_zero_lzC L19
  | 98, _ => xi_zero_lzC L20
  | 99, _ => xi_zero_lzC L21
  | 100, _ => xi_zero_lzC L22
  | 101, _ => xi_zero_lzC L23
  | 102, _ => xi_zero_lzC L24
  | 103, _ => xi_zero_lzC L25
  | 104, _ => xi_zero_lzC L26
  | 105, _ => xi_zero_lzC L27
  | 106, _ => xi_zero_lzC L28
  | 107, _ => xi_zero_lzC L29
  | 108, _ => xi_zero_lzC L30
  | 109, _ => xi_zero_lzC L31
  | 110, _ => xi_zero_lzC L32
  | 111, _ => xi_zero_lzC L33
  | 112, _ => xi_zero_lzC L34
  | 113, _ => xi_zero_lzC L35
  | 114, _ => xi_zero_lzC L36
  | 115, _ => xi_zero_lzC L37
  | 116, _ => xi_zero_lzC L38
  | 117, _ => xi_zero_lzC L39
  | 118, _ => xi_zero_lzC L40
  | 119, _ => xi_zero_lzC L41
  | 120, _ => xi_zero_lzC L42
  | 121, _ => xi_zero_lzC L43
  | 122, _ => xi_zero_lzC L44
  | 123, _ => xi_zero_lzC L45
  | 124, _ => xi_zero_lzC L46
  | 125, _ => xi_zero_lzC L47
  | 126, _ => xi_zero_lzC L48
  | 127, _ => xi_zero_lzC L49
  | 128, _ => xi_zero_lzC L50
  | 129, _ => xi_zero_lzC L51
  | 130, _ => xi_zero_lzC L52
  | 131, _ => xi_zero_lzC L53
  | 132, _ => xi_zero_lzC L54
  | 133, _ => xi_zero_lzC L55
  | 134, _ => xi_zero_lzC L56
  | 135, _ => xi_zero_lzC L57
  | 136, _ => xi_zero_lzC L58
  | 137, _ => xi_zero_lzC L59
  | 138, _ => xi_zero_lzC L60
  | 139, _ => xi_zero_lzC L61
  | 140, _ => xi_zero_lzC L62
  | 141, _ => xi_zero_lzC L63
  | 142, _ => xi_zero_lzC L64
  | 143, _ => xi_zero_lzC L65
  | 144, _ => xi_zero_lzC L66
  | 145, _ => xi_zero_lzC L67
  | 146, _ => xi_zero_lzC L68
  | 147, _ => xi_zero_lzC L69
  | 148, _ => xi_zero_lzC L70
  | 149, _ => xi_zero_lzC L71
  | 150, _ => xi_zero_lzC L72
  | 151, _ => xi_zero_lzC L73
  | 152, _ => xi_zero_lzC L74
  | 153, _ => xi_zero_lzC L75
  | 154, _ => xi_zero_lzC L76
  | 155, _ => xi_zero_lzC L77
  | 156, _ => xi_zero_lzC L78
  | 157, _ => xi_zero_lzC L79
  | n + 158, h => absurd h (by omega)

theorem im200 (L1 : LZ t14 t15) (L2 : LZ t21 t22) (L3 : LZ t25 t26) (L4 : LZ t30 t31) (L5 : LZ t32 t33) (L6 : LZ t37 t38) (L7 : LZ t40 t41) (L8 : LZ t43 t44) (L9 : LZ t47 t485) (L10 : LZ t49 t50) (L11 : LZ t52 t535) (L12 : LZ t555 t57) (L13 : LZ t585 t60) (L14 : LZ t605 t615) (L15 : LZ t645 t66) (L16 : LZ t665 t68) (L17 : LZ t69 t705) (L18 : LZ t715 t73) (L19 : LZ t75 t765) (L20 : LZ t77 t78) (L21 : LZ t785 t80) (L22 : LZ t825 t84) (L23 : LZ t845 t855) (L24 : LZ t87 t88) (L25 : LZ t885 t895) (L26 : LZ t92 t935) (L27 : LZ t94 t95) (L28 : LZ t955 t965) (L29 : LZ t98 t995) (L30 : LZ t101 t1015) (L31 : LZ t1035 t104) (L32 : LZ t10525 t10575) (L33 : LZ t107 t1075) (L34 : LZ t11075 t11125) (L35 : LZ t11175 t11225) (L36 : LZ t114 t1145) (L37 : LZ t116 t1165) (L38 : LZ t1185 t119) (L39 : LZ t121 t1215) (L40 : LZ t12275 t12325) (L41 : LZ t124 t1245) (L42 : LZ t12725 t12775) (L43 : LZ t1295 t130) (L44 : LZ t131 t1315) (L45 : LZ t13325 t13375) (L46 : LZ t1345 t135) (L47 : LZ t138 t1385) (L48 : LZ t1395 t140) (L49 : LZ t141 t1415) (L50 : LZ t143 t1435) (L51 : LZ t14575 t14625) (L52 : LZ t147 t1475) (L53 : LZ t14975 t15025) (L54 : LZ t15075 t15125) (L55 : LZ t15275 t15325) (L56 : LZ t156 t1565) (L57 : LZ t1575 t158) (L58 : LZ t1585 t159) (L59 : LZ t161 t1615) (L60 : LZ t163 t1635) (L61 : LZ t1655 t166) (L62 : LZ t167 t1675) (L63 : LZ t16875 t16925) (L64 : LZ t16975 t17025) (L65 : LZ t173 t1735) (L66 : LZ t1745 t175) (L67 : LZ t176 t1765) (L68 : LZ t178 t1785) (L69 : LZ t1795 t180) (L70 : LZ t182 t1825) (L71 : LZ t1845 t185) (L72 : LZ t1855 t186) (L73 : LZ t187 t1875) (L74 : LZ t18925 t18975) (L75 : LZ t19175 t19225) (L76 : LZ t19275 t1935) (L77 : LZ t195 t19575) (L78 : LZ t1965 t19725) (L79 : LZ t19775 t19825) : ∀ i, i < 158 → R.Le (R.ofQ (ivLo200 i)) (zs200 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15 L16 L17 L18 L19 L20 L21 L22 L23 L24 L25 L26 L27 L28 L29 L30 L31 L32 L33 L34 L35 L36 L37 L38 L39 L40 L41 L42 L43 L44 L45 L46 L47 L48 L49 L50 L51 L52 L53 L54 L55 L56 L57 L58 L59 L60 L61 L62 L63 L64 L65 L66 L67 L68 L69 L70 L71 L72 L73 L74 L75 L76 L77 L78 L79 i).z.im ∧ R.Le (zs200 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15 L16 L17 L18 L19 L20 L21 L22 L23 L24 L25 L26 L27 L28 L29 L30 L31 L32 L33 L34 L35 L36 L37 L38 L39 L40 L41 L42 L43 L44 L45 L46 L47 L48 L49 L50 L51 L52 L53 L54 L55 L56 L57 L58 L59 L60 L61 L62 L63 L64 L65 L66 L67 L68 L69 L70 L71 L72 L73 L74 L75 L76 L77 L78 L79 i).z.im (R.ofQ (ivHi200 i))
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
  | 10, _ => ⟨lz_im_lo L11, lz_im_hi L11⟩
  | 11, _ => ⟨lz_im_lo L12, lz_im_hi L12⟩
  | 12, _ => ⟨lz_im_lo L13, lz_im_hi L13⟩
  | 13, _ => ⟨lz_im_lo L14, lz_im_hi L14⟩
  | 14, _ => ⟨lz_im_lo L15, lz_im_hi L15⟩
  | 15, _ => ⟨lz_im_lo L16, lz_im_hi L16⟩
  | 16, _ => ⟨lz_im_lo L17, lz_im_hi L17⟩
  | 17, _ => ⟨lz_im_lo L18, lz_im_hi L18⟩
  | 18, _ => ⟨lz_im_lo L19, lz_im_hi L19⟩
  | 19, _ => ⟨lz_im_lo L20, lz_im_hi L20⟩
  | 20, _ => ⟨lz_im_lo L21, lz_im_hi L21⟩
  | 21, _ => ⟨lz_im_lo L22, lz_im_hi L22⟩
  | 22, _ => ⟨lz_im_lo L23, lz_im_hi L23⟩
  | 23, _ => ⟨lz_im_lo L24, lz_im_hi L24⟩
  | 24, _ => ⟨lz_im_lo L25, lz_im_hi L25⟩
  | 25, _ => ⟨lz_im_lo L26, lz_im_hi L26⟩
  | 26, _ => ⟨lz_im_lo L27, lz_im_hi L27⟩
  | 27, _ => ⟨lz_im_lo L28, lz_im_hi L28⟩
  | 28, _ => ⟨lz_im_lo L29, lz_im_hi L29⟩
  | 29, _ => ⟨lz_im_lo L30, lz_im_hi L30⟩
  | 30, _ => ⟨lz_im_lo L31, lz_im_hi L31⟩
  | 31, _ => ⟨lz_im_lo L32, lz_im_hi L32⟩
  | 32, _ => ⟨lz_im_lo L33, lz_im_hi L33⟩
  | 33, _ => ⟨lz_im_lo L34, lz_im_hi L34⟩
  | 34, _ => ⟨lz_im_lo L35, lz_im_hi L35⟩
  | 35, _ => ⟨lz_im_lo L36, lz_im_hi L36⟩
  | 36, _ => ⟨lz_im_lo L37, lz_im_hi L37⟩
  | 37, _ => ⟨lz_im_lo L38, lz_im_hi L38⟩
  | 38, _ => ⟨lz_im_lo L39, lz_im_hi L39⟩
  | 39, _ => ⟨lz_im_lo L40, lz_im_hi L40⟩
  | 40, _ => ⟨lz_im_lo L41, lz_im_hi L41⟩
  | 41, _ => ⟨lz_im_lo L42, lz_im_hi L42⟩
  | 42, _ => ⟨lz_im_lo L43, lz_im_hi L43⟩
  | 43, _ => ⟨lz_im_lo L44, lz_im_hi L44⟩
  | 44, _ => ⟨lz_im_lo L45, lz_im_hi L45⟩
  | 45, _ => ⟨lz_im_lo L46, lz_im_hi L46⟩
  | 46, _ => ⟨lz_im_lo L47, lz_im_hi L47⟩
  | 47, _ => ⟨lz_im_lo L48, lz_im_hi L48⟩
  | 48, _ => ⟨lz_im_lo L49, lz_im_hi L49⟩
  | 49, _ => ⟨lz_im_lo L50, lz_im_hi L50⟩
  | 50, _ => ⟨lz_im_lo L51, lz_im_hi L51⟩
  | 51, _ => ⟨lz_im_lo L52, lz_im_hi L52⟩
  | 52, _ => ⟨lz_im_lo L53, lz_im_hi L53⟩
  | 53, _ => ⟨lz_im_lo L54, lz_im_hi L54⟩
  | 54, _ => ⟨lz_im_lo L55, lz_im_hi L55⟩
  | 55, _ => ⟨lz_im_lo L56, lz_im_hi L56⟩
  | 56, _ => ⟨lz_im_lo L57, lz_im_hi L57⟩
  | 57, _ => ⟨lz_im_lo L58, lz_im_hi L58⟩
  | 58, _ => ⟨lz_im_lo L59, lz_im_hi L59⟩
  | 59, _ => ⟨lz_im_lo L60, lz_im_hi L60⟩
  | 60, _ => ⟨lz_im_lo L61, lz_im_hi L61⟩
  | 61, _ => ⟨lz_im_lo L62, lz_im_hi L62⟩
  | 62, _ => ⟨lz_im_lo L63, lz_im_hi L63⟩
  | 63, _ => ⟨lz_im_lo L64, lz_im_hi L64⟩
  | 64, _ => ⟨lz_im_lo L65, lz_im_hi L65⟩
  | 65, _ => ⟨lz_im_lo L66, lz_im_hi L66⟩
  | 66, _ => ⟨lz_im_lo L67, lz_im_hi L67⟩
  | 67, _ => ⟨lz_im_lo L68, lz_im_hi L68⟩
  | 68, _ => ⟨lz_im_lo L69, lz_im_hi L69⟩
  | 69, _ => ⟨lz_im_lo L70, lz_im_hi L70⟩
  | 70, _ => ⟨lz_im_lo L71, lz_im_hi L71⟩
  | 71, _ => ⟨lz_im_lo L72, lz_im_hi L72⟩
  | 72, _ => ⟨lz_im_lo L73, lz_im_hi L73⟩
  | 73, _ => ⟨lz_im_lo L74, lz_im_hi L74⟩
  | 74, _ => ⟨lz_im_lo L75, lz_im_hi L75⟩
  | 75, _ => ⟨lz_im_lo L76, lz_im_hi L76⟩
  | 76, _ => ⟨lz_im_lo L77, lz_im_hi L77⟩
  | 77, _ => ⟨lz_im_lo L78, lz_im_hi L78⟩
  | 78, _ => ⟨lz_im_lo L79, lz_im_hi L79⟩
  | 79, _ => ⟨lzC_im_lo L1, lzC_im_hi L1⟩
  | 80, _ => ⟨lzC_im_lo L2, lzC_im_hi L2⟩
  | 81, _ => ⟨lzC_im_lo L3, lzC_im_hi L3⟩
  | 82, _ => ⟨lzC_im_lo L4, lzC_im_hi L4⟩
  | 83, _ => ⟨lzC_im_lo L5, lzC_im_hi L5⟩
  | 84, _ => ⟨lzC_im_lo L6, lzC_im_hi L6⟩
  | 85, _ => ⟨lzC_im_lo L7, lzC_im_hi L7⟩
  | 86, _ => ⟨lzC_im_lo L8, lzC_im_hi L8⟩
  | 87, _ => ⟨lzC_im_lo L9, lzC_im_hi L9⟩
  | 88, _ => ⟨lzC_im_lo L10, lzC_im_hi L10⟩
  | 89, _ => ⟨lzC_im_lo L11, lzC_im_hi L11⟩
  | 90, _ => ⟨lzC_im_lo L12, lzC_im_hi L12⟩
  | 91, _ => ⟨lzC_im_lo L13, lzC_im_hi L13⟩
  | 92, _ => ⟨lzC_im_lo L14, lzC_im_hi L14⟩
  | 93, _ => ⟨lzC_im_lo L15, lzC_im_hi L15⟩
  | 94, _ => ⟨lzC_im_lo L16, lzC_im_hi L16⟩
  | 95, _ => ⟨lzC_im_lo L17, lzC_im_hi L17⟩
  | 96, _ => ⟨lzC_im_lo L18, lzC_im_hi L18⟩
  | 97, _ => ⟨lzC_im_lo L19, lzC_im_hi L19⟩
  | 98, _ => ⟨lzC_im_lo L20, lzC_im_hi L20⟩
  | 99, _ => ⟨lzC_im_lo L21, lzC_im_hi L21⟩
  | 100, _ => ⟨lzC_im_lo L22, lzC_im_hi L22⟩
  | 101, _ => ⟨lzC_im_lo L23, lzC_im_hi L23⟩
  | 102, _ => ⟨lzC_im_lo L24, lzC_im_hi L24⟩
  | 103, _ => ⟨lzC_im_lo L25, lzC_im_hi L25⟩
  | 104, _ => ⟨lzC_im_lo L26, lzC_im_hi L26⟩
  | 105, _ => ⟨lzC_im_lo L27, lzC_im_hi L27⟩
  | 106, _ => ⟨lzC_im_lo L28, lzC_im_hi L28⟩
  | 107, _ => ⟨lzC_im_lo L29, lzC_im_hi L29⟩
  | 108, _ => ⟨lzC_im_lo L30, lzC_im_hi L30⟩
  | 109, _ => ⟨lzC_im_lo L31, lzC_im_hi L31⟩
  | 110, _ => ⟨lzC_im_lo L32, lzC_im_hi L32⟩
  | 111, _ => ⟨lzC_im_lo L33, lzC_im_hi L33⟩
  | 112, _ => ⟨lzC_im_lo L34, lzC_im_hi L34⟩
  | 113, _ => ⟨lzC_im_lo L35, lzC_im_hi L35⟩
  | 114, _ => ⟨lzC_im_lo L36, lzC_im_hi L36⟩
  | 115, _ => ⟨lzC_im_lo L37, lzC_im_hi L37⟩
  | 116, _ => ⟨lzC_im_lo L38, lzC_im_hi L38⟩
  | 117, _ => ⟨lzC_im_lo L39, lzC_im_hi L39⟩
  | 118, _ => ⟨lzC_im_lo L40, lzC_im_hi L40⟩
  | 119, _ => ⟨lzC_im_lo L41, lzC_im_hi L41⟩
  | 120, _ => ⟨lzC_im_lo L42, lzC_im_hi L42⟩
  | 121, _ => ⟨lzC_im_lo L43, lzC_im_hi L43⟩
  | 122, _ => ⟨lzC_im_lo L44, lzC_im_hi L44⟩
  | 123, _ => ⟨lzC_im_lo L45, lzC_im_hi L45⟩
  | 124, _ => ⟨lzC_im_lo L46, lzC_im_hi L46⟩
  | 125, _ => ⟨lzC_im_lo L47, lzC_im_hi L47⟩
  | 126, _ => ⟨lzC_im_lo L48, lzC_im_hi L48⟩
  | 127, _ => ⟨lzC_im_lo L49, lzC_im_hi L49⟩
  | 128, _ => ⟨lzC_im_lo L50, lzC_im_hi L50⟩
  | 129, _ => ⟨lzC_im_lo L51, lzC_im_hi L51⟩
  | 130, _ => ⟨lzC_im_lo L52, lzC_im_hi L52⟩
  | 131, _ => ⟨lzC_im_lo L53, lzC_im_hi L53⟩
  | 132, _ => ⟨lzC_im_lo L54, lzC_im_hi L54⟩
  | 133, _ => ⟨lzC_im_lo L55, lzC_im_hi L55⟩
  | 134, _ => ⟨lzC_im_lo L56, lzC_im_hi L56⟩
  | 135, _ => ⟨lzC_im_lo L57, lzC_im_hi L57⟩
  | 136, _ => ⟨lzC_im_lo L58, lzC_im_hi L58⟩
  | 137, _ => ⟨lzC_im_lo L59, lzC_im_hi L59⟩
  | 138, _ => ⟨lzC_im_lo L60, lzC_im_hi L60⟩
  | 139, _ => ⟨lzC_im_lo L61, lzC_im_hi L61⟩
  | 140, _ => ⟨lzC_im_lo L62, lzC_im_hi L62⟩
  | 141, _ => ⟨lzC_im_lo L63, lzC_im_hi L63⟩
  | 142, _ => ⟨lzC_im_lo L64, lzC_im_hi L64⟩
  | 143, _ => ⟨lzC_im_lo L65, lzC_im_hi L65⟩
  | 144, _ => ⟨lzC_im_lo L66, lzC_im_hi L66⟩
  | 145, _ => ⟨lzC_im_lo L67, lzC_im_hi L67⟩
  | 146, _ => ⟨lzC_im_lo L68, lzC_im_hi L68⟩
  | 147, _ => ⟨lzC_im_lo L69, lzC_im_hi L69⟩
  | 148, _ => ⟨lzC_im_lo L70, lzC_im_hi L70⟩
  | 149, _ => ⟨lzC_im_lo L71, lzC_im_hi L71⟩
  | 150, _ => ⟨lzC_im_lo L72, lzC_im_hi L72⟩
  | 151, _ => ⟨lzC_im_lo L73, lzC_im_hi L73⟩
  | 152, _ => ⟨lzC_im_lo L74, lzC_im_hi L74⟩
  | 153, _ => ⟨lzC_im_lo L75, lzC_im_hi L75⟩
  | 154, _ => ⟨lzC_im_lo L76, lzC_im_hi L76⟩
  | 155, _ => ⟨lzC_im_lo L77, lzC_im_hi L77⟩
  | 156, _ => ⟨lzC_im_lo L78, lzC_im_hi L78⟩
  | 157, _ => ⟨lzC_im_lo L79, lzC_im_hi L79⟩
  | n + 158, h => absurd h (by omega)

theorem re200 (L1 : LZ t14 t15) (L2 : LZ t21 t22) (L3 : LZ t25 t26) (L4 : LZ t30 t31) (L5 : LZ t32 t33) (L6 : LZ t37 t38) (L7 : LZ t40 t41) (L8 : LZ t43 t44) (L9 : LZ t47 t485) (L10 : LZ t49 t50) (L11 : LZ t52 t535) (L12 : LZ t555 t57) (L13 : LZ t585 t60) (L14 : LZ t605 t615) (L15 : LZ t645 t66) (L16 : LZ t665 t68) (L17 : LZ t69 t705) (L18 : LZ t715 t73) (L19 : LZ t75 t765) (L20 : LZ t77 t78) (L21 : LZ t785 t80) (L22 : LZ t825 t84) (L23 : LZ t845 t855) (L24 : LZ t87 t88) (L25 : LZ t885 t895) (L26 : LZ t92 t935) (L27 : LZ t94 t95) (L28 : LZ t955 t965) (L29 : LZ t98 t995) (L30 : LZ t101 t1015) (L31 : LZ t1035 t104) (L32 : LZ t10525 t10575) (L33 : LZ t107 t1075) (L34 : LZ t11075 t11125) (L35 : LZ t11175 t11225) (L36 : LZ t114 t1145) (L37 : LZ t116 t1165) (L38 : LZ t1185 t119) (L39 : LZ t121 t1215) (L40 : LZ t12275 t12325) (L41 : LZ t124 t1245) (L42 : LZ t12725 t12775) (L43 : LZ t1295 t130) (L44 : LZ t131 t1315) (L45 : LZ t13325 t13375) (L46 : LZ t1345 t135) (L47 : LZ t138 t1385) (L48 : LZ t1395 t140) (L49 : LZ t141 t1415) (L50 : LZ t143 t1435) (L51 : LZ t14575 t14625) (L52 : LZ t147 t1475) (L53 : LZ t14975 t15025) (L54 : LZ t15075 t15125) (L55 : LZ t15275 t15325) (L56 : LZ t156 t1565) (L57 : LZ t1575 t158) (L58 : LZ t1585 t159) (L59 : LZ t161 t1615) (L60 : LZ t163 t1635) (L61 : LZ t1655 t166) (L62 : LZ t167 t1675) (L63 : LZ t16875 t16925) (L64 : LZ t16975 t17025) (L65 : LZ t173 t1735) (L66 : LZ t1745 t175) (L67 : LZ t176 t1765) (L68 : LZ t178 t1785) (L69 : LZ t1795 t180) (L70 : LZ t182 t1825) (L71 : LZ t1845 t185) (L72 : LZ t1855 t186) (L73 : LZ t187 t1875) (L74 : LZ t18925 t18975) (L75 : LZ t19175 t19225) (L76 : LZ t19275 t1935) (L77 : LZ t195 t19575) (L78 : LZ t1965 t19725) (L79 : LZ t19775 t19825) : ∀ i, i < 158 → (zs200 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15 L16 L17 L18 L19 L20 L21 L22 L23 L24 L25 L26 L27 L28 L29 L30 L31 L32 L33 L34 L35 L36 L37 L38 L39 L40 L41 L42 L43 L44 L45 L46 L47 L48 L49 L50 L51 L52 L53 L54 L55 L56 L57 L58 L59 L60 L61 L62 L63 L64 L65 L66 L67 L68 L69 L70 L71 L72 L73 L74 L75 L76 L77 L78 L79 i).z.re = R.ofQ (invSucc 3)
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
  | 20, _ => rfl
  | 21, _ => rfl
  | 22, _ => rfl
  | 23, _ => rfl
  | 24, _ => rfl
  | 25, _ => rfl
  | 26, _ => rfl
  | 27, _ => rfl
  | 28, _ => rfl
  | 29, _ => rfl
  | 30, _ => rfl
  | 31, _ => rfl
  | 32, _ => rfl
  | 33, _ => rfl
  | 34, _ => rfl
  | 35, _ => rfl
  | 36, _ => rfl
  | 37, _ => rfl
  | 38, _ => rfl
  | 39, _ => rfl
  | 40, _ => rfl
  | 41, _ => rfl
  | 42, _ => rfl
  | 43, _ => rfl
  | 44, _ => rfl
  | 45, _ => rfl
  | 46, _ => rfl
  | 47, _ => rfl
  | 48, _ => rfl
  | 49, _ => rfl
  | 50, _ => rfl
  | 51, _ => rfl
  | 52, _ => rfl
  | 53, _ => rfl
  | 54, _ => rfl
  | 55, _ => rfl
  | 56, _ => rfl
  | 57, _ => rfl
  | 58, _ => rfl
  | 59, _ => rfl
  | 60, _ => rfl
  | 61, _ => rfl
  | 62, _ => rfl
  | 63, _ => rfl
  | 64, _ => rfl
  | 65, _ => rfl
  | 66, _ => rfl
  | 67, _ => rfl
  | 68, _ => rfl
  | 69, _ => rfl
  | 70, _ => rfl
  | 71, _ => rfl
  | 72, _ => rfl
  | 73, _ => rfl
  | 74, _ => rfl
  | 75, _ => rfl
  | 76, _ => rfl
  | 77, _ => rfl
  | 78, _ => rfl
  | 79, _ => rfl
  | 80, _ => rfl
  | 81, _ => rfl
  | 82, _ => rfl
  | 83, _ => rfl
  | 84, _ => rfl
  | 85, _ => rfl
  | 86, _ => rfl
  | 87, _ => rfl
  | 88, _ => rfl
  | 89, _ => rfl
  | 90, _ => rfl
  | 91, _ => rfl
  | 92, _ => rfl
  | 93, _ => rfl
  | 94, _ => rfl
  | 95, _ => rfl
  | 96, _ => rfl
  | 97, _ => rfl
  | 98, _ => rfl
  | 99, _ => rfl
  | 100, _ => rfl
  | 101, _ => rfl
  | 102, _ => rfl
  | 103, _ => rfl
  | 104, _ => rfl
  | 105, _ => rfl
  | 106, _ => rfl
  | 107, _ => rfl
  | 108, _ => rfl
  | 109, _ => rfl
  | 110, _ => rfl
  | 111, _ => rfl
  | 112, _ => rfl
  | 113, _ => rfl
  | 114, _ => rfl
  | 115, _ => rfl
  | 116, _ => rfl
  | 117, _ => rfl
  | 118, _ => rfl
  | 119, _ => rfl
  | 120, _ => rfl
  | 121, _ => rfl
  | 122, _ => rfl
  | 123, _ => rfl
  | 124, _ => rfl
  | 125, _ => rfl
  | 126, _ => rfl
  | 127, _ => rfl
  | 128, _ => rfl
  | 129, _ => rfl
  | 130, _ => rfl
  | 131, _ => rfl
  | 132, _ => rfl
  | 133, _ => rfl
  | 134, _ => rfl
  | 135, _ => rfl
  | 136, _ => rfl
  | 137, _ => rfl
  | 138, _ => rfl
  | 139, _ => rfl
  | 140, _ => rfl
  | 141, _ => rfl
  | 142, _ => rfl
  | 143, _ => rfl
  | 144, _ => rfl
  | 145, _ => rfl
  | 146, _ => rfl
  | 147, _ => rfl
  | 148, _ => rfl
  | 149, _ => rfl
  | 150, _ => rfl
  | 151, _ => rfl
  | 152, _ => rfl
  | 153, _ => rfl
  | 154, _ => rfl
  | 155, _ => rfl
  | 156, _ => rfl
  | 157, _ => rfl
  | n + 158, h => absurd h (by omega)

theorem hap200 (L1 : LZ t14 t15) (L2 : LZ t21 t22) (L3 : LZ t25 t26) (L4 : LZ t30 t31) (L5 : LZ t32 t33) (L6 : LZ t37 t38) (L7 : LZ t40 t41) (L8 : LZ t43 t44) (L9 : LZ t47 t485) (L10 : LZ t49 t50) (L11 : LZ t52 t535) (L12 : LZ t555 t57) (L13 : LZ t585 t60) (L14 : LZ t605 t615) (L15 : LZ t645 t66) (L16 : LZ t665 t68) (L17 : LZ t69 t705) (L18 : LZ t715 t73) (L19 : LZ t75 t765) (L20 : LZ t77 t78) (L21 : LZ t785 t80) (L22 : LZ t825 t84) (L23 : LZ t845 t855) (L24 : LZ t87 t88) (L25 : LZ t885 t895) (L26 : LZ t92 t935) (L27 : LZ t94 t95) (L28 : LZ t955 t965) (L29 : LZ t98 t995) (L30 : LZ t101 t1015) (L31 : LZ t1035 t104) (L32 : LZ t10525 t10575) (L33 : LZ t107 t1075) (L34 : LZ t11075 t11125) (L35 : LZ t11175 t11225) (L36 : LZ t114 t1145) (L37 : LZ t116 t1165) (L38 : LZ t1185 t119) (L39 : LZ t121 t1215) (L40 : LZ t12275 t12325) (L41 : LZ t124 t1245) (L42 : LZ t12725 t12775) (L43 : LZ t1295 t130) (L44 : LZ t131 t1315) (L45 : LZ t13325 t13375) (L46 : LZ t1345 t135) (L47 : LZ t138 t1385) (L48 : LZ t1395 t140) (L49 : LZ t141 t1415) (L50 : LZ t143 t1435) (L51 : LZ t14575 t14625) (L52 : LZ t147 t1475) (L53 : LZ t14975 t15025) (L54 : LZ t15075 t15125) (L55 : LZ t15275 t15325) (L56 : LZ t156 t1565) (L57 : LZ t1575 t158) (L58 : LZ t1585 t159) (L59 : LZ t161 t1615) (L60 : LZ t163 t1635) (L61 : LZ t1655 t166) (L62 : LZ t167 t1675) (L63 : LZ t16875 t16925) (L64 : LZ t16975 t17025) (L65 : LZ t173 t1735) (L66 : LZ t1745 t175) (L67 : LZ t176 t1765) (L68 : LZ t178 t1785) (L69 : LZ t1795 t180) (L70 : LZ t182 t1825) (L71 : LZ t1845 t185) (L72 : LZ t1855 t186) (L73 : LZ t187 t1875) (L74 : LZ t18925 t18975) (L75 : LZ t19175 t19225) (L76 : LZ t19275 t1935) (L77 : LZ t195 t19575) (L78 : LZ t1965 t19725) (L79 : LZ t19775 t19825) : ∀ i j, i < 158 → j < 158 → i ≠ j →
    R.Le (R.ofQ (invSucc 3)) (norm ((zs200 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15 L16 L17 L18 L19 L20 L21 L22 L23 L24 L25 L26 L27 L28 L29 L30 L31 L32 L33 L34 L35 L36 L37 L38 L39 L40 L41 L42 L43 L44 L45 L46 L47 L48 L49 L50 L51 L52 L53 L54 L55 L56 L57 L58 L59 L60 L61 L62 L63 L64 L65 L66 L67 L68 L69 L70 L71 L72 L73 L74 L75 L76 L77 L78 L79 i).z + -(zs200 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15 L16 L17 L18 L19 L20 L21 L22 L23 L24 L25 L26 L27 L28 L29 L30 L31 L32 L33 L34 L35 L36 L37 L38 L39 L40 L41 L42 L43 L44 L45 L46 L47 L48 L49 L50 L51 L52 L53 L54 L55 L56 L57 L58 L59 L60 L61 L62 L63 L64 L65 L66 L67 L68 L69 L70 L71 L72 L73 L74 L75 L76 L77 L78 L79 j).z)) := fun i j hi hj hij => by
  rcases key200 i hi j hj hij with h | h
  · exact apart_of_im_gap (im200 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15 L16 L17 L18 L19 L20 L21 L22 L23 L24 L25 L26 L27 L28 L29 L30 L31 L32 L33 L34 L35 L36 L37 L38 L39 L40 L41 L42 L43 L44 L45 L46 L47 L48 L49 L50 L51 L52 L53 L54 L55 L56 L57 L58 L59 L60 L61 L62 L63 L64 L65 L66 L67 L68 L69 L70 L71 L72 L73 L74 L75 L76 L77 L78 L79 i hi).2 (im200 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15 L16 L17 L18 L19 L20 L21 L22 L23 L24 L25 L26 L27 L28 L29 L30 L31 L32 L33 L34 L35 L36 L37 L38 L39 L40 L41 L42 L43 L44 L45 L46 L47 L48 L49 L50 L51 L52 L53 L54 L55 L56 L57 L58 L59 L60 L61 L62 L63 L64 L65 L66 L67 L68 L69 L70 L71 L72 L73 L74 L75 L76 L77 L78 L79 j hj).1 h
  · exact R.le_of_le_of_eqv (apart_of_im_gap (im200 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15 L16 L17 L18 L19 L20 L21 L22 L23 L24 L25 L26 L27 L28 L29 L30 L31 L32 L33 L34 L35 L36 L37 L38 L39 L40 L41 L42 L43 L44 L45 L46 L47 L48 L49 L50 L51 L52 L53 L54 L55 L56 L57 L58 L59 L60 L61 L62 L63 L64 L65 L66 L67 L68 L69 L70 L71 L72 L73 L74 L75 L76 L77 L78 L79 j hj).2 (im200 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15 L16 L17 L18 L19 L20 L21 L22 L23 L24 L25 L26 L27 L28 L29 L30 L31 L32 L33 L34 L35 L36 L37 L38 L39 L40 L41 L42 L43 L44 L45 L46 L47 L48 L49 L50 L51 L52 L53 L54 L55 L56 L57 L58 L59 L60 L61 L62 L63 L64 L65 L66 L67 L68 L69 L70 L71 L72 L73 L74 L75 L76 L77 L78 L79 i hi).1 h) (norm_sub_comm _ _)

/-! ## The one-hundred-fifty-ninth zero, and the contradiction -/

local notation "c200" => 2048 * (GLA (100 + 100) + 1)

/-- `r₁₀₀` lies in the disc `‖z − 1/4‖ ≤ 403/4`. -/
theorem hin200 : ∀ z, r200.In z → R.Le (norm (z + -ctr (invSucc 3) 0)) (R.ofQ (mq (402 + 1) * invSucc 3)) := fun z hz =>
  R.le_trans (R.add_le_add (abs_le_half_width (c := invSucc 3) (e := mq 3 * invSucc 3)
    (R.le_of_eqv_of_le (R.eqv_symm (R.ofQ_eqv r200_x1)) hz.1.1) (R.le_of_le_of_eqv hz.1.2 (R.ofQ_eqv r200_x2)))
    (abs_le_half_width (c := 0) (e := mq 400 * invSucc 3) (R.le_of_eqv_of_le (R.eqv_symm (R.ofQ_eqv r200_y1)) hz.2.1)
      (R.le_of_le_of_eqv hz.2.2 (R.ofQ_eqv r200_y2))))
    (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (by decide))))

def zs201 (zs : Nat → ZPt r200 100) (p : ZPt r200 100) (i : Nat) : ZPt r200 100 := if i = 158 then p else zs i

theorem zs201_last (zs : Nat → ZPt r200 100) (p : ZPt r200 100) : zs201 zs p 158 = p := by simp [zs201]
theorem zs201_lt (zs : Nat → ZPt r200 100) (p : ZPt r200 100) {i : Nat} (h : i < 158) : zs201 zs p i = zs i := by
  simp [zs201, Nat.ne_of_lt h]

/-- **No zero of `ξ` in `r₁₀₀` is apart from the line**: with the one hundred fifty-eight known zeros it would give winding
  number `≥ 159`, against the exact count `158`. -/
theorem no_extra_zero200 (L1 : LZ t14 t15) (L2 : LZ t21 t22) (L3 : LZ t25 t26) (L4 : LZ t30 t31) (L5 : LZ t32 t33) (L6 : LZ t37 t38) (L7 : LZ t40 t41) (L8 : LZ t43 t44) (L9 : LZ t47 t485) (L10 : LZ t49 t50) (L11 : LZ t52 t535) (L12 : LZ t555 t57) (L13 : LZ t585 t60) (L14 : LZ t605 t615) (L15 : LZ t645 t66) (L16 : LZ t665 t68) (L17 : LZ t69 t705) (L18 : LZ t715 t73) (L19 : LZ t75 t765) (L20 : LZ t77 t78) (L21 : LZ t785 t80) (L22 : LZ t825 t84) (L23 : LZ t845 t855) (L24 : LZ t87 t88) (L25 : LZ t885 t895) (L26 : LZ t92 t935) (L27 : LZ t94 t95) (L28 : LZ t955 t965) (L29 : LZ t98 t995) (L30 : LZ t101 t1015) (L31 : LZ t1035 t104) (L32 : LZ t10525 t10575) (L33 : LZ t107 t1075) (L34 : LZ t11075 t11125) (L35 : LZ t11175 t11225) (L36 : LZ t114 t1145) (L37 : LZ t116 t1165) (L38 : LZ t1185 t119) (L39 : LZ t121 t1215) (L40 : LZ t12275 t12325) (L41 : LZ t124 t1245) (L42 : LZ t12725 t12775) (L43 : LZ t1295 t130) (L44 : LZ t131 t1315) (L45 : LZ t13325 t13375) (L46 : LZ t1345 t135) (L47 : LZ t138 t1385) (L48 : LZ t1395 t140) (L49 : LZ t141 t1415) (L50 : LZ t143 t1435) (L51 : LZ t14575 t14625) (L52 : LZ t147 t1475) (L53 : LZ t14975 t15025) (L54 : LZ t15075 t15125) (L55 : LZ t15275 t15325) (L56 : LZ t156 t1565) (L57 : LZ t1575 t158) (L58 : LZ t1585 t159) (L59 : LZ t161 t1615) (L60 : LZ t163 t1635) (L61 : LZ t1655 t166) (L62 : LZ t167 t1675) (L63 : LZ t16875 t16925) (L64 : LZ t16975 t17025) (L65 : LZ t173 t1735) (L66 : LZ t1745 t175) (L67 : LZ t176 t1765) (L68 : LZ t178 t1785) (L69 : LZ t1795 t180) (L70 : LZ t182 t1825) (L71 : LZ t1845 t185) (L72 : LZ t1855 t186) (L73 : LZ t187 t1875) (L74 : LZ t18925 t18975) (L75 : LZ t19175 t19225) (L76 : LZ t19275 t1935) (L77 : LZ t195 t19575) (L78 : LZ t1965 t19725) (L79 : LZ t19775 t19825) {w : Cx} (hw : r200.In w) (h0 : Eqv (Xi w) (ofR (R.ofQ 0))) {A' : Nat}
    (hre : R.Le (R.ofQ (invSucc A')) (R.abs (w.re + -R.ofQ (invSucc 3)))) : False := by
  have hmar := margin_sides (xiHolo r200_bd) low200 hw h0
  have h0s : ∀ i, i < 159 → Eqv (Xi (zs201 (zs200 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15 L16 L17 L18 L19 L20 L21 L22 L23 L24 L25 L26 L27 L28 L29 L30 L31 L32 L33 L34 L35 L36 L37 L38 L39 L40 L41 L42 L43 L44 L45 L46 L47 L48 L49 L50 L51 L52 L53 L54 L55 L56 L57 L58 L59 L60 L61 L62 L63 L64 L65 L66 L67 L68 L69 L70 L71 L72 L73 L74 L75 L76 L77 L78 L79) (ZPt.ofMargin r200_bd hw hmar) i).z) (ofR (R.ofQ 0)) := by
    intro i hi
    by_cases h : i = 158
    · subst h; rw [zs201_last]; exact h0
    · rw [zs201_lt _ _ (by omega)]; exact h0s200 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15 L16 L17 L18 L19 L20 L21 L22 L23 L24 L25 L26 L27 L28 L29 L30 L31 L32 L33 L34 L35 L36 L37 L38 L39 L40 L41 L42 L43 L44 L45 L46 L47 L48 L49 L50 L51 L52 L53 L54 L55 L56 L57 L58 L59 L60 L61 L62 L63 L64 L65 L66 L67 L68 L69 L70 L71 L72 L73 L74 L75 L76 L77 L78 L79 i (by omega)
  have hre' : ∀ j, j < 158 → R.Le (R.ofQ (invSucc (A' + 3))) (norm (w + -(zs200 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15 L16 L17 L18 L19 L20 L21 L22 L23 L24 L25 L26 L27 L28 L29 L30 L31 L32 L33 L34 L35 L36 L37 L38 L39 L40 L41 L42 L43 L44 L45 L46 L47 L48 L49 L50 L51 L52 L53 L54 L55 L56 L57 L58 L59 L60 L61 L62 L63 L64 L65 L66 L67 L68 L69 L70 L71 L72 L73 L74 L75 L76 L77 L78 L79 j).z)) := fun j hj => by
    have e : (zs200 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15 L16 L17 L18 L19 L20 L21 L22 L23 L24 L25 L26 L27 L28 L29 L30 L31 L32 L33 L34 L35 L36 L37 L38 L39 L40 L41 L42 L43 L44 L45 L46 L47 L48 L49 L50 L51 L52 L53 L54 L55 L56 L57 L58 L59 L60 L61 L62 L63 L64 L65 L66 L67 L68 L69 L70 L71 L72 L73 L74 L75 L76 L77 L78 L79 j).z.re = R.ofQ (invSucc 3) := re200 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15 L16 L17 L18 L19 L20 L21 L22 L23 L24 L25 L26 L27 L28 L29 L30 L31 L32 L33 L34 L35 L36 L37 L38 L39 L40 L41 L42 L43 L44 L45 L46 L47 L48 L49 L50 L51 L52 L53 L54 L55 L56 L57 L58 L59 L60 L61 L62 L63 L64 L65 L66 L67 L68 L69 L70 L71 L72 L73 L74 L75 L76 L77 L78 L79 j hj
    refine R.le_trans (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _))) (R.le_trans hre
      (R.le_trans ?_ (abs_re_le (w + -(zs200 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15 L16 L17 L18 L19 L20 L21 L22 L23 L24 L25 L26 L27 L28 L29 L30 L31 L32 L33 L34 L35 L36 L37 L38 L39 L40 L41 L42 L43 L44 L45 L46 L47 L48 L49 L50 L51 L52 L53 L54 L55 L56 L57 L58 L59 L60 L61 L62 L63 L64 L65 L66 L67 L68 L69 L70 L71 L72 L73 L74 L75 L76 L77 L78 L79 j).z))))
    show R.Le (R.abs (w.re + -R.ofQ (invSucc 3))) (R.abs (w.re + -(zs200 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15 L16 L17 L18 L19 L20 L21 L22 L23 L24 L25 L26 L27 L28 L29 L30 L31 L32 L33 L34 L35 L36 L37 L38 L39 L40 L41 L42 L43 L44 L45 L46 L47 L48 L49 L50 L51 L52 L53 L54 L55 L56 L57 L58 L59 L60 L61 L62 L63 L64 L65 L66 L67 L68 L69 L70 L71 L72 L73 L74 L75 L76 L77 L78 L79 j).z.re))
    rw [e]; exact R.le_refl _
  have hap : ∀ i j, i < 159 → j < 159 → i ≠ j →
      R.Le (R.ofQ (invSucc (A' + 3))) (norm ((zs201 (zs200 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15 L16 L17 L18 L19 L20 L21 L22 L23 L24 L25 L26 L27 L28 L29 L30 L31 L32 L33 L34 L35 L36 L37 L38 L39 L40 L41 L42 L43 L44 L45 L46 L47 L48 L49 L50 L51 L52 L53 L54 L55 L56 L57 L58 L59 L60 L61 L62 L63 L64 L65 L66 L67 L68 L69 L70 L71 L72 L73 L74 L75 L76 L77 L78 L79) (ZPt.ofMargin r200_bd hw hmar) i).z +
        -(zs201 (zs200 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15 L16 L17 L18 L19 L20 L21 L22 L23 L24 L25 L26 L27 L28 L29 L30 L31 L32 L33 L34 L35 L36 L37 L38 L39 L40 L41 L42 L43 L44 L45 L46 L47 L48 L49 L50 L51 L52 L53 L54 L55 L56 L57 L58 L59 L60 L61 L62 L63 L64 L65 L66 L67 L68 L69 L70 L71 L72 L73 L74 L75 L76 L77 L78 L79) (ZPt.ofMargin r200_bd hw hmar) j).z)) := by
    intro i j hi hj hij
    by_cases h1 : i = 158
    · subst h1; rw [zs201_last, zs201_lt _ _ (by omega)]; exact hre' j (by omega)
    · by_cases h2 : j = 158
      · subst h2; rw [zs201_last, zs201_lt _ _ (by omega)]
        exact R.le_of_le_of_eqv (hre' i (by omega)) (norm_sub_comm _ _)
      · rw [zs201_lt _ _ (by omega), zs201_lt _ _ (by omega)]
        exact R.le_trans (R.ofQ_le (invSucc_anti (by omega))) (hap200 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15 L16 L17 L18 L19 L20 L21 L22 L23 L24 L25 L26 L27 L28 L29 L30 L31 L32 L33 L34 L35 L36 L37 L38 L39 L40 L41 L42 L43 L44 L45 L46 L47 L48 L49 L50 L51 L52 L53 L54 L55 L56 L57 L58 L59 L60 L61 L62 L63 L64 L65 L66 L67 L68 L69 L70 L71 L72 L73 L74 L75 L76 L77 L78 L79 i j (by omega) (by omega) hij)
  have hB : HoloR (bigSq (invSucc 3) 0 (4 * pw32 159 402 - 1)) Xi Xid := xiHolo (bigSq_bd (B0 := 1) (by decide) (by decide) _)
  obtain ⟨m, hm, hwind⟩ := wind_ge r200_bd (by decide) hin200 159 (xiHolo r200_bd) hB _ h0s hap low200
  have e : Eqv (c2pi * ofR (R.ofQ (ofInt (m : Int)))) (c2pi * ofR (R.ofQ (ofInt 158))) := eqv_trans (eqv_symm hwind) count_200
  have := int_close (R.le_trans (R.le_of_eqv (norm_zero_eqv (eqv_trans (add_respects e (eqv_refl _)) (sub_self_zero _))))
    (R.ofQ_le (by decide)))
  omega

/-! ## The theorems -/

/-- **The Riemann hypothesis up to height `200`**: every zero `w` of `ξ` in `[-1/2, 1] × [-100, 100]`
  (`s = 2w`: `-1 ≤ Re s ≤ 2`, `|Im s| ≤ 200`) has `Re w = 1/4`, i.e. `Re s = 1/2`. -/
theorem rh_upto_200 {w : Cx} (hw : r200.In w) (h0 : Eqv (Xi w) (ofR (R.ofQ 0))) : R.Eqv w.re (R.ofQ (invSucc 3)) := by
  obtain ⟨⟨γ1, h11, h12, h10⟩, ⟨γ2, h21, h22, h20⟩, ⟨γ3, h31, h32, h30⟩, ⟨γ4, h41, h42, h40⟩, ⟨γ5, h51, h52, h50⟩,
    ⟨γ6, h61, h62, h60⟩, ⟨γ7, h71, h72, h70⟩, ⟨γ8, h81, h82, h80⟩, ⟨γ9, h91, h92, h90⟩, ⟨γ10, h101, h102, h100⟩⟩ := ten_zeros_50
  obtain ⟨⟨γ11, h111, h112, h110⟩, ⟨γ12, h121, h122, h120⟩, ⟨γ13, h131, h132, h130⟩, ⟨γ14, h141, h142, h140⟩, ⟨γ15, h151, h152, h150⟩, ⟨γ16, h161, h162, h160⟩, ⟨γ17, h171, h172, h170⟩, ⟨γ18, h181, h182, h180⟩, ⟨γ19, h191, h192, h190⟩, ⟨γ20, h201, h202, h200⟩, ⟨γ21, h211, h212, h210⟩, ⟨γ22, h221, h222, h220⟩, ⟨γ23, h231, h232, h230⟩, ⟨γ24, h241, h242, h240⟩, ⟨γ25, h251, h252, h250⟩, ⟨γ26, h261, h262, h260⟩, ⟨γ27, h271, h272, h270⟩, ⟨γ28, h281, h282, h280⟩, ⟨γ29, h291, h292, h290⟩⟩ := zeros_new_100
  obtain ⟨⟨γ30, h301, h302, h300⟩, ⟨γ31, h311, h312, h310⟩, ⟨γ32, h321, h322, h320⟩, ⟨γ33, h331, h332, h330⟩, ⟨γ34, h341, h342, h340⟩, ⟨γ35, h351, h352, h350⟩, ⟨γ36, h361, h362, h360⟩, ⟨γ37, h371, h372, h370⟩, ⟨γ38, h381, h382, h380⟩, ⟨γ39, h391, h392, h390⟩, ⟨γ40, h401, h402, h400⟩, ⟨γ41, h411, h412, h410⟩, ⟨γ42, h421, h422, h420⟩, ⟨γ43, h431, h432, h430⟩, ⟨γ44, h441, h442, h440⟩, ⟨γ45, h451, h452, h450⟩, ⟨γ46, h461, h462, h460⟩, ⟨γ47, h471, h472, h470⟩, ⟨γ48, h481, h482, h480⟩, ⟨γ49, h491, h492, h490⟩, ⟨γ50, h501, h502, h500⟩, ⟨γ51, h511, h512, h510⟩, ⟨γ52, h521, h522, h520⟩, ⟨γ53, h531, h532, h530⟩, ⟨γ54, h541, h542, h540⟩, ⟨γ55, h551, h552, h550⟩, ⟨γ56, h561, h562, h560⟩, ⟨γ57, h571, h572, h570⟩, ⟨γ58, h581, h582, h580⟩, ⟨γ59, h591, h592, h590⟩, ⟨γ60, h601, h602, h600⟩, ⟨γ61, h611, h612, h610⟩, ⟨γ62, h621, h622, h620⟩, ⟨γ63, h631, h632, h630⟩, ⟨γ64, h641, h642, h640⟩, ⟨γ65, h651, h652, h650⟩, ⟨γ66, h661, h662, h660⟩, ⟨γ67, h671, h672, h670⟩, ⟨γ68, h681, h682, h680⟩, ⟨γ69, h691, h692, h690⟩, ⟨γ70, h701, h702, h700⟩, ⟨γ71, h711, h712, h710⟩, ⟨γ72, h721, h722, h720⟩, ⟨γ73, h731, h732, h730⟩, ⟨γ74, h741, h742, h740⟩, ⟨γ75, h751, h752, h750⟩, ⟨γ76, h761, h762, h760⟩, ⟨γ77, h771, h772, h770⟩, ⟨γ78, h781, h782, h780⟩, ⟨γ79, h791, h792, h790⟩⟩ := zeros_new_200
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
    refine no_extra_zero200 ⟨γ1, h11, h12, h10⟩ ⟨γ2, h21, h22, h20⟩ ⟨γ3, h31, h32, h30⟩ ⟨γ4, h41, h42, h40⟩ ⟨γ5, h51, h52, h50⟩ ⟨γ6, h61, h62, h60⟩ ⟨γ7, h71, h72, h70⟩ ⟨γ8, h81, h82, h80⟩ ⟨γ9, h91, h92, h90⟩ ⟨γ10, h101, h102, h100⟩ ⟨γ11, h111, h112, h110⟩ ⟨γ12, h121, h122, h120⟩ ⟨γ13, h131, h132, h130⟩ ⟨γ14, h141, h142, h140⟩ ⟨γ15, h151, h152, h150⟩ ⟨γ16, h161, h162, h160⟩ ⟨γ17, h171, h172, h170⟩ ⟨γ18, h181, h182, h180⟩ ⟨γ19, h191, h192, h190⟩ ⟨γ20, h201, h202, h200⟩ ⟨γ21, h211, h212, h210⟩ ⟨γ22, h221, h222, h220⟩ ⟨γ23, h231, h232, h230⟩ ⟨γ24, h241, h242, h240⟩ ⟨γ25, h251, h252, h250⟩ ⟨γ26, h261, h262, h260⟩ ⟨γ27, h271, h272, h270⟩ ⟨γ28, h281, h282, h280⟩ ⟨γ29, h291, h292, h290⟩ ⟨γ30, h301, h302, h300⟩ ⟨γ31, h311, h312, h310⟩ ⟨γ32, h321, h322, h320⟩ ⟨γ33, h331, h332, h330⟩ ⟨γ34, h341, h342, h340⟩ ⟨γ35, h351, h352, h350⟩ ⟨γ36, h361, h362, h360⟩ ⟨γ37, h371, h372, h370⟩ ⟨γ38, h381, h382, h380⟩ ⟨γ39, h391, h392, h390⟩ ⟨γ40, h401, h402, h400⟩ ⟨γ41, h411, h412, h410⟩ ⟨γ42, h421, h422, h420⟩ ⟨γ43, h431, h432, h430⟩ ⟨γ44, h441, h442, h440⟩ ⟨γ45, h451, h452, h450⟩ ⟨γ46, h461, h462, h460⟩ ⟨γ47, h471, h472, h470⟩ ⟨γ48, h481, h482, h480⟩ ⟨γ49, h491, h492, h490⟩ ⟨γ50, h501, h502, h500⟩ ⟨γ51, h511, h512, h510⟩ ⟨γ52, h521, h522, h520⟩ ⟨γ53, h531, h532, h530⟩ ⟨γ54, h541, h542, h540⟩ ⟨γ55, h551, h552, h550⟩ ⟨γ56, h561, h562, h560⟩ ⟨γ57, h571, h572, h570⟩ ⟨γ58, h581, h582, h580⟩ ⟨γ59, h591, h592, h590⟩ ⟨γ60, h601, h602, h600⟩ ⟨γ61, h611, h612, h610⟩ ⟨γ62, h621, h622, h620⟩ ⟨γ63, h631, h632, h630⟩ ⟨γ64, h641, h642, h640⟩ ⟨γ65, h651, h652, h650⟩ ⟨γ66, h661, h662, h660⟩ ⟨γ67, h671, h672, h670⟩ ⟨γ68, h681, h682, h680⟩ ⟨γ69, h691, h692, h690⟩ ⟨γ70, h701, h702, h700⟩ ⟨γ71, h711, h712, h710⟩ ⟨γ72, h721, h722, h720⟩ ⟨γ73, h731, h732, h730⟩ ⟨γ74, h741, h742, h740⟩ ⟨γ75, h751, h752, h750⟩ ⟨γ76, h761, h762, h760⟩ ⟨γ77, h771, h772, h770⟩ ⟨γ78, h781, h782, h780⟩ ⟨γ79, h791, h792, h790⟩ hw h0 (A' := 4 * k + 3) ?_
    refine R.le_of_add_le_add_r (Y := R.ofQ (invSucc (4 * k + 3))) ?_
    refine R.le_trans (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (q_two_quarter k)))) ?_
    refine R.le_trans (R.ofQ_le (Q.le_of_lt hlt)) (R.le_trans T ?_)
    exact R.le_of_le_of_eqv (R.add_le_add hq (R.le_refl _)) (R.add_commW _ _)

/-- **Every one of the one hundred fifty-eight zeros is simple**, with an explicit positive rational lower bound on `|ξ'|`. -/
theorem simple_200 (L1 : LZ t14 t15) (L2 : LZ t21 t22) (L3 : LZ t25 t26) (L4 : LZ t30 t31) (L5 : LZ t32 t33) (L6 : LZ t37 t38) (L7 : LZ t40 t41) (L8 : LZ t43 t44) (L9 : LZ t47 t485) (L10 : LZ t49 t50) (L11 : LZ t52 t535) (L12 : LZ t555 t57) (L13 : LZ t585 t60) (L14 : LZ t605 t615) (L15 : LZ t645 t66) (L16 : LZ t665 t68) (L17 : LZ t69 t705) (L18 : LZ t715 t73) (L19 : LZ t75 t765) (L20 : LZ t77 t78) (L21 : LZ t785 t80) (L22 : LZ t825 t84) (L23 : LZ t845 t855) (L24 : LZ t87 t88) (L25 : LZ t885 t895) (L26 : LZ t92 t935) (L27 : LZ t94 t95) (L28 : LZ t955 t965) (L29 : LZ t98 t995) (L30 : LZ t101 t1015) (L31 : LZ t1035 t104) (L32 : LZ t10525 t10575) (L33 : LZ t107 t1075) (L34 : LZ t11075 t11125) (L35 : LZ t11175 t11225) (L36 : LZ t114 t1145) (L37 : LZ t116 t1165) (L38 : LZ t1185 t119) (L39 : LZ t121 t1215) (L40 : LZ t12275 t12325) (L41 : LZ t124 t1245) (L42 : LZ t12725 t12775) (L43 : LZ t1295 t130) (L44 : LZ t131 t1315) (L45 : LZ t13325 t13375) (L46 : LZ t1345 t135) (L47 : LZ t138 t1385) (L48 : LZ t1395 t140) (L49 : LZ t141 t1415) (L50 : LZ t143 t1435) (L51 : LZ t14575 t14625) (L52 : LZ t147 t1475) (L53 : LZ t14975 t15025) (L54 : LZ t15075 t15125) (L55 : LZ t15275 t15325) (L56 : LZ t156 t1565) (L57 : LZ t1575 t158) (L58 : LZ t1585 t159) (L59 : LZ t161 t1615) (L60 : LZ t163 t1635) (L61 : LZ t1655 t166) (L62 : LZ t167 t1675) (L63 : LZ t16875 t16925) (L64 : LZ t16975 t17025) (L65 : LZ t173 t1735) (L66 : LZ t1745 t175) (L67 : LZ t176 t1765) (L68 : LZ t178 t1785) (L69 : LZ t1795 t180) (L70 : LZ t182 t1825) (L71 : LZ t1845 t185) (L72 : LZ t1855 t186) (L73 : LZ t187 t1875) (L74 : LZ t18925 t18975) (L75 : LZ t19175 t19225) (L76 : LZ t19275 t1935) (L77 : LZ t195 t19575) (L78 : LZ t1965 t19725) (L79 : LZ t19775 t19825) : ∀ j, j < 158 → ∃ q : Q, Q.Lt 0 q ∧ R.Le (R.ofQ q) (norm (Xid (zs200 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15 L16 L17 L18 L19 L20 L21 L22 L23 L24 L25 L26 L27 L28 L29 L30 L31 L32 L33 L34 L35 L36 L37 L38 L39 L40 L41 L42 L43 L44 L45 L46 L47 L48 L49 L50 L51 L52 L53 L54 L55 L56 L57 L58 L59 L60 L61 L62 L63 L64 L65 L66 L67 L68 L69 L70 L71 L72 L73 L74 L75 L76 L77 L78 L79 j).z)) :=
  simple_of_count r200_bd (by decide) hin200 (A := 3) 158 (xiHolo r200_bd)
    (xiHolo (bigSq_bd (B0 := 1) (by decide) (by decide) _)) (zs200 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15 L16 L17 L18 L19 L20 L21 L22 L23 L24 L25 L26 L27 L28 L29 L30 L31 L32 L33 L34 L35 L36 L37 L38 L39 L40 L41 L42 L43 L44 L45 L46 L47 L48 L49 L50 L51 L52 L53 L54 L55 L56 L57 L58 L59 L60 L61 L62 L63 L64 L65 L66 L67 L68 L69 L70 L71 L72 L73 L74 L75 L76 L77 L78 L79) (h0s200 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15 L16 L17 L18 L19 L20 L21 L22 L23 L24 L25 L26 L27 L28 L29 L30 L31 L32 L33 L34 L35 L36 L37 L38 L39 L40 L41 L42 L43 L44 L45 L46 L47 L48 L49 L50 L51 L52 L53 L54 L55 L56 L57 L58 L59 L60 L61 L62 L63 L64 L65 L66 L67 L68 L69 L70 L71 L72 L73 L74 L75 L76 L77 L78 L79) (hap200 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15 L16 L17 L18 L19 L20 L21 L22 L23 L24 L25 L26 L27 L28 L29 L30 L31 L32 L33 L34 L35 L36 L37 L38 L39 L40 L41 L42 L43 L44 L45 L46 L47 L48 L49 L50 L51 L52 L53 L54 L55 L56 L57 L58 L59 L60 L61 L62 L63 L64 L65 L66 L67 L68 L69 L70 L71 L72 L73 L74 L75 L76 L77 L78 L79) low200 count_200

end Cx

end TDLean.Constructive
