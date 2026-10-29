/-
  TDLean.Constructive.CxRH100 -- **the Riemann hypothesis up to height 100, and the simplicity of the zeros** (W583).

  The twenty-nine zeros of `ζ(½ + iγ)` located below `100` (`ten_zeros_50`, `zeros_new_100`) and their conjugates are
  fifty-eight pairwise apart zeros of `ξ` in `[-1/2, 1] × [-50, 50]` (`w = s/2`), as `Cx.ZPt` data; the exact count at
  height `100` is `58` (`count_100`). A further zero apart from the line would give winding number `≥ 59`
  (`Cx.wind_ge`), so **every zero of `ζ` with `|Im s| ≤ 100` lies on the critical line** (`Cx.rh_upto_100`), and the
  fifty-eight zeros are simple with explicit positive lower bounds on `|ξ'|` (`Cx.simple_100`). The method is that
  of `CxRH51` (W581–W582); only the data changed.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRH51
import TDLean.Constructive.CxZeroList100
import TDLean.Constructive.CxCount100

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

set_option linter.style.longLine false

/-! ## Located zeros as `ZPt` data on `r₁₀₀` -/

theorem r100_x1 : Q.Eqv r100.x1 (invSucc 3 + -(mq 3 * invSucc 3)) := by decide
theorem r100_x2 : Q.Eqv r100.x2 (invSucc 3 + mq 3 * invSucc 3) := by decide
theorem r100_y1 : Q.Eqv r100.y1 (0 + -(mq 200 * invSucc 3)) := by decide
theorem r100_y2 : Q.Eqv r100.y2 (0 + mq 200 * invSucc 3) := by decide

/-- Membership of a point with `Re = ¼` and `|Im| ≤ 50` in `r₁₀₀`. -/
theorem in_r100 {z : Cx} (hre : z.re = R.ofQ (invSucc 3)) (h1 : R.Le (R.ofQ (-mq 50)) z.im) (h2 : R.Le z.im (R.ofQ (mq 50))) :
    r100.In z :=
  ⟨⟨hre ▸ R.ofQ_le (by decide), hre ▸ R.ofQ_le (by decide)⟩,
   ⟨R.le_trans (R.ofQ_le (by decide)) h1, R.le_trans h2 (R.ofQ_le (by decide))⟩⟩

/-- The `ZPt` of a located zero on the line, for `r₁₀₀`. -/
def lzPt100 {a b : Q} (L : LZ a b) (ha : Q.Le 0 (a * invSucc 1)) (hb : Q.Le (b * invSucc 1) (mq 50)) (δ : Q)
    (hδq : Q.Le ((b + -a) * invSucc 3) δ) (hdc : Q.Le (δ + invSucc 7) (invSucc 1))
    (hpy : Q.Le (Q.abs ((a + b) * invSucc 3)) (mq 50))
    (hy1 : Q.Lt r100.y1 ((a + b) * invSucc 3 + -invSucc 1)) (hy2 : Q.Lt ((a + b) * invSucc 3 + invSucc 1) r100.y2) :
    ZPt r100 50 :=
  { z := wLine L.γ,
    hz := in_r100 (lz_re L) (R.le_trans (R.ofQ_le (Q.le_trans (by decide) ha)) (lz_im_lo L)) (R.le_trans (lz_im_hi L) (R.ofQ_le hb)),
    px := invSucc 3, py := (a + b) * invSucc 3, E0 := 1, δ := δ, c' := 7,
    hpx := by decide, hpy := hpy, hx1 := by decide, hx2 := by decide, hy1 := hy1, hy2 := hy2,
    hδ := R.le_trans (R.add_le_add (R.le_of_eqv (R.eqv_trans (R.abs_respects (RE.eqv [] (e1 := .add (.const (invSucc 3))
      (.neg (.const (invSucc 3)))) (e2 := .const 0) fun _ => by simp only [RE.ev]; decide)) (R.abs_of_nonneg (R.le_refl _))))
      (im_dev (lz_im_lo L) (lz_im_hi L))) (R.le_trans (R.le_of_eqv (zero_addW _)) (R.ofQ_le hδq)),
    hdc := hdc }

/-- The `ZPt` of the conjugate zero, for `r₁₀₀`. -/
def lzPtC100 {a b : Q} (L : LZ a b) (ha : Q.Le 0 (a * invSucc 1)) (hb : Q.Le (b * invSucc 1) (mq 50)) (δ : Q)
    (hδq : Q.Le ((b + -a) * invSucc 3) δ) (hdc : Q.Le (δ + invSucc 7) (invSucc 1))
    (hpy : Q.Le (Q.abs (-((a + b) * invSucc 3))) (mq 50))
    (hy1 : Q.Lt r100.y1 (-((a + b) * invSucc 3) + -invSucc 1)) (hy2 : Q.Lt (-((a + b) * invSucc 3) + invSucc 1) r100.y2) :
    ZPt r100 50 :=
  { z := conj (wLine L.γ),
    hz := in_r100 (lzC_re L) (R.le_trans (R.ofQ_le (Q.neg_le_neg' hb)) (lzC_im_lo L))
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

/-! ## The fifty-eight zeros as a table -/

def ivLo100 : Nat → Q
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
  | 29 => -(t15 * invSucc 1)
  | 30 => -(t22 * invSucc 1)
  | 31 => -(t26 * invSucc 1)
  | 32 => -(t31 * invSucc 1)
  | 33 => -(t33 * invSucc 1)
  | 34 => -(t38 * invSucc 1)
  | 35 => -(t41 * invSucc 1)
  | 36 => -(t44 * invSucc 1)
  | 37 => -(t485 * invSucc 1)
  | 38 => -(t50 * invSucc 1)
  | 39 => -(t535 * invSucc 1)
  | 40 => -(t57 * invSucc 1)
  | 41 => -(t60 * invSucc 1)
  | 42 => -(t615 * invSucc 1)
  | 43 => -(t66 * invSucc 1)
  | 44 => -(t68 * invSucc 1)
  | 45 => -(t705 * invSucc 1)
  | 46 => -(t73 * invSucc 1)
  | 47 => -(t765 * invSucc 1)
  | 48 => -(t78 * invSucc 1)
  | 49 => -(t80 * invSucc 1)
  | 50 => -(t84 * invSucc 1)
  | 51 => -(t855 * invSucc 1)
  | 52 => -(t88 * invSucc 1)
  | 53 => -(t895 * invSucc 1)
  | 54 => -(t935 * invSucc 1)
  | 55 => -(t95 * invSucc 1)
  | 56 => -(t965 * invSucc 1)
  | 57 => -(t995 * invSucc 1)
  | _ => 0

def ivHi100 : Nat → Q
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
  | 29 => -(t14 * invSucc 1)
  | 30 => -(t21 * invSucc 1)
  | 31 => -(t25 * invSucc 1)
  | 32 => -(t30 * invSucc 1)
  | 33 => -(t32 * invSucc 1)
  | 34 => -(t37 * invSucc 1)
  | 35 => -(t40 * invSucc 1)
  | 36 => -(t43 * invSucc 1)
  | 37 => -(t47 * invSucc 1)
  | 38 => -(t49 * invSucc 1)
  | 39 => -(t52 * invSucc 1)
  | 40 => -(t555 * invSucc 1)
  | 41 => -(t585 * invSucc 1)
  | 42 => -(t605 * invSucc 1)
  | 43 => -(t645 * invSucc 1)
  | 44 => -(t665 * invSucc 1)
  | 45 => -(t69 * invSucc 1)
  | 46 => -(t715 * invSucc 1)
  | 47 => -(t75 * invSucc 1)
  | 48 => -(t77 * invSucc 1)
  | 49 => -(t785 * invSucc 1)
  | 50 => -(t825 * invSucc 1)
  | 51 => -(t845 * invSucc 1)
  | 52 => -(t87 * invSucc 1)
  | 53 => -(t885 * invSucc 1)
  | 54 => -(t92 * invSucc 1)
  | 55 => -(t94 * invSucc 1)
  | 56 => -(t955 * invSucc 1)
  | 57 => -(t98 * invSucc 1)
  | _ => 0

/-- The intervals are pairwise `1/4` apart. -/
theorem key100 : ∀ i, i < 58 → ∀ j, j < 58 → i ≠ j →
    Q.Le (ivHi100 i + invSucc 3) (ivLo100 j) ∨ Q.Le (ivHi100 j + invSucc 3) (ivLo100 i) := by decide

/-- **The fifty-eight zeros** (index `< 29`: on the line; `29 ≤ index < 58`: conjugates). -/
def zs100 (L1 : LZ t14 t15) (L2 : LZ t21 t22) (L3 : LZ t25 t26) (L4 : LZ t30 t31) (L5 : LZ t32 t33) (L6 : LZ t37 t38) (L7 : LZ t40 t41) (L8 : LZ t43 t44) (L9 : LZ t47 t485) (L10 : LZ t49 t50) (L11 : LZ t52 t535) (L12 : LZ t555 t57) (L13 : LZ t585 t60) (L14 : LZ t605 t615) (L15 : LZ t645 t66) (L16 : LZ t665 t68) (L17 : LZ t69 t705) (L18 : LZ t715 t73) (L19 : LZ t75 t765) (L20 : LZ t77 t78) (L21 : LZ t785 t80) (L22 : LZ t825 t84) (L23 : LZ t845 t855) (L24 : LZ t87 t88) (L25 : LZ t885 t895) (L26 : LZ t92 t935) (L27 : LZ t94 t95) (L28 : LZ t955 t965) (L29 : LZ t98 t995) : Nat → ZPt r100 50
  | 0 => lzPt100 L1 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 1 => lzPt100 L2 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 2 => lzPt100 L3 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 3 => lzPt100 L4 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 4 => lzPt100 L5 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 5 => lzPt100 L6 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 6 => lzPt100 L7 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 7 => lzPt100 L8 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 8 => lzPt100 L9 (by decide) (by decide) ⟨3, 8, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 9 => lzPt100 L10 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 10 => lzPt100 L11 (by decide) (by decide) ⟨3, 8, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 11 => lzPt100 L12 (by decide) (by decide) ⟨3, 8, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 12 => lzPt100 L13 (by decide) (by decide) ⟨3, 8, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 13 => lzPt100 L14 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 14 => lzPt100 L15 (by decide) (by decide) ⟨3, 8, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 15 => lzPt100 L16 (by decide) (by decide) ⟨3, 8, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 16 => lzPt100 L17 (by decide) (by decide) ⟨3, 8, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 17 => lzPt100 L18 (by decide) (by decide) ⟨3, 8, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 18 => lzPt100 L19 (by decide) (by decide) ⟨3, 8, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 19 => lzPt100 L20 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 20 => lzPt100 L21 (by decide) (by decide) ⟨3, 8, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 21 => lzPt100 L22 (by decide) (by decide) ⟨3, 8, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 22 => lzPt100 L23 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 23 => lzPt100 L24 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 24 => lzPt100 L25 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 25 => lzPt100 L26 (by decide) (by decide) ⟨3, 8, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 26 => lzPt100 L27 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 27 => lzPt100 L28 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 28 => lzPt100 L29 (by decide) (by decide) ⟨3, 8, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 29 => lzPtC100 L1 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 30 => lzPtC100 L2 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 31 => lzPtC100 L3 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 32 => lzPtC100 L4 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 33 => lzPtC100 L5 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 34 => lzPtC100 L6 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 35 => lzPtC100 L7 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 36 => lzPtC100 L8 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 37 => lzPtC100 L9 (by decide) (by decide) ⟨3, 8, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 38 => lzPtC100 L10 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 39 => lzPtC100 L11 (by decide) (by decide) ⟨3, 8, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 40 => lzPtC100 L12 (by decide) (by decide) ⟨3, 8, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 41 => lzPtC100 L13 (by decide) (by decide) ⟨3, 8, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 42 => lzPtC100 L14 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 43 => lzPtC100 L15 (by decide) (by decide) ⟨3, 8, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 44 => lzPtC100 L16 (by decide) (by decide) ⟨3, 8, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 45 => lzPtC100 L17 (by decide) (by decide) ⟨3, 8, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 46 => lzPtC100 L18 (by decide) (by decide) ⟨3, 8, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 47 => lzPtC100 L19 (by decide) (by decide) ⟨3, 8, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 48 => lzPtC100 L20 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 49 => lzPtC100 L21 (by decide) (by decide) ⟨3, 8, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 50 => lzPtC100 L22 (by decide) (by decide) ⟨3, 8, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 51 => lzPtC100 L23 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 52 => lzPtC100 L24 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 53 => lzPtC100 L25 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 54 => lzPtC100 L26 (by decide) (by decide) ⟨3, 8, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 55 => lzPtC100 L27 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 56 => lzPtC100 L28 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 57 => lzPtC100 L29 (by decide) (by decide) ⟨3, 8, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
  | _ => lzPt100 L1 (by decide) (by decide) (invSucc 3) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem h0s100 (L1 : LZ t14 t15) (L2 : LZ t21 t22) (L3 : LZ t25 t26) (L4 : LZ t30 t31) (L5 : LZ t32 t33) (L6 : LZ t37 t38) (L7 : LZ t40 t41) (L8 : LZ t43 t44) (L9 : LZ t47 t485) (L10 : LZ t49 t50) (L11 : LZ t52 t535) (L12 : LZ t555 t57) (L13 : LZ t585 t60) (L14 : LZ t605 t615) (L15 : LZ t645 t66) (L16 : LZ t665 t68) (L17 : LZ t69 t705) (L18 : LZ t715 t73) (L19 : LZ t75 t765) (L20 : LZ t77 t78) (L21 : LZ t785 t80) (L22 : LZ t825 t84) (L23 : LZ t845 t855) (L24 : LZ t87 t88) (L25 : LZ t885 t895) (L26 : LZ t92 t935) (L27 : LZ t94 t95) (L28 : LZ t955 t965) (L29 : LZ t98 t995) : ∀ i, i < 58 → Eqv (Xi (zs100 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15 L16 L17 L18 L19 L20 L21 L22 L23 L24 L25 L26 L27 L28 L29 i).z) (ofR (R.ofQ 0))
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
  | 29, _ => xi_zero_lzC L1
  | 30, _ => xi_zero_lzC L2
  | 31, _ => xi_zero_lzC L3
  | 32, _ => xi_zero_lzC L4
  | 33, _ => xi_zero_lzC L5
  | 34, _ => xi_zero_lzC L6
  | 35, _ => xi_zero_lzC L7
  | 36, _ => xi_zero_lzC L8
  | 37, _ => xi_zero_lzC L9
  | 38, _ => xi_zero_lzC L10
  | 39, _ => xi_zero_lzC L11
  | 40, _ => xi_zero_lzC L12
  | 41, _ => xi_zero_lzC L13
  | 42, _ => xi_zero_lzC L14
  | 43, _ => xi_zero_lzC L15
  | 44, _ => xi_zero_lzC L16
  | 45, _ => xi_zero_lzC L17
  | 46, _ => xi_zero_lzC L18
  | 47, _ => xi_zero_lzC L19
  | 48, _ => xi_zero_lzC L20
  | 49, _ => xi_zero_lzC L21
  | 50, _ => xi_zero_lzC L22
  | 51, _ => xi_zero_lzC L23
  | 52, _ => xi_zero_lzC L24
  | 53, _ => xi_zero_lzC L25
  | 54, _ => xi_zero_lzC L26
  | 55, _ => xi_zero_lzC L27
  | 56, _ => xi_zero_lzC L28
  | 57, _ => xi_zero_lzC L29
  | n + 58, h => absurd h (by omega)

theorem im100 (L1 : LZ t14 t15) (L2 : LZ t21 t22) (L3 : LZ t25 t26) (L4 : LZ t30 t31) (L5 : LZ t32 t33) (L6 : LZ t37 t38) (L7 : LZ t40 t41) (L8 : LZ t43 t44) (L9 : LZ t47 t485) (L10 : LZ t49 t50) (L11 : LZ t52 t535) (L12 : LZ t555 t57) (L13 : LZ t585 t60) (L14 : LZ t605 t615) (L15 : LZ t645 t66) (L16 : LZ t665 t68) (L17 : LZ t69 t705) (L18 : LZ t715 t73) (L19 : LZ t75 t765) (L20 : LZ t77 t78) (L21 : LZ t785 t80) (L22 : LZ t825 t84) (L23 : LZ t845 t855) (L24 : LZ t87 t88) (L25 : LZ t885 t895) (L26 : LZ t92 t935) (L27 : LZ t94 t95) (L28 : LZ t955 t965) (L29 : LZ t98 t995) : ∀ i, i < 58 → R.Le (R.ofQ (ivLo100 i)) (zs100 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15 L16 L17 L18 L19 L20 L21 L22 L23 L24 L25 L26 L27 L28 L29 i).z.im ∧ R.Le (zs100 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15 L16 L17 L18 L19 L20 L21 L22 L23 L24 L25 L26 L27 L28 L29 i).z.im (R.ofQ (ivHi100 i))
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
  | 29, _ => ⟨lzC_im_lo L1, lzC_im_hi L1⟩
  | 30, _ => ⟨lzC_im_lo L2, lzC_im_hi L2⟩
  | 31, _ => ⟨lzC_im_lo L3, lzC_im_hi L3⟩
  | 32, _ => ⟨lzC_im_lo L4, lzC_im_hi L4⟩
  | 33, _ => ⟨lzC_im_lo L5, lzC_im_hi L5⟩
  | 34, _ => ⟨lzC_im_lo L6, lzC_im_hi L6⟩
  | 35, _ => ⟨lzC_im_lo L7, lzC_im_hi L7⟩
  | 36, _ => ⟨lzC_im_lo L8, lzC_im_hi L8⟩
  | 37, _ => ⟨lzC_im_lo L9, lzC_im_hi L9⟩
  | 38, _ => ⟨lzC_im_lo L10, lzC_im_hi L10⟩
  | 39, _ => ⟨lzC_im_lo L11, lzC_im_hi L11⟩
  | 40, _ => ⟨lzC_im_lo L12, lzC_im_hi L12⟩
  | 41, _ => ⟨lzC_im_lo L13, lzC_im_hi L13⟩
  | 42, _ => ⟨lzC_im_lo L14, lzC_im_hi L14⟩
  | 43, _ => ⟨lzC_im_lo L15, lzC_im_hi L15⟩
  | 44, _ => ⟨lzC_im_lo L16, lzC_im_hi L16⟩
  | 45, _ => ⟨lzC_im_lo L17, lzC_im_hi L17⟩
  | 46, _ => ⟨lzC_im_lo L18, lzC_im_hi L18⟩
  | 47, _ => ⟨lzC_im_lo L19, lzC_im_hi L19⟩
  | 48, _ => ⟨lzC_im_lo L20, lzC_im_hi L20⟩
  | 49, _ => ⟨lzC_im_lo L21, lzC_im_hi L21⟩
  | 50, _ => ⟨lzC_im_lo L22, lzC_im_hi L22⟩
  | 51, _ => ⟨lzC_im_lo L23, lzC_im_hi L23⟩
  | 52, _ => ⟨lzC_im_lo L24, lzC_im_hi L24⟩
  | 53, _ => ⟨lzC_im_lo L25, lzC_im_hi L25⟩
  | 54, _ => ⟨lzC_im_lo L26, lzC_im_hi L26⟩
  | 55, _ => ⟨lzC_im_lo L27, lzC_im_hi L27⟩
  | 56, _ => ⟨lzC_im_lo L28, lzC_im_hi L28⟩
  | 57, _ => ⟨lzC_im_lo L29, lzC_im_hi L29⟩
  | n + 58, h => absurd h (by omega)

theorem re100 (L1 : LZ t14 t15) (L2 : LZ t21 t22) (L3 : LZ t25 t26) (L4 : LZ t30 t31) (L5 : LZ t32 t33) (L6 : LZ t37 t38) (L7 : LZ t40 t41) (L8 : LZ t43 t44) (L9 : LZ t47 t485) (L10 : LZ t49 t50) (L11 : LZ t52 t535) (L12 : LZ t555 t57) (L13 : LZ t585 t60) (L14 : LZ t605 t615) (L15 : LZ t645 t66) (L16 : LZ t665 t68) (L17 : LZ t69 t705) (L18 : LZ t715 t73) (L19 : LZ t75 t765) (L20 : LZ t77 t78) (L21 : LZ t785 t80) (L22 : LZ t825 t84) (L23 : LZ t845 t855) (L24 : LZ t87 t88) (L25 : LZ t885 t895) (L26 : LZ t92 t935) (L27 : LZ t94 t95) (L28 : LZ t955 t965) (L29 : LZ t98 t995) : ∀ i, i < 58 → (zs100 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15 L16 L17 L18 L19 L20 L21 L22 L23 L24 L25 L26 L27 L28 L29 i).z.re = R.ofQ (invSucc 3)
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
  | n + 58, h => absurd h (by omega)

theorem hap100 (L1 : LZ t14 t15) (L2 : LZ t21 t22) (L3 : LZ t25 t26) (L4 : LZ t30 t31) (L5 : LZ t32 t33) (L6 : LZ t37 t38) (L7 : LZ t40 t41) (L8 : LZ t43 t44) (L9 : LZ t47 t485) (L10 : LZ t49 t50) (L11 : LZ t52 t535) (L12 : LZ t555 t57) (L13 : LZ t585 t60) (L14 : LZ t605 t615) (L15 : LZ t645 t66) (L16 : LZ t665 t68) (L17 : LZ t69 t705) (L18 : LZ t715 t73) (L19 : LZ t75 t765) (L20 : LZ t77 t78) (L21 : LZ t785 t80) (L22 : LZ t825 t84) (L23 : LZ t845 t855) (L24 : LZ t87 t88) (L25 : LZ t885 t895) (L26 : LZ t92 t935) (L27 : LZ t94 t95) (L28 : LZ t955 t965) (L29 : LZ t98 t995) : ∀ i j, i < 58 → j < 58 → i ≠ j →
    R.Le (R.ofQ (invSucc 3)) (norm ((zs100 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15 L16 L17 L18 L19 L20 L21 L22 L23 L24 L25 L26 L27 L28 L29 i).z + -(zs100 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15 L16 L17 L18 L19 L20 L21 L22 L23 L24 L25 L26 L27 L28 L29 j).z)) := fun i j hi hj hij => by
  rcases key100 i hi j hj hij with h | h
  · exact apart_of_im_gap (im100 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15 L16 L17 L18 L19 L20 L21 L22 L23 L24 L25 L26 L27 L28 L29 i hi).2 (im100 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15 L16 L17 L18 L19 L20 L21 L22 L23 L24 L25 L26 L27 L28 L29 j hj).1 h
  · exact R.le_of_le_of_eqv (apart_of_im_gap (im100 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15 L16 L17 L18 L19 L20 L21 L22 L23 L24 L25 L26 L27 L28 L29 j hj).2 (im100 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15 L16 L17 L18 L19 L20 L21 L22 L23 L24 L25 L26 L27 L28 L29 i hi).1 h) (norm_sub_comm _ _)

/-! ## The fifty-ninth zero, and the contradiction -/

local notation "c100" => 2048 * (GLA (50 + 50) + 1)

/-- `r₁₀₀` lies in the disc `‖z − 1/4‖ ≤ 203/4`. -/
theorem hin100 : ∀ z, r100.In z → R.Le (norm (z + -ctr (invSucc 3) 0)) (R.ofQ (mq (202 + 1) * invSucc 3)) := fun z hz =>
  R.le_trans (R.add_le_add (abs_le_half_width (c := invSucc 3) (e := mq 3 * invSucc 3)
    (R.le_of_eqv_of_le (R.eqv_symm (R.ofQ_eqv r100_x1)) hz.1.1) (R.le_of_le_of_eqv hz.1.2 (R.ofQ_eqv r100_x2)))
    (abs_le_half_width (c := 0) (e := mq 200 * invSucc 3) (R.le_of_eqv_of_le (R.eqv_symm (R.ofQ_eqv r100_y1)) hz.2.1)
      (R.le_of_le_of_eqv hz.2.2 (R.ofQ_eqv r100_y2))))
    (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (by decide))))

def zs101 (zs : Nat → ZPt r100 50) (p : ZPt r100 50) (i : Nat) : ZPt r100 50 := if i = 58 then p else zs i

theorem zs101_last (zs : Nat → ZPt r100 50) (p : ZPt r100 50) : zs101 zs p 58 = p := by simp [zs101]
theorem zs101_lt (zs : Nat → ZPt r100 50) (p : ZPt r100 50) {i : Nat} (h : i < 58) : zs101 zs p i = zs i := by
  simp [zs101, Nat.ne_of_lt h]

/-- **No zero of `ξ` in `r₁₀₀` is apart from the line**: with the fifty-eight known zeros it would give winding
  number `≥ 59`, against the exact count `58`. -/
theorem no_extra_zero100 (L1 : LZ t14 t15) (L2 : LZ t21 t22) (L3 : LZ t25 t26) (L4 : LZ t30 t31) (L5 : LZ t32 t33) (L6 : LZ t37 t38) (L7 : LZ t40 t41) (L8 : LZ t43 t44) (L9 : LZ t47 t485) (L10 : LZ t49 t50) (L11 : LZ t52 t535) (L12 : LZ t555 t57) (L13 : LZ t585 t60) (L14 : LZ t605 t615) (L15 : LZ t645 t66) (L16 : LZ t665 t68) (L17 : LZ t69 t705) (L18 : LZ t715 t73) (L19 : LZ t75 t765) (L20 : LZ t77 t78) (L21 : LZ t785 t80) (L22 : LZ t825 t84) (L23 : LZ t845 t855) (L24 : LZ t87 t88) (L25 : LZ t885 t895) (L26 : LZ t92 t935) (L27 : LZ t94 t95) (L28 : LZ t955 t965) (L29 : LZ t98 t995) {w : Cx} (hw : r100.In w) (h0 : Eqv (Xi w) (ofR (R.ofQ 0))) {A' : Nat}
    (hre : R.Le (R.ofQ (invSucc A')) (R.abs (w.re + -R.ofQ (invSucc 3)))) : False := by
  have hmar := margin_sides (xiHolo r100_bd) low100 hw h0
  have h0s : ∀ i, i < 59 → Eqv (Xi (zs101 (zs100 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15 L16 L17 L18 L19 L20 L21 L22 L23 L24 L25 L26 L27 L28 L29) (ZPt.ofMargin r100_bd hw hmar) i).z) (ofR (R.ofQ 0)) := by
    intro i hi
    by_cases h : i = 58
    · subst h; rw [zs101_last]; exact h0
    · rw [zs101_lt _ _ (by omega)]; exact h0s100 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15 L16 L17 L18 L19 L20 L21 L22 L23 L24 L25 L26 L27 L28 L29 i (by omega)
  have hre' : ∀ j, j < 58 → R.Le (R.ofQ (invSucc (A' + 3))) (norm (w + -(zs100 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15 L16 L17 L18 L19 L20 L21 L22 L23 L24 L25 L26 L27 L28 L29 j).z)) := fun j hj => by
    have e : (zs100 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15 L16 L17 L18 L19 L20 L21 L22 L23 L24 L25 L26 L27 L28 L29 j).z.re = R.ofQ (invSucc 3) := re100 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15 L16 L17 L18 L19 L20 L21 L22 L23 L24 L25 L26 L27 L28 L29 j hj
    refine R.le_trans (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _))) (R.le_trans hre
      (R.le_trans ?_ (abs_re_le (w + -(zs100 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15 L16 L17 L18 L19 L20 L21 L22 L23 L24 L25 L26 L27 L28 L29 j).z))))
    show R.Le (R.abs (w.re + -R.ofQ (invSucc 3))) (R.abs (w.re + -(zs100 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15 L16 L17 L18 L19 L20 L21 L22 L23 L24 L25 L26 L27 L28 L29 j).z.re))
    rw [e]; exact R.le_refl _
  have hap : ∀ i j, i < 59 → j < 59 → i ≠ j →
      R.Le (R.ofQ (invSucc (A' + 3))) (norm ((zs101 (zs100 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15 L16 L17 L18 L19 L20 L21 L22 L23 L24 L25 L26 L27 L28 L29) (ZPt.ofMargin r100_bd hw hmar) i).z +
        -(zs101 (zs100 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15 L16 L17 L18 L19 L20 L21 L22 L23 L24 L25 L26 L27 L28 L29) (ZPt.ofMargin r100_bd hw hmar) j).z)) := by
    intro i j hi hj hij
    by_cases h1 : i = 58
    · subst h1; rw [zs101_last, zs101_lt _ _ (by omega)]; exact hre' j (by omega)
    · by_cases h2 : j = 58
      · subst h2; rw [zs101_last, zs101_lt _ _ (by omega)]
        exact R.le_of_le_of_eqv (hre' i (by omega)) (norm_sub_comm _ _)
      · rw [zs101_lt _ _ (by omega), zs101_lt _ _ (by omega)]
        exact R.le_trans (R.ofQ_le (invSucc_anti (by omega))) (hap100 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15 L16 L17 L18 L19 L20 L21 L22 L23 L24 L25 L26 L27 L28 L29 i j (by omega) (by omega) hij)
  have hB : HoloR (bigSq (invSucc 3) 0 (4 * pw32 59 202 - 1)) Xi Xid := xiHolo (bigSq_bd (B0 := 1) (by decide) (by decide) _)
  obtain ⟨m, hm, hwind⟩ := wind_ge r100_bd (by decide) hin100 59 (xiHolo r100_bd) hB _ h0s hap low100
  have e : Eqv (c2pi * ofR (R.ofQ (ofInt (m : Int)))) (c2pi * ofR (R.ofQ (ofInt 58))) := eqv_trans (eqv_symm hwind) count_100
  have := int_close (R.le_trans (R.le_of_eqv (norm_zero_eqv (eqv_trans (add_respects e (eqv_refl _)) (sub_self_zero _))))
    (R.ofQ_le (by decide)))
  omega

/-! ## The theorems -/

/-- **The Riemann hypothesis up to height `100`**: every zero `w` of `ξ` in `[-1/2, 1] × [-50, 50]`
  (`s = 2w`: `-1 ≤ Re s ≤ 2`, `|Im s| ≤ 100`) has `Re w = 1/4`, i.e. `Re s = 1/2`. -/
theorem rh_upto_100 {w : Cx} (hw : r100.In w) (h0 : Eqv (Xi w) (ofR (R.ofQ 0))) : R.Eqv w.re (R.ofQ (invSucc 3)) := by
  obtain ⟨⟨γ1, h11, h12, h10⟩, ⟨γ2, h21, h22, h20⟩, ⟨γ3, h31, h32, h30⟩, ⟨γ4, h41, h42, h40⟩, ⟨γ5, h51, h52, h50⟩,
    ⟨γ6, h61, h62, h60⟩, ⟨γ7, h71, h72, h70⟩, ⟨γ8, h81, h82, h80⟩, ⟨γ9, h91, h92, h90⟩, ⟨γ10, h101, h102, h100⟩⟩ := ten_zeros_50
  obtain ⟨⟨γ11, h111, h112, h110⟩, ⟨γ12, h121, h122, h120⟩, ⟨γ13, h131, h132, h130⟩, ⟨γ14, h141, h142, h140⟩, ⟨γ15, h151, h152, h150⟩, ⟨γ16, h161, h162, h160⟩, ⟨γ17, h171, h172, h170⟩, ⟨γ18, h181, h182, h180⟩, ⟨γ19, h191, h192, h190⟩, ⟨γ20, h201, h202, h200⟩, ⟨γ21, h211, h212, h210⟩, ⟨γ22, h221, h222, h220⟩, ⟨γ23, h231, h232, h230⟩, ⟨γ24, h241, h242, h240⟩, ⟨γ25, h251, h252, h250⟩, ⟨γ26, h261, h262, h260⟩, ⟨γ27, h271, h272, h270⟩, ⟨γ28, h281, h282, h280⟩, ⟨γ29, h291, h292, h290⟩⟩ := zeros_new_100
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
    refine no_extra_zero100 ⟨γ1, h11, h12, h10⟩ ⟨γ2, h21, h22, h20⟩ ⟨γ3, h31, h32, h30⟩ ⟨γ4, h41, h42, h40⟩ ⟨γ5, h51, h52, h50⟩ ⟨γ6, h61, h62, h60⟩ ⟨γ7, h71, h72, h70⟩ ⟨γ8, h81, h82, h80⟩ ⟨γ9, h91, h92, h90⟩ ⟨γ10, h101, h102, h100⟩ ⟨γ11, h111, h112, h110⟩ ⟨γ12, h121, h122, h120⟩ ⟨γ13, h131, h132, h130⟩ ⟨γ14, h141, h142, h140⟩ ⟨γ15, h151, h152, h150⟩ ⟨γ16, h161, h162, h160⟩ ⟨γ17, h171, h172, h170⟩ ⟨γ18, h181, h182, h180⟩ ⟨γ19, h191, h192, h190⟩ ⟨γ20, h201, h202, h200⟩ ⟨γ21, h211, h212, h210⟩ ⟨γ22, h221, h222, h220⟩ ⟨γ23, h231, h232, h230⟩ ⟨γ24, h241, h242, h240⟩ ⟨γ25, h251, h252, h250⟩ ⟨γ26, h261, h262, h260⟩ ⟨γ27, h271, h272, h270⟩ ⟨γ28, h281, h282, h280⟩ ⟨γ29, h291, h292, h290⟩ hw h0 (A' := 4 * k + 3) ?_
    refine R.le_of_add_le_add_r (Y := R.ofQ (invSucc (4 * k + 3))) ?_
    refine R.le_trans (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (q_two_quarter k)))) ?_
    refine R.le_trans (R.ofQ_le (Q.le_of_lt hlt)) (R.le_trans T ?_)
    exact R.le_of_le_of_eqv (R.add_le_add hq (R.le_refl _)) (R.add_commW _ _)

/-- **Every one of the fifty-eight zeros is simple**, with an explicit positive rational lower bound on `|ξ'|`. -/
theorem simple_100 (L1 : LZ t14 t15) (L2 : LZ t21 t22) (L3 : LZ t25 t26) (L4 : LZ t30 t31) (L5 : LZ t32 t33) (L6 : LZ t37 t38) (L7 : LZ t40 t41) (L8 : LZ t43 t44) (L9 : LZ t47 t485) (L10 : LZ t49 t50) (L11 : LZ t52 t535) (L12 : LZ t555 t57) (L13 : LZ t585 t60) (L14 : LZ t605 t615) (L15 : LZ t645 t66) (L16 : LZ t665 t68) (L17 : LZ t69 t705) (L18 : LZ t715 t73) (L19 : LZ t75 t765) (L20 : LZ t77 t78) (L21 : LZ t785 t80) (L22 : LZ t825 t84) (L23 : LZ t845 t855) (L24 : LZ t87 t88) (L25 : LZ t885 t895) (L26 : LZ t92 t935) (L27 : LZ t94 t95) (L28 : LZ t955 t965) (L29 : LZ t98 t995) : ∀ j, j < 58 → ∃ q : Q, Q.Lt 0 q ∧ R.Le (R.ofQ q) (norm (Xid (zs100 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15 L16 L17 L18 L19 L20 L21 L22 L23 L24 L25 L26 L27 L28 L29 j).z)) :=
  simple_of_count r100_bd (by decide) hin100 (A := 3) 58 (xiHolo r100_bd)
    (xiHolo (bigSq_bd (B0 := 1) (by decide) (by decide) _)) (zs100 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15 L16 L17 L18 L19 L20 L21 L22 L23 L24 L25 L26 L27 L28 L29) (h0s100 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15 L16 L17 L18 L19 L20 L21 L22 L23 L24 L25 L26 L27 L28 L29) (hap100 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15 L16 L17 L18 L19 L20 L21 L22 L23 L24 L25 L26 L27 L28 L29) low100 count_100

end Cx

end TDLean.Constructive
