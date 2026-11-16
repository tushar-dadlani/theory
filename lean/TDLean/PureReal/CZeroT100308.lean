/-
  TDLean.PureReal.CZeroT100308 -- **H276: the fifty zeros of `ξ` with `100 < t < 200` as located data on Turing's rectangle,
  with no axioms at all** (the pure version of `TDLean.Constructive.CxZeroT100`): `rT100 = [−95/2, 48] × [50, 100]` in
  `w = s/2`; any family of located zeros (`C.LZ`, the intervals of `zeros_new_200`) gives fifty `ZPt rT100 100`
  (`C.zsT`), vanishing of `ξ` at each (`C.h0sT`), pairwise apartness (`C.hapT`) and the zero sum `C.sumHT_lo`.
  The side conditions `C.condT` are a proposition checked by one `decide +kernel` (`C.condT_all`).

  Guards: `TDLean/Audit/PureRealWave323.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CRH51LZ308
import TDLean.PureReal.CZeroList200308
import TDLean.PureReal.CTuringList308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

set_option maxRecDepth 20000

/-- **Turing's rectangle** `[−95/2, 48] × [50, 100]` in `w = s/2` (`s`-heights `100`, `200`). -/
def rT100 : Rct := ⟨-(Q.frac (Z.ofNat 95) 1), qn 48, qn 50, qn 100, by decide, by decide⟩

theorem rT100_bd : rT100.Bd 100 := ⟨by decide, by decide, by decide, by decide⟩

/-- The left ends of the fifty intervals (in `t`). -/
def azT : Nat → Q
  | 0 => t101
  | 1 => t1035
  | 2 => t10525
  | 3 => t107
  | 4 => t11075
  | 5 => t11175
  | 6 => t114
  | 7 => t116
  | 8 => t1185
  | 9 => t121
  | 10 => t12275
  | 11 => t124
  | 12 => t12725
  | 13 => t1295
  | 14 => t131
  | 15 => t13325
  | 16 => t1345
  | 17 => t138
  | 18 => t1395
  | 19 => t141
  | 20 => t143
  | 21 => t14575
  | 22 => t147
  | 23 => t14975
  | 24 => t15075
  | 25 => t15275
  | 26 => t156
  | 27 => t1575
  | 28 => t1585
  | 29 => t161
  | 30 => t163
  | 31 => t1655
  | 32 => t167
  | 33 => t16875
  | 34 => t16975
  | 35 => t173
  | 36 => t1745
  | 37 => t176
  | 38 => t178
  | 39 => t1795
  | 40 => t182
  | 41 => t1845
  | 42 => t1855
  | 43 => t187
  | 44 => t18925
  | 45 => t19175
  | 46 => t19275
  | 47 => t195
  | 48 => t1965
  | 49 => t19775
  | _ => 0

/-- The right ends. -/
def bzT : Nat → Q
  | 0 => t1015
  | 1 => t104
  | 2 => t10575
  | 3 => t1075
  | 4 => t11125
  | 5 => t11225
  | 6 => t1145
  | 7 => t1165
  | 8 => t119
  | 9 => t1215
  | 10 => t12325
  | 11 => t1245
  | 12 => t12775
  | 13 => t130
  | 14 => t1315
  | 15 => t13375
  | 16 => t135
  | 17 => t1385
  | 18 => t140
  | 19 => t1415
  | 20 => t1435
  | 21 => t14625
  | 22 => t1475
  | 23 => t15025
  | 24 => t15125
  | 25 => t15325
  | 26 => t1565
  | 27 => t158
  | 28 => t159
  | 29 => t1615
  | 30 => t1635
  | 31 => t166
  | 32 => t1675
  | 33 => t16925
  | 34 => t17025
  | 35 => t1735
  | 36 => t175
  | 37 => t1765
  | 38 => t1785
  | 39 => t180
  | 40 => t1825
  | 41 => t185
  | 42 => t186
  | 43 => t1875
  | 44 => t18975
  | 45 => t19225
  | 46 => t1935
  | 47 => t19575
  | 48 => t19725
  | 49 => t19825
  | _ => 0

/-- The side conditions of a located zero `γ ∈ [a, b]` on `rT100`. -/
abbrev condT (a b : Q) : Prop :=
  Q.Le (qn 50) (a * invSucc 1) ∧ Q.Le (b * invSucc 1) (qn 100) ∧
  Q.Le ((b + -a) * invSucc 3) (Q.frac (Z.ofNat 3) 15) ∧ Q.Le (Q.abs ((a + b) * invSucc 3)) (qn 100) ∧
  Q.Lt rT100.y1 ((a + b) * invSucc 3 + -invSucc 1) ∧ Q.Lt ((a + b) * invSucc 3 + invSucc 1) rT100.y2

theorem condT_all : ∀ i, i < 50 → condT (azT i) (bzT i) := by decide +kernel

theorem in_rT {z : C} (hre : z.re = R.ofQ (invSucc 3)) (h1 : R.Le (R.ofQ (qn 50)) z.im) (h2 : R.Le z.im (R.ofQ (qn 100))) :
    rT100.In z :=
  ⟨⟨hre ▸ R.ofQ_le (by decide), hre ▸ R.ofQ_le (by decide)⟩,
   ⟨R.le_trans (R.ofQ_le (by decide)) h1, R.le_trans h2 (R.ofQ_le (by decide))⟩⟩

/-- The `ZPt` of a located zero on `rT100`. -/
def lzPtT {a b : Q} (L : LZ a b) (c' : condT a b) : ZPt rT100 100 :=
  { z := wLine L.γ,
    hz := in_rT (lz_re L) (R.le_trans (R.ofQ_le c'.1) (lz_im_lo L)) (R.le_trans (lz_im_hi L) (R.ofQ_le c'.2.1)),
    px := invSucc 3, py := (a + b) * invSucc 3, E0 := 1, δ := Q.frac (Z.ofNat 3) 15, c' := 7,
    hpx := by decide, hpy := c'.2.2.2.1, hx1 := by decide, hx2 := by decide, hy1 := c'.2.2.2.2.1, hy2 := c'.2.2.2.2.2,
    hδ := R.le_trans (R.add_le_add (R.le_of_eqv (R.eqv_trans (R.abs_respects (RE.eqvQ [] (e1 := .add (.const (invSucc 3))
      (.neg (.const (invSucc 3)))) (e2 := .const 0) (by decide +kernel))) (R.abs_of_nonneg' (R.le_refl _))))
      (im_dev (lz_im_lo L) (lz_im_hi L))) (R.le_trans (R.le_of_eqv (zero_addW _)) (R.ofQ_le c'.2.2.1)),
    hdc := by decide }

/-- **The fifty zeros on `rT100`**, from any family of located zeros. -/
def zsT (Ls : ∀ i, i < 50 → LZ (azT i) (bzT i)) (i : Nat) : ZPt rT100 100 :=
  if h : i < 50 then lzPtT (Ls i h) (condT_all i h) else lzPtT (Ls 0 (by decide)) (condT_all 0 (by decide))

theorem zsT_lt (Ls : ∀ i, i < 50 → LZ (azT i) (bzT i)) {i : Nat} (h : i < 50) :
    zsT Ls i = lzPtT (Ls i h) (condT_all i h) := by
  unfold zsT; rw [dif_pos h]

theorem h0sT (Ls : ∀ i, i < 50 → LZ (azT i) (bzT i)) : ∀ i, i < 50 → Eqv (Xi (zsT Ls i).z) (ofR (R.ofQ 0)) := fun i h => by
  rw [zsT_lt Ls h]; exact xi_zero_lz _

theorem imT (Ls : ∀ i, i < 50 → LZ (azT i) (bzT i)) {i : Nat} (h : i < 50) :
    R.Le (R.ofQ (azT i * invSucc 1)) (zsT Ls i).z.im ∧ R.Le (zsT Ls i).z.im (R.ofQ (bzT i * invSucc 1)) := by
  rw [zsT_lt Ls h]; exact ⟨lz_im_lo _, lz_im_hi _⟩

/-- The intervals are pairwise `¼` apart in `w`. -/
theorem keyT : ∀ i, i < 50 → ∀ j, j < 50 → i ≠ j →
    Q.Le (bzT i * invSucc 1 + invSucc 3) (azT j * invSucc 1) ∨ Q.Le (bzT j * invSucc 1 + invSucc 3) (azT i * invSucc 1) := by
  decide +kernel

theorem hapT (Ls : ∀ i, i < 50 → LZ (azT i) (bzT i)) : ∀ i j, i < 50 → j < 50 → i ≠ j →
    R.Le (R.ofQ (invSucc 3)) (n1 ((zsT Ls i).z + -(zsT Ls j).z)) := fun i j hi hj hij => by
  rcases keyT i hi j hj hij with h | h
  · exact apart_of_im_gap (imT Ls hi).2 (imT Ls hj).1 h
  · exact R.le_of_le_of_eqv (apart_of_im_gap (imT Ls hj).2 (imT Ls hi).1 h) (n1_sub_comm _ _)

/-! ## The zero sum -/

/-- `Σ_{i < n} (y − hᵢ)`. -/
def qsumH (y : Q) (h : Nat → Q) : Nat → Q
  | 0 => 0
  | n + 1 => (y + -h 0) + qsumH y (fun i => h (i + 1)) n

theorem sumH_ge {r : Rct} {M : Nat} (y : Q) : ∀ (n : Nat) (zs : Nat → ZPt r M) (h : Nat → Q),
    (∀ i, i < n → R.Le (zs i).z.im (R.ofQ (h i))) → R.Le (R.ofQ (qsumH y h n)) (sumH (R.ofQ y) zs n)
  | 0, _, _, _ => R.le_refl _
  | n + 1, zs, h, hb => by
    have ih := sumH_ge y n (fun i => zs (i + 1)) (fun i => h (i + 1)) (fun i hi => hb (i + 1) (Nat.succ_lt_succ hi))
    change R.Le (R.ofQ ((y + -h 0) + qsumH y (fun i => h (i + 1)) n))
      ((R.ofQ y + -(zs 0).z.im) + sumH (R.ofQ y) (fun i => zs (i + 1)) n)
    have A : R.Le (R.ofQ (y + -h 0)) (R.ofQ y + -(zs 0).z.im) :=
      R.le_trans (R.le_of_eqv (R.eqv_symm R.ofQ_add)) (R.add_le_add (R.le_refl _)
        (R.le_trans (R.le_of_eqv (R.eqv_symm (negq _)))
          (R.neg_le_neg (hb 0 (Nat.succ_pos n)))))
    exact R.le_trans (R.le_of_eqv (R.eqv_symm R.ofQ_add)) (R.add_le_add A ih)

theorem qsumHT : Q.Le (Q.frac (Z.ofNat 2405) 1 : Q) (qsumH 100 (fun i => bzT i * invSucc 1) 50) := by decide +kernel

/-- **`Σ (100 − Im zᵢ) ≥ 2405/2`** over the fifty zeros (the true value is `1209.79`). -/
theorem sumHT_lo (Ls : ∀ i, i < 50 → LZ (azT i) (bzT i)) :
    R.Le (R.ofQ (Q.frac (Z.ofNat 2405) 1)) (sumH (R.ofQ 100) (zsT Ls) 50) :=
  R.le_trans (R.ofQ_le qsumHT) (sumH_ge 100 50 (zsT Ls) (fun i => bzT i * invSucc 1) (fun i hi => (imT Ls hi).2))

end C

end TDLean.PureReal
