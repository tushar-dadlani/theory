/-
  TDLean.Constructive.CxZeroT235 -- **the twenty zeros of `ξ` with `200 < t < 235` as located data on Turing's
  rectangle** `rT235 = [−95/2, 48] × [100, 235/2]` (`w = s/2`) (W700).

  The zeros of `zeros_new_235` (`ζ(½ + iγ) = 0` for `γ` in twenty intervals of width `≤ ½` in `[201, 233.75]`) become
  `ZPt rT235 118` (`lzPtT2`, centre `¼ + i(a + b)/4`, `δ = 3/16`, side margins `½`; one `decide` for all twenty side
  conditions, `condT2_all`). Some intervals are only `1/4` apart in `t`, so the zeros are pairwise `1/8` apart in `w`
  (`hapT2`, by `apart_of_im_gapE`), and `Σ (235/2 − Im z) ≥ 1383/8` (`sumHT2_lo`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZeroT100
import TDLean.Constructive.CxZeroList235

namespace TDLean.Constructive

open Q

namespace Cx

set_option linter.style.longLine false
set_option maxRecDepth 20000

/-- **Turing's rectangle** `[−95/2, 48] × [100, 235/2]` in `w = s/2` (`s`-heights `200`, `235`). -/
def rT235 : Rct := ⟨⟨-95, 2, by decide⟩, (48 : Q), (100 : Q), ⟨235, 2, by decide⟩, by decide, by decide⟩

theorem rT235_bd : rT235.Bd 118 := ⟨by decide, by decide, by decide, by decide⟩

/-- Two points whose imaginary parts are `1/(A+1)` apart are `1/(A+1)` apart. -/
theorem apart_of_im_gapE {z w : Cx} {hi lo : Q} {A : Nat} (hz : R.Le z.im (R.ofQ hi)) (hw : R.Le (R.ofQ lo) w.im)
    (h : Q.Le (hi + invSucc A) lo) : R.Le (R.ofQ (invSucc A)) (norm (z + -w)) :=
  R.le_trans (R.le_of_eqv_of_le (RE.eqv [R.ofQ hi, R.ofQ lo] (e1 := .const (invSucc A)) (e2 := .add (.add (.var 0) (.const (invSucc A))) (.neg (.var 0))) fun v => by qringc)
    (R.le_trans (R.add_le_add (R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le h)) (R.le_refl _))
      (R.le_trans (R.add_le_add hw (R.neg_le_neg hz)) (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.eqv_trans (R.abs_respects
        (RE.eqv [w.im, z.im] (e1 := .add (.var 0) (.neg (.var 1))) (e2 := .neg (.add (.var 1) (.neg (.var 0)))) fun v => by qringc))
        (R.abs_neg_eqv _))))))) (abs_im_le (z + -w))

/-- The left ends of the twenty intervals (in `t`). -/
def azT2 : Nat → Q
  | 0 => t201
  | 1 => t20225
  | 2 => t204
  | 3 => t20525
  | 4 => t20775
  | 5 => t2095
  | 6 => t2115
  | 7 => t21325
  | 8 => t21425
  | 9 => t216
  | 10 => t219
  | 11 => t2205
  | 12 => t22125
  | 13 => t22375
  | 14 => t22475
  | 15 => t22725
  | 16 => t22925
  | 17 => t231
  | 18 => t23175
  | 19 => t2335
  | _ => 0

/-- The right ends. -/
def bzT2 : Nat → Q
  | 0 => t2015
  | 1 => t20275
  | 2 => t2045
  | 3 => t2055
  | 4 => t208
  | 5 => t20975
  | 6 => t21175
  | 7 => t2135
  | 8 => t21475
  | 9 => t21625
  | 10 => t21925
  | 11 => t221
  | 12 => t22175
  | 13 => t22425
  | 14 => t22525
  | 15 => t2275
  | 16 => t2295
  | 17 => t2315
  | 18 => t23225
  | 19 => t23375
  | _ => 0

def condT2 (a b : Q) : Bool :=
  decide (Q.Le (mq 100) (a * invSucc 1)) && decide (Q.Le (b * invSucc 1) ⟨235, 2, by decide⟩) &&
  decide (Q.Le ((b + -a) * invSucc 3) ⟨3, 16, by decide⟩) && decide (Q.Le (Q.abs ((a + b) * invSucc 3)) (mq 118)) &&
  decide (Q.Lt rT235.y1 ((a + b) * invSucc 3 + -invSucc 1)) && decide (Q.Lt ((a + b) * invSucc 3 + invSucc 1) rT235.y2)

theorem condT2_all : ∀ i, i < 20 → condT2 (azT2 i) (bzT2 i) = true := by decide +kernel

theorem in_rT2 {z : Cx} (hre : z.re = R.ofQ (invSucc 3)) (h1 : R.Le (R.ofQ (mq 100)) z.im) (h2 : R.Le z.im (R.ofQ ⟨235, 2, by decide⟩)) :
    rT235.In z :=
  ⟨⟨hre ▸ R.ofQ_le (by decide), hre ▸ R.ofQ_le (by decide)⟩,
   ⟨R.le_trans (R.ofQ_le (by decide)) h1, R.le_trans h2 (R.ofQ_le (by decide))⟩⟩

/-- The `ZPt` of a located zero on `rT235`. -/
def lzPtT2 {a b : Q} (L : LZ a b) (h : condT2 a b = true) : ZPt rT235 118 :=
  have c := h
  have c' : ((((Q.Le (mq 100) (a * invSucc 1) ∧ Q.Le (b * invSucc 1) ⟨235, 2, by decide⟩) ∧ Q.Le ((b + -a) * invSucc 3) ⟨3, 16, by decide⟩) ∧
      Q.Le (Q.abs ((a + b) * invSucc 3)) (mq 118)) ∧ Q.Lt rT235.y1 ((a + b) * invSucc 3 + -invSucc 1)) ∧
      Q.Lt ((a + b) * invSucc 3 + invSucc 1) rT235.y2 := by
    simp only [condT2, Bool.and_eq_true, decide_eq_true_eq] at c; exact c
  { z := wLine L.γ,
    hz := in_rT2 (lz_re L) (R.le_trans (R.ofQ_le c'.1.1.1.1.1) (lz_im_lo L)) (R.le_trans (lz_im_hi L) (R.ofQ_le c'.1.1.1.1.2)),
    px := invSucc 3, py := (a + b) * invSucc 3, E0 := 1, δ := ⟨3, 16, by decide⟩, c' := 7,
    hpx := by decide, hpy := c'.1.1.2, hx1 := by decide, hx2 := by decide, hy1 := c'.1.2, hy2 := c'.2,
    hδ := R.le_trans (R.add_le_add (R.le_of_eqv (R.eqv_trans (R.abs_respects (RE.eqv [] (e1 := .add (.const (invSucc 3))
      (.neg (.const (invSucc 3)))) (e2 := .const 0) fun _ => by simp only [RE.ev]; decide)) (R.abs_of_nonneg (R.le_refl _))))
      (im_dev (lz_im_lo L) (lz_im_hi L))) (R.le_trans (R.le_of_eqv (zero_addW _)) (R.ofQ_le c'.1.1.1.2)),
    hdc := by decide }

/-- **The twenty zeros on `rT235`**, from any family of located zeros. -/
def zsT2 (Ls : ∀ i, i < 20 → LZ (azT2 i) (bzT2 i)) (i : Nat) : ZPt rT235 118 :=
  if h : i < 20 then lzPtT2 (Ls i h) (condT2_all i h) else lzPtT2 (Ls 0 (by decide)) (condT2_all 0 (by decide))

theorem zsT2_lt (Ls : ∀ i, i < 20 → LZ (azT2 i) (bzT2 i)) {i : Nat} (h : i < 20) :
    zsT2 Ls i = lzPtT2 (Ls i h) (condT2_all i h) := by
  unfold zsT2; rw [dif_pos h]

theorem h0sT2 (Ls : ∀ i, i < 20 → LZ (azT2 i) (bzT2 i)) : ∀ i, i < 20 → Eqv (Xi (zsT2 Ls i).z) (ofR (R.ofQ 0)) := fun i h => by
  rw [zsT2_lt Ls h]; exact xi_zero_lz _

theorem imT2 (Ls : ∀ i, i < 20 → LZ (azT2 i) (bzT2 i)) {i : Nat} (h : i < 20) :
    R.Le (R.ofQ (azT2 i * invSucc 1)) (zsT2 Ls i).z.im ∧ R.Le (zsT2 Ls i).z.im (R.ofQ (bzT2 i * invSucc 1)) := by
  rw [zsT2_lt Ls h]; exact ⟨lz_im_lo _, lz_im_hi _⟩

/-- The intervals are pairwise `1/8` apart in `w`. -/
theorem keyT2 : ∀ i, i < 20 → ∀ j, j < 20 → i ≠ j →
    Q.Le (bzT2 i * invSucc 1 + invSucc 7) (azT2 j * invSucc 1) ∨ Q.Le (bzT2 j * invSucc 1 + invSucc 7) (azT2 i * invSucc 1) := by
  decide +kernel

theorem hapT2 (Ls : ∀ i, i < 20 → LZ (azT2 i) (bzT2 i)) : ∀ i j, i < 20 → j < 20 → i ≠ j →
    R.Le (R.ofQ (invSucc 7)) (norm ((zsT2 Ls i).z + -(zsT2 Ls j).z)) := fun i j hi hj hij => by
  rcases keyT2 i hi j hj hij with h | h
  · exact apart_of_im_gapE (imT2 Ls hi).2 (imT2 Ls hj).1 h
  · exact R.le_of_le_of_eqv (apart_of_im_gapE (imT2 Ls hj).2 (imT2 Ls hi).1 h) (norm_sub_comm _ _)

theorem qsumHT2 : Q.Le (⟨1383, 8, by decide⟩ : Q) (qsumH ⟨235, 2, by decide⟩ (fun i => bzT2 i * invSucc 1) 20) := by decide +kernel

/-- **`Σ (235/2 − Im zᵢ) ≥ 1383/8`** over the twenty zeros. -/
theorem sumHT2_lo (Ls : ∀ i, i < 20 → LZ (azT2 i) (bzT2 i)) :
    R.Le (R.ofQ ⟨1383, 8, by decide⟩) (sumH (R.ofQ ⟨235, 2, by decide⟩) (zsT2 Ls) 20) :=
  R.le_trans (R.ofQ_le qsumHT2) (sumH_ge ⟨235, 2, by decide⟩ 20 (zsT2 Ls) (fun i => bzT2 i * invSucc 1) (fun i hi => (imT2 Ls hi).2))

end Cx

end TDLean.Constructive
