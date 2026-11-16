/-
  TDLean.PureReal.CZeroT344308 -- **H279: the twenty-two zeros of `ξ` with `308 < t < 344` as located data on Turing's rectangle,
  with no axioms at all** (the pure version of `TDLean.Constructive.CxZeroT344`): `rT344 = [−95/2, 48] × [154, 172]` in
  `w = s/2`, twenty-two `ZPt rT344 173` (`C.zsT3`), vanishing of `ξ` (`C.h0sT3`), pairwise `1/8` apartness (`C.hapT3`),
  the zero sum `C.sumHT3_lo`, and the family itself from `C.zeros_win_344` (`C.lzsT3`).

  Guards: `TDLean/Audit/PureRealWave326.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CRT344308
import TDLean.PureReal.CZeroList308308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

set_option maxRecDepth 20000

/-- The left ends of the twenty-two intervals (in `t`). -/
def azT3 : Nat → Q
  | 0 => tPRSH310
  | 1 => tPRSH311
  | 2 => tPRSH31225
  | 3 => tPRSH31375
  | 4 => tPRSH31525
  | 5 => tPRSH3175
  | 6 => tPRSH31875
  | 7 => tPRSH321
  | 8 => tPRSH322
  | 9 => tPRSH32325
  | 10 => tPRSH32475
  | 11 => tPRSH32725
  | 12 => tPRSH32875
  | 13 => tPRSH32975
  | 14 => tPRSH33125
  | 15 => tPRSH3335
  | 16 => tPRSH334
  | 17 => tPRSH33675
  | 18 => tPRSH33825
  | 19 => tPRSH33975
  | 20 => tPRSH34075
  | 21 => tPRSH342
  | _ => 0

/-- The right ends. -/
def bzT3 : Nat → Q
  | 0 => tPRSH31025
  | 1 => tPRSH31125
  | 2 => tPRSH3125
  | 3 => tPRSH31425
  | 4 => tPRSH31575
  | 5 => tPRSH318
  | 6 => tPRSH319
  | 7 => tPRSH32125
  | 8 => tPRSH32225
  | 9 => tPRSH32375
  | 10 => tPRSH325
  | 11 => tPRSH3275
  | 12 => tPRSH32925
  | 13 => tPRSH33025
  | 14 => tPRSH33175
  | 15 => tPRSH33375
  | 16 => tPRSH3345
  | 17 => tPRSH337
  | 18 => tPRSH3385
  | 19 => tPRSH340
  | 20 => tPRSH34125
  | 21 => tPRSH34225
  | _ => 0

abbrev condT3 (a b : Q) : Prop :=
  Q.Le (qn 154) (a * invSucc 1) ∧ Q.Le (b * invSucc 1) (qn 172) ∧
  Q.Le ((b + -a) * invSucc 3) (Q.frac (Z.ofNat 3) 15) ∧ Q.Le (Q.abs ((a + b) * invSucc 3)) (qn 173) ∧
  Q.Lt rT344.y1 ((a + b) * invSucc 3 + -invSucc 3) ∧ Q.Lt ((a + b) * invSucc 3 + invSucc 3) rT344.y2

theorem condT3_all : ∀ i, i < 22 → condT3 (azT3 i) (bzT3 i) := by decide +kernel

theorem in_rT3 {z : C} (hre : z.re = R.ofQ (invSucc 3)) (h1 : R.Le (R.ofQ (qn 154)) z.im) (h2 : R.Le z.im (R.ofQ (qn 172))) :
    rT344.In z :=
  ⟨⟨hre ▸ R.ofQ_le (by decide), hre ▸ R.ofQ_le (by decide)⟩,
   ⟨R.le_trans (R.ofQ_le (by decide)) h1, R.le_trans h2 (R.ofQ_le (by decide))⟩⟩

/-- The `ZPt` of a located zero on `rT344`. -/
def lzPtT3 {a b : Q} (L : LZ a b) (c' : condT3 a b) : ZPt rT344 173 :=
  { z := wLine L.γ,
    hz := in_rT3 (lz_re L) (R.le_trans (R.ofQ_le c'.1) (lz_im_lo L)) (R.le_trans (lz_im_hi L) (R.ofQ_le c'.2.1)),
    px := invSucc 3, py := (a + b) * invSucc 3, E0 := 3, δ := Q.frac (Z.ofNat 3) 15, c' := 15,
    hpx := by decide, hpy := c'.2.2.2.1, hx1 := by decide, hx2 := by decide, hy1 := c'.2.2.2.2.1, hy2 := c'.2.2.2.2.2,
    hδ := R.le_trans (R.add_le_add (R.le_of_eqv (R.eqv_trans (R.abs_respects (RE.eqvQ [] (e1 := .add (.const (invSucc 3))
      (.neg (.const (invSucc 3)))) (e2 := .const 0) (by decide +kernel))) (R.abs_of_nonneg' (R.le_refl _))))
      (im_dev (lz_im_lo L) (lz_im_hi L))) (R.le_trans (R.le_of_eqv (zero_addW _)) (R.ofQ_le c'.2.2.1)),
    hdc := by decide }

/-- **The twenty-two zeros on `rT344`**, from any family of located zeros. -/
def zsT3 (Ls : ∀ i, i < 22 → LZ (azT3 i) (bzT3 i)) (i : Nat) : ZPt rT344 173 :=
  if h : i < 22 then lzPtT3 (Ls i h) (condT3_all i h) else lzPtT3 (Ls 0 (by decide)) (condT3_all 0 (by decide))

theorem zsT3_lt (Ls : ∀ i, i < 22 → LZ (azT3 i) (bzT3 i)) {i : Nat} (h : i < 22) :
    zsT3 Ls i = lzPtT3 (Ls i h) (condT3_all i h) := by
  unfold zsT3; rw [dif_pos h]

theorem h0sT3 (Ls : ∀ i, i < 22 → LZ (azT3 i) (bzT3 i)) : ∀ i, i < 22 → Eqv (Xi (zsT3 Ls i).z) (ofR (R.ofQ 0)) := fun i h => by
  rw [zsT3_lt Ls h]; exact xi_zero_lz _

theorem imT3 (Ls : ∀ i, i < 22 → LZ (azT3 i) (bzT3 i)) {i : Nat} (h : i < 22) :
    R.Le (R.ofQ (azT3 i * invSucc 1)) (zsT3 Ls i).z.im ∧ R.Le (zsT3 Ls i).z.im (R.ofQ (bzT3 i * invSucc 1)) := by
  rw [zsT3_lt Ls h]; exact ⟨lz_im_lo _, lz_im_hi _⟩

/-- The intervals are pairwise `1/8` apart in `w`. -/
theorem keyT3 : ∀ i, i < 22 → ∀ j, j < 22 → i ≠ j →
    Q.Le (bzT3 i * invSucc 1 + invSucc 7) (azT3 j * invSucc 1) ∨ Q.Le (bzT3 j * invSucc 1 + invSucc 7) (azT3 i * invSucc 1) := by
  decide +kernel

theorem hapT3 (Ls : ∀ i, i < 22 → LZ (azT3 i) (bzT3 i)) : ∀ i j, i < 22 → j < 22 → i ≠ j →
    R.Le (R.ofQ (invSucc 7)) (n1 ((zsT3 Ls i).z + -(zsT3 Ls j).z)) := fun i j hi hj hij => by
  rcases keyT3 i hi j hj hij with h | h
  · exact rh3_apart_of_im_gapE (imT3 Ls hi).2 (imT3 Ls hj).1 h
  · exact R.le_of_le_of_eqv (rh3_apart_of_im_gapE (imT3 Ls hj).2 (imT3 Ls hi).1 h) (n1_sub_comm _ _)

theorem qsumHT3 : Q.Le (Q.frac (Z.ofNat 1555) 7 : Q) (lqsumH (qn 172) (fun i => bzT3 i * invSucc 1) 22) := by decide +kernel

/-- **`Σ (172 − Im zᵢ) ≥ 1555/8`** over the twenty-two zeros. -/
theorem sumHT3_lo (Ls : ∀ i, i < 22 → LZ (azT3 i) (bzT3 i)) :
    R.Le (R.ofQ (Q.frac (Z.ofNat 1555) 7)) (sumH (R.ofQ (qn 172)) (zsT3 Ls) 22) :=
  R.le_trans (R.ofQ_le qsumHT3) (lsumH_ge (qn 172) 22 (zsT3 Ls) (fun i => bzT3 i * invSucc 1) (fun i hi => (imT3 Ls hi).2))

/-- **The window zeros exist** as a family of located zeros. -/
theorem lzsT3 : Nonempty (∀ i, i < 22 → LZ (azT3 i) (bzT3 i)) := by
  obtain ⟨⟨γ0, h0a, h0b, h0c⟩, ⟨γ1, h1a, h1b, h1c⟩, ⟨γ2, h2a, h2b, h2c⟩, ⟨γ3, h3a, h3b, h3c⟩, ⟨γ4, h4a, h4b, h4c⟩, ⟨γ5, h5a, h5b, h5c⟩, ⟨γ6, h6a, h6b, h6c⟩, ⟨γ7, h7a, h7b, h7c⟩, ⟨γ8, h8a, h8b, h8c⟩, ⟨γ9, h9a, h9b, h9c⟩, ⟨γ10, h10a, h10b, h10c⟩, ⟨γ11, h11a, h11b, h11c⟩, ⟨γ12, h12a, h12b, h12c⟩, ⟨γ13, h13a, h13b, h13c⟩, ⟨γ14, h14a, h14b, h14c⟩, ⟨γ15, h15a, h15b, h15c⟩, ⟨γ16, h16a, h16b, h16c⟩, ⟨γ17, h17a, h17b, h17c⟩, ⟨γ18, h18a, h18b, h18c⟩, ⟨γ19, h19a, h19b, h19c⟩, ⟨γ20, h20a, h20b, h20c⟩, ⟨γ21, h21a, h21b, h21c⟩⟩ := zeros_win_344
  exact ⟨fun i hi => match i, hi with
    | 0, _ => ⟨γ0, h0a, h0b, h0c⟩
    | 1, _ => ⟨γ1, h1a, h1b, h1c⟩
    | 2, _ => ⟨γ2, h2a, h2b, h2c⟩
    | 3, _ => ⟨γ3, h3a, h3b, h3c⟩
    | 4, _ => ⟨γ4, h4a, h4b, h4c⟩
    | 5, _ => ⟨γ5, h5a, h5b, h5c⟩
    | 6, _ => ⟨γ6, h6a, h6b, h6c⟩
    | 7, _ => ⟨γ7, h7a, h7b, h7c⟩
    | 8, _ => ⟨γ8, h8a, h8b, h8c⟩
    | 9, _ => ⟨γ9, h9a, h9b, h9c⟩
    | 10, _ => ⟨γ10, h10a, h10b, h10c⟩
    | 11, _ => ⟨γ11, h11a, h11b, h11c⟩
    | 12, _ => ⟨γ12, h12a, h12b, h12c⟩
    | 13, _ => ⟨γ13, h13a, h13b, h13c⟩
    | 14, _ => ⟨γ14, h14a, h14b, h14c⟩
    | 15, _ => ⟨γ15, h15a, h15b, h15c⟩
    | 16, _ => ⟨γ16, h16a, h16b, h16c⟩
    | 17, _ => ⟨γ17, h17a, h17b, h17c⟩
    | 18, _ => ⟨γ18, h18a, h18b, h18c⟩
    | 19, _ => ⟨γ19, h19a, h19b, h19c⟩
    | 20, _ => ⟨γ20, h20a, h20b, h20c⟩
    | 21, _ => ⟨γ21, h21a, h21b, h21c⟩
    | k + 22, h => absurd h (fun h' => Nat.lt_irrefl 22 (Nat.lt_of_le_of_lt (Nat.le_add_left 22 k) h'))⟩

end C

end TDLean.PureReal
