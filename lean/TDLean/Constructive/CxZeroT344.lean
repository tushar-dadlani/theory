/-
  TDLean.Constructive.CxZeroT344 -- **the twenty-two zeros of `ξ` with `308 < t < 344` as located data on Turing's
  rectangle** `rT344 = [−95/2, 48] × [154, 172]` (`w = s/2`) (W739).

  The zeros of `zeros_win_344` become `ZPt rT344 173` (`lzPtT3`, centre `¼ + i(a + b)/4`, `δ = 3/16`, margins `¼`; one
  `decide` for all side conditions, `condT3_all`), pairwise `1/8` apart in `w` (`hapT3`, `apart_of_im_gapE`), with
  `Σ (172 − Im zᵢ) ≥ 1555/8` (`sumHT3_lo`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZeroT235
import TDLean.Constructive.CxZeroList308

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

set_option linter.style.longLine false
set_option maxRecDepth 20000

/-- **Turing's rectangle** `[−95/2, 48] × [154, 172]` in `w = s/2` (`s`-heights `308`, `344`). -/
def rT344 : Rct := ⟨⟨-95, 2, by decide⟩, (48 : Q), (154 : Q), (172 : Q), by decide, by decide⟩

theorem rT344_bd : rT344.Bd 173 := ⟨by decide, by decide, by decide, by decide⟩

/-- The left ends of the twenty-two intervals (in `t`). -/
def azT3 : Nat → Q
  | 0 => tCxRSH310
  | 1 => tCxRSH311
  | 2 => tCxRSH31225
  | 3 => tCxRSH31375
  | 4 => tCxRSH31525
  | 5 => tCxRSH3175
  | 6 => tCxRSH31875
  | 7 => tCxRSH321
  | 8 => tCxRSH322
  | 9 => tCxRSH32325
  | 10 => tCxRSH32475
  | 11 => tCxRSH32725
  | 12 => tCxRSH32875
  | 13 => tCxRSH32975
  | 14 => tCxRSH33125
  | 15 => tCxRSH3335
  | 16 => tCxRSH334
  | 17 => tCxRSH33675
  | 18 => tCxRSH33825
  | 19 => tCxRSH33975
  | 20 => tCxRSH34075
  | 21 => tCxRSH342
  | _ => 0

/-- The right ends. -/
def bzT3 : Nat → Q
  | 0 => tCxRSH31025
  | 1 => tCxRSH31125
  | 2 => tCxRSH3125
  | 3 => tCxRSH31425
  | 4 => tCxRSH31575
  | 5 => tCxRSH318
  | 6 => tCxRSH319
  | 7 => tCxRSH32125
  | 8 => tCxRSH32225
  | 9 => tCxRSH32375
  | 10 => tCxRSH325
  | 11 => tCxRSH3275
  | 12 => tCxRSH32925
  | 13 => tCxRSH33025
  | 14 => tCxRSH33175
  | 15 => tCxRSH33375
  | 16 => tCxRSH3345
  | 17 => tCxRSH337
  | 18 => tCxRSH3385
  | 19 => tCxRSH340
  | 20 => tCxRSH34125
  | 21 => tCxRSH34225
  | _ => 0

def condT3 (a b : Q) : Bool :=
  decide (Q.Le (mq 154) (a * invSucc 1)) && decide (Q.Le (b * invSucc 1) (172 : Q)) &&
  decide (Q.Le ((b + -a) * invSucc 3) ⟨3, 16, by decide⟩) && decide (Q.Le (Q.abs ((a + b) * invSucc 3)) (mq 173)) &&
  decide (Q.Lt rT344.y1 ((a + b) * invSucc 3 + -invSucc 3)) && decide (Q.Lt ((a + b) * invSucc 3 + invSucc 3) rT344.y2)

theorem condT3_all : ∀ i, i < 22 → condT3 (azT3 i) (bzT3 i) = true := by decide +kernel

theorem in_rT3 {z : Cx} (hre : z.re = R.ofQ (invSucc 3)) (h1 : R.Le (R.ofQ (mq 154)) z.im) (h2 : R.Le z.im (R.ofQ (172 : Q))) :
    rT344.In z :=
  ⟨⟨hre ▸ R.ofQ_le (by decide), hre ▸ R.ofQ_le (by decide)⟩,
   ⟨R.le_trans (R.ofQ_le (by decide)) h1, R.le_trans h2 (R.ofQ_le (by decide))⟩⟩

/-- The `ZPt` of a located zero on `rT344`. -/
def lzPtT3 {a b : Q} (L : LZ a b) (h : condT3 a b = true) : ZPt rT344 173 :=
  have c := h
  have c' : ((((Q.Le (mq 154) (a * invSucc 1) ∧ Q.Le (b * invSucc 1) (172 : Q)) ∧ Q.Le ((b + -a) * invSucc 3) ⟨3, 16, by decide⟩) ∧
      Q.Le (Q.abs ((a + b) * invSucc 3)) (mq 173)) ∧ Q.Lt rT344.y1 ((a + b) * invSucc 3 + -invSucc 3)) ∧
      Q.Lt ((a + b) * invSucc 3 + invSucc 3) rT344.y2 := by
    simp only [condT3, Bool.and_eq_true, decide_eq_true_eq] at c; exact c
  { z := wLine L.γ,
    hz := in_rT3 (lz_re L) (R.le_trans (R.ofQ_le c'.1.1.1.1.1) (lz_im_lo L)) (R.le_trans (lz_im_hi L) (R.ofQ_le c'.1.1.1.1.2)),
    px := invSucc 3, py := (a + b) * invSucc 3, E0 := 3, δ := ⟨3, 16, by decide⟩, c' := 15,
    hpx := by decide, hpy := c'.1.1.2, hx1 := by decide, hx2 := by decide, hy1 := c'.1.2, hy2 := c'.2,
    hδ := R.le_trans (R.add_le_add (R.le_of_eqv (R.eqv_trans (R.abs_respects (RE.eqv [] (e1 := .add (.const (invSucc 3))
      (.neg (.const (invSucc 3)))) (e2 := .const 0) fun _ => by simp only [RE.ev]; decide)) (R.abs_of_nonneg (R.le_refl _))))
      (im_dev (lz_im_lo L) (lz_im_hi L))) (R.le_trans (R.le_of_eqv (zero_addW _)) (R.ofQ_le c'.1.1.1.2)),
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
    R.Le (R.ofQ (invSucc 7)) (norm ((zsT3 Ls i).z + -(zsT3 Ls j).z)) := fun i j hi hj hij => by
  rcases keyT3 i hi j hj hij with h | h
  · exact apart_of_im_gapE (imT3 Ls hi).2 (imT3 Ls hj).1 h
  · exact R.le_of_le_of_eqv (apart_of_im_gapE (imT3 Ls hj).2 (imT3 Ls hi).1 h) (norm_sub_comm _ _)

theorem qsumHT3 : Q.Le (⟨1555, 8, by decide⟩ : Q) (qsumH (172 : Q) (fun i => bzT3 i * invSucc 1) 22) := by decide +kernel

/-- **`Σ (172 − Im zᵢ) ≥ 1555/8`** over the twenty-two zeros. -/
theorem sumHT3_lo (Ls : ∀ i, i < 22 → LZ (azT3 i) (bzT3 i)) :
    R.Le (R.ofQ ⟨1555, 8, by decide⟩) (sumH (R.ofQ (172 : Q)) (zsT3 Ls) 22) :=
  R.le_trans (R.ofQ_le qsumHT3) (sumH_ge (172 : Q) 22 (zsT3 Ls) (fun i => bzT3 i * invSucc 1) (fun i hi => (imT3 Ls hi).2))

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
    | k + 22, h => absurd h (by omega)⟩

end Cx

end TDLean.Constructive
