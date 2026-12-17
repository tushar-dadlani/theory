/-
  TDLean.Constructive.CxA2Fin -- **A2 at finite height: `|ξ(w)| ≥ c·δ` off the line below height 50, unconditionally.**

  Below height 51.5 RH is a theorem (`Cx.rh_upto_51`) and the twenty zeros of `ξ` in `r₅₁₅` are counted exactly
  (`Cx.count_515`). Dividing them out (`Cx.quot_ge`) leaves `ξ = Π(w − ρⱼ)·H` with `H` holomorphic and winding number
  `0`. Its lower bound on `∂r₅₁₅` is explicit (`|ξ| ≥ 1/(c₅₁₅+1)` there, `|Π(w − ρⱼ)| ≤ 53²⁰`), so the minimum-modulus
  argument (`Cx.low_inside`) bounds `|H|` below by an explicit rational at every interior point. The product is
  bounded below by `δ·(1/32)²⁰` whenever `|Re w − ¼| ≥ δ`: every factor is `≥ δ`, and since the zeros are `¼` apart
  at most one factor is below `1/16` (`Cx.a2f_prod_ge`, by cotransitivity, no decision on reals).

  **`Cx.xi_A2fin515`**: for every rational `0 ≤ δ ≤ 1/16` and every `w` with `δ ≤ |Re w − ¼|`, `−¼ ≤ Re w ≤ ¾`,
  `|Im w| ≤ 25` (in `s = 2w`: `|Im s| ≤ 50`), `|ξ(w)| ≥ a2fC·δ`, with `a2fC` a closed rational (`Cx.a2fC`): A2 uniform as
  `δ → 0`, at finite height, with no hypothesis. The constant is explicit but astronomically small (it contains
  `c₅₁₅ = 2048·(GLA 52 + 1)` and `53²⁰`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRH51
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

namespace Cx

/-! ## Distances and products in `r₅₁₅` -/

/-- Two points of `r₅₁₅` are at distance `≤ 53` (`3/2 + 103/2`). -/
theorem a2f_dist {z w : Cx} (hz : r515.In z) (hw : r515.In w) : R.Le (norm (z + -w)) (R.ofQ (mq 53)) := by
  have hx : R.Le (R.abs (z.re + -w.re)) (R.ofQ (r515.x2 + -r515.x1)) := by
    refine R.abs_le_of_both ?_ ?_
    · exact R.le_of_le_of_eqv (R.add_le_add hz.1.2 (R.neg_le_neg hw.1.1))
        (R.eqv_trans (R.add_respects (R.eqv_refl _) (negq _)) R.ofQ_add)
    · refine R.le_of_eqv_of_le (RE.eqv [z.re, w.re] (e1 := .neg (.add (.var 0) (.neg (.var 1))))
        (e2 := .add (.var 1) (.neg (.var 0))) fun v => by qringc) ?_
      exact R.le_of_le_of_eqv (R.add_le_add hw.1.2 (R.neg_le_neg hz.1.1))
        (R.eqv_trans (R.add_respects (R.eqv_refl _) (negq _)) R.ofQ_add)
  have hy : R.Le (R.abs (z.im + -w.im)) (R.ofQ (r515.y2 + -r515.y1)) := by
    refine R.abs_le_of_both ?_ ?_
    · exact R.le_of_le_of_eqv (R.add_le_add hz.2.2 (R.neg_le_neg hw.2.1))
        (R.eqv_trans (R.add_respects (R.eqv_refl _) (negq _)) R.ofQ_add)
    · refine R.le_of_eqv_of_le (RE.eqv [z.im, w.im] (e1 := .neg (.add (.var 0) (.neg (.var 1))))
        (e2 := .add (.var 1) (.neg (.var 0))) fun v => by qringc) ?_
      exact R.le_of_le_of_eqv (R.add_le_add hw.2.2 (R.neg_le_neg hz.2.1))
        (R.eqv_trans (R.add_respects (R.eqv_refl _) (negq _)) R.ofQ_add)
  show R.Le (R.abs (z.re + -w.re) + R.abs (z.im + -w.im)) _
  exact R.le_trans (R.add_le_add hx hy) (R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le (by decide)))

theorem a2f_mq_pow (n : Nat) : Q.Eqv (mq 53 * mq (53 ^ n)) (mq (53 ^ (n + 1))) := by
  unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring

/-- `|Π(z − w)| ≤ 53^|l|` for `z` and all `w ∈ l` in `r₅₁₅`. -/
theorem a2f_prod_le : ∀ (l : List Cx) (z : Cx), r515.In z → (∀ w, w ∈ l → r515.In w) →
    R.Le (norm (prodZ l z)) (R.ofQ (mq (53 ^ l.length)))
  | [], _, _, _ => R.le_of_eqv_of_le norm_ofR_one (R.ofQ_le (Q.le_of_eqv one_mq))
  | w :: l, z, hz, hl => by
    have ih := a2f_prod_le l z hz (fun w' hw' => hl w' (List.mem_cons_of_mem w hw'))
    have hw := a2f_dist hz (hl w (List.mem_cons.2 (Or.inl rfl)))
    refine R.le_trans (norm_mul_le (z + -w) (prodZ l z)) ?_
    refine R.le_trans (rmul_le2 hw ih (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)) ?_
    exact R.le_of_eqv (R.eqv_trans (ofQ_mulW _ _) (R.ofQ_eqv (a2f_mq_pow l.length)))

/-! ## The lower bound of the quotient on the boundary -/

/-- `mq P` is bounded below by `1` (for `P ≥ 1`). -/
def a2f_pb (P : Nat) (hP : 1 ≤ P) : R.PosBound (R.ofQ (mq P)) where
  K := 0
  c := 0
  bound _ _ := by
    show Q.Le (invSucc 0) (mq P)
    unfold Q.Le invSucc mq ofInt; simp only; push_cast; omega

theorem a2f_qle (c P : Nat) : Q.Le (mq P * invSucc ((c + 1) * P)) (invSucc c) := by
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast
  rw [show (P : Int) * 1 * ((c : Int) + 1) = ((c : Int) + 1) * (P : Int) from by iring,
    show (1 : Int) * (1 * (((c : Int) + 1) * (P : Int) + 1)) = ((c : Int) + 1) * (P : Int) + 1 from by iring]
  exact Int.le_add_of_nonneg_right (by decide)

/-- Cancelling a positive factor (as `Cx.R.le_of_mul_le_mul_pos` of `CxThetaDeriv`). -/
theorem a2f_le_of_mul_pos {E P Q : R} (hE : R.PosBound E) (h : R.Le (E * P) (E * Q)) : R.Le P Q := by
  have hi := R.inv_nonneg E hE
  have h1 := R.mul_le_mul_left' hi h
  have e : ∀ X : R, R.Eqv (R.inv E hE * (E * X)) X := fun X =>
    R.eqv_trans (RE.eqv [R.inv E hE, E, X] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.mul (.var 1) (.var 0)) (.var 2))
      fun v => by qringc) (R.eqv_trans (R.mul_respects (R.mul_inv E hE) (R.eqv_refl _))
      (RE.eqv [X] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qringc))
  exact R.le_of_eqv_of_le (R.eqv_symm (e P)) (R.le_of_le_of_eqv h1 (e Q))

/-- `1/(c+1) ≤ P·h` gives `1/((c+1)P + 1) ≤ h`. -/
theorem a2f_cancel {c P : Nat} (hP : 1 ≤ P) {h : R} (H : R.Le (R.ofQ (invSucc c)) (R.ofQ (mq P) * h)) :
    R.Le (R.ofQ (invSucc ((c + 1) * P))) h :=
  a2f_le_of_mul_pos (a2f_pb P hP)
    (R.le_trans (R.le_of_eqv_of_le (ofQ_mulW _ _) (R.ofQ_le (a2f_qle c P))) H)

/-- The index of the quotient's boundary bound: `|H| ≥ 1/(a2fK c + 1)` on `∂r₅₁₅` when `|ξ| ≥ 1/(c+1)` there. -/
def a2fK (c : Nat) : Nat := (c + 1) * 53 ^ 20

theorem a2f_P1 : 1 ≤ 53 ^ 20 := by decide

theorem a2f_low_pt {H : Cx → Cx} {l : List Cx} (hl : ∀ w, w ∈ l → r515.In w) (hlen : l.length = 20)
    (hfac : ∀ z, r515.In z → Eqv (Xi z) (prodZ l z * H z)) {z : Cx} (hz : r515.In z)
    {c : Nat} (hX : R.Le (R.ofQ (invSucc c)) (norm (Xi z))) :
    R.Le (R.ofQ (invSucc (a2fK c))) (norm (H z)) := by
  show R.Le (R.ofQ (invSucc ((c + 1) * 53 ^ 20))) _
  refine a2f_cancel a2f_P1 (R.le_trans hX ?_)
  refine R.le_of_eqv_of_le (norm_respects (hfac z hz)) (R.le_trans (norm_mul_le _ _) ?_)
  have hp := a2f_prod_le l z hz hl
  rw [hlen] at hp
  exact R.mul_le_mul_nonneg hp (norm_nonneg _)

theorem a2f_lowH {H : Cx → Cx} {l : List Cx} (hl : ∀ w, w ∈ l → r515.In w) (hlen : l.length = 20)
    (hfac : ∀ z, r515.In z → Eqv (Xi z) (prodZ l z * H z)) {c : Nat} (hlow : BdLowF r515 Xi c) :
    BdLowF r515 H (a2fK c) := fun t =>
  ⟨a2f_low_pt hl hlen hfac (hp_in r515 (Q.le_refl _) (Q.le_of_lt r515.hy) t) (hlow t).1,
   a2f_low_pt hl hlen hfac (hp_in r515 (Q.le_of_lt r515.hy) (Q.le_refl _) t) (hlow t).2.1,
   a2f_low_pt hl hlen hfac (vp_in r515 (Q.le_refl _) (Q.le_of_lt r515.hx) t) (hlow t).2.2.1,
   a2f_low_pt hl hlen hfac (vp_in r515 (Q.le_of_lt r515.hx) (Q.le_refl _) t) (hlow t).2.2.2⟩

/-! ## The product is `≥ δ·(1/32)ⁿ` off the line -/

/-- `½ · 1/16`. -/
abbrev a2fa : Q := invSucc 1 * invSucc 15

/-- `x ≤ f`, `y ≤ P`, `½·f·P ≤ N`, `t ≤ ½·x·y` give `t ≤ N`. -/
theorem a2f_step {f P N : R} {x y t : Q} (hf : R.Le (R.ofQ x) f) (hP : R.Le (R.ofQ y) P) (hx : Q.Le 0 x)
    (hy : Q.Le 0 y) (hN : R.Le (R.ofQ (invSucc 1) * (f * P)) N) (ht : Q.Le t (invSucc 1 * (x * y))) :
    R.Le (R.ofQ t) N := by
  refine R.le_trans (R.ofQ_le ht) (R.le_trans ?_ hN)
  refine R.le_of_eqv_of_le (R.eqv_symm (R.eqv_trans (R.mul_respects (R.eqv_refl _) (ofQ_mulW x y)) (ofQ_mulW _ _))) ?_
  exact R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1))
    (rmul_le2 hf hP (R.le_trans (R.ofQ_le hx) hf) (R.ofQ_le hy))

theorem a2f_qAA (y : Q) : Q.Eqv (y * a2fa) (invSucc 1 * (invSucc 15 * y)) := by
  unfold a2fa Q.Eqv invSucc; simp only [mul_num, mul_den]; push_cast; iring

theorem a2f_qBB (δ y : Q) : Q.Eqv (δ * (y * a2fa)) (invSucc 1 * (invSucc 15 * (δ * y))) := by
  unfold a2fa Q.Eqv invSucc; simp only [mul_num, mul_den]; push_cast; iring

theorem a2f_qcomm (a b : Q) : Q.Eqv (a * b) (b * a) := by
  unfold Q.Eqv; simp only [mul_num, mul_den]; push_cast; iring

theorem a2f_qAB {δ y : Q} (hδ : Q.Le 0 δ) (hy : Q.Le 0 y) : Q.Le (δ * (y * a2fa)) (invSucc 1 * (δ * y)) := by
  have e1 : Q.Eqv (δ * (y * a2fa)) ((δ * y) * a2fa) := by
    unfold Q.Eqv; simp only [mul_num, mul_den]; push_cast; iring
  have h : Q.Le ((δ * y) * a2fa) ((δ * y) * invSucc 1) :=
    Q.mul_le_mul_left' (Q.mul_nonneg hδ hy) (show Q.Le a2fa (invSucc 1) by decide)
  exact Q.le_trans (Q.le_of_eqv e1) (Q.le_trans h (Q.le_of_eqv (a2f_qcomm _ _)))

theorem a2f_qa_nn : Q.Le 0 a2fa := Q.mul_nonneg (invSucc_nonneg 1) (invSucc_nonneg 15)

theorem a2f_qpw_nn (n : Nat) : Q.Le 0 (Constructive.qpw a2fa n) := qpw_nonneg' a2f_qa_nn n

/-- `|z₀ − zⱼ| ≥ ¼` and `|w − zⱼ| ≤ 1/8` give `|w − z₀| ≥ 1/16`. -/
theorem a2f_far {w z0 zj : Cx} (hs : R.Le (R.ofQ (invSucc 3)) (norm (z0 + -zj))) (hc : R.Le (norm (w + -zj)) (R.ofQ (invSucc 7))) :
    R.Le (R.ofQ (invSucc 15)) (norm (w + -z0)) := by
  have tri : R.Le (norm (z0 + -zj)) (norm (w + -z0) + norm (w + -zj)) := by
    refine R.le_trans (R.le_of_eqv (norm_respects (show Eqv (z0 + -zj) ((z0 + -w) + (w + -zj)) from
      ⟨RE.eqv [z0.re, zj.re, w.re] (e1 := .add (.var 0) (.neg (.var 1)))
        (e2 := .add (.add (.var 0) (.neg (.var 2))) (.add (.var 2) (.neg (.var 1)))) fun v => by qringc,
       RE.eqv [z0.im, zj.im, w.im] (e1 := .add (.var 0) (.neg (.var 1)))
        (e2 := .add (.add (.var 0) (.neg (.var 2))) (.add (.var 2) (.neg (.var 1)))) fun v => by qringc⟩))) ?_
    exact R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_of_eqv (norm_sub_comm _ _)) (R.le_refl _))
  have h2 : R.Le (R.ofQ (invSucc 3)) (norm (w + -z0) + R.ofQ (invSucc 7)) :=
    R.le_trans hs (R.le_trans tri (R.add_le_add (R.le_refl _) hc))
  refine R.le_of_add_le_add_r (Y := R.ofQ (invSucc 7)) (R.le_trans ?_ h2)
  exact R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le (by decide))

/-- **The product off the line**: either `|Π| ≥ (1/32)ⁿ`, or `|Π| ≥ δ(1/32)ⁿ` and some zero is within `1/8`. -/
theorem a2f_prod_ge {r : Rct} {M : Nat} (w : Cx) {δ : Q} (hδ0 : Q.Le 0 δ) (hδ1 : Q.Le δ (invSucc 15)) :
    ∀ (n : Nat) (zs : Nat → ZPt r M), (∀ i, i < n → R.Le (R.ofQ δ) (norm (w + -(zs i).z))) →
      (∀ i j, i < n → j < n → i ≠ j → R.Le (R.ofQ (invSucc 3)) (norm ((zs i).z + -(zs j).z))) →
      R.Le (R.ofQ (Constructive.qpw a2fa n)) (norm (prodZ (ptsList zs n) w)) ∨
      (R.Le (R.ofQ (δ * Constructive.qpw a2fa n)) (norm (prodZ (ptsList zs n) w)) ∧
        ∃ i, i < n ∧ R.Le (norm (w + -(zs i).z)) (R.ofQ (invSucc 7)))
  | 0, _, _, _ => Or.inl (R.le_of_le_of_eqv (R.le_refl _) (R.eqv_symm norm_ofR_one))
  | n + 1, zs, hd, hs => by
    have ih := a2f_prod_ge w hδ0 hδ1 n (fun i => zs (i + 1)) (fun i hi => hd (i + 1) (by omega))
      (fun i j hi hj hij => hs (i + 1) (j + 1) (by omega) (by omega) (fun h => hij (Nat.succ.inj h)))
    have hN := norm_mul_ge (w + -(zs 0).z) (prodZ (ptsList (fun i => zs (i + 1)) n) w)
    have hnn : ∀ n, Q.Le 0 (δ * Constructive.qpw a2fa n) := fun n => Q.mul_nonneg hδ0 (a2f_qpw_nn n)
    show R.Le _ (norm ((w + -(zs 0).z) * prodZ (ptsList (fun i => zs (i + 1)) n) w)) ∨
      (R.Le _ (norm ((w + -(zs 0).z) * prodZ (ptsList (fun i => zs (i + 1)) n) w)) ∧ _)
    rcases ih with hA | ⟨hB, i, hi, hc⟩
    · rcases (ltQ_margin 7).cotrans (norm (w + -(zs 0).z)) with h | h
      · exact Or.inl (a2f_step (R.le_of_lt h) hA (invSucc_nonneg 15) (a2f_qpw_nn n) hN (Q.le_of_eqv (a2f_qAA _)))
      · exact Or.inr ⟨a2f_step (hd 0 (Nat.succ_pos n)) hA hδ0 (a2f_qpw_nn n) hN (a2f_qAB hδ0 (a2f_qpw_nn n)),
          0, Nat.succ_pos n, R.le_of_lt h⟩
    · have hf := a2f_far (hs 0 (i + 1) (Nat.succ_pos n) (by omega) (by omega)) hc
      exact Or.inr ⟨a2f_step hf hB (invSucc_nonneg 15) (hnn n) hN (Q.le_of_eqv (a2f_qBB _ _)),
        i + 1, by omega, hc⟩

theorem a2f_prod_ge' {r : Rct} {M : Nat} (w : Cx) {δ : Q} (hδ0 : Q.Le 0 δ) (hδ1 : Q.Le δ (invSucc 15)) (n : Nat)
    (zs : Nat → ZPt r M) (hd : ∀ i, i < n → R.Le (R.ofQ δ) (norm (w + -(zs i).z)))
    (hs : ∀ i j, i < n → j < n → i ≠ j → R.Le (R.ofQ (invSucc 3)) (norm ((zs i).z + -(zs j).z))) :
    R.Le (R.ofQ (δ * Constructive.qpw a2fa n)) (norm (prodZ (ptsList zs n) w)) := by
  rcases a2f_prod_ge w hδ0 hδ1 n zs hd hs with hA | ⟨hB, _⟩
  · refine R.le_trans (R.ofQ_le ?_) hA
    have h1 : Q.Le δ 1 := Q.le_trans hδ1 (invSucc_le_one _)
    exact Q.le_trans (Q.le_of_eqv (a2f_qcomm _ _))
      (Q.le_trans (Q.mul_le_mul_left' (a2f_qpw_nn n) h1) (Q.le_of_eqv (Q.mul_one_eqv _)))
  · exact hB

/-! ## Interior points as `ZPt` -/

section Pt
variable {w : Cx} (hw : r515.In w) {μ' : Nat}
  (g : R.Le (R.ofQ r515.x1 + R.ofQ (invSucc μ')) w.re ∧ R.Le (w.re + R.ofQ (invSucc μ')) (R.ofQ r515.x2) ∧
    R.Le (R.ofQ r515.y1 + R.ofQ (invSucc μ')) w.im ∧ R.Le (w.im + R.ofQ (invSucc μ')) (R.ofQ r515.y2))

include hw g in
/-- The `ZPt` data of `w` from its four side gaps (as `Cx.ZPt.ofMargin`, with the gaps given). -/
def a2f_zpt : ZPt r515 26 :=
  have cx := readQ_close (in_re_abs r515_bd hw) (8 * μ' + 7)
  have cy := readQ_close (in_im_abs r515_bd hw) (8 * μ' + 7)
  have e4 : Q.Eqv (mq 4 * invSucc (8 * μ' + 7)) (invSucc (2 * μ' + 1)) := Q.eqv_symm (half_eq_4u μ')
  { z := w, hz := hw, px := readQ w.re (8 * μ' + 7) 26, py := readQ w.im (8 * μ' + 7) 26, E0 := 2 * μ' + 1,
    δ := invSucc (2 * (2 * μ' + 1) + 1), c' := 2 * (2 * μ' + 1) + 1,
    hpx := readQ_abs _ _ _, hpy := readQ_abs _ _ _,
    hx1 := Q.lt_of_lt_of_le (Q.margin_lt (u_pos μ') (read_lo_q g.1 cx))
      (Q.le_of_eqv (Q.add_respects (Q.eqv_refl _) (Q.neg_respects e4))),
    hx2 := Q.lt_of_le_of_lt (Q.le_of_eqv (Q.add_respects (Q.eqv_refl _) (Q.eqv_symm e4))) (Q.margin_lt' (u_pos μ') (read_hi_q g.2.1 cx)),
    hy1 := Q.lt_of_lt_of_le (Q.margin_lt (u_pos μ') (read_lo_q g.2.2.1 cy))
      (Q.le_of_eqv (Q.add_respects (Q.eqv_refl _) (Q.neg_respects e4))),
    hy2 := Q.lt_of_le_of_lt (Q.le_of_eqv (Q.add_respects (Q.eqv_refl _) (Q.eqv_symm e4))) (Q.margin_lt' (u_pos μ') (read_hi_q g.2.2.2 cy)),
    hδ := R.le_trans (R.add_le_add (R.le_of_eqv_of_le (R.abs_sub_comm' _ _) cx) (R.le_of_eqv_of_le (R.abs_sub_comm' _ _) cy))
      (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (u_double μ')))),
    hdc := Q.le_of_eqv (invSucc_double (2 * μ' + 1)) }

end Pt

/-! ## The theorem -/

theorem a2f_idx (a b : Nat) : 2 * (2 * a + 1) + 1 ≤ 2 * (2 * max a b + 1) + 1 := by omega
theorem a2f_idx' (a b : Nat) : 2 * (2 * b + 1) + 1 ≤ 2 * (2 * max a b + 1) + 1 := by omega

/-- **The constant**: `½ · (1/32)²⁰ · 1/(2(2·a2fK+1)+2)`. -/
abbrev a2fC (c : Nat) : Q := invSucc 1 * (Constructive.qpw a2fa 20 * invSucc (2 * (2 * a2fK c + 1) + 1))

theorem a2f_qfin (δ y u : Q) : Q.Eqv (invSucc 1 * ((δ * y) * u)) ((invSucc 1 * (y * u)) * δ) := by
  unfold Q.Eqv; simp only [mul_num, mul_den]; push_cast; iring

/-- **A2 at finite height, unconditionally**: for every rational `0 ≤ δ ≤ 1/16` and every `w` with
  `δ ≤ |Re w − ¼|`, `−¼ ≤ Re w ≤ ¾`, `|Im w| ≤ 25` (`s = 2w`: `|Im s| ≤ 50`, `−½ ≤ Re s ≤ 3/2`), `|ξ(w)| ≥ a2fC·δ`. -/
theorem xi_A2fin_gen {c : Nat} (hlow : BdLowF r515 Xi c)
    (hcount : Eqv (windI (xiHolo r515_bd) (2 * (2 * c + 1) + 1 + 1) r515_bd) (c2pi * ofR (R.ofQ (mq 20)))) {δ : Q} (hδ0 : Q.Le 0 δ) (hδ1 : Q.Le δ (invSucc 15)) {w : Cx}
    (hre : R.Le (R.ofQ δ) (R.abs (w.re + -R.ofQ (invSucc 3))))
    (hlo : R.Le (R.ofQ (-invSucc 3)) w.re) (hhi : R.Le w.re (R.ofQ (mq 3 * invSucc 3)))
    (him1 : R.Le (R.ofQ (-mq 25)) w.im) (him2 : R.Le w.im (R.ofQ (mq 25))) :
    R.Le (R.ofQ (a2fC c * δ)) (norm (Xi w)) := by
  obtain ⟨⟨γ1, h11, h12, h10⟩, ⟨γ2, h21, h22, h20⟩, ⟨γ3, h31, h32, h30⟩, ⟨γ4, h41, h42, h40⟩, ⟨γ5, h51, h52, h50⟩,
    ⟨γ6, h61, h62, h60⟩, ⟨γ7, h71, h72, h70⟩, ⟨γ8, h81, h82, h80⟩, ⟨γ9, h91, h92, h90⟩, ⟨γ10, h101, h102, h100⟩⟩ := ten_zeros_50
  let L1 : LZ t14 t15 := ⟨γ1, h11, h12, h10⟩
  let L2 : LZ t21 t22 := ⟨γ2, h21, h22, h20⟩
  let L3 : LZ t25 t26 := ⟨γ3, h31, h32, h30⟩
  let L4 : LZ t30 t31 := ⟨γ4, h41, h42, h40⟩
  let L5 : LZ t32 t33 := ⟨γ5, h51, h52, h50⟩
  let L6 : LZ t37 t38 := ⟨γ6, h61, h62, h60⟩
  let L7 : LZ t40 t41 := ⟨γ7, h71, h72, h70⟩
  let L8 : LZ t43 t44 := ⟨γ8, h81, h82, h80⟩
  let L9 : LZ t47 t485 := ⟨γ9, h91, h92, h90⟩
  let L10 : LZ t49 t50 := ⟨γ10, h101, h102, h100⟩
  have hw : r515.In w :=
    ⟨⟨R.le_trans (R.ofQ_le (by decide)) hlo, R.le_trans hhi (R.ofQ_le (by decide))⟩,
     ⟨R.le_trans (R.ofQ_le (by decide)) him1, R.le_trans him2 (R.ofQ_le (by decide))⟩⟩
  have g : R.Le (R.ofQ r515.x1 + R.ofQ (invSucc 3)) w.re ∧ R.Le (w.re + R.ofQ (invSucc 3)) (R.ofQ r515.x2) ∧
      R.Le (R.ofQ r515.y1 + R.ofQ (invSucc 3)) w.im ∧ R.Le (w.im + R.ofQ (invSucc 3)) (R.ofQ r515.y2) :=
    ⟨R.le_of_eqv_of_le R.ofQ_add (R.le_trans (R.ofQ_le (by decide)) hlo),
     R.le_trans (R.add_le_add hhi (R.le_refl _)) (R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le (by decide))),
     R.le_of_eqv_of_le R.ofQ_add (R.le_trans (R.ofQ_le (by decide)) him1),
     R.le_trans (R.add_le_add him2 (R.le_refl _)) (R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le (by decide)))⟩
  obtain ⟨H, H', hH, hHB, cH, hlowH, hfac, _, windH⟩ := quot_ge r515_bd (by decide) hin515 (A := 3) 1 20 (xiHolo r515_bd)
    (xiHolo (bigSq_bd (B0 := 1) (by decide) (by decide) _)) (zs20 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10)
    (h0s20 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10) (hap20 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10) hlow
  have hw0 : Eqv (windI hH (2 * (2 * cH + 1) + 1 + 1) r515_bd) (c2pi * ofR (R.ofQ (mq 0))) :=
    eqv_trans (cancel_add_alg (c2pi * ofR (R.ofQ (mq 20))) _) (eqv_trans (add_respects (eqv_trans (eqv_symm windH) hcount) (eqv_refl _))
      (eqv_trans (sub_self_zero _) (eqv_symm c2pi_mq0)))
  have hl : ∀ v, v ∈ ptsList (zs20 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10) 20 → r515.In v := fun v hv => by
    obtain ⟨i, _, rfl⟩ := mem_ptsList _ _ hv; exact (zs20 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 i).hz
  have hlowK : BdLowF r515 H (a2fK c) := a2f_lowH hl (ptsList_length _ _) hfac hlow
  have e1 := windI_mod hH (a2f_idx cH (a2fK c)) (Nat.le_refl _) r515_bd hlowH
  have e2 := windI_mod hH (a2f_idx' cH (a2fK c)) (Nat.le_refl _) r515_bd hlowK
  have hw0K : Eqv (windI hH (2 * (2 * a2fK c + 1) + 1 + 1) r515_bd) (c2pi * ofR (R.ofQ (mq 0))) :=
    eqv_trans (eqv_symm e2) (eqv_trans e1 hw0)
  have hHw := low_inside r515_bd (by decide) hin515 hH hHB hlowK hw0K (a2f_zpt hw g)
  have hd : ∀ i, i < 20 → R.Le (R.ofQ δ) (norm (w + -(zs20 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 i).z)) := fun j hj => by
    have e : (zs20 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 j).z.re = R.ofQ (invSucc 3) := re20 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 j hj
    refine R.le_trans hre (R.le_trans ?_ (abs_re_le (w + -(zs20 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 j).z)))
    show R.Le (R.abs (w.re + -R.ofQ (invSucc 3))) (R.abs (w.re + -(zs20 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 j).z.re))
    rw [e]; exact R.le_refl _
  have hP := a2f_prod_ge' w hδ0 hδ1 20 (zs20 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10) hd (hap20 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10)
  have hN := norm_mul_ge (prodZ (ptsList (zs20 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10) 20) w) (H w)
  refine R.le_trans (R.ofQ_le (Q.le_of_eqv (Q.eqv_symm (a2f_qfin δ (Constructive.qpw a2fa 20) (invSucc (2 * (2 * a2fK c + 1) + 1)))))) ?_
  exact a2f_step hP hHw (Q.mul_nonneg hδ0 (a2f_qpw_nn 20)) (invSucc_nonneg _)
    (R.le_trans hN (R.le_of_eqv (norm_respects (eqv_symm (hfac w hw))))) (Q.le_refl _)

/-- **A2 at finite height, unconditionally**: for every rational `0 ≤ δ ≤ 1/16` and every `w` with
  `δ ≤ |Re w − ¼|`, `−¼ ≤ Re w ≤ ¾`, `|Im w| ≤ 25` (`s = 2w`: `|Im s| ≤ 50`, `−½ ≤ Re s ≤ 3/2`),
  `|ξ(w)| ≥ C·δ` with `C = a2fC c₅₁₅` a closed rational. -/
theorem xi_A2fin515 {δ : Q} (hδ0 : Q.Le 0 δ) (hδ1 : Q.Le δ (invSucc 15)) {w : Cx}
    (hre : R.Le (R.ofQ δ) (R.abs (w.re + -R.ofQ (invSucc 3))))
    (hlo : R.Le (R.ofQ (-invSucc 3)) w.re) (hhi : R.Le w.re (R.ofQ (mq 3 * invSucc 3)))
    (him1 : R.Le (R.ofQ (-mq 25)) w.im) (him2 : R.Le w.im (R.ofQ (mq 25))) :
    R.Le (R.ofQ (a2fC (2048 * (GLA (26 + 26) + 1)) * δ)) (norm (Xi w)) :=
  xi_A2fin_gen low515 count_515 hδ0 hδ1 hre hlo hhi him1 him2

end Cx

end TDLean.Constructive
