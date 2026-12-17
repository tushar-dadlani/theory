/-
  TDLean.Constructive.CxBacklund2 -- **Backlund's piece bound at any height and any centre**, for the
  horizontal sides of the `N(T)` contour.

  `Cx.backlund_piece` needs `T ≥ 2` and a centre `x₀ ∈ [1/2, 2]`. Here `T ≥ 2` or `T ≤ −2`
  (`|Im s| ≥ 1` on the box either way, `Cx.box_im_one`) and `1/2 ≤ x₀ ≤ S` with `|T| ≤ S`: the boxes lie in
  `CDom 3 (2S + 1) 0` (`Cx.seg_box2`), the piece rectangles in `[−(S+1), S+1]²` (`Cx.zrect_bd2`), and each piece
  carries a change of argument of `ζ` at most `(L + 2)π`, `L = O(log S + log c)` (**`Cx.backlund_piece2`**) --
  so pieces can cover the whole side `[1/2, 2x₂] ± iT`, top and bottom.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZetaRight
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem box_hi {x : R} {c w : Q} (h : R.Le (R.abs (x + -R.ofQ c)) (R.ofQ w)) : R.Le x (R.ofQ (c + w)) :=
  R.le_trans (R.le_of_eqv (RE.eqv [x] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.const c))) (.const c))
    fun v => by qringc)) (R.le_trans (R.add_le_add (R.le_trans (R.le_abs_self' _) h) (R.le_refl _))
      (R.le_of_eqv (RE.eqv [] (e1 := .add (.const w) (.const c)) (e2 := .const (c + w)) fun v => by qringc)))

/-- `|Im s| ≥ 1` on the box at height `T ≥ 2` or `T ≤ −2`. -/
theorem box_im_one {x0 T : Q} (hT : Q.Le (mq 2) T ∨ Q.Le (mq 2) (-T)) {s : Cx} (hs : Box x0 T (invSucc 3) s) :
    R.Le (R.ofQ 1) (R.abs s.im) := by
  rcases hT with hT | hT
  · exact R.le_trans (R.le_trans (q_one_lo hT) (box_lo hs.2)) (R.le_abs_self' _)
  · refine R.le_trans (q_one_lo hT) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-T + -invSucc 3))
      (e2 := .neg (.const (T + invSucc 3))) fun v => by qringc)) (R.le_trans (R.neg_le_neg (box_hi hs.2)) (R.neg_le_abs _)))

theorem mq_le_succ (S : Nat) : Q.Le (mq S) (mq (S + 1)) := ofInt_le (Int.ofNat_le.mpr (Nat.le_succ _))

theorem mq_add_one_le (S : Nat) : Q.Le (mq S + 1) (mq (S + 1)) := by
  unfold Q.Le mq ofInt; simp only [add_num, add_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
  push_cast; omega

/-- The strip, disk and pole conditions on the boxes, any height `|T| ≥ 2`, any centre `1/2 ≤ x₀ ≤ S`. -/
theorem seg_box2 {T x0 : Q} {ST : Nat} (hT : Q.Le (mq 2) T ∨ Q.Le (mq 2) (-T)) (hTS : Q.Le (Q.abs T) (mq ST))
    (hx1 : Q.Le (invSucc 1) x0) (hx2 : Q.Le x0 (mq ST)) (s : Cx) (hs : Box x0 T (invSucc 3) s) :
    CDom 3 (ST + ST + 1) 0 s ∧ R.Le (R.ofQ 1) (R.abs s.im) := by
  have him := box_im_one hT hs
  have hx0 : Q.Le (Q.abs x0) (mq ST) := abs_le_of_01 (Q.le_trans (invSucc_nonneg 1) hx1) hx2
  have hc : R.Le (norm (ctr x0 T)) (R.ofQ (mq ST) + R.ofQ (mq ST)) :=
    R.add_le_add (R.le_trans (R.le_of_eqv (R.abs_ofQ_eqv _)) (R.ofQ_le hx0)) (R.le_trans (R.le_of_eqv (R.abs_ofQ_eqv _)) (R.ofQ_le hTS))
  have hd : R.Le (norm (s + -ctr x0 T)) (R.ofQ (invSucc 3) + R.ofQ (invSucc 3)) := R.add_le_add hs.1 hs.2
  have le1 : Q.Le (invSucc 3 + invSucc 3 + mq ST + mq ST) (mq (ST + ST + 1)) := by
    unfold Q.Le invSucc mq ofInt; simp only [add_num, add_den]; push_cast; omega
  have hn : R.Le (norm s) (R.ofQ (mq (ST + ST + 1))) :=
    R.le_trans (R.le_of_eqv (norm_respects (bk3 s (ctr x0 T)))) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add hd hc)
      (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.add (.const (invSucc 3)) (.const (invSucc 3))) (.add (.const (mq ST)) (.const (mq ST))))
        (e2 := .const (invSucc 3 + invSucc 3 + mq ST + mq ST)) fun v => by qringc)) (R.ofQ_le le1))))
  have hp : R.Le (R.ofQ (invSucc 0)) (norm (s + -ofR (R.ofQ 1))) :=
    R.le_trans (R.ofQ_le (show Q.Le (invSucc 0) 1 by unfold Q.Le invSucc; decide)) (R.le_trans him
      (R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [s.im] (e1 := .var 0) (e2 := .add (.var 0) (.neg (.const 0)))
        fun v => by qringc))) (abs_im_le _)))
  exact ⟨⟨⟨R.le_trans (q_quarter_lo hx1) (box_lo hs.1), hn⟩, hp⟩, him⟩

/-- The piece rectangles lie in `[−(S+1), S+1]²`. -/
theorem zrect_bd2 {T x0 : Q} {ST : Nat} (hTS : Q.Le (Q.abs T) (mq ST))
    (hx1 : Q.Le (invSucc 1) x0) (hx2 : Q.Le x0 (mq ST)) : (zrect x0 T 15).Bd (ST + 1) := by
  have hpd0 := Q.le_of_lt (pd_pos 15)
  have hpd1 : Q.Le (pd 15) 1 := invSucc_le_one _
  have hpdx : Q.Le (pd 15) x0 := Q.le_trans (invSucc_anti (by omega)) hx1
  have hpa : Q.Le (Q.abs (pd 15)) 1 := Q.le_of_eqv_of_le (Q.eqv_symm (Q.abs_of_nonneg hpd0)) hpd1
  exact ⟨abs_le_of_01 (Q.sub_nonneg' hpdx) (Q.le_trans (Q.sub_le_nn hpd0) (Q.le_trans hx2 (mq_le_succ _))),
    abs_le_of_01 (Q.le_trans (Q.le_trans (invSucc_nonneg 1) hx1) (Q.le_add_of_nonneg_right hpd0))
      (Q.le_trans (Q.add_le_add hx2 hpd1) (mq_add_one_le _)),
    Q.le_trans hTS (mq_le_succ _),
    Q.le_trans (Q.abs_add_le _ _) (Q.le_trans (Q.add_le_add hTS hpa) (mq_add_one_le _))⟩

/-- The disk-bound index of `ζ` on `‖s‖ ≤ 2S + 1`. -/
abbrev zN02 (ST : Nat) : Nat := (2 * Kb1 (ST + ST + 1) * (3 + 1) + 1) ^ (3 + 1) + (ST + ST + 1)

/-- **Backlund's bound for `ζ`, one piece, any height `|T| ≥ 2` and centre `1/2 ≤ x₀ ≤ S`.** -/
theorem backlund_piece2 {T x0 : Q} {ST c : Nat} (hT : Q.Le (mq 2) T ∨ Q.Le (mq 2) (-T)) (hTS : Q.Le (Q.abs T) (mq ST))
    (hx1 : Q.Le (invSucc 1) x0) (hx2 : Q.Le x0 (mq ST))
    (hlow : ∀ t, R.Le (R.ofQ (invSucc c)) (norm (zT (invSucc_nonneg 3) (fun s hs => (seg_box2 hT hTS hx1 hx2 s hs).1)
      (hp T (x0 + -pd 15) (x0 + pd 15) t)))) :
    R.Le (R.abs (intI _ (sideU (zetaHolo (invSucc_nonneg 3) (fun s hs => (seg_box2 hT hTS hx1 hx2 s hs).1) hDB15) hlow
      (ST + 1)).2 (zrect_bd2 hTS hx1 hx2).x1 (zrect_bd2 hTS hx1 hx2).x2).im)
      (R.ofQ (mq (zLg 15 (zN02 ST) c + 2)) * (R.piHalf + R.piHalf)) :=
  zeta_piece (invSucc_nonneg 3) (fun s hs => (seg_box2 hT hTS hx1 hx2 s hs).1) (fun s hs => (seg_box2 hT hTS hx1 hx2 s hs).2)
    hDB15 (N0 := zN02 ST) (Nat.le_add_left _ _)
    (by show _ ≤ (2 * Kb1 (ST + ST + 1) * (3 + 1) + 1) ^ (3 + 1) + (ST + ST + 1) + 1; omega)
    (zrect_bd2 hTS hx1 hx2) (by omega) hlow

-- (core `push_cast` needs a deeper recursion limit here than with Mathlib)
set_option maxRecDepth 8192 in
/-- The centres `xᵢ = 1/2 + (2i+1)/256` stay in `[1/2, S]` while `2i + 129 ≤ 256 S`. -/
theorem xc_ok2 {i ST : Nat} (h : 2 * i + 1 + 128 ≤ 256 * ST) : Q.Le (invSucc 1) (xc i) ∧ Q.Le (xc i) (mq ST) := by
  refine ⟨Q.le_add_of_nonneg_right (Q.mul_nonneg (ofInt_nonneg _) (Q.le_of_lt (pd_pos 15))), ?_⟩
  unfold xc pd Q.Le mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]; push_cast; omega

/-- The right end of the first `n` pieces: `xₙ + d = 1/2 + (n+1)/128`. -/
theorem xc_end (n : Nat) : Q.Eqv (xc n + pd 15) (invSucc 1 + mq (n + 1) * qr 1 127) := by
  unfold xc pd qr Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]; first | iring | (push_cast; iring)

end Cx

end TDLean.Constructive
