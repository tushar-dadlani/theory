/-
  TDLean.Constructive.CxLiRHB -- **W1065: the damped Li contour on one wide rectangle, under RH**
  (move 14, L4).

  Rational bookkeeping for the six pieces of `R = [1/2 − X, X] × [−y, y]` (`X = a + 2`, cuts at `−1/4`,
  `1/2 ∓ b`, `±b`, `b = 1/(B+1)`), and **`Cx.li_contour`**: under RH,

      2π·λ_n = Im(2πi λ_n) ≥ −5/(N+1) − ‖bottom‖ − ‖right‖ − ε_B,

  with the explicit bounds of `Cx.le_bot_pt`, `Cx.le_right_pt` (via `Cx.intI_bound`) and `Cx.li_box1`.

  This is a consequence of RH (`RH ⇒ λ_n ≥ 0` is assembled in W1066); RH is open.
  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLiRHA
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Rational facts -/

theorem lq_R (x : Nat) : Q.Lt (hfQ - mq (x + 2)) (mq (x + 2)) := by
  unfold Q.Lt hfQ mq ofInt invSucc; simp only [Q.sub_def, add_num, add_den, neg_num, neg_den]; push_cast; omega

theorem lq_1 (x : Nat) : Q.Lt (hfQ - mq (x + 2)) (-invSucc 3) := by
  unfold Q.Lt hfQ mq ofInt invSucc; simp only [Q.sub_def, add_num, add_den, neg_num, neg_den]; push_cast; omega

theorem lq_2 {B : Nat} (hB : 7 ≤ B) : Q.Lt (-invSucc 3) (hfQ - invSucc B) := by
  have h' : ((7 : Nat) : Int) ≤ ((B : Nat) : Int) := Int.ofNat_le.2 hB
  unfold Q.Lt hfQ invSucc; simp only [Q.sub_def, add_num, add_den, neg_num, neg_den]; push_cast at h' ⊢; omega

theorem lq_3 (B : Nat) : Q.Lt (hfQ - invSucc B) (hfQ + invSucc B) := by
  unfold Q.Lt hfQ invSucc; simp only [Q.sub_def, add_num, add_den, neg_num, neg_den]; push_cast; iring_nf; omega

theorem lq_4 (x B : Nat) : Q.Lt (hfQ + invSucc B) (mq (x + 2)) := by
  refine Q.lt_of_le_of_lt (Q.add_le_add (Q.le_refl _) (invSucc_anti (Nat.zero_le B))) ?_
  unfold Q.Lt hfQ mq ofInt invSucc; simp only [add_num, add_den]; push_cast; omega

theorem lq_7 (B k : Nat) : Q.Lt (invSucc (B + 1)) (mq (k + 1)) := by
  refine Q.lt_of_le_of_lt (invSucc_anti (Nat.le_add_left 1 B)) ?_
  unfold Q.Lt mq ofInt invSucc; simp only; push_cast; omega

theorem lq_6 (B : Nat) : Q.Lt (-invSucc B) (invSucc B) := by
  unfold Q.Lt invSucc; simp only [neg_num, neg_den]; push_cast; omega

theorem lq_xs' (x : Nat) : Q.Eqv (hfQ - (hfQ - mq (x + 2))) (mq (x + 2)) := by
  unfold Q.Eqv hfQ mq ofInt invSucc; simp only [Q.sub_def, add_num, add_den, neg_num, neg_den]; push_cast; iring

theorem lq_abs1 (x M : Nat) (h : x + 3 ≤ M) : Q.Le (Q.abs (hfQ - mq (x + 2))) (mq M) := by
  refine Q.le_trans (Q.abs_add_le _ _) (Q.le_trans (Q.add_le_add (by decide : Q.Le (Q.abs hfQ) (mq 1))
    (Q.le_of_eqv_of_le (Q.eqv_symm (Q.abs_neg _)) (mq_abs_le (x + 2)))) ?_)
  exact Q.le_trans (Q.le_of_eqv (mq_addQ 1 (x + 2))) (mq_le_of (by omega))

theorem lq_abs_hb (B : Nat) : Q.Le (Q.abs (hfQ - invSucc B)) (mq 2) := by
  refine Q.le_trans (Q.abs_add_le _ _) (Q.le_trans (Q.add_le_add (by decide : Q.Le (Q.abs hfQ) (invSucc 1))
    (Q.le_of_eqv_of_le (Q.eqv_symm (Q.abs_neg _)) (Q.le_trans (Q.le_of_eqv (Q.abs_of_nonneg (invSucc_nonneg B)))
      (invSucc_anti (Nat.zero_le B))))) (by decide))

theorem lq_abs_hb' (B : Nat) : Q.Le (Q.abs (hfQ + invSucc B)) (mq 2) := by
  refine Q.le_trans (Q.abs_add_le _ _) (Q.le_trans (Q.add_le_add (by decide : Q.Le (Q.abs hfQ) (mq 1))
    (Q.le_trans (Q.le_of_eqv (Q.abs_of_nonneg (invSucc_nonneg B))) (invSucc_le_one B))) (by decide))

theorem lq_abs_b (B : Nat) : Q.Le (Q.abs (invSucc B)) (mq 1) :=
  Q.le_trans (Q.le_of_eqv (Q.abs_of_nonneg (invSucc_nonneg B))) (Q.le_trans (invSucc_le_one B) (by decide))

theorem lq_abs_nb (B : Nat) : Q.Le (Q.abs (-invSucc B)) (mq 1) :=
  Q.le_of_eqv_of_le (Q.eqv_symm (Q.abs_neg _)) (lq_abs_b B)

theorem lq_m1 (B : Nat) : Q.Lt (hfQ - invSucc B) (invSucc 1 + -invSucc (2 * B + 1)) := by
  unfold Q.Lt hfQ invSucc; simp only [Q.sub_def, add_num, add_den, neg_num, neg_den]; push_cast; iring_nf; omega

theorem lq_m2 (B : Nat) : Q.Lt (invSucc 1 + invSucc (2 * B + 1)) (hfQ + invSucc B) := by
  unfold Q.Lt hfQ invSucc; simp only [add_num, add_den]; push_cast; iring_nf; omega

theorem lq_m3 (B : Nat) : Q.Lt (-invSucc B) (0 + -invSucc (2 * B + 1)) := by
  unfold Q.Lt invSucc; simp only [add_num, add_den, neg_num, neg_den, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl]; push_cast; iring_nf; omega

theorem lq_m4 (B : Nat) : Q.Lt (0 + invSucc (2 * B + 1)) (invSucc B) := by
  unfold Q.Lt invSucc; simp only [add_num, add_den, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl]; push_cast; iring_nf; omega

theorem lq_off_hb {B : Nat} (hB : 7 ≤ B) : Q.Le (invSucc 3 + invSucc 8) (hfQ - invSucc B) := by
  have h' : ((7 : Nat) : Int) ≤ ((B : Nat) : Int) := Int.ofNat_le.2 hB
  unfold Q.Le hfQ invSucc; simp only [Q.sub_def, add_num, add_den, neg_num, neg_den]; push_cast at h' ⊢; omega

theorem lq_off_hb' (B : Nat) : Q.Le (invSucc 3 + invSucc 8) (hfQ + invSucc B) := by
  unfold Q.Le hfQ invSucc; simp only [add_num, add_den]; push_cast; omega

theorem lq_off_m : Q.Le (-invSucc 3) (invSucc 3 + -invSucc 8) := by decide

/-! ## The wide rectangle -/

/-- The bound of the wide rectangle. -/
abbrev lcM (a k : Nat) : Nat := a + k + 4

/-- `C = (a+2)²`, so `c·X² ≤ 1`. -/
abbrev lcC (a : Nat) : Nat := (a + 2) * (a + 2)

/-- **The wide rectangle** `[1/2 − (a+2), a+2] × [−y, y]`. -/
def lcR {k Kg : Nat} (G : WSide k Kg) (a : Nat) : Rct := ⟨hfQ - mq (a + 2), mq (a + 2), -G.y, G.y, lq_R a, ylt_k G⟩

theorem lcR_bd {k Kg : Nat} (G : WSide k Kg) (a : Nat) : (lcR G a).Bd (lcM a k) :=
  ⟨lq_abs1 a _ (by unfold lcM; omega), mq_abs_le' (by unfold lcM; omega),
    Q.le_trans (wqabs_ny G) (mq_le_of (by unfold lcM; omega)), Q.le_trans (wqabs_y G) (mq_le_of (by unfold lcM; omega))⟩

theorem lc_kg1 (c0 g : Nat) : 2 * (2 * g + 1) + 1 ≤ 2 * (2 * c0 + 2 * g + 7) + 1 := by omega
theorem lc_kg2 (c0 g : Nat) : 2 * (2 * c0 + 1) + 1 ≤ 2 * (2 * c0 + 2 * g + 7) + 1 := by omega
theorem lc_kg7 (c0 g : Nat) : 7 ≤ 2 * c0 + 2 * g + 7 := by omega
theorem lc_c0 (c0 g : Nat) : c0 ≤ 2 * c0 + 2 * g + 7 := by omega
theorem lc_c0g (c0 g : Nat) : c0 + g ≤ 2 * c0 + 2 * g + 7 := by omega
theorem lc_E0 (Eb : Nat) : 2 * Eb + 1 ≤ 2 * (2 * Eb + 1) + 1 := by omega
theorem lc_M1 (a k : Nat) : 1 ≤ lcM a k := by unfold lcM; omega
theorem lc_38 (A : Nat) : 3 ≤ 8 * (2 * A + 1) := by omega
theorem lc_7 {Eb : Nat} (h : 3 ≤ Eb) : 7 ≤ 2 * Eb + 1 := by omega
theorem lc_B7 {A Eb : Nat} (h : 8 * (2 * A + 1) + ωh 1 ≤ Eb) : 7 ≤ 2 * Eb + 1 :=
  lc_7 (Nat.le_trans (Nat.le_trans (lc_38 A) (Nat.le_add_right _ _)) h)

theorem lc_cX (a : Nat) : Q.Le (invSucc (lcC a) * (mq (a + 2) * mq (a + 2))) (mq 1) := by
  unfold lcC Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring_nf; omega

theorem lc_hy {k Kg : Nat} (G : WSide k Kg) : R.Le (R.ofQ 1) (R.abs (R.ofQ (-G.y))) :=
  R.le_trans (R.ofQ_le (Q.le_trans (by unfold Q.Le mq ofInt; simp only [show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega : Q.Le 1 (mq (k + 1))) G.ylo))
    (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const G.y) (e2 := .neg (.const (-G.y))) fun v => by qrc))
      (R.neg_le_abs _))

theorem lc_hx (a : Nat) {x : R} (h1 : R.Le (R.ofQ (hfQ - mq (a + 2))) x) (h2 : R.Le x (R.ofQ (mq (a + 2)))) :
    R.Le (R.abs (x + -R.ofQ (invSucc 3))) (R.ofQ (mq (a + 2))) := by
  refine R.abs_le_of_both (R.le_trans (R.add_le_add h2 (R.neg_le_neg (R.ofQ_le (invSucc_nonneg 3))))
    (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq (a + 2))) (.neg (.const 0))) (e2 := .const (mq (a + 2)))
      fun v => by qrc))) (R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [x] (e1 := .neg (.add (.var 0) (.neg (.const (invSucc 3)))))
        (e2 := .add (.neg (.var 0)) (.const (invSucc 3))) fun v => by qrc)) (R.add_le_add (R.neg_le_neg h1) (R.le_refl _)))
          (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.neg (.const (hfQ - mq (a + 2)))) (.const (invSucc 3)))
            (e2 := .const (-(hfQ - mq (a + 2)) + invSucc 3)) fun v => by qrc)) (R.ofQ_le ?_)))
  unfold Q.Le hfQ mq ofInt invSucc; simp only [Q.sub_def, add_num, add_den, neg_num, neg_den]; push_cast; omega

theorem lc_hin {Eb : Nat} {z : Cx} (h1 : R.Le (R.ofQ (hfQ - invSucc (2 * Eb + 1))) z.re)
    (h2 : R.Le z.re (R.ofQ (hfQ + invSucc (2 * Eb + 1)))) (h3 : R.Le (R.ofQ (-invSucc (2 * Eb + 1))) z.im)
    (h4 : R.Le z.im (R.ofQ (invSucc (2 * Eb + 1)))) : R.Le (norm (z + -hf)) (R.ofQ (invSucc Eb)) := by
  have hr : R.Le (R.abs (z.re + -R.ofQ (invSucc 1))) (R.ofQ (invSucc (2 * Eb + 1))) := by
    refine R.abs_le_of_both (R.le_trans (R.add_le_add h2 (R.le_refl _)) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (invSucc 1 + invSucc (2 * Eb + 1))) (.neg (.const (invSucc 1)))) (e2 := .const (invSucc (2 * Eb + 1)))
        fun v => by qrc))) (R.le_trans (R.neg_le_neg (R.add_le_add h1 (R.le_refl _))) (R.le_of_eqv (RE.eqv []
      (e1 := .neg (.add (.const (invSucc 1 + -invSucc (2 * Eb + 1))) (.neg (.const (invSucc 1)))))
        (e2 := .const (invSucc (2 * Eb + 1))) fun v => by qrc)))
  have hi : R.Le (R.abs (z.im + -R.ofQ 0)) (R.ofQ (invSucc (2 * Eb + 1))) := by
    refine R.abs_le_of_both (R.le_trans (R.add_le_add h4 (R.le_refl _)) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (invSucc (2 * Eb + 1))) (.neg (.const 0))) (e2 := .const (invSucc (2 * Eb + 1)))
        fun v => by qrc))) (R.le_trans (R.neg_le_neg (R.add_le_add h3 (R.le_refl _))) (R.le_of_eqv (RE.eqv []
      (e1 := .neg (.add (.const (-invSucc (2 * Eb + 1))) (.neg (.const 0)))) (e2 := .const (invSucc (2 * Eb + 1)))
        fun v => by qrc)))
  exact R.le_trans (R.add_le_add hr hi) (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (invSucc_double Eb))))

/-- Bounding a product of three real bounds by a rational. -/
theorem lc_prod_q {P K LF : Nat} {e eb : Q} {E L : R} (heb0 : Q.Le 0 eb) (he : R.Le E (R.ofQ eb))
    (hL : R.Le L (R.ofQ (mq LF))) (hE0 : R.Le (R.ofQ 0) E) (hL0 : R.Le (R.ofQ 0) L) (hP : Q.Le 0 e) :
    R.Le (R.ofQ e * (R.ofQ (mq 2) * E) * (R.ofQ (mq K) + L)) (R.ofQ (e * (mq 2 * eb) * (mq K + mq LF))) := by
  have h2 : R.Le (R.ofQ (mq 2) * E) (R.ofQ (mq 2 * eb)) :=
    R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) he) (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _)))
  have h3 : R.Le (R.ofQ (mq K) + L) (R.ofQ (mq K + mq LF)) := R.le_trans (R.add_le_add (R.le_refl _) hL) (R.le_of_eqv R.ofQ_add)
  refine R.le_trans (rmul_le2 (R.le_trans (R.mul_le_mul_left' (R.ofQ_le hP) h2) (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _))))
    h3 (R.ofQ_le (Q.mul_nonneg hP (Q.mul_nonneg (ofInt_nonneg 2) heb0))) (le_nn (R.ofQ_le (ofInt_nonneg _)) hL0))
    (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _)))

/-- The final linear algebra of the six pieces. -/
theorem lc_fin {xim rim p1 p2 p3 p4 p5 b ρ εB : R} {ε : Q}
    (hs : R.Eqv rim (p1 + (p2 + ((p3 + (b + p4)) + p5))))
    (h1 : R.Le (-(R.ofQ ε)) p1) (h2 : R.Le (-(R.ofQ ε)) p2) (h3 : R.Le (-(R.ofQ ε)) p3) (h4 : R.Le (-(R.ofQ ε)) p4)
    (h5 : R.Le (-(R.ofQ ε)) p5) (hb : R.Le (-εB) (b + xim)) (hr : R.Le rim ρ) :
    R.Le (-(R.ofQ (mq 5 * ε) + ρ + εB)) xim := by
  have hsum : R.Le (-(R.ofQ ε) + (-(R.ofQ ε) + ((-(R.ofQ ε) + (-εB + -xim + -(R.ofQ ε))) + -(R.ofQ ε)))) rim := by
    refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm hs))
    refine R.add_le_add h1 (R.add_le_add h2 (R.add_le_add (R.add_le_add h3 ?_) h5))
    refine R.le_trans ?_ (R.add_le_add (R.le_of_eqv (RE.eqv [b, xim] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 1)))
      (e2 := .var 0) fun v => by qrc)) h4)
    exact R.add_le_add (R.add_le_add hb (R.le_refl _)) (R.le_refl _)
  have h := R.le_trans hsum hr
  refine R.le_of_sub_nonneg (R.le_of_le_of_eqv (R.sub_nonneg h) ?_)
  exact RE.eqv [R.ofQ ε, εB, xim, ρ]
    (e1 := .add (.var 3) (.neg (.add (.neg (.var 0)) (.add (.neg (.var 0)) (.add (.add (.neg (.var 0))
      (.add (.add (.neg (.var 1)) (.neg (.var 2))) (.neg (.var 0)))) (.neg (.var 0)))))))
    (e2 := .add (.var 2) (.neg (.neg (.add (.add (.mul (.const (mq 5)) (.var 0)) (.var 3)) (.var 1))))) fun v => by qrc

end Cx

end TDLean.Constructive
