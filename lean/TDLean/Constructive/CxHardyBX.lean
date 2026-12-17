/-
  TDLean.Constructive.CxHardyBX -- **G7e (Hardy): the kernel integral against `Ξ`, pointwise**.

  With `y(t) = Re ∫_0^∞ H(x)e^{itx/2} dx` (so `Ξ(t) = (¼ + t²)y(t)`): `|y| ≤ B_H`, and the truncated
  `Re Bot(t) = Re ∫_{−(U+1)}^{U+1} H(s)e^{its/2} ds` is within `8c_H(U)` of `2y(t)`.  Hence sign information on `Ξ`
  transfers to `Re Bot`: `σΞ ≥ c ⇒ σ Re Bot ≥ 2c/Q₀ − 8c_H` when `¼ + t² ≤ Q₀`, and `σΞ ≥ −η ⇒ σ Re Bot ≥ −8η − 8c_H`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxHardyPos
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem HlF_lu (t : R) : ∃ ω, LocUC (HlF t) ω :=
  ⟨_, locuc_add (locuc_cmul (ofR (R.ofQ (invSucc 1))) (eL_locuc (ccH t)))
    (locuc_cmul (ofR (-R.ofQ 1)) (Gv_locuc (wLine t) (norm_le_cxM _)))⟩

theorem HlF_rd (t : R) : ∃ K, RDecay (HlF t) K :=
  ⟨_, rdecay_add (rdecay_cmul' (ofR (R.ofQ (invSucc 1))) (eL_rdecay (ccH_re t) (norm_le_cxM (ccH t))))
    (rdecay_cmul' (ofR (-R.ofQ 1)) (Gv_rdecay (wLine t) (norm_le_cxM _)))⟩

/-- The bound `B_H = 18 + 4c_H(0)` on `∫_0^∞ H(x)e^{itx/2} dx`. -/
abbrev bHI : R := R.ofQ (mq 18) + (R.ofQ (mq 2) * cH 0) * R.ofQ (mq (0 + 2))

theorem bHI_nonneg : R.Le (R.ofQ 0) bHI :=
  R.add_nonneg' (R.ofQ_le (ofInt_nonneg _)) (R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (cH_nonneg 0))
    (R.ofQ_le (ofInt_nonneg _)))

/-- **`|∫_0^∞ H(x)e^{itx/2} dx| ≤ 18 + 4c_H(0)`**. -/
theorem HInt_HlF_bd (t : R) {ω : Nat → Nat → Nat} {K : Nat} (hU : LocUC (HlF t) ω) (hD : RDecay (HlF t) K) :
    R.Le (norm (HInt (HlF t) hU hD)) bHI := by
  have tl := HlF_tail t 0 hU hD
  have q01 : Q.Le 0 (mq (0 + 1)) := ofInt_nonneg _
  have b1 := intI_bound_on (hU (0 + 1)) (zero_abs_le (0 + 1)) (mq_abs_le (0 + 1)) q01 (C := R.ofQ (mq 9))
    (R.ofQ_le (ofInt_nonneg _)) fun y a _ => R.le_trans (HlF_bd t a) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
      (R.le_trans (R.exp_mono (R.neg_le_neg (R.mul_nonneg (R.ofQ_le (invSucc_nonneg _)) a))) (R.le_trans (R.le_of_eqv
        (R.exp_respects (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by simp only [RE.ev]; try decide))) (R.le_of_eqv R.exp_zero))))
      (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq 9)) (.const 1)) (e2 := .const (mq 9)) fun v => by simp only [RE.ev]; decide)))
  have e1 : R.Eqv (R.ofQ (Q.abs (mq (0 + 1) - 0))) (R.ofQ 1) := R.ofQ_eqv (by decide)
  refine R.le_trans (tri_norm _ _) (R.le_trans (R.add_le_add tl b1) (R.le_of_eqv ?_))
  refine R.eqv_trans (R.add_respects (R.eqv_refl _) (R.add_respects (R.mul_respects (R.eqv_refl _) e1)
    (R.mul_respects (R.eqv_refl _) e1))) ?_
  exact RE.eqv [cH 0] (e1 := .add (.mul (.mul (.const (mq 2)) (.var 0)) (.const (mq (0 + 2))))
      (.add (.mul (.const (mq 9)) (.const 1)) (.mul (.const (mq 9)) (.const 1))))
    (e2 := .add (.const (mq 18)) (.mul (.mul (.const (mq 2)) (.var 0)) (.const (mq (0 + 2))))) fun v => by simp only [RE.ev]; qeq

theorem re_sub (a b : Cx) : R.Eqv (a.re + -b.re) (a + -b).re := R.eqv_refl _

theorem abs_sub_comm' {r y e : R} (h : R.Le (R.abs (y + -r)) e) : R.Le (R.abs (r + -y)) e :=
  R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects (RE.eqv [r, y] (e1 := .add (.var 0) (.neg (.var 1)))
    (e2 := .neg (.add (.var 1) (.neg (.var 0)))) fun v => by qring)) (R.abs_neg_eqv _))) h

theorem abs_two_sub {B r y e : R} (hB : R.Eqv B (r + r)) (hd : R.Le (R.abs (r + -y)) e) :
    R.Le (R.abs (B + -(y + y))) (e + e) :=
  R.le_trans (R.le_of_eqv (R.abs_respects (R.eqv_trans (R.add_respects hB (R.eqv_refl _)) (RE.eqv [r, y]
    (e1 := .add (.add (.var 0) (.var 0)) (.neg (.add (.var 1) (.var 1))))
    (e2 := .add (.add (.var 0) (.neg (.var 1))) (.add (.var 0) (.neg (.var 1)))) fun v => by qring))))
    (R.le_trans (R.abs_add_le _ _) (R.add_le_add hd hd))

/-- The truncation error `8c_H(U)`. -/
abbrev e8 (U : Nat) : R := ((R.ofQ (mq 2) * cH U) * R.ofQ (mq (0 + 2))) + ((R.ofQ (mq 2) * cH U) * R.ofQ (mq (0 + 2)))

theorem e8_nonneg (U : Nat) : R.Le (R.ofQ 0) (e8 U) := by
  have h := R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 2)) (cH_nonneg U)) (R.ofQ_le (ofInt_nonneg (0 + 2)))
  exact R.add_nonneg' h h

theorem y_lo {X y c : R} {qX : Nat} (hX : R.Le (R.ofQ (invSucc 3)) X) (hXQ : R.Le X (R.ofQ (mq (qX + 1))))
    (hc : R.Le (R.ofQ 0) c) (h : R.Le c (X * y)) : R.Le (c * R.ofQ (invSucc qX)) y := by
  have h0 : R.Le (R.ofQ 0) (c * R.ofQ (invSucc qX)) := R.mul_nonneg hc (R.ofQ_le (invSucc_nonneg _))
  refine R.le_cancel hX (R.le_trans (R.mul_le_mul_nonneg hXQ h0) (R.le_trans (R.le_of_eqv ?_) h))
  exact RE.eqv [c] (e1 := .mul (.const (mq (qX + 1))) (.mul (.var 0) (.const (invSucc qX)))) (e2 := .var 0) fun v => by
    simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring

theorem y_neg {X y η : R} (hX : R.Le (R.ofQ (invSucc 3)) X) (hη : R.Le (R.ofQ 0) η) (h : R.Le (-η) (X * y)) :
    R.Le (-(R.ofQ (mq 4) * η)) y := by
  have h4 : R.Le η (X * (R.ofQ (mq 4) * η)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [η] (e1 := .var 0) (e2 := .mul (.const (invSucc 3)) (.mul (.const (mq 4)) (.var 0)))
      fun v => by simp only [RE.ev]; qeq)) (R.mul_le_mul_nonneg hX (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) hη))
  refine R.le_cancel hX (R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.neg_le_neg h4) h))
  exact RE.eqv [X, η] (e1 := .mul (.var 0) (.neg (.mul (.const (mq 4)) (.var 1))))
    (e2 := .neg (.mul (.var 0) (.mul (.const (mq 4)) (.var 1)))) fun v => by simp only [RE.ev]; qeq

/-- `σB ≥ 2σy − e` from `|B − 2y| ≤ e`, `|σ| ≤ 1`. -/
theorem sig_lo {σ : Q} (hσ : Q.Le (Q.abs σ) 1) {B y e : R} (h : R.Le (R.abs (B + -(y + y))) e) :
    R.Le (R.ofQ (mq 2) * (R.ofQ σ * y) + -e) (R.ofQ σ * B) := by
  have hs : R.Le (R.abs (R.ofQ σ * (B + -(y + y)))) e :=
    R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (R.le_trans (R.mul_le_mul_nonneg (R.le_trans (R.le_of_eqv (R.abs_ofQ_eqv _))
      (R.ofQ_le hσ)) (R.abs_nonneg _)) (R.le_trans (R.le_of_eqv (RE.eqv [R.abs (B + -(y + y))] (e1 := .mul (.const 1) (.var 0))
        (e2 := .var 0) fun v => by simp only [RE.ev]; qeq)) h))
  refine R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg hs)) (R.le_trans (R.add_le_add (R.le_refl _)
    (Cx.fb_negabs_le _)) (R.le_of_eqv ?_))
  exact RE.eqv [R.ofQ σ, B, y] (e1 := .add (.mul (.const (mq 2)) (.mul (.var 0) (.var 2))) (.mul (.var 0) (.add (.var 1)
    (.neg (.add (.var 2) (.var 2)))))) (e2 := .mul (.var 0) (.var 1)) fun v => by simp only [RE.ev]; qeq

section BX
variable (A : Nat) {C0 : Nat} {y0 : Q} (hy0 : Q.Le 0 y0)
  (hcos : ∀ y : R, R.Le (R.ofQ (-y0)) y → R.Le y (R.ofQ y0) → R.Le (R.ofQ (invSucc C0)) (R.cos y))

include hy0 hcos in
/-- **`|Re Bot(t) − 2y(t)| ≤ 8c_H(U)`**. -/
theorem bot_y (hy : Q.Le y0 2) {U A' m : Nat} {y1 : Q} (hm : 3 ≤ m) (hA : A' + 1 ≤ A) (hUA : U + 1 ≤ A')
    (hy1 : Q.Le (y1 + mq 4 * rho m) y0) (hy10 : Q.Le 0 y1) (t : R) {M : Nat} (hUM : U + 1 ≤ M) {ωK : Nat → Nat}
    (hK : UCI (Kf A hy0 hcos U 0 t) M ωK) (hc : Q.Le (Q.abs (-(mq (U + 1)))) (mq M)) (hd : Q.Le (Q.abs (mq (U + 1))) (mq M))
    {ω : Nat → Nat → Nat} {K : Nat} (hU : LocUC (HlF t) ω) (hD : RDecay (HlF t) K) :
    R.Le (R.abs ((intI (Kf A hy0 hcos U 0 t) hK hc hd).re + -((HInt (HlF t) hU hD).re + (HInt (HlF t) hU hD).re)))
      (e8 U) := by
  have br := bot_re A hy0 hcos hy hm hA hUA hy1 hy10 t hUM hK hc hd hU
  have tl := HlF_tail t U hU hD
  have d0 := R.le_trans (abs_re_le _) tl
  have d1 : R.Le (R.abs ((HInt (HlF t) hU hD).re + -(intI (HlF t) (hU (U + 1)) (zero_abs_le (U + 1)) (mq_abs_le (U + 1))).re))
      ((R.ofQ (mq 2) * cH U) * R.ofQ (mq (0 + 2))) := R.le_of_eqv_of_le (R.abs_respects (re_sub _ _)) d0
  exact abs_two_sub br (abs_sub_comm' d1)

theorem quarterT_le (t : R) : R.Le (R.ofQ (invSucc 3)) (R.ofQ (invSucc 3) + t * t) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 3)) (e2 := .add (.const (invSucc 3)) (.const 0)) fun v => by
    simp only [RE.ev]; decide)) (R.add_le_add (R.le_refl _) (R.mul_self_nonneg t))

theorem sig_xi (σ : Q) {R0 X y : R} (h : R.Eqv R0 (X * y)) : R.Eqv (R.ofQ σ * R0) (X * (R.ofQ σ * y)) :=
  R.eqv_trans (R.mul_respects (R.eqv_refl _) h) (RE.eqv [R.ofQ σ, X, y] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
    (e2 := .mul (.var 1) (.mul (.var 0) (.var 2))) fun v => by qring)

include hy0 hcos in
/-- **On the window**: `σΞ(t) ≥ c`, `¼ + t² ≤ q+1` ⇒ `σ Re Bot(t) ≥ 2c/(q+1) − 8c_H(U)`. -/
theorem bot_win (hy : Q.Le y0 2) {U A' m : Nat} {y1 : Q} (hm : 3 ≤ m) (hA : A' + 1 ≤ A) (hUA : U + 1 ≤ A')
    (hy1 : Q.Le (y1 + mq 4 * rho m) y0) (hy10 : Q.Le 0 y1) (t : R) {M : Nat} (hUM : U + 1 ≤ M) {ωK : Nat → Nat}
    (hK : UCI (Kf A hy0 hcos U 0 t) M ωK) (hc : Q.Le (Q.abs (-(mq (U + 1)))) (mq M)) (hd : Q.Le (Q.abs (mq (U + 1))) (mq M))
    {σ : Q} (hσ : Q.Le (Q.abs σ) 1) {c : Q} (hc0 : Q.Le 0 c) {qX : Nat}
    (hXQ : R.Le (R.ofQ (invSucc 3) + t * t) (R.ofQ (mq (qX + 1)))) (hxi : R.Le (R.ofQ c) (R.ofQ σ * RXi t)) :
    R.Le (R.ofQ (mq 2) * (R.ofQ c * R.ofQ (invSucc qX)) + -e8 U) (R.ofQ σ * (intI (Kf A hy0 hcos U 0 t) hK hc hd).re) := by
  obtain ⟨ω, hU⟩ := HlF_lu t
  obtain ⟨K, hD⟩ := HlF_rd t
  have yl := y_lo (quarterT_le t) hXQ (R.ofQ_le hc0) (R.le_of_le_of_eqv hxi (sig_xi σ (xi_HlF t hU hD)))
  exact R.le_trans (R.add_le_add (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) yl) (R.le_refl _))
    (sig_lo hσ (bot_y A hy0 hcos hy hm hA hUA hy1 hy10 t hUM hK hc hd hU hD))

include hy0 hcos in
/-- **Off the window**: `σΞ(t) ≥ −η` ⇒ `σ Re Bot(t) ≥ −8η − 8c_H(U)`. -/
theorem bot_neg (hy : Q.Le y0 2) {U A' m : Nat} {y1 : Q} (hm : 3 ≤ m) (hA : A' + 1 ≤ A) (hUA : U + 1 ≤ A')
    (hy1 : Q.Le (y1 + mq 4 * rho m) y0) (hy10 : Q.Le 0 y1) (t : R) {M : Nat} (hUM : U + 1 ≤ M) {ωK : Nat → Nat}
    (hK : UCI (Kf A hy0 hcos U 0 t) M ωK) (hc : Q.Le (Q.abs (-(mq (U + 1)))) (mq M)) (hd : Q.Le (Q.abs (mq (U + 1))) (mq M))
    {σ : Q} (hσ : Q.Le (Q.abs σ) 1) {η : R} (hη : R.Le (R.ofQ 0) η) (hxi : R.Le (-η) (R.ofQ σ * RXi t)) :
    R.Le (R.ofQ (mq 2) * (-(R.ofQ (mq 4) * η)) + -e8 U) (R.ofQ σ * (intI (Kf A hy0 hcos U 0 t) hK hc hd).re) := by
  obtain ⟨ω, hU⟩ := HlF_lu t
  obtain ⟨K, hD⟩ := HlF_rd t
  have yl := y_neg (quarterT_le t) hη (R.le_of_le_of_eqv hxi (sig_xi σ (xi_HlF t hU hD)))
  exact R.le_trans (R.add_le_add (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) yl) (R.le_refl _))
    (sig_lo hσ (bot_y A hy0 hcos hy hm hA hUA hy1 hy10 t hUM hK hc hd hU hD))

include hy0 hcos in
/-- **Everywhere**: `|Re Bot(t)| ≤ 2B_H + 8c_H(U)`. -/
theorem bot_abs (hy : Q.Le y0 2) {U A' m : Nat} {y1 : Q} (hm : 3 ≤ m) (hA : A' + 1 ≤ A) (hUA : U + 1 ≤ A')
    (hy1 : Q.Le (y1 + mq 4 * rho m) y0) (hy10 : Q.Le 0 y1) (t : R) {M : Nat} (hUM : U + 1 ≤ M) {ωK : Nat → Nat}
    (hK : UCI (Kf A hy0 hcos U 0 t) M ωK) (hc : Q.Le (Q.abs (-(mq (U + 1)))) (mq M)) (hd : Q.Le (Q.abs (mq (U + 1))) (mq M)) :
    R.Le (R.abs (intI (Kf A hy0 hcos U 0 t) hK hc hd).re) ((bHI + bHI) + e8 U) := by
  obtain ⟨ω, hU⟩ := HlF_lu t
  obtain ⟨K, hD⟩ := HlF_rd t
  have b := bot_y A hy0 hcos hy hm hA hUA hy1 hy10 t hUM hK hc hd hU hD
  have hy' : R.Le (R.abs (HInt (HlF t) hU hD).re) bHI := R.le_trans (abs_re_le _) (HInt_HlF_bd t hU hD)
  refine R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [(intI (Kf A hy0 hcos U 0 t) hK hc hd).re, (HInt (HlF t) hU hD).re]
    (e1 := .var 0) (e2 := .add (.add (.var 1) (.var 1)) (.add (.var 0) (.neg (.add (.var 1) (.var 1))))) fun v => by qring)))
    (R.le_trans (R.abs_add_le _ _) (R.add_le_add (R.le_trans (R.abs_add_le _ _) (R.add_le_add hy' hy')) b))

end BX

end Cx

end TDLean.Constructive
