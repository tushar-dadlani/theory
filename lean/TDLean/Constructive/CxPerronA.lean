/-
  TDLean.Constructive.CxPerronA -- **W298a: the Perron kernel `1/(s(s+1))` around rectangles**.

  With `y = e^ℓ` and `y^s = e^{sℓ}` (`Cx.ePow`), and the kernels `1/s`, `1/(s+1)` (`kern 0 0 1`,
  `kern (−1) 0 1`, equal to the inverses away from the poles):
  * on `rA = [−(R+3), c] × [−(T+2), T+2]` (both poles inside): `∮ y^s/s = 2πi` (`Cx.cifA0`) and
    `∮ y^s/(s+1) = 2πi e^{−ℓ}` (`Cx.cifA1`), by the Cauchy integral formula;
  * on `rB = [c, R+3] × [−(T+2), T+2]` (no pole): `∮ y^s/(s(s+1)) = 0` (`Cx.cauchyB`).
  Here `1 < c ≤ 2`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxNewmanIdent
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `y^s = e^{sℓ}`. -/
def ePow (ℓ : R) (s : Cx) : Cx := exp (s * ofR ℓ)

theorem ePow_respects (ℓ : R) {a b : Cx} (h : Eqv a b) : Eqv (ePow ℓ a) (ePow ℓ b) :=
  exp_respects (mul_respects h (eqv_refl _))

theorem holo_ePow (B : Nat) (ℓ : R) : HoloOn (Ball B) (fun s _ => ePow ℓ s) :=
  holo_exp (holo_mul (holo_id fun _ hz => hz) (holo_const _ (ofRL_bd _)))

/-! ### The rectangles -/

theorem negmq_lt (n : Nat) {c : Q} (hc : Q.Lt 1 c) : Q.Lt (-mq n) c :=
  Q.lt_of_lt_of_le (show Q.Lt (-mq n) 1 by unfold Q.Lt mq ofInt; simp only [neg_num, neg_den,
    show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega)
    (Q.le_of_lt hc)

theorem pnegmq_lt_mq (n m : Nat) : Q.Lt (-mq n) (mq (m + 1)) := by
  unfold Q.Lt mq ofInt; simp only [neg_num, neg_den]; push_cast; omega

/-- `[−(R+3), c] × [−(T+2), T+2]`. -/
def rA (c : Q) (hc : Q.Lt 1 c) (T W : Nat) : Rct :=
  ⟨-mq (W + 3), c, -mq (T + 2), mq (T + 2), negmq_lt _ hc, pnegmq_lt_mq _ _⟩

theorem c_lt_mq {c : Q} (hc2 : Q.Le c 2) (W : Nat) : Q.Lt c (mq (W + 3)) :=
  Q.lt_of_le_of_lt hc2 (by unfold Q.Lt mq ofInt; simp only [show (2 : Q).num = 2 from rfl,
    show (2 : Q).den = 1 from rfl]; push_cast; omega)

/-- `[c, R+3] × [−(T+2), T+2]`. -/
def rB (c : Q) (hc2 : Q.Le c 2) (T W : Nat) : Rct :=
  ⟨c, mq (W + 3), -mq (T + 2), mq (T + 2), c_lt_mq hc2 W, pnegmq_lt_mq _ _⟩

theorem pabsQ_le {q : Q} {M : Nat} (h0 : Q.Le 0 q) (h1 : Q.Le q (mq M)) : Q.Le (Q.abs q) (mq M) := by
  have hn : 0 ≤ q.num := by
    unfold Q.Le at h0; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at h0; omega
  change ((q.num.natAbs : Nat) : Int) * ((1 : Nat) : Int) ≤ (M : Int) * (q.den : Int)
  change q.num * ((1 : Nat) : Int) ≤ (M : Int) * (q.den : Int) at h1
  rw [Int.natAbs_of_nonneg hn]; exact h1

theorem absnegmq (n M : Nat) (h : n ≤ M) : Q.Le (Q.abs (-mq n)) (mq M) := by
  change (((-(n : Int)).natAbs : Nat) : Int) * ((1 : Nat) : Int) ≤ (M : Int) * ((1 : Nat) : Int)
  omega

theorem absmq (n M : Nat) (h : n ≤ M) : Q.Le (Q.abs (mq n)) (mq M) := by
  change ((((n : Int)).natAbs : Nat) : Int) * ((1 : Nat) : Int) ≤ (M : Int) * ((1 : Nat) : Int)
  omega

theorem two_le_mq {M : Nat} (hM : 2 ≤ M) : Q.Le 2 (mq M) := by
  unfold Q.Le mq ofInt; simp only [show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]
  push_cast; omega

theorem absc {c : Q} (hc : Q.Lt 1 c) (hc2 : Q.Le c 2) (M : Nat) (hM : 2 ≤ M) : Q.Le (Q.abs c) (mq M) :=
  pabsQ_le (Q.le_trans (by decide) (Q.le_of_lt hc)) (Q.le_trans hc2 (two_le_mq hM))

/-- The size bound of both rectangles. -/
abbrev pM (T W : Nat) : Nat := W + T + 6

theorem rA_bd (c : Q) (hc : Q.Lt 1 c) (hc2 : Q.Le c 2) (T W : Nat) : (rA c hc T W).Bd (pM T W) :=
  ⟨absnegmq _ _ (by unfold pM; omega), absc hc hc2 _ (by unfold pM; omega), absnegmq _ _ (by unfold pM; omega),
    absmq _ _ (by unfold pM; omega)⟩

theorem rB_bd (c : Q) (hc : Q.Lt 1 c) (hc2 : Q.Le c 2) (T W : Nat) : (rB c hc2 T W).Bd (pM T W) :=
  ⟨absc hc hc2 _ (by unfold pM; omega), absmq _ _ (by unfold pM; omega), absnegmq _ _ (by unfold pM; omega),
    absmq _ _ (by unfold pM; omega)⟩

/-- A rectangle point lies in a box around `p` with `|p| ≤ 1`. -/
theorem in_pboxP {r : Rct} {M : Nat} (hM : r.Bd M) {z : Cx} (hz : r.In z) {px py : Q}
    (hpx : Q.Le (Q.abs px) (mq 1)) (hpy : Q.Le (Q.abs py) (mq 1)) : PBox px py (M + 1) z :=
  ⟨R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add (in_re_abs hM hz)
      (abs_negq_le hpx)) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq M)) (.const (mq 1)))
        (e2 := .const (mq (M + 1))) fun v => by qr2))),
   R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add (in_im_abs hM hz)
      (abs_negq_le hpy)) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq M)) (.const (mq 1)))
        (e2 := .const (mq (M + 1))) fun v => by qr2)))⟩

theorem q_absm1 : Q.Le (Q.abs (-1)) (mq 1) := by unfold Q.Le; decide

/-! ### The Cauchy integral formula at `0` and `−1` -/

section
variable (ℓ : R) {c : Q} (hc : Q.Lt 1 c) (hc2 : Q.Le c 2) (T W : Nat)

include hc2 in
theorem holo_ePowA : HoloOn (rA c hc T W).In (fun s _ => ePow ℓ s) :=
  holo_mono (D := Ball (pM T W + pM T W)) (F := fun s _ => ePow ℓ s)
    (fun z hz => in_ball (rA_bd c hc hc2 T W) hz) (holo_ePow (pM T W + pM T W) ℓ)

include hc2 in
/-- **`∮_{∂rA} y^s/s = 2πi y⁰`.** -/
theorem cifA0 {ωH : Nat → Nat} (hH : UCS (rA c hc T W).In (fun z => ePow ℓ z * kern 0 0 (0 + 1) z) ωH) :
    Eqv (rint (fun z => ePow ℓ z * kern 0 0 (0 + 1) z) (rA c hc T W) hH (rA_bd c hc hc2 T W))
      (c2pi * ePow ℓ (ctr 0 0)) := by
  obtain ⟨G, ωd, B, B', hd, hb, hb'⟩ := holo_ePowA ℓ hc hc2 T W
  have hFe : ∀ {a b : Cx}, Eqv a b → Eqv (ePow ℓ a) (ePow ℓ b) := fun h => ePow_respects ℓ h
  have hDe : ∀ {a b : Cx}, Eqv a b → (rA c hc T W).In a → (rA c hc T W).In b :=
    fun h ha => Rct.In_respects h ha
  have hF := ucs_of_deriv hDe hFe hd hb'
  exact rect_cif hFe hF hd (fun z hz => hb z hz) hb' (M := pM T W) (by unfold pM; omega)
    q_abs0 q_abs0 (rA c hc T W) (fun _ h => h) (rA_bd c hc hc2 T W)
    (fun z hz => in_pboxP (rA_bd c hc hc2 T W) hz q_abs0 q_abs0)
    (by show Q.Lt (-mq (W + 3)) (0 + -invSucc 0); unfold Q.Lt mq ofInt invSucc;
        simp only [add_num, add_den, neg_num, neg_den, show (0 : Q).num = 0 from rfl,
          show (0 : Q).den = 1 from rfl]; push_cast; omega)
    (Q.lt_of_le_of_lt (by unfold Q.Le invSucc; decide) hc)
    (by show Q.Lt (-mq (T + 2)) (0 + -invSucc 0); unfold Q.Lt mq ofInt invSucc;
        simp only [add_num, add_den, neg_num, neg_den, show (0 : Q).num = 0 from rfl,
          show (0 : Q).den = 1 from rfl]; push_cast; omega)
    (by show Q.Lt (0 + invSucc 0) (mq (T + 2)); unfold Q.Lt mq ofInt invSucc;
        simp only [add_num, add_den, show (0 : Q).num = 0 from rfl,
          show (0 : Q).den = 1 from rfl]; push_cast; omega) hH

include hc2 in
/-- **`∮_{∂rA} y^s/(s+1) = 2πi y⁻¹`.** -/
theorem cifA1 {ωH : Nat → Nat} (hH : UCS (rA c hc T W).In (fun z => ePow ℓ z * kern (-1) 0 (0 + 1) z) ωH) :
    Eqv (rint (fun z => ePow ℓ z * kern (-1) 0 (0 + 1) z) (rA c hc T W) hH (rA_bd c hc hc2 T W))
      (c2pi * ePow ℓ (ctr (-1) 0)) := by
  obtain ⟨G, ωd, B, B', hd, hb, hb'⟩ := holo_ePowA ℓ hc hc2 T W
  have hFe : ∀ {a b : Cx}, Eqv a b → Eqv (ePow ℓ a) (ePow ℓ b) := fun h => ePow_respects ℓ h
  have hDe : ∀ {a b : Cx}, Eqv a b → (rA c hc T W).In a → (rA c hc T W).In b :=
    fun h ha => Rct.In_respects h ha
  have hF := ucs_of_deriv hDe hFe hd hb'
  exact rect_cif hFe hF hd (fun z hz => hb z hz) hb' (M := pM T W) (by unfold pM; omega)
    q_absm1 q_abs0 (rA c hc T W) (fun _ h => h) (rA_bd c hc hc2 T W)
    (fun z hz => in_pboxP (rA_bd c hc hc2 T W) hz q_absm1 q_abs0)
    (by show Q.Lt (-mq (W + 3)) (-1 + -invSucc 0); unfold Q.Lt mq ofInt invSucc;
        simp only [add_num, add_den, neg_num, neg_den, show (1 : Q).num = 1 from rfl,
          show (1 : Q).den = 1 from rfl]; push_cast; omega)
    (Q.lt_of_le_of_lt (by unfold Q.Le invSucc; decide) hc)
    (by show Q.Lt (-mq (T + 2)) (0 + -invSucc 0); unfold Q.Lt mq ofInt invSucc;
        simp only [add_num, add_den, neg_num, neg_den, show (0 : Q).num = 0 from rfl,
          show (0 : Q).den = 1 from rfl]; push_cast; omega)
    (by show Q.Lt (0 + invSucc 0) (mq (T + 2)); unfold Q.Lt mq ofInt invSucc;
        simp only [add_num, add_den, show (0 : Q).num = 0 from rfl,
          show (0 : Q).den = 1 from rfl]; push_cast; omega) hH

end

/-! ### The values at the poles -/

theorem ctr0_mul (ℓ : R) : Eqv (ctr 0 0 * ofR ℓ) (ofR (R.ofQ 0)) := by
  constructor
  · change R.Eqv (R.ofQ 0 * ℓ + -(R.ofQ 0 * R.ofQ 0)) (R.ofQ 0)
    exact RE.eqv [ℓ] (e1 := .add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 0) (.const 0))))
      (e2 := .const 0) fun v => by qr2
  · change R.Eqv (R.ofQ 0 * R.ofQ 0 + R.ofQ 0 * ℓ) (R.ofQ 0)
    exact RE.eqv [ℓ] (e1 := .add (.mul (.const 0) (.const 0)) (.mul (.const 0) (.var 0)))
      (e2 := .const 0) fun v => by qr2

theorem ePow_ctr0 (ℓ : R) : Eqv (ePow ℓ (ctr 0 0)) (ofR (R.ofQ 1)) :=
  eqv_trans (exp_respects (ctr0_mul ℓ)) exp_zero

theorem ctrm1_mul (ℓ : R) : Eqv (ctr (-1) 0 * ofR ℓ) (ofR (-ℓ)) := by
  constructor
  · change R.Eqv (R.ofQ (-1) * ℓ + -(R.ofQ 0 * R.ofQ 0)) (-ℓ)
    exact RE.eqv [ℓ] (e1 := .add (.mul (.const (-1)) (.var 0)) (.neg (.mul (.const 0) (.const 0))))
      (e2 := .neg (.var 0)) fun v => by qr2
  · change R.Eqv (R.ofQ (-1) * R.ofQ 0 + R.ofQ 0 * ℓ) (R.ofQ 0)
    exact RE.eqv [ℓ] (e1 := .add (.mul (.const (-1)) (.const 0)) (.mul (.const 0) (.var 0)))
      (e2 := .const 0) fun v => by qr2

theorem ePow_ctrm1 (ℓ : R) : Eqv (ePow ℓ (ctr (-1) 0)) (exp (ofR (-ℓ))) :=
  exp_respects (ctrm1_mul ℓ)

/-! ### No pole: Cauchy's theorem on `rB` -/

theorem farLo {x : R} {q a ρ : Q} (h : Q.Le (q + ρ) a) (hx : R.Le (R.ofQ a) x) :
    R.Le (R.ofQ ρ) (R.abs (x + -R.ofQ q)) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const ρ) (e2 := .add (.const (q + ρ)) (.neg (.const q)))
    fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring))
    (R.le_trans (R.add_le_add (R.le_trans (R.ofQ_le h) hx) (R.le_refl _)) (R.le_abs_self' _))

/-- The kernel `1/(s(s+1))` (the inverses wherever `|s|, |s+1| ≥ 1`). -/
def pk (z : Cx) : Cx := kern 0 0 (0 + 1) z * kern (-1) 0 (0 + 1) z

theorem pk_respects {a b : Cx} (h : Eqv a b) : Eqv (pk a) (pk b) :=
  mul_respects (kern_respects _ _ _ h) (kern_respects _ _ _ h)

section
variable (ℓ : R) {c : Q} (hc : Q.Lt 1 c) (hc2 : Q.Le c 2) (T W : Nat)

include hc in
theorem farB0 {z : Cx} (hz : (rB c hc2 T W).In z) : Far 0 0 0 z :=
  Or.inl (farLo (show Q.Le (0 + invSucc 0) c from Q.le_trans (by unfold Q.Le invSucc; decide) (Q.le_of_lt hc))
    hz.1.1)

include hc in
theorem farB1 {z : Cx} (hz : (rB c hc2 T W).In z) : Far (-1) 0 0 z :=
  Or.inl (farLo (show Q.Le (-1 + invSucc 0) c from Q.le_trans (show Q.Le (-1 + invSucc 0) 1 by
    unfold Q.Le invSucc; decide) (Q.le_of_lt hc)) hz.1.1)

include hc in
theorem holo_pkB : HoloOn (rB c hc2 T W).In (fun z _ => ePow ℓ z * pk z) := by
  have hB : ∀ z, (rB c hc2 T W).In z → Ball (pM T W + pM T W) z := fun z hz => in_ball (rB_bd c hc hc2 T W) hz
  have h0 : HoloOn (rB c hc2 T W).In (fun z hz => inv (z + -ctr 0 0) ⟨0, far_norm (farB0 hc hc2 T W hz)⟩) :=
    holo_inv (F := fun z _ => z + -ctr 0 0) (holo_add (holo_id hB) (holo_const _ (norm_le_cxM _)))
      (fun z hz => far_norm (farB0 hc hc2 T W hz))
  have h1 : HoloOn (rB c hc2 T W).In (fun z hz => inv (z + -ctr (-1) 0) ⟨0, far_norm (farB1 hc hc2 T W hz)⟩) :=
    holo_inv (F := fun z _ => z + -ctr (-1) 0) (holo_add (holo_id hB) (holo_const _ (norm_le_cxM _)))
      (fun z hz => far_norm (farB1 hc hc2 T W hz))
  have hk := holo_congr (holo_mul h0 h1) (F' := fun z _ => pk z) fun z hz =>
    eqv_symm (mul_respects (kern_eq_inv (far_dsq (Nat.le_refl 0) (farB0 hc hc2 T W hz)) _)
      (kern_eq_inv (far_dsq (Nat.le_refl 0) (farB1 hc hc2 T W hz)) _))
  exact holo_mul (holo_mono (D := Ball (pM T W + pM T W)) (F := fun s _ => ePow ℓ s) hB (holo_ePow _ ℓ)) hk

include hc in
/-- **`∮_{∂rB} y^s/(s(s+1)) = 0`.** -/
theorem cauchyB {ωH : Nat → Nat} (hH : UCS (rB c hc2 T W).In (fun z => ePow ℓ z * pk z) ωH) :
    Eqv (rint (fun z => ePow ℓ z * pk z) (rB c hc2 T W) hH (rB_bd c hc hc2 T W)) (ofR (R.ofQ 0)) := by
  obtain ⟨G, ωd, B, B', hd, hb, hb'⟩ := holo_pkB ℓ hc hc2 T W
  have hFe : ∀ {a b : Cx}, Eqv a b → Eqv (ePow ℓ a * pk a) (ePow ℓ b * pk b) :=
    fun h => mul_respects (ePow_respects ℓ h) (pk_respects h)
  have hDe : ∀ {a b : Cx}, Eqv a b → (rB c hc2 T W).In a → (rB c hc2 T W).In b :=
    fun h ha => Rct.In_respects h ha
  have hF := ucs_of_deriv hDe hFe hd hb'
  have e := rect_cauchy hFe hF hd (M := pM T W) (by unfold pM; omega) (rB c hc2 T W) (fun _ h => h)
    (rB_bd c hc hc2 T W)
  exact eqv_trans (rint_congr hH (hF.mono fun _ h => h) _ _ fun z _ => eqv_refl _) e

end

end Cx

end TDLean.Constructive
