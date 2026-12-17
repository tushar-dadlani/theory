/-
  TDLean.Constructive.CxQShiftN -- **W1110: the Laplace integrand `(C − Q(u))e^{−cu}`, its real form, and the
  pointwise Taylor bound at `σ₁ = 3`** (move 16, option B, step 2, T4 of route T, part 1).

  * `Cx.qoF C c u = C·e^{−cu} − Q(u)·e^{−cu}` (complex `c`) with continuity data `Cx.qo_loc`;
  * real forms: `Cx.qo_mF_real` (`uᵏe^{−cu}` for real `c` is real), `Cx.qo_re_gen`;
  * the Taylor sum: `Cx.qo_tq` (`(a u)ᵏ/k! = tm a k · uᵏ`), **`Cx.qo_gsum_re`**:
    `Re Σ_{k≤n} tm a k · qtF C k u = (C − qSh u)·e^{−3u}·Σ_{k≤n} (au)ᵏ/k!`;
  * **`Cx.qo_pt`**: for `0 ≤ u ≤ U`, `0 ≤ C − qSh u ≤ B`, `a = 3 − σ ∈ [0, 3]`:
    `Re qoF C σ u ≤ Re Σ_{k≤n} tm a k · qtF C k u + B·Cbd(A+2)·tm A (n+1)` with `A = 3U`
    (`e^{−σu} = e^{−3u}e^{au}`, `Cx.R.exp_taylor`, `Cx.R.tq_bound_tm`).

  Nothing here is progress on RH. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxQShiftL
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The integrand -/

/-- **`(C − Q(u))·e^{−cu}`**, written `C·e^{−cu} + (−1)·Q(u)e^{−cu}`. -/
abbrev qoF (C : R) (c : Cx) (u : R) : Cx :=
  ofR C * qmF c 0 u + ofR (R.ofQ (-1)) * (gWArith (qAdm u) * qmF c 0 u)

theorem qo_F_bd (c : Cx) (A : Nat) (u : R) (hu : R.Le (R.abs u) (R.ofQ (mq A))) :
    R.Le (norm (qmF c 0 u)) (R.ofQ (mq (A ^ 0 * cxB (eMF (-c) (-(ofR (R.ofQ 0))) A)))) :=
  R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (li_pw_bd 0 u hu) (qj_eE_bd (-c) (R.ofQ 0) hu)
    (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq (A ^ 0))) (.const (mq (cxB (eMF (-c) (-(ofR (R.ofQ 0))) A)))))
      (e2 := .const (mq (A ^ 0 * cxB (eMF (-c) (-(ofR (R.ofQ 0))) A)))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring)))

/-- Continuity data of `qoF C c`. -/
def qo_loc {K : Nat} (hG : TDecay (gedgeF S0.adm) K) (C : R) (c : Cx) :
    (ω : Nat → Nat → Nat) ×' LocUC (qoF C c) ω :=
  ⟨_, locuc_add (locuc_cmul (ofR C) (qj_locuc (-c) (R.ofQ 0) 0)) (locuc_cmul (ofR (R.ofQ (-1)))
    (li_locuc_mul (B1 := fun A => 16 * K * spEB A) (B2 := fun A => A ^ 0 * cxB (eMF (-c) (-(ofR (R.ofQ 0))) A))
      (qsQ_locuc' hG) (qj_locuc (-c) (R.ofQ 0) 0) (fun A u hu => qm_Q_bd hG A u hu) (fun A u hu => qo_F_bd c A u hu)))⟩

/-! ## Real forms -/

theorem qo_negofR (x : R) : Eqv (-ofR x) (ofR (-x)) :=
  ⟨R.eqv_refl _, RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by simp only [RE.ev]; decide⟩

/-- **`uᵏe^{−cu}` is real for real `c`.** -/
theorem qo_mF_real (c : R) (k : Nat) (u : R) : Eqv (qmF (ofR c) k u) (ofR (R.pw u k * R.exp (-(c * u)))) := by
  show Eqv (ofR (R.pw u k) * exp ((-ofR c) * ofR u + (-(ofR (R.ofQ 0))) * exp (ofR u))) _
  have e1 : Eqv ((-ofR c) * ofR u + (-(ofR (R.ofQ 0))) * exp (ofR u)) (-(ofR c * ofR u)) :=
    CE.eqv [ofR c, ofR u, exp (ofR u)] (e1 := .add (.mul (.neg (.var 0)) (.var 1)) (.mul (.neg (.const 0)) (.var 2)))
      (e2 := .neg (.mul (.var 0) (.var 1))) (fun v => by cering) (fun v => by cering)
  have e2 : Eqv (-(ofR c * ofR u)) (ofR (-(c * u))) :=
    eqv_trans (neg_respects (eqv_symm (ofR_mul' c u))) (qo_negofR _)
  exact eqv_trans (mul_respects (eqv_refl _) (eqv_trans (exp_respects (eqv_trans e1 e2)) (exp_ofR _)))
    (eqv_symm (ofR_mul' _ _))

/-- `Re(C·m − Q·m) = (C − q)·E` for `Q = q`, `m = E` real. -/
theorem qo_re_gen (C : R) {Qv m : Cx} {q E : R} (hQ : Eqv Qv (ofR q)) (hm : Eqv m (ofR E)) :
    R.Eqv (ofR C * m + ofR (R.ofQ (-1)) * (Qv * m)).re ((C + -q) * E) := by
  have e : Eqv (ofR C * m + ofR (R.ofQ (-1)) * (Qv * m)) (ofR C * ofR E + ofR (R.ofQ (-1)) * (ofR q * ofR E)) :=
    add_respects (mul_respects (eqv_refl _) hm) (mul_respects (eqv_refl _) (mul_respects hQ hm))
  refine R.eqv_trans e.1 (RE.eqv [C, q, E]
    (e1 := .add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.const 0) (.const 0))))
      (.add (.mul (.const (-1)) (.add (.mul (.var 1) (.var 2)) (.neg (.mul (.const 0) (.const 0)))))
        (.neg (.mul (.const 0) (.add (.mul (.var 1) (.const 0)) (.mul (.const 0) (.var 2)))))))
    (e2 := .mul (.add (.var 0) (.neg (.var 1))) (.var 2)) fun v => by qrc)

theorem qo_re_oF (C : R) (σ : Q) (u : R) :
    R.Eqv (qoF C (ofR (R.ofQ σ)) u).re ((C + -qSh u) * (R.pw u 0 * R.exp (-(R.ofQ σ * u)))) :=
  qo_re_gen C (qsQ_real u) (qo_mF_real (R.ofQ σ) 0 u)

theorem qo_re_tF (C : R) (k : Nat) (u : R) :
    R.Eqv (qtF C k u).re ((C + -qSh u) * (R.pw u k * R.exp (-(R.ofQ 3 * u)))) :=
  qo_re_gen C (qsQ_real u) (qo_mF_real (R.ofQ 3) k u)

/-! ## The Taylor sum -/

/-- `(au)ᵏ/k! = tm a k · uᵏ`. -/
theorem qo_tq (a : Q) (u : R) : ∀ k, R.Eqv (R.tq k (R.ofQ a * u)) (R.ofQ (tm a k) * R.pw u k)
  | 0 => RE.eqv [] (e1 := .const 1) (e2 := .mul (.const 1) (.const 1)) fun v => by simp only [RE.ev]; decide
  | k + 1 => by
    show R.Eqv (R.tq k (R.ofQ a * u) * ((R.ofQ a * u) * R.ofQ (invSucc k)))
      (R.ofQ (tm a k * a * invSucc k) * (R.pw u k * u))
    refine R.eqv_trans (R.mul_respects (qo_tq a u k) (R.eqv_refl _)) ?_
    exact RE.eqv [R.pw u k, u] (e1 := .mul (.mul (.const (tm a k)) (.var 0)) (.mul (.mul (.const a) (.var 1))
        (.const (invSucc k)))) (e2 := .mul (.const (tm a k * a * invSucc k)) (.mul (.var 0) (.var 1))) fun v => by
      simp only [RE.ev]; generalize tm a k = T; generalize v 0 = p; generalize v 1 = x; unfold Q.Eqv invSucc
      simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring

/-- The `k`-th Taylor term at `0`, `e⁰·(au − 0)ᵏ/k!`. -/
theorem qo_tp (a : Q) (u : R) (k : Nat) :
    R.Eqv (R.exp (R.ofQ 0) * R.tp (R.ofQ 0) k (R.ofQ a * u)) (R.ofQ (tm a k) * R.pw u k) :=
  R.eqv_trans (R.mul_respects R.exp_zero (R.tq_respects k (RE.eqv [R.ofQ a * u] (e1 := .add (.var 0) (.neg (.const 0)))
    (e2 := .var 0) fun v => by qrc))) (R.eqv_trans (RE.eqv [R.tq k (R.ofQ a * u)] (e1 := .mul (.const 1) (.var 0))
      (e2 := .var 0) fun v => by qrc) (qo_tq a u k))

theorem qo_term (C : R) (a : Q) (k : Nat) (u : R) :
    R.Eqv (ofR (R.ofQ (tm a k)) * qtF C k u).re
      ((C + -qSh u) * (R.exp (-(R.ofQ 3 * u)) * (R.exp (R.ofQ 0) * R.tp (R.ofQ 0) k (R.ofQ a * u)))) := by
  have h1 := qo_re_tF C k u
  have h2 := qo_tp a u k
  show R.Eqv (R.ofQ (tm a k) * (qtF C k u).re + -(R.ofQ 0 * (qtF C k u).im)) _
  refine R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) h1) (R.eqv_refl _)) (R.eqv_trans ?_
    (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (R.eqv_symm h2))))
  exact RE.eqv [C + -qSh u, R.pw u k, R.exp (-(R.ofQ 3 * u)), (qtF C k u).im]
    (e1 := .add (.mul (.const (tm a k)) (.mul (.var 0) (.mul (.var 1) (.var 2)))) (.neg (.mul (.const 0) (.var 3))))
    (e2 := .mul (.var 0) (.mul (.var 2) (.mul (.const (tm a k)) (.var 1)))) fun v => by
      simp only [RE.ev]; generalize tm a k = T; generalize v 0 = x0; generalize v 1 = x1; generalize v 2 = x2
      generalize v 3 = x3; unfold Q.Eqv; simp only [mul_num, mul_den, add_num, add_den, neg_num, neg_den,
        Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring

/-- **`Re Σ_{k≤n} tm a k · qtF C k u = (C − qSh u)·e^{−3u}·Σ_{k≤n} (au)ᵏ/k!`.** -/
theorem qo_gsum_re (C : R) (a : Q) (u : R) : ∀ n,
    R.Eqv (dsum (fun k => ofR (R.ofQ (tm a k)) * qtF C k u) n).re
      ((C + -qSh u) * (R.exp (-(R.ofQ 3 * u)) * R.tsum (fun _ => R.exp) (R.ofQ 0) n (R.ofQ a * u)))
  | 0 => qo_term C a 0 u
  | n + 1 => by
    show R.Eqv ((dsum (fun k => ofR (R.ofQ (tm a k)) * qtF C k u) n).re + (ofR (R.ofQ (tm a (n + 1))) * qtF C (n + 1) u).re)
      ((C + -qSh u) * (R.exp (-(R.ofQ 3 * u)) * (R.tsum (fun _ => R.exp) (R.ofQ 0) n (R.ofQ a * u) +
        R.exp (R.ofQ 0) * R.tp (R.ofQ 0) (n + 1) (R.ofQ a * u))))
    refine R.eqv_trans (R.add_respects (qo_gsum_re C a u n) (qo_term C a (n + 1) u)) ?_
    exact RE.eqv [C + -qSh u, R.exp (-(R.ofQ 3 * u)), R.tsum (fun _ => R.exp) (R.ofQ 0) n (R.ofQ a * u),
        R.exp (R.ofQ 0) * R.tp (R.ofQ 0) (n + 1) (R.ofQ a * u)]
      (e1 := .add (.mul (.var 0) (.mul (.var 1) (.var 2))) (.mul (.var 0) (.mul (.var 1) (.var 3))))
      (e2 := .mul (.var 0) (.mul (.var 1) (.add (.var 2) (.var 3)))) fun v => by qrc

/-! ## The pointwise bound -/

/-- Real core: `F·e₃X ≤ F·e₃T + B·(Cb·t)` from `|X − T| ≤ Cb·t`. -/
theorem qo_core {F B e3 X T Cb t : R} (hF0 : R.Le (R.ofQ 0) F) (hFB : R.Le F B) (he0 : R.Le (R.ofQ 0) e3)
    (he1 : R.Le e3 (R.ofQ 1)) (hr : R.Le (R.abs (X + -T)) (Cb * t)) :
    R.Le (F * (e3 * X)) (F * (e3 * T) + B * (Cb * t)) := by
  have hFe : R.Le (F * e3) B := R.le_trans (R.mul_le_mul_left' hF0 he1) (R.le_of_eqv_of_le (RE.eqv [F]
    (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by qrc) hFB)
  have hn : R.Le (R.ofQ 0) (F * e3) := R.mul_nonneg hF0 he0
  have hd : R.Le (F * e3 * (X + -T)) (B * (Cb * t)) :=
    R.le_trans (R.mul_le_mul_left' hn (R.le_trans (R.le_abs_self' _) hr))
      (R.mul_le_mul_nonneg hFe (R.le_trans (R.abs_nonneg _) hr))
  refine R.le_trans (R.le_of_eqv (RE.eqv [F, e3, X, T] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
    (e2 := .add (.mul (.var 0) (.mul (.var 1) (.var 3))) (.mul (.mul (.var 0) (.var 1)) (.add (.var 2) (.neg (.var 3)))))
    fun v => by qrc)) (R.add_le_add (R.le_refl _) hd)

theorem qo_exp_split (σ : Q) (u : R) :
    R.Eqv (R.pw u 0 * R.exp (-(R.ofQ σ * u))) (R.exp (-(R.ofQ 3 * u)) * R.exp (R.ofQ (mq 3 + -σ) * u)) :=
  R.eqv_trans (RE.eqv [R.exp (-(R.ofQ σ * u))] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qrc)
    (R.eqv_trans (R.exp_respects (RE.eqv [u] (e1 := .neg (.mul (.const σ) (.var 0)))
      (e2 := .add (.neg (.mul (.const 3) (.var 0))) (.mul (.const (mq 3 + -σ)) (.var 0))) fun v => by
        simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, add_num, add_den,
          neg_num, neg_den, Int.natCast_mul, show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
        push_cast; iring)) (R.exp_add _ _))

theorem qo_exp3_le {u : R} (hu : R.Le (R.ofQ 0) u) : R.Le (R.exp (-(R.ofQ 3 * u))) (R.ofQ 1) :=
  R.le_trans (R.exp_mono (R.le_trans (R.neg_le_neg (R.mul_nonneg (R.ofQ_le (by decide)) hu))
    (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by simp only [RE.ev]; decide))))
    (R.le_of_eqv R.exp_zero)

/-- **The pointwise Taylor bound.** -/
theorem qo_pt (C : R) {σ : Q} (hσ0 : Q.Le 0 σ) (hσ3 : Q.Le σ (mq 3)) {U : Nat} {u : R} (hu0 : R.Le (R.ofQ 0) u)
    (huU : R.Le u (R.ofQ (mq U))) {B : R} (hF0 : R.Le (R.ofQ 0) (C + -qSh u)) (hFB : R.Le (C + -qSh u) B)
    (hU1 : 1 ≤ 3 * U) (n : Nat) :
    R.Le (qoF C (ofR (R.ofQ σ)) u).re
      ((dsum (fun k => ofR (R.ofQ (tm (mq 3 + -σ) k)) * qtF C k u) n).re +
        B * (R.ofQ (ofInt (Cbd (3 * U + 2) : Int)) * R.ofQ (tm (mq (3 * U)) (n + 1)))) := by
  have ha0 : Q.Le 0 (mq 3 + -σ) := by
    unfold Q.Le mq ofInt at *; simp only [add_num, add_den, neg_num, neg_den] at *; push_cast at *
    simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at *; omega
  have ha3 : Q.Le (mq 3 + -σ) (mq 3) := by
    unfold Q.Le mq ofInt at *; simp only [add_num, add_den, neg_num, neg_den] at *; push_cast at *
    simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at *; omega
  have hy0 : R.Le (R.ofQ 0) (R.ofQ (mq 3 + -σ) * u) := R.mul_nonneg (R.ofQ_le ha0) hu0
  have hyA : R.Le (R.ofQ (mq 3 + -σ) * u) (R.ofQ (mq (3 * U))) :=
    R.le_trans (rmul_le2 (R.ofQ_le ha3) huU (R.ofQ_le (by decide)) hu0) (R.le_trans (R.le_of_eqv (ofQ_mulE _ _))
      (R.ofQ_le (by unfold Q.Le mq ofInt; simp only [mul_num, mul_den]; push_cast; omega)))
  have habs : R.Le (R.abs (R.ofQ (mq 3 + -σ) * u)) (R.ofQ (mq (3 * U))) :=
    R.le_trans (R.le_of_eqv (R.abs_of_nonneg hy0)) hyA
  have h0A : R.Le (R.abs (R.ofQ 0)) (R.ofQ (mq (3 * U))) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .abs (.const 0)) (e2 := .const 0) fun v => by simp only [RE.ev]; decide))
      (R.ofQ_le (ofInt_nonneg _))
  have ht := R.exp_taylor hU1 h0A habs hy0 n
  have htq : R.Le (R.tp (R.ofQ 0) (n + 1) (R.ofQ (mq 3 + -σ) * u)) (R.ofQ (tm (mq (3 * U)) (n + 1))) :=
    R.le_trans (R.le_abs_self' _) (R.tq_bound_tm (R.le_of_eqv_of_le (R.abs_respects (RE.eqv [R.ofQ (mq 3 + -σ) * u]
      (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by qrc)) habs) (n + 1))
  have hr : R.Le (R.abs (R.exp (R.ofQ (mq 3 + -σ) * u) + -R.tsum (fun _ => R.exp) (R.ofQ 0) n (R.ofQ (mq 3 + -σ) * u)))
      (R.ofQ (ofInt (Cbd (3 * U + 2) : Int)) * R.ofQ (tm (mq (3 * U)) (n + 1))) :=
    R.le_trans ht (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) htq)
  have c := qo_core hF0 hFB (R.exp_nonneg _) (qo_exp3_le hu0) hr
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (qo_re_oF C σ u) (R.mul_respects (R.eqv_refl _) (qo_exp_split σ u))))
    (R.le_trans c (R.add_le_add (R.le_of_eqv (R.eqv_symm (qo_gsum_re C _ u n))) (R.le_refl _)))

end Cx

end TDLean.Constructive
