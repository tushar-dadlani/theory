/-
  TDLean.Constructive.CxQShiftL -- **W1109: `‖a_k‖ ≤ M·k!/3^{k+1}`** (move 16, option B, step 2, end of T3 of route T).

  `a_k = ∫_ℝ G(t)P_k(z_t) dt` (`Cx.qak`, W1106) is split at `|t| = 2`:
  * the middle `∫_{−2}^{2}` is the right side of `∮_{∂B} Φ_k = 0` (`Cx.qy_cauchy`, `Cx.qz_line`), so it is bounded by
    the three other sides of the box `B = [1/4, 3/4] × [−2, 2]`, where `|7/2 − 2w|, |5/2 + 2w| ≥ 3`
    (`Cx.qw_mid`: `≤ 10·B₀·2k!/3^{k+1}`, `B₀` the bound of `ĝ·ξ′·kern(ξ)` on `B`);
  * the tails `|t| ≥ 2` by the decay of `G` and `|3 ∓ iz_t| ≥ 3` there (`Cx.qw_tail`, through `Cx.LInt_tail`).
  * **`Cx.qa_bd`**: `∃ M, ∀ k, ‖a_k‖ ≤ M·k!/3^{k+1}`.

  Nothing here is progress on RH. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxQShiftK
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The first factor and the size of `Φ_k` on the sides -/

/-- `ĝ(z(w))·ξ′(w)·kern(ξ(w))` on the box, with its bound `B₀ = (qwH0 hl).B`. -/
def qwH0 {c : Nat} (hl : ∀ z, qyR.In z → R.Le (R.ofQ (invSucc c)) (norm (Xi z))) :
    (G : Cx → Cx) ×' HoloR qyR (fun z => adW S0.adm z * (Xid z * kern 0 0 (2 * (2 * c + 1) + 1 + 1) (Xi z))) G :=
  ⟨_, ((adWEnt S0.adm).holo qyR_bd).mul ((xidHolo qyR_bd).mul ((xiHolo qyR_bd).qykinv (Nat.le_refl _) hl))⟩

theorem qw_phi_bd {c : Nat} (hl : ∀ z, qyR.In z → R.Le (R.ofQ (invSucc c)) (norm (Xi z))) {z : Cx} (hz : qyR.In z)
    (hA : R.Le (R.ofQ (mq 9)) (normSq (qyA z))) (hB : R.Le (R.ofQ (mq 9)) (normSq (qyB z))) (k : Nat) :
    R.Le (norm (qyPhi (2 * (2 * c + 1) + 1 + 1) k z)) (R.ofQ (mq (qwH0 hl).2.B * (mq 2 * qzB k))) :=
  R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 ((qwH0 hl).2.bF z hz) (qz_P_bd (qy_lowA hz) (qy_lowB hz) hA hB k)
    (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)) (R.le_of_eqv (ofQ_mulE _ _)))

theorem qw_abs3 {x : R} {q : Q} (h : R.Eqv x (R.ofQ q)) (hq : Q.Le (mq 3) (Q.abs q)) : R.Le (R.ofQ (mq 3)) (R.abs x) :=
  R.le_trans (R.ofQ_le hq) (R.le_of_eqv (R.eqv_trans (RE.eqv [] (e1 := .const (Q.abs q)) (e2 := .abs (.const q))
    fun v => by simp only [RE.ev]; exact Q.eqv_refl _) (R.abs_respects (R.eqv_symm h))))

theorem qw_aff_val (a b c : Q) {x : R} (h : R.Eqv x (R.ofQ c)) : R.Eqv (R.ofQ a * x + R.ofQ b) (R.ofQ (a * c + b)) :=
  R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) h) (R.eqv_refl _))
    (RE.eqv [] (e1 := .add (.mul (.const a) (.const c)) (.const b)) (e2 := .const (a * c + b)) fun v => by
      simp only [RE.ev]; exact Q.eqv_refl _)

theorem qw_im_aff (a b : Q) (w : Cx) : R.Eqv (ofR (R.ofQ a) * w + ofR (R.ofQ b)).im (R.ofQ a * w.im + R.ofQ 0) :=
  RE.eqv [w.re, w.im] (e1 := .add (.add (.mul (.const a) (.var 1)) (.mul (.const 0) (.var 0))) (.const 0))
    (e2 := .add (.mul (.const a) (.var 1)) (.const 0)) fun v => by qrc

theorem qw_re9 {a b c : Q} {z : Cx} (hz : R.Eqv z.re (R.ofQ c)) (hq : Q.Le (mq 3) (Q.abs (a * c + b))) :
    R.Le (R.ofQ (mq 9)) (normSq (ofR (R.ofQ a) * z + ofR (R.ofQ b))) :=
  qz_nsq_re (qw_abs3 (R.eqv_trans (qy_re_aff a b z) (qw_aff_val a b c hz)) hq)

theorem qw_im9 {a b c : Q} {z : Cx} (hz : R.Eqv z.im (R.ofQ c)) (hq : Q.Le (mq 3) (Q.abs (a * c + 0))) :
    R.Le (R.ofQ (mq 9)) (normSq (ofR (R.ofQ a) * z + ofR (R.ofQ b))) :=
  qz_nsq_im (qw_abs3 (R.eqv_trans (qw_im_aff a b z) (qw_aff_val a 0 c hz)) hq)

/-- `e = B₀·2k!/3^{k+1}`. -/
abbrev qwE {c : Nat} (hl : ∀ z, qyR.In z → R.Le (R.ofQ (invSucc c)) (norm (Xi z))) (k : Nat) : Q :=
  mq (qwH0 hl).2.B * (mq 2 * qzB k)

theorem qwE_nonneg {c : Nat} (hl : ∀ z, qyR.In z → R.Le (R.ofQ (invSucc c)) (norm (Xi z))) (k : Nat) :
    Q.Le 0 (qwE hl k) := Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg (ofInt_nonneg _) (qzB_nonneg k))

/-! ## The middle part `∫_{−2}^{2}` -/

theorem qw_four {B Rr T L : Cx} (h : Eqv (B + Rr + -T + -L) (ofR (R.ofQ 0))) {b t l : R}
    (hb : R.Le (norm B) b) (ht : R.Le (norm T) t) (hl : R.Le (norm L) l) : R.Le (norm Rr) (b + t + l) := by
  have e : Eqv Rr (T + L + -B + (B + Rr + -T + -L)) :=
    CE.eqv [B, Rr, T, L] (e1 := .var 1) (e2 := .add (.add (.add (.var 2) (.var 3)) (.neg (.var 0)))
      (.add (.add (.add (.var 0) (.var 1)) (.neg (.var 2))) (.neg (.var 3))))
      (fun v => by cering) (fun v => by cering)
  have e2 : Eqv Rr (T + L + -B) := eqv_trans e (eqv_trans (add_respects (eqv_refl _) h)
    (CE.eqv [T + L + -B] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) (fun v => by cering)
      (fun v => by cering)))
  refine R.le_trans (R.le_of_eqv (norm_respects e2)) (R.le_trans (norm_add_le _ _) (R.le_trans
    (R.add_le_add (norm_add_le _ _) (R.le_of_eqv (norm_neg _))) (R.le_trans (R.add_le_add (R.add_le_add ht hl) hb)
      (R.le_of_eqv (RE.eqv [b, t, l] (e1 := .add (.add (.var 1) (.var 2)) (.var 0))
        (e2 := .add (.add (.var 0) (.var 1)) (.var 2)) fun v => by qrc)))))

theorem qw_sum {e X Y : Q} (he : Q.Le 0 e) (hX : Q.Le (X + X) 1) (hY : Q.Le (Y + Y) (mq 8)) :
    R.Le (R.ofQ (e * X + e * X) + R.ofQ (e * X + e * X) + R.ofQ (e * Y + e * Y)) (R.ofQ (mq 10 * e)) := by
  have g : ∀ Z : Q, R.Eqv (R.ofQ (e * Z + e * Z)) (R.ofQ e * R.ofQ (Z + Z)) := fun Z =>
    RE.eqv [] (e1 := .const (e * Z + e * Z)) (e2 := .mul (.const e) (.const (Z + Z))) fun v => by
      simp only [RE.ev]; generalize e = a; generalize Z = b; unfold Q.Eqv
      simp only [mul_num, mul_den, add_num, add_den, Int.natCast_mul]; push_cast; iring
  have m : ∀ {Z c : Q}, Q.Le (Z + Z) c → R.Le (R.ofQ (e * Z + e * Z)) (R.ofQ e * R.ofQ c) := fun hZ =>
    R.le_trans (R.le_of_eqv (g _)) (R.mul_le_mul_left' (R.ofQ_le he) (R.ofQ_le hZ))
  refine R.le_trans (R.add_le_add (R.add_le_add (m hX) (m hX)) (m hY)) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .add (.add (.mul (.const e) (.const 1)) (.mul (.const e) (.const 1))) (.mul (.const e) (.const (mq 8))))
    (e2 := .const (mq 10 * e)) fun v => by
      simp only [RE.ev]; generalize e = a; unfold Q.Eqv mq ofInt
      simp only [mul_num, mul_den, add_num, add_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; push_cast; iring

theorem qw_ci (X : Cx) : R.Le (norm X) (norm (cI * X)) := by
  have e : Eqv X (-(cI * (cI * X))) :=
    CE.eqv [X] (e1 := .var 0) (e2 := .neg (.mul .ci (.mul .ci (.var 0)))) (fun v => by cering) (fun v => by cering)
  refine R.le_trans (R.le_of_eqv (norm_respects e)) (R.le_trans (R.le_of_eqv (norm_neg _)) (R.le_trans (norm_mul_le _ _)
    (R.le_trans (R.mul_le_mul_nonneg norm_cI_le (norm_nonneg _)) (R.le_of_eqv (RE.eqv [norm (cI * X)]
      (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qrc)))))

theorem qw_vp_rE {q : Q} (h1 : Q.Le (-mq 2) q) (h2 : Q.Le q (mq 2)) :
    Eqv (vp qyR.x2 qyR.y1 qyR.y2 (R.ofQ q)) (rE (R.ofQ q)) :=
  ⟨R.ofQ_eqv (by decide), R.clampQ_eqv (R.ofQ_le h1) (R.ofQ_le h2)⟩

/-- **The middle part**: `‖∫_{−2}^{2} G(t)P_k(z_t) dt‖ ≤ 10·B₀·2k!/3^{k+1}`. -/
theorem qw_mid {K : Nat} (hG : TDecay (gedgeF S0.adm) K) {c : Nat}
    (hl : ∀ z, qyR.In z → R.Le (R.ofQ (invSucc c)) (norm (Xi z))) (k : Nat) :
    R.Le (norm (intI (fun t => gedgeF S0.adm t * qmP (qc_zim t) k) ((qa_loc hG k).2 (1 + 1))
      (negmq_abs_le (1 + 1)) (mq_abs_le (1 + 1)))) (R.ofQ (mq 10 * qwE hl k)) := by
  have H := (qyH hl k).2
  have hc := qy_cauchy hl k
  unfold rint at hc
  have he := qwE_nonneg hl k
  have bB := intI_bound (hp_uci (qyH hl k).2.uF (Q.le_refl _) (Q.le_of_lt qyR.hy) 2) qyR_bd.x1 qyR_bd.x2 he
    (fun y _ => qw_phi_bd hl (hp_in qyR (Q.le_refl _) (Q.le_of_lt qyR.hy) y)
      (qw_im9 (R.eqv_refl _) (by decide)) (qw_im9 (R.eqv_refl _) (by decide)) k)
  have bT := intI_bound (hp_uci (qyH hl k).2.uF (Q.le_of_lt qyR.hy) (Q.le_refl _) 2) qyR_bd.x1 qyR_bd.x2 he
    (fun y _ => qw_phi_bd hl (hp_in qyR (Q.le_of_lt qyR.hy) (Q.le_refl _) y)
      (qw_im9 (R.eqv_refl _) (by decide)) (qw_im9 (R.eqv_refl _) (by decide)) k)
  have bL := intI_bound (vp_uci (qyH hl k).2.uF (Q.le_refl _) (Q.le_of_lt qyR.hx) 2) qyR_bd.y1 qyR_bd.y2 he
    (fun y _ => R.le_trans (norm_mul_cI _) (qw_phi_bd hl (vp_in qyR (Q.le_refl _) (Q.le_of_lt qyR.hx) y)
      (qw_re9 (R.eqv_refl _) (by decide)) (qw_re9 (R.eqv_refl _) (by decide)) k))
  have hR := qw_four hc bB bT bL
  have hcong := intI_congr_on (vp_uci (qyH hl k).2.uF (Q.le_of_lt qyR.hx) (Q.le_refl _) 2)
    ((locuc_cmul cI (qa_loc hG k).2) (1 + 1)) qyR_bd.y1 qyR_bd.y2 (negmq_abs_le (1 + 1)) (mq_abs_le (1 + 1))
    (by decide) (fun q hq1 hq2 => eqv_trans (mul_respects (eqv_trans ((qyH hl k).2.eF (qw_vp_rE hq1 hq2))
      (qz_line hl (R.ofQ_le hq1) (R.ofQ_le hq2) k)) (eqv_refl _))
      (CE.eqv [gedgeF S0.adm (R.ofQ q) * qmP (qc_zim (R.ofQ q)) k] (e1 := .mul (.var 0) .ci) (e2 := .mul .ci (.var 0))
        (fun v => by cering) (fun v => by cering)))
  have hcm := intI_cmul cI ((qa_loc hG k).2 (1 + 1)) ((locuc_cmul cI (qa_loc hG k).2) (1 + 1))
    (negmq_abs_le (1 + 1)) (mq_abs_le (1 + 1))
  refine R.le_trans (qw_ci _) (R.le_trans (R.le_of_eqv (norm_respects (eqv_symm (eqv_trans hcong hcm))))
    (R.le_trans hR (qw_sum he (by decide) (by decide))))

/-! ## The tails and the bound -/

theorem qw_im_sq {C : Cx} {u : R} (h : R.Eqv (C.im * C.im) (R.ofQ (mq 4) * (R.abs u * R.abs u)))
    (hu : R.Le (R.ofQ (mq 2)) (R.abs u)) : R.Le (R.ofQ (mq 9)) (normSq C) := by
  have h4 : R.Le (R.ofQ (mq 4) * (R.ofQ (mq 2) * R.ofQ (mq 2))) (C.im * C.im) :=
    R.le_trans (R.mul_le_mul_left' (R.ofQ_le (by decide)) (rmul_le2 hu hu (R.abs_nonneg _) (R.ofQ_le (by decide))))
      (R.le_of_eqv (R.eqv_symm h))
  refine R.le_trans (R.le_trans (R.ofQ_le (show Q.Le (mq 9) (mq 16) by decide)) (R.le_trans (R.le_of_eqv (RE.eqv []
    (e1 := .const (mq 16)) (e2 := .add (.const 0) (.mul (.const (mq 4)) (.mul (.const (mq 2)) (.const (mq 2)))))
    fun v => by simp only [RE.ev]; decide)) (R.add_le_add (R.mul_self_nonneg C.re) h4))) (R.le_refl _)

theorem qw_zsq (u : R) : R.Eqv ((qsZ u).re * (qsZ u).re) (R.ofQ (mq 4) * (R.abs u * R.abs u)) :=
  R.eqv_trans (R.mul_respects (qf_zre u) (qf_zre u)) (R.eqv_trans (RE.eqv [u]
    (e1 := .mul (.mul (.const (mq 2)) (.var 0)) (.mul (.const (mq 2)) (.var 0)))
    (e2 := .mul (.const (mq 4)) (.mul (.var 0) (.var 0))) fun v => by
      simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]
      push_cast; iring) (R.mul_respects (R.eqv_refl _) (R.eqv_symm (abs_sq_eqv u))))

theorem qw_A9 {u : R} (hu : R.Le (R.ofQ (mq 2)) (R.abs u)) : R.Le (R.ofQ (mq 9)) (normSq (qmA (qsZ u))) :=
  qw_im_sq (R.eqv_trans (RE.eqv [(qsZ u).re, (qsZ u).im]
    (e1 := .mul (.add (.const 0) (.neg (.add (.mul (.const 0) (.var 1)) (.mul (.const 1) (.var 0)))))
      (.add (.const 0) (.neg (.add (.mul (.const 0) (.var 1)) (.mul (.const 1) (.var 0))))))
    (e2 := .mul (.var 0) (.var 0)) fun v => by qrc) (qw_zsq u)) hu

theorem qw_B9 {u : R} (hu : R.Le (R.ofQ (mq 2)) (R.abs u)) : R.Le (R.ofQ (mq 9)) (normSq (qmB (qsZ u))) :=
  qw_im_sq (R.eqv_trans (RE.eqv [(qsZ u).re, (qsZ u).im]
    (e1 := .mul (.add (.const 0) (.add (.mul (.const 0) (.var 1)) (.mul (.const 1) (.var 0))))
      (.add (.const 0) (.add (.mul (.const 0) (.var 1)) (.mul (.const 1) (.var 0)))))
    (e2 := .mul (.var 0) (.var 0)) fun v => by qrc) (qw_zsq u)) hu

/-- `c_T = K·2k!/3^{k+1}`. -/
abbrev qwT (K k : Nat) : Q := mq K * (mq 2 * qzB k)

theorem qw_tail_pt {K : Nat} (hG : TDecay (gedgeF S0.adm) K) (k i : Nat) (u : R)
    (hu : R.Le (R.ofQ (mq (1 + 1 + i))) (R.abs u)) :
    R.Le (norm (gedgeF S0.adm u * qmP (qc_zim u) k)) (R.ofQ (qwT K k) * r2 i) := by
  have hu2 : R.Le (R.ofQ (mq 2)) (R.abs u) := R.le_trans (R.ofQ_le (by unfold Q.Le mq ofInt; simp only; omega)) hu
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (R.le_trans (hG _ u hu)
    (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (r2_anti (Nat.le_add_left i (1 + 1)))))
    (qz_mP_bd (qc_zim u) (qw_A9 hu2) (qw_B9 hu2) k) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ _))
    (norm_nonneg _)) (R.le_of_eqv ?_))
  exact RE.eqv [r2 i] (e1 := .mul (.mul (.const (mq K)) (.var 0)) (.const (mq 2 * qzB k)))
    (e2 := .mul (.const (qwT K k)) (.var 0)) fun v => by
      simp only [RE.ev, qwT]; generalize v 0 = x; generalize mq 2 * qzB k = q; unfold Q.Eqv
      simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring

/-- **The tails**: `‖a_k − ∫_{−2}^{2}‖ ≤ 8·K·2k!/3^{k+1}`. -/
theorem qw_tail {K : Nat} (hG : TDecay (gedgeF S0.adm) K) (k : Nat) :
    R.Le (norm (qak hG k + -intI (fun t => gedgeF S0.adm t * qmP (qc_zim t) k) ((qa_loc hG k).2 (1 + 1))
      (negmq_abs_le (1 + 1)) (mq_abs_le (1 + 1))))
      ((R.ofQ (mq 2) * R.ofQ (qwT K k)) * R.ofQ (mq (0 + 2)) + (R.ofQ (mq 2) * R.ofQ (qwT K k)) * R.ofQ (mq (0 + 2))) :=
  LInt_tail (qa_loc hG k).2 (qa_dec hG k) 1
    (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg (ofInt_nonneg _) (qzB_nonneg k)))) (qw_tail_pt hG k)

theorem qw_final (K B : Nat) (q : Q) :
    R.Eqv (R.ofQ (mq 10 * (mq B * (mq 2 * q))) + ((R.ofQ (mq 2) * R.ofQ (mq K * (mq 2 * q))) * R.ofQ (mq (0 + 2)) +
        (R.ofQ (mq 2) * R.ofQ (mq K * (mq 2 * q))) * R.ofQ (mq (0 + 2))))
      (R.ofQ (mq (16 * K + 20 * B) * q)) :=
  RE.eqv [] (e1 := .add (.const (mq 10 * (mq B * (mq 2 * q)))) (.add (.mul (.mul (.const (mq 2)) (.const (mq K * (mq 2 * q)))) (.const (mq (0 + 2))))
      (.mul (.mul (.const (mq 2)) (.const (mq K * (mq 2 * q)))) (.const (mq (0 + 2))))))
    (e2 := .const (mq (16 * K + 20 * B) * q)) fun v => by
      simp only [RE.ev]; generalize q = x; unfold Q.Eqv mq ofInt
      simp only [mul_num, mul_den, add_num, add_den, Int.natCast_mul, Int.natCast_add]; push_cast; iring

/-- **`‖a_k‖ ≤ M·k!/3^{k+1}`** with `M = 16K + 20B₀`, for a lower bound `1/(c+1)` of `ξ` on the box. -/
theorem qa_bd_of {K : Nat} (hG : TDecay (gedgeF S0.adm) K) {c : Nat}
    (hl : ∀ z, qyR.In z → R.Le (R.ofQ (invSucc c)) (norm (Xi z))) (k : Nat) :
    R.Le (norm (qak hG k)) (R.ofQ (mq (16 * K + 20 * (qwH0 hl).2.B) * qzB k)) :=
  R.le_trans (norm_split_le _ _) (R.le_trans (R.add_le_add (qw_mid hG hl k) (qw_tail hG k))
    (R.le_of_eqv (qw_final K _ _)))

/-- **`∃ M, ∀ k, ‖a_k‖ ≤ M·k!/3^{k+1}`** (`k!/3^{k+1} = μ_k(3)`, `Cx.qzB`). -/
theorem qa_bd {K : Nat} (hG : TDecay (gedgeF S0.adm) K) : ∃ M : Nat, ∀ k, R.Le (norm (qak hG k)) (R.ofQ (mq M * qzB k)) :=
  ⟨_, qa_bd_of hG (fun _ hz => qy_low hz)⟩

end Cx

end TDLean.Constructive
