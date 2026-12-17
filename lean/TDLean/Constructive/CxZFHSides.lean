/-
  TDLean.Constructive.CxZFHSides -- **W401: the sides of the Perron contour**.

  * `Cx.norm_mul_inv_le2`: `‖z‖·‖1/z‖ ≤ 2` (the `ℓ¹` norm is within `√2` of the modulus), so `|G′| ≤ L|G|` gives
    `‖G′/G‖ ≤ 2L` (`Cx.ZFC.gqT_bd`);
  * `Cx.kern_far_D`, `Cx.kern_far_q`: the kernels are `≤ 2/D` at distance `D` from their poles;
  * pointwise bounds on the three far sides of the rectangle, with `x^s/s` decaying like `2^{−k}` on the left side
    above height `2^k` (the input of `Cx.dyad_pos`, `Cx.dyad_neg`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZFHCont
import TDLean.Constructive.CxDyadic
import TDLean.Constructive.CxPNTSides
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **`‖z‖·‖1/z‖ ≤ 2`.** -/
theorem norm_mul_inv_le2 (z : Cx) (a : Apart0 z) : R.Le (norm z * norm (inv z a)) (R.ofQ 2) := by
  have hI := R.inv_nonneg (normSq z) (normSqPB a)
  have hNI := R.mul_inv (normSq z) (normSqPB a)
  have hX2 := R.le_of_le_of_eqv (sq_le_two_sq (R.abs z.re) (R.abs z.im)) (R.add_respects
    (R.add_respects (abs_sq_eqv _) (abs_sq_eqv _)) (R.add_respects (abs_sq_eqv _) (abs_sq_eqv _)))
  refine R.le_of_eqv_of_le (R.mul_respects (R.eqv_refl _) (norm_inv_eqv z a)) ?_
  change R.Le ((R.abs z.re + R.abs z.im) * ((R.abs z.re + R.abs z.im) * R.inv (normSq z) (normSqPB a))) _
  generalize R.inv (normSq z) (normSqPB a) = I at hI hNI ⊢
  unfold normSq at hNI
  generalize z.re * z.re + z.im * z.im = N at hNI hX2
  generalize R.abs z.re + R.abs z.im = X at hX2 ⊢
  refine R.le_trans (R.le_of_eqv (RE.eqv [X, I] (e1 := .mul (.var 0) (.mul (.var 0) (.var 1)))
    (e2 := .mul (.mul (.var 0) (.var 0)) (.var 1)) fun v => by qring)) (R.le_trans (R.mul_le_mul_nonneg hX2 hI)
      (R.le_of_eqv (R.eqv_trans (RE.eqv [N, I] (e1 := .mul (.add (.var 0) (.var 0)) (.var 1))
        (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))) fun v => by qring)
        (R.eqv_trans (R.add_respects hNI hNI) (RE.eqv [] (e1 := .add (.const 1) (.const 1))
          (e2 := .const 2) fun v => by simp only [RE.ev]; unfold Q.Eqv; decide)))))

/-- `‖D/G‖ ≤ 2L` from `‖D‖ ≤ L‖G‖`. -/
theorem ratio_le {D G : Cx} (a : Apart0 G) {L : R} (hL0 : R.Le (R.ofQ 0) L) (h : R.Le (norm D) (L * norm G)) :
    R.Le (norm (D * inv G a)) (L * R.ofQ 2) :=
  R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_nonneg h (norm_nonneg _)) (R.le_trans (R.le_of_eqv
    (RE.eqv [L, norm G, norm (inv G a)] (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2))
      (e2 := .mul (.var 0) (.mul (.var 1) (.var 2))) fun v => by qring)) (R.mul_le_mul_left' hL0 (norm_mul_inv_le2 G a))))

/-- **A kernel at distance `δ > 0` from its pole is at most `2/δ`.** -/
theorem kern_far_q {px py : Q} {E : Nat} {δ : Q} (hδ : 0 < δ.num) {z : Cx} (hfar : Far px py E z)
    (hd : R.Le (R.ofQ δ) (norm (z + -ctr px py))) :
    R.Le (norm (kern px py (E + 1) z)) (R.ofQ (mq 2 * Q.inv δ hδ)) :=
  norm_invW_le (kern_mul (far_dsq (Nat.le_refl _) hfar)) hδ hd

theorem nrm_ge_im (z : Cx) (p : Q × Q) : R.Le (R.abs (z.im + -R.ofQ p.2)) (norm (z + -ctr p.1 p.2)) :=
  abs_im_le (z + -ctr p.1 p.2)

theorem nrm_ge_re (z : Cx) (p : Q × Q) : R.Le (R.abs (z.re + -R.ofQ p.1)) (norm (z + -ctr p.1 p.2)) :=
  abs_re_le (z + -ctr p.1 p.2)

theorem inv_mq_eqv (D : Nat) (hD : 1 ≤ D) : Q.Eqv (Q.inv (mq D) (mq_pos D hD)) (invSucc (D - 1)) := by
  unfold Q.Eqv Q.inv mq ofInt invSucc; simp only
  have : D - 1 + 1 = D := by omega
  rw [this]; simp

theorem invSucc_num_pos (n : Nat) : 0 < (invSucc n).num := by show (0 : Int) < 1; exact Int.one_pos

theorem inv_invSucc_eqv (n : Nat) : Q.Eqv (Q.inv (invSucc n) (invSucc_num_pos n)) (mq (n + 1)) := by
  unfold Q.Eqv Q.inv invSucc mq ofInt; simp

theorem xlog_nonneg (N : Nat) : R.Le (R.ofQ 0) (xlog N) := by
  unfold xlog; exact R.sub_nonneg (R.lnat_le (by omega))

/-- **`∮` minus the right side**, with the left side bounded as an integral. -/
theorem rint_sub_right3 {F : Cx → Cx} {r : Rct} {ω : Nat → Nat} (hF : UCS r.In F ω) {M : Nat} (hM : r.Bd M)
    {eH : R} (heH : R.Le (R.ofQ 0) eH)
    (hb : ∀ t, R.Le (norm (F (hp r.y1 r.x1 r.x2 t))) eH ∧ R.Le (norm (F (hp r.y2 r.x1 r.x2 t))) eH) {Lf : R}
    (hLf : R.Le (norm (intI (fun t => F (vp r.x1 r.y1 r.y2 t) * cI)
      (vp_uci hF (Q.le_refl _) (Q.le_of_lt r.hx) M) hM.y1 hM.y2)) Lf) :
    R.Le (norm (rint F r hF hM + -intI (fun t => F (vp r.x2 r.y1 r.y2 t) * cI)
        (vp_uci hF (Q.le_of_lt r.hx) (Q.le_refl _) M) hM.y1 hM.y2))
      ((eH * R.ofQ (Q.abs (r.x2 - r.x1)) + eH * R.ofQ (Q.abs (r.x2 - r.x1))) +
        (eH * R.ofQ (Q.abs (r.x2 - r.x1)) + eH * R.ofQ (Q.abs (r.x2 - r.x1))) + Lf) := by
  have b1 := intI_bound_R (hp_uci hF (Q.le_refl _) (Q.le_of_lt r.hy) M) hM.x1 hM.x2 heH fun t _ => (hb t).1
  have b3 := intI_bound_R (hp_uci hF (Q.le_of_lt r.hy) (Q.le_refl _) M) hM.x1 hM.x2 heH fun t _ => (hb t).2
  exact R.le_of_eqv_of_le (norm_respects (sub_right_alg _ _ _ _)) (R.le_trans (norm3 _ _ _)
    (R.add_le_add (R.add_le_add b1 b3) hLf))

theorem k12_eqv {z : Cx} (h0 : Far 0 0 0 z) (h1 : Far 0 0 1 z) :
    Eqv (kern 0 0 (1 + 1) z) (kern 0 0 (0 + 1) z) :=
  eqv_trans (kern_eq_inv (far_dsq (Nat.le_refl 1) h1) ⟨1, far_norm h1⟩)
    (eqv_trans (inv_respects (eqv_refl _) _ ⟨0, far_norm h0⟩) (eqv_symm (kern_eq_inv (far_dsq (Nat.le_refl 0) h0) _)))

theorem fx_g_alg (A E K2 K1 I : Cx) (h : Eqv K2 K1) : Eqv ((A * (E * K2)) * I) (A * ((E * K1) * I)) :=
  eqv_trans (mul_assoc _ _ _) (mul_respects (eqv_refl A) (mul_respects (mul_respects (eqv_refl E) h) (eqv_refl I)))

namespace ZFC

variable (P : ZFC)

/-- **The log-derivative hypothesis** `|G′| ≤ L|G|` on the rectangle (supplied by `Cx.zeta_ld_log`). -/
abbrev LdHyp (L : Nat) : Prop := ∀ s (h : P.rP.In s),
  R.Le (norm (eta 1 P.reg.S s (P.reg.edom s (P.rP_in h)).1 (P.reg.edom s (P.rP_in h)).2 +
      (s + -ofR (R.ofQ 1)) * etaD 1 P.reg.S s (P.reg.edom s (P.rP_in h)).1 (P.reg.edom s (P.rP_in h)).2))
    (R.ofQ (mq L) * norm (ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) *
      eta 1 P.reg.S s (P.reg.edom s (P.rP_in h)).1 (P.reg.edom s (P.rP_in h)).2))

/-- **`‖Q‖ ≤ 2L`** on the rectangle. -/
theorem gqT_bd {L : Nat} (hL : P.LdHyp L) {z : Cx} (hz : P.rP.In z) :
    R.Le (norm (P.gqT z)) (R.ofQ (mq L) * R.ofQ 2) :=
  R.le_of_eqv_of_le (norm_respects (P.gqT_eq (P.rP_in hz))) (R.le_of_eqv_of_le (norm_neg _)
    (ratio_le _ (R.ofQ_le (ofInt_nonneg _)) (hL z hz)))

theorem fx_bd {N : Nat} {z : Cx} {A k1 E k0 : R} (hq : R.Le (norm (P.gqT z)) A)
    (h1 : R.Le (norm (kern 1 0 (P.E1 + 1) z)) k1) (hE : R.Le (norm (ePow (xlog N) z)) E)
    (h0 : R.Le (norm (kern 0 0 (1 + 1) z)) k0) (hE0 : R.Le (R.ofQ 0) E) (hk00 : R.Le (R.ofQ 0) k0) :
    R.Le (norm (P.Fx N z)) ((A + k1) * (E * k0)) :=
  R.le_trans (norm_mul_le _ _) (rmul_le2 (R.le_trans (norm_add_le _ _) (R.add_le_add hq h1))
    (R.le_trans (norm_mul_le _ _) (rmul_le2 hE h0 hE0 (norm_nonneg _)))
    (R.le_trans (R.add_nonneg' (norm_nonneg _) (norm_nonneg _)) (R.add_le_add hq h1)) (norm_nonneg _))

theorem k2T_nonneg (T : Nat) : Q.Le 0 (mq 2 * Q.inv (mq (T + 2)) (mq_pos (T + 2) (by omega))) :=
  Q.mul_nonneg (ofInt_nonneg 2) (Q.le_of_le_of_eqv (invSucc_nonneg (T + 2 - 1)) (Q.eqv_symm (inv_mq_eqv (T + 2) (by omega))))

/-- The horizontal-side bound `(2L + 2/(T+2)) · 2x^c · 2/(T+2)`. -/
abbrev eHz (N L : Nat) : R :=
  (R.ofQ (mq L) * R.ofQ 2 + R.ofQ (mq 2 * Q.inv (mq (P.T + 2)) (mq_pos (P.T + 2) (by omega)))) *
    (R.ofQ (mq 2) * R.exp (R.ofQ (cj P.jc) * xlog N) * R.ofQ (mq 2 * Q.inv (mq (P.T + 2)) (mq_pos (P.T + 2) (by omega))))

theorem eHz_nonneg (N L : Nat) : R.Le (R.ofQ 0) (P.eHz N L) :=
  R.mul_nonneg (R.add_nonneg' (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (by decide)))
    (R.ofQ_le (k2T_nonneg _))) (R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _))
      (R.ofQ_le (k2T_nonneg _)))

/-- **The top side.** -/
theorem top_bd {N L : Nat} (hL : P.LdHyp L) (t : R) :
    R.Le (norm (P.Fx N (hp P.rP.y2 P.rP.x1 P.rP.x2 t))) (P.eHz N L) := by
  have hz : P.rP.In (hp P.rP.y2 P.rP.x1 P.rP.x2 t) := hp_in _ (Q.le_of_lt P.rP.hy) (Q.le_refl _) t
  have him : R.Le (R.ofQ (mq (P.T + 2))) (R.abs ((hp P.rP.y2 P.rP.x1 P.rP.x2 t).im + -R.ofQ 0)) :=
    farLo (q_far2 P.T) (x := (hp P.rP.y2 P.rP.x1 P.rP.x2 t).im) (R.le_refl _)
  exact P.fx_bd (P.gqT_bd hL hz) (kern_far_gen P.E1 (by omega) (Or.inr him))
    (ePow_bd (reℓ_le_pos (xlog_nonneg N) hz.1.2)) (kern_far_gen 1 (by omega) (Or.inr him))
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _)) (R.ofQ_le (k2T_nonneg _))

/-- **The bottom side.** -/
theorem bot_bd {N L : Nat} (hL : P.LdHyp L) (t : R) :
    R.Le (norm (P.Fx N (hp P.rP.y1 P.rP.x1 P.rP.x2 t))) (P.eHz N L) := by
  have hz : P.rP.In (hp P.rP.y1 P.rP.x1 P.rP.x2 t) := hp_in _ (Q.le_refl _) (Q.le_of_lt P.rP.hy) t
  have him : R.Le (R.ofQ (mq (P.T + 2))) (R.abs ((hp P.rP.y1 P.rP.x1 P.rP.x2 t).im + -R.ofQ 0)) :=
    farHi (q_far1 P.T) (x := (hp P.rP.y1 P.rP.x1 P.rP.x2 t).im) (R.le_refl _)
  exact P.fx_bd (P.gqT_bd hL hz) (kern_far_gen P.E1 (by omega) (Or.inr him))
    (ePow_bd (reℓ_le_pos (xlog_nonneg N) hz.1.2)) (kern_far_gen 1 (by omega) (Or.inr him))
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _)) (R.ofQ_le (k2T_nonneg _))

/-- The left-side factor `(2L + 2(E₁+1)) · 2x^{σ₁}`. -/
abbrev aL (N L : Nat) : R :=
  (R.ofQ (mq L) * R.ofQ 2 + R.ofQ (mq 2 * Q.inv (invSucc P.E1) (invSucc_num_pos _))) *
    (R.ofQ (mq 2) * R.exp (R.ofQ (σ1 P.σR P.mP) * xlog N))

theorem aL_nonneg (N L : Nat) : R.Le (R.ofQ 0) (P.aL N L) :=
  R.mul_nonneg (R.add_nonneg' (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (by decide)))
    (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg 2) (Q.le_of_le_of_eqv (ofInt_nonneg (P.E1 + 1))
      (Q.eqv_symm (inv_invSucc_eqv _)))))) 
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _))

/-- **The left side, pointwise**: `‖F(σ₁ + it)‖ ≤ aL · k` for any bound `k` of `‖1/s‖`. -/
theorem left_pt {N L : Nat} (hL : P.LdHyp L) (t : R) {k0 : R} (hk00 : R.Le (R.ofQ 0) k0)
    (hk0 : R.Le (norm (kern 0 0 (1 + 1) (vp P.rP.x1 P.rP.y1 P.rP.y2 t))) k0) :
    R.Le (norm (P.Fx N (vp P.rP.x1 P.rP.y1 P.rP.y2 t))) (P.aL N L * k0) := by
  have hz : P.rP.In (vp P.rP.x1 P.rP.y1 P.rP.y2 t) := vp_in _ (Q.le_refl _) (Q.le_of_lt P.rP.hx) t
  have hre : R.Le (R.ofQ (invSucc P.E1)) (R.abs ((vp P.rP.x1 P.rP.y1 P.rP.y2 t).re + -R.ofQ 1)) :=
    farHi (Q.le_trans (Q.le_of_lt P.hE1a) (Q.le_of_eqv (Q.eqv_refl _)))
      (x := (vp P.rP.x1 P.rP.y1 P.rP.y2 t).re) (R.le_refl _)
  have k1 := kern_far_q (px := 1) (py := 0) (E := P.E1) (δ := invSucc P.E1) (invSucc_num_pos _)
    (Or.inl hre) (R.le_trans hre (nrm_ge_re _ (1, 0)))
  have hE : R.Le (norm (ePow (xlog N) (vp P.rP.x1 P.rP.y1 P.rP.y2 t)))
      (R.ofQ (mq 2) * R.exp (R.ofQ (σ1 P.σR P.mP) * xlog N)) :=
    ePow_bd (z := vp P.rP.x1 P.rP.y1 P.rP.y2 t) (c := σ1 P.σR P.mP) (R.le_refl _)
  refine R.le_trans (P.fx_bd (P.gqT_bd hL hz) k1 hE hk0 (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _))
    hk00) (R.le_of_eqv ?_)
  exact RE.eqv [R.ofQ (mq L) * R.ofQ 2, R.exp (R.ofQ (σ1 P.σR P.mP) * xlog N), k0]
    (e1 := .mul (.add (.var 0) (.const (mq 2 * Q.inv (invSucc P.E1) (invSucc_num_pos _))))
      (.mul (.mul (.const (mq 2)) (.var 1)) (.var 2)))
    (e2 := .mul (.mul (.add (.var 0) (.const (mq 2 * Q.inv (invSucc P.E1) (invSucc_num_pos _))))
      (.mul (.const (mq 2)) (.var 1))) (.var 2)) fun v => by qring

/-! ### The left side, integrated -/

theorem Fx_respects (N : Nat) {a b : Cx} (h : Eqv a b) : Eqv (P.Fx N a) (P.Fx N b) :=
  mul_respects (add_respects (P.gqT_respects h) (kern_respects _ _ _ h)) (Hx_respects N h)

theorem vp_respects_t (x a b : Q) {t t' : R} (h : R.Eqv t t') : Eqv (vp x a b t) (vp x a b t') :=
  ⟨R.eqv_refl _, R.clampQ_respects _ _ h⟩

/-- The left-side integrand. -/
abbrev hL (N : Nat) (t : R) : Cx := P.Fx N (vp P.rP.x1 P.rP.y1 P.rP.y2 t) * cI

theorem hL_respects (N : Nat) (x y : R) (h : R.Eqv x y) : Eqv (P.hL N x) (P.hL N y) :=
  mul_respects (P.Fx_respects N (vp_respects_t _ _ _ h)) (eqv_refl _)

theorem k0_dy (k : Nat) {z : Cx} (hz : R.Le (R.ofQ (mq (2 ^ k))) (R.abs (z.im + -R.ofQ 0))) :
    R.Le (norm (kern 0 0 (1 + 1) z)) (R.ofQ (mq 2 * invSucc (2 ^ k - 1))) :=
  R.le_trans (kern_far_gen 1 Nat.one_le_two_pow (Or.inr hz)) (R.ofQ_le (Q.le_of_eqv
    (Q.mul_respects (Q.eqv_refl _) (inv_mq_eqv _ Nat.one_le_two_pow))))

theorem clamp_mid {a b : Q} {t : R} (h1 : R.Le (R.ofQ a) t) (h2 : R.Le t (R.ofQ b)) : R.Eqv (R.clampQ a b t) t :=
  R.clampQ_eqv h1 h2

theorem dy_eq (A : R) (k : Nat) : R.Eqv (A * R.ofQ (mq 2 * invSucc (2 ^ k - 1))) ((A * R.ofQ (mq 2)) * R.ofQ (invSucc (2 ^ k - 1))) :=
  RE.eqv [A] (e1 := .mul (.var 0) (.const (mq 2 * invSucc (2 ^ k - 1))))
    (e2 := .mul (.mul (.var 0) (.const (mq 2))) (.const (invSucc (2 ^ k - 1)))) fun v => by qrp

theorem q_ym1 (T : Nat) : Q.Le (-mq (T + 2)) (-1) := by
  unfold Q.Le mq ofInt; simp only [neg_num, neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
  push_cast; omega
theorem q_1y (T : Nat) : Q.Le 1 (mq (T + 2)) := by
  unfold Q.Le mq ofInt; simp only [show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega

/-- **The left side**: `‖∫ F(σ₁ + it) i dt‖ ≤ (16K + 24)·aL` for `T + 2 ≤ 2^K`. -/
theorem left_int {N L : Nat} (hL : P.LdHyp L) {ω : Nat → Nat} (hF : UCS P.rP.In (P.Fx N) ω) (K : Nat)
    (hK : P.T + 2 ≤ 2 ^ K) :
    R.Le (norm (intI (fun t => P.Fx N (vp P.rP.x1 P.rP.y1 P.rP.y2 t) * cI)
        (vp_uci hF (Q.le_refl _) (Q.le_of_lt P.rP.hx) (P.T + 4)) P.rP_bd.y1 P.rP_bd.y2))
      (R.ofQ (mq (16 * K + 24)) * P.aL N L) := by
  have hh := vp_uci hF (Q.le_refl _) (Q.le_of_lt P.rP.hx) (P.T + 4)
  have hhe := P.hL_respects N
  have aL0 := P.aL_nonneg N L
  have hB0 : R.Le (R.ofQ 0) (P.aL N L * R.ofQ (mq 2)) := R.mul_nonneg aL0 (R.ofQ_le (ofInt_nonneg _))
  have hm1 : Q.Le (Q.abs (-1)) (mq (P.T + 4)) := Q.le_trans (by unfold Q.Le Q.abs; decide) (q_1y (P.T + 2))
  have h1 : Q.Le (Q.abs 1) (mq (P.T + 4)) := Q.le_trans (by unfold Q.Le Q.abs; decide) (q_1y (P.T + 2))
  have hKq : Q.Le (mq (P.T + 2)) (mq (2 ^ K)) := ofInt_le (Int.ofNat_le.mpr hK)
  -- the decay above height `2^k`
  have hpos : ∀ (k : Nat) (t : R), R.Le (R.ofQ (mq (2 ^ k))) t → R.Le t (R.ofQ (mq (P.T + 2))) →
      R.Le (norm (P.hL N t)) ((P.aL N L * R.ofQ (mq 2)) * R.ofQ (invSucc (2 ^ k - 1))) := fun k t ht htU => by
    have hlo : R.Le (R.ofQ (-mq (P.T + 2))) t := R.le_trans (R.ofQ_le (Q.le_trans (q_ym1 P.T)
      (Q.le_trans (by decide) (q_one_le_p2 k)))) ht
    have hc := clamp_mid hlo htU
    have him : R.Le (R.ofQ (mq (2 ^ k))) (R.abs ((vp P.rP.x1 P.rP.y1 P.rP.y2 t).im + -R.ofQ 0)) :=
      R.le_trans (R.le_trans ht (R.le_of_eqv (R.eqv_symm (R.eqv_trans (R.add_respects hc (R.eqv_refl _))
        (RE.eqv [t] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by qr2)))))
        (R.le_abs_self' _)
    exact R.le_trans (norm_mul_cI _) (R.le_trans (P.left_pt hL t (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _)
      (invSucc_nonneg _))) (k0_dy k him)) (R.le_of_eqv (dy_eq _ k)))
  have hneg : ∀ (k : Nat) (t : R), R.Le t (-R.ofQ (mq (2 ^ k))) → R.Le (-R.ofQ (mq (P.T + 2))) t →
      R.Le (norm (P.hL N t)) ((P.aL N L * R.ofQ (mq 2)) * R.ofQ (invSucc (2 ^ k - 1))) := fun k t ht htU => by
    have hlo : R.Le (R.ofQ (-mq (P.T + 2))) t := R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .const (-mq (P.T + 2))) (e2 := .neg (.const (mq (P.T + 2)))) fun _ => Q.eqv_refl _)) htU
    have hhi : R.Le t (R.ofQ (mq (P.T + 2))) := R.le_trans ht (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .neg (.const (mq (2 ^ k)))) (e2 := .const (-mq (2 ^ k))) fun _ => Q.eqv_refl _))
      (R.ofQ_le (Q.le_trans (Q.le_trans (Q.neg_le_neg' (q_one_le_p2 k)) (by decide)) (q_1y P.T))))
    have hc := clamp_mid hlo hhi
    have him : R.Le (R.ofQ (mq (2 ^ k))) (R.abs ((vp P.rP.x1 P.rP.y1 P.rP.y2 t).im + -R.ofQ 0)) := by
      refine R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq (2 ^ k)))
        (e2 := .neg (.neg (.const (mq (2 ^ k))))) fun v => by qr2)) (R.neg_le_neg ht)) ?_
      refine R.le_trans (R.le_of_eqv (R.eqv_symm (R.eqv_trans (R.neg_respects (R.add_respects hc (R.eqv_refl _)))
        (RE.eqv [t] (e1 := .neg (.add (.var 0) (.neg (.const 0)))) (e2 := .neg (.var 0)) fun v => by qr2))))
        (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.abs_neg_eqv _)))
    exact R.le_trans (norm_mul_cI _) (R.le_trans (P.left_pt hL t (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _)
      (invSucc_nonneg _))) (k0_dy k him)) (R.le_of_eqv (dy_eq _ k)))
  -- the pieces
  have dP := dyad_pos hh hhe hB0 hpos h1 K (q_1y P.T) hKq (Q.le_refl _) P.rP_bd.y2
  have dN := dyad_neg hh hhe hB0 hneg h1 K (q_1y P.T) hKq (Q.le_refl _) P.rP_bd.y2 P.rP_bd.y1 hm1
  have hmid : ∀ t, R.Le (R.ofQ (-1)) t → R.Le t (R.ofQ 1) → R.Le (norm (P.hL N t)) (P.aL N L * R.ofQ (mq 4)) :=
    fun t _ _ => by
      have hz : P.rP.In (vp P.rP.x1 P.rP.y1 P.rP.y2 t) := vp_in _ (Q.le_refl _) (Q.le_of_lt P.rP.hx) t
      have hre : R.Le (R.ofQ (invSucc 1)) (R.abs ((vp P.rP.x1 P.rP.y1 P.rP.y2 t).re + -R.ofQ 0)) :=
        farLo (Q.le_trans (Q.le_of_eqv (Q.zero_add_eqv _)) P.σ1_ge_half)
          (x := (vp P.rP.x1 P.rP.y1 P.rP.y2 t).re) (R.le_refl _)
      have k0 := kern_far_q (px := 0) (py := 0) (E := 1) (δ := invSucc 1) (invSucc_num_pos 1) (Or.inl hre)
        (R.le_trans hre (nrm_ge_re _ (0, 0)))
      exact R.le_trans (norm_mul_cI _) (R.le_trans (P.left_pt hL t (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _)
        (Q.le_of_le_of_eqv (ofInt_nonneg 2) (Q.eqv_symm (inv_invSucc_eqv 1))))) k0)
        (R.mul_le_mul_left' aL0 (R.ofQ_le (Q.le_of_eqv (by
          unfold Q.Eqv Q.inv invSucc mq ofInt; simp only [mul_num, mul_den]; decide)))))
  have dM := intI_piece hh hhe (show Q.Le (-1) 1 by decide) hm1 h1
    (R.mul_nonneg aL0 (R.ofQ_le (ofInt_nonneg _))) hmid
  have e1 := intI_split hh hhe P.rP_bd.y1 hm1 P.rP_bd.y2
    (show Q.Lt (-mq (P.T + 2)) (-1) by unfold Q.Lt mq ofInt; simp only [neg_num, neg_den,
      show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega)
    (show Q.Lt (-1) (mq (P.T + 2)) by unfold Q.Lt mq ofInt; simp only [neg_num, neg_den,
      show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega)
  have e2 := intI_split hh hhe hm1 h1 P.rP_bd.y2 (show Q.Lt (-1) 1 by decide)
    (show Q.Lt 1 (mq (P.T + 2)) by unfold Q.Lt mq ofInt; simp only [show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; push_cast; omega)
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans e1 (add_respects (eqv_refl _) e2)))
    (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add dN (R.le_trans (norm_add_le _ _)
      (R.add_le_add dM dP))) (R.le_of_eqv ?_)))
  exact RE.eqv [P.aL N L] (e1 := .add (.mul (.mul (.var 0) (.const (mq 2))) (.const (mq (4 * K + 2))))
      (.add (.add (.mul (.mul (.var 0) (.const (mq 4))) (.const (Q.abs (1 - -1))))
        (.mul (.mul (.var 0) (.const (mq 4))) (.const (Q.abs (1 - -1)))))
        (.mul (.mul (.var 0) (.const (mq 2))) (.const (mq (4 * K + 2))))))
    (e2 := .mul (.const (mq (16 * K + 24))) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = a
      have e : Q.abs (1 - -1) = mq 2 := rfl
      rw [e]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den]
      push_cast; iring

/-! ### The right side is the Perron integral -/

/-- The Dirichlet series on the right edge, through `Q`. -/
abbrev Φz (t : R) : Cx := P.gqT (pz (cj P.jc) P.T t) + kern 1 0 (P.E1 + 1) (pz (cj P.jc) P.T t)

theorem fx_gfac (N : Nat) (t : R) :
    Eqv (P.Fx N (vp P.rP.x2 P.rP.y1 P.rP.y2 t) * cI) (P.Φz t * gfac1 N (cj P.jc) P.T t) := by
  have h0 : Far 0 0 0 (pz (cj P.jc) P.T t) :=
    Or.inl (farLo (show Q.Le (0 + invSucc 0) (cj P.jc) from Q.le_trans (by unfold Q.Le invSucc; decide)
      (Q.le_of_lt (cj_gt P.jc))) (x := (pz (cj P.jc) P.T t).re) (R.le_refl _))
  have h1 : Far 0 0 1 (pz (cj P.jc) P.T t) :=
    Or.inl (farLo (show Q.Le (0 + invSucc 1) (cj P.jc) from Q.le_trans (by unfold Q.Le invSucc; decide)
      (Q.le_of_lt (cj_gt P.jc))) (x := (pz (cj P.jc) P.T t).re) (R.le_refl _))
  exact fx_g_alg _ _ _ _ _ (k12_eqv h0 h1)

/-- **`ψ` in a zero-free half-plane, before the numbers**: `‖2πi x − 2πi ψ(N+1)‖` is at most the two horizontal
sides, the left side `(16K+24)·aL` and the Perron error `16(W+6)/(T+1)·x^c·S(j_c)`. -/
theorem zfh_psi (N L W t K : Nat) (hL : P.LdHyp L) (hW : t * (2 * N + 4) ≤ W + 1)
    (ht : (P.T + 1) * (P.T + 1) ≤ 2 ^ t) (hK : P.T + 2 ≤ 2 ^ K) {ω : Nat → Nat} (hF : UCS P.rP.In (P.Fx N) ω) :
    R.Le (norm (c2pi * ofR (R.exp (xlog N)) + -(c2pi * ofR (psiN N))))
      (((P.eHz N L * R.ofQ (Q.abs (P.rP.x2 - P.rP.x1)) + P.eHz N L * R.ofQ (Q.abs (P.rP.x2 - P.rP.x1))) +
        (P.eHz N L * R.ofQ (Q.abs (P.rP.x2 - P.rP.x1)) + P.eHz N L * R.ofQ (Q.abs (P.rP.x2 - P.rP.x1))) +
          R.ofQ (mq (16 * K + 24)) * P.aL N L) + pB1 N (cj P.jc) P.T W * R.ofQ (SB P.jc)) := by
  have cv := P.contour_val1 N hF
  have sb := rint_sub_right3 hF P.rP_bd (P.eHz_nonneg N L) (fun t => ⟨P.bot_bd hL t, P.top_bd hL t⟩)
    (P.left_int hL hF K hK)
  have hR := vp_uci hF (Q.le_of_lt P.rP.hx) (Q.le_refl _) (pM P.T P.T)
  have hI : UCI (fun t => P.Φz t * gfac1 N (cj P.jc) P.T t) (pM P.T P.T) ω := uci_congr hR (P.fx_gfac N)
  have eV := intI_congr (vp_uci hF (Q.le_of_lt P.rP.hx) (Q.le_refl _) (P.T + 4)) hI P.rP_bd.y1 P.rP_bd.y2
    (pI_ha P.T) (pI_hb P.T) (P.fx_gfac N)
  have pp := psi_perron1 N P.jc P.T W t hW ht P.Φz (fun t => P.edge_Lam t) hI
  refine R.le_of_eqv_of_le (norm_respects (eqv_symm (eqv_trans (add_respects (add_respects cv
    (neg_respects eV)) (eqv_refl _)) (pchain_alg _ _ _)))) (R.le_trans (norm_add_le _ _) (R.add_le_add sb pp))

end ZFC

end Cx

end TDLean.Constructive
