/-
  TDLean.Constructive.CxFamOdd2 -- **W1291: the archimedean terms of even and odd Dirichlet characters bounded below
  on the critical line** (family track F1).

  STATEMENTS ABOUT EXPLICIT-FORMULA FUNCTIONALS ON THE ARITHMETIC SIDE, NOT ABOUT ZEROS; RH and GRH are open.
  For `f ∈ PWL a` (`Cx.PWL`), `H = |f̂|²` (`f.spec`), `I₀ = ∫_ℝ H` (`Cx.wfI0`, `= 2π‖f‖²`):
  * the shift-3/4 Weierstrass terms moved to the critical line as in W936 (pole `−i(2k + 3/2)`, `Cx.psy3`):
    **`Cx.ps_ws3`**: `2·∫ gwsF3_k = (1/(k+1))·∫_ℝ H − 2i·∫_ℝ H(x)/(x + i(2k+3/2)) dx`;
  * `Cx.wf_kim3`: `Re(−2i/(x + i(2k+3/2))) ≥ −4/(4k+3)`; **`Cx.wf_ws3_lb`**: `Re(2∫ gwsF3_k) ≥ (1/(k+1) − 4/(4k+3))·Re I₀`;
  * `Cx.fam_lim_lb`: a series whose doubled terms dominate `−t_k·I` (`t` a `TSer`, `I ≥ 0`) has doubled sum `≥ −(Σt)·I`;
  * **`Cx.fam_ae_lb`**: `2·Re gwPsi(H) ≥ (digS − γ)·Re I₀` — the even-character (= ζ) digamma term, `digS + (−γ) = ψ(¼)`;
  * **`Cx.fam_ao_lb`**: `2·Re gwPsi3(H) ≥ (dhDig3 − γ)·Re I₀` — the odd-character term, `dhDig3 + (−γ) = ψ(¾)`.
  In Python units these read `A₀ ≥ ψ(¼)‖f‖²`, `A₁ ≥ ψ(¾)‖f‖²` (Re ψ(x + iy) ≥ ψ(x), termwise in the Weierstrass series).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxFamOdd1
import TDLean.Constructive.CxDHConst
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

namespace Cx

/-! ## The shift-3/4 terms on the critical line -/

/-- The pole `−i(2k + 3/2)` of the `k`-th shift-3/4 term in the variable `z`. -/
abbrev psy3 (k : Nat) : Q := -(mq (2 * k + 1) + invSucc 1)

theorem psy3_far (k : Nat) : PsFar 0 (psy3 k) 1 := by
  intro z h0 _
  refine Or.inr (R.le_trans ?_ (R.le_abs_self' _))
  have hk : R.Le (R.ofQ 0) (R.ofQ (mq (2 * k + 1))) := R.ofQ_le (ofInt_nonneg _)
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 1)) (e2 := .add (.add (.const 0) (.const 0)) (.const (invSucc 1)))
    fun v => by simp only [RE.ev]; decide)) (R.le_trans (R.add_le_add (R.add_le_add h0 hk) (R.le_refl _)) (R.le_of_eqv ?_))
  exact RE.eqv [z.im] (e1 := .add (.add (.var 0) (.const (mq (2 * k + 1)))) (.const (invSucc 1)))
    (e2 := .add (.var 0) (.neg (.const (-(mq (2 * k + 1) + invSucc 1))))) fun v => by qrc

theorem psy3_abs (k : Nat) : Q.Le (Q.abs (psy3 k)) (mq (2 * k + 2)) := by
  refine Q.le_trans (Q.le_of_eqv (Q.abs_neg _)) (Q.le_trans (Q.abs_add_le _ _) (Q.le_trans (Q.add_le_add (mq_abs_le _)
    (show Q.Le (Q.abs (invSucc 1)) (mq 1) by decide)) ?_))
  unfold Q.Le mq ofInt; simp only [add_num, add_den]; push_cast; omega

/-- `w + k + ½ = (−i/2)(z − p_k)` for `w = rE t`, `z = −2t + i`. -/
theorem ps_wz3 (t : R) (k : Nat) :
    Eqv (rE t + ofR (R.ofQ (khq k))) (-(cI * ofR (R.ofQ (invSucc 1))) * (⟨R.ofQ (qr 2 0) * -t, R.ofQ (mq 1)⟩ + -ctr 0 (psy3 k))) :=
  ⟨RE.eqv [t] (e1 := (.add (.const (invSucc 3 + invSucc 1)) (.const (khq k))))
      (e2 := (.add (.mul (.neg (.add (.mul (.const (0)) (.const (invSucc 1))) (.neg (.mul (.const (1)) (.const (0)))))) (.add (.mul (.const (qr 2 0)) (.neg (.var 0))) (.neg (.const (0))))) (.neg (.mul (.neg (.add (.mul (.const (0)) (.const (0))) (.mul (.const (1)) (.const (invSucc 1))))) (.add (.const (mq 1)) (.neg (.const (-(mq (2 * k + 1) + invSucc 1)))))))))
      fun v => by qrc,
   RE.eqv [t] (e1 := (.add (.var 0) (.const (0))))
      (e2 := (.add (.mul (.neg (.add (.mul (.const (0)) (.const (invSucc 1))) (.neg (.mul (.const (1)) (.const (0)))))) (.add (.const (mq 1)) (.neg (.const (-(mq (2 * k + 1) + invSucc 1)))))) (.mul (.neg (.add (.mul (.const (0)) (.const (0))) (.mul (.const (1)) (.const (invSucc 1))))) (.add (.mul (.const (qr 2 0)) (.neg (.var 0))) (.neg (.const (0)))))))
      fun v => by qrc⟩

theorem ps_z_far3 (t : R) (k : Nat) : Far 0 (psy3 k) 1 ⟨R.ofQ (qr 2 0) * -t, R.ofQ (mq 1)⟩ :=
  psy3_far k _ (R.ofQ_le (ofInt_nonneg 1)) (R.le_refl _)

/-- **`1/(w + k + ½) = 2i/(z − p_k)`.** -/
theorem ps_inv3 (t : R) (k : Nat) :
    Eqv (inv (rE t + ofR (R.ofQ (khq k))) (wsA3 t k))
      (ofR (R.ofQ (mq 2)) * cI * kern 0 (psy3 k) (1 + 1) ⟨R.ofQ (qr 2 0) * -t, R.ofQ (mq 1)⟩) := by
  refine eqv_symm (inv_unique ?_ (mul_inv _ (wsA3 t k)))
  have hk := kern_mul (far_dsq (Nat.le_refl 1) (ps_z_far3 t k))
  refine eqv_trans (mul_respects (ps_wz3 t k) (eqv_refl _)) ?_
  generalize (⟨R.ofQ (qr 2 0) * -t, R.ofQ (mq 1)⟩ : Cx) + -ctr 0 (psy3 k) = W at hk ⊢
  generalize kern 0 (psy3 k) (1 + 1) ⟨R.ofQ (qr 2 0) * -t, R.ofQ (mq 1)⟩ = K at hk ⊢
  refine eqv_trans (CE.eqv [W, K] (e1 := .mul (.mul (.neg (.mul .ci (.const (invSucc 1)))) (.var 0))
      (.mul (.mul (.const (mq 2)) .ci) (.var 1)))
    (e2 := .mul (.mul (.var 0) (.var 1)) (.const 1)) (fun v => by pwcer) (fun v => by pwcer)) ?_
  exact eqv_trans (mul_respects hk (eqv_refl _)) (CE.eqv [] (e1 := .mul (.const 1) (.const 1)) (e2 := .const 1)
    (fun v => by pwcer) (fun v => by pwcer))

theorem ps_ws3_pt (A : AdmW) (k : Nat) (t : R) :
    Eqv ((gwsF3 A) k t) (ofR (R.ofQ (invSucc k)) * psP A (mq 1) (R.ofQ (qr 2 0) * -t) +
      -(ofR (R.ofQ (mq 2)) * cI) * psK A 0 (psy3 k) 1 (mq 1) (R.ofQ (qr 2 0) * -t)) := by
  show Eqv (adW A (rE t) * (ofR (R.ofQ (invSucc k)) + -inv (rE t + ofR (R.ofQ (khq k))) (wsA3 t k))) _
  refine eqv_trans (mul_respects (adW_rE A t) (add_respects (eqv_refl _) (neg_respects (ps_inv3 t k)))) ?_
  exact CE.eqv [A.H ⟨R.ofQ (qr 2 0) * -t, R.ofQ (mq 1)⟩, kern 0 (psy3 k) (1 + 1) ⟨R.ofQ (qr 2 0) * -t, R.ofQ (mq 1)⟩]
    (e1 := .mul (.var 0) (.add (.const (invSucc k)) (.neg (.mul (.mul (.const (mq 2)) .ci) (.var 1)))))
    (e2 := .add (.mul (.const (invSucc k)) (.var 0)) (.mul (.neg (.mul (.const (mq 2)) .ci)) (.mul (.var 0) (.var 1))))
    (fun v => by pwcer) (fun v => by pwcer)

/-- Line data of the `k`-th shift-3/4 kernel term on the real axis. -/
def psK30_loc (A : AdmW) (k : Nat) := psK_loc A (psy3_far k) (Q.le_refl 0) (show Q.Le 0 (mq 1) by decide) ps_abs0
  (zero_abs_le (2 * k + 2)) (psy3_abs k)

/-- Line data of the `k`-th shift-3/4 kernel term on `Im z = 1`. -/
def psK31_loc (A : AdmW) (k : Nat) := psK_loc A (psy3_far k) psy_h01 (Q.le_refl _) ps_abs1 (zero_abs_le (2 * k + 2)) (psy3_abs k)

theorem psK31_dec (A : AdmW) (k : Nat) : TDecay (psK A 0 (psy3 k) 1 (mq 1)) (A.CH * (2 * (1 + 1))) :=
  psK_dec A (psy3_far k) psy_h01 (Q.le_refl (mq 1)) ps_abs1

theorem psK30_dec (A : AdmW) (k : Nat) : TDecay (psK A 0 (psy3 k) 1 0) (A.CH * (2 * (1 + 1))) :=
  psK_dec A (psy3_far k) (Q.le_refl 0) psy_h01 ps_abs0

/-- **The `k`-th shift-3/4 Weierstrass term on the critical line**:
`2·∫ adW A (rE t)·(1/(k+1) − 1/(rE t + k + ½)) dt = (1/(k+1))·∫_ℝ H − 2i·∫_ℝ H(x)/(x + i(2k+3/2)) dx`. -/
theorem ps_ws3 (A : AdmW) (k : Nat) :
    Eqv (ofR (R.ofQ (qr 2 0)) * LInt ((gwsF3 A) k) ((gwsF3_loc A) k).2 (tdecay_m (gws3_tpb A) k))
      (ofR (R.ofQ (invSucc k)) * LInt (psP A 0) (psP_loc A 0 ps_abs0).2 (psP_dec A 0 ps_abs0) +
        -(ofR (R.ofQ (mq 2)) * cI) * LInt (psK A 0 (psy3 k) 1 0) (psK30_loc A k).2 (psK30_dec A k)) := by
  have U1 := ps_cov_loc (psP_loc A (mq 1) ps_abs1).2
  have D1 := ps_cov_dec (psP_dec A (mq 1) ps_abs1)
  have U2 := ps_cov_loc (psK31_loc A k).2
  have D2 := ps_cov_dec (psK31_dec A k)
  have U1c := locuc_cmul (ofR (R.ofQ (invSucc k))) U1
  have D1c := tdecay_cmul' (ofR (R.ofQ (invSucc k))) D1
  have U2c := locuc_cmul (-(ofR (R.ofQ (mq 2)) * cI)) U2
  have D2c := tdecay_cmul' (-(ofR (R.ofQ (mq 2)) * cI)) D2
  have c0 := LInt_congr ((gwsF3_loc A) k).2 (tdecay_m (gws3_tpb A) k) (locuc_add U1c U2c) (tdecay_add' D1c D2c) (ps_ws3_pt A k)
  have c1 := LInt_add' U1c D1c U2c D2c (locuc_add U1c U2c) (tdecay_add' D1c D2c)
  have c2 := LInt_cmul (ofR (R.ofQ (invSucc k))) U1 D1 U1c D1c
  have c3 := LInt_cmul (-(ofR (R.ofQ (mq 2)) * cI)) U2 D2 U2c D2c
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans c0 (eqv_trans c1 (add_respects c2 c3)))) (eqv_trans (ps_ws_alg _ _ _ _) ?_)
  refine add_respects (mul_respects (eqv_refl _) (eqv_trans (ps_cov (psP_loc A (mq 1) ps_abs1).2 (psP_dec A (mq 1) ps_abs1) U1 D1)
    (ps_shift_one A _ _ _ _))) (mul_respects (eqv_refl _) (eqv_trans (ps_cov (psK31_loc A k).2 (psK31_dec A k) U2 D2)
    (ps_shift_k A (psy3_far k) (zero_abs_le (2 * k + 2)) (psy3_abs k) _ _ _ _)))

/-! ## The kernel bound and the termwise lower bound -/

/-- `4/(4k+3)`. -/
abbrev q43 (k : Nat) : Q := ⟨4, 4 * k + 3, by omega⟩

theorem wf_q43 (k : Nat) : Q.Le (invSucc 0) (mq ((1 + 1) * (1 + 1)) * ((-(mq (2 * k + 1) + invSucc 1)) * (-(mq (2 * k + 1) + invSucc 1)))) := by
  unfold Q.Le mq ofInt invSucc
  simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den, Int.natCast_mul]
  push_cast
  have e : (4 : Int) * ((-((2 * (k : Int) + 1) * 2 + 1)) * (-((2 * (k : Int) + 1) * 2 + 1))) * 1 - 1 * (1 * (2 * 2)) =
      4 * (4 * (k : Int) + 3) * (4 * (k : Int) + 3) - 4 := by iring
  have h0 : (0 : Int) ≤ 4 * (4 * (k : Int) + 3) * (4 * (k : Int) + 3) - 4 := by
    have := Int.mul_nonneg (show (0 : Int) ≤ 4 * (4 * (k : Int) + 3) by omega) (show (0 : Int) ≤ 4 * (k : Int) + 2 by omega)
    have e2 : 4 * (4 * (k : Int) + 3) * (4 * (k : Int) + 3) - 4 = 4 * (4 * (k : Int) + 3) * (4 * (k : Int) + 2) + (16 * (k : Int) + 8) := by iring
    omega
  omega

/-- **`Re(−2i/(x + i(2k+3/2))) ≥ −4/(4k+3)`** on the real line. -/
theorem wf_kim3 (k : Nat) (u : R) :
    R.Le (R.ofQ (-(q43 k))) (-(ofR (R.ofQ (mq 2)) * cI) * kern 0 (psy3 k) (1 + 1) ⟨u, R.ofQ 0⟩).re := by
  have hw0 : R.Le (R.ofQ 0) (wK 0 (psy3 k) (1 + 1) ⟨u, R.ofQ 0⟩) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (wf_invC_nn _)
  have hdd : R.Le (R.ofQ (-(mq (2 * k + 1) + invSucc 1)) * R.ofQ (-(mq (2 * k + 1) + invSucc 1))) (dsq 0 (psy3 k) ⟨u, R.ofQ 0⟩) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (-(mq (2 * k + 1) + invSucc 1))) (.const (-(mq (2 * k + 1) + invSucc 1))))
      (e2 := .add (.const 0) (.mul (.add (.const 0) (.neg (.const (-(mq (2 * k + 1) + invSucc 1))))) (.add (.const 0) (.neg (.const (-(mq (2 * k + 1) + invSucc 1)))))))
      fun v => by qrc)) (R.add_le_add (R.mul_self_nonneg _) (R.le_refl _))
  have h4 : R.Le (R.ofQ (invSucc 0)) (R.ofQ (mq ((1 + 1) * (1 + 1))) * dsq 0 (psy3 k) ⟨u, R.ofQ 0⟩) :=
    R.le_trans (R.ofQ_le (wf_q43 k)) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .const (mq ((1 + 1) * (1 + 1)) * ((-(mq (2 * k + 1) + invSucc 1)) * (-(mq (2 * k + 1) + invSucc 1))))) (e2 := .mul (.const (mq ((1 + 1) * (1 + 1))))
        (.mul (.const (-(mq (2 * k + 1) + invSucc 1))) (.const (-(mq (2 * k + 1) + invSucc 1))))) fun v => Q.eqv_refl _)) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hdd))
  have hinv := R.mul_invC0 h4
  have hWd : R.Eqv (wK 0 (psy3 k) (1 + 1) ⟨u, R.ofQ 0⟩ * dsq 0 (psy3 k) ⟨u, R.ofQ 0⟩) (R.ofQ 1) := by
    refine R.eqv_trans ?_ hinv
    exact RE.eqv [R.invC 0 (R.ofQ (mq ((1 + 1) * (1 + 1))) * dsq 0 (psy3 k) ⟨u, R.ofQ 0⟩), dsq 0 (psy3 k) ⟨u, R.ofQ 0⟩]
      (e1 := .mul (.mul (.const (mq ((1 + 1) * (1 + 1)))) (.var 0)) (.var 1))
      (e2 := .mul (.mul (.const (mq ((1 + 1) * (1 + 1)))) (.var 1)) (.var 0)) fun v => by qrc
  have hre : R.Eqv (-(ofR (R.ofQ (mq 2)) * cI) * kern 0 (psy3 k) (1 + 1) ⟨u, R.ofQ 0⟩).re
      (R.ofQ (-(mq (4 * k + 3))) * wK 0 (psy3 k) (1 + 1) ⟨u, R.ofQ 0⟩) :=
    RE.eqv [u, wK 0 (psy3 k) (1 + 1) ⟨u, R.ofQ 0⟩]
      (e1 := (.add (.mul (.neg (.add (.mul (.const (mq 2)) (.const (0))) (.neg (.mul (.const (0)) (.const (1)))))) (.mul (.add (.var 0) (.neg (.const 0))) (.var 1))) (.neg (.mul (.neg (.add (.mul (.const (mq 2)) (.const (1))) (.mul (.const (0)) (.const (0))))) (.neg (.mul (.add (.const 0) (.neg (.const (-(mq (2 * k + 1) + invSucc 1))))) (.var 1)))))))
      (e2 := .mul (.const (-(mq (4 * k + 3)))) (.var 1)) fun v => by qrc
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm hre))
  have hq0 : R.Le (R.ofQ 0) (R.ofQ (q43 k)) := R.ofQ_le (tq_nonneg_of (by show (0 : Int) ≤ 4; decide))
  have hpw : R.Le ((R.ofQ (-(mq (2 * k + 1) + invSucc 1)) * R.ofQ (-(mq (2 * k + 1) + invSucc 1))) * wK 0 (psy3 k) (1 + 1) ⟨u, R.ofQ 0⟩) (R.ofQ 1) :=
    R.le_trans (R.mul_le_mul_nonneg hdd hw0) (R.le_of_eqv (R.eqv_trans (RE.eqv [dsq 0 (psy3 k) ⟨u, R.ofQ 0⟩,
      wK 0 (psy3 k) (1 + 1) ⟨u, R.ofQ 0⟩] (e1 := .mul (.var 0) (.var 1)) (e2 := .mul (.var 1) (.var 0)) fun v => by qrc) hWd))
  have hm := R.mul_le_mul_left' hq0 hpw
  generalize wK 0 (psy3 k) (1 + 1) ⟨u, R.ofQ 0⟩ = W at hm ⊢
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-(q43 k)))
    (e2 := .neg (.mul (.const (q43 k)) (.const 1))) fun v => by qrc)) (R.le_trans (R.neg_le_neg hm) (R.le_of_eqv ?_))
  exact RE.eqv [W] (e1 := .neg (.mul (.const (q43 k)) (.mul (.mul (.const (-(mq (2 * k + 1) + invSucc 1))) (.const (-(mq (2 * k + 1) + invSucc 1)))) (.var 0))))
    (e2 := .mul (.const (-(mq (4 * k + 3)))) (.var 0)) fun v => by qrc

section WS3
variable {a : Q} (f : PWL a)

/-- The line integral `J³_k = ∫_ℝ H(x)/(x + i(2k+3/2)) dx`. -/
abbrev wfJ3 (k : Nat) : Cx := LInt (psK f.spec.adm 0 (psy3 k) 1 0) (psK30_loc f.spec.adm k).2 (psK30_dec f.spec.adm k)

theorem wf_g3_re (k : Nat) (u : R) : R.Le (R.ofQ 0)
    (-(ofR (R.ofQ (mq 2)) * cI) * psK f.spec.adm 0 (psy3 k) 1 0 u + ofR (R.ofQ (q43 k)) * psP f.spec.adm 0 u).re := by
  have hre : ∀ w, R.Eqv (psP f.spec.adm 0 u * w).re ((psP f.spec.adm 0 u).re * w.re) := fun w => f.re_mul u w
  have h0 : R.Le (R.ofQ 0) (psP f.spec.adm 0 u).re := f.re_nonneg u
  have hk := wf_kim3 k u
  show R.Le (R.ofQ 0) (-(ofR (R.ofQ (mq 2)) * cI) * (psP f.spec.adm 0 u * kern 0 (psy3 k) (1 + 1) ⟨u, R.ofQ 0⟩) +
    ofR (R.ofQ (q43 k)) * psP f.spec.adm 0 u).re
  have r1 := hre (-(ofR (R.ofQ (mq 2)) * cI) * kern 0 (psy3 k) (1 + 1) ⟨u, R.ofQ 0⟩)
  have r2 := hre (ofR (R.ofQ (q43 k)))
  generalize psP f.spec.adm 0 u = Hu at hre h0 r1 r2 ⊢
  generalize kern 0 (psy3 k) (1 + 1) ⟨u, R.ofQ 0⟩ = Ku at hk r1 ⊢
  have e1 : Eqv (-(ofR (R.ofQ (mq 2)) * cI) * (Hu * Ku)) (Hu * (-(ofR (R.ofQ (mq 2)) * cI) * Ku)) :=
    CE.eqv [Hu, Ku] (e1 := .mul (.neg (.mul (.const (mq 2)) .ci)) (.mul (.var 0) (.var 1)))
      (e2 := .mul (.var 0) (.mul (.neg (.mul (.const (mq 2)) .ci)) (.var 1))) (fun v => by pwcer) (fun v => by pwcer)
  have e2 : Eqv (ofR (R.ofQ (q43 k)) * Hu) (Hu * ofR (R.ofQ (q43 k))) :=
    CE.eqv [Hu] (e1 := .mul (.const (q43 k)) (.var 0))
      (e2 := .mul (.var 0) (.const (q43 k))) (fun v => by pwcer) (fun v => by pwcer)
  have r := R.add_respects (R.eqv_trans e1.1 r1) (R.eqv_trans e2.1 r2)
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm r))
  generalize Hu.re = h at h0 ⊢
  generalize (-(ofR (R.ofQ (mq 2)) * cI) * Ku).re = x at hk ⊢
  have := R.mul_nonneg h0 (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0)
    (e2 := .add (.const (-(q43 k))) (.const (q43 k))) fun v => by qrc))
    (R.add_le_add hk (R.le_refl (R.ofQ (q43 k)))))
  refine R.le_trans this (R.le_of_eqv ?_)
  exact RE.eqv [h, x] (e1 := .mul (.var 0) (.add (.var 1) (.const (q43 k))))
    (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.const (q43 k)))) fun v => by qrc

theorem wf_pos3_k (k : Nat) : R.Le (R.ofQ 0)
    ((-(ofR (R.ofQ (mq 2)) * cI) * wfJ3 f k).re + R.ofQ (q43 k) * (wfI0 f).re) := by
  have U1 := locuc_cmul (-(ofR (R.ofQ (mq 2)) * cI)) (psK30_loc f.spec.adm k).2
  have D1 := tdecay_cmul' (-(ofR (R.ofQ (mq 2)) * cI)) (psK30_dec f.spec.adm k)
  have U2 := locuc_cmul (ofR (R.ofQ (q43 k))) (psP_loc f.spec.adm 0 ps_abs0).2
  have D2 := tdecay_cmul' (ofR (R.ofQ (q43 k))) (psP_dec f.spec.adm 0 ps_abs0)
  have pos := wf_LInt_re_nonneg (locuc_add U1 U2) (tdecay_add' D1 D2) (wf_g3_re f k)
  have e : Eqv (LInt (fun u => -(ofR (R.ofQ (mq 2)) * cI) * psK f.spec.adm 0 (psy3 k) 1 0 u +
      ofR (R.ofQ (q43 k)) * psP f.spec.adm 0 u) (locuc_add U1 U2) (tdecay_add' D1 D2))
      (-(ofR (R.ofQ (mq 2)) * cI) * wfJ3 f k + ofR (R.ofQ (q43 k)) * wfI0 f) :=
    eqv_trans (LInt_add' U1 D1 U2 D2 (locuc_add U1 U2) (tdecay_add' D1 D2))
      (add_respects (LInt_cmul _ (psK30_loc f.spec.adm k).2 (psK30_dec f.spec.adm k) U1 D1)
        (LInt_cmul _ (psP_loc f.spec.adm 0 ps_abs0).2 (psP_dec f.spec.adm 0 ps_abs0) U2 D2))
  refine R.le_trans pos (R.le_trans (R.le_of_eqv e.1) (R.le_of_eqv ?_))
  exact RE.eqv [(-(ofR (R.ofQ (mq 2)) * cI) * wfJ3 f k).re, (wfI0 f).re, (wfI0 f).im]
    (e1 := .add (.var 0) (.add (.mul (.const (q43 k)) (.var 1)) (.neg (.mul (.const 0) (.var 2)))))
    (e2 := .add (.var 0) (.mul (.const (q43 k)) (.var 1))) fun v => by qrc

/-- **Per term**: `Re(2∫ gwsF3_k) ≥ (1/(k+1) − 4/(4k+3))·Re I₀`. -/
theorem wf_ws3_lb (k : Nat) :
    R.Le (R.ofQ (invSucc k + -(q43 k)) * (wfI0 f).re)
      (ofR (R.ofQ (qr 2 0)) * LInt ((gwsF3 f.spec.adm) k) ((gwsF3_loc f.spec.adm) k).2 (tdecay_m (gws3_tpb f.spec.adm) k)).re := by
  have h := wf_pos3_k f k
  have r2 : R.Eqv (ofR (R.ofQ (invSucc k)) * wfI0 f + -(ofR (R.ofQ (mq 2)) * cI) * wfJ3 f k).re
      (R.ofQ (invSucc k) * (wfI0 f).re + (-(ofR (R.ofQ (mq 2)) * cI) * wfJ3 f k).re) :=
    RE.eqv [(-(ofR (R.ofQ (mq 2)) * cI) * wfJ3 f k).re, (wfI0 f).re, (wfI0 f).im]
      (e1 := .add (.add (.mul (.const (invSucc k)) (.var 1)) (.neg (.mul (.const 0) (.var 2)))) (.var 0))
      (e2 := .add (.mul (.const (invSucc k)) (.var 1)) (.var 0)) fun v => by qrc
  have ws := (ps_ws3 f.spec.adm k).1
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm (R.eqv_trans ws r2)))
  generalize (-(ofR (R.ofQ (mq 2)) * cI) * wfJ3 f k).re = x at h ⊢
  generalize (wfI0 f).re = i at h ⊢
  refine R.le_trans (R.le_of_eqv (RE.eqv [i] (e1 := .mul (.const (invSucc k + -(q43 k))) (.var 0))
    (e2 := .add (.mul (.const (invSucc k)) (.var 0)) (.neg (.mul (.const (q43 k)) (.var 0)))) fun v => by qrc)) ?_
  exact R.le_trans (R.add_le_add (R.le_refl _) (R.le_trans (R.le_of_eqv (RE.eqv [i]
    (e1 := .neg (.mul (.const (q43 k)) (.var 0)))
    (e2 := .add (.neg (.mul (.const (q43 k)) (.var 0))) (.const 0)) fun v => by qrc))
    (R.le_trans (R.add_le_add (R.le_refl _) h) (R.le_of_eqv (RE.eqv [i, x]
      (e1 := .add (.neg (.mul (.const (q43 k)) (.var 0))) (.add (.var 1) (.mul (.const (q43 k)) (.var 0))))
      (e2 := .var 1) fun v => by qrc))))) (R.le_refl _)

end WS3

/-! ## Summing the termwise bounds -/

theorem fam_sum_lb {g : Nat → Cx} {t : Nat → Q} {I : R}
    (h : ∀ k, R.Le (R.ofQ (-(t k)) * I) (R.ofQ (qr 2 0) * (g k).re)) :
    ∀ N, R.Le (R.ofQ (-(tqsum t N)) * I) (R.ofQ (qr 2 0) * (dsum g N).re)
  | 0 => h 0
  | N + 1 => by
    have ih := fam_sum_lb h N
    have hk := h (N + 1)
    show R.Le (R.ofQ (-(tqsum t N + t (N + 1))) * I) (R.ofQ (qr 2 0) * (dsum g N + g (N + 1)).re)
    generalize tqsum t N = s at ih ⊢
    generalize t (N + 1) = u at hk ⊢
    generalize dsum g N = S at ih ⊢
    generalize g (N + 1) = G at hk ⊢
    refine R.le_trans (R.le_of_eqv (RE.eqv [I] (e1 := .mul (.const (-(s + u))) (.var 0))
      (e2 := .add (.mul (.const (-s)) (.var 0)) (.mul (.const (-u)) (.var 0))) fun v => by qrc))
      (R.le_trans (R.add_le_add ih hk) (R.le_of_eqv ?_))
    exact RE.eqv [S.re, G.re] (e1 := .add (.mul (.const (qr 2 0)) (.var 0)) (.mul (.const (qr 2 0)) (.var 1)))
      (e2 := .mul (.const (qr 2 0)) (.add (.var 0) (.var 1))) fun v => by qrc

theorem fam_negq (q : Q) : R.Eqv (-R.ofQ q) (R.ofQ (-q)) :=
  RE.eqv [] (e1 := .neg (.const q)) (e2 := .const (-q)) fun v => by qrc

theorem tser_part_le (S : TSer) (N : Nat) : R.Le (R.ofQ (tqsum S.t N)) S.toR := by
  have h := S.le_lo (N := N) (C := 0) (T := fun _ => 0) (fun m => Q.le_trans (S.nonneg _)
    (Q.le_of_eqv (by unfold Q.Eqv; simp only [add_num, add_den, show (0 : Q).num = 0 from rfl,
      show (0 : Q).den = 1 from rfl]; push_cast; iring))) (fun m => tq_nonneg_of (Int.le_refl _))
  refine R.le_trans (R.le_of_eqv (R.ofQ_eqv ?_)) h
  unfold Q.Eqv; simp only [add_num, add_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring

/-- **A series whose doubled terms dominate `−t_k·I`** (`I ≥ 0`, `t` the terms of a `TSer`) has doubled sum
`≥ −(Σ t)·I`. -/
theorem fam_lim_lb {g : Nat → Cx} {K j : Nat} (hf : DBound g K j) (S : TSer) {I : R} (hI : R.Le (R.ofQ 0) I)
    (h : ∀ k, R.Le (R.ofQ (-(S.t k)) * I) (R.ofQ (qr 2 0) * (g k).re)) :
    R.Le (-S.toR * I) (R.ofQ (qr 2 0) * (dLim g hf).re) := by
  have key : R.Le (R.ofQ (invSucc 1) * (-S.toR * I)) (dLim g hf).re := by
    refine wf_dLim_re_ge hf 0 fun N _ => ?_
    have s := fam_sum_lb h N
    have p := R.mul_le_mul_nonneg (R.neg_le_neg (tser_part_le S N)) hI
    have p2 := R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) (R.le_trans (R.le_trans p (R.le_of_eqv (R.mul_respects
      (fam_negq _) (R.eqv_refl _)))) s)
    refine R.le_trans p2 (R.le_of_eqv ?_)
    exact RE.eqv [(dsum g N).re] (e1 := .mul (.const (invSucc 1)) (.mul (.const (qr 2 0)) (.var 0)))
      (e2 := .var 0) fun v => by qrc
  have := R.mul_le_mul_left' (R.ofQ_le (show Q.Le 0 (qr 2 0) by decide)) key
  refine R.le_trans (R.le_of_eqv ?_) this
  exact RE.eqv [-S.toR * I] (e1 := .var 0) (e2 := .mul (.const (qr 2 0)) (.mul (.const (invSucc 1)) (.var 0)))
    fun v => by qrc

/-! ## The two archimedean bounds -/

theorem fam_sq_eqv (k : Nat) : Q.Eqv (-(sqT k)) (invSucc k + -(mq 4 * invSucc (4 * k))) := by
  unfold sqT Q.Eqv mq ofInt invSucc
  simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den]; push_cast; iring

theorem fam_ds3_eqv (k : Nat) : Q.Eqv (-(dsT3 k)) (invSucc k + -(q43 k)) := by
  unfold dsT3 Q.Eqv invSucc
  simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring

theorem fam_gam_alg (D g I G : R) (hg : R.Eqv (R.ofQ (qr 2 0) * g) I) :
    R.Eqv (R.ofQ (qr 2 0) * (D + -(G * g))) (R.ofQ (qr 2 0) * D + -(G * I)) := by
  refine R.eqv_trans ?_ (R.add_respects (R.eqv_refl _) (R.neg_respects (R.mul_respects (R.eqv_refl _) hg)))
  exact RE.eqv [D, g, G] (e1 := .mul (.const (qr 2 0)) (.add (.var 0) (.neg (.mul (.var 2) (.var 1)))))
    (e2 := .add (.mul (.const (qr 2 0)) (.var 0)) (.neg (.mul (.var 2) (.mul (.const (qr 2 0)) (.var 1))))) fun v => by qrc

theorem fam_re_split (Dl G g : Cx) : R.Eqv (Dl + -ofR G.re * g).re (Dl.re + -(G.re * g.re)) :=
  RE.eqv [Dl.re, G.re, g.re, g.im]
    (e1 := .add (.var 0) (.add (.mul (.neg (.var 1)) (.var 2)) (.neg (.mul (.neg (.const 0)) (.var 3)))))
    (e2 := .add (.var 0) (.neg (.mul (.var 1) (.var 2)))) fun v => by qrc

theorem fam_fin_alg (S D G I : R) (h : R.Le (-S * I) D) :
    R.Le ((-S + -G) * I) (D + -(G * I)) :=
  R.le_trans (R.le_of_eqv (RE.eqv [S, G, I] (e1 := .mul (.add (.neg (.var 0)) (.neg (.var 1))) (.var 2))
    (e2 := .add (.mul (.neg (.var 0)) (.var 2)) (.neg (.mul (.var 1) (.var 2)))) fun v => by qrc))
    (R.add_le_add h (R.le_refl _))

section ARCH
variable {a : Q} (f : PWL a)

theorem fam_g0 : R.Eqv (R.ofQ (qr 2 0) * (gwInt0 f.spec.adm).re) (wfI0 f).re :=
  R.eqv_trans (R.eqv_symm (wf_two_re _)) (ps_int0 f.spec.adm).1

/-- **The even-character (= ζ) digamma term from below**: `2·Re gwPsi(H) ≥ (digS − γ)·Re I₀`
(Python units: `A₀ ≥ ψ(¼)‖f‖²`). -/
theorem fam_ae_lb : R.Le ((digS + -eulerGamma.re) * (wfI0 f).re) (R.ofQ (qr 2 0) * (gwPsi f.spec.adm).re) := by
  have hk : ∀ k, R.Le (R.ofQ (-(sqS.t k)) * (wfI0 f).re)
      (R.ofQ (qr 2 0) * (LInt ((gwsF f.spec.adm) k) ((gwsF_loc f.spec.adm) k).2 (tdecay_m (gws_tpb f.spec.adm) k)).re) :=
    fun k => R.le_trans (R.le_of_eqv (R.mul_respects (R.ofQ_eqv (fam_sq_eqv k)) (R.eqv_refl _)))
      (R.le_trans (wf_ws_lb f k) (R.le_of_eqv (wf_two_re _)))
  have hD := fam_lim_lb (lint_dbound (fun k => ((gwsF_loc f.spec.adm) k).2) (gws_tpb f.spec.adm)) sqS (wf_I0_nn f) hk
  have sp := R.eqv_trans ((gwPsi_split f.spec.adm).1) (fam_re_split _ _ _)
  have g0 := fam_g0 f
  generalize dLim (fun k => LInt ((gwsF f.spec.adm) k) ((gwsF_loc f.spec.adm) k).2 (tdecay_m (gws_tpb f.spec.adm) k))
    (lint_dbound (fun k => ((gwsF_loc f.spec.adm) k).2) (gws_tpb f.spec.adm)) = Dl at hD sp
  generalize (gwPsi f.spec.adm).re = P at sp ⊢
  generalize (wfI0 f).re = I at hD g0 ⊢
  generalize (gwInt0 f.spec.adm).re = g at sp g0
  show R.Le ((-sqS.toR + -eulerGamma.re) * I) _
  refine R.le_trans (fam_fin_alg _ _ _ _ hD) (R.le_of_eqv (R.eqv_symm ?_))
  exact R.eqv_trans (R.mul_respects (R.eqv_refl _) sp) (fam_gam_alg _ _ _ _ g0)

/-- **The odd-character digamma term from below**: `2·Re gwPsi3(H) ≥ (dhDig3 − γ)·Re I₀`
(Python units: `A₁ ≥ ψ(¾)‖f‖²`). -/
theorem fam_ao_lb : R.Le ((dhDig3 + -eulerGamma.re) * (wfI0 f).re) (R.ofQ (qr 2 0) * (gwPsi3 f.spec.adm).re) := by
  have hk : ∀ k, R.Le (R.ofQ (-(dsS3.t k)) * (wfI0 f).re)
      (R.ofQ (qr 2 0) * (LInt ((gwsF3 f.spec.adm) k) ((gwsF3_loc f.spec.adm) k).2 (tdecay_m (gws3_tpb f.spec.adm) k)).re) :=
    fun k => R.le_trans (R.le_of_eqv (R.mul_respects (R.ofQ_eqv (fam_ds3_eqv k)) (R.eqv_refl _)))
      (R.le_trans (wf_ws3_lb f k) (R.le_of_eqv (wf_two_re _)))
  have hD := fam_lim_lb (lint_dbound (fun k => ((gwsF3_loc f.spec.adm) k).2) (gws3_tpb f.spec.adm)) dsS3 (wf_I0_nn f) hk
  have sp : R.Eqv (gwPsi3 f.spec.adm).re ((dLim (gwA3 f.spec.adm) (lint_dbound (fun k => ((gwsF3_loc f.spec.adm) k).2) (gws3_tpb f.spec.adm))).re
      + -(eulerGamma.re * (gwInt0 f.spec.adm).re)) := fam_re_split _ _ _
  have g0 := fam_g0 f
  generalize dLim (gwA3 f.spec.adm)
    (lint_dbound (fun k => ((gwsF3_loc f.spec.adm) k).2) (gws3_tpb f.spec.adm)) = Dl at hD sp
  generalize (gwPsi3 f.spec.adm).re = P at sp ⊢
  generalize (wfI0 f).re = I at hD g0 ⊢
  generalize (gwInt0 f.spec.adm).re = g at sp g0
  show R.Le ((-dsS3.toR + -eulerGamma.re) * I) _
  refine R.le_trans (fam_fin_alg _ _ _ _ hD) (R.le_of_eqv (R.eqv_symm ?_))
  exact R.eqv_trans (R.mul_respects (R.eqv_refl _) sp) (fam_gam_alg _ _ _ _ g0)

end ARCH

end Cx

end TDLean.Constructive
