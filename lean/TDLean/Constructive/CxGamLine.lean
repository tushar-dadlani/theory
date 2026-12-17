/-
  TDLean.Constructive.CxGamLine -- **L1 (Selberg): `|π^{−w}Γ(w)|` on the critical line, from below, with the
  right exponent**.

  Stirling (`Cx.stirling_exp`) relative to `w₀ = 1 + ⋯ + 1` (as in `Cx.gam_low`) gives `|Γ(w)|² = |Γ(w₀)|² e^{2 Re(Sx w − Sx w₀)}`,
  and on `w = ¼ + it/2`: `Re Sx(w) = −¼ Re log w − (t/2) Im log w − ¼ + Re ρ(w)` with `|Im log w| ≤ π/2`
  (`Cx.sx_re_lb`), `‖Sx w₀‖ ≤ K_A` (`Cx.sx_gpt_bd`), `Re log w ≤ log(T+1)` for `|t| ≤ T` (`Cx.lre_le`). So
  **`|π^{−w}Γ(w)|² ≥ c·(T+1)^{−1/2}·e^{−π|t|/2}`** (`Cx.zgam_nsq`), and in norm
  **`‖π^{−w}Γ(w)‖ ≥ c·(T+1)^{−1/4}·e^{−π|t|/4}`** (`Cx.zgam_norm`), `c = 1/E₁^{n_G}` explicit.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxHardyZ
import TDLean.Constructive.CxGamLow
import TDLean.Constructive.CxMainTerm
import TDLean.Constructive.CxXiGamma
import TDLean.Constructive.CxLem13B
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem mqm_eqv (a b : Nat) : R.Eqv (R.ofQ (mq a) * R.ofQ (mq b)) (R.ofQ (mq (a * b))) :=
  R.eqv_trans (ofQ_mulE _ _) (R.ofQ_eqv (by unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring))

/-- **`Re Sx(w) ≥ (Re w − ½)·Re log w − |Im w|·π/2 − Re w − ρ_K`.** -/
theorem sx_re_lb {j : Nat} {w : Cx} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hZ : R.Le (R.ofQ (mq Z0)) (norm w)) :
    R.Le (((wk w 0).re + -R.ofQ qhalf) * (lzk w hd 0).re + -(R.abs (wk w 0).im * R.piHalf) + -(wk w 0).re +
        -R.ofQ (mq (rhoK j * 2 + 2)))
      (Sx w hd hZ).re := by
  have hr : R.Le (-R.ofQ (mq (rhoK j * 2 + 2))) (rhoS w hd hZ).re :=
    R.le_trans (R.neg_le_neg (R.le_trans (abs_re_le _) (rhoS_bd hd hZ))) (R.neg_abs_le_self' _)
  have hi : R.Le ((wk w 0).im * (lzk w hd 0).im) (R.abs (wk w 0).im * R.piHalf) :=
    R.le_trans (R.le_abs_self' _) (R.le_of_eqv_of_le (R.abs_mul_eqv _ _)
      (R.mul_le_mul_left' (R.abs_nonneg _) (log_im_bd _ _)))
  have e : R.Eqv (Sx w hd hZ).re
      ((((wk w 0).re + -R.ofQ qhalf) * (lzk w hd 0).re + -(((wk w 0).im + -R.ofQ 0) * (lzk w hd 0).im) + -(wk w 0).re) +
        (rhoS w hd hZ).re) := R.eqv_refl _
  have hb : R.Le (((wk w 0).im + -R.ofQ 0) * (lzk w hd 0).im) (R.abs (wk w 0).im * R.piHalf) :=
    R.le_trans (R.le_of_eqv (R.mul_respects (RE.eqv [(wk w 0).im] (e1 := .add (.var 0) (.neg (.const 0)))
      (e2 := .var 0) fun _ => by qringc) (R.eqv_refl _))) hi
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm e))
  exact R.add_le_add (R.add_le_add (R.add_le_add (R.le_refl _) (R.neg_le_neg hb)) (R.le_refl _)) hr

/-- The bound `K_A` (`KAg`) on `‖Sx(w₀)‖`. -/
abbrev KAg (n : Nat) : Nat := (n + 1 + 1) * (lgK 3 (n + 1) * (n + 1 + 1)) + (n + 1) + (rhoK 1 * 2 + 2)

/-- **`‖Sx(w₀)‖ ≤ K_A`** at `w₀ = gpt Z0`. -/
theorem sx_gpt_bd {n : Nat} (hd0 : R.Le (R.ofQ (invSucc (2 * 1 + 1))) (gpt n).re) (hZ0 : R.Le (R.ofQ (mq Z0)) (norm (gpt n))) :
    R.Le (norm (Sx (gpt n) hd0 hZ0)) (R.ofQ (mq (KAg n))) := by
  have hz : R.Le (norm (wk (gpt n) 0)) (R.ofQ (mq (n + 1))) := R.le_of_eqv_of_le (norm_respects (wk_zero _)) (gpt_norm_le _)
  have hL : R.Le (norm (lzk (gpt n) hd0 0)) (R.ofQ (mq (lgK 3 (n + 1))) * (R.ofQ (mq (n + 1)) + R.ofQ (mq 1))) :=
    lgD_norm_le (e := 3) (T := n + 1) (z := wk (gpt n) 0) ⟨re_shift hd0 0, hz⟩ (by omega)
  have hL' : R.Le (norm (lzk (gpt n) hd0 0)) (R.ofQ (mq (lgK 3 (n + 1) * (n + 1 + 1)))) :=
    R.le_trans hL (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _) (mq_addR _ _)) (mqm_eqv _ _)))
  have hzh : R.Le (norm (wk (gpt n) 0 + -ofR (R.ofQ qhalf))) (R.ofQ (mq (n + 1 + 1))) :=
    R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add hz (R.le_of_eqv_of_le (norm_neg _) norm_qhalf_le))
      (R.le_of_eqv (mq_addR _ _)))
  have hp : R.Le (norm (phk (gpt n) hd0 0)) (R.ofQ (mq ((n + 1 + 1) * (lgK 3 (n + 1) * (n + 1 + 1)) + (n + 1)))) :=
    R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (norm_mul_le _ _)
      (rmul_le2 hzh hL' (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))) (R.le_of_eqv_of_le (norm_neg _) hz))
      (R.le_of_eqv (R.eqv_trans (R.add_respects (mqm_eqv _ _) (R.eqv_refl _)) (mq_addR _ _))))
  exact R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add hp (rhoS_bd hd0 hZ0)) (R.le_of_eqv (mq_addR _ _)))

/-- **`Re log w ≤ log(T+1)`** on the line, for `|t| ≤ T`. -/
theorem lre_le (t : R) {T : Nat} (ht : R.Le (R.abs t) (R.ofQ (mq T)))
    (hd : R.Le (R.ofQ (invSucc (2 * 1 + 1))) (wLine t).re) :
    R.Le (lzk (wLine t) hd 0).re (R.lnat T) := by
  refine R.le_of_exp_le (R.le_of_sq_le_pos (R.expPosBound _) (R.exp_nonneg _) ?_)
  have h1 := R.exp_half_log_sq ((R.posBound_of_ge (2 * 1 + 1) (re_shift hd 0)).sumSq (wk (wLine t) 0).im)
  refine R.le_trans (R.le_of_eqv h1) (R.le_trans ?_ (R.le_of_eqv (R.eqv_symm (R.mul_respects (R.exp_lnat T) (R.exp_lnat T)))))
  -- `(¼)² + (t/2)² ≤ (T+1)²`
  have htt : R.Le (t * t) (R.ofQ (mq T) * R.ofQ (mq T)) :=
    R.le_trans (R.le_of_eqv (R.eqv_symm (st_abs_sq t))) (rmul_le2 ht ht (R.ofQ_le (ofInt_nonneg _)) (R.abs_nonneg _))
  have e : R.Eqv ((wk (wLine t) 0).re * (wk (wLine t) 0).re + (wk (wLine t) 0).im * (wk (wLine t) 0).im)
      (R.ofQ (invSucc 3 * invSucc 3) + R.ofQ (invSucc 3) * (t * t)) :=
    RE.eqv [t] (e1 := .add (.mul (.add (.const (invSucc 3)) (.const (mq 0))) (.add (.const (invSucc 3)) (.const (mq 0))))
      (.mul (.add (.mul (.const (invSucc 1)) (.var 0)) (.const 0)) (.add (.mul (.const (invSucc 1)) (.var 0)) (.const 0))))
      (e2 := .add (.const (invSucc 3 * invSucc 3)) (.mul (.const (invSucc 3)) (.mul (.var 0) (.var 0))))
      fun _ => by simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring
  refine R.le_trans (R.le_of_eqv e) (R.le_trans (R.add_le_add (R.le_refl _) (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 3)) htt))
    (R.le_of_eqv_of_le (RE.eqv [R.ofQ (mq T)] (e1 := .add (.const (invSucc 3 * invSucc 3)) (.mul (.const (invSucc 3)) (.mul (.var 0) (.var 0))))
      (e2 := .add (.const (invSucc 3 * invSucc 3)) (.mul (.const (invSucc 3)) (.mul (.var 0) (.var 0)))) fun _ => Q.eqv_refl _) ?_))
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (invSucc 3 * invSucc 3)) (.mul (.const (invSucc 3))
    (.mul (.const (mq T)) (.const (mq T))))) (e2 := .const (invSucc 3 * invSucc 3 + invSucc 3 * (mq T * mq T))) fun _ => Q.eqv_refl _))
    (R.le_trans (R.ofQ_le ?_) (R.le_of_eqv (R.eqv_symm (ofQ_mulE _ _))))
  unfold Q.Le invSucc mq ofInt; simp only [mul_num, mul_den, add_num, add_den]; push_cast
  have h0 : (0 : Int) ≤ T := Int.natCast_nonneg _
  have h1 := Int.mul_nonneg h0 h0
  iring_nf at h1 ⊢; omega

/-- The exponent constant `n_G`. -/
abbrev nG (r k : Nat) : Nat := 2 + 2 * (1 + r) + 2 * k

/-- The bookkeeping of exponents. -/
theorem gl_arith {L P E2 Bre Are : R} {r k : Nat} (p1 : R.Le (-R.ofQ 2) E2)
    (p2 : R.Le (-(R.ofQ (invSucc 3) * L) + -(R.ofQ (invSucc 1) * P) + -R.ofQ (invSucc 3) + -R.ofQ (mq r)) Bre)
    (p3 : R.Le (-R.ofQ (mq k)) (-Are)) :
    R.Le (-R.ofQ (mq (nG r k)) + -(R.ofQ (invSucc 1) * L + P)) (E2 + ((Bre + -Are) + (Bre + -Are))) := by
  have hs := R.add_le_add p1 (R.add_le_add (R.add_le_add p2 p3) (R.add_le_add p2 p3))
  refine R.le_trans ?_ (R.le_trans hs (R.le_refl _))
  refine R.le_trans (R.le_of_eqv (RE.eqv [L, P] (e1 := .add (.neg (.const (mq (nG r k)))) (.neg (.add (.mul (.const (invSucc 1)) (.var 0)) (.var 1))))
    (e2 := .add (.add (.neg (.const 2)) (.add (.add (.add (.add (.add (.neg (.mul (.const (invSucc 3)) (.var 0))) (.neg (.mul (.const (invSucc 1)) (.var 1)))) (.neg (.const (invSucc 3)))) (.neg (.const (mq r)))) (.neg (.const (mq k)))) (.add (.add (.add (.add (.neg (.mul (.const (invSucc 3)) (.var 0))) (.neg (.mul (.const (invSucc 1)) (.var 1)))) (.neg (.const (invSucc 3)))) (.neg (.const (mq r)))) (.neg (.const (mq k)))))) (.neg (.const (mq 1 + invSucc 1))))
    fun _ => by
      simp only [RE.ev]; unfold Q.Eqv nG; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt, invSucc,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]
      push_cast; iring)) ?_
  refine R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.ofQ_le (show Q.Le 0 (mq 1 + invSucc 1) by
    unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den]; decide)))) (R.le_of_eqv ?_)
  exact RE.eqv [_] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun _ => by qringc

/-- **`|π^{−w}Γ(w)|² ≥ E₁^{−n_G}·(T+1)^{−1/2}·e^{−π|t|/2}`** on `w = ¼ + it/2`, for `|t| ≤ T`, `‖w‖ ≥ Z₀`. -/
theorem zgam_nsq (t : R) {T : Nat} (ht : R.Le (R.abs t) (R.ofQ (mq T))) (hZ : R.Le (R.ofQ (mq Z0)) (norm (wLine t))) :
    R.Le (R.ofQ (invSucc (E1 ^ nG (rhoK 1 * 2 + 2) (KAg Z0) - 1)) *
        R.exp (-(R.ofQ (invSucc 1) * R.lnat T + R.piHalf * R.abs t)))
      (normSq (zGam t)) := by
  have hd : R.Le (R.ofQ (invSucc (2 * 1 + 1))) (wLine t).re := (FD_gd (wFD t)).1
  have hS := (FD_gd (wFD t)).2
  have hd0 : R.Le (R.ofQ (invSucc (2 * 1 + 1))) (gpt Z0).re := gpt_re_ge _ _
  have hS0 : R.Le (norm (gpt Z0)) (R.ofQ (mq (Z0 + 1))) := gpt_norm_le _
  have hZ0 : R.Le (R.ofQ (mq Z0)) (norm (gpt Z0)) := R.le_trans (mq_cast_le (Nat.le_succ _)) (gpt_norm_ge _)
  have st := stirling_exp (j := 1) (j0 := 1) hd hd0 hS hS0 hZ hZ0
  have g0 := gam_gpt (2 * 1 + 1) Z0 hd0 hS0
  have hA := sx_gpt_bd hd0 hZ0
  have hB := sx_re_lb hd hZ
  have hL := lre_le t ht hd
  -- the pieces of the exponent
  have p1 : R.Le (-R.ofQ 2) ((-(wLine t * ofR R.lpi)).re + (-(wLine t * ofR R.lpi)).re) := by
    refine R.le_trans ?_ (R.le_of_eqv (RE.eqv [R.lpi, t] (e1 := .neg (.mul (.const 2) (.mul (.const (invSucc 3)) (.var 0))))
      (e2 := .add (.neg (.add (.mul (.const (invSucc 3)) (.var 0)) (.neg (.mul (.mul (.const (invSucc 1)) (.var 1)) (.const 0)))))
        (.neg (.add (.mul (.const (invSucc 3)) (.var 0)) (.neg (.mul (.mul (.const (invSucc 1)) (.var 1)) (.const 0))))))
      fun _ => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, invSucc,
          show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
          show (2 : Q).den = 1 from rfl]; push_cast; iring))
    refine R.neg_le_neg (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (by decide)) (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 3))
      R.lpi_le4)) (R.le_of_eqv ?_))
    exact RE.eqv [] (e1 := .mul (.const 2) (.mul (.const (invSucc 3)) (.const (mq 4)))) (e2 := .const 2) fun _ => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, invSucc, mq, ofInt,
        show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; first | (push_cast; iring) | push_cast
  have hre : R.Eqv ((wk (wLine t) 0).re + -R.ofQ qhalf) (-R.ofQ (invSucc 3)) :=
    RE.eqv [] (e1 := .add (.add (.const (invSucc 3)) (.const (mq 0))) (.neg (.const qhalf))) (e2 := .neg (.const (invSucc 3)))
      fun _ => by simp only [RE.ev]; unfold Q.Eqv qhalf; simp only [add_num, add_den, neg_num, neg_den, mq, ofInt, invSucc]; decide
  have him : R.Eqv (R.abs (wk (wLine t) 0).im) (R.ofQ (invSucc 1) * R.abs t) :=
    R.eqv_trans (R.abs_respects (RE.eqv [t] (e1 := .add (.mul (.const (invSucc 1)) (.var 0)) (.const 0))
      (e2 := .mul (.const (invSucc 1)) (.var 0)) fun _ => by qringc)) (R.eqv_trans (R.abs_mul_eqv _ _)
        (R.mul_respects (R.eqv_trans (R.abs_ofQ_eqv _) (R.ofQ_eqv (by decide))) (R.eqv_refl _)))
  have p2 : R.Le (-(R.ofQ (invSucc 3) * R.lnat T) + -(R.ofQ (invSucc 1) * (R.piHalf * R.abs t)) + -R.ofQ (invSucc 3) +
      -R.ofQ (mq (rhoK 1 * 2 + 2))) (Sx (wLine t) hd hZ).re := by
    refine R.le_trans ?_ hB
    refine R.add_le_add (R.add_le_add (R.add_le_add ?_ ?_) ?_) (R.le_refl _)
    · refine R.le_trans (R.neg_le_neg (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 3)) hL)) (R.le_of_eqv ?_)
      refine R.eqv_trans ?_ (R.mul_respects (R.eqv_symm hre) (R.eqv_refl _))
      exact RE.eqv [(lzk (wLine t) hd 0).re] (e1 := .neg (.mul (.const (invSucc 3)) (.var 0)))
        (e2 := .mul (.neg (.const (invSucc 3))) (.var 0)) fun _ => by qringc
    · refine R.neg_le_neg (R.le_of_eqv ?_)
      refine R.eqv_trans (R.mul_respects him (R.eqv_refl _)) ?_
      exact RE.eqv [R.abs t, R.piHalf] (e1 := .mul (.mul (.const (invSucc 1)) (.var 0)) (.var 1))
        (e2 := .mul (.const (invSucc 1)) (.mul (.var 1) (.var 0))) fun _ => by qringc
    · exact R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (invSucc 3))) (e2 := .neg (.add (.const (invSucc 3)) (.const (mq 0))))
        fun _ => by simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mq, ofInt, invSucc]; decide)
  have p3 : R.Le (-R.ofQ (mq (KAg Z0))) (-(Sx (gpt Z0) hd0 hZ0).re) :=
    R.neg_le_neg (R.le_trans (R.le_abs_self' _) (R.le_trans (abs_re_le _) hA))
  have hX := gl_arith p1 p2 p3
  show R.Le _ (normSq (exp (-(wLine t * ofR R.lpi)) * Gam (2 * 1 + 1) (cxM (wLine t)) (wLine t) hd hS))
  generalize Gam (2 * 1 + 1) (cxM (wLine t)) (wLine t) hd hS = Gw at st ⊢
  generalize Gam (2 * 1 + 1) (Z0 + 1) (gpt Z0) hd0 hS0 = G0 at st g0
  generalize Sx (wLine t) hd hZ = B at st hX
  generalize Sx (gpt Z0) hd0 hZ0 = A at st hX
  generalize (-(wLine t * ofR R.lpi)) = E at hX ⊢
  have eG : R.Eqv (normSq Gw) (normSq G0 * R.exp ((B + -A).re + (B + -A).re)) := by
    refine R.eqv_trans (normSq_respects st) (R.eqv_trans (normSq_mul _ _) (R.eqv_trans (R.mul_respects (normSq_mul _ _)
      (R.eqv_refl _)) (R.eqv_trans (R.mul_respects (R.mul_respects (R.eqv_refl _) (normSq_exp _)) (normSq_exp _)) ?_)))
    refine R.eqv_trans (RE.eqv [normSq G0, R.exp ((-A).re + (-A).re), R.exp (B.re + B.re)]
      (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 0) (.mul (.var 1) (.var 2))) fun v => by qringc)
      (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.exp_respects ?_)))
    exact RE.eqv [A.re, B.re] (e1 := .add (.add (.neg (.var 0)) (.neg (.var 0))) (.add (.var 1) (.var 1)))
      (e2 := .add (.add (.var 1) (.neg (.var 0))) (.add (.var 1) (.neg (.var 0)))) fun v => by qringc
  have eZ : R.Eqv (normSq (exp E * Gw)) (R.exp (E.re + E.re) * (normSq G0 * R.exp ((B + -A).re + (B + -A).re))) :=
    R.eqv_trans (normSq_mul _ _) (R.mul_respects (normSq_exp _) eG)
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm eZ))
  have h1 : R.Le (R.exp ((B + -A).re + (B + -A).re)) (normSq G0 * R.exp ((B + -A).re + (B + -A).re)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [R.exp ((B + -A).re + (B + -A).re)] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0))
      fun v => by qringc)) (R.mul_le_mul_nonneg g0 (R.exp_nonneg _))
  refine R.le_trans ?_ (R.mul_le_mul_left' (R.exp_nonneg _) h1)
  refine R.le_trans ?_ (R.le_of_eqv (R.exp_add _ _))
  refine R.le_trans ?_ (R.exp_mono hX)
  refine R.le_trans (R.mul_le_mul_nonneg (exp_neg_ge _) (R.exp_nonneg _)) (R.le_of_eqv (R.eqv_symm (R.exp_add _ _)))

theorem invS_mul (a b : Nat) : Q.Eqv (invSucc (a * b + a + b)) (invSucc a * invSucc b) := by
  unfold Q.Eqv invSucc; simp only [mul_num, mul_den]; push_cast; iring

/-- **`y ≤ x` from `y² ≤ x²`**, `x ≥ 0`, `y ≥ 1/(e+1)`. -/
theorem ge_of_sq_ge {x y : R} {e : Nat} (hy : R.Le (R.ofQ (invSucc e)) y) (hx : R.Le (R.ofQ 0) x)
    (h : R.Le (y * y) (x * x)) : R.Le y x := by
  have hw : R.Le (R.ofQ (invSucc e)) (x + y) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc e)) (e2 := .add (.const 0) (.const (invSucc e))) fun _ => by qringc))
      (R.add_le_add hx hy)
  have hm : R.Le (R.ofQ 0) ((x + -y) * (x + y)) := by
    refine R.le_trans ?_ (R.le_of_eqv (RE.eqv [x, y] (e1 := .add (.mul (.var 0) (.var 0)) (.neg (.mul (.var 1) (.var 1))))
      (e2 := .mul (.add (.var 0) (.neg (.var 1))) (.add (.var 0) (.var 1))) fun _ => by qringc))
    refine R.le_trans (R.le_of_eqv (RE.eqv [y * y] (e1 := .const 0) (e2 := .add (.var 0) (.neg (.var 0))) fun _ => by qringc))
      (R.add_le_add h (R.le_refl _))
  have h0 := R.nonneg_of_mul_pos (R.posBound_of_ge e hw) hm
  refine R.le_trans (R.le_of_eqv (RE.eqv [y] (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) fun _ => by qringc))
    (R.le_trans (R.add_le_add h0 (R.le_refl y)) (R.le_of_eqv (RE.eqv [x, y] (e1 := .add (.add (.var 0) (.neg (.var 1))) (.var 1))
      (e2 := .var 0) fun _ => by qringc)))

/-- **`‖π^{−w}Γ(w)‖ ≥ E₁^{−n_G}·(T+1)^{−1/4}·e^{−π|t|/4}`** on `w = ¼ + it/2`, for `|t| ≤ T`, `‖w‖ ≥ Z₀`. -/
theorem zgam_norm (t : R) {T : Nat} (ht : R.Le (R.abs t) (R.ofQ (mq T))) (hZ : R.Le (R.ofQ (mq Z0)) (norm (wLine t))) :
    R.Le (R.ofQ (invSucc (E1 ^ nG (rhoK 1 * 2 + 2) (KAg Z0) - 1)) *
        R.exp (-(R.ofQ (invSucc 3) * R.lnat T + R.ofQ (invSucc 1) * (R.piHalf * R.abs t))))
      (norm (zGam t)) := by
  have hn := zgam_nsq t ht hZ
  generalize E1 ^ nG (rhoK 1 * 2 + 2) (KAg Z0) - 1 = a at hn ⊢
  have hb := (R.expPosBound (-(R.ofQ (invSucc 3) * R.lnat T + R.ofQ (invSucc 1) * (R.piHalf * R.abs t)))).ge
  generalize (R.expPosBound (-(R.ofQ (invSucc 3) * R.lnat T + R.ofQ (invSucc 1) * (R.piHalf * R.abs t)))).c = b at hb
  refine ge_of_sq_ge (e := a * b + a + b) ?_ (norm_nonneg _) (R.le_trans ?_ (R.le_trans hn (normSq_le_norm_sq _)))
  · exact R.le_trans (R.le_of_eqv (R.eqv_trans (R.ofQ_eqv (invS_mul a b)) (R.eqv_symm (ofQ_mulE _ _))))
      (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg a)) hb)
  · have e2 : R.Eqv (R.exp (-(R.ofQ (invSucc 3) * R.lnat T + R.ofQ (invSucc 1) * (R.piHalf * R.abs t))) *
        R.exp (-(R.ofQ (invSucc 3) * R.lnat T + R.ofQ (invSucc 1) * (R.piHalf * R.abs t))))
        (R.exp (-(R.ofQ (invSucc 1) * R.lnat T + R.piHalf * R.abs t))) :=
      R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.exp_respects (RE.eqv [R.lnat T, R.piHalf * R.abs t]
        (e1 := .add (.neg (.add (.mul (.const (invSucc 3)) (.var 0)) (.mul (.const (invSucc 1)) (.var 1))))
          (.neg (.add (.mul (.const (invSucc 3)) (.var 0)) (.mul (.const (invSucc 1)) (.var 1)))))
        (e2 := .neg (.add (.mul (.const (invSucc 1)) (.var 0)) (.var 1))) fun _ => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, invSucc]
          push_cast; iring))
    generalize R.exp (-(R.ofQ (invSucc 3) * R.lnat T + R.ofQ (invSucc 1) * (R.piHalf * R.abs t))) = X at e2 hb ⊢
    generalize R.exp (-(R.ofQ (invSucc 1) * R.lnat T + R.piHalf * R.abs t)) = Y at e2 hn ⊢
    have hX0 : R.Le (R.ofQ 0) X := R.le_trans (R.ofQ_le (invSucc_nonneg b)) hb
    have hc1 : R.Le (R.ofQ (invSucc a)) (R.ofQ 1) := R.ofQ_le (invSucc_le_one a)
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (invSucc a), X] (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))
      (e2 := .mul (.var 0) (.mul (.var 0) (.mul (.var 1) (.var 1)))) fun _ => by qringc)) ?_
    refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg a)) (R.mul_le_mul_nonneg hc1 (R.mul_nonneg hX0 hX0))) ?_
    exact R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg a)) (R.le_of_eqv (R.eqv_trans (RE.eqv [X * X] (e1 := .mul (.const 1) (.var 0))
      (e2 := .var 0) fun _ => by qringc) e2))

end Cx

end TDLean.Constructive
