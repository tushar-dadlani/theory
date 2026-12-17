/-
  TDLean.Constructive.CxXiTaylor -- **Taylor data for `ξ` at any centre, and a lower bound for
  `|ξ|` at `Re s = 3`**: for `‖z₀‖ ≤ T₀`, `ξ(z) = Σ_{n<N} aₙ(z − z₀)ⁿ + O(XB·2^{−N})` on `‖z − z₀‖ ≤ 1/4`
  with `|aₙ| ≤ 4 XB` (`Cx.xi_rep`, `Cx.xTc_bd`); and at `w = 3/2 + it/2` (`s = 3 + it`)
  `|ξ|² ≥ 1/(K+1)` with `K` explicit in a bound for `|t|` (`Cx.xi_right_low`), from
  `ξ = 2w(w − 1/2)·π^{−w}Γ(w)ζ(2w)` and the lower bounds for each factor.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxFdPoint
import TDLean.Constructive.CxHoloDeriv
import TDLean.Constructive.CxXiData
import TDLean.Constructive.CxHardyZ
import TDLean.Constructive.CxXiIVT
import TDLean.Constructive.CxZetaLowMu
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Taylor data -/

theorem ball_of_near {T0 c : Nat} {z0 w : Cx} (h0 : Ball T0 z0) (hw : R.Le (norm (w + -z0)) (R.ofQ (mq c))) :
    Ball (T0 + c) w :=
  R.le_trans (norm_split_le w z0) (R.le_trans (R.add_le_add h0 hw) (R.le_of_eqv (RE.eqv []
    (e1 := .add (.const (mq T0)) (.const (mq c))) (e2 := .const (mq (T0 + c))) fun v => by qr2)))

theorem ds_le4 {z0 w : Cx} (h : DS z0 0 w) : R.Le (norm (w + -z0)) (R.ofQ (mq 4)) :=
  R.le_trans h (R.ofQ_le (by unfold Q.Le mq ofInt rho invSucc; decide))

theorem db_le4 {z0 w : Cx} (h : DB z0 0 w) : R.Le (norm (w + -z0)) (R.ofQ (mq 4)) :=
  R.le_trans h (R.ofQ_le (by unfold Q.Le mq ofInt rho invSucc; decide))

/-- The modulus of `ξ` on `‖w‖ ≤ T₀ + 4`. -/
abbrev xωu (T0 : Nat) : Nat → Nat := fun k => (Xi_hasDeriv (T0 + 4)).1 0 + (XB' (T0 + 4) + 1) * (k + 1)

theorem xi_uc_ds {T0 : Nat} {z0 : Cx} (h0 : Ball T0 z0) :
    ∀ k z w, DS z0 0 z → DS z0 0 w → R.Le (norm (z + -w)) (R.ofQ (invSucc (xωu T0 k))) →
      R.Le (norm (Xi z + -Xi w)) (R.ofQ (invSucc k)) := fun k z w hz hw h =>
  Xi_ucs (T0 + 4) k z w (ball_of_near h0 (ds_le4 hz)) (ball_of_near h0 (ds_le4 hw)) h

theorem xi_bd_ds {T0 : Nat} {z0 : Cx} (h0 : Ball T0 z0) :
    ∀ w, DS z0 0 w → R.Le (norm (Xi w)) (R.ofQ (mq (XB (T0 + 4)))) := fun _ hw =>
  Xi_bd (ball_of_near h0 (ds_le4 hw))

/-- **The Taylor coefficients of `ξ` at `z₀`.** -/
abbrev xTc (T0 : Nat) (z0 : Cx) (h0 : Ball T0 z0) : Nat → Cx := tcoef (xi_uc_ds h0) (xi_bd_ds h0)

theorem qpw_one1 : ∀ n, Q.Eqv (qpw (mq (0 + 1)) n) 1
  | 0 => Q.eqv_refl _
  | n + 1 => Q.eqv_trans (Q.mul_respects (qpw_one1 n) (Q.eqv_refl _)) (by unfold Q.Eqv mq ofInt; decide)

theorem tb_gen (B n : Nat) : Q.Le (qpw (mq (0 + 1)) n * mq (2 * (B * 2))) (mq (4 * B)) :=
  Q.le_of_eqv (Q.eqv_trans (Q.mul_respects (qpw_one1 n) (Q.eqv_refl _)) (by
    unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; push_cast; iring))

theorem xTc_bd (T0 : Nat) (z0 : Cx) (h0 : Ball T0 z0) (n : Nat) :
    R.Le (norm (xTc T0 z0 h0 n)) (R.ofQ (mq (4 * XB (T0 + 4)))) := by
  have h := tcoef_bound (F := Xi) (z0 := z0) (m := 0) (ωu := xωu T0) (BS := XB (T0 + 4))
    (xi_uc_ds h0) (xi_bd_ds h0) n
  exact R.le_trans h (R.ofQ_le (tb_gen (XB (T0 + 4)) n))

/-- **The Taylor representation of `ξ` at `z₀`** on `‖z − z₀‖ ≤ 1/4`. -/
theorem xi_rep (T0 : Nat) (z0 : Cx) (h0 : Ball T0 z0) {z : Cx} (hz : R.Le (norm (z + -z0)) (R.ofQ (invSucc 3)))
    (N : Nat) :
    R.Le (norm (Xi z + -esum (fun n => pow (z + -z0) n * xTc T0 z0 h0 n) N))
      (R.ofQ (cR 0 (XB (T0 + 4)) N + cR 0 (XB (T0 + 4)) N)) := by
  have h := taylor_rep (m := 0) (F := Xi) (F' := Xid) (ωu := xωu T0)
    (BF := XB (T0 + 4)) (BF' := XB' (T0 + 4)) (BS := XB (T0 + 4)) hz
    (fun n a h ha hah hh => (Xi_hasDeriv (T0 + 4)).2 n a h (ball_of_near h0 (db_le4 ha))
      (ball_of_near h0 (db_le4 hah)) hh) (fun e => Xi_respects e)
    (fun e => Xid_respects e) (fun w hw => Xi_bd (ball_of_near h0 (db_le4 hw)))
    (fun w hw => Xid_bd (ball_of_near h0 (db_le4 hw))) (xi_uc_ds h0) (xi_bd_ds h0) N
  exact h

/-- The error is at most `128 XB/(N+1)`. -/
theorem cR_le (B N : Nat) : Q.Le (cR 0 B N + cR 0 B N) (mq (128 * B) * invSucc N) := by
  have h := qpw_half_le N
  have hB : Q.Le 0 (mq B) := ofInt_nonneg _
  unfold cR
  generalize qpw (invSucc 1) N = p at h
  refine Q.le_trans (Q.le_of_eqv (show Q.Eqv _ (mq (128 * B) * p) by
    unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring))
    (Q.mul_le_mul_left' (ofInt_nonneg _) h)

/-! ## `|ξ|` at `s = 3 + it` -/

/-- `w = 3/2 + it/2`, i.e. `s = 3 + it`. -/
abbrev wR (t : R) : Cx := ⟨R.ofQ (mq 3 * invSucc 1), R.ofQ (invSucc 1) * t⟩

theorem wR_FD {T : Nat} {t : R} (ht : R.Le (R.abs t) (R.ofQ (mq T))) : FD 0 (T + 2) 0 (wR t) := by
  refine ⟨R.ofQ_le (by unfold Q.Le mq ofInt invSucc; decide), ?_, ?_⟩
  · show R.Le (R.abs (R.ofQ (mq 3 * invSucc 1)) + R.abs (R.ofQ (invSucc 1) * t)) _
    refine R.le_trans (R.add_le_add (R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le (by unfold Q.Le mq ofInt invSucc; decide))))
      (R.le_trans (abs_half_le t) ht)) (R.le_trans (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const (mq 3 * invSucc 1)) (.const (mq T))) (e2 := .const (mq 3 * invSucc 1 + mq T)) fun _ => Q.eqv_refl _))
        (R.ofQ_le ?_))
    unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]; push_cast; omega
  · show R.Le _ (R.abs (R.ofQ (mq 3 * invSucc 1) + -R.ofQ (invSucc 1)) + R.abs (R.ofQ (invSucc 1) * t + -R.ofQ 0))
    refine R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 0))
      (e2 := .add (.const (invSucc 0)) (.const 0)) fun v => by qr2)) (R.add_le_add ?_ (R.abs_nonneg _))) (R.le_refl _)
    exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 0))
      (e2 := .add (.const (mq 3 * invSucc 1)) (.neg (.const (invSucc 1)))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]
          ; push_cast)) (R.le_abs_self' _)

theorem re_sq_le (z : Cx) : R.Le (z.re * z.re) (normSq z) :=
  R.le_trans (R.le_of_eqv (RE.eqv [z.re * z.re] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qr2))
    (R.add_le_add (R.le_refl _) (R.mul_self_nonneg _))

/-- `(a+1)(b+1) − 1`. -/
def kprod (a b : Nat) : Nat := a * b + a + b

theorem inv_mul_eqv (a b : Nat) : Q.Eqv (invSucc a * invSucc b) (invSucc (kprod a b)) := by
  unfold Q.Eqv invSucc kprod; simp only [mul_num, mul_den]; push_cast; iring

/-- The lower-bound constant at `s = 3 + it`, `|t| ≤ T`. -/
def KRt (T : Nat) : Nat :=
  kprod (kprod (E1 ^ (8 * 2) - 1) (KG 0 (T + 2))) (kprod (kprod (zK 1) (zK 1)) 1)

theorem one_mul_q (x : Q) : Q.Eqv (1 * x) x := by
  unfold Q.Eqv; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
  push_cast; iring

theorem KRt_eqv (T : Nat) : Q.Eqv (invSucc (KRt T))
    (1 * ((invSucc (E1 ^ (8 * 2) - 1) * invSucc (KG 0 (T + 2))) * (invSucc (zK 1) * invSucc (zK 1) * invSucc 1))) := by
  unfold KRt
  generalize E1 ^ (8 * 2) - 1 = a; generalize KG 0 (T + 2) = b; generalize zK 1 = c
  refine Q.eqv_symm (Q.eqv_trans (one_mul_q _) (Q.eqv_trans (Q.mul_respects (inv_mul_eqv a b)
      (Q.mul_respects (inv_mul_eqv c c) (Q.eqv_refl _))) (Q.eqv_trans (Q.mul_respects (Q.eqv_refl _)
        (inv_mul_eqv _ 1)) (inv_mul_eqv _ _))))

theorem poly_R_low (t : R) : R.Le (R.ofQ 1) (normSq (ofR (R.ofQ 2) * (wR t * (wR t + -hf)))) := by
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm (R.eqv_trans (normSq_ofR_mul _ _)
    (R.mul_respects (R.eqv_refl _) (normSq_mul _ _)))))
  have h1 := re_sq_le (wR t)
  have h2 := re_sq_le (wR t + -hf)
  have h1' : R.Le (R.ofQ (mq 3 * invSucc 1 * (mq 3 * invSucc 1))) (normSq (wR t)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq 3 * invSucc 1 * (mq 3 * invSucc 1)))
      (e2 := .mul (.const (mq 3 * invSucc 1)) (.const (mq 3 * invSucc 1))) fun _ => Q.eqv_refl _)) h1
  have h2' : R.Le (R.ofQ 1) (normSq (wR t + -hf)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1)
      (e2 := .mul (.add (.const (mq 3 * invSucc 1)) (.neg (.const (invSucc 1))))
        (.add (.const (mq 3 * invSucc 1)) (.neg (.const (invSucc 1))))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, neg_num, neg_den, mul_num,
            mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl] ; push_cast)) h2
  have h3 := lowmul h1' h2' (by unfold Q.Le mq ofInt invSucc; decide) (by unfold Q.Le; decide)
  have h4 := lowmul (R.le_refl (R.ofQ 2 * R.ofQ 2) |> fun _ => (R.le_of_eqv (RE.eqv [] (e1 := .const (2 * 2))
    (e2 := .mul (.const 2) (.const 2)) fun _ => Q.eqv_refl _) : R.Le (R.ofQ (2 * 2)) (R.ofQ 2 * R.ofQ 2))) h3
    (by unfold Q.Le; decide) (Q.mul_nonneg (by unfold Q.Le mq ofInt invSucc; decide) (by unfold Q.Le; decide))
  exact R.le_trans (R.ofQ_le (by unfold Q.Le mq ofInt invSucc; decide)) h4

theorem normSq_half_low {z : Cx} {c : Nat} (h : R.Le (R.ofQ (invSucc c)) (norm z)) :
    R.Le (R.ofQ (invSucc c * invSucc c * invSucc 1)) (normSq z) := by
  have h2 := lowmul h h (invSucc_nonneg _) (invSucc_nonneg _)
  have h3 := R.le_trans h2 (norm_sq_le_two z)
  have h4 := R.mul_le_mul_ofQ (invSucc_nonneg 1) h3
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans h4 (R.le_of_eqv ?_))
  · exact RE.eqv [] (e1 := .const (invSucc c * invSucc c * invSucc 1))
      (e2 := .mul (.const (invSucc 1)) (.const (invSucc c * invSucc c))) fun _ => Q.mul_comm _ _
  · exact RE.eqv [normSq z] (e1 := .mul (.const (invSucc 1)) (.mul (.const (mq 2)) (.var 0))) (e2 := .var 0)
      fun v => by simp only [RE.ev]; generalize v 0 = y; unfold Q.Eqv mq ofInt invSucc
                  simp only [mul_num, mul_den]; push_cast; iring

/-- **`|ξ(s)|² ≥ 1/(KRt T + 1)` at `s = 3 + it`, `|t| ≤ T`.** -/
theorem xi_right_low {T : Nat} {t : R} (ht : R.Le (R.abs t) (R.ofQ (mq T))) :
    R.Le (R.ofQ (invSucc (KRt T))) (normSq (Xi (wR t))) := by
  have hw := wR_FD ht
  have e := normSq_respects (Xi_strip hw)
  have hre0 : R.Le (R.ofQ 0) (wR t).re := R.ofQ_le (by unfold Q.Le mq ofInt invSucc; decide)
  have hB := exp_lpi_low (K := 2) (w := wR t) hre0 (R.ofQ_le (by unfold Q.Le mq ofInt invSucc; decide))
  have hC0 := gam_shift_low (j := 0) (w := wR t) (R.ofQ_le (by unfold Q.Le mq ofInt invSucc; decide)) hw.2.1
  have hC : R.Le (R.ofQ (invSucc (KG 0 (T + 2)))) (normSq (Gam 0 (T + 2) (wR t) (FD_gd hw).1 (FD_gd hw).2)) :=
    R.le_of_le_of_eqv hC0 (normSq_respects (Gam_resp (eqv_refl _) _ _ _ _))
  have hs : ZHalf 1 (wR t + wR t) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.const (invSucc 1))) (e2 := .const (1 + invSucc 1))
      fun _ => Q.eqv_refl _)) (R.le_trans (R.ofQ_le (show Q.Le (1 + invSucc 1) (mq 3 * invSucc 1 + mq 3 * invSucc 1) by
        unfold Q.Le mq ofInt invSucc; decide)) (R.le_of_eqv (RE.eqv [] (e1 := .const (mq 3 * invSucc 1 + mq 3 * invSucc 1))
          (e2 := .add (.const (mq 3 * invSucc 1)) (.const (mq 3 * invSucc 1))) fun _ => Q.eqv_refl _)))
  have hz := zeta_eqv_zetaC hs (FD_cdom hw).1.1 (FD_cdom hw).1.2 ⟨0, (FD_cdom hw).2⟩
  have hD0 := normSq_half_low (zeta_lower hs)
  have hD : R.Le (R.ofQ (invSucc (zK 1) * invSucc (zK 1) * invSucc 1))
      (normSq (zetaC 0 ((T + 2) + (T + 2)) (wR t + wR t) (FD_cdom hw).1.1 (FD_cdom hw).1.2 ⟨0, (FD_cdom hw).2⟩)) :=
    R.le_of_le_of_eqv hD0 (normSq_respects hz)
  have hBC := lowmul hB hC (invSucc_nonneg _) (invSucc_nonneg _)
  have hBCD := lowmul hBC hD (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _))
    (Q.mul_nonneg (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _)) (invSucc_nonneg _))
  have hall := lowmul (poly_R_low t) hBCD (by unfold Q.Le; decide)
    (Q.mul_nonneg (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _))
      (Q.mul_nonneg (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _)) (invSucc_nonneg _)))
  exact R.le_trans (R.ofQ_le (Q.le_of_eqv (KRt_eqv T))) (R.le_of_le_of_eqv hall (R.eqv_symm (R.eqv_trans e
    (R.eqv_trans (normSq_mul _ _) (R.mul_respects (R.eqv_refl _) (R.eqv_trans (normSq_mul _ _)
      (R.mul_respects (normSq_mul _ _) (R.eqv_refl _))))))))

/-- **`|ξ(3 + it)| ≥ 1/(KRt T + 1)`.** -/
theorem xi_right_norm {T : Nat} {t : R} (ht : R.Le (R.abs t) (R.ofQ (mq T))) :
    R.Le (R.ofQ (invSucc (KRt T))) (norm (Xi (wR t))) :=
  norm_ge_of_normSq (xi_right_low ht)

end Cx

end TDLean.Constructive
