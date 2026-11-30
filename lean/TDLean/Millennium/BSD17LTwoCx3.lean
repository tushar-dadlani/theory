/-
  TDLean.Millennium.BSD17LTwoCx3 -- **BSD rank 2: `I''(1)` termwise** (choice-free, part 3).

  Generic in the shift `a` and in `c` with `CBd c B`; `λₘ = β(m+1)/(a+1) = e^{LbA a m}`:
  `gD2A a c m u = |u|² c(m+1) e^{|u| − λₘ e^{|u|}}` has the two-sided product bound (`gD2A_tpb`) and is locally
  uniformly continuous (`gD2A_locuc`), and **`IvCA''_tsum`**: `I''(1) = ∫_0^∞ u² eᵘ Ψ(u) du = Σₘ ∫_0^∞ gD2A a c m`.
  (The bounds for the terms are in `BSD17LTwoCx4`.)

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSD17LTwoCx2
import TDLean.Millennium.BSD800LOneCx3

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false

theorem rr_le1 (m : Nat) : R.Le (r2 m * r2 0) (R.ofQ 1) :=
  R.le_trans (rmul_le2 (rpow_le_one' (rpowj_nonneg' 0) m) (rpow_le_one' (rpowj_nonneg' 0) 0)
    (R.ofQ_le (by unfold Q.Le; decide)) (R.rpow_nonneg _ _)) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const 1) (.const 1)) (e2 := .const 1) fun v => by simp only [RE.ev]; decide))

theorem mulK_one (K L : Nat) : R.Eqv (R.ofQ (mq K) * (R.ofQ (mq L) * R.ofQ 1)) (R.ofQ (mq (K * L))) :=
  RE.eqv [] (e1 := .mul (.const (mq K)) (.mul (.const (mq L)) (.const 1))) (e2 := .const (mq (K * L)))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt
      simp only [mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; push_cast; ring

section GA

variable (a : Nat)

/-- `|u| c(m+1) e^{|u| − λₘ e^{|u|}}`. -/
abbrev gDA (c : Nat → Int) (m : Nat) (u : R) : Cx := ofR (R.abs u) * thBcA a c oneB m (R.abs u)

/-- `|u|² c(m+1) e^{|u| − λₘ e^{|u|}}`. -/
abbrev gD2A (c : Nat → Int) (m : Nat) (u : R) : Cx := ofR (R.abs u) * gDA a c m u

theorem tmulE {t : R} (ht : R.Le (R.ofQ 0) t) (B m k : Nat) (Y : R) :
    R.Le (t * (R.ofQ (mq (2 * B)) * (R.ofQ (mq (m + 1)) * R.exp (R.ofQ (mq k) * t + -Y))))
      (R.ofQ (mq (2 * B)) * (R.ofQ (mq (m + 1)) * R.exp (R.ofQ (mq (k + 1)) * t + -Y))) :=
  R.le_trans (R.le_of_eqv (RE.eqv [t, R.exp (R.ofQ (mq k) * t + -Y)]
    (e1 := .mul (.var 0) (.mul (.const (mq (2 * B))) (.mul (.const (mq (m + 1))) (.var 1))))
    (e2 := .mul (.const (mq (2 * B))) (.mul (.const (mq (m + 1))) (.mul (.var 0) (.var 1)))) fun v => by qrv))
    (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
      (R.le_trans (tmul_exp ht _) (R.le_of_eqv (R.exp_respects (RE.eqv [t, Y]
        (e1 := .add (.var 0) (.add (.mul (.const (mq k)) (.var 0)) (.neg (.var 1))))
        (e2 := .add (.mul (.const (mq (k + 1))) (.var 0)) (.neg (.var 1))) fun v => by qrv))))))

theorem thBcA_one_norm {c : Nat → Int} {B : Nat} (hc : CBd c B) (m : Nat) (t : R) :
    R.Le (norm (thBcA a c oneB m t)) (R.ofQ (mq (2 * B)) *
      (R.ofQ (mq (m + 1)) * R.exp (R.ofQ (mq 1) * t + -(R.exp (LbA a m) * R.exp t)))) :=
  thBcA_norm a hc oneB m t

theorem gDA_norm {c : Nat → Int} {B : Nat} (hc : CBd c B) (m : Nat) (u : R) :
    R.Le (norm (gDA a c m u)) (R.ofQ (mq (2 * B)) * (R.ofQ (mq (m + 1)) *
      R.exp (R.ofQ (mq 2) * R.abs u + -(R.exp (LbA a m) * R.exp (R.abs u))))) := by
  show R.Le (norm (ofR (R.abs u) * thBcA a c oneB m (R.abs u))) _
  have ht : R.Le (R.ofQ 0) (R.abs u) := R.abs_nonneg u
  have hn := thBcA_one_norm a hc m (R.abs u)
  generalize R.abs u = t at ht hn ⊢
  generalize R.exp (LbA a m) * R.exp t = Y at hn ⊢
  exact R.le_of_eqv_of_le (norm_ofR_mul _ _) (R.le_trans (R.mul_le_mul_nonneg
    (R.le_of_eqv (R.abs_of_nonneg ht)) (norm_nonneg _)) (R.le_trans (R.mul_le_mul_left' ht hn)
      (tmulE ht B m 1 Y)))

theorem gD2A_norm {c : Nat → Int} {B : Nat} (hc : CBd c B) (m : Nat) (u : R) :
    R.Le (norm (gD2A a c m u)) (R.ofQ (mq (2 * B)) * (R.ofQ (mq (m + 1)) *
      R.exp (R.ofQ (mq 3) * R.abs u + -(R.exp (LbA a m) * R.exp (R.abs u))))) := by
  show R.Le (norm (ofR (R.abs u) * gDA a c m u)) _
  have ht : R.Le (R.ofQ 0) (R.abs u) := R.abs_nonneg u
  have hn := gDA_norm a hc m u
  generalize gDA a c m u = G at hn ⊢
  generalize R.abs u = t at ht hn ⊢
  generalize R.exp (LbA a m) * R.exp t = Y at hn ⊢
  exact R.le_of_eqv_of_le (norm_ofR_mul _ _) (R.le_trans (R.mul_le_mul_nonneg
    (R.le_of_eqv (R.abs_of_nonneg ht)) (norm_nonneg _)) (R.le_trans (R.mul_le_mul_left' ht hn)
      (tmulE ht B m 2 Y)))

theorem gD2A_tpb {c : Nat → Int} {B : Nat} (hc : CBd c B) : TPB (gD2A a c) (2 * B * KA a 3) 0 :=
  fun m n u hu => R.le_trans (gD2A_norm a hc m u) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (thBA_right a (S := 3) (R.le_refl _) hu)) (R.le_of_eqv (K_alg _ _ _ _)))

theorem thBcA_one_bd {c : Nat → Int} {B : Nat} (hc : CBd c B) (m : Nat) (u : R) :
    R.Le (norm (thBcA a c oneB m (R.abs u))) (R.ofQ (mq (2 * B * KA a 1))) := by
  refine R.le_trans (thBcA_norm a hc oneB m (R.abs u)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (R.le_trans (thBA_right a (S := 1) (n := 0) (R.le_refl _) (R.le_trans (R.ofQ_le (ofInt_nonneg 0))
      (R.abs_nonneg u))) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (rr_le1 m)))) (R.le_of_eqv ?_))
  exact mulK_one _ _

theorem gDA_bd {c : Nat → Int} {B : Nat} (hc : CBd c B) (m : Nat) (u : R) :
    R.Le (norm (gDA a c m u)) (R.ofQ (mq (2 * B * KA a 2))) := by
  refine R.le_trans (gDA_norm a hc m u) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (R.le_trans (thBA_right a (S := 2) (n := 0) (R.le_refl _) (R.le_trans (R.ofQ_le (ofInt_nonneg 0))
      (R.abs_nonneg u))) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (rr_le1 m)))) (R.le_of_eqv ?_))
  exact mulK_one _ _

abbrev gDAω (c : Nat → Int) (B : Nat) (m : Nat) : Nat → Nat → Nat := fun A k =>
  (fun _ j => j) A ((2 * B * KA a 1) * (2 * k + 1 + 1)) + thBcωA a c oneB m A (A * (2 * k + 1 + 1))

theorem gDA_locuc {c : Nat → Int} {B : Nat} (hc : CBd c B) (m : Nat) : LocUC (gDA a c m) (gDAω a c B m) :=
  by have h := locuc_mulA ofR_abs_locuc (locuc_absB (thBcA_locuc a c oneB m)) ofR_abs_bd (thBcA_one_bd a hc m)
     exact h

abbrev gD2Aω (c : Nat → Int) (B : Nat) (m : Nat) : Nat → Nat → Nat := fun A k =>
  (fun _ j => j) A ((2 * B * KA a 2) * (2 * k + 1 + 1)) + gDAω a c B m A (A * (2 * k + 1 + 1))

theorem gD2A_locuc {c : Nat → Int} {B : Nat} (hc : CBd c B) (m : Nat) : LocUC (gD2A a c m) (gD2Aω a c B m) :=
  by have h := locuc_mulA ofR_abs_locuc (gDA_locuc a hc m) ofR_abs_bd (gDA_bd a hc m)
     exact h

end GA

section TA

variable (a : Nat) (c : Nat → Int) {B : Nat} (hc : CBd c B)

/-- **`Σₘ gD2A c m (u) = u (u H₁(u))`** for `u ≥ 0`. -/
theorem gD2A_tsum {u : R} (hu : R.Le (R.ofQ 0) u) :
    Eqv (tsumF (gD2A a c) (gD2A_tpb a hc) u) (ofR u * (ofR u * HVA a c hc oneB u)) := by
  unfold HVA HvA tsumR tsumF
  refine eqv_trans (dLim_congr _ (DBound_cmul (ofR u) (DBound_cmul (ofR u)
    (rpb_dbound (hBA_rpb a hc (norm_le_cxM oneB)) u))) fun m => ?_)
    (eqv_trans (dLim_cmul _ (DBound_cmul (ofR u) (rpb_dbound (hBA_rpb a hc (norm_le_cxM oneB)) u)) _)
      (mul_respects (eqv_refl _) (dLim_cmul _ _ _)))
  have e := ofR_respects' (R.abs_of_nonneg hu)
  have h := mul_respects e (mul_respects e (locuc_respects (thBcA_locuc a c oneB m)
    (R.eqv_trans (R.abs_of_nonneg hu) (R.eqv_symm (R.rpos_of_nonneg hu)))))
  exact h

/-- The `m`-th term `∫_0^∞ u² c(m+1) e^{u − λₘ eᵘ} du`. -/
abbrev termD2 (m : Nat) : Cx := HInt (gD2A a c m) (gD2A_locuc a hc m) (rdecay_m (gD2A_tpb a hc) m)

/-- **`I''(1) = Σₘ ∫_0^∞ u² c(m+1) e^{u − λₘ eᵘ} du`.** -/
theorem IvCA''_tsum :
    Eqv (IvCA'' a c hc oneB) (dLim (termD2 a c hc) (hint_dbound (gD2A_locuc a hc) (gD2A_tpb a hc))) := by
  refine eqv_trans ?_ (HInt_tsum (gD2A_locuc a hc) (gD2A_tpb a hc))
  unfold IvCA'' HInt
  exact dLim_congr _ _ fun n => intI_congr _ _ _ _ _ _ fun τ => eqv_symm (gD2A_tsum a c hc (argR_nonneg n τ))

end TA

end TDLean.Millennium.BSD.MCx
