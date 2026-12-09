/-
  TDLean.Millennium.BSDCubeDer1 -- **the derivative `Λ'` at an arbitrary scale `sc : ScaleE`, and `I'(1)`
  termwise** (choice-free `L'(E, 1)` for the cube sums `x³ + y³ = p`, `p ≡ 4, 7, 8 (mod 9)`, part 1).

  The `E_p` pipeline `BSDp5LOne1`/`BSDp5LOne2` ported from the scale `p` to an arbitrary `sc : ScaleE`
  (`BSDeMellin1–3`), for `Λ(w) = I(w) + ε I(2 − w)` (`LamPE sc ε c hc`), `I(v) = ∫_0^∞ e^{vu} Ψ(u) du`:
  * **`LamPED`**: `Λ'(w) = I'(w) − ε I'(2 − w)`, `I'(v) = ∫_0^∞ u e^{vu} Ψ(u) du` (`IvCPE'`);
  * **`LamPE_hasDerivD`**: on every disk `‖w‖ ≤ S`, `Λ` has the derivative `Λ'`, with an explicit modulus;
  * **`LamPED_one`**: for `ε = −1`, `Λ'(1) = 2 I'(1)`;
  * `gDPE sc c m u = |u| c(m+1) e^{|u| − λₘ e^{|u|}}`, `λₘ = e^{LbPE sc m}`: the product bound (`gDPE_tpb`),
    local uniform continuity (`gDPE_locuc`), and **`IvCPE'_tsum`**: `I'(1) = Σₘ ∫_0^∞ gDPE sc c m`;
  * `gDPE_real`: the integrand is real.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDp5Gen5
import TDLean.Millennium.BSDeMellin3

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false

section DPE

variable (sc : ScaleE) (ε : Int) (c : Nat → Int) {B : Nat} (hc : CBd c B)

theorem IvCPE'_respects {v v' : Cx} (e : Eqv v v') : Eqv (IvCPE' sc c hc v) (IvCPE' sc c hc v') :=
  dLim_congr _ _ fun n => intI_congr _ _ _ _ _ _ fun _ =>
    mul_respects (eqv_refl _) (HvP_congrE sc c hc e _ _ _)

/-- **`Λ'(w) = I'(w) − ε I'(2 − w)`** at the scale `sc`. -/
def LamPED (w : Cx) : Cx := IvCPE' sc c hc w + -(ofZ ε * IvCPE' sc c hc (two + -w))

/-- **`Λ` has the derivative `Λ'`** on every disk `‖w‖ ≤ S`, with an explicit modulus. -/
theorem LamPE_hasDerivD (S : Nat) :
    ∃ ω : Nat → Nat, HasDerivOnD (Ball S) (fun w _ => LamPE sc ε c hc w) (fun w _ => LamPED sc ε c hc w) ω := by
  have h := compD (D := Ball S) (E := Ball (2 + S))
    (fun e ha => R.le_of_eqv_of_le (norm_respects (eqv_symm e)) ha) (IvCP_hasDerivE sc c hc (2 + S))
    (fun e => IvCP_respectsE sc c hc e) (reflD2 S) (fun z hz => norm_twow hz) (B := IvBPE' sc B (2 + S) + 1)
    (fun z hz => R.le_mq_up (IvCE'_bd sc c hc (norm_twow hz)) (Nat.le_succ _))
    (fun _ _ => R.le_mq_up norm_m11 (by omega))
  exact ⟨_, hasDerivOnD_congr (hasDerivOnD_congrG (addD (IvCP_hasDerivE sc c hc S)
    (cmulD h (ofZ ε) (norm_le_cxM _))) fun z _ => lamPd_alg _ _ _) fun _ _ => eqv_refl _⟩

/-- **`Λ'(1) = 2 I'(1)`** for the root number `ε = −1`. -/
theorem LamPED_one : Eqv (LamPED sc (-1) c hc oneB) (IvCPE' sc c hc oneB + IvCPE' sc c hc oneB) :=
  eqv_trans (add_respects (eqv_refl _) (neg_respects (mul_respects (eqv_refl _)
    (IvCPE'_respects sc c hc two_one_B)))) (lamP1_alg _)

end DPE

section GPE

variable (sc : ScaleE)

/-- `|u| c(m+1) e^{|u| − λₘ e^{|u|}}`, `λₘ = e^{LbPE sc m}`. -/
abbrev gDPE (c : Nat → Int) (m : Nat) (u : R) : Cx := ofR (R.abs u) * thBcPE sc c oneB m (R.abs u)

theorem gDPE_norm {c : Nat → Int} {B : Nat} (hc : CBd c B) (m : Nat) (u : R) :
    R.Le (norm (gDPE sc c m u)) (R.ofQ (mq (2 * B)) * (R.ofQ (mq (m + 1)) *
      R.exp (R.ofQ (mq 2) * R.abs u + -(R.exp (LbPE sc m) * R.exp (R.abs u))))) := by
  show R.Le (norm (ofR (R.abs u) * thBcPE sc c oneB m (R.abs u))) _
  have ht : R.Le (R.ofQ 0) (R.abs u) := R.abs_nonneg u
  have hn := thBcP_normE sc hc oneB m (R.abs u)
  generalize R.abs u = t at ht hn ⊢
  generalize R.exp (LbPE sc m) * R.exp t = Y at hn ⊢
  have e1 : R.Le (norm (ofR t * thBcPE sc c oneB m t)) (t * (R.ofQ (mq (2 * B)) *
      (R.ofQ (mq (m + 1)) * R.exp (R.ofQ (mq 1) * t + -Y)))) :=
    R.le_of_eqv_of_le (norm_ofR_mul _ _) (R.le_trans (R.mul_le_mul_nonneg (R.le_of_eqv (R.abs_of_nonneg ht))
      (norm_nonneg _)) (R.mul_le_mul_left' ht hn))
  refine R.le_trans e1 (R.le_trans (R.le_of_eqv (RE.eqv [t, R.exp (R.ofQ (mq 1) * t + -Y)]
    (e1 := .mul (.var 0) (.mul (.const (mq (2 * B))) (.mul (.const (mq (m + 1))) (.var 1))))
    (e2 := .mul (.const (mq (2 * B))) (.mul (.const (mq (m + 1))) (.mul (.var 0) (.var 1)))) fun v => by qrv))
    (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
      (R.le_trans (tmul_exp ht _) (R.le_of_eqv (R.exp_respects (RE.eqv [t, Y]
        (e1 := .add (.var 0) (.add (.mul (.const (mq 1)) (.var 0)) (.neg (.var 1))))
        (e2 := .add (.mul (.const (mq 2)) (.var 0)) (.neg (.var 1))) fun v => by qrv)))))))

/-- **The product bound** for the derivative integrand. -/
theorem gDPE_tpb {c : Nat → Int} {B : Nat} (hc : CBd c B) : TPB (gDPE sc c) (2 * B * KPE sc 2) 0 :=
  fun m n u hu =>
  R.le_trans (gDPE_norm sc hc m u) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (thBP_rightE sc (S := 2) (R.le_refl _) hu)) (R.le_of_eqv (K_alg _ _ _ _)))

theorem thBcPE_one_bd {c : Nat → Int} {B : Nat} (hc : CBd c B) (m : Nat) (u : R) :
    R.Le (norm (thBcPE sc c oneB m (R.abs u))) (R.ofQ (mq (2 * B * KPE sc 1))) := by
  have hr : R.Le (r2 m * r2 0) (R.ofQ 1) := rr_le1 m
  refine R.le_trans (thBcP_normE sc hc oneB m (R.abs u)) (R.le_trans (R.mul_le_mul_left'
    (R.ofQ_le (ofInt_nonneg _))
    (R.le_trans (thBP_rightE sc (S := 1) (n := 0) (R.le_refl _) (R.le_trans (R.ofQ_le (ofInt_nonneg 0))
      (R.abs_nonneg u))) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hr))) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .mul (.const (mq (2 * B))) (.mul (.const (mq (KPE sc 1))) (.const 1)))
    (e2 := .const (mq (2 * B * KPE sc 1))) fun v => by
      simp only [RE.ev]; generalize KPE sc 1 = K; unfold Q.Eqv mq ofInt
      simp only [mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; push_cast; ring_nf; try decide

/-- The modulus of `gDPE`. -/
abbrev gDPωE (c : Nat → Int) (B : Nat) (m : Nat) : Nat → Nat → Nat := fun A k =>
  (fun _ j => j) A ((2 * B * KPE sc 1) * (2 * k + 1 + 1)) + thBcωPE sc c oneB m A (A * (2 * k + 1 + 1))

theorem gDPE_locuc {c : Nat → Int} {B : Nat} (hc : CBd c B) (m : Nat) : LocUC (gDPE sc c m) (gDPωE sc c B m) :=
  by have h := locuc_mulA ofR_abs_locuc (locuc_absB (thBcP_locucE sc c oneB m)) ofR_abs_bd
       (thBcPE_one_bd sc hc m)
     exact h

section TPE

variable (c : Nat → Int) {B : Nat} (hc : CBd c B)

/-- **`Σₘ gDPE sc c m (u) = u e^u Ψ(u)`** for `u ≥ 0`. -/
theorem gDPE_tsum {u : R} (hu : R.Le (R.ofQ 0) u) :
    Eqv (tsumF (gDPE sc c) (gDPE_tpb sc hc) u) (ofR u * HVPE sc c hc oneB u) := by
  unfold HVPE HvPE tsumR tsumF
  refine eqv_trans (dLim_congr _ (DBound_cmul (ofR u) (rpb_dbound (hBP_rpbE sc hc (norm_le_cxM oneB)) u))
    fun m => ?_) (dLim_cmul _ _ _)
  have h := mul_respects (ofR_respects' (R.abs_of_nonneg hu)) (locuc_respects (thBcP_locucE sc c oneB m)
    (R.eqv_trans (R.abs_of_nonneg hu) (R.eqv_symm (R.rpos_of_nonneg hu))))
  exact h

/-- The `m`-th term `∫_0^∞ u c(m+1) e^{u − λₘ eᵘ} du`. -/
abbrev termDPE (m : Nat) : Cx := HInt (gDPE sc c m) (gDPE_locuc sc hc m) (rdecay_m (gDPE_tpb sc hc) m)

/-- **`I'(1) = Σₘ ∫_0^∞ u c(m+1) e^{u − λₘ eᵘ} du`.** -/
theorem IvCPE'_tsum :
    Eqv (IvCPE' sc c hc oneB) (dLim (termDPE sc c hc) (hint_dbound (gDPE_locuc sc hc) (gDPE_tpb sc hc))) := by
  refine eqv_trans ?_ (HInt_tsum (gDPE_locuc sc hc) (gDPE_tpb sc hc))
  unfold IvCPE' HInt
  exact dLim_congr _ _ fun n => intI_congr _ _ _ _ _ _ fun τ => eqv_symm (gDPE_tsum sc c hc (argR_nonneg n τ))

end TPE

/-- `gDPE sc c m u = c(m+1) |u| e^{|u| − λₘ e^{|u|}}` is real. -/
theorem gDPE_real (c : Nat → Int) (m : Nat) (u : R) :
    Eqv (gDPE sc c m u) (ofR (R.ofQ (ofInt (c (m + 1))) *
      (R.abs u * R.exp (R.abs u + -(R.exp (LbPE sc m) * R.exp (R.abs u)))))) := by
  have e1 : Eqv (thBPE sc oneB m (R.abs u))
      (ofR (R.exp (R.abs u + -(R.exp (LbPE sc m) * R.exp (R.abs u))))) := by
    refine eqv_trans (exp_respects ⟨R.eqv_trans (thBP_reE sc oneB m (R.abs u)) ?_, ?_⟩) (exp_ofR _)
    · exact RE.eqv [R.abs u, R.exp (LbPE sc m) * R.exp (R.abs u)]
        (e1 := .add (.mul (.const (mq 1)) (.var 0)) (.neg (.var 1))) (e2 := .add (.var 0) (.neg (.var 1)))
        fun v => by qrc
    · exact RE.eqv [R.abs u, R.exp (LbPE sc m) * R.exp (R.abs u)]
        (e1 := .add (.add (.mul (.const (mq 1)) (.const 0)) (.mul (.const 0) (.var 0))) (.neg (.const 0)))
        (e2 := .const 0) fun v => by qrc
  refine eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) e1)) ?_
  generalize R.exp (R.abs u + -(R.exp (LbPE sc m) * R.exp (R.abs u))) = X
  unfold ofZ
  exact ⟨RE.eqv [R.abs u, X]
      (e1 := .add (.mul (.var 0) (.add (.mul (.const (ofInt (c (m + 1)))) (.var 1))
        (.neg (.mul (.const 0) (.const 0)))))
        (.neg (.mul (.const 0) (.add (.mul (.const (ofInt (c (m + 1)))) (.const 0)) (.mul (.const 0) (.var 1))))))
      (e2 := .mul (.const (ofInt (c (m + 1)))) (.mul (.var 0) (.var 1))) fun v => by qrc,
    RE.eqv [R.abs u, X]
      (e1 := .add (.mul (.var 0) (.add (.mul (.const (ofInt (c (m + 1)))) (.const 0)) (.mul (.const 0) (.var 1))))
        (.mul (.const 0) (.add (.mul (.const (ofInt (c (m + 1)))) (.var 1)) (.neg (.mul (.const 0) (.const 0))))))
      (e2 := .const 0) fun v => by qrc⟩

end GPE

end TDLean.Millennium.BSD.MCx

/-- info: 'TDLean.Millennium.BSD.MCx.LamPE_hasDerivD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamPE_hasDerivD

/-- info: 'TDLean.Millennium.BSD.MCx.LamPED_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamPED_one

/-- info: 'TDLean.Millennium.BSD.MCx.IvCPE'_tsum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.IvCPE'_tsum

/-- info: 'TDLean.Millennium.BSD.MCx.gDPE_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.gDPE_real
