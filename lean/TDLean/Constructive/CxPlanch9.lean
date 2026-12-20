/-
  TDLean.Constructive.CxPlanch9 -- **P2d (Selberg): from the Riemann sum back to the integral**.

  `‖z‖² ≤ 2|z|²` (`normsq_le`), so `Σ_j ‖k(x_j)Δ‖² ≤ 2Δ·Re RS(|k|²) ≤ 2Δ(∫_{−S}^{S}|k|² + ε′)` (`sumRS_le`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPlanch8
import TDLean.Core.Ring
import TDLean.Core.SetTac

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `‖z‖² ≤ 2(z z̄).re`. -/
theorem normsq_le (z : Cx) : R.Le (norm z * norm z) (R.ofQ (mq 2) * (z * conj z).re) := by
  show R.Le ((R.abs z.re + R.abs z.im) * (R.abs z.re + R.abs z.im)) _
  have ha : R.Eqv (z.re * z.re) (R.abs z.re * R.abs z.re) :=
    R.eqv_trans (R.eqv_symm (R.abs_of_nonneg (R.mul_self_nonneg _))) (R.abs_mul_eqv _ _)
  have hb : R.Eqv (z.im * z.im) (R.abs z.im * R.abs z.im) :=
    R.eqv_trans (R.eqv_symm (R.abs_of_nonneg (R.mul_self_nonneg _))) (R.abs_mul_eqv _ _)
  have hd := R.mul_self_nonneg (R.abs z.re + -R.abs z.im)
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.add_le_add (R.le_refl ((R.abs z.re + R.abs z.im) * (R.abs z.re + R.abs z.im))) hd)
    (R.le_of_eqv ?_))
  · exact RE.eqv [R.abs z.re, R.abs z.im] (e1 := .mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1)))
      (e2 := .add (.mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1))) (.const 0)) fun _ => by simp only [RE.ev]; qeqA
  · refine R.eqv_trans ?_ (R.mul_respects (R.eqv_refl _) (R.eqv_symm (R.eqv_trans (mulconj_re z) (R.add_respects ha hb))))
    exact RE.eqv [R.abs z.re, R.abs z.im] (e1 := .add (.mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1)))
      (.mul (.add (.var 0) (.neg (.var 1))) (.add (.var 0) (.neg (.var 1)))))
      (e2 := .mul (.const (mq 2)) (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))) fun _ => by simp only [RE.ev]; qeqA

theorem stepS_nonneg (S Nn : Nat) : Q.Le 0 (R.step (-mq S) (mq S) Nn) := by
  unfold R.step Q.Le mq ofInt invSucc; simp only [mul_num, mul_den, add_num, add_den, neg_num, neg_den, sub_def,
    show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast
  have : (0 : Int) ≤ S := Int.natCast_nonneg _
  have h2 : (0 : Int) ≤ ((S : Int) * 1 + - -(S : Int) * 1) * 1 := by omega
  have h3 := Int.mul_nonneg h2 (show (0 : Int) ≤ 1 * (1 * 1) by decide)
  omega

section RSInt
variable (k : R → Cx) {M : Nat} {ωk : Nat → Nat} (hk : UCI k M ωk) {Bk : Nat} (hBk : ∀ u, R.Le (norm (k u)) (R.ofQ (mq Bk)))

include hk hBk in
/-- `|k|²` is uniformly continuous. -/
theorem kk_uci : UCI (fun u => k u * conj (k u)) M (fun m => ωk (Bk * (2 * m + 1 + 1)) + ωk (Bk * (2 * m + 1 + 1))) :=
  uci_mul hk (uci_conj hk) hBk (fun t => R.le_of_eqv_of_le (norm_conj _) (hBk t))

include hk hBk in
/-- **`Σ_j ‖k(x_j)Δ‖² ≤ 2Δ(Re ∫_{−S}^{S} |k|² + ε′)`.** -/
theorem sumRS_le (S Nn Kq : Nat) (hSM : S ≤ M)
    (hmesh : Q.Le (Q.abs (R.step (-mq S) (mq S) Nn)) (invSucc ((fun m => ωk (Bk * (2 * m + 1 + 1)) + ωk (Bk * (2 * m + 1 + 1))) (2 * Kq + 1)))) :
    R.Le (R.sumR (fun j => norm (aRS k S Nn j) * norm (aRS k S Nn j)) Nn)
      (R.ofQ (mq 2) * R.ofQ (R.step (-mq S) (mq S) Nn) *
        ((intI (fun u => k u * conj (k u)) (kk_uci k hk hBk) (negmq_abs_le' hSM) (mq_abs_le' hSM)).re + epsRS S Kq)) := by
  iset st := R.ofQ (R.step (-mq S) (mq S) Nn)
  have hst : R.Le (R.ofQ 0) st := R.ofQ_le (stepS_nonneg S Nn)
  -- termwise
  have hterm : ∀ j, R.Le (norm (aRS k S Nn j) * norm (aRS k S Nn j))
      (R.ofQ (mq 2) * st * ((k (xnode S Nn j) * conj (k (xnode S Nn j))).re * st)) := by
    intro j
    have hn : R.Eqv (norm (aRS k S Nn j)) (norm (k (xnode S Nn j)) * st) :=
      R.eqv_trans (norm_respects (mul_comm _ _)) (R.eqv_trans (norm_ofR_mul _ _) (R.eqv_trans (R.mul_comm _ _)
        (R.mul_respects (R.eqv_refl _) (R.abs_of_nonneg hst))))
    refine R.le_trans (R.le_of_eqv (R.mul_respects hn hn)) (R.le_trans (R.le_of_eqv ?_) (R.le_trans
      (R.mul_le_mul_nonneg (normsq_le (k (xnode S Nn j))) (R.mul_nonneg hst hst)) (R.le_of_eqv ?_)))
    · exact RE.eqv [norm (k (xnode S Nn j)), st] (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))
        (e2 := .mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) fun _ => by simp only [RE.ev]; qeqA
    · exact RE.eqv [(k (xnode S Nn j) * conj (k (xnode S Nn j))).re, st]
        (e1 := .mul (.mul (.const (mq 2)) (.var 0)) (.mul (.var 1) (.var 1)))
        (e2 := .mul (.mul (.const (mq 2)) (.var 1)) (.mul (.var 0) (.var 1))) fun _ => by simp only [RE.ev]; qeqA
  refine R.le_trans (R.sumR_le fun j _ => hterm j) (R.le_trans (R.le_of_eqv (R.sumR_smul _ _ Nn)) ?_)
  refine R.mul_le_mul_left' (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 2)) hst) ?_
  -- the Riemann sum of `|k|²`
  have hRS := intI_RS (kk_uci k hk hBk) (negmq_abs_le' hSM) (mq_abs_le' hSM) Kq Nn hmesh
  have hre : R.Eqv (R.sumR (fun j => (k (xnode S Nn j) * conj (k (xnode S Nn j))).re * st) Nn)
      (RSc (fun u => k u * conj (k u)) (-mq S) (mq S) Nn).re :=
    R.eqv_symm (RSc_re _ _ _ Nn)
  refine R.le_trans (R.le_of_eqv hre) ?_
  iset I := intI (fun u => k u * conj (k u)) (kk_uci k hk hBk) (negmq_abs_le' hSM) (mq_abs_le' hSM)
  iset Rs := RSc (fun u => k u * conj (k u)) (-mq S) (mq S) Nn
  have h1 : R.Le (Rs.re + -I.re) (norm (I + -Rs)) := by
    refine R.le_trans (R.le_abs_self' _) (R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects (RE.eqv [Rs.re, I.re]
      (e1 := .add (.var 0) (.neg (.var 1))) (e2 := .neg (.add (.var 1) (.neg (.var 0)))) fun _ => by simp only [RE.ev]; qeqA))
      (R.abs_neg_eqv _))) (abs_re_le _))
  have h2 := R.add_le_add (R.le_refl I.re) (R.le_trans h1 hRS)
  refine R.le_trans (R.le_of_eqv ?_) h2
  exact RE.eqv [Rs.re, I.re] (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1)))) fun _ => by simp only [RE.ev]; qeqA

end RSInt

section Inst
variable (k : R → Cx) {M : Nat} {ωk : Nat → Nat} (hk : UCI k M ωk) {Bk : Nat} (hBk : ∀ u, R.Le (norm (k u)) (R.ofQ (mq Bk)))

theorem twoS_abs (S : Nat) : Q.Le (Q.abs (mq S - -mq S)) (mq (2 * S)) := by
  have e : Q.Eqv (mq S - -mq S) (mq (2 * S)) := by
    unfold Q.Eqv mq ofInt; show (_ + -_ : Q).num * _ = _ * ((_ + -_ : Q).den : Int)
    simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring
  exact Q.le_of_eqv (Q.eqv_trans (Q.abs_respects e) (Q.abs_of_nonneg (ofInt_nonneg _)))

include hk hBk in
/-- `‖I(t)‖ ≤ 8B_k S`. -/
theorem IkP_bd (S : Nat) (hS : S ≤ M) (t : R) : R.Le (norm (IkP k hk hBk S hS t)) (R.ofQ (mq (8 * Bk * S))) := by
  refine R.le_trans (intI_bound _ _ _ (ofInt_nonneg (2 * Bk)) fun y _ => ?_) (R.ofQ_le ?_)
  · refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (hBk y) (phH_norm y _) (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))
      (R.le_of_eqv (R.eqv_trans (ofQ_mulE _ _) (R.ofQ_eqv ?_))))
    unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring
  · have h := Q.mul_le_mul_left' (ofInt_nonneg (2 * Bk)) (twoS_abs S)
    refine Q.le_trans (Q.add_le_add h h) (Q.le_of_eqv ?_)
    unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, add_num, add_den]; push_cast; iring

include hBk in
/-- `‖TS(t)‖ ≤ 4B_k S`. -/
theorem TSk_bd (S Nn : Nat) (t : R) : R.Le (norm (TSk k S Nn t)) (R.ofQ (mq (4 * Bk * S))) := by
  have hst : R.Le (R.ofQ 0) (R.ofQ (R.step (-mq S) (mq S) Nn)) := R.ofQ_le (stepS_nonneg S Nn)
  have hterm : ∀ j, R.Le (norm (aRS k S Nn j * phH t (xn S Nn j)))
      (R.ofQ (mq Bk) * R.ofQ (R.step (-mq S) (mq S) Nn) * R.ofQ (mq 2)) := fun j =>
    R.le_trans (norm_mul_le _ _) (rmul_le2 (R.le_trans (norm_mul_le _ _) (rmul_le2 (hBk _)
      (R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg hst))) (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)))
      (phH_norm _ _) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) hst) (norm_nonneg _))
  refine R.le_trans (norm_dsum_le _ Nn) (R.le_trans (R.sumR_le fun j _ => hterm j) (R.le_trans (R.le_of_eqv (R.sumR_constR _ Nn))
    (R.le_of_eqv ?_)))
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.mul_respects (ofQ_mulE _ _) (R.eqv_refl _)) (ofQ_mulE _ _)))
    (R.eqv_trans (ofQ_mulE _ _) (R.ofQ_eqv ?_))
  unfold Q.Eqv R.step mq ofInt invSucc; simp only [mul_num, mul_den, add_num, add_den, neg_num, neg_den, sub_def]; push_cast; iring

/-- The modulus of the trigonometric sum. -/
abbrev ωTS (k : R → Cx) (M S Nn : Nat) : Nat → Nat := ωDS (fun j m => ωph (M + S) (cxM (aRS k S Nn j) * (m + 1))) Nn

theorem TSk_uci (S Nn M : Nat) : UCI (TSk k S Nn) M (ωTS k M S Nn) :=
  uci_dsum (fun j => uci_cmul (aRS k S Nn j) (phx_locuc (xn S Nn j) (xnode_abs S Nn (min j Nn)
    (by have := Nat.min_le_right j Nn; omega)) M)) Nn

theorem mqmul_eqv (a b : Nat) : R.Eqv (R.ofQ (mq a) * R.ofQ (mq b)) (R.ofQ (mq (a * b))) :=
  R.eqv_trans (ofQ_mulE _ _) (R.ofQ_eqv (by unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring))

include hBk in
theorem TT_bd (S Nn : Nat) (t : R) :
    R.Le (norm (TSk k S Nn t * conj (TSk k S Nn t))) (R.ofQ (mq (4 * Bk * S * (4 * Bk * S)))) :=
  R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (TSk_bd k hBk S Nn t) (R.le_of_eqv_of_le (norm_conj _) (TSk_bd k hBk S Nn t))
    (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)) (R.le_of_eqv (mqmul_eqv _ _)))

include hBk in
theorem GTk_uci (E S Nn M : Nat) : UCI (GTk k E S Nn) M
    (fun m => (fun m' => gLip 1 (M + 0) * (m' + 1)) (4 * Bk * S * (4 * Bk * S) * (2 * m + 1 + 1)) +
      (fun m' => ωTS k M S Nn (4 * Bk * S * (2 * m' + 1 + 1)) + ωTS k M S Nn (4 * Bk * S * (2 * m' + 1 + 1))) (2 * (2 * m + 1 + 1))) := by
  have h := uci_mul (gHr_locuc (invE_norm E) rabs0_mq0 M) (uci_mul (TSk_uci k S Nn M) (uci_conj (TSk_uci k S Nn M))
    (TSk_bd k hBk S Nn) (fun t => R.le_of_eqv_of_le (norm_conj _) (TSk_bd k hBk S Nn t)))
    (fun t => gEa_norm (R.ofQ_le (invSucc_nonneg _)) t) (TT_bd k hBk S Nn)
  exact h

include hBk in
theorem GTk_re_le (E S Nn : Nat) (t : R) : R.Le (GTk k E S Nn t).re (R.ofQ (mq (2 * (4 * Bk * S * (4 * Bk * S))))) :=
  R.le_trans (R.le_abs_self' _) (R.le_trans (abs_re_le _) (R.le_trans (norm_mul_le _ _) (R.le_trans
    (rmul_le2 (gEa_norm (R.ofQ_le (invSucc_nonneg _)) t) (TT_bd k hBk S Nn t) (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))
    (R.le_of_eqv (mqmul_eqv _ _)))))

include hk hBk in
theorem I2_uci (S : Nat) (hS : S ≤ M) (A : Nat) (hAM : A ≤ M) :
    UCI (fun t => IkP k hk hBk S hS t * conj (IkP k hk hBk S hS t)) A
      (fun m => (fun m' => ωFkP M Bk ωk (4 * (M + 1) * (m' + 1))) (8 * Bk * S * (2 * m + 1 + 1)) +
        (fun m' => ωFkP M Bk ωk (4 * (M + 1) * (m' + 1))) (8 * Bk * S * (2 * m + 1 + 1))) := by
  have h := uci_mul (uci_mono (PhiF_uci (FkP_uc2 k hk hBk) (negmq_abs_le' hS) (mq_abs_le' hS)) hAM)
    (uci_conj (uci_mono (PhiF_uci (FkP_uc2 k hk hBk) (negmq_abs_le' hS) (mq_abs_le' hS)) hAM))
    (IkP_bd k hk hBk S hS) (fun t => R.le_of_eqv_of_le (norm_conj _) (IkP_bd k hk hBk S hS t))
  exact h

end Inst

section PFinal
variable (k : R → Cx) {M : Nat} {ωk : Nat → Nat} (hk : UCI k M ωk) {Bk : Nat} (hBk : ∀ u, R.Le (norm (k u)) (R.ofQ (mq Bk)))
  {E W q N S P Nn : Nat} (hE : E + 1 = W * W) (hW : 1 ≤ W) (hN : N + 1 = q * W + W) (hEN : E ≤ N)
  (hNn : Nn + 1 = S * W * P) (hS : 1 ≤ S) (hP : 1 ≤ P) (hSM : S ≤ M) (hNM : N + 1 ≤ M)
  {A : Nat} (hA : 1 ≤ A) (hAW : A ≤ W) (hAN : A < N + 1) (Kq : Nat)
  (hmesh : Q.Le (Q.abs (R.step (-mq S) (mq S) Nn)) (invSucc (ωFkP M Bk ωk (2 * Kq + 1))))
  (hmesh2 : Q.Le (Q.abs (R.step (-mq S) (mq S) Nn)) (invSucc ((fun m => ωk (Bk * (2 * m + 1 + 1)) + ωk (Bk * (2 * m + 1 + 1))) (2 * Kq + 1))))

theorem R0sp_nonneg (W E N P J : Nat) : R.Le (R.ofQ 0) (R0sp W E N P J) := by
  have h1 := R.mul_nonneg (Aker_nonneg W E N) (R.ofQ_le (ofInt_nonneg (2 * P - 1 + 2)))
  exact R.add_nonneg' (R.add_nonneg' h1 h1) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (gw8_nonneg E N))

include hE hW hN hEN hNn hS hP hSM hNM hA hAW hAN hmesh hmesh2 in
/-- **Plancherel as an inequality, final form**:
  `∫_{−A}^{A}|∫_{−S}^{S} k(u)e^{iut/2}du|² dt ≤ 2e·R₀·2Δ(∫_{−S}^{S}|k|² + ε) + 2ε²·2A`. -/
theorem planch_final :
    R.Le (intI _ (I2_uci k hk hBk S hSM A (by omega)) (negmq_abs_le A) (mq_abs_le A)).re
      ((R.ofQ (mq 2) * R.exp (R.ofQ 1)) * (R0sp W E N P Nn * (R.ofQ (mq 2) * R.ofQ (R.step (-mq S) (mq S) Nn) *
        ((intI (fun u => k u * conj (k u)) (kk_uci k hk hBk) (negmq_abs_le' hSM) (mq_abs_le' hSM)).re + epsRS S Kq))) +
        (R.ofQ (mq 2) * (epsRS S Kq * epsRS S Kq)) * R.ofQ (mq A + -(-mq A))) := by
  have pi := planch_ineq k hk hBk hE hW hN hEN hNn hS hP hSM hNM hA hAW hAN Kq hmesh (I2_uci k hk hBk S hSM A (by omega))
    (GTk_uci k hBk E S Nn M) (GTk_re_le k hBk E S Nn)
  refine R.le_trans pi (R.add_le_add (R.mul_le_mul_left' (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 2)) (R.exp_nonneg _))
    (R.mul_le_mul_left' (R0sp_nonneg W E N P Nn) (sumRS_le k hk hBk S Nn Kq hSM hmesh2))) (R.le_refl _))

end PFinal



end Cx

end TDLean.Constructive
