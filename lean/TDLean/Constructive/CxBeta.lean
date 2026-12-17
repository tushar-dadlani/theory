/-
  TDLean.Constructive.CxBeta -- **the Beta integrals** `B_N(w) = ∫_0^∞ e^{−wt}(1 − e^{−t})^N dt
  = N!/(w(w+1)⋯(w+N))` on `Re w > 0`: from `(1 − e^{−t})^{N+1} = (1 − e^{−t})^N −
  e^{−t}(1 − e^{−t})^N` the integrals satisfy `B_{N+1}(w) = B_N(w) − B_N(w+1)`, `B_0(w) = 1/w`,
  and so does the closed form.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLogHolo
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem locuc_const (c : Cx) : LocUC (fun _ => c) (fun _ _ => 0) := fun _ k _ _ _ _ _ =>
  R.le_trans (R.le_of_eqv (norm_zero_eqv (sub_self_zero c))) (R.ofQ_le (invSucc_nonneg k))

/-- `1 − e^{−t⁺}`. -/
abbrev aT (t : R) : Cx := ofR (R.ofQ 1 + -R.exp (-R.rpos t))

theorem aT_bd (t : R) : R.Le (norm (aT t)) (R.ofQ (mq 1)) := by
  have e0 := R.exp_nonneg (-R.rpos t)
  have e1 : R.Le (R.exp (-R.rpos t)) (R.ofQ 1) := R.le_of_le_of_eqv (R.exp_mono (R.le_trans
    (R.neg_le_neg (R.rpos_nonneg t)) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0)
      fun v => by qr2)))) R.exp_zero
  refine R.le_of_eqv_of_le (norm_ofR _) (R.abs_le_of_both ?_ ?_)
  · exact R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg e0)) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const 1) (.neg (.const 0))) (e2 := .const (mq 1)) fun v => by qr2))
  · exact R.le_trans (R.le_of_eqv (RE.eqv [R.exp (-R.rpos t)] (e1 := .neg (.add (.const 1) (.neg (.var 0))))
      (e2 := .add (.var 0) (.neg (.const 1))) fun v => by qringc)) (R.le_trans (R.add_le_add e1 (R.le_refl _))
        (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.neg (.const 1))) (e2 := .const 0)
          fun v => by qr2)) (R.ofQ_le (ofInt_nonneg 1))))

theorem eL1 (u : R) : Eqv (eL (ofR (R.ofQ 1)) u) (ofR (R.exp (-u))) :=
  eqv_trans (exp_respects (z' := ofR (-u))
    ⟨RE.eqv [u] (e1 := .neg (.add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.const 0)))))
        (e2 := .neg (.var 0)) fun v => by qringc,
     RE.eqv [u] (e1 := .neg (.add (.mul (.const 1) (.const 0)) (.mul (.const 0) (.var 0))))
        (e2 := .const 0) fun v => by qringc⟩) (exp_ofR _)

theorem aT_eqv (t : R) : Eqv (ofR (R.ofQ 1) + -eL (ofR (R.ofQ 1)) (R.rpos t)) (aT t) :=
  eqv_trans (add_respects (eqv_refl _) (neg_respects (eL1 _)))
    ⟨R.eqv_refl _, RE.eqv [] (e1 := .add (.const 0) (.neg (.const 0))) (e2 := .const 0) fun v => by qr2⟩

def aT_locuc0 := locuc_add (locuc_const (ofR (R.ofQ 1))) (locuc_negf (locuc_rpos (eL_locuc (ofR (R.ofQ 1)))))

abbrev aTω (A k : Nat) : Nat := 0 + eLip (cxM (ofR (R.ofQ 1))) A * (cxM (-ofR (R.ofQ 1)) * (2 * k + 1 + 1) + 1)

theorem aT_locuc : LocUC aT aTω := locuc_congr (f := fun u => ofR (R.ofQ 1) + -eL (ofR (R.ofQ 1)) (R.rpos u))
  (fun t => aT_eqv t) aT_locuc0

/-- The modulus of `(1 − e^{−t⁺})^N`. -/
def pwω : Nat → Nat → Nat → Nat
  | 0 => fun _ _ => 0
  | N + 1 => fun A k => pwω N A (1 * (2 * k + 1 + 1)) + aTω A (1 * (2 * k + 1 + 1))

theorem pw_bd (N : Nat) (t : R) : R.Le (norm (pow (aT t) N)) (R.ofQ (mq 1)) :=
  norm_pow_le_one (R.le_trans (aT_bd t) (R.le_of_eqv (RE.eqv [] (e1 := .const (mq 1)) (e2 := .const 1)
    fun v => by qr2))) N

theorem pw_locuc : ∀ N, LocUC (fun t => pow (aT t) N) (pwω N)
  | 0 => locuc_const _
  | N + 1 => by
    have h := locuc_mul (B1 := 1) (B2 := 1) (pw_locuc N) aT_locuc (fun t => pw_bd N t) (fun t => aT_bd t)
    exact h

/-- `e^{−wt⁺}`. -/
abbrev eTp (w : Cx) (t : R) : Cx := eL w (R.rpos t)

theorem eTp_bd {w : Cx} (hw : R.Le (R.ofQ 0) w.re) (t : R) : R.Le (norm (eTp w t)) (R.ofQ (mq 2)) := by
  have hre : R.Le ((-(w * ofR (R.rpos t))).re) (R.ofQ 0) := by
    show R.Le (-(w.re * R.rpos t + -(w.im * R.ofQ 0))) _
    exact R.le_trans (R.le_of_eqv (RE.eqv [w.re, w.im, R.rpos t] (e1 := .neg (.add (.mul (.var 0) (.var 2))
      (.neg (.mul (.var 1) (.const 0))))) (e2 := .neg (.mul (.var 0) (.var 2))) fun v => by qringc))
      (R.le_trans (R.neg_le_neg (R.mul_nonneg hw (R.rpos_nonneg t))) (R.le_of_eqv (RE.eqv []
        (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by qr2)))
  exact R.le_trans (norm_exp_le2 _) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2))
    (R.le_of_le_of_eqv (R.exp_mono hre) R.exp_zero))
    (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq 2)) (.const 1)) (e2 := .const (mq 2)) fun v => by qr2)))

/-- **The Beta integrand** `e^{−wt⁺}(1 − e^{−t⁺})^N`. -/
abbrev bI (w : Cx) (N : Nat) (t : R) : Cx := eTp w t * pow (aT t) N

def bI_locuc {w : Cx} (hw : R.Le (R.ofQ 0) w.re) (N : Nat) :=
  locuc_mul (B1 := 2) (B2 := 1) (locuc_rpos (eL_locuc w)) (pw_locuc N) (fun t => eTp_bd hw t) (fun t => pw_bd N t)

theorem bI_rdecay {w : Cx} {j S : Nat} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hS : R.Le (norm w) (R.ofQ (mq S))) (N : Nat) : RDecay (bI w N) (2 * (eB S * gKL j)) := fun n t ht => by
  have ht0 : R.Le (R.ofQ 0) t := R.le_trans (R.ofQ_le (ofInt_nonneg n)) ht
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_left' (norm_nonneg _) (pw_bd N t)) ?_)
  refine R.le_trans (R.le_of_eqv (RE.eqv [norm (eTp w t)] (e1 := .mul (.var 0) (.const (mq 1)))
    (e2 := .var 0) fun v => by qringc)) ?_
  exact R.le_of_eqv_of_le (norm_respects (eL_respects w (R.rpos_of_nonneg ht0))) (eL_rdecay hd hS n t ht)

theorem bt_rec_alg (T P E : Cx) : Eqv (T * (P * (ofR (R.ofQ 1) + -E))) (T * P + -((T * E) * P)) :=
  ⟨RE.eqv [T.re, T.im, P.re, P.im, E.re, E.im]
      (e1 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.add (.const 1) (.neg (.var 4)))) (.neg (.mul (.var 3) (.add (.const 0) (.neg (.var 5))))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.add (.const 0) (.neg (.var 5)))) (.mul (.var 3) (.add (.const 1) (.neg (.var 4)))))))))
      (e2 := (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.neg (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 2)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 3))))))) fun v => by qringc,
    RE.eqv [T.re, T.im, P.re, P.im, E.re, E.im]
      (e1 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.add (.const 0) (.neg (.var 5)))) (.mul (.var 3) (.add (.const 1) (.neg (.var 4)))))) (.mul (.var 1) (.add (.mul (.var 2) (.add (.const 1) (.neg (.var 4)))) (.neg (.mul (.var 3) (.add (.const 0) (.neg (.var 5)))))))))
      (e2 := (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.neg (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 3)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 2)))))) fun v => by qringc⟩
theorem bt_ex_alg (w : Cx) (u : R) : Eqv (-(w * ofR u) + -(ofR (R.ofQ 1) * ofR u)) (-((w + ofR (R.ofQ 1)) * ofR u)) :=
  ⟨RE.eqv [w.re, w.im, u]
      (e1 := (.add (.neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0))))) (.neg (.add (.mul (.const 1) (.var 2)) (.neg (.mul (.const 0) (.const 0)))))))
      (e2 := (.neg (.add (.mul (.add (.var 0) (.const 1)) (.var 2)) (.neg (.mul (.add (.var 1) (.const 0)) (.const 0)))))) fun v => by qringc,
    RE.eqv [w.re, w.im, u]
      (e1 := (.add (.neg (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.var 2)))) (.neg (.add (.mul (.const 1) (.const 0)) (.mul (.const 0) (.var 2))))))
      (e2 := (.neg (.add (.mul (.add (.var 0) (.const 1)) (.const 0)) (.mul (.add (.var 1) (.const 0)) (.var 2))))) fun v => by qringc⟩

theorem re_nonneg_of {w : Cx} {j : Nat} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) : R.Le (R.ofQ 0) w.re :=
  R.le_trans (R.ofQ_le (invSucc_nonneg _)) hd

theorem re_shift {w : Cx} {j : Nat} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) (c : Nat) :
    R.Le (R.ofQ (invSucc (2 * j + 1))) (w + ofR (R.ofQ (mq c))).re :=
  R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc (2 * j + 1)))
    (e2 := .add (.const (invSucc (2 * j + 1))) (.const 0)) fun v => by qr2)) (R.add_le_add hd
      (R.ofQ_le (ofInt_nonneg c)))) (R.le_refl _)

/-- **The Beta integral** `B_N(w) = ∫_0^∞ e^{−wt}(1 − e^{−t})^N dt`. -/
def Bt {j S : Nat} (w : Cx) (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) (hS : R.Le (norm w) (R.ofQ (mq S)))
    (N : Nat) : Cx :=
  HInt (bI w N) (bI_locuc (re_nonneg_of hd) N) (bI_rdecay hd hS N)

theorem eTp_mul (w : Cx) (t : R) : Eqv (eTp w t * eL (ofR (R.ofQ 1)) (R.rpos t)) (eTp (w + ofR (R.ofQ 1)) t) :=
  eqv_trans (eqv_symm (exp_add _ _)) (exp_respects (bt_ex_alg w _))

theorem bI_rec_pt (w : Cx) (N : Nat) (t : R) :
    Eqv (bI w (N + 1) t) (bI w N t + -bI (w + ofR (R.ofQ 1)) N t) := by
  show Eqv (eTp w t * (pow (aT t) N * aT t)) _
  refine eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (eqv_symm (aT_eqv t))))
    (eqv_trans (bt_rec_alg _ _ _) (add_respects (eqv_refl _) (neg_respects (mul_respects (eTp_mul w t)
      (eqv_refl _)))))

theorem re_one {w : Cx} {j : Nat} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) :
    R.Le (R.ofQ (invSucc (2 * j + 1))) (w + ofR (R.ofQ 1)).re := re_shift hd 1

/-- **`B_{N+1}(w) = B_N(w) − B_N(w+1)`.** -/
theorem Bt_rec {j S S' : Nat} {w : Cx} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hS : R.Le (norm w) (R.ofQ (mq S))) (hS1 : R.Le (norm (w + ofR (R.ofQ 1))) (R.ofQ (mq S'))) (N : Nat) :
    Eqv (Bt w hd hS (N + 1)) (Bt w hd hS N + -Bt (w + ofR (R.ofQ 1)) (re_one hd) hS1 N) := by
  unfold Bt
  have U1 := bI_locuc (re_nonneg_of hd) N
  have U2 := bI_locuc (re_nonneg_of (re_one hd)) N
  have D1 := bI_rdecay hd hS N
  have D2 := bI_rdecay (re_one hd) hS1 N
  have Un := locuc_negf U2
  have Dn := rdecay_negf D2
  have Us := locuc_add U1 Un
  have Ds := rdecay_add D1 Dn
  exact eqv_trans (HInt_congr _ _ Us Ds fun t => bI_rec_pt w N t) (eqv_trans (HInt_add U1 D1 Un Dn Us Ds)
    (add_respects (eqv_refl _) (HInt_neg U2 D2 Un Dn)))

/-- **`B_0(w) = 1/w`.** -/
theorem Bt_zero {j S : Nat} {w : Cx} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hS : R.Le (norm w) (R.ofQ (mq S))) : Eqv (Bt w hd hS 0) (inv w (apart_of_re hd)) := by
  unfold Bt
  exact eqv_trans (HInt_congr_nonneg _ _ (eL_locuc w) (eL_rdecay hd hS) fun t ht =>
    eqv_trans (mul_one_eqv _) (eL_respects w (R.rpos_of_nonneg ht))) (HInt_eL hd hS)

/-- `∏_{k ≤ N} 1/(w+k)`. -/
def IP {j : Nat} (w : Cx) (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) : Nat → Cx
  | 0 => inv w (apart_of_re hd)
  | N + 1 => IP w hd N * inv (w + ofR (R.ofQ (mq (N + 1)))) (apart_of_re (re_shift hd (N + 1)))

/-- **The closed form** `N!/(w(w+1)⋯(w+N))`. -/
abbrev Pc {j : Nat} (w : Cx) (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) (N : Nat) : Cx :=
  ofR (R.ofQ (mq (fact N))) * IP w hd N

theorem ip_ps_alg (F A B : Cx) : Eqv (F * A + -(F * B)) (F * (A + -B)) :=
  ⟨RE.eqv [F.re, F.im, A.re, A.im, B.re, B.im]
      (e1 := (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.neg (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))))))
      (e2 := (.add (.mul (.var 0) (.add (.var 2) (.neg (.var 4)))) (.neg (.mul (.var 1) (.add (.var 3) (.neg (.var 5))))))) fun v => by qringc,
    RE.eqv [F.re, F.im, A.re, A.im, B.re, B.im]
      (e1 := (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.neg (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))))))
      (e2 := (.add (.mul (.var 0) (.add (.var 3) (.neg (.var 5)))) (.mul (.var 1) (.add (.var 2) (.neg (.var 4)))))) fun v => by qringc⟩
theorem ip_id_alg (I w : Cx) (n : R) : Eqv (I * (w + ofR n) + -(w * I)) (I * ofR n) :=
  ⟨RE.eqv [I.re, I.im, w.re, w.im, n]
      (e1 := (.add (.add (.mul (.var 0) (.add (.var 2) (.var 4))) (.neg (.mul (.var 1) (.add (.var 3) (.const 0))))) (.neg (.add (.mul (.var 2) (.var 0)) (.neg (.mul (.var 3) (.var 1)))))))
      (e2 := (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.const 0))))) fun v => by qringc,
    RE.eqv [I.re, I.im, w.re, w.im, n]
      (e1 := (.add (.add (.mul (.var 0) (.add (.var 3) (.const 0))) (.mul (.var 1) (.add (.var 2) (.var 4)))) (.neg (.add (.mul (.var 2) (.var 1)) (.mul (.var 3) (.var 0))))))
      (e2 := (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.var 4)))) fun v => by qringc⟩

theorem IP_step {j : Nat} {w : Cx} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) (N : Nat) :
    Eqv (IP w hd (N + 1) * (w + ofR (R.ofQ (mq (N + 1))))) (IP w hd N) :=
  eqv_trans (mul_assoc _ _ _) (eqv_trans (mul_respects (eqv_refl _) (eqv_trans (mul_comm' _ _) (mul_inv _ _)))
    (mul_one_eqv _))

theorem shift1_eqv (w : Cx) (N : Nat) :
    Eqv ((w + ofR (R.ofQ 1)) + ofR (R.ofQ (mq (N + 1)))) (w + ofR (R.ofQ (mq (N + 1 + 1)))) :=
  ⟨RE.eqv [w.re] (e1 := .add (.add (.var 0) (.const 1)) (.const (mq (N + 1))))
      (e2 := .add (.var 0) (.const (mq (N + 1 + 1)))) fun v => by
        simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv mq ofInt
        simp only [add_num, add_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring,
   RE.eqv [w.im] (e1 := .add (.add (.var 0) (.const 0)) (.const 0)) (e2 := .add (.var 0) (.const 0))
      fun v => by qr2⟩

theorem one_eqv_mq1 (w : Cx) : Eqv (w + ofR (R.ofQ 1)) (w + ofR (R.ofQ (mq (0 + 1)))) :=
  add_respects (eqv_refl _) (ofR_respects' (R.ofQ_eqv (by unfold Q.Eqv mq ofInt; decide)))

/-- `I_N(w+1) = w I_{N+1}(w)`. -/
theorem IP_shift {j : Nat} {w : Cx} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) :
    ∀ N, Eqv (IP (w + ofR (R.ofQ 1)) (re_one hd) N) (w * IP w hd (N + 1))
  | 0 => by
    show Eqv (inv (w + ofR (R.ofQ 1)) _) (w * (inv w _ * inv (w + ofR (R.ofQ (mq (0 + 1)))) _))
    exact eqv_trans (inv_resp (one_eqv_mq1 w) _ (apart_of_re (re_shift hd (0 + 1)))) (eqv_symm (eqv_trans
      (eqv_symm (mul_assoc _ _ _)) (eqv_trans (mul_respects (mul_inv _ _) (eqv_refl _)) (one_mul_eqv' _))))
  | N + 1 => by
    show Eqv (IP (w + ofR (R.ofQ 1)) (re_one hd) N * inv _ _) (w * (IP w hd (N + 1) * inv _ _))
    exact eqv_trans (mul_respects (IP_shift hd N) (inv_resp (shift1_eqv w N) _ _)) (mul_assoc _ _ _)

/-- **The closed form satisfies the recurrence.** -/
theorem Pc_rec {j : Nat} {w : Cx} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) (N : Nat) :
    Eqv (Pc w hd (N + 1)) (Pc w hd N + -Pc (w + ofR (R.ofQ 1)) (re_one hd) N) := by
  refine eqv_symm (eqv_trans (ip_ps_alg _ _ _) ?_)
  refine eqv_trans (mul_respects (eqv_refl _) (add_respects (eqv_symm (IP_step hd N)) (neg_respects (IP_shift hd N))))
    (eqv_trans (mul_respects (eqv_refl _) (ip_id_alg _ _ _)) ?_)
  have e2 : Eqv (ofR (R.ofQ (mq (fact N))) * ofR (R.ofQ (mq (N + 1)))) (ofR (R.ofQ (mq (fact (N + 1))))) :=
    eqv_trans (fe4_rr_alg _ _) (ofR_respects' (RE.eqv [] (e1 := .mul (.const (mq (fact N))) (.const (mq (N + 1))))
      (e2 := .const (mq (fact (N + 1)))) fun v => by
        simp only [RE.ev]; rw [show fact (N + 1) = (N + 1) * fact N from rfl]; generalize fact N = F
        unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; first | iring | (push_cast; iring)))
  exact eqv_trans (mul_respects (eqv_refl _) (mul_comm' _ _)) (eqv_trans (eqv_symm (mul_assoc _ _ _))
    (mul_respects e2 (eqv_refl _)))

/-- **`B_N(w) = N!/(w(w+1)⋯(w+N))`.** -/
theorem Bt_closed : ∀ (N : Nat) {j S : Nat} {w : Cx} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hS : R.Le (norm w) (R.ofQ (mq S))), Eqv (Bt w hd hS N) (Pc w hd N)
  | 0, j, S, w, hd, hS => eqv_trans (Bt_zero hd hS) (eqv_symm (eqv_trans (mul_respects
      (ofR_respects' (R.ofQ_eqv (by unfold Q.Eqv mq ofInt fact; decide))) (eqv_refl _)) (one_mul_eqv' _)))
  | N + 1, j, S, w, hd, hS => by
    have hS1 : R.Le (norm (w + ofR (R.ofQ 1))) (R.ofQ (mq (S + 1))) := bd_add hS norm_one_le
    exact eqv_trans (Bt_rec hd hS hS1 N) (eqv_trans (add_respects (Bt_closed N hd hS)
      (neg_respects (Bt_closed N (re_one hd) hS1))) (eqv_symm (Pc_rec hd N)))

end Cx

end TDLean.Constructive
