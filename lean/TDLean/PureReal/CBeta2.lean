/-
  TDLean.PureReal.CBeta2 -- **H83: the Beta integral `B_N(w) = ∫₀^∞ e^{−wt}(1 − e^{−t})^N dt = N!/(w(w+1)⋯(w+N))`,
  with no axioms at all** (the parts of `TDLean.Constructive.CxBeta` the RH chain uses that need the line integrals;
  the rest is H49).

  * The integrands are locally uniformly continuous with explicit moduli (`C.aT_locuc`, `C.pw_locuc`, `C.bI_locuc`)
    and decay on the right (`C.bI_rdecay`), so **`C.Bt w N`** is a half-line integral (`C.HInt`).
  * `B_{N+1}(w) = B_N(w) − B_N(w+1)` (`C.Bt_rec`, from `e^{−wt}(1 − e^{−t}) = e^{−wt} − e^{−(w+1)t}`) and
    `B_0(w) = 1/w` (`C.Bt_zero`, `C.HInt_eL`); the closed form satisfies the same recurrence (`C.Pc_rec`), hence
    **`C.Bt_closed`**.

  Guards: `TDLean/Audit/PureRealWave123.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CFE4

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

theorem locuc_const (c : C) : LocUC (fun _ => c) (fun _ _ => 0) := fun _ k _ _ _ _ _ =>
  R.le_trans (R.le_of_eqv (n1_zero_eqv (sub_self_zero c))) (R.ofQ_le (Q.invSucc_nonneg k))

def aT_locuc0 := locuc_add (locuc_const (ofR (R.ofQ 1))) (locuc_negf (locuc_rpos (eL_locuc (ofR (R.ofQ 1)))))

/-- The modulus of `1 − e^{−t⁺}`. -/
abbrev aTω (A k : Nat) : Nat :=
  0 + eLip (cxM (ofR (R.ofQ 1))) A * (cxM (-ofR (R.ofQ 1)) * (2 * k + 1 + 1) + 1)

theorem aT_locuc : LocUC aT aTω :=
  locuc_congr (f := fun u => ofR (R.ofQ 1) + -eL (ofR (R.ofQ 1)) (R.rpos u)) (fun t => aT_eqv t) aT_locuc0

/-- The modulus of `(1 − e^{−t⁺})^N`. -/
def pwω : Nat → Nat → Nat → Nat
  | 0 => fun _ _ => 0
  | N + 1 => fun A k => pwω N A (1 * (2 * k + 1 + 1)) + aTω A (1 * (2 * k + 1 + 1))

theorem pw_locuc : ∀ N, LocUC (fun t => pow (aT t) N) (pwω N)
  | 0 => locuc_const _
  | N + 1 => by
    have h := locuc_mul (B1 := 1) (B2 := 1) (pw_locuc N) aT_locuc (fun t => pw_bd N t) (fun t => aT_bd t)
    exact h

def bI_locuc {w : C} (hw : R.Le (R.ofQ 0) w.re) (N : Nat) :=
  locuc_mul (B1 := 2) (B2 := 1) (locuc_rpos (eL_locuc w)) (pw_locuc N) (fun t => eTp_bd hw t) (fun t => pw_bd N t)

theorem bI_rdecay {w : C} {j S : Nat} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hS : R.Le (n1 w) (R.ofQ (qn S))) (N : Nat) : RDecay (bI w N) (2 * (eB S * gKL j)) := fun n t ht => by
  have ht0 : R.Le (R.ofQ 0) t := R.le_trans (R.ofQ_le (Q.ofNat_nonneg n)) ht
  refine R.le_trans (n1_mul_le _ _) (R.le_trans (R.mul_le_mul_left (n1_nonneg _) (pw_bd N t)) ?_)
  refine R.le_trans (R.le_of_eqv (RE.eqv [n1 (eTp w t)] (e1 := .mul (.var 0) (.const (qn 1)))
    (e2 := .var 0) fun v => by
      show Q.Eqv (v 0 * qn 1) (v 0)
      generalize v 0 = x; pring)) ?_
  exact R.le_of_eqv_of_le (n1_respects (eL_respects w (R.rpos_of_nonneg ht0))) (eL_rdecay hd hS n t ht)

/-- **The Beta integral** `B_N(w) = ∫_0^∞ e^{−wt}(1 − e^{−t})^N dt`. -/
def Bt {j S : Nat} (w : C) (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) (hS : R.Le (n1 w) (R.ofQ (qn S)))
    (N : Nat) : C :=
  HInt (bI w N) (bI_locuc (re_nonneg_of hd) N) (bI_rdecay hd hS N)

/-- **`B_{N+1}(w) = B_N(w) − B_N(w+1)`.** -/
theorem Bt_rec {j S S' : Nat} {w : C} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hS : R.Le (n1 w) (R.ofQ (qn S))) (hS1 : R.Le (n1 (w + ofR (R.ofQ 1))) (R.ofQ (qn S'))) (N : Nat) :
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
theorem Bt_zero {j S : Nat} {w : C} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hS : R.Le (n1 w) (R.ofQ (qn S))) : Eqv (Bt w hd hS 0) (invA w (apart_of_re hd)) := by
  unfold Bt
  exact eqv_trans (HInt_congr_nonneg _ _ (eL_locuc w) (eL_rdecay hd hS) fun t ht =>
    eqv_trans (mul_one_eqv _) (eL_respects w (R.rpos_of_nonneg ht))) (HInt_eL hd hS)

theorem fact_mul_eqv (N : Nat) :
    Eqv (ofR (R.ofQ (qn (fact N))) * ofR (R.ofQ (qn (N + 1)))) (ofR (R.ofQ (qn (fact (N + 1))))) := by
  refine eqv_trans (ofR_mul _ _) (ofR_respects (R.eqv_trans (R.ofQ_mulE _ _) (R.ofQ_eqv ?_)))
  show Q.Eqv (qn (fact N) * qn (N + 1)) (qn ((N + 1) * fact N))
  generalize fact N = F; pring

/-- **The closed form satisfies the recurrence.** -/
theorem Pc_rec {j : Nat} {w : C} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) (N : Nat) :
    Eqv (Pc w hd (N + 1)) (Pc w hd N + -Pc (w + ofR (R.ofQ 1)) (re_one hd) N) := by
  refine eqv_symm (eqv_trans (ip_ps_alg _ _ _) ?_)
  refine eqv_trans (mul_respects (eqv_refl _) (add_respects (eqv_symm (IP_step hd N)) (neg_respects (IP_shift hd N))))
    (eqv_trans (mul_respects (eqv_refl _) (ip_id_alg _ _ _)) ?_)
  exact eqv_trans (mul_respects (eqv_refl _) (mul_comm' _ _)) (eqv_trans (eqv_symm (mul_assoc _ _ _))
    (mul_respects (fact_mul_eqv N) (eqv_refl _)))

/-- **`B_N(w) = N!/(w(w+1)⋯(w+N))`.** -/
theorem Bt_closed : ∀ (N : Nat) {j S : Nat} {w : C} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hS : R.Le (n1 w) (R.ofQ (qn S))), Eqv (Bt w hd hS N) (Pc w hd N)
  | 0, _, _, _, hd, hS => eqv_trans (Bt_zero hd hS) (eqv_symm (eqv_trans (mul_respects
      (ofR_respects (R.ofQ_eqv (show Q.Eqv (qn 1) 1 by decide))) (eqv_refl _)) (one_mul_eqv' _)))
  | N + 1, _, S, w, hd, hS => by
    have hS1 : R.Le (n1 (w + ofR (R.ofQ 1))) (R.ofQ (qn (S + 1))) := bd_add hS n1_one_le
    exact eqv_trans (Bt_rec hd hS hS1 N) (eqv_trans (add_respects (Bt_closed N hd hS)
      (neg_respects (Bt_closed N (re_one hd) hS1))) (eqv_symm (Pc_rec hd N)))

end C

end TDLean.PureReal
