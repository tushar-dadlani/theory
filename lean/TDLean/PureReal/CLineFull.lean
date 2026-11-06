/-
  TDLean.PureReal.CLineFull -- **H36: integrals over the line and their invariance under rational translations, with no
  axioms at all** (the parts of `TDLean.Constructive.CxLineFull` the RH chain uses).

  `∫_ℝ f = ∫_0^∞ f + ∫_0^∞ f(−·)` (`C.LInt`). Two-sided decay `n1 (f u) ≤ K (n+1)^{−2}` for `|u| ≥ n` (`C.TDecay`)
  survives translations by `|c| ≤ 1` with `4K` (`C.decay_shift`). A translation by `0 < q < 1` moves `∫_0^q f` from the
  right half to the left half, where it comes back by the reflection `u ↦ q − u` (`C.Bq_refl`): **`C.LInt_shiftQ`**;
  reflection **`C.LInt_neg`**.

  Guards: `TDLean/Audit/PureRealWave74.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CLineShift

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

def addcomm2_algL : CE := (.add (.var 1) (.var 0))
def addcomm2_algR : CE := (.add (.var 0) (.var 1))

theorem addcomm2_alg (A B : C) : Eqv (B + A) (A + B) := by
  have e : Eqv (addcomm2_algL.toC [A, B]) (addcomm2_algR.toC [A, B]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def mvBb_algL : CE := (.var 0)
def mvBb_algR : CE := (.add (.add (.var 0) (.neg (.var 1))) (.var 1))

theorem mvBb_alg (Y B : C) : Eqv Y ((Y + (-B)) + B) := by
  have e : Eqv (mvBb_algL.toC [Y, B]) (mvBb_algR.toC [Y, B]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def cancelB_algL : CE := (.add (.add (.var 0) (.neg (.var 1))) (.add (.var 2) (.var 1)))
def cancelB_algR : CE := (.add (.var 0) (.var 2))

theorem cancelB_alg (A B Cc : C) : Eqv ((A + (-B)) + (Cc + B)) (A + Cc) := by
  have e : Eqv (cancelB_algL.toC [A, B, Cc]) (cancelB_algR.toC [A, B, Cc]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e


/-- **Two-sided decay**: `n1 (f u) ≤ K (n+1)^{−2}` for `|u| ≥ n`. -/
def TDecay (f : R → C) (K : Nat) : Prop :=
  ∀ n u, R.Le (R.ofQ (qn n)) (R.abs u) → R.Le (n1 (f u)) (R.ofQ (qn K) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n)

theorem rdecay_of {f : R → C} {K : Nat} (hD : TDecay f K) : RDecay f K := fun n u hu => hD n u (R.le_trans hu (R.le_abs_self' u))

theorem rdecay_neg {f : R → C} {K : Nat} (hD : TDecay f K) : RDecay (fun u => f (-u)) K :=
  fun n u hu => hD n (-u) (R.le_trans hu (R.le_trans (R.le_abs_self' u) (R.le_of_eqv (R.eqv_symm (R.abs_neg_eqv u)))))

theorem locuc_neg {f : R → C} {ω : Nat → Nat → Nat} (hU : LocUC f ω) : LocUC (fun u => f (-u)) ω := fun A k x y hx hy h =>
  hU A k (-x) (-y) (R.le_of_eqv_of_le (R.abs_neg_eqv x) hx) (R.le_of_eqv_of_le (R.abs_neg_eqv y) hy)
    (R.le_of_eqv_of_le (R.eqv_trans (R.abs_respects (RE.eqv [x, y] (e1 := .add (.neg (.var 0)) (.neg (.neg (.var 1))))
      (e2 := .neg (.add (.var 0) (.neg (.var 1)))) fun v => by
        show Q.Eqv (-v 0 + -(-v 1)) (-(v 0 + -v 1))
        generalize v 0 = a; generalize v 1 = b; pring)) (R.abs_neg_eqv _)) h)

theorem locuc_shift {f : R → C} {ω : Nat → Nat → Nat} (hU : LocUC f ω) {c : R} {Cn : Nat} (hc : R.Le (R.abs c) (R.ofQ (qn Cn))) :
    LocUC (fun u => f (u + c)) (fun A k => ω (A + Cn) k) := fun A k x y hx hy h =>
  hU (A + Cn) k (x + c) (y + c) (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add hx hc) (R.le_of_eqv (qnR_add A Cn))))
    (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add hy hc) (R.le_of_eqv (qnR_add A Cn))))
    (R.le_of_eqv_of_le (R.abs_respects (RE.eqv [x, y, c] (e1 := .add (.add (.var 0) (.var 2)) (.neg (.add (.var 1) (.var 2))))
      (e2 := .add (.var 0) (.neg (.var 1))) fun v => by
        show Q.Eqv (v 0 + v 2 + -(v 1 + v 2)) (v 0 + -v 1)
        generalize v 0 = a; generalize v 1 = b; generalize v 2 = d; pring)) h)

theorem nat_pred_sq (n : Nat) : (n + 2) * (n + 2) ≤ 4 * ((n + 1) * (n + 1)) := by
  have e : 4 * ((n + 1) * (n + 1)) = (n + 2) * (n + 2) + (3 * (n * n) + 4 * n) := by nring
  rw [e]; exact Nat.le_add_right _ _

/-- `(n+1)^{−2} ≤ 4 (n+2)^{−2}`. -/
theorem rpow_pred_le (n : Nat) :
    R.Le (R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) (R.ofQ (qn 4) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) (n + 1)) := by
  have hX : Q.Le 0 (invSucc n * invSucc n * (invSucc (n + 1) * invSucc (n + 1))) :=
    Q.mul_nonneg (Q.mul_nonneg (Q.invSucc_nonneg _) (Q.invSucc_nonneg _)) (Q.mul_nonneg (Q.invSucc_nonneg _) (Q.invSucc_nonneg _))
  have hq : Q.Le (invSucc n * invSucc n) (qn 4 * (invSucc (n + 1) * invSucc (n + 1))) :=
    Q.le_trans (Q.le_of_eqv' (show Q.Eqv (invSucc n * invSucc n)
        (invSucc n * invSucc n * (invSucc (n + 1) * invSucc (n + 1)) * qn ((n + 2) * (n + 2))) by pring))
      (Q.le_trans (Q.mul_le_mul_left' hX (Q.ofZ_le (Z.ofNat_le (nat_pred_sq n))))
        (Q.le_of_eqv' (show Q.Eqv (invSucc n * invSucc n * (invSucc (n + 1) * invSucc (n + 1)) * qn (4 * ((n + 1) * (n + 1))))
          (qn 4 * (invSucc (n + 1) * invSucc (n + 1))) by pring)))
  refine R.le_trans (R.le_of_eqv (R.eqv_symm (inv_sq_rpow n))) (R.le_trans (R.ofQ_le hq)
    (R.le_of_eqv (R.eqv_trans (R.eqv_symm (R.ofQ_mulE _ _)) (R.mul_respects (R.eqv_refl _) (inv_sq_rpow (n + 1))))))

/-- **Decay survives translations** by `|c| ≤ 1`. -/
theorem decay_shift {f : R → C} {K : Nat} (hD : TDecay f K) {c : R} (hc : R.Le (R.abs c) (R.ofQ (qn 1))) :
    TDecay (fun u => f (u + c)) (4 * K) := by
  intro n u hn
  have hK : R.Le (R.ofQ (qn K)) (R.ofQ (qn (4 * K))) := R.ofQ_le (Q.ofZ_le (Z.ofNat_le (Nat.le_mul_of_pos_left K (by decide))))
  have hr0 := R.rpow_nonneg (R.ofQ 1 + R.ofQ (invSucc 0)) n
  cases n with
  | zero => exact R.le_trans (hD 0 _ (R.le_trans (R.ofQ_le (Q.ofNat_nonneg 0)) (R.abs_nonneg _))) (R.mul_le_mul_right_r hK hr0)
  | succ m =>
    have h1 : R.Le (R.abs u) (R.abs (u + c) + R.ofQ (qn 1)) :=
      R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [u, c] (e1 := .var 0) (e2 := .add (.add (.var 0) (.var 1)) (.neg (.var 1))) fun v => by
        show Q.Eqv (v 0) (v 0 + v 1 + -v 1)
        generalize v 0 = a; generalize v 1 = b; pring)))
        (R.le_trans (R.abs_add_le _ _) (R.add_le_add (R.le_refl _) (R.le_of_eqv_of_le (R.abs_neg_eqv c) hc)))
    have hm : R.Le (R.ofQ (qn m)) (R.abs (u + c)) := by
      have h2 := R.le_trans hn h1
      refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (qn m)) (e2 := .add (.const (qn (m + 1))) (.neg (.const (qn 1))))
        fun _ => show Q.Eqv (qn m) (qn (m + 1) + -qn 1) by pring)) (R.le_trans (R.add_le_add h2 (R.le_refl _)) (R.le_of_eqv
          (RE.eqv [R.abs (u + c)] (e1 := .add (.add (.var 0) (.const (qn 1))) (.neg (.const (qn 1)))) (e2 := .var 0) fun v => by
            show Q.Eqv (v 0 + qn 1 + -qn 1) (v 0)
            generalize v 0 = a; pring)))
    refine R.le_trans (hD m _ hm) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (rpow_pred_le m)) (R.le_of_eqv ?_))
    exact RE.eqv [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) (m + 1)] (e1 := .mul (.const (qn K)) (.mul (.const (qn 4)) (.var 0)))
      (e2 := .mul (.const (qn (4 * K))) (.var 0)) fun v => by
        show Q.Eqv (qn K * (qn 4 * v 0)) (qn (4 * K) * v 0)
        generalize v 0 = x; pring

theorem decay_neg {f : R → C} {K : Nat} (hD : TDecay f K) : TDecay (fun u => f (-u)) K :=
  fun n u hu => hD n (-u) (R.le_trans hu (R.le_of_eqv (R.eqv_symm (R.abs_neg_eqv u))))

/-! ### The line -/

/-- **`∫_ℝ f = ∫_0^∞ f + ∫_0^∞ f(−·)`.** -/
def LInt (f : R → C) {ω : Nat → Nat → Nat} (hU : LocUC f ω) {K : Nat} (hD : TDecay f K) : C :=
  HInt f hU (rdecay_of hD) + HInt (fun u => f (-u)) (locuc_neg hU) (rdecay_neg hD)

theorem LInt_congr {f g : R → C} {ω ω' : Nat → Nat → Nat} {K K' : Nat} (hU : LocUC f ω) (hD : TDecay f K) (hU' : LocUC g ω')
    (hD' : TDecay g K') (h : ∀ u, Eqv (f u) (g u)) : Eqv (LInt f hU hD) (LInt g hU' hD') :=
  add_respects (HInt_congr _ _ _ _ h) (HInt_congr _ _ _ _ fun u => h (-u))

theorem R.neg_neg_eqv (u : R) : R.Eqv (- -u) u :=
  RE.eqv [u] (e1 := .neg (.neg (.var 0))) (e2 := .var 0) fun v => by
    show Q.Eqv (-(-v 0)) (v 0)
    generalize v 0 = a; pring

/-- **Reflection**: `∫_ℝ f(−u) du = ∫_ℝ f`. -/
theorem LInt_neg {f : R → C} {ω ω' : Nat → Nat → Nat} {K K' : Nat} (hU : LocUC f ω) (hD : TDecay f K)
    (hU' : LocUC (fun u => f (-u)) ω') (hD' : TDecay (fun u => f (-u)) K') : Eqv (LInt (fun u => f (-u)) hU' hD') (LInt f hU hD) := by
  have nn : ∀ u, Eqv (f (- -u)) (f u) := fun u => locuc_respects hU (R.neg_neg_eqv u)
  have a1 : Eqv (HInt (fun u => f (-u)) hU' (rdecay_of hD')) (HInt (fun u => f (-u)) (locuc_neg hU) (rdecay_neg hD)) :=
    HInt_congr hU' (rdecay_of hD') (locuc_neg hU) (rdecay_neg hD) fun _ => eqv_refl _
  have t1 := locuc_neg hU'
  have t2 := rdecay_neg hD'
  have t3 := HInt_congr t1 t2 hU (rdecay_of hD)
  have a2 := t3 (fun u => by exact nn u)
  unfold LInt
  generalize HInt f hU (rdecay_of hD) = A at a2 ⊢
  generalize HInt (fun u => f (-u)) (locuc_neg hU) (rdecay_neg hD) = B at a1 ⊢
  exact eqv_trans (add_respects a1 (by exact a2)) (addcomm2_alg _ _)

theorem mvB_alg (X Y B : C) (h : Eqv X (Y + -B)) : Eqv Y (X + B) :=
  eqv_trans (mvBb_alg _ _) (add_respects (eqv_symm h) (eqv_refl _))

section
variable {f : R → C} {ω : Nat → Nat → Nat} (hU : LocUC f ω) {q : Q} (h0 : Q.Lt 0 q) (h1 : Q.Lt q 1)

include hU in
/-- The reflected window `x ↦ f(0 + clamp(q − x))`. -/
theorem pc_ucR : UCI (fun x => f (R.ofQ (qn 0) + R.clampQ 0 1 (R.ofQ q + -x))) 1 (ω (0 + 1)) :=
  fun k x y _ _ h => hU (0 + 1) k _ _ (argR_abs 0 _) (argR_abs 0 _) (R.le_trans (R.le_of_eqv
    (R.abs_respects (RE.eqv [R.ofQ (qn 0), R.clampQ 0 1 (R.ofQ q + -x), R.clampQ 0 1 (R.ofQ q + -y)]
      (e1 := .add (.add (.var 0) (.var 1)) (.neg (.add (.var 0) (.var 2)))) (e2 := .add (.var 1) (.neg (.var 2))) fun v => by
        show Q.Eqv (v 0 + v 1 + -(v 0 + v 2)) (v 1 + -v 2)
        generalize v 0 = a; generalize v 1 = b; generalize v 2 = d; pring)))
    (R.le_trans (R.clampQ_lip _ _ _ _) (R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects
      (RE.eqv [R.ofQ q, x, y] (e1 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.add (.var 0) (.neg (.var 2)))))
        (e2 := .neg (.add (.var 1) (.neg (.var 2)))) fun v => by
          show Q.Eqv (v 0 + -v 1 + -(v 0 + -v 2)) (-(v 1 + -v 2))
          generalize v 0 = a; generalize v 1 = b; generalize v 2 = d; pring)) (R.abs_neg_eqv _))) h)))

include h0 h1 in
/-- **The reflected piece**: `∫_0^q f(q − u) du = ∫_0^q f`. -/
theorem Bq_refl {ω' : Nat → Nat → Nat} (hU' : LocUC (fun u => f (-u + R.ofQ q)) ω') : Eqv (Bq hU' h0 h1 0) (Bq hU h0 h1 0) := by
  have hq := q_abs_q h0 h1
  have hq0 : Q.Le 0 q := Q.le_of_lt h0
  have hq1 : Q.Le q 1 := Q.le_of_lt h1
  have eqq : Q.Eqv (q - q) 0 := by generalize q = x; pring
  have eq0 : Q.Eqv (q - 0) q := by generalize q = x; pring
  have ha' : Q.Le (Q.abs (q - q)) (qn 1) := Q.le_of_eqv_of_le (Q.abs_respects (Q.eqv_symm' eqq)) q_abs0
  have hb' : Q.Le (Q.abs (q - 0)) (qn 1) := Q.le_of_eqv_of_le (Q.abs_respects (Q.eqv_symm' eq0)) hq
  have r := intI_refl q (pc_uc hU (argR_abs 0)) (pc_ucR hU) (P_respects hU 0) hq0 q_abs0 hq ha' hb'
  have en := intI_endpoints (pc_uc hU (argR_abs 0)) (pc_uc hU (argR_abs 0)) (P_respects hU 0) eqq eq0 ha' hb' q_abs0 hq
  refine eqv_trans ?_ (eqv_trans r en)
  exact intI_congr_on (pc_uc hU' (argR_abs 0)) (pc_ucR hU) q_abs0 hq q_abs0 hq hq0 fun x hx0 hx1 =>
    locuc_respects hU (R.eqv_trans (R.add_respects (R.neg_respects (R.add_respects (R.eqv_refl _)
      (clamp_self hx0 (Q.le_trans hx1 hq1)))) (R.eqv_refl _)) (R.eqv_trans
        (RE.eqv [R.ofQ x, R.ofQ q] (e1 := .add (.neg (.add (.const (qn 0)) (.var 0))) (.var 1))
          (e2 := .add (.const (qn 0)) (.add (.var 1) (.neg (.var 0)))) fun v => by
            show Q.Eqv (-(qn 0 + v 0) + v 1) (qn 0 + (v 1 + -v 0))
            generalize v 0 = a; generalize v 1 = b; pring)
        (R.add_respects (R.eqv_refl _) (R.eqv_trans (RE.eqv [] (e1 := .add (.const q) (.neg (.const x))) (e2 := .const (q + -x))
          fun _ => Q.eqv_refl' _) (R.eqv_trans (R.eqv_symm (clamp_self (Q.sub_nonneg' hx1)
            (Q.le_trans (Q.add_le_add hq1 (Q.neg_le_neg' hx0)) (by decide : Q.Le (1 + -0) 1))))
            (R.clampQ_respects 0 1 (RE.eqv [] (e1 := .const (q + -x)) (e2 := .add (.const q) (.neg (.const x))) fun _ => Q.eqv_refl' _)))))))

include h0 h1 in
/-- **Rational translations**: `∫_ℝ f(u + q) du = ∫_ℝ f` for `0 < q < 1`. -/
theorem LInt_shiftQ {K K' : Nat} (hD : TDecay f K) {ω' : Nat → Nat → Nat} (hU' : LocUC (fun u => f (u + R.ofQ q)) ω')
    (hD' : TDecay (fun u => f (u + R.ofQ q)) K') : Eqv (LInt (fun u => f (u + R.ofQ q)) hU' hD') (LInt f hU hD) := by
  have hq := q_abs_q h0 h1
  have hqR : R.Le (R.abs (R.ofQ q)) (R.ofQ (qn 1)) := R.abs_ofQ_le hq
  have eR := HInt_shiftQ hU h0 h1 (rdecay_of hD) hU' (rdecay_of hD')
  have hUg : LocUC (fun u => f (-u + R.ofQ q)) ω' := fun A k x y hx hy h => locuc_neg hU' A k x y hx hy h
  have hDg : RDecay (fun u => f (-u + R.ofQ q)) K' := fun n u hu => rdecay_neg hD' n u hu
  have nq : ∀ u, R.Eqv (-(u + R.ofQ q) + R.ofQ q) (-u) := fun u =>
    RE.eqv [u, R.ofQ q] (e1 := .add (.neg (.add (.var 0) (.var 1))) (.var 1)) (e2 := .neg (.var 0)) fun v => by
      show Q.Eqv (-(v 0 + v 1) + v 1) (-v 0)
      generalize v 0 = a; generalize v 1 = b; pring
  have hUgq := locuc_shift hUg hqR
  have hDgq : RDecay (fun u => f (-(u + R.ofQ q) + R.ofQ q)) K := fun n u hu =>
    R.le_of_eqv_of_le (n1_respects (locuc_respects hU (nq u))) (rdecay_neg hD n u hu)
  have eL := HInt_shiftQ hUg h0 h1 hDg hUgq hDgq
  have cL : Eqv (HInt (fun u => f (-(u + R.ofQ q) + R.ofQ q)) hUgq hDgq) (HInt (fun u => f (-u)) (locuc_neg hU) (rdecay_neg hD)) :=
    HInt_congr _ _ _ _ fun u => by exact locuc_respects hU (nq u)
  have eG := mvB_alg _ _ _ (eqv_trans (eqv_symm cL) eL)
  have eB := Bq_refl hU h0 h1 hUg
  unfold LInt
  exact eqv_trans (add_respects eR (eqv_trans (by exact eG) (add_respects (eqv_refl _) eB))) (cancelB_alg _ _ _)

end

end C

end TDLean.PureReal
