/-
  TDLean.PureReal.CTaylorS -- **H21: integrating the geometric expansion, with no axioms at all** (the parts of
  `TDLean.Constructive.CxTaylor` the RH chain uses; `PureReal/CTaylor.lean` is the Taylor bound of `exp`).

  * Finite sums of uniformly continuous functions and their integrals (`C.uc_esum`, `C.int01_esum`); `t ↦ e(κt)` is
    Lipschitz (`C.lip_eeS`).
  * For `F` uniformly continuous and bounded on the circle and `n1 (z − z₀) ≤ r/4`:
    `n1 (∮ F(w)/(w − z) dw − 2πi Σ_{n<N} aₙ (z − z₀)ⁿ) ≤ C 2^{−N}` with **`aₙ = (m+1)ⁿ ∫₀¹ F(γ(t)) e(−nt) dt`**
    (`C.tcoef`, `C.expand_bound`).

  Guards: `TDLean/Audit/PureRealWave59.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CGeom

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

def fsd_algL : CE := (.mul (.mul (.var 0) (.add (.var 1) (.var 2))) (.var 3))
def fsd_algR : CE := (.add (.mul (.mul (.var 0) (.var 1)) (.var 3)) (.mul (.mul (.var 0) (.var 2)) (.var 3)))

theorem fsd_alg (F S X D : C) : Eqv ((F * (S + X)) * D) (((F * S) * D) + ((F * X) * D)) := by
  have e : Eqv (fsd_algL.toC [F, S, X, D]) (fsd_algR.toC [F, S, X, D]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def ucqt_algL : CE := (.mul (.var 0) (.mul (.var 1) (.mul (.var 2) (.var 3))))
def ucqt_algR : CE := (.mul (.var 1) (.mul (.var 0) (.mul (.var 2) (.var 3))))

theorem ucqt_alg (U c q T : C) : Eqv (U * (c * (q * T))) (c * (U * (q * T))) := by
  have e : Eqv (ucqt_algL.toC [U, c, q, T]) (ucqt_algR.toC [U, c, q, T]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def fcqe_algL : CE := (.mul (.var 0) (.mul (.var 1) (.mul (.var 2) (.var 3))))
def fcqe_algR : CE := (.mul (.var 1) (.mul (.var 2) (.mul (.var 0) (.var 3))))

theorem fcqe_alg (F c q E : C) : Eqv (F * (c * (q * E))) (c * (q * (F * E))) := by
  have e : Eqv (fcqe_algL.toC [F, c, q, E]) (fcqe_algR.toC [F, c, q, E]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def aba_algL : CE := (.add (.add (.var 0) (.var 1)) (.neg (.var 0)))
def aba_algR : CE := (.var 1)

theorem aba_alg (A B : C) : Eqv ((A + B) + -A) B := by
  have e : Eqv (aba_algL.toC [A, B]) (aba_algR.toC [A, B]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def fxd_algL : CE := (.mul (.mul (.var 0) (.var 1)) (.var 2))
def fxd_algR : CE := (.mul (.var 0) (.mul (.var 1) (.var 2)))

theorem fxd_alg (F X D : C) : Eqv ((F * X) * D) (F * (X * D)) := by
  have e : Eqv (fxd_algL.toC [F, X, D]) (fxd_algR.toC [F, X, D]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e


theorem esum_congrT {f g : Nat → C} {n : Nat} (h : ∀ t, t < n → Eqv (f t) (g t)) : ∀ b, b ≤ n → Eqv (esum f b) (esum g b)
  | 0, _ => eqv_refl _
  | b + 1, hb => add_respects (esum_congrT h b (Nat.le_of_succ_le hb)) (h b hb)

theorem esum_smulT (c : C) (f : Nat → C) : ∀ N, Eqv (esum (fun n => c * f n) N) (c * esum f N)
  | 0 => eqv_symm (mul_zero_c c)
  | N + 1 => eqv_trans (add_respects (esum_smulT c f N) (eqv_refl _)) (eqv_symm (dist_alg _ _ _))

/-! ### Finite sums of integrands -/

/-- The modulus of a finite sum. -/
def ωsum (ω : Nat → Nat → Nat) : Nat → Nat → Nat
  | 0 => fun _ => 0
  | N + 1 => fun k => ωsum ω N (2 * k + 1) + ω N (2 * k + 1)

theorem uc_esum {f : Nat → R → C} {ω : Nat → Nat → Nat} (hf : ∀ n, UC01 (f n) (ω n)) :
    ∀ N, UC01 (fun t => esum (fun n => f n t) N) (ωsum ω N)
  | 0 => uc_const _
  | N + 1 => uc_add (uc_esum hf N) (hf N)

theorem int01_esum {f : Nat → R → C} {ω : Nat → Nat → Nat} (hf : ∀ n, UC01 (f n) (ω n)) :
    ∀ N, Eqv (int01 _ (uc_esum hf N)) (esum (fun n => int01 _ (hf n)) N)
  | 0 => int01_const _ _
  | N + 1 => eqv_trans (int01_add (uc_esum hf N) (hf N) (uc_esum hf (N + 1))) (add_respects (int01_esum hf N) (eqv_refl _))

theorem esum_mul_dist (F D : C) (X : Nat → C) : ∀ N, Eqv ((F * esum X N) * D) (esum (fun n => (F * X n) * D) N)
  | 0 => eqv_trans (mul_respects (mul_zero_c _) (eqv_refl _)) (zero_mul_c _)
  | N + 1 => eqv_trans (fsd_alg _ _ _ _) (add_respects (esum_mul_dist F D X N) (eqv_refl _))

/-- `t ↦ e(κt)` is Lipschitz at small scales, constant `16K + 1` for `|κ| ≤ K`. -/
theorem lip_eeS {κ : R} {K : Nat} (hκ : R.Le (R.abs κ) (R.ofQ (qn K))) : LipP (fun t => ee (κ * t)) (eeSω K 0) (16 * K + 1) := by
  intro s t _ ht hst
  have hh : R.Le (R.abs (s + -t)) (R.ofQ (qn 1)) := R.le_trans hst (R.ofQ_le (Q.le_trans (Q.invSucc_le_one _) (by decide)))
  have D := eeS_hasDerivR hκ 0 t (s + -t) ht hh hst
  have he : Eqv (ee (κ * (t + (s + -t)))) (ee (κ * s)) := ee_respects (R.mul_respects (R.eqv_refl _)
    (RE.eqv [s, t] (e1 := .add (.var 1) (.add (.var 0) (.neg (.var 1)))) (e2 := .var 0) fun v => by
      show Q.Eqv (v 1 + (v 0 + -v 1)) (v 0)
      generalize v 0 = a; generalize v 1 = b; pring))
  have hg : R.Le (n1 ((c2pi * ofR κ) * ee (κ * t))) (R.ofQ (qn (16 * K))) :=
    R.le_trans (n1_mul_le_of (R.le_trans (n1_mul_le_ofQ n1_c2pi_le) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _))
      (n1_ofR_le hκ)) (R.le_of_eqv (qn_mul_eqv 8 K)))) (n1_ee_le _)) (R.ofQ_le (Q.le_of_eqv (by pring)))
  refine R.le_of_eqv_of_le (n1_respects (add_respects (eqv_symm he) (eqv_refl _)))
    (R.le_of_eqv_of_le (n1_respects (diff_eqv _ _ ((c2pi * ofR κ) * ee (κ * t)) (ofR (s + -t))))
      (R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add D (R.le_trans (n1_mul_le_ofQ hg)
        (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (n1_ofR _))))) (R.le_of_eqv ?_))))
  exact RE.eqv [R.abs (s + -t)] (e1 := .add (.mul (.const (invSucc 0)) (.var 0)) (.mul (.const (qn (16 * K))) (.var 0)))
    (e2 := .mul (.const (qn (16 * K + 1))) (.var 0)) fun v => by
      show Q.Eqv (invSucc 0 * v 0 + qn (16 * K) * v 0) (qn (16 * K + 1) * v 0)
      generalize v 0 = a; pring

/-! ### The expansion integrated -/

theorem qpw_mq (a : Nat) : ∀ n, Q.Eqv (qpw (qn a) n) (qn (a ^ n))
  | 0 => show Q.Eqv 1 (qn 1) by decide
  | n + 1 => Q.eqv_trans' (Q.mul_respects (qpw_mq a n) (Q.eqv_refl' _))
      (show Q.Eqv (qn (a ^ n) * qn a) (qn (a ^ n * a)) by generalize a ^ n = p; pring)

theorem norm_ofQ_qpw (a n : Nat) : R.Le (n1 (ofR (R.ofQ (qpw (qn a) n)))) (R.ofQ (qn (a ^ n))) :=
  n1_ofR_le (R.le_of_eqv (R.eqv_trans (R.abs_of_nonneg' (R.ofQ_le (qpw_nonneg' (Q.ofNat_nonneg _) n))) (R.ofQ_eqv (qpw_mq a n))))

theorem qpw_half_le : ∀ N, Q.Le (qpw (invSucc 1) N) (invSucc N)
  | 0 => Q.le_refl _
  | N + 1 => Q.le_trans (Q.mul_le_mul (qpw_nonneg' (Q.invSucc_nonneg 1) N) (qpw_half_le N) (Q.invSucc_nonneg 1) (Q.le_refl _))
      (Q.le_trans (Q.le_of_eqv (show Q.Eqv (invSucc N * invSucc 1) (invSucc (2 * N + 1)) by pring))
        (Q.invSucc_anti (Nat.le_trans (Nat.add_le_add_right (Nat.le_mul_of_pos_left N (by decide : 0 < 2)) 1) (Nat.le_refl _))))

/-- `F(γ(t)) e(−nt)`. -/
abbrev TT (F : C → C) (z0 : C) (m n : Nat) (t : R) : C := F (cpath z0 (R.ofQ (rho m)) t) * ee (-R.ofQ (qn n) * t)

theorem abs_negmq (n : Nat) : R.Le (R.abs (-R.ofQ (qn n))) (R.ofQ (qn n)) :=
  R.le_of_eqv_of_le (R.abs_neg_eqv _) (R.le_of_eqv (R.abs_of_nonneg' (R.ofQ_le (Q.ofNat_nonneg _))))

/-- **The Taylor coefficient** `aₙ = (m+1)ⁿ ∫₀¹ F(γ(t)) e(−nt) dt`. -/
def tcoef {F : C → C} {z0 : C} {m : Nat} {ωF : Nat → Nat} {BF : Nat}
    (hFuc : ∀ k z w, DS z0 m z → DS z0 m w → R.Le (n1 (z + -w)) (R.ofQ (invSucc (ωF k))) → R.Le (n1 (F z + -F w)) (R.ofQ (invSucc k)))
    (hFB : ∀ w, DS z0 m w → R.Le (n1 (F w)) (R.ofQ (qn BF))) (n : Nat) : C :=
  ofR (R.ofQ (qpw (qn (m + 1)) n)) * int01 (TT F z0 m n)
    (uc_mul (uc_comp hFuc (lip_cpath z0 m) (circ_mem z0 m)) (uc_of_lip (lip_eeS (abs_negmq n)))
      (fun t _ => hFB _ (circ_mem z0 m t)) (fun _ _ => n1_ee_le _))

/-- The remainder constant `B · 2^{−N} · 2(2m+2) · 16`. -/
abbrev cR (m BF N : Nat) : Q := qn BF * (qpw (invSucc 1) N * qn (2 * (2 * m + 1 + 1))) * qn (16 * 1)

theorem cR_nonneg (m BF N : Nat) : Q.Le 0 (cR m BF N) :=
  Q.mul_nonneg (Q.mul_nonneg (Q.ofNat_nonneg _) (Q.mul_nonneg (qpw_nonneg' (Q.invSucc_nonneg 1) N) (Q.ofNat_nonneg _))) (Q.ofNat_nonneg _)

/-- **The expansion, pointwise**: `F(γ)/(γ − z) · γ' = Σ_{n<N} uⁿ 2πi (m+1)ⁿ F(γ) e(−nt) + R_N`. -/
theorem gt_pt (F : C → C) {m : Nat} {z0 z : C} (hz : R.Le (n1 (z + -z0)) (R.ofQ (invSucc (2 * m + 1)))) (t : R) (N : Nat) :
    Eqv ((F (cpath z0 (R.ofQ (rho m)) t) * civ z0 m z hz t) * dpath (R.ofQ (rho m)) t)
      (esum (fun n => pow (z + -z0) n * (c2pi * (ofR (R.ofQ (qpw (qn (m + 1)) n)) * TT F z0 m n t))) N +
        (F (cpath z0 (R.ofQ (rho m)) t) * (pow ((z + -z0) * bt m t) N * civ z0 m z hz t)) * dpath (R.ofQ (rho m)) t) := by
  refine eqv_trans (mul_respects (mul_respects (eqv_refl _) (civ_expand hz t N)) (eqv_refl _))
    (eqv_trans (fsd_alg _ _ _ _) (add_respects (eqv_trans (esum_mul_dist _ _ _ N)
      (esum_congrT (fun n _ => ?_) N (Nat.le_refl _))) (eqv_refl _)))
  exact eqv_trans (mul_respects (mul_respects (eqv_refl _) (pow_term _ _ n)) (eqv_refl _))
    (eqv_trans (fuxd_alg _ _ _ _) (mul_respects (eqv_refl _) (eqv_trans (fxd_alg _ _ _)
      (eqv_trans (mul_respects (eqv_refl _) (bdp m n t)) (fcqe_alg _ _ _ _)))))

theorem rm_le {F : C → C} {m : Nat} {z0 z : C} {BF : Nat} (hFB : ∀ w, DS z0 m w → R.Le (n1 (F w)) (R.ofQ (qn BF)))
    (hz4 : R.Le (n1 (z + -z0)) (R.ofQ (invSucc (4 * m + 3)))) (t : R) (N : Nat) :
    R.Le (n1 ((F (cpath z0 (R.ofQ (rho m)) t) * (pow ((z + -z0) * bt m t) N * civ z0 m z (hz_half hz4) t)) * dpath (R.ofQ (rho m)) t))
      (R.ofQ (cR m BF N)) := by
  have hP := pow_le_qpw (Q.invSucc_nonneg 1) (norm_ub hz4 t) N
  have hX := n1_mul_le_of hP (n1_invA_le _ _ : R.Le (n1 (civ z0 m z (hz_half hz4) t)) _)
  exact n1_mul_le_of (n1_mul_le_of (hFB _ (circ_mem z0 m t)) hX) (n1_dpath_le (abs_rho_le m) t)

theorem norm_pow_le_one {u : C} (hu : R.Le (n1 u) (R.ofQ 1)) (n : Nat) : R.Le (n1 (pow u n)) (R.ofQ (qn 1)) :=
  R.le_trans (pow_le_qpw (by decide) hu n) (R.ofQ_le (Q.le_trans (Q.le_of_eqv (qpw_one n)) (by decide)))

theorem hz_one {m : Nat} {z0 z : C} (hz4 : R.Le (n1 (z + -z0)) (R.ofQ (invSucc (4 * m + 3)))) : R.Le (n1 (z + -z0)) (R.ofQ 1) :=
  R.le_trans hz4 (R.ofQ_le (Q.invSucc_le_one _))

theorem bTT {F : C → C} {m : Nat} {z0 : C} {BF : Nat} (hFB : ∀ w, DS z0 m w → R.Le (n1 (F w)) (R.ofQ (qn BF))) (n : Nat) (t : R) :
    R.Le (n1 (c2pi * (ofR (R.ofQ (qpw (qn (m + 1)) n)) * TT F z0 m n t))) (R.ofQ (qn (8 * ((m + 1) ^ n * (BF * 2))))) :=
  R.le_trans (n1_mul_le_of n1_c2pi_le (n1_mul_le_of (norm_ofQ_qpw (m + 1) n) (n1_mul_le_of (hFB _ (circ_mem z0 m t)) (n1_ee_le _))))
    (R.ofQ_le (Q.le_of_eqv (by pring)))

/-- **The expansion integrated**: `n1 (∮ F(w)/(w − z) dw − 2πi Σ_{n<N} aₙ uⁿ) ≤ 2 B 2^{−N} 2(2m+2) 16` for `n1 u ≤ r/4`. -/
theorem expand_bound {F : C → C} {z0 z : C} {m : Nat} {ωF : Nat → Nat} {BF : Nat}
    (hFuc : ∀ k z w, DS z0 m z → DS z0 m w → R.Le (n1 (z + -w)) (R.ofQ (invSucc (ωF k))) → R.Le (n1 (F z + -F w)) (R.ofQ (invSucc k)))
    (hFB : ∀ w, DS z0 m w → R.Le (n1 (F w)) (R.ofQ (qn BF)))
    (hz4 : R.Le (n1 (z + -z0)) (R.ofQ (invSucc (4 * m + 3)))) (N : Nat) {ω : Nat → Nat}
    (hG : UC01 (fun t => (F (cpath z0 (R.ofQ (rho m)) t) * civ z0 m z (hz_half hz4) t) * dpath (R.ofQ (rho m)) t) ω) :
    R.Le (n1 (int01 _ hG + -(c2pi * esum (fun n => pow (z + -z0) n * tcoef hFuc hFB n) N))) (R.ofQ (cR m BF N + cR m BF N)) := by
  have hT := fun n => uc_mul (uc_comp hFuc (lip_cpath z0 m) (circ_mem z0 m)) (uc_of_lip (lip_eeS (abs_negmq n)))
    (fun t _ => hFB _ (circ_mem z0 m t)) (fun _ _ => n1_ee_le _)
  have hTB : ∀ n t, R.Le (R.abs t) (R.ofQ (qn 1)) → R.Le (n1 (TT F z0 m n t)) (R.ofQ (qn (BF * 2))) :=
    fun _ t _ => R.le_trans (n1_mul_le_of (hFB _ (circ_mem z0 m t)) (n1_ee_le _)) (R.ofQ_le (Q.le_of_eqv (by pring)))
  have hQ := fun n => uc_mul (uc_const (ofR (R.ofQ (qpw (qn (m + 1)) n)))) (hT n) (fun _ _ => norm_ofQ_qpw (m + 1) n) (hTB n)
  have hQB : ∀ n t, R.Le (R.abs t) (R.ofQ (qn 1)) →
      R.Le (n1 (ofR (R.ofQ (qpw (qn (m + 1)) n)) * TT F z0 m n t)) (R.ofQ (qn ((m + 1) ^ n * (BF * 2)))) :=
    fun n t ht => R.le_trans (n1_mul_le_of (norm_ofQ_qpw (m + 1) n) (hTB n t ht)) (R.ofQ_le (Q.le_of_eqv (by pring)))
  have hC := fun n => uc_mul (uc_const c2pi) (hQ n) (fun _ _ => n1_c2pi_le) (hQB n)
  have hS := fun n => uc_mul (uc_const (pow (z + -z0) n)) (hC n) (fun _ _ => norm_pow_le_one (hz_one hz4) n) (fun t _ => bTT hFB n t)
  have hSum := uc_esum hS N
  have hD := uc_add hG (uc_neg hSum)
  have eD : Eqv (int01 _ hD) (int01 _ hG + -(c2pi * esum (fun n => pow (z + -z0) n * tcoef hFuc hFB n) N)) := by
    refine eqv_trans (int01_add hG (uc_neg hSum) hD) (add_respects (eqv_refl _) (eqv_trans (int01_neg hSum (uc_neg hSum))
      (neg_respects (eqv_trans (int01_esum hS N) (eqv_trans (esum_congrT (fun n _ => ?_) N (Nat.le_refl _)) (esum_smulT _ _ N))))))
    exact eqv_trans (int01_cmul _ (hC n) (hS n)) (eqv_trans (mul_respects (eqv_refl _) (eqv_trans
      (int01_cmul _ (hQ n) (hC n)) (mul_respects (eqv_refl _) (int01_cmul _ (hT n) (hQ n))))) (ucqt_alg _ _ _ _))
  refine R.le_of_eqv_of_le (n1_respects (eqv_symm eD)) (int01_bound_q hD (cR_nonneg m BF N) fun t _ => ?_)
  exact R.le_of_eqv_of_le (n1_respects (eqv_trans (add_respects (gt_pt F (hz_half hz4) t N) (eqv_refl _)) (aba_alg _ _)))
    (rm_le hFB hz4 t N)

end C

end TDLean.PureReal
