/-
  TDLean.Constructive.CxTaylor -- integrating the geometric expansion: `∮ dw/(w − z) = 2πi`, and
  **holomorphic functions are sums of their Taylor series**.

  * Finite sums of uniformly continuous functions and their integrals (`Cx.uc_esum`,
    `Cx.int01_esum`); `t ↦ e(κt)` is Lipschitz (`Cx.lip_eeS`).
  * For `F` uniformly continuous and bounded on the circle and `‖z − z₀‖ ≤ r/4`:
    `‖∮ F(w)/(w − z) dw − 2πi Σ_{n<N} aₙ (z − z₀)ⁿ‖ ≤ C 2^{−N}` with
    **`aₙ = (m+1)ⁿ ∫₀¹ F(γ(t)) e(−nt) dt`** (`Cx.tcoef`, `Cx.expand_bound`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxGeom
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem fsd_alg (F S X D : Cx) : Eqv ((F * (S + X)) * D) ((F * S) * D + (F * X) * D) :=
  ⟨RE.eqv [F.re, F.im, S.re, S.im, X.re, X.im, D.re, D.im]
    (e1 := (.add (.mul (.add (.mul (.var 0) (.add (.var 2) (.var 4))) (.neg (.mul (.var 1) (.add
      (.var 3) (.var 5))))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.add (.var 3) (.var 5)))
      (.mul (.var 1) (.add (.var 2) (.var 4)))) (.var 7)))))
    (e2 := (.add (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var
      6)) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 7)))) (.add
      (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul
      (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7))))))
    fun v => by qring,
  RE.eqv [F.re, F.im, S.re, S.im, X.re, X.im, D.re, D.im]
    (e1 := (.add (.mul (.add (.mul (.var 0) (.add (.var 2) (.var 4))) (.neg (.mul (.var 1) (.add
      (.var 3) (.var 5))))) (.var 7)) (.mul (.add (.mul (.var 0) (.add (.var 3) (.var 5))) (.mul
      (.var 1) (.add (.var 2) (.var 4)))) (.var 6))))
    (e2 := (.add (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var
      7)) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 6))) (.add (.mul
      (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul
      (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6)))))
    fun v => by qring⟩

theorem ucqt_alg (U c q T : Cx) : Eqv (U * (c * (q * T))) (c * (U * (q * T))) :=
  ⟨RE.eqv [U.re, U.im, c.re, c.im, q.re, q.im, T.re, T.im]
    (e1 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.add (.mul (.var 4) (.var 6)) (.neg (.mul
      (.var 5) (.var 7))))) (.neg (.mul (.var 3) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5)
      (.var 6))))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.add (.mul (.var 4) (.var 7))
      (.mul (.var 5) (.var 6)))) (.mul (.var 3) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var
      5) (.var 7))))))))))
    (e2 := (.add (.mul (.var 2) (.add (.mul (.var 0) (.add (.mul (.var 4) (.var 6)) (.neg (.mul
      (.var 5) (.var 7))))) (.neg (.mul (.var 1) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5)
      (.var 6))))))) (.neg (.mul (.var 3) (.add (.mul (.var 0) (.add (.mul (.var 4) (.var 7))
      (.mul (.var 5) (.var 6)))) (.mul (.var 1) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var
      5) (.var 7))))))))))
    fun v => by qring,
  RE.eqv [U.re, U.im, c.re, c.im, q.re, q.im, T.re, T.im]
    (e1 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5)
      (.var 6)))) (.mul (.var 3) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var
      7))))))) (.mul (.var 1) (.add (.mul (.var 2) (.add (.mul (.var 4) (.var 6)) (.neg (.mul
      (.var 5) (.var 7))))) (.neg (.mul (.var 3) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5)
      (.var 6)))))))))
    (e2 := (.add (.mul (.var 2) (.add (.mul (.var 0) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5)
      (.var 6)))) (.mul (.var 1) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var
      7))))))) (.mul (.var 3) (.add (.mul (.var 0) (.add (.mul (.var 4) (.var 6)) (.neg (.mul
      (.var 5) (.var 7))))) (.neg (.mul (.var 1) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5)
      (.var 6)))))))))
    fun v => by qring⟩

theorem fcqe_alg (F c q E : Cx) : Eqv (F * (c * (q * E))) (c * (q * (F * E))) :=
  ⟨RE.eqv [F.re, F.im, c.re, c.im, q.re, q.im, E.re, E.im]
    (e1 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.add (.mul (.var 4) (.var 6)) (.neg (.mul
      (.var 5) (.var 7))))) (.neg (.mul (.var 3) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5)
      (.var 6))))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.add (.mul (.var 4) (.var 7))
      (.mul (.var 5) (.var 6)))) (.mul (.var 3) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var
      5) (.var 7))))))))))
    (e2 := (.add (.mul (.var 2) (.add (.mul (.var 4) (.add (.mul (.var 0) (.var 6)) (.neg (.mul
      (.var 1) (.var 7))))) (.neg (.mul (.var 5) (.add (.mul (.var 0) (.var 7)) (.mul (.var 1)
      (.var 6))))))) (.neg (.mul (.var 3) (.add (.mul (.var 4) (.add (.mul (.var 0) (.var 7))
      (.mul (.var 1) (.var 6)))) (.mul (.var 5) (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var
      1) (.var 7))))))))))
    fun v => by qring,
  RE.eqv [F.re, F.im, c.re, c.im, q.re, q.im, E.re, E.im]
    (e1 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5)
      (.var 6)))) (.mul (.var 3) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var
      7))))))) (.mul (.var 1) (.add (.mul (.var 2) (.add (.mul (.var 4) (.var 6)) (.neg (.mul
      (.var 5) (.var 7))))) (.neg (.mul (.var 3) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5)
      (.var 6)))))))))
    (e2 := (.add (.mul (.var 2) (.add (.mul (.var 4) (.add (.mul (.var 0) (.var 7)) (.mul (.var 1)
      (.var 6)))) (.mul (.var 5) (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var
      7))))))) (.mul (.var 3) (.add (.mul (.var 4) (.add (.mul (.var 0) (.var 6)) (.neg (.mul
      (.var 1) (.var 7))))) (.neg (.mul (.var 5) (.add (.mul (.var 0) (.var 7)) (.mul (.var 1)
      (.var 6)))))))))
    fun v => by qring⟩

theorem aba_alg (A B : Cx) : Eqv ((A + B) + -A) B :=
  ⟨RE.eqv [A.re, A.im, B.re, B.im]
    (e1 := (.add (.add (.var 0) (.var 2)) (.neg (.var 0))))
    (e2 := (.var 2))
    fun v => by qring,
  RE.eqv [A.re, A.im, B.re, B.im]
    (e1 := (.add (.add (.var 1) (.var 3)) (.neg (.var 1))))
    (e2 := (.var 3))
    fun v => by qring⟩

theorem fxd_alg (F X D : Cx) : Eqv ((F * X) * D) (F * (X * D)) :=
  ⟨RE.eqv [F.re, F.im, X.re, X.im, D.re, D.im]
    (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 4))
      (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 5)))))
    (e2 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))
      (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))))))
    fun v => by qring,
  RE.eqv [F.re, F.im, X.re, X.im, D.re, D.im]
    (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 5))
      (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 4))))
    (e2 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.mul
      (.var 1) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))))
    fun v => by qring⟩

/-! ## Finite sums of integrands -/

/-- The modulus of a finite sum. -/
def ωsum (ω : Nat → Nat → Nat) : Nat → Nat → Nat
  | 0 => fun _ => 0
  | N + 1 => fun k => ωsum ω N (2 * k + 1) + ω N (2 * k + 1)

theorem uc_esum {f : Nat → R → Cx} {ω : Nat → Nat → Nat} (hf : ∀ n, UC01 (f n) (ω n)) :
    ∀ N, UC01 (fun t => esum (fun n => f n t) N) (ωsum ω N)
  | 0 => uc_const _
  | N + 1 => uc_add (uc_esum hf N) (hf N)

theorem int01_esum {f : Nat → R → Cx} {ω : Nat → Nat → Nat} (hf : ∀ n, UC01 (f n) (ω n)) :
    ∀ N, Eqv (int01 _ (uc_esum hf N)) (esum (fun n => int01 _ (hf n)) N)
  | 0 => int01_const _ _
  | N + 1 => eqv_trans (int01_add (uc_esum hf N) (hf N) (uc_esum hf (N + 1)))
      (add_respects (int01_esum hf N) (eqv_refl _))

theorem esum_mul_dist (F D : Cx) (X : Nat → Cx) : ∀ N,
    Eqv ((F * esum X N) * D) (esum (fun n => (F * X n) * D) N)
  | 0 => eqv_trans (mul_respects (mul_zero_eqv _) (eqv_refl _)) (zero_mul_eqv _)
  | N + 1 => eqv_trans (fsd_alg _ _ _ _) (add_respects (esum_mul_dist F D X N) (eqv_refl _))

/-- `t ↦ e(κt)` is Lipschitz at small scales, constant `16K + 1` for `|κ| ≤ K`. -/
theorem lip_eeS {κ : R} {K : Nat} (hκ : R.Le (R.abs κ) (R.ofQ (mq K))) :
    LipP (fun t => ee (κ * t)) (eeSω K 0) (16 * K + 1) := by
  intro s t _ ht hst
  have hh : R.Le (R.abs (s + -t)) (R.ofQ (mq 1)) :=
    R.le_trans hst (R.ofQ_le (Q.le_trans (invSucc_le_one _) (by unfold Q.Le mq ofInt; decide)))
  have D := eeS_hasDerivR hκ 0 t (s + -t) ht hh hst
  have he : Eqv (ee (κ * (t + (s + -t)))) (ee (κ * s)) := ee_respects (R.mul_respects
    (R.eqv_refl _) (RE.eqv [s, t] (e1 := .add (.var 1) (.add (.var 0) (.neg (.var 1))))
      (e2 := .var 0) fun v => by qring))
  have hg : R.Le (norm ((c2pi * ofR κ) * ee (κ * t))) (R.ofQ (mq (16 * K))) :=
    R.le_trans (norm_mul_le_of (R.le_trans (norm_mul_le_of norm_c2pi_le) (R.le_trans
      (R.mul_le_mul_ofQ (ofInt_nonneg _) (norm_ofR_le hκ)) (R.le_of_eqv (RE.eqv []
        (e1 := .mul (.const (mq 8)) (.const (mq K))) (e2 := .const (mq (8 * K)))
        fun v => by qr2))))) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) (norm_ee_le _))
          (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (8 * K))) (.const (mq 2)))
            (e2 := .const (mq (16 * K))) fun v => by qr2)))
  refine R.le_of_eqv_of_le (norm_respects (add_respects (eqv_symm he) (eqv_refl _)))
    (R.le_of_eqv_of_le (norm_respects (diff_eqv _ _ ((c2pi * ofR κ) * ee (κ * t)) (ofR (s + -t))))
      (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add D (R.le_trans (norm_mul_le_of hg)
        (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (norm_ofR _))))) (R.le_of_eqv ?_))))
  exact RE.eqv [R.abs (s + -t)] (e1 := .add (.mul (.const (invSucc 0)) (.var 0))
    (.mul (.const (mq (16 * K))) (.var 0))) (e2 := .mul (.const (mq (16 * K + 1))) (.var 0))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt,
        invSucc, Int.natCast_mul]; first | iring | (push_cast; iring)

/-! ## The expansion integrated -/

theorem qpw_mq (a : Nat) : ∀ n, Q.Eqv (qpw (mq a) n) (mq (a ^ n))
  | 0 => by rw [Nat.pow_zero]; change Q.Eqv 1 (mq 1); unfold Q.Eqv mq ofInt; decide
  | n + 1 => Q.eqv_trans (Q.mul_respects (qpw_mq a n) (Q.eqv_refl _)) (by
      unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, Int.natCast_mul, Nat.pow_succ]
      first | iring | (push_cast; iring))

theorem norm_ofQ_qpw (a n : Nat) : R.Le (norm (ofR (R.ofQ (qpw (mq a) n)))) (R.ofQ (mq (a ^ n))) :=
  norm_ofR_le (R.le_of_eqv (R.eqv_trans (R.abs_of_nonneg (R.ofQ_le (qpw_nonneg' (ofInt_nonneg _)
    n))) (R.ofQ_eqv (qpw_mq a n))))

theorem qpw_half_le : ∀ N, Q.Le (qpw (invSucc 1) N) (invSucc N)
  | 0 => Q.le_refl _
  | N + 1 => Q.le_trans (Q.mul_le_mul (qpw_nonneg' (invSucc_nonneg 1) N) (qpw_half_le N)
      (invSucc_nonneg 1) (Q.le_refl _)) (by
        unfold Q.Le; simp only [mul_num, mul_den, invSucc]; push_cast; omega)

/-- `F(γ(t)) e(−nt)`. -/
abbrev TT (F : Cx → Cx) (z0 : Cx) (m n : Nat) (t : R) : Cx :=
  F (cpath z0 (R.ofQ (rho m)) t) * ee (-R.ofQ (mq n) * t)

theorem abs_negmq (n : Nat) : R.Le (R.abs (-R.ofQ (mq n))) (R.ofQ (mq n)) :=
  R.le_of_eqv_of_le (R.abs_neg_eqv _) (R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le (ofInt_nonneg _))))

/-- **The Taylor coefficient** `aₙ = (m+1)ⁿ ∫₀¹ F(γ(t)) e(−nt) dt`. -/
def tcoef {F : Cx → Cx} {z0 : Cx} {m : Nat} {ωF : Nat → Nat} {BF : Nat}
    (hFuc : ∀ k z w, DS z0 m z → DS z0 m w → R.Le (norm (z + -w)) (R.ofQ (invSucc (ωF k))) →
      R.Le (norm (F z + -F w)) (R.ofQ (invSucc k)))
    (hFB : ∀ w, DS z0 m w → R.Le (norm (F w)) (R.ofQ (mq BF))) (n : Nat) : Cx :=
  ofR (R.ofQ (qpw (mq (m + 1)) n)) * int01 (TT F z0 m n)
    (uc_mul (uc_comp hFuc (lip_cpath z0 m) (circ_mem z0 m)) (uc_of_lip (lip_eeS (abs_negmq n)))
      (fun t _ => hFB _ (circ_mem z0 m t)) (fun _ _ => norm_ee_le _))

/-- The remainder constant `B · 2^{−N} · 2(2m+2) · 16`. -/
abbrev cR (m BF N : Nat) : Q := mq BF * (qpw (invSucc 1) N * mq (2 * (2 * m + 1 + 1))) * mq (16 * 1)

theorem cR_nonneg (m BF N : Nat) : Q.Le 0 (cR m BF N) :=
  Q.mul_nonneg (Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg (qpw_nonneg' (invSucc_nonneg 1) N)
    (ofInt_nonneg _))) (ofInt_nonneg _)

/-- **The expansion, pointwise**: `F(γ)/(γ − z) · γ' = Σ_{n<N} uⁿ 2πi (m+1)ⁿ F(γ) e(−nt) + Rₙ`. -/
theorem gt_pt (F : Cx → Cx) {m : Nat} {z0 z : Cx}
    (hz : R.Le (norm (z + -z0)) (R.ofQ (invSucc (2 * m + 1)))) (t : R) (N : Nat) :
    Eqv ((F (cpath z0 (R.ofQ (rho m)) t) * civ z0 m z hz t) * dpath (R.ofQ (rho m)) t)
      (esum (fun n => pow (z + -z0) n * (c2pi * (ofR (R.ofQ (qpw (mq (m + 1)) n)) *
        TT F z0 m n t))) N +
        (F (cpath z0 (R.ofQ (rho m)) t) * (pow ((z + -z0) * bt m t) N * civ z0 m z hz t)) *
          dpath (R.ofQ (rho m)) t) := by
  refine eqv_trans (mul_respects (mul_respects (eqv_refl _) (civ_expand hz t N)) (eqv_refl _))
    (eqv_trans (fsd_alg _ _ _ _) (add_respects (eqv_trans (esum_mul_dist _ _ _ N)
      (esum_congr (fun n _ => ?_) N (Nat.le_refl _))) (eqv_refl _)))
  exact eqv_trans (mul_respects (mul_respects (eqv_refl _) (pow_term _ _ n)) (eqv_refl _))
    (eqv_trans (fuxd_alg _ _ _ _) (mul_respects (eqv_refl _) (eqv_trans (fxd_alg _ _ _)
      (eqv_trans (mul_respects (eqv_refl _) (bdp m n t)) (fcqe_alg _ _ _ _)))))

theorem rm_le {F : Cx → Cx} {m : Nat} {z0 z : Cx} {BF : Nat}
    (hFB : ∀ w, DS z0 m w → R.Le (norm (F w)) (R.ofQ (mq BF)))
    (hz4 : R.Le (norm (z + -z0)) (R.ofQ (invSucc (4 * m + 3)))) (t : R) (N : Nat) :
    R.Le (norm ((F (cpath z0 (R.ofQ (rho m)) t) * (pow ((z + -z0) * bt m t) N *
      civ z0 m z (hz_half hz4) t)) * dpath (R.ofQ (rho m)) t)) (R.ofQ (cR m BF N)) := by
  have hP := pow_le_qpw (invSucc_nonneg 1) (norm_ub hz4 t) N
  have hX : R.Le (norm (pow ((z + -z0) * bt m t) N * civ z0 m z (hz_half hz4) t))
      (R.ofQ (qpw (invSucc 1) N * mq (2 * (2 * m + 1 + 1)))) :=
    R.le_trans (norm_mul_le_of hP) (R.le_trans (R.mul_le_mul_ofQ (qpw_nonneg' (invSucc_nonneg 1) N)
      (norm_inv_le _ _)) (R.le_of_eqv (RE.eqv []
        (e1 := .mul (.const (qpw (invSucc 1) N)) (.const (mq (2 * (2 * m + 1 + 1)))))
        (e2 := .const (qpw (invSucc 1) N * mq (2 * (2 * m + 1 + 1)))) fun _ => Q.eqv_refl _)))
  have hFX := R.le_trans (norm_mul_le_of (hFB _ (circ_mem z0 m t))) (R.le_trans
    (R.mul_le_mul_ofQ (ofInt_nonneg _) hX) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq BF)) (.const (qpw (invSucc 1) N * mq (2 * (2 * m + 1 + 1)))))
      (e2 := .const (mq BF * (qpw (invSucc 1) N * mq (2 * (2 * m + 1 + 1))))) fun _ =>
        Q.eqv_refl _)))
  exact R.le_trans (norm_mul_le_of hFX) (R.le_trans (R.mul_le_mul_ofQ (Q.mul_nonneg
    (ofInt_nonneg _) (Q.mul_nonneg (qpw_nonneg' (invSucc_nonneg 1) N) (ofInt_nonneg _)))
    (norm_dpath_le (abs_rho_le m) t)) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq BF * (qpw (invSucc 1) N * mq (2 * (2 * m + 1 + 1)))))
        (.const (mq (16 * 1)))) (e2 := .const (cR m BF N)) fun _ => Q.eqv_refl _)))

theorem norm_pow_le_one {u : Cx} (hu : R.Le (norm u) (R.ofQ 1)) (n : Nat) :
    R.Le (norm (pow u n)) (R.ofQ (mq 1)) :=
  R.le_trans (pow_le_qpw (by unfold Q.Le; decide) hu n) (R.ofQ_le (Q.le_trans
    (Q.le_of_eqv (qpw_one n)) (by unfold Q.Le mq ofInt; decide)))

theorem hz_one {m : Nat} {z0 z : Cx} (hz4 : R.Le (norm (z + -z0)) (R.ofQ (invSucc (4 * m + 3)))) :
    R.Le (norm (z + -z0)) (R.ofQ 1) :=
  R.le_trans hz4 (R.ofQ_le (invSucc_le_one _))

theorem bTT {F : Cx → Cx} {m : Nat} {z0 : Cx} {BF : Nat}
    (hFB : ∀ w, DS z0 m w → R.Le (norm (F w)) (R.ofQ (mq BF))) (n : Nat) (t : R) :
    R.Le (norm (c2pi * (ofR (R.ofQ (qpw (mq (m + 1)) n)) * TT F z0 m n t)))
      (R.ofQ (mq (8 * ((m + 1) ^ n * (BF * 2))))) :=
  R.le_trans (norm_mul_le_of norm_c2pi_le) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _)
    (R.le_trans (norm_mul_le_of (norm_ofQ_qpw (m + 1) n)) (R.le_trans (R.mul_le_mul_ofQ
      (ofInt_nonneg _) (R.le_trans (norm_mul_le_of (hFB _ (circ_mem z0 m t))) (R.le_trans
        (R.mul_le_mul_ofQ (ofInt_nonneg _) (norm_ee_le _)) (R.le_of_eqv (RE.eqv []
          (e1 := .mul (.const (mq BF)) (.const (mq 2))) (e2 := .const (mq (BF * 2)))
          fun v => by qr2))))) (R.le_of_eqv (RE.eqv []
            (e1 := .mul (.const (mq ((m + 1) ^ n))) (.const (mq (BF * 2))))
            (e2 := .const (mq ((m + 1) ^ n * (BF * 2)))) fun v => by qr2)))))
    (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq 8)) (.const (mq ((m + 1) ^ n * (BF * 2)))))
      (e2 := .const (mq (8 * ((m + 1) ^ n * (BF * 2))))) fun v => by qr2)))

/-- **The expansion integrated**:
  `‖∮ F(w)/(w − z) dw − 2πi Σ_{n<N} aₙ uⁿ‖ ≤ 2 B 2^{−N} 2(2m+2) 16` for `‖u‖ ≤ r/4`. -/
theorem expand_bound {F : Cx → Cx} {z0 z : Cx} {m : Nat} {ωF : Nat → Nat} {BF : Nat}
    (hFuc : ∀ k z w, DS z0 m z → DS z0 m w → R.Le (norm (z + -w)) (R.ofQ (invSucc (ωF k))) →
      R.Le (norm (F z + -F w)) (R.ofQ (invSucc k)))
    (hFB : ∀ w, DS z0 m w → R.Le (norm (F w)) (R.ofQ (mq BF)))
    (hz4 : R.Le (norm (z + -z0)) (R.ofQ (invSucc (4 * m + 3)))) (N : Nat) {ω : Nat → Nat}
    (hG : UC01 (fun t => (F (cpath z0 (R.ofQ (rho m)) t) * civ z0 m z (hz_half hz4) t) *
      dpath (R.ofQ (rho m)) t) ω) :
    R.Le (norm (int01 _ hG + -(c2pi * esum (fun n => pow (z + -z0) n * tcoef hFuc hFB n) N)))
      (R.ofQ (cR m BF N + cR m BF N)) := by
  have hT := fun n => uc_mul (uc_comp hFuc (lip_cpath z0 m) (circ_mem z0 m))
    (uc_of_lip (lip_eeS (abs_negmq n))) (fun t _ => hFB _ (circ_mem z0 m t))
    (fun _ _ => norm_ee_le _)
  have hTB : ∀ n t, R.Le (R.abs t) (R.ofQ (mq 1)) →
      R.Le (norm (TT F z0 m n t)) (R.ofQ (mq (BF * 2))) :=
    fun n t _ => R.le_trans (norm_mul_le_of (hFB _ (circ_mem z0 m t))) (R.le_trans
      (R.mul_le_mul_ofQ (ofInt_nonneg _) (norm_ee_le _)) (R.le_of_eqv (RE.eqv []
        (e1 := .mul (.const (mq BF)) (.const (mq 2))) (e2 := .const (mq (BF * 2)))
        fun v => by qr2)))
  have hQ := fun n => uc_mul (uc_const (ofR (R.ofQ (qpw (mq (m + 1)) n)))) (hT n)
    (fun _ _ => norm_ofQ_qpw (m + 1) n) (hTB n)
  have hQB : ∀ n t, R.Le (R.abs t) (R.ofQ (mq 1)) → R.Le (norm (ofR (R.ofQ (qpw (mq (m + 1)) n)) *
      TT F z0 m n t)) (R.ofQ (mq ((m + 1) ^ n * (BF * 2)))) :=
    fun n t ht => R.le_trans (norm_mul_le_of (norm_ofQ_qpw (m + 1) n)) (R.le_trans
      (R.mul_le_mul_ofQ (ofInt_nonneg _) (hTB n t ht)) (R.le_of_eqv (RE.eqv []
        (e1 := .mul (.const (mq ((m + 1) ^ n))) (.const (mq (BF * 2))))
        (e2 := .const (mq ((m + 1) ^ n * (BF * 2)))) fun v => by qr2)))
  have hC := fun n => uc_mul (uc_const c2pi) (hQ n) (fun _ _ => norm_c2pi_le) (hQB n)
  have hS := fun n => uc_mul (uc_const (pow (z + -z0) n)) (hC n)
    (fun _ _ => norm_pow_le_one (hz_one hz4) n) (fun t _ => bTT hFB n t)
  have hSum := uc_esum hS N
  have hD := uc_add hG (uc_neg hSum)
  have eD : Eqv (int01 _ hD) (int01 _ hG + -(c2pi * esum (fun n => pow (z + -z0) n *
      tcoef hFuc hFB n) N)) := by
    refine eqv_trans (int01_add hG (uc_neg hSum) hD) (add_respects (eqv_refl _) (eqv_trans
      (int01_neg hSum (uc_neg hSum)) (neg_respects (eqv_trans (int01_esum hS N) (eqv_trans
        (esum_congr (fun n _ => ?_) N (Nat.le_refl _)) (esum_smul _ _ N))))))
    exact eqv_trans (int01_cmul _ (hC n) (hS n)) (eqv_trans (mul_respects (eqv_refl _) (eqv_trans
      (int01_cmul _ (hQ n) (hC n)) (mul_respects (eqv_refl _) (int01_cmul _ (hT n) (hQ n)))))
      (ucqt_alg _ _ _ _))
  refine R.le_of_eqv_of_le (norm_respects (eqv_symm eD)) (int01_bound_q hD (cR_nonneg m BF N)
    fun t _ => ?_)
  exact R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects (gt_pt F (hz_half hz4) t N)
    (eqv_refl _)) (aba_alg _ _))) (rm_le hFB hz4 t N)

end Cx

end TDLean.Constructive
