/-
  TDLean.Constructive.CxIdentity -- **the identity principle on a disk**: a function with a
  uniform complex derivative on the disk `‖w − z₀‖ ≤ 4ρ` which vanishes on a small circle
  around `z₀` vanishes on `‖z − z₀‖ ≤ ρ/4`. Its Taylor coefficients `aₙ` satisfy
  `aₙ εⁿ = ∫₀¹ S_N(εe(t)) e(−nt) dt` (orthogonality) for the partial sums `S_N`, which are
  uniformly within `2cR_N → 0` of `F = 0` on the circle; so every `aₙ = 0`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxFE4
import TDLean.Constructive.CxTaylorRep
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem id_term_alg (Q E a C : Cx) : Eqv (((Q * E) * a) * C) ((a * Q) * (E * C)) :=
  ⟨RE.eqv [Q.re, Q.im, E.re, E.im, a.re, a.im, C.re, C.im]
      (e1 := (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 4)) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 5)) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 4))) (.var 7)))))
      (e2 := (.add (.mul (.add (.mul (.var 4) (.var 0)) (.neg (.mul (.var 5) (.var 1)))) (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7))))) (.neg (.mul (.add (.mul (.var 4) (.var 1)) (.mul (.var 5) (.var 0))) (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6))))))) fun v => by qringc,
    RE.eqv [Q.re, Q.im, E.re, E.im, a.re, a.im, C.re, C.im]
      (e1 := (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 4)) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 5)))) (.var 7)) (.mul (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 5)) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 4))) (.var 6))))
      (e2 := (.add (.mul (.add (.mul (.var 4) (.var 0)) (.neg (.mul (.var 5) (.var 1)))) (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6)))) (.mul (.add (.mul (.var 4) (.var 1)) (.mul (.var 5) (.var 0))) (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7))))))) fun v => by qringc⟩

theorem id_cp_alg (z0 r e : Cx) : Eqv ((z0 + r * e) + -z0) (r * e) :=
  ⟨RE.eqv [z0.re, z0.im, r.re, r.im, e.re, e.im]
      (e1 := (.add (.add (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.neg (.var 0))))
      (e2 := (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) fun v => by qringc,
    RE.eqv [z0.re, z0.im, r.re, r.im, e.re, e.im]
      (e1 := (.add (.add (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.neg (.var 1))))
      (e2 := (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) fun v => by qringc⟩

theorem id_fs_alg (F S : Cx) : Eqv S (-(F + -S) + F) :=
  ⟨RE.eqv [F.re, F.im, S.re, S.im]
      (e1 := (.var 2))
      (e2 := (.add (.neg (.add (.var 0) (.neg (.var 2)))) (.var 0))) fun v => by qringc,
    RE.eqv [F.re, F.im, S.re, S.im]
      (e1 := (.var 3))
      (e2 := (.add (.neg (.add (.var 1) (.neg (.var 3)))) (.var 1))) fun v => by qringc⟩

/-- `Σ_{k<N} cₖ [k = n] = cₙ` for `n < N`. -/
theorem esum_pick (c : Nat → Cx) (n : Nat) : ∀ N, n < N →
    Eqv (esum (fun k => c k * (if k = n then ofR (R.ofQ 1) else ofR (R.ofQ 0))) N) (c n)
  | 0, h => absurd h (Nat.not_lt_zero _)
  | N + 1, h => by
    change Eqv (esum _ N + c N * (if N = n then ofR (R.ofQ 1) else ofR (R.ofQ 0))) _
    by_cases hN : N = n
    · subst hN
      rw [if_pos rfl]
      have z : Eqv (esum (fun k => c k * (if k = N then ofR (R.ofQ 1) else ofR (R.ofQ 0))) N)
          (ofR (R.ofQ 0)) := by
        have : ∀ M, M ≤ N → Eqv (esum (fun k => c k * (if k = N then ofR (R.ofQ 1)
            else ofR (R.ofQ 0))) M) (ofR (R.ofQ 0)) := by
          intro M
          induction M with
          | zero => intro _; exact eqv_refl _
          | succ M ih =>
            intro hM
            change Eqv (esum _ M + c M * (if M = N then ofR (R.ofQ 1) else ofR (R.ofQ 0))) _
            rw [if_neg (by omega)]
            exact eqv_trans (add_respects (ih (by omega)) (mul_zero_eqv _))
              ⟨RE.eqv [] (e1 := .add (.const 0) (.const 0)) (e2 := .const 0) fun v => by qr2,
               RE.eqv [] (e1 := .add (.const 0) (.const 0)) (e2 := .const 0) fun v => by qr2⟩
        exact this N (Nat.le_refl _)
      exact eqv_trans (add_respects z (mul_one_eqv _)) (eqv_trans (add_comm' _ _)
        (eqv_trans (add_respects (eqv_refl _) (eqv_refl _)) (eqv_symm (cz_eqv _))))
    · rw [if_neg hN]
      exact eqv_trans (add_respects (esum_pick c n N (by omega)) (mul_zero_eqv _))
        (eqv_symm (cz_eqv _))

/-- The partial Taylor sum on the circle of radius `ε`, against `e(−nt)`. -/
theorem circ_series (a : Nat → Cx) (z0 : Cx) (ε : Q) (n : Nat) (t : R) (N : Nat) :
    Eqv (esum (fun k => (a k * ofR (R.ofQ (qpw ε k))) * (fe k t * fc n t)) N)
      (esum (fun k => pow (cpath z0 (R.ofQ ε) t + -z0) k * a k) N * fc n t) := by
  refine eqv_trans (esum_respects' fun k _ => ?_) (esum_mul_right _ _ N)
  refine eqv_symm (eqv_trans (mul_respects (mul_respects (eqv_trans (pow_respects
    (id_cp_alg z0 _ _) k) (eqv_trans (pow_mul _ _ k) (mul_respects (pow_ofQ ε k) (pow_ee t k))))
      (eqv_refl _)) (eqv_refl _)) (id_term_alg _ _ _ _))

/-- **Orthogonality picks the `n`-th coefficient**: `∫₀¹ Σ_{k<N} aₖεᵏ e(kt)e(−nt) dt = aₙεⁿ`. -/
theorem circ_int (a : Nat → Cx) (ε : Q) (n N : Nat) (hn : n < N) :
    Eqv (int01 _ (uc_esum (fun k => uci_cmul (a k * ofR (R.ofQ (qpw ε k))) (fefc_uc k n)) N))
      (a n * ofR (R.ofQ (qpw ε n))) := by
  refine eqv_trans (int01_esum (fun k => uci_cmul (a k * ofR (R.ofQ (qpw ε k))) (fefc_uc k n)) N)
    (eqv_trans (esum_respects' fun k _ => eqv_trans
    (int01_cmul _ (fefc_uc k n) (uci_cmul (a k * ofR (R.ofQ (qpw ε k))) (fefc_uc k n))) (mul_respects (eqv_refl _) (ortho k n (fefc_uc k n))))
    (esum_pick (fun k => a k * ofR (R.ofQ (qpw ε k))) n N hn))

theorem norm_cpath_sub (z0 : Cx) (ε : Q) (hε : Q.Le 0 ε) (t : R) :
    R.Le (norm (cpath z0 (R.ofQ ε) t + -z0)) (R.ofQ (ε * mq 2)) :=
  R.le_of_eqv_of_le (norm_respects (id_cp_alg _ _ _)) (R.le_trans (norm_mul_le_of
    (R.le_of_eqv_of_le (norm_ofR _) (R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le hε)))))
    (R.le_trans (R.mul_le_mul_ofQ hε (norm_ee_le t)) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const ε) (.const (mq 2))) (e2 := .const (ε * mq 2)) fun _ => Q.eqv_refl _))))

theorem norm_fc_le (n : Nat) (t : R) : R.Le (norm (fc n t)) (R.ofQ (mq 2)) := norm_ee_le _

section
variable {m : Nat} {z0 : Cx} {F F' : Cx → Cx} {ωF ωu : Nat → Nat} {BF BF' BS : Nat}
  (hF : HasDerivOnD (DB z0 m) (fun w _ => F w) (fun w _ => F' w) ωF)
  (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b))
  (hF'e : ∀ {a b : Cx}, Eqv a b → Eqv (F' a) (F' b))
  (hBF : ∀ w, DB z0 m w → R.Le (norm (F w)) (R.ofQ (mq BF)))
  (hBF' : ∀ w, DB z0 m w → R.Le (norm (F' w)) (R.ofQ (mq BF')))
  (hFuc : ∀ k z w, DS z0 m z → DS z0 m w → R.Le (norm (z + -w)) (R.ofQ (invSucc (ωu k))) →
    R.Le (norm (F z + -F w)) (R.ofQ (invSucc k)))
  (hFB : ∀ w, DS z0 m w → R.Le (norm (F w)) (R.ofQ (mq BS)))

include hF hFe hF'e hBF hBF' in
/-- The partial sums are small wherever `F = 0` (inside the quarter disk). -/
theorem tsum_small {z : Cx} (hz4 : R.Le (norm (z + -z0)) (R.ofQ (invSucc (4 * m + 3))))
    (h0 : Eqv (F z) (ofR (R.ofQ 0))) (N : Nat) :
    R.Le (norm (esum (fun n => pow (z + -z0) n * tcoef hFuc hFB n) N)) (R.ofQ (cR m BS N + cR m BS N)) := by
  have t := taylor_rep hz4 hF hFe hF'e hBF hBF' hFuc hFB N
  refine R.le_of_eqv_of_le (norm_respects (id_fs_alg (F z) _)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add (R.le_of_eqv_of_le (norm_neg _) t) (R.le_of_eqv (norm_zero_eqv h0)))
      (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (cR m BS N + cR m BS N)) (.const 0))
        (e2 := .const (cR m BS N + cR m BS N)) fun v => by qr2))))

include hF hFe hF'e hBF hBF' in
/-- `‖aₙ εⁿ‖ ≤ 4(2 cR_N)` when `F = 0` on the circle of radius `ε = 1/(M+1)`, `2ε ≤ 1/(4m+4)`. -/
theorem coef_small {M : Nat} (hM : Q.Le (rho M * mq 2) (invSucc (4 * m + 3)))
    (h0 : ∀ t, Eqv (F (cpath z0 (R.ofQ (rho M)) t)) (ofR (R.ofQ 0))) (n N : Nat) (hn : n < N) :
    R.Le (norm (tcoef hFuc hFB n * ofR (R.ofQ (qpw (rho M) n))))
      (R.ofQ ((cR m BS N + cR m BS N) * mq 2 + (cR m BS N + cR m BS N) * mq 2)) := by
  have hε : Q.Le 0 (rho M) := invSucc_nonneg M
  have hc : Q.Le 0 ((cR m BS N + cR m BS N) * mq 2) :=
    Q.mul_nonneg (add_nonneg (cR_nonneg _ _ _) (cR_nonneg _ _ _)) (ofInt_nonneg _)
  refine R.le_of_eqv_of_le (norm_respects (eqv_symm (circ_int (tcoef hFuc hFB) (rho M) n N hn)))
    (int01_bound_q _ hc fun t _ => ?_)
  refine R.le_of_eqv_of_le (norm_respects (circ_series _ z0 _ n t N)) (R.le_trans (norm_mul_le _ _)
    (R.le_trans (rmul_le2 (tsum_small hF hFe hF'e hBF hBF' hFuc hFB (R.le_trans
      (norm_cpath_sub z0 _ hε t) (R.ofQ_le hM)) (h0 t) N) (norm_fc_le n t)
      (R.ofQ_le (add_nonneg (cR_nonneg _ _ _) (cR_nonneg _ _ _))) (norm_nonneg _))
      (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (cR m BS N + cR m BS N)) (.const (mq 2)))
        (e2 := .const ((cR m BS N + cR m BS N) * mq 2)) fun _ => Q.eqv_refl _))))

end

theorem small_bound (m BS k N : Nat) (hN : k ≤ N) :
    R.Le (R.ofQ ((cR m BS N + cR m BS N) * mq 2 + (cR m BS N + cR m BS N) * mq 2))
      (R.ofQ 0 + R.ofQ (ofInt ((4 * (2 * (BS * (2 * (2 * m + 1 + 1)) * (16 * 1))) : Nat) : Int) *
        invSucc k)) := by
  have h := cR_small m BS N
  generalize cR m BS N + cR m BS N = A at h
  generalize 2 * (BS * (2 * (2 * m + 1 + 1)) * (16 * 1)) = K at h ⊢
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (A * mq 2 + A * mq 2))
    (e2 := .mul (.const (mq 4)) (.const A)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den]
      first | iring | (push_cast; iring))) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) (R.ofQ_le (Q.le_trans h
        (Q.mul_le_mul_left' (ofInt_nonneg _) (invSucc_anti hN))))) (R.le_of_eqv (RE.eqv []
          (e1 := .mul (.const (mq 4)) (.const (ofInt (K : Int) * invSucc k)))
          (e2 := .add (.const 0) (.const (ofInt ((4 * K : Nat) : Int) * invSucc k))) fun v => by
            simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc
            simp only [add_num, add_den, mul_num, mul_den, show (0 : Q).num = 0 from rfl,
              show (0 : Q).den = 1 from rfl]; first | iring | (push_cast; iring))))

theorem esum_zero' {f : Nat → Cx} : ∀ {N : Nat}, (∀ k, k < N → Eqv (f k) (ofR (R.ofQ 0))) →
    Eqv (esum f N) (ofR (R.ofQ 0))
  | 0, _ => eqv_refl _
  | N + 1, h => eqv_trans (add_respects (esum_zero' fun k hk => h k (by omega)) (h N (by omega)))
      (eqv_symm (cz_eqv _))

section
variable {m : Nat} {z0 : Cx} {F F' : Cx → Cx} {ωF ωu : Nat → Nat} {BF BF' BS : Nat}
  (hF : HasDerivOnD (DB z0 m) (fun w _ => F w) (fun w _ => F' w) ωF)
  (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b))
  (hF'e : ∀ {a b : Cx}, Eqv a b → Eqv (F' a) (F' b))
  (hBF : ∀ w, DB z0 m w → R.Le (norm (F w)) (R.ofQ (mq BF)))
  (hBF' : ∀ w, DB z0 m w → R.Le (norm (F' w)) (R.ofQ (mq BF')))
  (hFuc : ∀ k z w, DS z0 m z → DS z0 m w → R.Le (norm (z + -w)) (R.ofQ (invSucc (ωu k))) →
    R.Le (norm (F z + -F w)) (R.ofQ (invSucc k)))
  (hFB : ∀ w, DS z0 m w → R.Le (norm (F w)) (R.ofQ (mq BS)))

include hF hFe hF'e hBF hBF' in
/-- **The Taylor coefficients vanish.** -/
theorem coef_zero {M : Nat} (hM : Q.Le (rho M * mq 2) (invSucc (4 * m + 3)))
    (h0 : ∀ t, Eqv (F (cpath z0 (R.ofQ (rho M)) t)) (ofR (R.ofQ 0))) (n : Nat) :
    Eqv (tcoef hFuc hFB n) (ofR (R.ofQ 0)) := by
  have hA : Eqv (tcoef hFuc hFB n * ofR (R.ofQ (qpw (rho M) n))) (ofR (R.ofQ 0)) :=
    eqv_zero_of_norm (R.le_of_le_add_small (c := 4 * (2 * (BS * (2 * (2 * m + 1 + 1)) * (16 * 1))))
      fun k => R.le_trans (coef_small hF hFe hF'e hBF hBF'
      hFuc hFB hM h0 n (n + k + 1) (by omega)) (small_bound m BS k (n + k + 1) (by omega)))
  have hi : Eqv (ofR (R.ofQ (qpw (rho M) n)) * ofR (R.ofQ (qpw (mq (M + 1)) n))) (ofR (R.ofQ 1)) :=
    eqv_trans (fe4_rr_alg _ _) (ofR_respects' (R.eqv_trans (RE.eqv [] (e1 := .mul (.const
      (qpw (rho M) n)) (.const (qpw (mq (M + 1)) n))) (e2 := .const (qpw (mq (M + 1)) n *
        qpw (rho M) n)) fun _ => Q.mul_comm _ _) (R.ofQ_eqv (qpw_inv M n))))
  refine eqv_trans (eqv_symm (mul_one_eqv _)) (eqv_trans (mul_respects (eqv_refl _) (eqv_symm hi))
    (eqv_trans (eqv_symm (mul_assoc _ _ _)) (eqv_trans (mul_respects hA (eqv_refl _))
      (zero_mul_eqv _))))

include hF hFe hF'e hBF hBF' hFuc hFB in
/-- **The identity principle on a disk**: `F = 0` on a small circle around `z₀` gives `F = 0`
on `‖z − z₀‖ ≤ 1/(4m+4)`. -/
theorem ident_zero {M : Nat} (hM : Q.Le (rho M * mq 2) (invSucc (4 * m + 3)))
    (h0 : ∀ t, Eqv (F (cpath z0 (R.ofQ (rho M)) t)) (ofR (R.ofQ 0))) {z : Cx}
    (hz4 : R.Le (norm (z + -z0)) (R.ofQ (invSucc (4 * m + 3)))) :
    Eqv (F z) (ofR (R.ofQ 0)) := by
  have hc := coef_zero hF hFe hF'e hBF hBF' hFuc hFB hM h0
  refine eqv_zero_of_norm (R.le_of_le_add_small (c := 2 * (BS * (2 * (2 * m + 1 + 1)) * (16 * 1)))
    fun k => ?_)
  have t := taylor_rep hz4 hF hFe hF'e hBF hBF' hFuc hFB k
  have ez : Eqv (esum (fun n => pow (z + -z0) n * tcoef hFuc hFB n) k) (ofR (R.ofQ 0)) :=
    esum_zero' fun j _ => eqv_trans (mul_respects (eqv_refl _) (hc j)) (mul_zero_eqv _)
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans (cz_eqv (F z)) (add_respects (eqv_refl _)
    (eqv_trans (eqv_symm (eqv_trans (neg_respects ez) ⟨RE.eqv [] (e1 := .neg (.const 0))
      (e2 := .const 0) fun v => by qr2, RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0)
        fun v => by qr2⟩)) (eqv_refl _))))) (R.le_trans t (R.le_trans (R.ofQ_le (cR_small m BS k))
    (R.le_of_eqv (RE.eqv [] (e1 := .const (ofInt ((2 * (BS * (2 * (2 * m + 1 + 1)) * (16 * 1)) : Nat) : Int)
      * invSucc k)) (e2 := .add (.const 0) (.const (ofInt ((2 * (BS * (2 * (2 * m + 1 + 1)) * (16 * 1)) :
        Nat) : Int) * invSucc k))) fun v => by qr2))))

end

end Cx

end TDLean.Constructive
