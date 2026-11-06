/-
  TDLean.PureReal.CIdentity -- **H78: the identity principle on a disk, with no axioms at all** (the parts of
  `TDLean.Constructive.CxIdentity` the RH chain uses): a function with a uniform complex derivative on the disk
  `n1 (w − z₀) ≤ 4ρ` which vanishes on a small circle around `z₀` vanishes on `n1 (z − z₀) ≤ ρ/4` (**`C.ident_zero`**).
  Its Taylor coefficients `aₙ` satisfy `aₙ εⁿ = ∫₀¹ S_N(εe(t)) e(−nt) dt` (orthogonality, `C.circ_int`) for the partial
  sums `S_N`, which are uniformly within `2cR_N → 0` of `F = 0` on the circle (`C.tsum_small`); so every `aₙ = 0`
  (`C.coef_zero`).

  Guards: `TDLean/Audit/PureRealWave118.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CFE4
import TDLean.PureReal.CTaylorRep

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

def id_term_algL : CE := (.mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.var 3))
def id_term_algR : CE := (.mul (.mul (.var 2) (.var 0)) (.mul (.var 1) (.var 3)))

theorem id_term_alg (P E a Cc : C) : Eqv (((P * E) * a) * Cc) ((a * P) * (E * Cc)) := by
  have e : Eqv (id_term_algL.toC [P, E, a, Cc]) (id_term_algR.toC [P, E, a, Cc]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def id_cp_algL : CE := (.add (.add (.var 0) (.mul (.var 1) (.var 2))) (.neg (.var 0)))
def id_cp_algR : CE := (.mul (.var 1) (.var 2))

theorem id_cp_alg (z0 r e : C) : Eqv ((z0 + (r * e)) + (-z0)) (r * e) := by
  have e : Eqv (id_cp_algL.toC [z0, r, e]) (id_cp_algR.toC [z0, r, e]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def id_fs_algL : CE := (.var 1)
def id_fs_algR : CE := (.add (.neg (.add (.var 0) (.neg (.var 1)))) (.var 0))

theorem id_fs_alg (F S : C) : Eqv S ((-((F + (-S)))) + F) := by
  have e : Eqv (id_fs_algL.toC [F, S]) (id_fs_algR.toC [F, S]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

/-- `Σ_{k<N} cₖ [k = n] = cₙ` for `n < N`. -/
theorem esum_pick (c : Nat → C) (n : Nat) : ∀ N, n < N →
    Eqv (esum (fun k => c k * (if k = n then ofR (R.ofQ 1) else ofR (R.ofQ 0))) N) (c n)
  | 0, h => absurd h (Nat.not_lt_zero _)
  | N + 1, h => by
    change Eqv (esum _ N + c N * (if N = n then ofR (R.ofQ 1) else ofR (R.ofQ 0))) _
    cases Nat.decEq N n with
    | isTrue hN =>
      subst hN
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
            rw [if_neg (Nat.ne_of_lt (Nat.lt_of_succ_le hM))]
            exact eqv_trans (add_respects (ih (Nat.le_of_succ_le hM)) (mul_zero_eqv _))
              (eqv_symm (cz_eqv _))
        exact this N (Nat.le_refl _)
      exact eqv_trans (add_respects z (mul_one_eqv _)) (eqv_trans (add_comm' _ _)
        (eqv_symm (cz_eqv _)))
    | isFalse hN =>
      rw [if_neg hN]
      exact eqv_trans (add_respects (esum_pick c n N (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h)
        (fun e => hN e.symm))) (mul_zero_eqv _)) (eqv_symm (cz_eqv _))

/-- The partial Taylor sum on the circle of radius `ε`, against `e(−nt)`. -/
theorem circ_series (a : Nat → C) (z0 : C) (ε : Q) (n : Nat) (t : R) (N : Nat) :
    Eqv (esum (fun k => (a k * ofR (R.ofQ (qpw ε k))) * (fe k t * fc n t)) N)
      (esum (fun k => pow (cpath z0 (R.ofQ ε) t + -z0) k * a k) N * fc n t) := by
  refine eqv_trans (esum_respects' fun k _ => ?_) (esum_mul_right _ _ N)
  exact eqv_symm (eqv_trans (mul_respects (mul_respects (eqv_trans (pow_respects
    (id_cp_alg z0 _ _) k) (eqv_trans (pow_mul _ _ k) (mul_respects (pow_ofQ ε k) (pow_ee t k))))
      (eqv_refl _)) (eqv_refl _)) (id_term_alg _ _ _ _))

/-- **Orthogonality picks the `n`-th coefficient**: `∫₀¹ Σ_{k<N} aₖεᵏ e(kt)e(−nt) dt = aₙεⁿ`. -/
theorem circ_int (a : Nat → C) (ε : Q) (n N : Nat) (hn : n < N) :
    Eqv (int01 _ (uc_esum (fun k => uci_cmul (a k * ofR (R.ofQ (qpw ε k))) (fefc_uc k n)) N))
      (a n * ofR (R.ofQ (qpw ε n))) := by
  refine eqv_trans (int01_esum (fun k => uci_cmul (a k * ofR (R.ofQ (qpw ε k))) (fefc_uc k n)) N)
    (eqv_trans (esum_respects' fun k _ => eqv_trans
    (int01_cmul _ (fefc_uc k n) (uci_cmul (a k * ofR (R.ofQ (qpw ε k))) (fefc_uc k n))) (mul_respects (eqv_refl _) (ortho k n (fefc_uc k n))))
    (esum_pick (fun k => a k * ofR (R.ofQ (qpw ε k))) n N hn))

theorem norm_cpath_sub (z0 : C) (ε : Q) (hε : Q.Le 0 ε) (t : R) :
    R.Le (n1 (cpath z0 (R.ofQ ε) t + -z0)) (R.ofQ (ε * qn 2)) :=
  R.le_of_eqv_of_le (n1_respects (id_cp_alg _ _ _)) (R.le_trans (n1_mul_le_ofQ
    (R.le_of_eqv_of_le (n1_ofR _) (R.le_of_eqv (R.abs_of_nonneg' (R.ofQ_le hε)))))
    (R.le_trans (R.mul_le_mul_ofQ hε (n1_ee_le t)) (R.le_of_eqv (R.ofQ_mulE _ _))))

theorem norm_fc_le (n : Nat) (t : R) : R.Le (n1 (fc n t)) (R.ofQ (qn 2)) := n1_ee_le _

theorem qadd0 (x : Q) : R.Eqv (R.ofQ x + R.ofQ 0) (R.ofQ x) :=
  RE.eqv [] (e1 := .add (.const x) (.const 0)) (e2 := .const x) fun _ => by
    show Q.Eqv (x + 0) x
    generalize x = y; pring

section
variable {m : Nat} {z0 : C} {F F' : C → C} {ωF ωu : Nat → Nat} {BF BF' BS : Nat}
  (hF : HasDerivOnD (DB z0 m) (fun w _ => F w) (fun w _ => F' w) ωF)
  (hFe : ∀ {a b : C}, Eqv a b → Eqv (F a) (F b))
  (hF'e : ∀ {a b : C}, Eqv a b → Eqv (F' a) (F' b))
  (hBF : ∀ w, DB z0 m w → R.Le (n1 (F w)) (R.ofQ (qn BF)))
  (hBF' : ∀ w, DB z0 m w → R.Le (n1 (F' w)) (R.ofQ (qn BF')))
  (hFuc : ∀ k z w, DS z0 m z → DS z0 m w → R.Le (n1 (z + -w)) (R.ofQ (invSucc (ωu k))) →
    R.Le (n1 (F z + -F w)) (R.ofQ (invSucc k)))
  (hFB : ∀ w, DS z0 m w → R.Le (n1 (F w)) (R.ofQ (qn BS)))

include hF hFe hF'e hBF hBF' in
/-- The partial sums are small wherever `F = 0` (inside the quarter disk). -/
theorem tsum_small {z : C} (hz4 : R.Le (n1 (z + -z0)) (R.ofQ (invSucc (4 * m + 3))))
    (h0 : Eqv (F z) (ofR (R.ofQ 0))) (N : Nat) :
    R.Le (n1 (esum (fun n => pow (z + -z0) n * tcoef hFuc hFB n) N)) (R.ofQ (cR m BS N + cR m BS N)) := by
  have t := taylor_rep hz4 hF hFe hF'e hBF hBF' hFuc hFB N
  exact R.le_of_eqv_of_le (n1_respects (id_fs_alg (F z) _)) (R.le_trans (n1_add_le _ _)
    (R.le_trans (R.add_le_add (R.le_of_eqv_of_le (n1_neg _) t) (R.le_of_eqv (n1_zero_eqv h0)))
      (R.le_of_eqv (qadd0 _))))

include hF hFe hF'e hBF hBF' in
/-- `n1 (aₙ εⁿ) ≤ 4(2 cR_N)` when `F = 0` on the circle of radius `ε = 1/(M+1)`, `2ε ≤ 1/(4m+4)`. -/
theorem coef_small {M : Nat} (hM : Q.Le (rho M * qn 2) (invSucc (4 * m + 3)))
    (h0 : ∀ t, Eqv (F (cpath z0 (R.ofQ (rho M)) t)) (ofR (R.ofQ 0))) (n N : Nat) (hn : n < N) :
    R.Le (n1 (tcoef hFuc hFB n * ofR (R.ofQ (qpw (rho M) n))))
      (R.ofQ ((cR m BS N + cR m BS N) * qn 2 + (cR m BS N + cR m BS N) * qn 2)) := by
  have hε : Q.Le 0 (rho M) := Q.invSucc_nonneg M
  have hc : Q.Le 0 ((cR m BS N + cR m BS N) * qn 2) :=
    Q.mul_nonneg (Q.add_nonneg (cR_nonneg _ _ _) (cR_nonneg _ _ _)) (Q.ofNat_nonneg _)
  refine R.le_of_eqv_of_le (n1_respects (eqv_symm (circ_int (tcoef hFuc hFB) (rho M) n N hn)))
    (int01_bound_q _ hc fun t _ => ?_)
  exact R.le_of_eqv_of_le (n1_respects (circ_series _ z0 _ n t N)) (R.le_trans (n1_mul_le _ _)
    (R.le_trans (rmul_le2 (tsum_small hF hFe hF'e hBF hBF' hFuc hFB (R.le_trans
      (norm_cpath_sub z0 _ hε t) (R.ofQ_le hM)) (h0 t) N) (norm_fc_le n t)
      (R.ofQ_le (Q.add_nonneg (cR_nonneg _ _ _) (cR_nonneg _ _ _))) (n1_nonneg _))
      (R.le_of_eqv (R.ofQ_mulE _ _))))

end

theorem small_c (A : Q) : R.Eqv (R.ofQ (A * qn 2 + A * qn 2)) (R.ofQ (qn 4) * R.ofQ A) :=
  RE.eqv [] (e1 := .const (A * qn 2 + A * qn 2)) (e2 := .mul (.const (qn 4)) (.const A)) fun _ => by
    show Q.Eqv (A * qn 2 + A * qn 2) (qn 4 * A)
    generalize A = y; pring

theorem small_c2 (K k : Nat) : R.Eqv (R.ofQ (qn 4) * R.ofQ (qn K * invSucc k))
    (R.ofQ 0 + R.ofQ (qn (4 * K) * invSucc k)) :=
  RE.eqv [] (e1 := .mul (.const (qn 4)) (.const (qn K * invSucc k)))
    (e2 := .add (.const 0) (.const (qn (4 * K) * invSucc k))) fun _ => by
      show Q.Eqv (qn 4 * (qn K * invSucc k)) (0 + qn (4 * K) * invSucc k)
      generalize invSucc k = y; pring

theorem small_bound (m BS k N : Nat) (hN : k ≤ N) :
    R.Le (R.ofQ ((cR m BS N + cR m BS N) * qn 2 + (cR m BS N + cR m BS N) * qn 2))
      (R.ofQ 0 + R.ofQ (qn (4 * (2 * (BS * (2 * (2 * m + 1 + 1)) * (16 * 1)))) * invSucc k)) := by
  have h := cR_small m BS N
  generalize cR m BS N + cR m BS N = A at h
  generalize 2 * (BS * (2 * (2 * m + 1 + 1)) * (16 * 1)) = K at h ⊢
  exact R.le_trans (R.le_of_eqv (small_c A)) (R.le_trans (R.mul_le_mul_ofQ (Q.ofNat_nonneg _)
    (R.ofQ_le (Q.le_trans h (Q.mul_le_mul_left' (Q.ofNat_nonneg _) (Q.invSucc_anti hN)))))
    (R.le_of_eqv (small_c2 K k)))

theorem esum_zero' {f : Nat → C} : ∀ {N : Nat}, (∀ k, k < N → Eqv (f k) (ofR (R.ofQ 0))) →
    Eqv (esum f N) (ofR (R.ofQ 0))
  | 0, _ => eqv_refl _
  | N + 1, h => eqv_trans (add_respects (esum_zero' fun k hk => h k (Nat.lt_succ_of_lt hk))
      (h N (Nat.lt_succ_self N))) (eqv_symm (cz_eqv _))

theorem zadd_q (x : Q) : R.Eqv (R.ofQ x) (R.ofQ 0 + R.ofQ x) :=
  RE.eqv [] (e1 := .const x) (e2 := .add (.const 0) (.const x)) fun _ => by
    show Q.Eqv x (0 + x)
    generalize x = y; pring

section
variable {m : Nat} {z0 : C} {F F' : C → C} {ωF ωu : Nat → Nat} {BF BF' BS : Nat}
  (hF : HasDerivOnD (DB z0 m) (fun w _ => F w) (fun w _ => F' w) ωF)
  (hFe : ∀ {a b : C}, Eqv a b → Eqv (F a) (F b))
  (hF'e : ∀ {a b : C}, Eqv a b → Eqv (F' a) (F' b))
  (hBF : ∀ w, DB z0 m w → R.Le (n1 (F w)) (R.ofQ (qn BF)))
  (hBF' : ∀ w, DB z0 m w → R.Le (n1 (F' w)) (R.ofQ (qn BF')))
  (hFuc : ∀ k z w, DS z0 m z → DS z0 m w → R.Le (n1 (z + -w)) (R.ofQ (invSucc (ωu k))) →
    R.Le (n1 (F z + -F w)) (R.ofQ (invSucc k)))
  (hFB : ∀ w, DS z0 m w → R.Le (n1 (F w)) (R.ofQ (qn BS)))

include hF hFe hF'e hBF hBF' in
/-- **The Taylor coefficients vanish.** -/
theorem coef_zero {M : Nat} (hM : Q.Le (rho M * qn 2) (invSucc (4 * m + 3)))
    (h0 : ∀ t, Eqv (F (cpath z0 (R.ofQ (rho M)) t)) (ofR (R.ofQ 0))) (n : Nat) :
    Eqv (tcoef hFuc hFB n) (ofR (R.ofQ 0)) := by
  have hA : Eqv (tcoef hFuc hFB n * ofR (R.ofQ (qpw (rho M) n))) (ofR (R.ofQ 0)) :=
    eqv_zero_of_n1 (R.le_of_le_add_small (c := 4 * (2 * (BS * (2 * (2 * m + 1 + 1)) * (16 * 1))))
      fun k => R.le_trans (coef_small hF hFe hF'e hBF hBF'
      hFuc hFB hM h0 n (n + k + 1) (Nat.lt_succ_of_le (Nat.le_add_right n k)))
        (small_bound m BS k (n + k + 1) (Nat.le_succ_of_le (Nat.le_add_left k n))))
  have hi : Eqv (ofR (R.ofQ (qpw (rho M) n)) * ofR (R.ofQ (qpw (qn (M + 1)) n))) (ofR (R.ofQ 1)) :=
    eqv_trans (ofR_mul _ _) (ofR_respects' (R.eqv_trans (R.ofQ_mulE _ _)
      (R.ofQ_eqv (Q.eqv_trans' (Q.mul_comm _ _) (qpw_inv M n)))))
  exact eqv_trans (eqv_symm (mul_one_eqv _)) (eqv_trans (mul_respects (eqv_refl _) (eqv_symm hi))
    (eqv_trans (eqv_symm (mul_assoc _ _ _)) (eqv_trans (mul_respects hA (eqv_refl _))
      (zero_mul_eqv _))))

include hF hFe hF'e hBF hBF' hFuc hFB in
/-- **The identity principle on a disk**: `F = 0` on a small circle around `z₀` gives `F = 0`
on `n1 (z − z₀) ≤ 1/(4m+4)`. -/
theorem ident_zero {M : Nat} (hM : Q.Le (rho M * qn 2) (invSucc (4 * m + 3)))
    (h0 : ∀ t, Eqv (F (cpath z0 (R.ofQ (rho M)) t)) (ofR (R.ofQ 0))) {z : C}
    (hz4 : R.Le (n1 (z + -z0)) (R.ofQ (invSucc (4 * m + 3)))) :
    Eqv (F z) (ofR (R.ofQ 0)) := by
  have hc := coef_zero hF hFe hF'e hBF hBF' hFuc hFB hM h0
  refine eqv_zero_of_n1 (R.le_of_le_add_small (c := 2 * (BS * (2 * (2 * m + 1 + 1)) * (16 * 1)))
    fun k => ?_)
  have t := taylor_rep hz4 hF hFe hF'e hBF hBF' hFuc hFB k
  have ez : Eqv (esum (fun n => pow (z + -z0) n * tcoef hFuc hFB n) k) (ofR (R.ofQ 0)) :=
    esum_zero' fun j _ => eqv_trans (mul_respects (eqv_refl _) (hc j)) (mul_zero_eqv _)
  exact R.le_of_eqv_of_le (n1_respects (eqv_trans (cz_eqv (F z)) (add_respects (eqv_refl _)
    (eqv_symm (eqv_trans (neg_respects ez) neg_zero_eqv))))) (R.le_trans t (R.le_trans
      (R.ofQ_le (cR_small m BS k)) (R.le_of_eqv (zadd_q _))))

end

end C

end TDLean.PureReal
