/-
  TDLean.Constructive.CxHoloDeriv -- **the derivative of a holomorphic function is holomorphic**,
  with explicit data and moduli.

  For `F` with a uniform complex derivative `F'` on `‖w − z₀‖ ≤ 4ρ`, `ρ = 1/(m+1)`:
  * the Taylor coefficients satisfy `‖aₙ‖ ρⁿ ≤ 4B` (`Cx.tcoef_rho`), so `S(u) = Σ aₙ uⁿ` is a power
    series of radius `ρ` (`Cx.Ssum`, from `Cx.psumRho`);
  * **`F(z) = S(z − z₀)`** for `‖z − z₀‖ ≤ ρ/4` (`Cx.F_eq_S`), by `Cx.taylor_rep`;
  * **`F'(z) = S'(z − z₀)`** for `‖z − z₀‖ ≤ ρ/8` (`Cx.Fd_eq_Sd`), by uniqueness of derivatives;
  * **`F'` has a derivative** on `‖z − z₀‖ ≤ ρ/8`, namely `S''(z − z₀)`, with an explicit modulus
    (`Cx.holo_deriv`), since `S'` is again a power series (`Cx.psumRho_hasDeriv`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxTaylorRep
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Coefficient bounds -/

theorem qpw_respects {a b : Q} (h : Q.Eqv a b) : ∀ n, Q.Eqv (qpw a n) (qpw b n)
  | 0 => Q.eqv_refl _
  | n + 1 => Q.mul_respects (qpw_respects h n) h

theorem qpw_inv (m n : Nat) : Q.Eqv (qpw (mq (m + 1)) n * qpw (rho m) n) 1 := by
  have h : Q.Eqv (mq (m + 1) * rho m) 1 := by
    unfold Q.Eqv rho; simp only [mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul,
      show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)
  exact Q.eqv_trans (Q.eqv_symm (qpw_mul _ _ n)) (Q.eqv_trans (qpw_respects h n) (qpw_one n))

section
variable {F F' : Cx → Cx} {z0 : Cx} {m : Nat} {ωF ωu : Nat → Nat} {BF BF' BS : Nat}
  (hFuc : ∀ k z w, DS z0 m z → DS z0 m w → R.Le (norm (z + -w)) (R.ofQ (invSucc (ωu k))) →
    R.Le (norm (F z + -F w)) (R.ofQ (invSucc k)))
  (hFB : ∀ w, DS z0 m w → R.Le (norm (F w)) (R.ofQ (mq BS)))

include hFuc hFB in
theorem tcoef_bound (n : Nat) :
    R.Le (norm (tcoef hFuc hFB n)) (R.ofQ (qpw (mq (m + 1)) n * mq (2 * (BS * 2)))) := by
  unfold tcoef
  have hq := qpw_nonneg' (ofInt_nonneg (m + 1)) n
  refine R.le_of_eqv_of_le (norm_ofR_mul _ _) (R.le_trans (R.mul_le_mul_nonneg (R.le_of_eqv
    (R.abs_of_nonneg (R.ofQ_le hq))) (norm_nonneg _)) (R.le_trans (R.mul_le_mul_left'
      (R.ofQ_le hq) (int01_bound _ (fun t _ => R.le_trans (norm_mul_le_of (hFB _ (circ_mem z0 m t)))
        (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) (norm_ee_le _)) (R.le_of_eqv (RE.eqv []
          (e1 := .mul (.const (mq BS)) (.const (mq 2))) (e2 := .const (mq (BS * 2)))
          fun v => by qr2)))))) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (qpw (mq (m + 1)) n)) (.const (mq (2 * (BS * 2)))))
      (e2 := .const (qpw (mq (m + 1)) n * mq (2 * (BS * 2)))) fun _ => Q.eqv_refl _))))

include hFuc hFB in
/-- **`‖aₙ‖ ρⁿ ≤ 4B`.** -/
theorem tcoef_rho : RhoCoeffs (tcoef hFuc hFB) (2 * (BS * 2)) (rho m) := fun n =>
  R.le_trans (R.mul_le_mul_nonneg (tcoef_bound hFuc hFB n) (R.ofQ_le (qpw_nonneg'
    (invSucc_nonneg m) n))) (R.le_of_eqv (R.eqv_trans (RE.eqv []
      (e1 := .mul (.const (qpw (mq (m + 1)) n * mq (2 * (BS * 2)))) (.const (qpw (rho m) n)))
      (e2 := .const ((qpw (mq (m + 1)) n * qpw (rho m) n) * mq (2 * (BS * 2)))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, Int.natCast_mul]; iring)
      (R.ofQ_eqv (Q.eqv_trans (Q.mul_respects (qpw_inv m n) (Q.eqv_refl _)) (one_mul' _)))))

end

theorem esum_psumN (a : Nat → Cx) (z : Cx) : ∀ N,
    Eqv (esum (fun n => pow z n * a n) (N + 1)) (psumN a z N)
  | 0 => eqv_trans (zero_add' _) (mul_comm _ _)
  | N + 1 => add_respects (esum_psumN a z N) (mul_comm _ _)

/-! ## `F = S` -/

theorem hu4 {m : Nat} {u : Cx} (h : R.Le (norm u) (R.ofQ (invSucc (4 * m + 3)))) :
    R.Le (norm u) (R.ofQ (rho m * rad 1)) := by
  have hq : Q.Le (invSucc (4 * m + 3)) (rho m * rad 1) := by
    unfold Q.Le rho rad; simp only [mul_num, mul_den, invSucc]; push_cast; omega
  exact R.le_trans h (R.ofQ_le hq)

/-- **The Taylor series** `S(u) = Σ aₙ uⁿ` on `‖u‖ ≤ ρ/2`. -/
abbrev Ssum {F : Cx → Cx} {z0 : Cx} {m : Nat} {ωu : Nat → Nat} {BS : Nat}
    (hFuc : ∀ k z w, DS z0 m z → DS z0 m w → R.Le (norm (z + -w)) (R.ofQ (invSucc (ωu k))) →
      R.Le (norm (F z + -F w)) (R.ofQ (invSucc k)))
    (hFB : ∀ w, DS z0 m w → R.Le (norm (F w)) (R.ofQ (mq BS))) (u : Cx)
    (hu : R.Le (norm u) (R.ofQ (rho m * rad 1))) : Cx :=
  psumRho (tcoef hFuc hFB) (2 * (BS * 2)) (rho m) (invSucc_nonneg m) (tcoef_rho hFuc hFB) 1 u hu

section
variable {F F' : Cx → Cx} {z0 : Cx} {m : Nat} {ωF ωu : Nat → Nat} {BF BF' BS : Nat}
  (hF : HasDerivOnD (DB z0 m) (fun w _ => F w) (fun w _ => F' w) ωF)
  (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b))
  (hF'e : ∀ {a b : Cx}, Eqv a b → Eqv (F' a) (F' b))
  (hBF : ∀ w, DB z0 m w → R.Le (norm (F w)) (R.ofQ (mq BF)))
  (hBF' : ∀ w, DB z0 m w → R.Le (norm (F' w)) (R.ofQ (mq BF')))
  (hFuc : ∀ k z w, DS z0 m z → DS z0 m w → R.Le (norm (z + -w)) (R.ofQ (invSucc (ωu k))) →
    R.Le (norm (F z + -F w)) (R.ofQ (invSucc k)))
  (hFB : ∀ w, DS z0 m w → R.Le (norm (F w)) (R.ofQ (mq BS)))

include hF hFe hF'e hBF hBF' in
/-- **`F(z) = S(z − z₀)`** for `‖z − z₀‖ ≤ ρ/4`. -/
theorem F_eq_S {z : Cx} (hz4 : R.Le (norm (z + -z0)) (R.ofQ (invSucc (4 * m + 3)))) :
    Eqv (F z) (Ssum hFuc hFB (z + -z0) (hu4 hz4)) := by
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := 3) fun k => ?_)
  obtain ⟨N, hN⟩ : ∃ N, N = radμ (2 * (BS * 2)) 1 k +
      2 * (BS * (2 * (2 * m + 1 + 1)) * (16 * 1)) * (k + 1) := ⟨_, rfl⟩
  have t := taylor_rep hz4 hF hFe hF'e hBF hBF' hFuc hFB (N + 1)
  have t' := R.le_trans t (R.ofQ_le (Q.le_trans (cR_small m BS (N + 1)) (ofInt_mul_invSucc_le
    (S := 2 * (BS * (2 * (2 * m + 1 + 1)) * (16 * 1))) (m := k) (p := N + 1) (by omega))))
  have p := psumRho_spec (invSucc_nonneg m) (tcoef_rho hFuc hFB) (hu4 hz4) k N (by omega)
  have e := esum_psumN (tcoef hFuc hFB) (z + -z0) N
  refine R.le_of_eqv_of_le (norm_respects (sub_split_eqv _ (psumN (tcoef hFuc hFB) (z + -z0) N) _))
    (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_of_eqv_of_le (norm_respects
      (add_respects (eqv_refl _) (neg_respects (eqv_symm e)))) t') p) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.const (invSucc k)) (.const (invSucc k + invSucc k)))
    (e2 := .add (.const 0) (.const (ofInt ((3 : Nat) : Int) * invSucc k))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, ofInt,
        invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)

theorem hz48 {m : Nat} {u : Cx} (h : R.Le (norm u) (R.ofQ (invSucc (8 * m + 7)))) :
    R.Le (norm u) (R.ofQ (invSucc (4 * m + 3))) :=
  R.le_trans h (R.ofQ_le (invSucc_anti (by omega)))

theorem shift8 {m : Nat} {z0 z : Cx} (hz : R.Le (norm (z + -z0)) (R.ofQ (invSucc (8 * m + 7))))
    {M : Nat} (hM : 8 * m + 7 ≤ M) :
    R.Le (norm ((z + ofR (R.ofQ (invSucc M))) + -z0)) (R.ofQ (invSucc (4 * m + 3))) := by
  have hn : R.Le (norm (ofR (R.ofQ (invSucc M)))) (R.ofQ (invSucc (8 * m + 7))) :=
    R.le_trans (R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le
      (invSucc_nonneg M))))) (R.ofQ_le (invSucc_anti hM))
  exact R.le_of_eqv_of_le (norm_respects (sh_alg _ _ _)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add hz hn) (R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le (Q.le_of_eqv
      (by have := invSucc_double (4 * m + 3); rwa [show 2 * (4 * m + 3) + 1 = 8 * m + 7 by omega]
            at this))))))

theorem DB_of_small {m : Nat} {z0 z : Cx}
    (hz : R.Le (norm (z + -z0)) (R.ofQ (invSucc (4 * m + 3)))) :
    DB z0 m z :=
  DS_sub z0 m (R.le_trans hz (R.ofQ_le (by
    unfold Q.Le rho; simp only [mul_num, mul_den, invSucc, mq, ofInt]; push_cast; omega)))

include hF hFe hF'e hBF hBF' in
/-- **`F'(z) = S'(z − z₀)`** for `‖z − z₀‖ ≤ ρ/8`. -/
theorem Fd_eq_Sd {z : Cx} (hz8 : R.Le (norm (z + -z0)) (R.ofQ (invSucc (8 * m + 7)))) :
    Eqv (F' z) (psumRhoD (invSucc_nonneg m) (Q.le_refl (invSucc m)) (tcoef_rho hFuc hFB) 1
      (z + -z0) (hu4 (hz48 hz8))) := by
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := 2) fun k => ?_)
  obtain ⟨M, hM⟩ : ∃ M, M = ωF k + dC (2 * (BS * 2)) m 1 * (k + 1) + (8 * m + 7) := ⟨_, rfl⟩
  have hn : R.Le (norm (ofR (R.ofQ (invSucc M)))) (R.ofQ (invSucc M)) :=
    R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg M))))
  have hzh := shift8 hz8 (M := M) (by omega)
  have hA := hF k z _ (DB_of_small (hz48 hz8)) (DB_of_small hzh)
    (R.le_trans hn (R.ofQ_le (invSucc_anti (by omega))))
  have huh : R.Le (norm ((z + -z0) + ofR (R.ofQ (invSucc M)))) (R.ofQ (rho m * rad 1)) :=
    R.le_of_eqv_of_le (norm_respects (eqv_symm (sh_alg _ _ _))) (hu4 hzh)
  have hS := psumRho_hasDeriv (invSucc_nonneg m) (Q.le_refl (invSucc m)) (tcoef_rho hFuc hFB) 1 k
    (z + -z0) _ (hu4 (hz48 hz8)) huh (R.le_trans hn (R.ofQ_le (invSucc_anti
      (show dC (2 * (BS * 2)) m 1 * (k + 1) ≤ M by omega))))
  have e1 : Eqv (F (z + ofR (R.ofQ (invSucc M)))) (Ssum hFuc hFB ((z + -z0) +
      ofR (R.ofQ (invSucc M))) huh) :=
    eqv_trans (F_eq_S hF hFe hF'e hBF hBF' hFuc hFB hzh)
      (psumRho_respects _ _ _ _ (sh_alg _ _ _))
  have e0 := F_eq_S hF hFe hF'e hBF hBF' hFuc hFB (hz48 hz8)
  exact R.le_trans (deriv_unique_core hA hS e1 e0) (R.le_of_eqv (RE.eqv []
    (e1 := .const (invSucc k + invSucc k))
    (e2 := .add (.const 0) (.const (ofInt ((2 : Nat) : Int) * invSucc k))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, ofInt,
        invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)))

end

/-- The disk `‖z − z₀‖ ≤ ρ/8`. -/
abbrev D8 (z0 : Cx) (m : Nat) (z : Cx) : Prop := R.Le (norm (z + -z0)) (R.ofQ (invSucc (8 * m + 7)))

theorem hj2 (m : Nat) : Q.Le (invSucc (2 * m + 1)) (rho m * rad (2 * 1 + 1)) := by
  unfold Q.Le rho rad; simp only [mul_num, mul_den, invSucc]; push_cast; omega

theorem h8d {m : Nat} {u : Cx} (h : R.Le (norm u) (R.ofQ (invSucc (8 * m + 7)))) :
    R.Le (norm u) (R.ofQ (rho m * rad (2 * 1 + 1) * rad (2 * 1))) := by
  have hq : Q.Le (invSucc (8 * m + 7)) (rho m * rad (2 * 1 + 1) * rad (2 * 1)) := by
    unfold Q.Le rho rad; simp only [mul_num, mul_den, invSucc]; push_cast; omega
  exact R.le_trans h (R.ofQ_le hq)

/-- `F''(z) = S''(z − z₀)`. -/
abbrev Sdd {F : Cx → Cx} {z0 : Cx} {m : Nat} {ωu : Nat → Nat} {BS : Nat}
    (hFuc : ∀ k z w, DS z0 m z → DS z0 m w → R.Le (norm (z + -w)) (R.ofQ (invSucc (ωu k))) →
      R.Le (norm (F z + -F w)) (R.ofQ (invSucc k)))
    (hFB : ∀ w, DS z0 m w → R.Le (norm (F w)) (R.ofQ (mq BS))) (z : Cx) (hz : D8 z0 m z) : Cx :=
  psumRhoD (rho_d_nonneg (invSucc_nonneg m) 1) (hj2 m)
    (dCoeffs_rho (invSucc_nonneg m) (Q.le_refl (invSucc m)) (tcoef_rho hFuc hFB) 1) (2 * 1)
    (z + -z0) (h8d hz)

section
variable {F F' : Cx → Cx} {z0 : Cx} {m : Nat} {ωF ωu : Nat → Nat} {BF BF' BS : Nat}
  (hF : HasDerivOnD (DB z0 m) (fun w _ => F w) (fun w _ => F' w) ωF)
  (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b))
  (hF'e : ∀ {a b : Cx}, Eqv a b → Eqv (F' a) (F' b))
  (hBF : ∀ w, DB z0 m w → R.Le (norm (F w)) (R.ofQ (mq BF)))
  (hBF' : ∀ w, DB z0 m w → R.Le (norm (F' w)) (R.ofQ (mq BF')))
  (hFuc : ∀ k z w, DS z0 m z → DS z0 m w → R.Le (norm (z + -w)) (R.ofQ (invSucc (ωu k))) →
    R.Le (norm (F z + -F w)) (R.ofQ (invSucc k)))
  (hFB : ∀ w, DS z0 m w → R.Le (norm (F w)) (R.ofQ (mq BS)))

include hF hFe hF'e hBF hBF' in
/-- **The derivative of a holomorphic function is holomorphic**: `F'` has the derivative
  `S''(z − z₀)` on `‖z − z₀‖ ≤ ρ/8`, with an explicit modulus. -/
theorem holo_deriv :
    HasDerivOnD (D8 z0 m) (fun z _ => F' z) (fun z hz => Sdd hFuc hFB z hz)
      (fun k => dC (2 * (BS * 2) * (m + 1) * (2 * 1 + 2)) (2 * m + 1) (2 * 1) * (k + 1)) := by
  intro k z h hz hzh hh
  have hmem : R.Le (norm ((z + -z0) + h)) (R.ofQ (rho m * rad (2 * 1 + 1) * rad (2 * 1))) :=
    R.le_of_eqv_of_le (norm_respects (eqv_symm (sh_alg _ _ _))) (h8d hzh)
  have hS := psumRho_hasDeriv (rho_d_nonneg (invSucc_nonneg m) 1) (hj2 m)
    (dCoeffs_rho (invSucc_nonneg m) (Q.le_refl (invSucc m)) (tcoef_rho hFuc hFB) 1) (2 * 1) k
    (z + -z0) h (h8d hz) hmem hh
  have e1 := eqv_trans (Fd_eq_Sd hF hFe hF'e hBF hBF' hFuc hFB hzh)
    (psumRho_respects (m' := 2 * 1) _ _ _ hmem (sh_alg z h z0))
  have e0 := Fd_eq_Sd hF hFe hF'e hBF hBF' hFuc hFB hz
  exact R.le_of_eqv_of_le (norm_respects (add_respects (add_respects e1 (neg_respects e0))
    (eqv_refl _))) hS

end

end Cx

end TDLean.Constructive
