/-
  TDLean.PureReal.CHoloDeriv -- **H23: holomorphic functions are power series on a quarter disk, with no axioms at
  all** (the parts of `TDLean.Constructive.CxHoloDeriv` the RH chain uses).

  For `F` with a uniform complex derivative `F'` on `n1 (w − z₀) ≤ 4ρ`, `ρ = 1/(m+1)`:
  * the Taylor coefficients satisfy `n1 aₙ ρⁿ ≤ 4B` (`C.tcoef_rho`), so `S(u) = Σ aₙ uⁿ` is a power series of radius
    `ρ` (`C.Ssum`, from `C.psumRho`);
  * **`F(z) = S(z − z₀)`** for `n1 (z − z₀) ≤ ρ/4` (`C.F_eq_S`), by `C.taylor_rep`.

  Guards: `TDLean/Audit/PureRealWave61.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CTaylorRep

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-! ### Coefficient bounds -/

theorem qpw_respects {a b : Q} (h : Q.Eqv a b) : ∀ n, Q.Eqv (qpw a n) (qpw b n)
  | 0 => Q.eqv_refl' _
  | n + 1 => Q.mul_respects (qpw_respects h n) h

theorem qpw_inv (m n : Nat) : Q.Eqv (qpw (qn (m + 1)) n * qpw (rho m) n) 1 := by
  have h : Q.Eqv (qn (m + 1) * rho m) 1 := show Q.Eqv (qn (m + 1) * invSucc m) 1 by pring
  exact Q.eqv_trans' (Q.eqv_symm' (qpw_mul _ _ n)) (Q.eqv_trans' (qpw_respects h n) (qpw_one n))

section
variable {F : C → C} {z0 : C} {m : Nat} {ωu : Nat → Nat} {BS : Nat}
  (hFuc : ∀ k z w, DS z0 m z → DS z0 m w → R.Le (n1 (z + -w)) (R.ofQ (invSucc (ωu k))) → R.Le (n1 (F z + -F w)) (R.ofQ (invSucc k)))
  (hFB : ∀ w, DS z0 m w → R.Le (n1 (F w)) (R.ofQ (qn BS)))

include hFuc hFB in
theorem tcoef_bound (n : Nat) : R.Le (n1 (tcoef hFuc hFB n)) (R.ofQ (qpw (qn (m + 1)) n * qn (2 * (BS * 2)))) := by
  unfold tcoef
  have hq := qpw_nonneg' (Q.ofNat_nonneg (m + 1)) n
  have hI := int01_bound (B := BS * 2) (uc_mul (uc_comp hFuc (lip_cpath z0 m) (circ_mem z0 m)) (uc_of_lip (lip_eeS (abs_negmq n)))
      (fun t _ => hFB _ (circ_mem z0 m t)) (fun _ _ => n1_ee_le _))
    (fun t _ => R.le_trans (n1_mul_le_of (hFB _ (circ_mem z0 m t)) (n1_ee_le _)) (R.ofQ_le (Q.le_of_eqv (by pring))))
  refine R.le_of_eqv_of_le (n1_ofR_mul_eqv _ _) (R.le_trans (R.mul_le_mul_left (R.abs_nonneg _) hI)
    (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.abs_of_nonneg' (R.ofQ_le hq)) (R.eqv_refl _)) (R.ofQ_mulE _ _))))

include hFuc hFB in
/-- **`n1 aₙ ρⁿ ≤ 4B`.** -/
theorem tcoef_rho : RhoCoeffs (tcoef hFuc hFB) (2 * (BS * 2)) (rho m) := fun n =>
  R.le_trans (R.mul_le_mul_right_ofQ' (tcoef_bound hFuc hFB n) (R.ofQ_le (qpw_nonneg' (Q.invSucc_nonneg m) n)))
    (R.le_of_eqv (R.eqv_trans (R.ofQ_mulE _ _) (R.ofQ_eqv (Q.eqv_trans'
      (show Q.Eqv (qpw (qn (m + 1)) n * qn (2 * (BS * 2)) * qpw (rho m) n) ((qpw (qn (m + 1)) n * qpw (rho m) n) * qn (2 * (BS * 2))) by
        generalize qpw (qn (m + 1)) n = a; generalize qpw (rho m) n = b; generalize qn (2 * (BS * 2)) = c; pring)
      (Q.eqv_trans' (Q.mul_respects (qpw_inv m n) (Q.eqv_refl' _)) (by generalize qn (2 * (BS * 2)) = c; pring))))))
where
  R.mul_le_mul_right_ofQ' {a b n : R} (h : R.Le a b) (hn : R.Le (R.ofQ 0) n) : R.Le (a * n) (b * n) :=
    R.le_of_eqv_of_le (R.mul_comm _ _) (R.le_of_le_of_eqv (R.mul_le_mul_left hn h) (R.mul_comm _ _))

end

theorem esum_psumN (a : Nat → C) (z : C) : ∀ N, Eqv (esum (fun n => pow z n * a n) (N + 1)) (psumN a z N)
  | 0 => eqv_trans (zero_add' _) (mul_comm _ _)
  | N + 1 => add_respects (esum_psumN a z N) (mul_comm _ _)

/-! ### `F = S` -/

theorem hu4 {m : Nat} {u : C} (h : R.Le (n1 u) (R.ofQ (invSucc (4 * m + 3)))) : R.Le (n1 u) (R.ofQ (rho m * rad 1)) := by
  have hq : Q.Le (invSucc (4 * m + 3)) (rho m * rad 1) :=
    Q.le_trans (Q.invSucc_anti (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right m (by decide : 2 ≤ 4)) 1)
      (Nat.le_add_right _ 2))) (Q.le_of_eqv (show Q.Eqv (invSucc (2 * m + 1)) (invSucc m * (qn 1 * invSucc 1)) by pring))
  exact R.le_trans h (R.ofQ_le hq)

/-- **The Taylor series** `S(u) = Σ aₙ uⁿ` on `n1 u ≤ ρ/2`. -/
abbrev Ssum {F : C → C} {z0 : C} {m : Nat} {ωu : Nat → Nat} {BS : Nat}
    (hFuc : ∀ k z w, DS z0 m z → DS z0 m w → R.Le (n1 (z + -w)) (R.ofQ (invSucc (ωu k))) → R.Le (n1 (F z + -F w)) (R.ofQ (invSucc k)))
    (hFB : ∀ w, DS z0 m w → R.Le (n1 (F w)) (R.ofQ (qn BS))) (u : C) (hu : R.Le (n1 u) (R.ofQ (rho m * rad 1))) : C :=
  psumRho (tcoef hFuc hFB) (2 * (BS * 2)) (rho m) (Q.invSucc_nonneg m) (tcoef_rho hFuc hFB) 1 u hu

section
variable {F F' : C → C} {z0 : C} {m : Nat} {ωF ωu : Nat → Nat} {BF BF' BS : Nat}
  (hF : HasDerivOnD (DB z0 m) (fun w _ => F w) (fun w _ => F' w) ωF)
  (hFe : ∀ {a b : C}, Eqv a b → Eqv (F a) (F b)) (hF'e : ∀ {a b : C}, Eqv a b → Eqv (F' a) (F' b))
  (hBF : ∀ w, DB z0 m w → R.Le (n1 (F w)) (R.ofQ (qn BF))) (hBF' : ∀ w, DB z0 m w → R.Le (n1 (F' w)) (R.ofQ (qn BF')))
  (hFuc : ∀ k z w, DS z0 m z → DS z0 m w → R.Le (n1 (z + -w)) (R.ofQ (invSucc (ωu k))) → R.Le (n1 (F z + -F w)) (R.ofQ (invSucc k)))
  (hFB : ∀ w, DS z0 m w → R.Le (n1 (F w)) (R.ofQ (qn BS)))

include hF hFe hF'e hBF hBF' in
/-- **`F(z) = S(z − z₀)`** for `n1 (z − z₀) ≤ ρ/4`. -/
theorem F_eq_S {z : C} (hz4 : R.Le (n1 (z + -z0)) (R.ofQ (invSucc (4 * m + 3)))) : Eqv (F z) (Ssum hFuc hFB (z + -z0) (hu4 hz4)) := by
  have bnd : ∀ k, R.Le (n1 (F z + -Ssum hFuc hFB (z + -z0) (hu4 hz4))) (R.ofQ (qn 3 * invSucc k)) := fun k => by
    obtain ⟨N, hN⟩ : ∃ N, N = radμ (2 * (BS * 2)) 1 k + 2 * (BS * (2 * (2 * m + 1 + 1)) * (16 * 1)) * (k + 1) := ⟨_, rfl⟩
    have t := taylor_rep hz4 hF hFe hF'e hBF hBF' hFuc hFB (N + 1)
    have t' := R.le_trans t (R.ofQ_le (Q.le_trans (cR_small m BS (N + 1)) (Q.ofNat_mul_invSucc_le
      (S := 2 * (BS * (2 * (2 * m + 1 + 1)) * (16 * 1))) (m := k) (p := N + 1)
      (hN ▸ Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _))))))
    have p := psumRho_spec (Q.invSucc_nonneg m) (tcoef_rho hFuc hFB) (hu4 hz4) k N (hN ▸ Nat.le_add_right _ _)
    have e := esum_psumN (tcoef hFuc hFB) (z + -z0) N
    refine R.le_of_eqv_of_le (n1_respects (sub_split_eqv _ (psumN (tcoef hFuc hFB) (z + -z0) N) _))
      (R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add (R.le_of_eqv_of_le (n1_respects
        (add_respects (eqv_refl _) (neg_respects (eqv_symm e)))) t') p) (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv ?_)))))
    generalize invSucc k = i; pring
  generalize Ssum hFuc hFB (z + -z0) (hu4 hz4) = S at bnd ⊢
  exact eqv_of_n1_sub (R.le_of_le_add_small (c := 3) fun k => R.le_trans (bnd k) (R.le_of_eqv (R.eqv_symm (zero_add_r _))))

end

end C

end TDLean.PureReal
