/-
  TDLean.PureReal.CHoloDeriv308 -- **H181: the derivative of a holomorphic function is holomorphic, with no axioms
  at all** (the rest of `TDLean.Constructive.CxHoloDeriv`, as the height-308 chain uses it).

  For `F` with a uniform complex derivative `F'` on `n1 (w − z₀) ≤ 4ρ`, `ρ = 1/(m+1)`, and `S(u) = Σ aₙ uⁿ` its
  Taylor series (`C.Ssum`, H23):
  * **`F'(z) = S'(z − z₀)`** for `n1 (z − z₀) ≤ ρ/8` (`C.Fd_eq_Sd`), by uniqueness of derivatives;
  * **`F'` has a derivative** on `n1 (z − z₀) ≤ ρ/8` (`C.D8`), namely `S''(z − z₀)` (`C.Sdd`), with an explicit
    modulus (`C.holo_deriv`), since `S'` is again a power series (`C.psumRho_hasDeriv`, H180).

  Guards: `TDLean/Audit/PureRealWave221.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CRadiusDeriv308
import TDLean.PureReal.CHoloDeriv
import TDLean.PureReal.CZetaMisc

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

theorem nat_47 (m : Nat) : 4 * m + 3 ≤ 8 * m + 7 :=
  Nat.add_le_add (Nat.mul_le_mul_right m (by decide : 4 ≤ 8)) (by decide : 3 ≤ 7)

theorem hz48 {m : Nat} {u : C} (h : R.Le (n1 u) (R.ofQ (invSucc (8 * m + 7)))) : R.Le (n1 u) (R.ofQ (invSucc (4 * m + 3))) :=
  R.le_trans h (R.ofQ_le (Q.invSucc_anti (nat_47 m)))

theorem shift8 {m : Nat} {z0 z : C} (hz : R.Le (n1 (z + -z0)) (R.ofQ (invSucc (8 * m + 7)))) {M : Nat} (hM : 8 * m + 7 ≤ M) :
    R.Le (n1 ((z + ofR (R.ofQ (invSucc M))) + -z0)) (R.ofQ (invSucc (4 * m + 3))) := by
  have hn : R.Le (n1 (ofR (R.ofQ (invSucc M)))) (R.ofQ (invSucc (8 * m + 7))) :=
    R.le_trans (R.le_of_eqv (R.eqv_trans (n1_ofR _) (R.abs_of_nonneg' (R.ofQ_le (Q.invSucc_nonneg M)))))
      (R.ofQ_le (Q.invSucc_anti hM))
  exact R.le_of_eqv_of_le (n1_respects (sh_alg _ _ _)) (R.le_trans (n1_add_le _ _)
    (R.le_trans (R.add_le_add hz hn) (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv
      (show Q.Eqv (invSucc (8 * m + 7) + invSucc (8 * m + 7)) (invSucc (4 * m + 3)) by pring))))))

theorem le_four (m : Nat) : m ≤ 4 * m + 3 :=
  Nat.le_trans (Nat.le_add_left m (3 * m)) (Nat.le_trans (Nat.le_of_eq (Nat.succ_mul 3 m).symm) (Nat.le_add_right _ 3))

theorem invSucc_le_three (m : Nat) : Q.Le (invSucc m) (qn 3 * invSucc m) :=
  Q.le_of_le_of_eqv (Q.le_add_of_nonneg_right (Q.mul_nonneg (Q.ofNat_nonneg 2) (Q.invSucc_nonneg m)))
    (show Q.Eqv (invSucc m + qn 2 * invSucc m) (qn 3 * invSucc m) by pring)

theorem DB_of_small {m : Nat} {z0 z : C} (hz : R.Le (n1 (z + -z0)) (R.ofQ (invSucc (4 * m + 3)))) : DB z0 m z :=
  DS_sub z0 m (R.le_trans hz (R.ofQ_le (Q.le_trans (Q.invSucc_anti (le_four m)) (invSucc_le_three m))))

theorem lsum_l (a b c : Nat) : a ≤ a + b + c := Nat.le_trans (Nat.le_add_right a b) (Nat.le_add_right _ c)
theorem lsum_m (a b c : Nat) : b ≤ a + b + c := Nat.le_trans (Nat.le_add_left b a) (Nat.le_add_right _ c)
theorem lsum_r (a b c : Nat) : c ≤ a + b + c := Nat.le_add_left c (a + b)

section
variable {F F' : C → C} {z0 : C} {m : Nat} {ωF ωu : Nat → Nat} {BF BF' BS : Nat}
  (hF : HasDerivOnD (DB z0 m) (fun w _ => F w) (fun w _ => F' w) ωF)
  (hFe : ∀ {a b : C}, Eqv a b → Eqv (F a) (F b)) (hF'e : ∀ {a b : C}, Eqv a b → Eqv (F' a) (F' b))
  (hBF : ∀ w, DB z0 m w → R.Le (n1 (F w)) (R.ofQ (qn BF))) (hBF' : ∀ w, DB z0 m w → R.Le (n1 (F' w)) (R.ofQ (qn BF')))
  (hFuc : ∀ k z w, DS z0 m z → DS z0 m w → R.Le (n1 (z + -w)) (R.ofQ (invSucc (ωu k))) → R.Le (n1 (F z + -F w)) (R.ofQ (invSucc k)))
  (hFB : ∀ w, DS z0 m w → R.Le (n1 (F w)) (R.ofQ (qn BS)))

include hF hFe hF'e hBF hBF' in
/-- **`F'(z) = S'(z − z₀)`** for `n1 (z − z₀) ≤ ρ/8`. -/
theorem Fd_eq_Sd {z : C} (hz8 : R.Le (n1 (z + -z0)) (R.ofQ (invSucc (8 * m + 7)))) :
    Eqv (F' z) (psumRhoD (Q.invSucc_nonneg m) (Q.le_refl (invSucc m)) (tcoef_rho hFuc hFB) 1 (z + -z0) (hu4 (hz48 hz8))) := by
  refine eqv_of_n1_sub (R.le_of_le_add_small (c := 2) fun k => ?_)
  have hn : R.Le (n1 (ofR (R.ofQ (invSucc (ωF k + dC (2 * (BS * 2)) m 1 * (k + 1) + (8 * m + 7))))))
      (R.ofQ (invSucc (ωF k + dC (2 * (BS * 2)) m 1 * (k + 1) + (8 * m + 7)))) :=
    R.le_of_eqv (R.eqv_trans (n1_ofR _) (R.abs_of_nonneg' (R.ofQ_le (Q.invSucc_nonneg _))))
  have hzh := shift8 hz8 (lsum_r (ωF k) (dC (2 * (BS * 2)) m 1 * (k + 1)) (8 * m + 7))
  have hA := hF k z _ (DB_of_small (hz48 hz8)) (DB_of_small hzh) (R.le_trans hn (R.ofQ_le (Q.invSucc_anti (lsum_l _ _ _))))
  have huh : R.Le (n1 ((z + -z0) + ofR (R.ofQ (invSucc (ωF k + dC (2 * (BS * 2)) m 1 * (k + 1) + (8 * m + 7))))))
      (R.ofQ (rho m * rad 1)) :=
    R.le_of_eqv_of_le (n1_respects (eqv_symm (sh_alg _ _ _))) (hu4 hzh)
  have hS := psumRho_hasDeriv (Q.invSucc_nonneg m) (Q.le_refl (invSucc m)) (tcoef_rho hFuc hFB) 1 k (z + -z0) _
    (hu4 (hz48 hz8)) huh (R.le_trans hn (R.ofQ_le (Q.invSucc_anti (lsum_m _ _ _))))
  have e1 := eqv_trans (F_eq_S hF hFe hF'e hBF hBF' hFuc hFB hzh) (psumRho_respects _ _ _ huh (sh_alg _ _ _))
  have e0 := F_eq_S hF hFe hF'e hBF hBF' hFuc hFB (hz48 hz8)
  exact R.le_trans (deriv_unique_core hA hS e1 e0) (R.le_of_eqv (R.eqv_trans
    (R.ofQ_eqv (show Q.Eqv (invSucc k + invSucc k) (0 + qn 2 * invSucc k) by pring)) (R.eqv_symm R.ofQ_add)))

end

/-- The disk `n1 (z − z₀) ≤ ρ/8`. -/
abbrev D8 (z0 : C) (m : Nat) (z : C) : Prop := R.Le (n1 (z + -z0)) (R.ofQ (invSucc (8 * m + 7)))

theorem hj2 (m : Nat) : Q.Le (invSucc (2 * m + 1)) (rho m * rad (2 * 1 + 1)) :=
  Q.le_of_eqv_of_le (show Q.Eqv (invSucc m * (qn 1 * invSucc 1)) (invSucc (2 * m + 1)) by pring)
    (Q.mul_le_mul_left' (Q.invSucc_nonneg m) (by decide))

theorem nat_27 (m : Nat) : 2 * m + 1 ≤ 8 * m + 7 :=
  Nat.add_le_add (Nat.mul_le_mul_right m (by decide : 2 ≤ 8)) (by decide : 1 ≤ 7)

theorem h8d {m : Nat} {u : C} (h : R.Le (n1 u) (R.ofQ (invSucc (8 * m + 7)))) :
    R.Le (n1 u) (R.ofQ (rho m * rad (2 * 1 + 1) * rad (2 * 1))) :=
  R.le_trans h (R.ofQ_le (Q.le_trans (Q.invSucc_anti (nat_27 m))
    (Q.le_of_le_of_eqv (Q.le_refl _) (show Q.Eqv (invSucc (2 * m + 1)) (invSucc m * rad (2 * 1 + 1) * rad (2 * 1)) by
      unfold rad; pring))))

/-- `F''(z) = S''(z − z₀)`. -/
abbrev Sdd {F : C → C} {z0 : C} {m : Nat} {ωu : Nat → Nat} {BS : Nat}
    (hFuc : ∀ k z w, DS z0 m z → DS z0 m w → R.Le (n1 (z + -w)) (R.ofQ (invSucc (ωu k))) → R.Le (n1 (F z + -F w)) (R.ofQ (invSucc k)))
    (hFB : ∀ w, DS z0 m w → R.Le (n1 (F w)) (R.ofQ (qn BS))) (z : C) (hz : D8 z0 m z) : C :=
  psumRhoD (rho_d_nonneg (Q.invSucc_nonneg m) 1) (hj2 m)
    (dCoeffs_rho (Q.invSucc_nonneg m) (Q.le_refl (invSucc m)) (tcoef_rho hFuc hFB) 1) (2 * 1) (z + -z0) (h8d hz)

section
variable {F F' : C → C} {z0 : C} {m : Nat} {ωF ωu : Nat → Nat} {BF BF' BS : Nat}
  (hF : HasDerivOnD (DB z0 m) (fun w _ => F w) (fun w _ => F' w) ωF)
  (hFe : ∀ {a b : C}, Eqv a b → Eqv (F a) (F b)) (hF'e : ∀ {a b : C}, Eqv a b → Eqv (F' a) (F' b))
  (hBF : ∀ w, DB z0 m w → R.Le (n1 (F w)) (R.ofQ (qn BF))) (hBF' : ∀ w, DB z0 m w → R.Le (n1 (F' w)) (R.ofQ (qn BF')))
  (hFuc : ∀ k z w, DS z0 m z → DS z0 m w → R.Le (n1 (z + -w)) (R.ofQ (invSucc (ωu k))) → R.Le (n1 (F z + -F w)) (R.ofQ (invSucc k)))
  (hFB : ∀ w, DS z0 m w → R.Le (n1 (F w)) (R.ofQ (qn BS)))

include hF hFe hF'e hBF hBF' in
/-- **The derivative of a holomorphic function is holomorphic**: `F'` has the derivative `S''(z − z₀)` on
  `n1 (z − z₀) ≤ ρ/8`, with an explicit modulus. -/
theorem holo_deriv :
    HasDerivOnD (D8 z0 m) (fun z _ => F' z) (fun z hz => Sdd hFuc hFB z hz)
      (fun k => dC (2 * (BS * 2) * (m + 1) * (2 * 1 + 2)) (2 * m + 1) (2 * 1) * (k + 1)) := by
  intro k z h hz hzh hh
  have hmem : R.Le (n1 ((z + -z0) + h)) (R.ofQ (rho m * rad (2 * 1 + 1) * rad (2 * 1))) :=
    R.le_of_eqv_of_le (n1_respects (eqv_symm (sh_alg _ _ _))) (h8d hzh)
  have hS := psumRho_hasDeriv (rho_d_nonneg (Q.invSucc_nonneg m) 1) (hj2 m)
    (dCoeffs_rho (Q.invSucc_nonneg m) (Q.le_refl (invSucc m)) (tcoef_rho hFuc hFB) 1) (2 * 1) k (z + -z0) h (h8d hz) hmem hh
  have e1 := eqv_trans (Fd_eq_Sd hF hFe hF'e hBF hBF' hFuc hFB hzh) (psumRho_respects _ _ _ hmem (sh_alg z h z0))
  have e0 := Fd_eq_Sd hF hFe hF'e hBF hBF' hFuc hFB hz
  exact R.le_of_eqv_of_le (n1_respects (add_respects (add_respects e1 (neg_respects e0)) (eqv_refl _))) hS

end

end C

end TDLean.PureReal
