/-
  TDLean.PureReal.CXiPoly -- **H132: `ξ` as one explicit polynomial on each disc, with no axioms at all** (the parts of
  `TDLean.Constructive.CxXiPoly` the RH chain uses): `P_b(h)` as a coefficient list (`C.pratCoef`, `C.prat_poly`), a
  rounded table `T` with `B_ρ(P_b − T) ≤ tol` checked by the kernel (`C.tabOK`), so `‖I(w₀ + h) − T(h)‖ ≤ E₁ + tol`
  (`C.I_tab`); the conjugate table at `−u` (`C.I2_tab`) and `2w(w − 1/2) = A(u)` (`C.apoly_alg`), hence
  `ξ(2w) = Q̂(u) + O(‖A(u)‖·2(E₁ + tol))` (**`C.xi_model`**); and a tile: for `‖u − u₀‖ ≤ r`,
  `‖ξ(2w)‖ ≥ ‖Q̂_{u₀}[0]‖ − r B_r(Q̂_{u₀}') − B_r(A_{u₀})·2E` from the Taylor shifts at `u₀` (`C.tileOK`,
  **`C.tile_nz`**). Norms are `n1 = |re| + |im|`.

  Guards: `TDLean/Audit/PureRealWave172.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CThetaModel
import TDLean.PureReal.CPolyQ
import TDLean.PureReal.CXi
import TDLean.PureReal.CIdentity2

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)


namespace C

/-! ## `P_b` as a coefficient list -/

/-- `k` zeros, then `L`. -/
def zerosP : Nat → List CQ → List CQ
  | 0, L => L
  | k + 1, L => qc0 :: zerosP k L

theorem zst_alg (P h E : C) : Eqv (h * (P * E)) ((P * h) * E) :=
  ⟨RE.eqvQ [(P).re, (P).im, (h).re, (h).im, (E).re, (E).im]
      (e1 := (.add (.mul (.var 2) (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5))))) (.neg (.mul (.var 3) (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))))))
      (e2 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 4)) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 5)))))
      (by decide +kernel),
    RE.eqvQ [(P).re, (P).im, (h).re, (h).im, (E).re, (E).im]
      (e1 := (.add (.mul (.var 2) (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))) (.mul (.var 3) (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))))))
      (e2 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 5)) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 4))))
      (by decide +kernel)⟩

theorem evalP_zeros (L : List CQ) (h : C) : ∀ k, Eqv (evalP (zerosP k L) h) (pow h k * evalP L h)
  | 0 => eqv_symm (one_mul_eqv _)
  | k + 1 => eqv_trans (evalP_zcons _ h) (eqv_trans (mul_respects (eqv_refl h) (evalP_zeros L h k)) (zst_alg _ _ _))

/-- The three coefficients contributed by degree `k`. -/
abbrev cx3 (a W2 W3 : Q) (M0 M1 M2 : CQ) : List CQ :=
  [qcMul (a, 0) (qcAdd (qcMul (W2, 0) M0) (qcMul (W3, 0) M2)),
   qcMul (a, 0) (qcMul (W3, 0) (qcAdd M1 M1)),
   qcMul (a, 0) (qcMul (W3, 0) M0)]

theorem cf3_alg (a P h W2 W3 M0 M1 M2 : C) :
    Eqv (a * P * (W2 * M0 + W3 * (M2 + (h + h) * M1 + h * h * M0)))
      (P * ((a * (W2 * M0 + W3 * M2)) + h * ((a * (W3 * (M1 + M1))) + h * ((a * (W3 * M0)) + h * ofR (R.ofQ 0))))) :=
  ⟨RE.eqvQ [(a).re, (a).im, (P).re, (P).im, (h).re, (h).im, (W2).re, (W2).im, (W3).re, (W3).im, (M0).re, (M0).im, (M1).re, (M1).im, (M2).re, (M2).im]
      (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.add (.mul (.var 6) (.var 10)) (.neg (.mul (.var 7) (.var 11)))) (.add (.mul (.var 8) (.add (.add (.var 14) (.add (.mul (.add (.var 4) (.var 4)) (.var 12)) (.neg (.mul (.add (.var 5) (.var 5)) (.var 13))))) (.add (.mul (.add (.mul (.var 4) (.var 4)) (.neg (.mul (.var 5) (.var 5)))) (.var 10)) (.neg (.mul (.add (.mul (.var 4) (.var 5)) (.mul (.var 5) (.var 4))) (.var 11)))))) (.neg (.mul (.var 9) (.add (.add (.var 15) (.add (.mul (.add (.var 4) (.var 4)) (.var 13)) (.mul (.add (.var 5) (.var 5)) (.var 12)))) (.add (.mul (.add (.mul (.var 4) (.var 4)) (.neg (.mul (.var 5) (.var 5)))) (.var 11)) (.mul (.add (.mul (.var 4) (.var 5)) (.mul (.var 5) (.var 4))) (.var 10))))))))) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.add (.mul (.var 6) (.var 11)) (.mul (.var 7) (.var 10))) (.add (.mul (.var 8) (.add (.add (.var 15) (.add (.mul (.add (.var 4) (.var 4)) (.var 13)) (.mul (.add (.var 5) (.var 5)) (.var 12)))) (.add (.mul (.add (.mul (.var 4) (.var 4)) (.neg (.mul (.var 5) (.var 5)))) (.var 11)) (.mul (.add (.mul (.var 4) (.var 5)) (.mul (.var 5) (.var 4))) (.var 10))))) (.mul (.var 9) (.add (.add (.var 14) (.add (.mul (.add (.var 4) (.var 4)) (.var 12)) (.neg (.mul (.add (.var 5) (.var 5)) (.var 13))))) (.add (.mul (.add (.mul (.var 4) (.var 4)) (.neg (.mul (.var 5) (.var 5)))) (.var 10)) (.neg (.mul (.add (.mul (.var 4) (.var 5)) (.mul (.var 5) (.var 4))) (.var 11))))))))))))
      (e2 := (.add (.mul (.var 2) (.add (.add (.mul (.var 0) (.add (.add (.mul (.var 6) (.var 10)) (.neg (.mul (.var 7) (.var 11)))) (.add (.mul (.var 8) (.var 14)) (.neg (.mul (.var 9) (.var 15)))))) (.neg (.mul (.var 1) (.add (.add (.mul (.var 6) (.var 11)) (.mul (.var 7) (.var 10))) (.add (.mul (.var 8) (.var 15)) (.mul (.var 9) (.var 14))))))) (.add (.mul (.var 4) (.add (.add (.mul (.var 0) (.add (.mul (.var 8) (.add (.var 12) (.var 12))) (.neg (.mul (.var 9) (.add (.var 13) (.var 13)))))) (.neg (.mul (.var 1) (.add (.mul (.var 8) (.add (.var 13) (.var 13))) (.mul (.var 9) (.add (.var 12) (.var 12))))))) (.add (.mul (.var 4) (.add (.add (.mul (.var 0) (.add (.mul (.var 8) (.var 10)) (.neg (.mul (.var 9) (.var 11))))) (.neg (.mul (.var 1) (.add (.mul (.var 8) (.var 11)) (.mul (.var 9) (.var 10)))))) (.add (.mul (.var 4) (.const 0)) (.neg (.mul (.var 5) (.const 0)))))) (.neg (.mul (.var 5) (.add (.add (.mul (.var 0) (.add (.mul (.var 8) (.var 11)) (.mul (.var 9) (.var 10)))) (.mul (.var 1) (.add (.mul (.var 8) (.var 10)) (.neg (.mul (.var 9) (.var 11)))))) (.add (.mul (.var 4) (.const 0)) (.mul (.var 5) (.const 0))))))))) (.neg (.mul (.var 5) (.add (.add (.mul (.var 0) (.add (.mul (.var 8) (.add (.var 13) (.var 13))) (.mul (.var 9) (.add (.var 12) (.var 12))))) (.mul (.var 1) (.add (.mul (.var 8) (.add (.var 12) (.var 12))) (.neg (.mul (.var 9) (.add (.var 13) (.var 13))))))) (.add (.mul (.var 4) (.add (.add (.mul (.var 0) (.add (.mul (.var 8) (.var 11)) (.mul (.var 9) (.var 10)))) (.mul (.var 1) (.add (.mul (.var 8) (.var 10)) (.neg (.mul (.var 9) (.var 11)))))) (.add (.mul (.var 4) (.const 0)) (.mul (.var 5) (.const 0))))) (.mul (.var 5) (.add (.add (.mul (.var 0) (.add (.mul (.var 8) (.var 10)) (.neg (.mul (.var 9) (.var 11))))) (.neg (.mul (.var 1) (.add (.mul (.var 8) (.var 11)) (.mul (.var 9) (.var 10)))))) (.add (.mul (.var 4) (.const 0)) (.neg (.mul (.var 5) (.const 0))))))))))))) (.neg (.mul (.var 3) (.add (.add (.mul (.var 0) (.add (.add (.mul (.var 6) (.var 11)) (.mul (.var 7) (.var 10))) (.add (.mul (.var 8) (.var 15)) (.mul (.var 9) (.var 14))))) (.mul (.var 1) (.add (.add (.mul (.var 6) (.var 10)) (.neg (.mul (.var 7) (.var 11)))) (.add (.mul (.var 8) (.var 14)) (.neg (.mul (.var 9) (.var 15))))))) (.add (.mul (.var 4) (.add (.add (.mul (.var 0) (.add (.mul (.var 8) (.add (.var 13) (.var 13))) (.mul (.var 9) (.add (.var 12) (.var 12))))) (.mul (.var 1) (.add (.mul (.var 8) (.add (.var 12) (.var 12))) (.neg (.mul (.var 9) (.add (.var 13) (.var 13))))))) (.add (.mul (.var 4) (.add (.add (.mul (.var 0) (.add (.mul (.var 8) (.var 11)) (.mul (.var 9) (.var 10)))) (.mul (.var 1) (.add (.mul (.var 8) (.var 10)) (.neg (.mul (.var 9) (.var 11)))))) (.add (.mul (.var 4) (.const 0)) (.mul (.var 5) (.const 0))))) (.mul (.var 5) (.add (.add (.mul (.var 0) (.add (.mul (.var 8) (.var 10)) (.neg (.mul (.var 9) (.var 11))))) (.neg (.mul (.var 1) (.add (.mul (.var 8) (.var 11)) (.mul (.var 9) (.var 10)))))) (.add (.mul (.var 4) (.const 0)) (.neg (.mul (.var 5) (.const 0))))))))) (.mul (.var 5) (.add (.add (.mul (.var 0) (.add (.mul (.var 8) (.add (.var 12) (.var 12))) (.neg (.mul (.var 9) (.add (.var 13) (.var 13)))))) (.neg (.mul (.var 1) (.add (.mul (.var 8) (.add (.var 13) (.var 13))) (.mul (.var 9) (.add (.var 12) (.var 12))))))) (.add (.mul (.var 4) (.add (.add (.mul (.var 0) (.add (.mul (.var 8) (.var 10)) (.neg (.mul (.var 9) (.var 11))))) (.neg (.mul (.var 1) (.add (.mul (.var 8) (.var 11)) (.mul (.var 9) (.var 10)))))) (.add (.mul (.var 4) (.const 0)) (.neg (.mul (.var 5) (.const 0)))))) (.neg (.mul (.var 5) (.add (.add (.mul (.var 0) (.add (.mul (.var 8) (.var 11)) (.mul (.var 9) (.var 10)))) (.mul (.var 1) (.add (.mul (.var 8) (.var 10)) (.neg (.mul (.var 9) (.var 11)))))) (.add (.mul (.var 4) (.const 0)) (.mul (.var 5) (.const 0)))))))))))))))
      (by decide +kernel),
    RE.eqvQ [(a).re, (a).im, (P).re, (P).im, (h).re, (h).im, (W2).re, (W2).im, (W3).re, (W3).im, (M0).re, (M0).im, (M1).re, (M1).im, (M2).re, (M2).im]
      (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.add (.mul (.var 6) (.var 11)) (.mul (.var 7) (.var 10))) (.add (.mul (.var 8) (.add (.add (.var 15) (.add (.mul (.add (.var 4) (.var 4)) (.var 13)) (.mul (.add (.var 5) (.var 5)) (.var 12)))) (.add (.mul (.add (.mul (.var 4) (.var 4)) (.neg (.mul (.var 5) (.var 5)))) (.var 11)) (.mul (.add (.mul (.var 4) (.var 5)) (.mul (.var 5) (.var 4))) (.var 10))))) (.mul (.var 9) (.add (.add (.var 14) (.add (.mul (.add (.var 4) (.var 4)) (.var 12)) (.neg (.mul (.add (.var 5) (.var 5)) (.var 13))))) (.add (.mul (.add (.mul (.var 4) (.var 4)) (.neg (.mul (.var 5) (.var 5)))) (.var 10)) (.neg (.mul (.add (.mul (.var 4) (.var 5)) (.mul (.var 5) (.var 4))) (.var 11))))))))) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.add (.mul (.var 6) (.var 10)) (.neg (.mul (.var 7) (.var 11)))) (.add (.mul (.var 8) (.add (.add (.var 14) (.add (.mul (.add (.var 4) (.var 4)) (.var 12)) (.neg (.mul (.add (.var 5) (.var 5)) (.var 13))))) (.add (.mul (.add (.mul (.var 4) (.var 4)) (.neg (.mul (.var 5) (.var 5)))) (.var 10)) (.neg (.mul (.add (.mul (.var 4) (.var 5)) (.mul (.var 5) (.var 4))) (.var 11)))))) (.neg (.mul (.var 9) (.add (.add (.var 15) (.add (.mul (.add (.var 4) (.var 4)) (.var 13)) (.mul (.add (.var 5) (.var 5)) (.var 12)))) (.add (.mul (.add (.mul (.var 4) (.var 4)) (.neg (.mul (.var 5) (.var 5)))) (.var 11)) (.mul (.add (.mul (.var 4) (.var 5)) (.mul (.var 5) (.var 4))) (.var 10)))))))))))
      (e2 := (.add (.mul (.var 2) (.add (.add (.mul (.var 0) (.add (.add (.mul (.var 6) (.var 11)) (.mul (.var 7) (.var 10))) (.add (.mul (.var 8) (.var 15)) (.mul (.var 9) (.var 14))))) (.mul (.var 1) (.add (.add (.mul (.var 6) (.var 10)) (.neg (.mul (.var 7) (.var 11)))) (.add (.mul (.var 8) (.var 14)) (.neg (.mul (.var 9) (.var 15))))))) (.add (.mul (.var 4) (.add (.add (.mul (.var 0) (.add (.mul (.var 8) (.add (.var 13) (.var 13))) (.mul (.var 9) (.add (.var 12) (.var 12))))) (.mul (.var 1) (.add (.mul (.var 8) (.add (.var 12) (.var 12))) (.neg (.mul (.var 9) (.add (.var 13) (.var 13))))))) (.add (.mul (.var 4) (.add (.add (.mul (.var 0) (.add (.mul (.var 8) (.var 11)) (.mul (.var 9) (.var 10)))) (.mul (.var 1) (.add (.mul (.var 8) (.var 10)) (.neg (.mul (.var 9) (.var 11)))))) (.add (.mul (.var 4) (.const 0)) (.mul (.var 5) (.const 0))))) (.mul (.var 5) (.add (.add (.mul (.var 0) (.add (.mul (.var 8) (.var 10)) (.neg (.mul (.var 9) (.var 11))))) (.neg (.mul (.var 1) (.add (.mul (.var 8) (.var 11)) (.mul (.var 9) (.var 10)))))) (.add (.mul (.var 4) (.const 0)) (.neg (.mul (.var 5) (.const 0))))))))) (.mul (.var 5) (.add (.add (.mul (.var 0) (.add (.mul (.var 8) (.add (.var 12) (.var 12))) (.neg (.mul (.var 9) (.add (.var 13) (.var 13)))))) (.neg (.mul (.var 1) (.add (.mul (.var 8) (.add (.var 13) (.var 13))) (.mul (.var 9) (.add (.var 12) (.var 12))))))) (.add (.mul (.var 4) (.add (.add (.mul (.var 0) (.add (.mul (.var 8) (.var 10)) (.neg (.mul (.var 9) (.var 11))))) (.neg (.mul (.var 1) (.add (.mul (.var 8) (.var 11)) (.mul (.var 9) (.var 10)))))) (.add (.mul (.var 4) (.const 0)) (.neg (.mul (.var 5) (.const 0)))))) (.neg (.mul (.var 5) (.add (.add (.mul (.var 0) (.add (.mul (.var 8) (.var 11)) (.mul (.var 9) (.var 10)))) (.mul (.var 1) (.add (.mul (.var 8) (.var 10)) (.neg (.mul (.var 9) (.var 11)))))) (.add (.mul (.var 4) (.const 0)) (.mul (.var 5) (.const 0)))))))))))) (.mul (.var 3) (.add (.add (.mul (.var 0) (.add (.add (.mul (.var 6) (.var 10)) (.neg (.mul (.var 7) (.var 11)))) (.add (.mul (.var 8) (.var 14)) (.neg (.mul (.var 9) (.var 15)))))) (.neg (.mul (.var 1) (.add (.add (.mul (.var 6) (.var 11)) (.mul (.var 7) (.var 10))) (.add (.mul (.var 8) (.var 15)) (.mul (.var 9) (.var 14))))))) (.add (.mul (.var 4) (.add (.add (.mul (.var 0) (.add (.mul (.var 8) (.add (.var 12) (.var 12))) (.neg (.mul (.var 9) (.add (.var 13) (.var 13)))))) (.neg (.mul (.var 1) (.add (.mul (.var 8) (.add (.var 13) (.var 13))) (.mul (.var 9) (.add (.var 12) (.var 12))))))) (.add (.mul (.var 4) (.add (.add (.mul (.var 0) (.add (.mul (.var 8) (.var 10)) (.neg (.mul (.var 9) (.var 11))))) (.neg (.mul (.var 1) (.add (.mul (.var 8) (.var 11)) (.mul (.var 9) (.var 10)))))) (.add (.mul (.var 4) (.const 0)) (.neg (.mul (.var 5) (.const 0)))))) (.neg (.mul (.var 5) (.add (.add (.mul (.var 0) (.add (.mul (.var 8) (.var 11)) (.mul (.var 9) (.var 10)))) (.mul (.var 1) (.add (.mul (.var 8) (.var 10)) (.neg (.mul (.var 9) (.var 11)))))) (.add (.mul (.var 4) (.const 0)) (.mul (.var 5) (.const 0))))))))) (.neg (.mul (.var 5) (.add (.add (.mul (.var 0) (.add (.mul (.var 8) (.add (.var 13) (.var 13))) (.mul (.var 9) (.add (.var 12) (.var 12))))) (.mul (.var 1) (.add (.mul (.var 8) (.add (.var 12) (.var 12))) (.neg (.mul (.var 9) (.add (.var 13) (.var 13))))))) (.add (.mul (.var 4) (.add (.add (.mul (.var 0) (.add (.mul (.var 8) (.var 11)) (.mul (.var 9) (.var 10)))) (.mul (.var 1) (.add (.mul (.var 8) (.var 10)) (.neg (.mul (.var 9) (.var 11)))))) (.add (.mul (.var 4) (.const 0)) (.mul (.var 5) (.const 0))))) (.mul (.var 5) (.add (.add (.mul (.var 0) (.add (.mul (.var 8) (.var 10)) (.neg (.mul (.var 9) (.var 11))))) (.neg (.mul (.var 1) (.add (.mul (.var 8) (.var 11)) (.mul (.var 9) (.var 10)))))) (.add (.mul (.var 4) (.const 0)) (.neg (.mul (.var 5) (.const 0)))))))))))))))
      (by decide +kernel)⟩

theorem cx3_spec (a W2 W3 : Q) (M0 M1 M2 : CQ) (h : C) :
    Eqv (evalP (cx3 a W2 W3 M0 M1 M2) h)
      ((cqc (a, 0) * (cqc (W2, 0) * cqc M0 + cqc (W3, 0) * cqc M2)) + h * ((cqc (a, 0) * (cqc (W3, 0) * (cqc M1 + cqc M1))) +
        h * ((cqc (a, 0) * (cqc (W3, 0) * cqc M0)) + h * ofR (R.ofQ 0)))) := by
  have m := fun x y => qcMul_spec x y
  have s := fun x y => qcAdd_spec x y
  refine add_respects (eqv_trans (m _ _) (mul_respects (eqv_refl _) (eqv_trans (s _ _) (add_respects (m _ _) (m _ _)))))
    (mul_respects (eqv_refl h) (add_respects (eqv_trans (m _ _) (mul_respects (eqv_refl _) (eqv_trans (m _ _)
      (mul_respects (eqv_refl _) (s _ _))))) (mul_respects (eqv_refl h) (add_respects (eqv_trans (m _ _)
        (mul_respects (eqv_refl _) (m _ _))) (mul_respects (eqv_refl h) (eqv_refl _))))))

/-- The stored moments of degree `k` as complex rationals. -/
abbrev mq0 (k : Nat) (ps : List PD) : CQ := (momQ k (momS k (fun p => p.2.1.1) ps), momQ k (momS k (fun p => p.2.1.2) ps))
abbrev mq1 (k : Nat) (ps : List PD) : CQ :=
  (momQ k (momS k (fun p => p.2.2.1.1) ps), momQ k (momS k (fun p => p.2.2.1.2) ps))
abbrev mq2 (k : Nat) (ps : List PD) : CQ :=
  (momQ k (momS k (fun p => p.2.2.2.1) ps), momQ k (momS k (fun p => p.2.2.2.2) ps))

abbrev termP (k : Nat) (ps : List PD) : List CQ :=
  zerosP k (cx3 (tm (qn 1) k) qW2 qW3 (mq0 k ps) (mq1 k ps) (mq2 k ps))

/-- **The coefficient list of `P_b`.** -/
def pratCoef (ps : List PD) : Nat → List CQ
  | 0 => termP 0 ps
  | K + 1 => addP (pratCoef ps K) (termP (K + 1) ps)

theorem term_spec (k : Nat) (ps : List PD) (h : C) :
    Eqv (cfT (ecoef k) (pow h k) h (cqc (mq0 k ps)) (cqc (mq1 k ps)) (cqc (mq2 k ps))) (evalP (termP k ps) h) :=
  eqv_trans (cf3_alg _ _ _ _ _ _ _ _) (eqv_trans (mul_respects (eqv_refl _) (eqv_symm (cx3_spec _ _ _ _ _ _ h)))
    (eqv_symm (evalP_zeros _ h k)))

/-- **`P_b(h)` is the Horner value of its coefficient list.** -/
theorem prat_poly (h : C) (ps : List PD) : ∀ K, Eqv (Prat h K ps) (evalP (pratCoef ps K) h)
  | 0 => term_spec 0 ps h
  | K + 1 => eqv_trans (add_respects (prat_poly h ps K) (term_spec (K + 1) ps h)) (eqv_symm (evalP_add _ _ h))

/-! ## The table -/

/-- The disc radius `9/4`, the degree `40`, and `e^{3ρ} ≤ eRm`. -/
abbrev rhoM : Q := ⟨9, 4, by decide⟩
abbrev eRm : Q := expHi (rhoM * 3) 30

/-- **The table check**: `B_ρ(P_b − T) ≤ tol`. -/
def tabOK (ps : List PD) (tab : List CQ) (tol : Q) : Bool :=
  decide (Q.Le (bndP rhoM (addP (pratCoef ps 40) (negP tab))) tol)

theorem diff_alg (E T : C) : Eqv (E + -T) (E + -T) := eqv_refl _

theorem tab_close {ps : List PD} {tab : List CQ} {tol : Q} (ht : tabOK ps tab tol = true) {h : C}
    (hρ : R.Le (n1 h) (R.ofQ rhoM)) : R.Le (n1 (Prat h 40 ps + -evalP tab h)) (R.ofQ tol) := by
  have ht' : Q.Le (bndP rhoM (addP (pratCoef ps 40) (negP tab))) tol := by
    exact of_decide_eq_true ht
  have e : Eqv (Prat h 40 ps + -evalP tab h) (evalP (addP (pratCoef ps 40) (negP tab)) h) :=
    eqv_trans (add_respects (prat_poly h ps 40) (eqv_symm (evalP_neg tab h))) (eqv_symm (evalP_add _ _ h))
  exact R.le_of_eqv_of_le (n1_respects e) (R.le_trans (evalP_bound hρ _) (R.ofQ_le ht'))

/-- **The model error `E₁`** of a run. -/
noncomputable abbrev E1m (ps : List PD) : Q := Etr + (qS (sumEr datE) + (TB rhoM eRm 40 * XBsum rhoM ps + MomErr rhoM 40))

theorem lzerr_alg (I1 I2 P1 P2 : C) : Eqv ((I1 + I2) + -(P1 + P2)) ((I1 + -P1) + (I2 + -P2)) :=
  ⟨RE.eqvQ [(I1).re, (I1).im, (I2).re, (I2).im, (P1).re, (P1).im, (P2).re, (P2).im]
      (e1 := (.add (.add (.var 0) (.var 2)) (.neg (.add (.var 4) (.var 6)))))
      (e2 := (.add (.add (.var 0) (.neg (.var 4))) (.add (.var 2) (.neg (.var 6)))))
      (by decide +kernel),
    RE.eqvQ [(I1).re, (I1).im, (I2).re, (I2).im, (P1).re, (P1).im, (P2).re, (P2).im]
      (e1 := (.add (.add (.var 1) (.var 3)) (.neg (.add (.var 5) (.var 7)))))
      (e2 := (.add (.add (.var 1) (.neg (.var 5))) (.add (.var 3) (.neg (.var 7)))))
      (by decide +kernel)⟩

set_option maxRecDepth 20000 in
/-- **`‖I(w₀ + h) − T(h)‖ ≤ E₁ + tol`.** -/
theorem I_tab {b : Q} {ps : List PD} (hr : runP b ps 0 = true) (hl : ps.length = 2000) {tab : List CQ} {tol : Q}
    (ht : tabOK ps tab tol = true) (heR : expOK (rhoM * 3) 30 = true) {h : C}
    (hρ : R.Le (n1 h) (R.ofQ rhoM)) (hv : R.Le (vB b + h).re (R.ofQ (invSucc 1)))
    (hN : R.Le (n1 (vB b + h)) (R.ofQ wN)) :
    R.Le (n1 (Iw (vB b + h) + -evalP tab h)) (R.ofQ (E1m ps + tol)) := by
  have hT : Q.Le 0 (TB rhoM eRm 40) :=
    Q.mul_nonneg (tm_nonneg 1 _) (Q.mul_nonneg (qpw_nn (by decide) _)
      (R.le_of_ofQ_le (R.le_trans (R.exp_nonneg _) (expEnc_spec heR).2)))
  have m := I_model hr hl hρ (expEnc_spec heR).2 hv hN 40 hT
  have t := tab_close ht hρ
  refine R.le_of_eqv_of_le (n1_respects (tri_alg _ _ (Prat h 40 ps))) (normAddB m t)

/-! ## `ξ` on the disc -/

theorem conj_resp {a b : C} (h : Eqv a b) : Eqv (conj a) (conj b) := ⟨h.1, R.neg_respects h.2⟩

theorem norm_conj (z : C) : R.Eqv (n1 (conj z)) (n1 z) := R.add_respects (R.eqv_refl _) (R.abs_neg_eqv _)

theorem evalP_respects (p : List CQ) {u u' : C} (h : Eqv u u') : Eqv (evalP p u) (evalP p u') := by
  induction p with
  | nil => exact eqv_refl _
  | cons c cs ih => exact add_respects (eqv_refl _) (mul_respects h ih)

theorem cjw_alg (b : Q) (u : C) : Eqv (conj (hf + -(vB b + u))) (vB b + -conj u) :=
  ⟨RE.eqvQ [(u).re, (u).im]
      (e1 := (.add (.const (invSucc 1)) (.neg (.add (.const (invSucc 3)) (.var 0)))))
      (e2 := (.add (.const (invSucc 3)) (.neg (.var 0))))
      (by decide +kernel),
    RE.eqvQ [(u).re, (u).im, R.ofQ b]
      (e1 := (.neg (.add (.const 0) (.neg (.add (.var 2) (.var 1))))))
      (e2 := (.add (.var 2) (.neg (.neg (.var 1)))))
      (by decide +kernel)⟩

theorem cjneg_alg (u : C) : Eqv (conj (-conj u)) (-u) :=
  ⟨RE.eqvQ [(u).re, (u).im]
      (e1 := (.neg (.var 0)))
      (e2 := (.neg (.var 0)))
      (by decide +kernel),
    RE.eqvQ [(u).re, (u).im]
      (e1 := (.neg (.neg (.neg (.var 1)))))
      (e2 := (.neg (.var 1)))
      (by decide +kernel)⟩

theorem cjsub_alg (X Y : C) : Eqv (conj X + -conj Y) (conj (X + -Y)) :=
  ⟨RE.eqvQ [(X).re, (X).im, (Y).re, (Y).im]
      (e1 := (.add (.var 0) (.neg (.var 2))))
      (e2 := (.add (.var 0) (.neg (.var 2))))
      (by decide +kernel),
    RE.eqvQ [(X).re, (X).im, (Y).re, (Y).im]
      (e1 := (.add (.neg (.var 1)) (.neg (.neg (.var 3)))))
      (e2 := (.neg (.add (.var 1) (.neg (.var 3)))))
      (by decide +kernel)⟩

theorem cjcj_alg (X : C) : Eqv (conj (conj X)) X :=
  ⟨RE.eqvQ [(X).re, (X).im]
      (e1 := (.var 0))
      (e2 := (.var 0))
      (by decide +kernel),
    RE.eqvQ [(X).re, (X).im]
      (e1 := (.neg (.neg (.var 1))))
      (e2 := (.var 1))
      (by decide +kernel)⟩

/-- The conjugate table at `−u`. -/
abbrev tabR (tab : List CQ) : List CQ := negArgP (conjP tab)

set_option maxRecDepth 20000 in
/-- **`‖I(1/2 − w) − T̄(−u)‖ ≤ E₁ + tol`**, by `conj(1/2 − w) = w₀ − ū`. -/
theorem I2_tab {b : Q} {ps : List PD} (hr : runP b ps 0 = true) (hl : ps.length = 2000) {tab : List CQ} {tol : Q}
    (ht : tabOK ps tab tol = true) (heR : expOK (rhoM * 3) 30 = true) {u : C}
    (hρ : R.Le (n1 (-conj u)) (R.ofQ rhoM)) (hv : R.Le (vB b + -conj u).re (R.ofQ (invSucc 1)))
    (hN : R.Le (n1 (vB b + -conj u)) (R.ofQ wN)) :
    R.Le (n1 (Iw (hf + -(vB b + u)) + -evalP (tabR tab) u)) (R.ofQ (E1m ps + tol)) := by
  have m := I_tab hr hl ht heR hρ hv hN
  have eI : Eqv (Iw (hf + -(vB b + u))) (conj (Iw (vB b + -conj u))) :=
    eqv_trans (eqv_symm (cjcj_alg _)) (conj_resp (eqv_trans (cj_Iw _) (Iw_respects (cjw_alg b u))))
  have eP : Eqv (evalP (tabR tab) u) (conj (evalP tab (-conj u))) :=
    eqv_trans (eqv_symm (evalP_negArg _ u)) (eqv_trans (evalP_respects _ (eqv_symm (cjneg_alg u)))
      (eqv_symm (evalP_conj tab (-conj u))))
  exact R.le_of_eqv_of_le (R.eqv_trans (n1_respects (eqv_trans (add_respects eI (neg_respects eP)) (cjsub_alg _ _)))
    (norm_conj _)) m

/-- **`A(u) = 2w(w − 1/2)`** at `w = 1/4 + ib + u`. -/
abbrev Apoly (b : Q) : List CQ := [(-(invSucc 7) + -(2 * (b * b)), 0), (0, 4 * b), (2, 0)]

theorem xp_re1 (v0 v1 b : Q) :
    Q.Eqv (((2) * ((((invSucc 3) + (v0)) * (((invSucc 3) + (v0)) + (-(invSucc 1)))) + (-(((b) + (v1)) * (((b) + (v1)) + (-(0))))))) + (-((0) * ((((invSucc 3) + (v0)) * (((b) + (v1)) + (-(0)))) + (((b) + (v1)) * (((invSucc 3) + (v0)) + (-(invSucc 1)))))))) ((-(invSucc 7) + -(2 * (b * b))) + (((v0) * ((0) + (((v0) * ((2) + (((v0) * (0)) + (-((v1) * (0)))))) + (-((v1) * ((0) + (((v0) * (0)) + ((v1) * (0))))))))) + (-((v1) * ((4 * b) + (((v0) * ((0) + (((v0) * (0)) + ((v1) * (0))))) + ((v1) * ((2) + (((v0) * (0)) + (-((v1) * (0)))))))))))) := by pring

theorem xp_re2 (v0 v1 b : Q) :
    Q.Eqv (((2) * ((((invSucc 3) + (v0)) * (((b) + (v1)) + (-(0)))) + (((b) + (v1)) * (((invSucc 3) + (v0)) + (-(invSucc 1)))))) + ((0) * ((((invSucc 3) + (v0)) * (((invSucc 3) + (v0)) + (-(invSucc 1)))) + (-(((b) + (v1)) * (((b) + (v1)) + (-(0)))))))) ((0) + (((v0) * ((4 * b) + (((v0) * ((0) + (((v0) * (0)) + ((v1) * (0))))) + ((v1) * ((2) + (((v0) * (0)) + (-((v1) * (0))))))))) + ((v1) * ((0) + (((v0) * ((2) + (((v0) * (0)) + (-((v1) * (0)))))) + (-((v1) * ((0) + (((v0) * (0)) + ((v1) * (0))))))))))) := by pring

theorem apoly_alg (b : Q) (u : C) :
    Eqv (ofR (R.ofQ 2) * ((vB b + u) * ((vB b + u) + -hf))) (evalP (Apoly b) u) :=
  ⟨RE.eqv [(u).re, (u).im]
      (e1 := (.add (.mul (.const 2) (.add (.mul (.add (.const (invSucc 3)) (.var 0)) (.add (.add (.const (invSucc 3)) (.var 0)) (.neg (.const (invSucc 1))))) (.neg (.mul (.add (.const b) (.var 1)) (.add (.add (.const b) (.var 1)) (.neg (.const 0))))))) (.neg (.mul (.const 0) (.add (.mul (.add (.const (invSucc 3)) (.var 0)) (.add (.add (.const b) (.var 1)) (.neg (.const 0)))) (.mul (.add (.const b) (.var 1)) (.add (.add (.const (invSucc 3)) (.var 0)) (.neg (.const (invSucc 1))))))))))
      (e2 := (.add (.const (-(invSucc 7) + -(2 * (b * b)))) (.add (.mul (.var 0) (.add (.const 0) (.add (.mul (.var 0) (.add (.const 2) (.add (.mul (.var 0) (.const 0)) (.neg (.mul (.var 1) (.const 0)))))) (.neg (.mul (.var 1) (.add (.const 0) (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 0))))))))) (.neg (.mul (.var 1) (.add (.const (4 * b)) (.add (.mul (.var 0) (.add (.const 0) (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 0))))) (.mul (.var 1) (.add (.const 2) (.add (.mul (.var 0) (.const 0)) (.neg (.mul (.var 1) (.const 0)))))))))))))
      fun v => xp_re1 (v 0) (v 1) b,
    RE.eqv [(u).re, (u).im]
      (e1 := (.add (.mul (.const 2) (.add (.mul (.add (.const (invSucc 3)) (.var 0)) (.add (.add (.const b) (.var 1)) (.neg (.const 0)))) (.mul (.add (.const b) (.var 1)) (.add (.add (.const (invSucc 3)) (.var 0)) (.neg (.const (invSucc 1))))))) (.mul (.const 0) (.add (.mul (.add (.const (invSucc 3)) (.var 0)) (.add (.add (.const (invSucc 3)) (.var 0)) (.neg (.const (invSucc 1))))) (.neg (.mul (.add (.const b) (.var 1)) (.add (.add (.const b) (.var 1)) (.neg (.const 0)))))))))
      (e2 := (.add (.const 0) (.add (.mul (.var 0) (.add (.const (4 * b)) (.add (.mul (.var 0) (.add (.const 0) (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 0))))) (.mul (.var 1) (.add (.const 2) (.add (.mul (.var 0) (.const 0)) (.neg (.mul (.var 1) (.const 0))))))))) (.mul (.var 1) (.add (.const 0) (.add (.mul (.var 0) (.add (.const 2) (.add (.mul (.var 0) (.const 0)) (.neg (.mul (.var 1) (.const 0)))))) (.neg (.mul (.var 1) (.add (.const 0) (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 0))))))))))))
      fun v => xp_re2 (v 0) (v 1) b⟩

/-- **`Q̂ = A·(T + T̄(−·)) + 1/2`.** -/
abbrev Qhat (b : Q) (tab : List CQ) : List CQ := addP (mulP (Apoly b) (addP tab (tabR tab))) [(invSucc 1, 0)]

theorem xierr_alg (A L S H : C) : Eqv ((A * L + H) + -(A * S + H)) (A * (L + -S)) :=
  ⟨RE.eqvQ [(A).re, (A).im, (L).re, (L).im, (S).re, (S).im, (H).re, (H).im]
      (e1 := (.add (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 6)) (.neg (.add (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)))))
      (e2 := (.add (.mul (.var 0) (.add (.var 2) (.neg (.var 4)))) (.neg (.mul (.var 1) (.add (.var 3) (.neg (.var 5)))))))
      (by decide +kernel),
    RE.eqvQ [(A).re, (A).im, (L).re, (L).im, (S).re, (S).im, (H).re, (H).im]
      (e1 := (.add (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 7)) (.neg (.add (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))))
      (e2 := (.add (.mul (.var 0) (.add (.var 3) (.neg (.var 5)))) (.mul (.var 1) (.add (.var 2) (.neg (.var 4))))))
      (by decide +kernel)⟩

theorem addz2_alg (c : C) : Eqv (c + ofR (R.ofQ 0)) c :=
  ⟨RE.eqvQ [(c).re, (c).im]
      (e1 := (.add (.var 0) (.const 0)))
      (e2 := (.var 0))
      (by decide +kernel),
    RE.eqvQ [(c).re, (c).im]
      (e1 := (.add (.var 1) (.const 0)))
      (e2 := (.var 1))
      (by decide +kernel)⟩

/-- **The model of `ξ` on the disc.** -/
theorem xi_model {b : Q} {ps : List PD} (hr : runP b ps 0 = true) (hl : ps.length = 2000) {tab : List CQ} {tol : Q}
    (ht : tabOK ps tab tol = true) (heR : expOK (rhoM * 3) 30 = true) {u : C}
    (hρ1 : R.Le (n1 u) (R.ofQ rhoM)) (hv1 : R.Le (vB b + u).re (R.ofQ (invSucc 1)))
    (hN1 : R.Le (n1 (vB b + u)) (R.ofQ wN))
    (hρ2 : R.Le (n1 (-conj u)) (R.ofQ rhoM)) (hv2 : R.Le (vB b + -conj u).re (R.ofQ (invSucc 1)))
    (hN2 : R.Le (n1 (vB b + -conj u)) (R.ofQ wN)) :
    R.Le (n1 (Xi (vB b + u) + -evalP (Qhat b tab) u))
      (n1 (evalP (Apoly b) u) * R.ofQ ((E1m ps + tol) + (E1m ps + tol))) := by
  have t1 := I_tab hr hl ht heR hρ1 hv1 hN1
  have t2 := I2_tab hr hl ht heR hρ2 hv2 hN2
  have eQ : Eqv (evalP (Qhat b tab) u) (evalP (Apoly b) u * (evalP tab u + evalP (tabR tab) u) + hf) :=
    eqv_trans (evalP_add _ _ u) (add_respects (eqv_trans (evalP_mul _ _ u) (mul_respects (eqv_refl _)
      (evalP_add _ _ u))) (eqv_trans (add_respects (eqv_refl _) (mul_zero_alg u)) (addz2_alg _)))
  have eX : Eqv (Xi (vB b + u)) (evalP (Apoly b) u * Lz (vB b + u) + hf) :=
    add_respects (mul_respects (apoly_alg b u) (eqv_refl _)) (eqv_refl _)
  refine R.le_of_eqv_of_le (n1_respects (eqv_trans (add_respects eX (neg_respects eQ)) (xierr_alg _ _ _ _)))
    (R.le_trans (n1_mul_le _ _) (R.mul_le_mul_left (n1_nonneg _) ?_))
  exact R.le_of_eqv_of_le (n1_respects (lzerr_alg _ _ _ _)) (normAddB t1 t2)

/-! ## A tile -/

/-- The lower bound of `‖Q̂(u₀ + v)‖` for `‖v‖ ≤ r`. -/
def lowQ (r : Q) : List CQ → Q
  | [] => -1
  | c :: cs => qcNrm c + -(r * bndP r cs)

theorem lowQ_spec {r : Q} {v : C} (hv : R.Le (n1 v) (R.ofQ r)) :
    ∀ p : List CQ, R.Le (R.ofQ (lowQ r p)) (n1 (evalP p v))
  | [] => R.le_trans (R.ofQ_le (show Q.Le (-1) 0 by decide)) (n1_nonneg _)
  | c :: cs => evalP_lower hv c cs

/-- The tile's lower bound, error, and check. -/
abbrev tileLow (b : Q) (tab : List CQ) (u0 : CQ) (r : Q) : Q := lowQ r (shiftP u0 (Qhat b tab))
abbrev tileErr (b : Q) (u0 : CQ) (r Eb : Q) : Q := bndP r (shiftP u0 (Apoly b)) * (Eb + Eb)

def tileOK (b : Q) (tab : List CQ) (Eb : Q) (u0 : CQ) (r : Q) : Bool :=
  decide (Q.Le 0 r) && decide (Q.Lt 0 (tileLow b tab u0 r + -tileErr b u0 r Eb))

/-- The centre's condition `|1/4| + |b| + ρ ≤ 9`. -/
def ctrOK (b : Q) : Bool := decide (Q.Le (Q.abs (invSucc 3) + Q.abs b + rhoM) wN)

theorem xp_re3 (v0 a : Q) :
    Q.Eqv (v0) ((a) + ((v0) + (-(a)))) := by pring

theorem xp_re4 (v0 v1 a : Q) :
    Q.Eqv (v1) ((a) + ((v1) + (-(a)))) := by pring

theorem udec_alg (u : C) (u0 : CQ) : Eqv u (cq u0.1 u0.2 + (u + -cq u0.1 u0.2)) :=
  ⟨RE.eqv [(u).re, (u).im]
      (e1 := (.var 0))
      (e2 := (.add (.const u0.1) (.add (.var 0) (.neg (.const u0.1)))))
      fun v => xp_re3 (v 0) u0.1,
    RE.eqv [(u).re, (u).im]
      (e1 := (.var 1))
      (e2 := (.add (.const u0.2) (.add (.var 1) (.neg (.const u0.2)))))
      fun v => xp_re4 (v 0) (v 1) u0.2⟩

theorem trix_alg (X P : C) : Eqv P (X + -(X + -P)) :=
  ⟨RE.eqvQ [(X).re, (X).im, (P).re, (P).im]
      (e1 := (.var 2))
      (e2 := (.add (.var 0) (.neg (.add (.var 0) (.neg (.var 2))))))
      (by decide +kernel),
    RE.eqvQ [(X).re, (X).im, (P).re, (P).im]
      (e1 := (.var 3))
      (e2 := (.add (.var 1) (.neg (.add (.var 1) (.neg (.var 3))))))
      (by decide +kernel)⟩

/-- **One tile**: under `tileOK`, `‖ξ(2w)‖ ≥ tileLow − tileErr` on the ball `‖u − u₀‖ ≤ r`, for every `u` of
the model's region `‖u‖ ≤ ρ`, `|Re u| ≤ 1/4`. -/
theorem xp_re5 (v0 E : Q) :
    Q.Eqv (((v0) + (E)) + (-(E))) (v0) := by pring

theorem tile_nz {b : Q} {ps : List PD} (hr : runP b ps 0 = true) (hl : ps.length = 2000) {tab : List CQ} {tol Eb : Q}
    (ht : tabOK ps tab tol = true) (heR : expOK (rhoM * 3) 30 = true) (hEb : Q.Le (E1m ps + tol) Eb)
    (hc : ctrOK b = true) {u0 : CQ} {r : Q} {u : C} (hu : R.Le (n1 (u + -cqc u0)) (R.ofQ r))
    (hρ1 : R.Le (n1 u) (R.ofQ rhoM)) (hre4 : R.Le (R.abs u.re) (R.ofQ (invSucc 3))) :
    R.Le (R.ofQ (tileLow b tab u0 r + -tileErr b u0 r Eb)) (n1 (Xi (vB b + u))) := by
  have h4 : Q.Le (Q.abs (invSucc 3) + Q.abs b + rhoM) wN := by exact of_decide_eq_true hc
  have eu := udec_alg u u0
  have hρ2 : R.Le (n1 (-conj u)) (R.ofQ rhoM) := R.le_of_eqv_of_le (R.eqv_trans (n1_neg _) (norm_conj _)) hρ1
  have hv1 : R.Le (vB b + u).re (R.ofQ (invSucc 1)) := by
    show R.Le (R.ofQ (invSucc 3) + u.re) _
    refine R.le_trans (R.add_le_add (R.le_refl _) (R.le_trans (R.le_abs_self' _) hre4)) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (invSucc 3)) (.const (invSucc 3))) (e2 := .const (invSucc 1))
      fun _ => show Q.Eqv (invSucc 3 + invSucc 3) (invSucc 1) by decide))
  have hv2 : R.Le (vB b + -conj u).re (R.ofQ (invSucc 1)) := by
    show R.Le (R.ofQ (invSucc 3) + -u.re) _
    refine R.le_trans (R.add_le_add (R.le_refl _) (R.le_trans (R.le_trans (R.le_abs_self' _)
      (R.le_of_eqv (R.abs_neg_eqv _))) hre4)) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (invSucc 3)) (.const (invSucc 3))) (e2 := .const (invSucc 1))
      fun _ => show Q.Eqv (invSucc 3 + invSucc 3) (invSucc 1) by decide))
  have hVb : R.Le (n1 (vB b)) (R.ofQ (Q.abs (invSucc 3) + Q.abs b)) := norm_cq _ _
  have hN1 : R.Le (n1 (vB b + u)) (R.ofQ wN) := R.le_trans (normAddB hVb hρ1) (R.ofQ_le h4)
  have hN2 : R.Le (n1 (vB b + -conj u)) (R.ofQ wN) := R.le_trans (normAddB hVb hρ2) (R.ofQ_le h4)
  have hm := xi_model hr hl ht heR hρ1 hv1 hN1 hρ2 hv2 hN2
  have t1 := I_tab hr hl ht heR hρ1 hv1 hN1
  have hE0 : Q.Le 0 (E1m ps + tol) := R.le_of_ofQ_le (R.le_trans (n1_nonneg _) t1)
  have hEb0 : Q.Le 0 (Eb + Eb) := Q.add_nonneg (Q.le_trans hE0 hEb) (Q.le_trans hE0 hEb)
  -- the shifted polynomials
  have hA : R.Le (n1 (evalP (Apoly b) u)) (R.ofQ (bndP r (shiftP u0 (Apoly b)))) :=
    R.le_of_eqv_of_le (n1_respects (eqv_trans (evalP_respects _ eu) (eqv_symm (evalP_shift u0 _ _))))
      (evalP_bound hu _)
  have hEb' : R.Le (R.ofQ ((E1m ps + tol) + (E1m ps + tol))) (R.ofQ (Eb + Eb)) := R.ofQ_le (Q.add_le_add hEb hEb)
  have herr : R.Le (n1 (Xi (vB b + u) + -evalP (Qhat b tab) u)) (R.ofQ (tileErr b u0 r Eb)) :=
    R.le_trans hm (R.le_trans (R.mul_le_mul_left (n1_nonneg _) hEb') (R.le_trans
      (R.mul_le_mul_right_r hA (R.ofQ_le hEb0)) (R.le_of_eqv (RE.eqv []
        (e1 := .mul (.const (bndP r (shiftP u0 (Apoly b)))) (.const (Eb + Eb))) (e2 := .const (tileErr b u0 r Eb))
        fun _ => Q.eqv_refl' _))))
  have eQs : Eqv (evalP (Qhat b tab) u) (evalP (shiftP u0 (Qhat b tab)) (u + -cqc u0)) :=
    eqv_trans (evalP_respects _ eu) (eqv_symm (evalP_shift u0 _ _))
  have hL : R.Le (R.ofQ (tileLow b tab u0 r)) (n1 (evalP (Qhat b tab) u)) :=
    R.le_of_le_of_eqv (lowQ_spec hu _) (R.eqv_symm (n1_respects eQs))
  have tri : R.Le (n1 (evalP (Qhat b tab) u)) (n1 (Xi (vB b + u)) + R.ofQ (tileErr b u0 r Eb)) :=
    R.le_of_eqv_of_le (n1_respects (trix_alg (Xi (vB b + u)) _)) (R.le_trans (n1_add_le _ _)
      (R.add_le_add (R.le_refl _) (R.le_of_eqv_of_le (n1_neg _) herr)))
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (tileLow b tab u0 r + -tileErr b u0 r Eb))
    (e2 := .add (.const (tileLow b tab u0 r)) (.neg (.const (tileErr b u0 r Eb)))) fun _ => Q.eqv_refl' _))
    (R.le_trans (R.add_le_add (R.le_trans hL tri) (R.le_refl _)) (R.le_of_eqv ?_))
  exact RE.eqv [n1 (Xi (vB b + u))] (e1 := .add (.add (.var 0) (.const (tileErr b u0 r Eb))) (.neg (.const (tileErr b u0 r Eb))))
    (e2 := .var 0) fun v => xp_re5 (v 0) (tileErr b u0 r Eb)


end C

end TDLean.PureReal
