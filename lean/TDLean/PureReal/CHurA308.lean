/-
  TDLean.PureReal.CHurA308 -- **H350: the first pieces of the Hurwitz chain, with no axioms at all** (the parts of
  `TDLean.Constructive.CxJensen`, `CxZetaArg` and `CxEMPoly` that the Hurwitz dichotomy and the zero certificates
  use): the coefficients `C.plin` of `Π (x − zⱼ)` (`C.peval_plin`), the sharper Taylor approximation
  (`C.poly_approx2`: `‖F(z) − η q(z − z₀)‖ ≤ 2c_R + η(4m+4)^{−N}`), exact bounds for powers of `1/(a+1)`
  (`C.qpw_invE_le`), and the degree budget `C.z_budget` (`2c_R + (4m+4)^{−N} ≤ 1/(D+1)` for `N = zDeg m B D`; the
  degree is a bit length, `NLog.blen`, instead of `Nat.log2`).

  Guards: `TDLean/Audit/PureRealWave450.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CFactor308
import TDLean.PureReal.CPoly308
import TDLean.PureReal.CPolyApprox308
import TDLean.PureReal.CTaylorRep
import TDLean.PureReal.CKnData308
import TDLean.PureReal.CXiStep
import TDLean.PureReal.CZetaDeriv
import TDLean.PureReal.CGauss
import TDLean.PureReal.LogBits

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

theorem jl1 (x z P Q : C) : Eqv ((x + -z) * (P * Q)) (P * ((x + -z) * Q)) :=
  ⟨RE.eqvQ [x.re, x.im, z.re, z.im, P.re, P.im, Q.re, Q.im]
    (e1 := (.add (.mul (.add (.var 0) (.neg (.var 2))) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))) (.neg (.mul (.add (.var 1) (.neg (.var 3))) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))))))
    (e2 := (.add (.mul (.var 4) (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 6)) (.neg (.mul (.add (.var 1) (.neg (.var 3))) (.var 7))))) (.neg (.mul (.var 5) (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 7)) (.mul (.add (.var 1) (.neg (.var 3))) (.var 6))))))) (by decide +kernel),
  RE.eqvQ [x.re, x.im, z.re, z.im, P.re, P.im, Q.re, Q.im]
    (e1 := (.add (.mul (.add (.var 0) (.neg (.var 2))) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))) (.mul (.add (.var 1) (.neg (.var 3))) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))))))
    (e2 := (.add (.mul (.var 4) (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 7)) (.mul (.add (.var 1) (.neg (.var 3))) (.var 6)))) (.mul (.var 5) (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 6)) (.neg (.mul (.add (.var 1) (.neg (.var 3))) (.var 7))))))) (by decide +kernel)⟩

theorem jl2 (x z P Q : C) : Eqv ((x + -z) * (P * Q)) (((x + -z) * P) * Q) :=
  ⟨RE.eqvQ [x.re, x.im, z.re, z.im, P.re, P.im, Q.re, Q.im]
    (e1 := (.add (.mul (.add (.var 0) (.neg (.var 2))) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))) (.neg (.mul (.add (.var 1) (.neg (.var 3))) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))))))
    (e2 := (.add (.mul (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 4)) (.neg (.mul (.add (.var 1) (.neg (.var 3))) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 5)) (.mul (.add (.var 1) (.neg (.var 3))) (.var 4))) (.var 7))))) (by decide +kernel),
  RE.eqvQ [x.re, x.im, z.re, z.im, P.re, P.im, Q.re, Q.im]
    (e1 := (.add (.mul (.add (.var 0) (.neg (.var 2))) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))) (.mul (.add (.var 1) (.neg (.var 3))) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))))))
    (e2 := (.add (.mul (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 4)) (.neg (.mul (.add (.var 1) (.neg (.var 3))) (.var 5)))) (.var 7)) (.mul (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 5)) (.mul (.add (.var 1) (.neg (.var 3))) (.var 4))) (.var 6)))) (by decide +kernel)⟩

theorem jl3 (z x : C) : Eqv (-z + x) (x + -z) :=
  ⟨RE.eqvQ [z.re, z.im, x.re, x.im]
    (e1 := (.add (.neg (.var 0)) (.var 2)))
    (e2 := (.add (.var 2) (.neg (.var 0)))) (by decide +kernel),
  RE.eqvQ [z.re, z.im, x.re, x.im]
    (e1 := (.add (.neg (.var 1)) (.var 3)))
    (e2 := (.add (.var 3) (.neg (.var 1)))) (by decide +kernel)⟩

/-! ## Products over root lists -/

/-- The coefficients of `Π (x − zⱼ)`. -/
def plin : List C → List C
  | [] => [ofR (R.ofQ 1)]
  | z :: zs => pmulLin (-z) (plin zs)

theorem peval_plin : ∀ (zs : List C) (x : C), Eqv (peval (plin zs) x) (prodLin zs x)
  | [], x => fc3 _ x
  | z :: zs, x => eqv_trans (peval_pmulLin _ _ x) (mul_respects (jl3 z x) (peval_plin zs x))

/-! ## Norm facts -/

/-! ## The Cauchy estimate from boundary values -/

/-! ## Jensen's inequality -/

theorem norm_invSucc_le (i : Nat) : R.Le (n1 (ofR (R.ofQ (invSucc i)))) (R.ofQ 1) :=
  R.le_of_eqv_of_le (R.eqv_trans (n1_ofR _) (R.abs_of_nonneg' (R.ofQ_le (Q.invSucc_nonneg i))))
    (R.ofQ_le (Q.invSucc_le_one i))


/-! ## The sharper approximation -/

theorem eta_pow_bd {u : C} {m K N : Nat} (hu : R.Le (n1 u) (R.ofQ (invSucc (4 * m + 3)))) :
    R.Le (n1 (ofR (R.ofQ (invSucc K)) * pow u N)) (R.ofQ (invSucc K * Q.qpw (invSucc (4 * m + 3)) N)) :=
  R.le_trans (n1_mul_le _ _) (R.le_trans (rmul_le2 (R.le_of_eqv (R.eqv_trans (n1_ofR _)
    (R.abs_of_nonneg' (R.ofQ_le (Q.invSucc_nonneg K))))) (R.le_trans (n1_pow_le_pw _ N)
      (R.le_trans (R.pw_mono (n1_nonneg _) hu N) (R.le_of_eqv (pw_ofQ _ N)))) (R.ofQ_le (Q.invSucc_nonneg K))
      (n1_nonneg _)) (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _))))

theorem approx_combine {A T E : C} {X Y : R} (hT : R.Le (n1 (A + -T)) X) (hE : R.Le (n1 E) Y) :
    R.Le (n1 (A + -(T + E))) (X + Y) :=
  R.le_trans (R.le_of_eqv (n1_respects (pa3 _ _ _))) (R.le_trans (n1_add_le _ _)
    (R.add_le_add hT (R.le_trans (R.le_of_eqv (n1_neg _)) hE)))

/-- **`‖F(z) − η q(z − z₀)‖ ≤ 2 c_R + η (4m+4)^{−N}`.** -/
theorem poly_approx2 {m : Nat} {z0 z : C}
    (hz4 : R.Le (n1 (z + -z0)) (R.ofQ (invSucc (4 * m + 3)))) {F F' : C → C}
    {ωF ωu : Nat → Nat} {BF BF' BS : Nat}
    (hF : HasDerivOnD (DB z0 m) (fun w _ => F w) (fun w _ => F' w) ωF)
    (hFe : ∀ {a b : C}, Eqv a b → Eqv (F a) (F b))
    (hF'e : ∀ {a b : C}, Eqv a b → Eqv (F' a) (F' b))
    (hBF : ∀ w, DB z0 m w → R.Le (n1 (F w)) (R.ofQ (qn BF)))
    (hBF' : ∀ w, DB z0 m w → R.Le (n1 (F' w)) (R.ofQ (qn BF')))
    (hFuc : ∀ k z w, DS z0 m z → DS z0 m w → R.Le (n1 (z + -w)) (R.ofQ (invSucc (ωu k))) →
      R.Le (n1 (F z + -F w)) (R.ofQ (invSucc k)))
    (hFB : ∀ w, DS z0 m w → R.Le (n1 (F w)) (R.ofQ (qn BS))) (K N : Nat) :
    R.Le (n1 (F z + -(ofR (R.ofQ (invSucc K)) * peval (mpoly (tcoef hFuc hFB) K N) (z + -z0))))
      (R.ofQ (cR m BS N + cR m BS N) + R.ofQ (invSucc K * Q.qpw (invSucc (4 * m + 3)) N)) :=
  R.le_of_eqv_of_le (n1_respects (add_respects (eqv_refl _) (neg_respects (peval_mpoly _ K N _))))
    (approx_combine (taylor_rep hz4 hF hFe hF'e hBF hBF' hFuc hFB N) (eta_pow_bd hz4))

/-! ## Exact powers of `1/(a+1)` -/

/-- The two power functions of the tower agree. -/
theorem qpwQ_eq (q : Q) : ∀ N, Q.qpw q N = qpw q N
  | 0 => rfl
  | N + 1 => congrArg (fun x => x * q) (qpwQ_eq q N)

theorem qpw_invE_le {a N L : Nat} (h : L + 1 ≤ (a + 1) ^ N) : Q.Le (qpw (invSucc a) N) (invSucc L) := by
  have hc := qpw_inv_pow a N
  have e1 : Q.Eqv (qpw (invSucc a) N) ((qn (L + 1) * qpw (invSucc a) N) * invSucc L) := by
    generalize qpw (invSucc a) N = B; pring
  have e2 : Q.Eqv ((qn ((a + 1) ^ N) * qpw (invSucc a) N) * invSucc L) (invSucc L) := by
    have e3 : Q.Eqv (qn ((a + 1) ^ N) * qpw (invSucc a) N) 1 :=
      Q.eqv_trans' (by generalize qn ((a + 1) ^ N) = A; generalize qpw (invSucc a) N = B; pring) hc
    refine Q.eqv_trans' (Q.mul_respects e3 (Q.eqv_refl' _)) ?_
    generalize invSucc L = I; pring
  have hle : Q.Le (qn (L + 1) * qpw (invSucc a) N) (qn ((a + 1) ^ N) * qpw (invSucc a) N) :=
    Q.mul_le_mul (Q.ofNat_nonneg _) (mq_le_of h) (qpw_nonneg' (Q.invSucc_nonneg a) N) (Q.le_refl _)
  refine Q.le_of_eqv_of_le (Q.eqv_symm' e1) ?_
  refine Q.le_trans (Q.mul_le_mul (Q.mul_nonneg (Q.ofNat_nonneg _) (qpw_nonneg' (Q.invSucc_nonneg a) N)) hle
    (Q.invSucc_nonneg L) (Q.le_refl _)) (Q.le_of_eqv e2)

theorem Q_qpw_inv_le {a N L : Nat} (h : L + 1 ≤ (a + 1) ^ N) : Q.Le (Q.qpw (invSucc a) N) (invSucc L) := by
  rw [qpwQ_eq]; exact qpw_invE_le h

/-! ## The degree -/

/-- The constant `A = 2B · 2(2m+2) · 16 = 128 B (m+1)` of the Taylor remainder. -/
abbrev zAc (m BS : Nat) : Nat := BS * (m + 1) * 128
/-- The degree `blen(A (2D+2)) + 1` -- logarithmic in the bounds. -/
abbrev zDeg (m BS D : Nat) : Nat := NLog.blen (zAc m BS * (2 * D + 1 + 1)) + 1

theorem zAc_pos {m BS : Nat} (hBS : 1 ≤ BS) : 1 ≤ zAc m BS :=
  Nat.mul_le_mul (Nat.mul_le_mul hBS (Nat.le_add_left 1 m)) (Nat.le_add_left 1 127)

theorem zDeg_spec (m BS D : Nat) (hBS : 1 ≤ BS) : zAc m BS * (2 * D + 1 + 1) + 1 ≤ 2 ^ zDeg m BS D :=
  (NLog.blen_spec (Nat.mul_le_mul (zAc_pos hBS) (Nat.le_add_left 1 _))).2

theorem z_budget (m BS D : Nat) (hBS : 1 ≤ BS) :
    Q.Le (cR m BS (zDeg m BS D) + cR m BS (zDeg m BS D) + invSucc 0 * Q.qpw (invSucc (4 * m + 3)) (zDeg m BS D))
      (invSucc D) := by
  have hs := zDeg_spec m BS D hBS
  have hA := zAc_pos (m := m) hBS
  generalize zDeg m BS D = N at hs ⊢
  generalize hZ : zAc m BS = Z at hs hA
  have hcR : Q.Eqv (cR m BS N + cR m BS N) (qn Z * qpw (invSucc 1) N) := by
    rw [← hZ]; unfold cR zAc; generalize qpw (invSucc 1) N = P; pring
  have h1 : Q.Le (cR m BS N + cR m BS N) (invSucc (2 * D + 1)) := by
    have hq := qpw_invE_le (a := 1) (L := Z * (2 * D + 1 + 1)) (N := N) hs
    refine Q.le_of_eqv_of_le (Q.eqv_symm' hcR) (Q.le_trans (Q.mul_le_mul (Q.ofNat_nonneg _) (Q.le_refl _)
      (qpw_nonneg' (Q.invSucc_nonneg 1) _) hq) (Q.ofNat_mul_invSucc_le (Nat.le_succ _)))
  have h2 : Q.Le (invSucc 0 * Q.qpw (invSucc (4 * m + 3)) N) (invSucc (2 * D + 1)) := by
    have hp : 2 ^ N ≤ (4 * m + 3 + 1) ^ N :=
      Nat.pow_le_pow_left (Nat.le_add_left 2 (4 * m + 2)) _
    have hL : 2 * D + 1 + 1 ≤ Z * (2 * D + 1 + 1) := Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm)
      (Nat.mul_le_mul hA (Nat.le_refl _))
    have hq := Q_qpw_inv_le (a := 4 * m + 3) (L := 2 * D + 1) (N := N)
      (Nat.le_trans hL (Nat.le_trans (Nat.le_succ _) (Nat.le_trans hs hp)))
    exact Q.le_of_eqv_of_le (Q.eqv_symm' (show Q.Eqv (invSucc 0 * Q.qpw (invSucc (4 * m + 3)) N)
      (Q.qpw (invSucc (4 * m + 3)) N) by generalize Q.qpw (invSucc (4 * m + 3)) N = P; pring)) hq
  exact Q.le_trans (Q.add_le_add h1 h2) (Q.le_of_eqv (Q.invSucc_double D))

end C

end TDLean.PureReal
