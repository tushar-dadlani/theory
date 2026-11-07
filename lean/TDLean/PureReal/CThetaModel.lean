/-
  TDLean.PureReal.CThetaModel -- **H130: the polynomial model of `I(w)` around a centre, with no axioms at all** (the
  parts of `TDLean.Constructive.CxThetaModel` the RH chain uses): for a centre `w₀ = 1/4 + ib` with its checked run of
  2000 pieces and `w = w₀ + h`, `‖h‖ ≤ ρ`, `Re w ≤ 1/2`, `‖w‖ ≤ 121/8`,
  `‖I(w) − P_b(h)‖ ≤ E_trunc + Σ e_j + T_K(ρ)·Σⱼ X̄ⱼ(ρ) + M_K(ρ)` (**`C.I_model`**), where `P_b(h)` (`C.Prat`) has
  rational coefficients computed from the certificate; the four errors are the truncation of `C.Iw_truncQ`, the
  midpoint errors of the error certificate `C.datE` (`TDLean.PureReal.PThEAll`), the tail of `e^{hm}` after degree
  `K` (`C.tail_boundT`) and the radii of the certified moments (`C.mom_err`). Norms are `n1 = |re| + |im|`.

  Guards: `TDLean/Audit/PureRealWave170.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CThetaSeries
import TDLean.PureReal.CThetaTrunc
import TDLean.PureReal.CXi15Trunc
import TDLean.PureReal.CFdPoint
import TDLean.PureReal.PThEAll

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)


namespace C

/-! ## Small bounds -/

theorem pw_le {x : R} {c : Q} (h0 : R.Le (R.ofQ 0) x) (hx : R.Le x (R.ofQ c)) : ∀ n, R.Le (R.pw x n) (R.ofQ (qpw c n))
  | 0 => R.le_refl _
  | n + 1 => prod_hi (pw_le h0 hx n) hx (R.pw_nonneg h0 n) h0

theorem normWq {q : Q} (hq : Q.Le 0 q) : R.Le (n1 (ofR (R.ofQ q))) (R.ofQ q) :=
  R.le_of_eqv_of_le (R.eqv_trans (n1_ofR _) (R.abs_of_nonneg' (R.ofQ_le hq))) (R.le_refl _)

theorem norm_pow_le {h : C} {ρ : Q} (hρ : R.Le (n1 h) (R.ofQ ρ)) : ∀ k, R.Le (n1 (pow h k)) (R.ofQ (qpw ρ k))
  | 0 => normWq (by decide)
  | k + 1 => normMulB (norm_pow_le hρ k) hρ

theorem decomp_alg (z : C) (a b : Q) : Eqv z ((z + -cq a b) + cq a b) :=
  ⟨RE.eqvQ [(z).re, (z).im, R.ofQ a]
      (e1 := (.var 0))
      (e2 := (.add (.add (.var 0) (.neg (.var 2))) (.var 2)))
      (by decide +kernel),
    RE.eqvQ [(z).re, (z).im, R.ofQ b]
      (e1 := (.var 1))
      (e2 := (.add (.add (.var 1) (.neg (.var 2))) (.var 2)))
      (by decide +kernel)⟩

theorem normG_le {z : C} {a b r : Q} (h : InB z a b r) : R.Le (n1 z) (R.ofQ (r + (Q.abs a + Q.abs b))) :=
  R.le_of_eqv_of_le (n1_respects (decomp_alg z a b)) (normAddB h (norm_cq a b))

/-! ## The tail of `e^{hm}` -/

/-- `T_K(ρ) = ρ'^{K+1} e^{ρ'}/(K+1)!`, `ρ' = 3ρ`. -/
abbrev TB (ρ eR : Q) (K : Nat) : Q := tm (qn 1) (K + 1) * (qpw (ρ * qn 3) (K + 1) * eR)

theorem rem_bound {h : C} {ρ eR : Q} (hρ : R.Le (n1 h) (R.ofQ ρ)) (heR : R.Le (R.exp (R.ofQ (ρ * qn 3))) (R.ofQ eR))
    {m : Q} (hm0 : Q.Le 0 m) (hm3 : Q.Le m (qn 3)) (K : Nat) :
    R.Le (n1 (cexp (h * ofR (R.ofQ m)) + -psumN ecoef (h * ofR (R.ofQ m)) K)) (R.ofQ (TB ρ eR K)) := by
  have hz : R.Le (n1 (h * ofR (R.ofQ m))) (R.ofQ (ρ * qn 3)) :=
    normMulB hρ (R.le_trans (normWq hm0) (R.ofQ_le hm3))
  refine R.le_trans (exp_remKs _ K) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (tm_nonneg 1 _))
    (prod_hi (pw_le (n1_nonneg _) hz (K + 1)) (R.le_trans (R.exp_mono hz) heR) (R.pw_nonneg (n1_nonneg _) _)
      (R.exp_nonneg _))) (R.le_of_eqv ?_))
  exact R.ofQ_mulE _ _

/-- The bounds of the stored values, and of `X(h)`. -/
abbrev gb0 (p : PD) : Q := sE0 + (Q.abs (qS p.2.1.1) + Q.abs (qS p.2.1.2))
abbrev gb1 (p : PD) : Q := sE1 + (Q.abs (qS p.2.2.1.1) + Q.abs (qS p.2.2.1.2))
abbrev gb2 (p : PD) : Q := sE2 + (Q.abs (qS p.2.2.2.1) + Q.abs (qS p.2.2.2.2))
abbrev XBp (ρ : Q) (p : PD) : Q := qW2 * gb0 p + qW3 * (gb2 p + (ρ + ρ) * gb1 p + ρ * ρ * gb0 p)

def XBsum (ρ : Q) : List PD → Q
  | [] => 0
  | p :: ps => XBp ρ p + XBsum ρ ps

theorem xb_le {b : Q} {p : PD} (hc : chkP b p = true) {h : C} {ρ : Q} (hρ : R.Le (n1 h) (R.ofQ ρ)) :
    R.Le (n1 (Xp b h (pMid p.1))) (R.ofQ (XBp ρ p)) := by
  obtain ⟨g0, g1, g2⟩ := chkP_spec hc
  have n0 := normG_le g0
  have n1 := normG_le g1
  have n2 := normG_le g2
  exact normAddB (normMulB (normWq (by decide)) n0) (normMulB (normWq (by decide))
    (normAddB (normAddB n2 (normMulB (normAddB hρ hρ) n1)) (normMulB (normMulB hρ hρ) n0)))

theorem tb_zero (T : Q) : Q.Eqv 0 (T * 0) := by pring

theorem tb_dist (T x y : Q) : Q.Eqv (T * x + T * y) (T * (x + y)) := by pring

/-- **The tail**: `‖Σⱼ (e^{hm_j} − Σ_{k≤K})X_j‖ ≤ T_K(ρ)·Σⱼ X̄ⱼ`. -/
theorem tail_boundT (b : Q) {h : C} {ρ eR : Q} (hρ : R.Le (n1 h) (R.ofQ ρ))
    (heR : R.Le (R.exp (R.ofQ (ρ * qn 3))) (R.ofQ eR)) (K : Nat) (hT : Q.Le 0 (TB ρ eR K)) :
    ∀ (ps : List PD) (a : Nat), runP b ps a = true → a + ps.length ≤ 2000 →
      R.Le (n1 (lsumP (fun m => (cexp (h * ofR (R.ofQ m)) + -psumN ecoef (h * ofR (R.ofQ m)) K) * Xp b h m) ps))
        (R.ofQ (TB ρ eR K * XBsum ρ ps)) := by
  intro ps
  induction ps with
  | nil =>
    intro _ _ _
    refine R.le_trans (normWq (Q.le_refl 0)) (R.ofQ_le (Q.le_of_eqv ?_))
    exact tb_zero _
  | cons p ps ih =>
    intro a hr hl
    have h' : (decide (p.1 = a) && chkP b p && runP b ps (a + 1)) = true := hr
    have b1 := xe_band h'
    have b2 := xe_band b1.1
    have he : p.1 = a := of_decide_eq_true b2.1
    have hc := b2.2
    have hr' := b1.2
    have hl' : a + 1 + ps.length ≤ 2000 := by rw [len_succ_eq a p ps]; exact hl
    have hj : p.1 < 2000 := by rw [he]; exact Nat.le_trans (Nat.le_add_right (a + 1) _) hl'
    have t := normMulB (rem_bound hρ heR (pMid_nonneg p.1) (pMid_le3 hj) K) (xb_le hc hρ)
    refine R.le_trans (normAddB t (ih (a + 1) hr' hl')) (R.ofQ_le (Q.le_of_eqv ?_))
    exact tb_dist _ _ _

/-! ## Moments to rationals -/

theorem cflin_alg (a P h W2 W3 M0 M1 M2 C0 C1 C2 : C) :
    Eqv (a * P * (W2 * M0 + W3 * (M2 + (h + h) * M1 + h * h * M0)) + -(a * P * (W2 * C0 + W3 * (C2 + (h + h) * C1 + h * h * C0))))
      (a * P * (W2 * (M0 + -C0) + W3 * ((M2 + -C2) + (h + h) * (M1 + -C1) + h * h * (M0 + -C0)))) :=
  ⟨RE.eqvQ [(a).re, (a).im, (P).re, (P).im, (h).re, (h).im, (W2).re, (W2).im, (W3).re, (W3).im, (M0).re, (M0).im, (M1).re, (M1).im, (M2).re, (M2).im, (C0).re, (C0).im, (C1).re, (C1).im, (C2).re, (C2).im]
      (e1 := (.add (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.add (.mul (.var 6) (.var 10)) (.neg (.mul (.var 7) (.var 11)))) (.add (.mul (.var 8) (.add (.add (.var 14) (.add (.mul (.add (.var 4) (.var 4)) (.var 12)) (.neg (.mul (.add (.var 5) (.var 5)) (.var 13))))) (.add (.mul (.add (.mul (.var 4) (.var 4)) (.neg (.mul (.var 5) (.var 5)))) (.var 10)) (.neg (.mul (.add (.mul (.var 4) (.var 5)) (.mul (.var 5) (.var 4))) (.var 11)))))) (.neg (.mul (.var 9) (.add (.add (.var 15) (.add (.mul (.add (.var 4) (.var 4)) (.var 13)) (.mul (.add (.var 5) (.var 5)) (.var 12)))) (.add (.mul (.add (.mul (.var 4) (.var 4)) (.neg (.mul (.var 5) (.var 5)))) (.var 11)) (.mul (.add (.mul (.var 4) (.var 5)) (.mul (.var 5) (.var 4))) (.var 10))))))))) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.add (.mul (.var 6) (.var 11)) (.mul (.var 7) (.var 10))) (.add (.mul (.var 8) (.add (.add (.var 15) (.add (.mul (.add (.var 4) (.var 4)) (.var 13)) (.mul (.add (.var 5) (.var 5)) (.var 12)))) (.add (.mul (.add (.mul (.var 4) (.var 4)) (.neg (.mul (.var 5) (.var 5)))) (.var 11)) (.mul (.add (.mul (.var 4) (.var 5)) (.mul (.var 5) (.var 4))) (.var 10))))) (.mul (.var 9) (.add (.add (.var 14) (.add (.mul (.add (.var 4) (.var 4)) (.var 12)) (.neg (.mul (.add (.var 5) (.var 5)) (.var 13))))) (.add (.mul (.add (.mul (.var 4) (.var 4)) (.neg (.mul (.var 5) (.var 5)))) (.var 10)) (.neg (.mul (.add (.mul (.var 4) (.var 5)) (.mul (.var 5) (.var 4))) (.var 11))))))))))) (.neg (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.add (.mul (.var 6) (.var 16)) (.neg (.mul (.var 7) (.var 17)))) (.add (.mul (.var 8) (.add (.add (.var 20) (.add (.mul (.add (.var 4) (.var 4)) (.var 18)) (.neg (.mul (.add (.var 5) (.var 5)) (.var 19))))) (.add (.mul (.add (.mul (.var 4) (.var 4)) (.neg (.mul (.var 5) (.var 5)))) (.var 16)) (.neg (.mul (.add (.mul (.var 4) (.var 5)) (.mul (.var 5) (.var 4))) (.var 17)))))) (.neg (.mul (.var 9) (.add (.add (.var 21) (.add (.mul (.add (.var 4) (.var 4)) (.var 19)) (.mul (.add (.var 5) (.var 5)) (.var 18)))) (.add (.mul (.add (.mul (.var 4) (.var 4)) (.neg (.mul (.var 5) (.var 5)))) (.var 17)) (.mul (.add (.mul (.var 4) (.var 5)) (.mul (.var 5) (.var 4))) (.var 16))))))))) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.add (.mul (.var 6) (.var 17)) (.mul (.var 7) (.var 16))) (.add (.mul (.var 8) (.add (.add (.var 21) (.add (.mul (.add (.var 4) (.var 4)) (.var 19)) (.mul (.add (.var 5) (.var 5)) (.var 18)))) (.add (.mul (.add (.mul (.var 4) (.var 4)) (.neg (.mul (.var 5) (.var 5)))) (.var 17)) (.mul (.add (.mul (.var 4) (.var 5)) (.mul (.var 5) (.var 4))) (.var 16))))) (.mul (.var 9) (.add (.add (.var 20) (.add (.mul (.add (.var 4) (.var 4)) (.var 18)) (.neg (.mul (.add (.var 5) (.var 5)) (.var 19))))) (.add (.mul (.add (.mul (.var 4) (.var 4)) (.neg (.mul (.var 5) (.var 5)))) (.var 16)) (.neg (.mul (.add (.mul (.var 4) (.var 5)) (.mul (.var 5) (.var 4))) (.var 17))))))))))))))
      (e2 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.add (.mul (.var 6) (.add (.var 10) (.neg (.var 16)))) (.neg (.mul (.var 7) (.add (.var 11) (.neg (.var 17)))))) (.add (.mul (.var 8) (.add (.add (.add (.var 14) (.neg (.var 20))) (.add (.mul (.add (.var 4) (.var 4)) (.add (.var 12) (.neg (.var 18)))) (.neg (.mul (.add (.var 5) (.var 5)) (.add (.var 13) (.neg (.var 19))))))) (.add (.mul (.add (.mul (.var 4) (.var 4)) (.neg (.mul (.var 5) (.var 5)))) (.add (.var 10) (.neg (.var 16)))) (.neg (.mul (.add (.mul (.var 4) (.var 5)) (.mul (.var 5) (.var 4))) (.add (.var 11) (.neg (.var 17)))))))) (.neg (.mul (.var 9) (.add (.add (.add (.var 15) (.neg (.var 21))) (.add (.mul (.add (.var 4) (.var 4)) (.add (.var 13) (.neg (.var 19)))) (.mul (.add (.var 5) (.var 5)) (.add (.var 12) (.neg (.var 18)))))) (.add (.mul (.add (.mul (.var 4) (.var 4)) (.neg (.mul (.var 5) (.var 5)))) (.add (.var 11) (.neg (.var 17)))) (.mul (.add (.mul (.var 4) (.var 5)) (.mul (.var 5) (.var 4))) (.add (.var 10) (.neg (.var 16))))))))))) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.add (.mul (.var 6) (.add (.var 11) (.neg (.var 17)))) (.mul (.var 7) (.add (.var 10) (.neg (.var 16))))) (.add (.mul (.var 8) (.add (.add (.add (.var 15) (.neg (.var 21))) (.add (.mul (.add (.var 4) (.var 4)) (.add (.var 13) (.neg (.var 19)))) (.mul (.add (.var 5) (.var 5)) (.add (.var 12) (.neg (.var 18)))))) (.add (.mul (.add (.mul (.var 4) (.var 4)) (.neg (.mul (.var 5) (.var 5)))) (.add (.var 11) (.neg (.var 17)))) (.mul (.add (.mul (.var 4) (.var 5)) (.mul (.var 5) (.var 4))) (.add (.var 10) (.neg (.var 16))))))) (.mul (.var 9) (.add (.add (.add (.var 14) (.neg (.var 20))) (.add (.mul (.add (.var 4) (.var 4)) (.add (.var 12) (.neg (.var 18)))) (.neg (.mul (.add (.var 5) (.var 5)) (.add (.var 13) (.neg (.var 19))))))) (.add (.mul (.add (.mul (.var 4) (.var 4)) (.neg (.mul (.var 5) (.var 5)))) (.add (.var 10) (.neg (.var 16)))) (.neg (.mul (.add (.mul (.var 4) (.var 5)) (.mul (.var 5) (.var 4))) (.add (.var 11) (.neg (.var 17))))))))))))))
      (by decide +kernel),
    RE.eqvQ [(a).re, (a).im, (P).re, (P).im, (h).re, (h).im, (W2).re, (W2).im, (W3).re, (W3).im, (M0).re, (M0).im, (M1).re, (M1).im, (M2).re, (M2).im, (C0).re, (C0).im, (C1).re, (C1).im, (C2).re, (C2).im]
      (e1 := (.add (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.add (.mul (.var 6) (.var 11)) (.mul (.var 7) (.var 10))) (.add (.mul (.var 8) (.add (.add (.var 15) (.add (.mul (.add (.var 4) (.var 4)) (.var 13)) (.mul (.add (.var 5) (.var 5)) (.var 12)))) (.add (.mul (.add (.mul (.var 4) (.var 4)) (.neg (.mul (.var 5) (.var 5)))) (.var 11)) (.mul (.add (.mul (.var 4) (.var 5)) (.mul (.var 5) (.var 4))) (.var 10))))) (.mul (.var 9) (.add (.add (.var 14) (.add (.mul (.add (.var 4) (.var 4)) (.var 12)) (.neg (.mul (.add (.var 5) (.var 5)) (.var 13))))) (.add (.mul (.add (.mul (.var 4) (.var 4)) (.neg (.mul (.var 5) (.var 5)))) (.var 10)) (.neg (.mul (.add (.mul (.var 4) (.var 5)) (.mul (.var 5) (.var 4))) (.var 11))))))))) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.add (.mul (.var 6) (.var 10)) (.neg (.mul (.var 7) (.var 11)))) (.add (.mul (.var 8) (.add (.add (.var 14) (.add (.mul (.add (.var 4) (.var 4)) (.var 12)) (.neg (.mul (.add (.var 5) (.var 5)) (.var 13))))) (.add (.mul (.add (.mul (.var 4) (.var 4)) (.neg (.mul (.var 5) (.var 5)))) (.var 10)) (.neg (.mul (.add (.mul (.var 4) (.var 5)) (.mul (.var 5) (.var 4))) (.var 11)))))) (.neg (.mul (.var 9) (.add (.add (.var 15) (.add (.mul (.add (.var 4) (.var 4)) (.var 13)) (.mul (.add (.var 5) (.var 5)) (.var 12)))) (.add (.mul (.add (.mul (.var 4) (.var 4)) (.neg (.mul (.var 5) (.var 5)))) (.var 11)) (.mul (.add (.mul (.var 4) (.var 5)) (.mul (.var 5) (.var 4))) (.var 10)))))))))) (.neg (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.add (.mul (.var 6) (.var 17)) (.mul (.var 7) (.var 16))) (.add (.mul (.var 8) (.add (.add (.var 21) (.add (.mul (.add (.var 4) (.var 4)) (.var 19)) (.mul (.add (.var 5) (.var 5)) (.var 18)))) (.add (.mul (.add (.mul (.var 4) (.var 4)) (.neg (.mul (.var 5) (.var 5)))) (.var 17)) (.mul (.add (.mul (.var 4) (.var 5)) (.mul (.var 5) (.var 4))) (.var 16))))) (.mul (.var 9) (.add (.add (.var 20) (.add (.mul (.add (.var 4) (.var 4)) (.var 18)) (.neg (.mul (.add (.var 5) (.var 5)) (.var 19))))) (.add (.mul (.add (.mul (.var 4) (.var 4)) (.neg (.mul (.var 5) (.var 5)))) (.var 16)) (.neg (.mul (.add (.mul (.var 4) (.var 5)) (.mul (.var 5) (.var 4))) (.var 17))))))))) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.add (.mul (.var 6) (.var 16)) (.neg (.mul (.var 7) (.var 17)))) (.add (.mul (.var 8) (.add (.add (.var 20) (.add (.mul (.add (.var 4) (.var 4)) (.var 18)) (.neg (.mul (.add (.var 5) (.var 5)) (.var 19))))) (.add (.mul (.add (.mul (.var 4) (.var 4)) (.neg (.mul (.var 5) (.var 5)))) (.var 16)) (.neg (.mul (.add (.mul (.var 4) (.var 5)) (.mul (.var 5) (.var 4))) (.var 17)))))) (.neg (.mul (.var 9) (.add (.add (.var 21) (.add (.mul (.add (.var 4) (.var 4)) (.var 19)) (.mul (.add (.var 5) (.var 5)) (.var 18)))) (.add (.mul (.add (.mul (.var 4) (.var 4)) (.neg (.mul (.var 5) (.var 5)))) (.var 17)) (.mul (.add (.mul (.var 4) (.var 5)) (.mul (.var 5) (.var 4))) (.var 16)))))))))))))
      (e2 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.add (.mul (.var 6) (.add (.var 11) (.neg (.var 17)))) (.mul (.var 7) (.add (.var 10) (.neg (.var 16))))) (.add (.mul (.var 8) (.add (.add (.add (.var 15) (.neg (.var 21))) (.add (.mul (.add (.var 4) (.var 4)) (.add (.var 13) (.neg (.var 19)))) (.mul (.add (.var 5) (.var 5)) (.add (.var 12) (.neg (.var 18)))))) (.add (.mul (.add (.mul (.var 4) (.var 4)) (.neg (.mul (.var 5) (.var 5)))) (.add (.var 11) (.neg (.var 17)))) (.mul (.add (.mul (.var 4) (.var 5)) (.mul (.var 5) (.var 4))) (.add (.var 10) (.neg (.var 16))))))) (.mul (.var 9) (.add (.add (.add (.var 14) (.neg (.var 20))) (.add (.mul (.add (.var 4) (.var 4)) (.add (.var 12) (.neg (.var 18)))) (.neg (.mul (.add (.var 5) (.var 5)) (.add (.var 13) (.neg (.var 19))))))) (.add (.mul (.add (.mul (.var 4) (.var 4)) (.neg (.mul (.var 5) (.var 5)))) (.add (.var 10) (.neg (.var 16)))) (.neg (.mul (.add (.mul (.var 4) (.var 5)) (.mul (.var 5) (.var 4))) (.add (.var 11) (.neg (.var 17))))))))))) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.add (.mul (.var 6) (.add (.var 10) (.neg (.var 16)))) (.neg (.mul (.var 7) (.add (.var 11) (.neg (.var 17)))))) (.add (.mul (.var 8) (.add (.add (.add (.var 14) (.neg (.var 20))) (.add (.mul (.add (.var 4) (.var 4)) (.add (.var 12) (.neg (.var 18)))) (.neg (.mul (.add (.var 5) (.var 5)) (.add (.var 13) (.neg (.var 19))))))) (.add (.mul (.add (.mul (.var 4) (.var 4)) (.neg (.mul (.var 5) (.var 5)))) (.add (.var 10) (.neg (.var 16)))) (.neg (.mul (.add (.mul (.var 4) (.var 5)) (.mul (.var 5) (.var 4))) (.add (.var 11) (.neg (.var 17)))))))) (.neg (.mul (.var 9) (.add (.add (.add (.var 15) (.neg (.var 21))) (.add (.mul (.add (.var 4) (.var 4)) (.add (.var 13) (.neg (.var 19)))) (.mul (.add (.var 5) (.var 5)) (.add (.var 12) (.neg (.var 18)))))) (.add (.mul (.add (.mul (.var 4) (.var 4)) (.neg (.mul (.var 5) (.var 5)))) (.add (.var 11) (.neg (.var 17)))) (.mul (.add (.mul (.var 4) (.var 5)) (.mul (.var 5) (.var 4))) (.add (.var 10) (.neg (.var 16)))))))))))))
      (by decide +kernel)⟩

/-- The `k`-th moment error. -/
abbrev mErrK (ρ r0 r1 r2 : Q) (k : Nat) : Q :=
  tm (qn 1) k * qpw ρ k * (qW2 * r0 + qW3 * (r2 + (ρ + ρ) * r1 + ρ * ρ * r0))

/-- `Σ_{k≤K}` of rationals. -/
def qsumK (g : Nat → Q) : Nat → Q
  | 0 => g 0
  | K + 1 => qsumK g K + g (K + 1)

/-- The radii of the certified moments at degree `k`. -/
abbrev rad0 (k : Nat) : Q := sE0 * qpw (qn 3) k * qn 2000
abbrev rad1 (k : Nat) : Q := sE1 * qpw (qn 3) k * qn 2000
abbrev rad2 (k : Nat) : Q := sE2 * qpw (qn 3) k * qn 2000

/-- **The rational polynomial** `P_b(h)`. -/
abbrev Prat (h : C) (K : Nat) (ps : List PD) : C :=
  psumK (fun k => cfT (ecoef k) (pow h k) h
    (cq (momQ k (momS k (fun p => p.2.1.1) ps)) (momQ k (momS k (fun p => p.2.1.2) ps)))
    (cq (momQ k (momS k (fun p => p.2.2.1.1) ps)) (momQ k (momS k (fun p => p.2.2.1.2) ps)))
    (cq (momQ k (momS k (fun p => p.2.2.2.1) ps)) (momQ k (momS k (fun p => p.2.2.2.2) ps)))) K

/-- The moment error of the whole polynomial. -/
abbrev MomErr (ρ : Q) (K : Nat) : Q := qsumK (fun k => mErrK ρ (rad0 k) (rad1 k) (rad2 k) k) K

theorem psumK_sub (f g : Nat → C) : ∀ K, Eqv (psumK f K + -psumK g K) (psumK (fun k => f k + -g k) K)
  | 0 => eqv_refl _
  | K + 1 => eqv_trans (sum2_alg _ _ _ _) (add_respects (psumK_sub f g K) (eqv_refl _))

theorem norm_psumK {f : Nat → C} {g : Nat → Q} (h : ∀ k, R.Le (n1 (f k)) (R.ofQ (g k))) :
    ∀ K, R.Le (n1 (psumK f K)) (R.ofQ (qsumK g K))
  | 0 => h 0
  | K + 1 => normAddB (norm_psumK h K) (h _)

/-- **Replacing the moments by the stored rationals.** -/
theorem mom_err {b : Q} {ps : List PD} (hr : runP b ps 0 = true) (hl : ps.length = 2000) {h : C} {ρ : Q}
    (hρ : R.Le (n1 h) (R.ofQ ρ)) (K : Nat) :
    R.Le (n1 (Pex b h K ps + -Prat h K ps)) (R.ofQ (MomErr ρ K)) := by
  refine R.le_of_eqv_of_le (n1_respects (psumK_sub _ _ K)) (norm_psumK (fun k => ?_) K)
  obtain ⟨m0, m1, m2⟩ := mom_cert hr hl k
  refine R.le_of_eqv_of_le (n1_respects (cflin_alg _ _ _ _ _ _ _ _ _ _ _)) ?_
  exact normMulB (normMulB (normWq (tm_nonneg 1 k)) (norm_pow_le hρ k))
    (normAddB (normMulB (normWq (by decide)) m0) (normMulB (normWq (by decide))
      (normAddB (normAddB m2 (normMulB (normAddB hρ hρ) m1)) (normMulB (normMulB hρ hρ) m0))))

/-! ## The model -/

theorem chain_alg (Iw I3 S Pe Pr : C) : Eqv (Iw + -Pr) ((Iw + -I3) + ((I3 + -S) + ((S + -Pe) + (Pe + -Pr)))) :=
  ⟨RE.eqvQ [(Iw).re, (Iw).im, (I3).re, (I3).im, (S).re, (S).im, (Pe).re, (Pe).im, (Pr).re, (Pr).im]
      (e1 := (.add (.var 0) (.neg (.var 8))))
      (e2 := (.add (.add (.var 0) (.neg (.var 2))) (.add (.add (.var 2) (.neg (.var 4))) (.add (.add (.var 4) (.neg (.var 6))) (.add (.var 6) (.neg (.var 8)))))))
      (by decide +kernel),
    RE.eqvQ [(Iw).re, (Iw).im, (I3).re, (I3).im, (S).re, (S).im, (Pe).re, (Pe).im, (Pr).re, (Pr).im]
      (e1 := (.add (.var 1) (.neg (.var 9))))
      (e2 := (.add (.add (.var 1) (.neg (.var 3))) (.add (.add (.var 3) (.neg (.var 5))) (.add (.add (.var 5) (.neg (.var 7))) (.add (.var 7) (.neg (.var 9)))))))
      (by decide +kernel)⟩

theorem spt_alg (Pe T : C) : Eqv ((Pe + T) + -Pe) T :=
  ⟨RE.eqvQ [(Pe).re, (Pe).im, (T).re, (T).im]
      (e1 := (.add (.add (.var 0) (.var 2)) (.neg (.var 0))))
      (e2 := (.var 2))
      (by decide +kernel),
    RE.eqvQ [(Pe).re, (Pe).im, (T).re, (T).im]
      (e1 := (.add (.add (.var 1) (.var 3)) (.neg (.var 1))))
      (e2 := (.var 3))
      (by decide +kernel)⟩

/-- The truncation error (W566: the split tail bound of `C.Iw_truncQ`, about `1.5·10⁻¹²`). -/
abbrev Etr : Q := qn 16 * U40 + (qn 2 * U28 + qn 22 * U34)

/-- **The model of `I(w)` around a centre.** -/
theorem I_model {b : Q} {ps : List PD} (hr : runP b ps 0 = true) (hl : ps.length = 2000) {h : C} {ρ eR : Q}
    (hρ : R.Le (n1 h) (R.ofQ ρ)) (heR : R.Le (R.exp (R.ofQ (ρ * qn 3))) (R.ofQ eR))
    (hv : R.Le (vB b + h).re (R.ofQ (invSucc 1))) (hN : R.Le (n1 (vB b + h)) (R.ofQ wN)) (K : Nat)
    (hT : Q.Le 0 (TB ρ eR K)) :
    R.Le (n1 (Iw (vB b + h) + -Prat h K ps))
      (R.ofQ (Etr + (qS (sumEr datE) + (TB ρ eR K * XBsum ρ ps + MomErr ρ K)))) := by
  have t1 := Iw_truncQ hv
  -- the midpoint sum
  have hl0 : 0 + datE.length ≤ 2000 := by rw [datE_len]; exact Nat.le_refl _
  have hE := runE_int hv hN datE 0 (fun hn => absurd (show datE.length = 0 by rw [hn]; rfl) (by rw [datE_len]; decide))
    hl0 datE_ok
  have e03 : Eqv (intI (gT (vB b + h)) (gT_uci (vB b + h)) (zero_abs_le 3) (mq_abs_le 3))
      (intI (gT (vB b + h)) (gT_uci (vB b + h)) (pEnd_abs (Nat.le_trans (Nat.le_add_right 0 _) hl0)) (pEnd_abs hl0)) :=
    intI_endpoints (gT_uci _) (gT_uci _) (gT_resp _) (by unfold Q.Eqv pEnd; decide)
      (by show Q.Eqv (qn 3) (pEnd (0 + datE.length)); rw [datE_len]; decide) _ _ _ _
  have eT : TsumW (vB b + h) 0 datE.length = TsumW (vB b + h) 0 ps.length := by rw [datE_len, hl]
  have eS := Tsum_eq_Ssum b h ps 0 hr
  have t2 : R.Le (n1 (intI (gT (vB b + h)) (gT_uci (vB b + h)) (zero_abs_le 3) (mq_abs_le 3) + -SsumT b h ps))
      (R.ofQ (qS (sumEr datE))) := by
    refine R.le_of_eqv_of_le (n1_respects (add_respects e03 (neg_respects (eqv_symm eS)))) ?_
    rw [← eT]; exact hE
  have t3 : R.Le (n1 (SsumT b h ps + -Pex b h K ps)) (R.ofQ (TB ρ eR K * XBsum ρ ps)) :=
    R.le_of_eqv_of_le (n1_respects (eqv_trans (add_respects (Ssum_split b h K ps) (eqv_refl _)) (spt_alg _ _)))
      (tail_boundT b hρ heR K hT ps 0 hr (by rw [hl]; exact Nat.le_refl _))
  have t4 := mom_err hr hl hρ K
  exact R.le_of_eqv_of_le (n1_respects (chain_alg _ _ _ _ _)) (normAddB t1 (normAddB t2 (normAddB t3 t4)))

end C

end TDLean.PureReal
