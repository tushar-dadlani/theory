/-
  TDLean.Constructive.CxThetaModel -- **W281 (part d): the polynomial model of `I(w)`**.

  For a centre `w₀ = 1/4 + ib` with its checked run of 2000 pieces, and `w = w₀ + h` with `‖h‖ ≤ ρ`,
  `Re w ≤ 1/2`, `‖w‖ ≤ 9`:

      ‖I(w) − P_b(h)‖ ≤ E_trunc + Σ e_j + T_K(ρ)·Σⱼ X̄ⱼ(ρ) + M_K(ρ)          (`Cx.I_model`)

  where `P_b(h) = Σ_{k≤K} (h^k/k!)(2δ Q₀ₖ + (δ³/3)(Q₂ₖ + 2hQ₁ₖ + h²Q₀ₖ))` has rational coefficients
  `Q_iₖ` computed from the certificate (`Cx.Prat`). The four errors: truncation to two theta terms on
  `[0, 3]` (W281a, sharpened in W566), the second-order midpoint rule (the W281 error certificate), the tail of `e^{hm}`
  after degree `K` (`Cx.tail_boundT`), and the radii of the certified moments (`Cx.mom_err`). All are
  rationals the kernel evaluates.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxThetaSeries
import TDLean.Constructive.CxThEAll

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Small bounds -/

theorem pw_le {x : R} {c : Q} (h0 : R.Le (R.ofQ 0) x) (hx : R.Le x (R.ofQ c)) : ∀ n, R.Le (R.pw x n) (R.ofQ (qpw c n))
  | 0 => R.le_refl _
  | n + 1 => prod_hi (pw_le h0 hx n) hx (R.pw_nonneg h0 n) h0

theorem normWq {q : Q} (hq : Q.Le 0 q) : R.Le (norm (ofR (R.ofQ q))) (R.ofQ q) :=
  R.le_of_eqv_of_le (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le hq))) (R.le_refl _)

theorem norm_pow_le {h : Cx} {ρ : Q} (hρ : R.Le (norm h) (R.ofQ ρ)) : ∀ k, R.Le (norm (pow h k)) (R.ofQ (qpw ρ k))
  | 0 => normWq (by decide)
  | k + 1 => normMulB (norm_pow_le hρ k) hρ

theorem decomp_alg (z : Cx) (a b : Q) : Eqv z ((z + -cq a b) + cq a b) :=
  ⟨RE.eqv [(z).re, (z).im]
      (e1 := (.var 0))
      (e2 := (.add (.add (.var 0) (.neg (.const a))) (.const a)))
      fun v => by qrc,
    RE.eqv [(z).re, (z).im]
      (e1 := (.var 1))
      (e2 := (.add (.add (.var 1) (.neg (.const b))) (.const b)))
      fun v => by qrc⟩

theorem normG_le {z : Cx} {a b r : Q} (h : InB z a b r) : R.Le (norm z) (R.ofQ (r + (Q.abs a + Q.abs b))) :=
  R.le_of_eqv_of_le (norm_respects (decomp_alg z a b)) (normAddB h (norm_cq a b))

/-! ## The tail of `e^{hm}` -/

/-- `T_K(ρ) = ρ'^{K+1} e^{ρ'}/(K+1)!`, `ρ' = 3ρ`. -/
abbrev TB (ρ eR : Q) (K : Nat) : Q := tm (mq 1) (K + 1) * (qpw (ρ * 3) (K + 1) * eR)

theorem rem_bound {h : Cx} {ρ eR : Q} (hρ : R.Le (norm h) (R.ofQ ρ)) (heR : R.Le (R.exp (R.ofQ (ρ * 3))) (R.ofQ eR))
    {m : Q} (hm0 : Q.Le 0 m) (hm3 : Q.Le m 3) (K : Nat) :
    R.Le (norm (exp (h * ofR (R.ofQ m)) + -psumN ecoef (h * ofR (R.ofQ m)) K)) (R.ofQ (TB ρ eR K)) := by
  have hz : R.Le (norm (h * ofR (R.ofQ m))) (R.ofQ (ρ * 3)) :=
    normMulB hρ (R.le_trans (normWq hm0) (R.ofQ_le hm3))
  refine R.le_trans (exp_remKs _ K) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (tm_nonneg 1 _))
    (prod_hi (pw_le (norm_nonneg _) hz (K + 1)) (R.le_trans (R.exp_mono hz) heR) (R.pw_nonneg (norm_nonneg _) _)
      (R.exp_nonneg _))) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .mul (.const (tm (mq 1) (K + 1))) (.const (qpw (ρ * 3) (K + 1) * eR)))
    (e2 := .const (TB ρ eR K)) fun _ => Q.eqv_refl _

/-- The bounds of the stored values, and of `X(h)`. -/
abbrev gb0 (p : PD) : Q := sE0 + (Q.abs (qS p.2.1.1) + Q.abs (qS p.2.1.2))
abbrev gb1 (p : PD) : Q := sE1 + (Q.abs (qS p.2.2.1.1) + Q.abs (qS p.2.2.1.2))
abbrev gb2 (p : PD) : Q := sE2 + (Q.abs (qS p.2.2.2.1) + Q.abs (qS p.2.2.2.2))
abbrev XBp (ρ : Q) (p : PD) : Q := qW2 * gb0 p + qW3 * (gb2 p + (ρ + ρ) * gb1 p + ρ * ρ * gb0 p)

def XBsum (ρ : Q) : List PD → Q
  | [] => 0
  | p :: ps => XBp ρ p + XBsum ρ ps

theorem xb_le {b : Q} {p : PD} (hc : chkP b p = true) {h : Cx} {ρ : Q} (hρ : R.Le (norm h) (R.ofQ ρ)) :
    R.Le (norm (Xp b h (pMid p.1))) (R.ofQ (XBp ρ p)) := by
  obtain ⟨g0, g1, g2⟩ := chkP_spec hc
  have n0 := normG_le g0
  have n1 := normG_le g1
  have n2 := normG_le g2
  exact normAddB (normMulB (normWq (by decide)) n0) (normMulB (normWq (by decide))
    (normAddB (normAddB n2 (normMulB (normAddB hρ hρ) n1)) (normMulB (normMulB hρ hρ) n0)))

/-- **The tail**: `‖Σⱼ (e^{hm_j} − Σ_{k≤K})X_j‖ ≤ T_K(ρ)·Σⱼ X̄ⱼ`. -/
theorem tail_boundT (b : Q) {h : Cx} {ρ eR : Q} (hρ : R.Le (norm h) (R.ofQ ρ))
    (heR : R.Le (R.exp (R.ofQ (ρ * 3))) (R.ofQ eR)) (K : Nat) (hT : Q.Le 0 (TB ρ eR K)) :
    ∀ (ps : List PD) (a : Nat), runP b ps a = true → a + ps.length ≤ 2000 →
      R.Le (norm (lsumP (fun m => (exp (h * ofR (R.ofQ m)) + -psumN ecoef (h * ofR (R.ofQ m)) K) * Xp b h m) ps))
        (R.ofQ (TB ρ eR K * XBsum ρ ps)) := by
  intro ps
  induction ps with
  | nil =>
    intro _ _ _
    refine R.le_trans (normWq (Q.le_refl 0)) (R.ofQ_le (Q.le_of_eqv ?_))
    show Q.Eqv 0 (TB ρ eR K * 0); qrc0
  | cons p ps ih =>
    intro a hr hl
    have h' : (decide (p.1 = a) && chkP b p && runP b ps (a + 1)) = true := hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
    obtain ⟨⟨he, hc⟩, hr'⟩ := h'
    have hl' : a + 1 + ps.length ≤ 2000 := by simp only [List.length_cons] at hl; omega
    have hj : p.1 < 2000 := by simp only [List.length_cons] at hl; omega
    have t := normMulB (rem_bound hρ heR (pMid_nonneg p.1) (pMid_le3 hj) K) (xb_le hc hρ)
    refine R.le_trans (normAddB t (ih (a + 1) hr' hl')) (R.ofQ_le (Q.le_of_eqv ?_))
    show Q.Eqv (TB ρ eR K * XBp ρ p + TB ρ eR K * XBsum ρ ps) (TB ρ eR K * (XBp ρ p + XBsum ρ ps))
    generalize TB ρ eR K = T; generalize XBp ρ p = x; generalize XBsum ρ ps = y
    qrc0

/-! ## Moments to rationals -/

theorem cflin_alg (a P h W2 W3 M0 M1 M2 C0 C1 C2 : Cx) :
    Eqv (a * P * (W2 * M0 + W3 * (M2 + (h + h) * M1 + h * h * M0)) + -(a * P * (W2 * C0 + W3 * (C2 + (h + h) * C1 + h * h * C0))))
      (a * P * (W2 * (M0 + -C0) + W3 * ((M2 + -C2) + (h + h) * (M1 + -C1) + h * h * (M0 + -C0)))) :=
  ⟨RE.eqv [(a).re, (a).im, (P).re, (P).im, (h).re, (h).im, (W2).re, (W2).im, (W3).re, (W3).im, (M0).re, (M0).im, (M1).re, (M1).im, (M2).re, (M2).im, (C0).re, (C0).im, (C1).re, (C1).im, (C2).re, (C2).im]
      (e1 := (.add (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.add (.mul (.var 6) (.var 10)) (.neg (.mul (.var 7) (.var 11)))) (.add (.mul (.var 8) (.add (.add (.var 14) (.add (.mul (.add (.var 4) (.var 4)) (.var 12)) (.neg (.mul (.add (.var 5) (.var 5)) (.var 13))))) (.add (.mul (.add (.mul (.var 4) (.var 4)) (.neg (.mul (.var 5) (.var 5)))) (.var 10)) (.neg (.mul (.add (.mul (.var 4) (.var 5)) (.mul (.var 5) (.var 4))) (.var 11)))))) (.neg (.mul (.var 9) (.add (.add (.var 15) (.add (.mul (.add (.var 4) (.var 4)) (.var 13)) (.mul (.add (.var 5) (.var 5)) (.var 12)))) (.add (.mul (.add (.mul (.var 4) (.var 4)) (.neg (.mul (.var 5) (.var 5)))) (.var 11)) (.mul (.add (.mul (.var 4) (.var 5)) (.mul (.var 5) (.var 4))) (.var 10))))))))) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.add (.mul (.var 6) (.var 11)) (.mul (.var 7) (.var 10))) (.add (.mul (.var 8) (.add (.add (.var 15) (.add (.mul (.add (.var 4) (.var 4)) (.var 13)) (.mul (.add (.var 5) (.var 5)) (.var 12)))) (.add (.mul (.add (.mul (.var 4) (.var 4)) (.neg (.mul (.var 5) (.var 5)))) (.var 11)) (.mul (.add (.mul (.var 4) (.var 5)) (.mul (.var 5) (.var 4))) (.var 10))))) (.mul (.var 9) (.add (.add (.var 14) (.add (.mul (.add (.var 4) (.var 4)) (.var 12)) (.neg (.mul (.add (.var 5) (.var 5)) (.var 13))))) (.add (.mul (.add (.mul (.var 4) (.var 4)) (.neg (.mul (.var 5) (.var 5)))) (.var 10)) (.neg (.mul (.add (.mul (.var 4) (.var 5)) (.mul (.var 5) (.var 4))) (.var 11))))))))))) (.neg (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.add (.mul (.var 6) (.var 16)) (.neg (.mul (.var 7) (.var 17)))) (.add (.mul (.var 8) (.add (.add (.var 20) (.add (.mul (.add (.var 4) (.var 4)) (.var 18)) (.neg (.mul (.add (.var 5) (.var 5)) (.var 19))))) (.add (.mul (.add (.mul (.var 4) (.var 4)) (.neg (.mul (.var 5) (.var 5)))) (.var 16)) (.neg (.mul (.add (.mul (.var 4) (.var 5)) (.mul (.var 5) (.var 4))) (.var 17)))))) (.neg (.mul (.var 9) (.add (.add (.var 21) (.add (.mul (.add (.var 4) (.var 4)) (.var 19)) (.mul (.add (.var 5) (.var 5)) (.var 18)))) (.add (.mul (.add (.mul (.var 4) (.var 4)) (.neg (.mul (.var 5) (.var 5)))) (.var 17)) (.mul (.add (.mul (.var 4) (.var 5)) (.mul (.var 5) (.var 4))) (.var 16))))))))) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.add (.mul (.var 6) (.var 17)) (.mul (.var 7) (.var 16))) (.add (.mul (.var 8) (.add (.add (.var 21) (.add (.mul (.add (.var 4) (.var 4)) (.var 19)) (.mul (.add (.var 5) (.var 5)) (.var 18)))) (.add (.mul (.add (.mul (.var 4) (.var 4)) (.neg (.mul (.var 5) (.var 5)))) (.var 17)) (.mul (.add (.mul (.var 4) (.var 5)) (.mul (.var 5) (.var 4))) (.var 16))))) (.mul (.var 9) (.add (.add (.var 20) (.add (.mul (.add (.var 4) (.var 4)) (.var 18)) (.neg (.mul (.add (.var 5) (.var 5)) (.var 19))))) (.add (.mul (.add (.mul (.var 4) (.var 4)) (.neg (.mul (.var 5) (.var 5)))) (.var 16)) (.neg (.mul (.add (.mul (.var 4) (.var 5)) (.mul (.var 5) (.var 4))) (.var 17))))))))))))))
      (e2 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.add (.mul (.var 6) (.add (.var 10) (.neg (.var 16)))) (.neg (.mul (.var 7) (.add (.var 11) (.neg (.var 17)))))) (.add (.mul (.var 8) (.add (.add (.add (.var 14) (.neg (.var 20))) (.add (.mul (.add (.var 4) (.var 4)) (.add (.var 12) (.neg (.var 18)))) (.neg (.mul (.add (.var 5) (.var 5)) (.add (.var 13) (.neg (.var 19))))))) (.add (.mul (.add (.mul (.var 4) (.var 4)) (.neg (.mul (.var 5) (.var 5)))) (.add (.var 10) (.neg (.var 16)))) (.neg (.mul (.add (.mul (.var 4) (.var 5)) (.mul (.var 5) (.var 4))) (.add (.var 11) (.neg (.var 17)))))))) (.neg (.mul (.var 9) (.add (.add (.add (.var 15) (.neg (.var 21))) (.add (.mul (.add (.var 4) (.var 4)) (.add (.var 13) (.neg (.var 19)))) (.mul (.add (.var 5) (.var 5)) (.add (.var 12) (.neg (.var 18)))))) (.add (.mul (.add (.mul (.var 4) (.var 4)) (.neg (.mul (.var 5) (.var 5)))) (.add (.var 11) (.neg (.var 17)))) (.mul (.add (.mul (.var 4) (.var 5)) (.mul (.var 5) (.var 4))) (.add (.var 10) (.neg (.var 16))))))))))) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.add (.mul (.var 6) (.add (.var 11) (.neg (.var 17)))) (.mul (.var 7) (.add (.var 10) (.neg (.var 16))))) (.add (.mul (.var 8) (.add (.add (.add (.var 15) (.neg (.var 21))) (.add (.mul (.add (.var 4) (.var 4)) (.add (.var 13) (.neg (.var 19)))) (.mul (.add (.var 5) (.var 5)) (.add (.var 12) (.neg (.var 18)))))) (.add (.mul (.add (.mul (.var 4) (.var 4)) (.neg (.mul (.var 5) (.var 5)))) (.add (.var 11) (.neg (.var 17)))) (.mul (.add (.mul (.var 4) (.var 5)) (.mul (.var 5) (.var 4))) (.add (.var 10) (.neg (.var 16))))))) (.mul (.var 9) (.add (.add (.add (.var 14) (.neg (.var 20))) (.add (.mul (.add (.var 4) (.var 4)) (.add (.var 12) (.neg (.var 18)))) (.neg (.mul (.add (.var 5) (.var 5)) (.add (.var 13) (.neg (.var 19))))))) (.add (.mul (.add (.mul (.var 4) (.var 4)) (.neg (.mul (.var 5) (.var 5)))) (.add (.var 10) (.neg (.var 16)))) (.neg (.mul (.add (.mul (.var 4) (.var 5)) (.mul (.var 5) (.var 4))) (.add (.var 11) (.neg (.var 17))))))))))))))
      fun v => by qrc,
    RE.eqv [(a).re, (a).im, (P).re, (P).im, (h).re, (h).im, (W2).re, (W2).im, (W3).re, (W3).im, (M0).re, (M0).im, (M1).re, (M1).im, (M2).re, (M2).im, (C0).re, (C0).im, (C1).re, (C1).im, (C2).re, (C2).im]
      (e1 := (.add (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.add (.mul (.var 6) (.var 11)) (.mul (.var 7) (.var 10))) (.add (.mul (.var 8) (.add (.add (.var 15) (.add (.mul (.add (.var 4) (.var 4)) (.var 13)) (.mul (.add (.var 5) (.var 5)) (.var 12)))) (.add (.mul (.add (.mul (.var 4) (.var 4)) (.neg (.mul (.var 5) (.var 5)))) (.var 11)) (.mul (.add (.mul (.var 4) (.var 5)) (.mul (.var 5) (.var 4))) (.var 10))))) (.mul (.var 9) (.add (.add (.var 14) (.add (.mul (.add (.var 4) (.var 4)) (.var 12)) (.neg (.mul (.add (.var 5) (.var 5)) (.var 13))))) (.add (.mul (.add (.mul (.var 4) (.var 4)) (.neg (.mul (.var 5) (.var 5)))) (.var 10)) (.neg (.mul (.add (.mul (.var 4) (.var 5)) (.mul (.var 5) (.var 4))) (.var 11))))))))) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.add (.mul (.var 6) (.var 10)) (.neg (.mul (.var 7) (.var 11)))) (.add (.mul (.var 8) (.add (.add (.var 14) (.add (.mul (.add (.var 4) (.var 4)) (.var 12)) (.neg (.mul (.add (.var 5) (.var 5)) (.var 13))))) (.add (.mul (.add (.mul (.var 4) (.var 4)) (.neg (.mul (.var 5) (.var 5)))) (.var 10)) (.neg (.mul (.add (.mul (.var 4) (.var 5)) (.mul (.var 5) (.var 4))) (.var 11)))))) (.neg (.mul (.var 9) (.add (.add (.var 15) (.add (.mul (.add (.var 4) (.var 4)) (.var 13)) (.mul (.add (.var 5) (.var 5)) (.var 12)))) (.add (.mul (.add (.mul (.var 4) (.var 4)) (.neg (.mul (.var 5) (.var 5)))) (.var 11)) (.mul (.add (.mul (.var 4) (.var 5)) (.mul (.var 5) (.var 4))) (.var 10)))))))))) (.neg (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.add (.mul (.var 6) (.var 17)) (.mul (.var 7) (.var 16))) (.add (.mul (.var 8) (.add (.add (.var 21) (.add (.mul (.add (.var 4) (.var 4)) (.var 19)) (.mul (.add (.var 5) (.var 5)) (.var 18)))) (.add (.mul (.add (.mul (.var 4) (.var 4)) (.neg (.mul (.var 5) (.var 5)))) (.var 17)) (.mul (.add (.mul (.var 4) (.var 5)) (.mul (.var 5) (.var 4))) (.var 16))))) (.mul (.var 9) (.add (.add (.var 20) (.add (.mul (.add (.var 4) (.var 4)) (.var 18)) (.neg (.mul (.add (.var 5) (.var 5)) (.var 19))))) (.add (.mul (.add (.mul (.var 4) (.var 4)) (.neg (.mul (.var 5) (.var 5)))) (.var 16)) (.neg (.mul (.add (.mul (.var 4) (.var 5)) (.mul (.var 5) (.var 4))) (.var 17))))))))) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.add (.mul (.var 6) (.var 16)) (.neg (.mul (.var 7) (.var 17)))) (.add (.mul (.var 8) (.add (.add (.var 20) (.add (.mul (.add (.var 4) (.var 4)) (.var 18)) (.neg (.mul (.add (.var 5) (.var 5)) (.var 19))))) (.add (.mul (.add (.mul (.var 4) (.var 4)) (.neg (.mul (.var 5) (.var 5)))) (.var 16)) (.neg (.mul (.add (.mul (.var 4) (.var 5)) (.mul (.var 5) (.var 4))) (.var 17)))))) (.neg (.mul (.var 9) (.add (.add (.var 21) (.add (.mul (.add (.var 4) (.var 4)) (.var 19)) (.mul (.add (.var 5) (.var 5)) (.var 18)))) (.add (.mul (.add (.mul (.var 4) (.var 4)) (.neg (.mul (.var 5) (.var 5)))) (.var 17)) (.mul (.add (.mul (.var 4) (.var 5)) (.mul (.var 5) (.var 4))) (.var 16)))))))))))))
      (e2 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.add (.mul (.var 6) (.add (.var 11) (.neg (.var 17)))) (.mul (.var 7) (.add (.var 10) (.neg (.var 16))))) (.add (.mul (.var 8) (.add (.add (.add (.var 15) (.neg (.var 21))) (.add (.mul (.add (.var 4) (.var 4)) (.add (.var 13) (.neg (.var 19)))) (.mul (.add (.var 5) (.var 5)) (.add (.var 12) (.neg (.var 18)))))) (.add (.mul (.add (.mul (.var 4) (.var 4)) (.neg (.mul (.var 5) (.var 5)))) (.add (.var 11) (.neg (.var 17)))) (.mul (.add (.mul (.var 4) (.var 5)) (.mul (.var 5) (.var 4))) (.add (.var 10) (.neg (.var 16))))))) (.mul (.var 9) (.add (.add (.add (.var 14) (.neg (.var 20))) (.add (.mul (.add (.var 4) (.var 4)) (.add (.var 12) (.neg (.var 18)))) (.neg (.mul (.add (.var 5) (.var 5)) (.add (.var 13) (.neg (.var 19))))))) (.add (.mul (.add (.mul (.var 4) (.var 4)) (.neg (.mul (.var 5) (.var 5)))) (.add (.var 10) (.neg (.var 16)))) (.neg (.mul (.add (.mul (.var 4) (.var 5)) (.mul (.var 5) (.var 4))) (.add (.var 11) (.neg (.var 17))))))))))) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.add (.mul (.var 6) (.add (.var 10) (.neg (.var 16)))) (.neg (.mul (.var 7) (.add (.var 11) (.neg (.var 17)))))) (.add (.mul (.var 8) (.add (.add (.add (.var 14) (.neg (.var 20))) (.add (.mul (.add (.var 4) (.var 4)) (.add (.var 12) (.neg (.var 18)))) (.neg (.mul (.add (.var 5) (.var 5)) (.add (.var 13) (.neg (.var 19))))))) (.add (.mul (.add (.mul (.var 4) (.var 4)) (.neg (.mul (.var 5) (.var 5)))) (.add (.var 10) (.neg (.var 16)))) (.neg (.mul (.add (.mul (.var 4) (.var 5)) (.mul (.var 5) (.var 4))) (.add (.var 11) (.neg (.var 17)))))))) (.neg (.mul (.var 9) (.add (.add (.add (.var 15) (.neg (.var 21))) (.add (.mul (.add (.var 4) (.var 4)) (.add (.var 13) (.neg (.var 19)))) (.mul (.add (.var 5) (.var 5)) (.add (.var 12) (.neg (.var 18)))))) (.add (.mul (.add (.mul (.var 4) (.var 4)) (.neg (.mul (.var 5) (.var 5)))) (.add (.var 11) (.neg (.var 17)))) (.mul (.add (.mul (.var 4) (.var 5)) (.mul (.var 5) (.var 4))) (.add (.var 10) (.neg (.var 16)))))))))))))
      fun v => by qrc⟩

/-- The `k`-th moment error. -/
abbrev mErrK (ρ r0 r1 r2 : Q) (k : Nat) : Q :=
  tm (mq 1) k * qpw ρ k * (qW2 * r0 + qW3 * (r2 + (ρ + ρ) * r1 + ρ * ρ * r0))

/-- `Σ_{k≤K}` of rationals. -/
def qsumK (g : Nat → Q) : Nat → Q
  | 0 => g 0
  | K + 1 => qsumK g K + g (K + 1)

/-- The radii of the certified moments at degree `k`. -/
abbrev rad0 (k : Nat) : Q := sE0 * qpw 3 k * mq 2000
abbrev rad1 (k : Nat) : Q := sE1 * qpw 3 k * mq 2000
abbrev rad2 (k : Nat) : Q := sE2 * qpw 3 k * mq 2000

/-- **The rational polynomial** `P_b(h)`. -/
abbrev Prat (h : Cx) (K : Nat) (ps : List PD) : Cx :=
  psumK (fun k => cfT (ecoef k) (pow h k) h
    (cq (momQ k (momS k (fun p => p.2.1.1) ps)) (momQ k (momS k (fun p => p.2.1.2) ps)))
    (cq (momQ k (momS k (fun p => p.2.2.1.1) ps)) (momQ k (momS k (fun p => p.2.2.1.2) ps)))
    (cq (momQ k (momS k (fun p => p.2.2.2.1) ps)) (momQ k (momS k (fun p => p.2.2.2.2) ps)))) K

/-- The moment error of the whole polynomial. -/
abbrev MomErr (ρ : Q) (K : Nat) : Q := qsumK (fun k => mErrK ρ (rad0 k) (rad1 k) (rad2 k) k) K

theorem psumK_sub (f g : Nat → Cx) : ∀ K, Eqv (psumK f K + -psumK g K) (psumK (fun k => f k + -g k) K)
  | 0 => eqv_refl _
  | K + 1 => eqv_trans (sum2_alg _ _ _ _) (add_respects (psumK_sub f g K) (eqv_refl _))

theorem norm_psumK {f : Nat → Cx} {g : Nat → Q} (h : ∀ k, R.Le (norm (f k)) (R.ofQ (g k))) :
    ∀ K, R.Le (norm (psumK f K)) (R.ofQ (qsumK g K))
  | 0 => h 0
  | K + 1 => normAddB (norm_psumK h K) (h _)

/-- **Replacing the moments by the stored rationals.** -/
theorem mom_err {b : Q} {ps : List PD} (hr : runP b ps 0 = true) (hl : ps.length = 2000) {h : Cx} {ρ : Q}
    (hρ : R.Le (norm h) (R.ofQ ρ)) (K : Nat) :
    R.Le (norm (Pex b h K ps + -Prat h K ps)) (R.ofQ (MomErr ρ K)) := by
  refine R.le_of_eqv_of_le (norm_respects (psumK_sub _ _ K)) (norm_psumK (fun k => ?_) K)
  obtain ⟨m0, m1, m2⟩ := mom_cert hr hl k
  refine R.le_of_eqv_of_le (norm_respects (cflin_alg _ _ _ _ _ _ _ _ _ _ _)) ?_
  exact normMulB (normMulB (normWq (tm_nonneg 1 k)) (norm_pow_le hρ k))
    (normAddB (normMulB (normWq (by decide)) m0) (normMulB (normWq (by decide))
      (normAddB (normAddB m2 (normMulB (normAddB hρ hρ) m1)) (normMulB (normMulB hρ hρ) m0))))

/-! ## The model -/

theorem chain_alg (Iw I3 S Pe Pr : Cx) : Eqv (Iw + -Pr) ((Iw + -I3) + ((I3 + -S) + ((S + -Pe) + (Pe + -Pr)))) :=
  ⟨RE.eqv [(Iw).re, (Iw).im, (I3).re, (I3).im, (S).re, (S).im, (Pe).re, (Pe).im, (Pr).re, (Pr).im]
      (e1 := (.add (.var 0) (.neg (.var 8))))
      (e2 := (.add (.add (.var 0) (.neg (.var 2))) (.add (.add (.var 2) (.neg (.var 4))) (.add (.add (.var 4) (.neg (.var 6))) (.add (.var 6) (.neg (.var 8)))))))
      fun v => by qrc,
    RE.eqv [(Iw).re, (Iw).im, (I3).re, (I3).im, (S).re, (S).im, (Pe).re, (Pe).im, (Pr).re, (Pr).im]
      (e1 := (.add (.var 1) (.neg (.var 9))))
      (e2 := (.add (.add (.var 1) (.neg (.var 3))) (.add (.add (.var 3) (.neg (.var 5))) (.add (.add (.var 5) (.neg (.var 7))) (.add (.var 7) (.neg (.var 9)))))))
      fun v => by qrc⟩

theorem spt_alg (Pe T : Cx) : Eqv ((Pe + T) + -Pe) T :=
  ⟨RE.eqv [(Pe).re, (Pe).im, (T).re, (T).im]
      (e1 := (.add (.add (.var 0) (.var 2)) (.neg (.var 0))))
      (e2 := (.var 2))
      fun v => by qrc,
    RE.eqv [(Pe).re, (Pe).im, (T).re, (T).im]
      (e1 := (.add (.add (.var 1) (.var 3)) (.neg (.var 1))))
      (e2 := (.var 3))
      fun v => by qrc⟩

/-- The truncation error (W566: the split tail bound of `Cx.Iw_truncQ`, about `1.5·10⁻¹²`). -/
abbrev Etr : Q := mq 16 * U40 + (mq 2 * U28 + mq 22 * U34)

/-- **The model of `I(w)` around a centre.** -/
theorem I_model {b : Q} {ps : List PD} (hr : runP b ps 0 = true) (hl : ps.length = 2000) {h : Cx} {ρ eR : Q}
    (hρ : R.Le (norm h) (R.ofQ ρ)) (heR : R.Le (R.exp (R.ofQ (ρ * 3))) (R.ofQ eR))
    (hv : R.Le (vB b + h).re (R.ofQ (invSucc 1))) (hN : R.Le (norm (vB b + h)) (R.ofQ wN)) (K : Nat)
    (hT : Q.Le 0 (TB ρ eR K)) :
    R.Le (norm (Iw (vB b + h) + -Prat h K ps))
      (R.ofQ (Etr + (qS (sumE datE) + (TB ρ eR K * XBsum ρ ps + MomErr ρ K)))) := by
  have t1 := Iw_truncQ hv
  -- the midpoint sum
  have hl0 : 0 + datE.length ≤ 2000 := by rw [datE_len]
  have hE := runE_int hv hN datE 0 (fun hn => absurd (show datE.length = 0 by rw [hn]; rfl) (by rw [datE_len]; decide))
    hl0 datE_ok
  have e03 : Eqv (intI (gT (vB b + h)) (gT_uci (vB b + h)) (zero_abs_le 3) (mq_abs_le 3))
      (intI (gT (vB b + h)) (gT_uci (vB b + h)) (pEnd_abs (Nat.le_trans (Nat.le_add_right 0 _) hl0)) (pEnd_abs hl0)) :=
    intI_endpoints (gT_uci _) (gT_uci _) (gT_resp _) (by unfold Q.Eqv pEnd; decide)
      (by show Q.Eqv (mq 3) (pEnd (0 + datE.length)); rw [datE_len]; unfold Q.Eqv pEnd mq ofInt; decide) _ _ _ _
  have eT : Tsum (vB b + h) 0 datE.length = Tsum (vB b + h) 0 ps.length := by rw [datE_len, hl]
  have eS := Tsum_eq_Ssum b h ps 0 hr
  have t2 : R.Le (norm (intI (gT (vB b + h)) (gT_uci (vB b + h)) (zero_abs_le 3) (mq_abs_le 3) + -SsumT b h ps))
      (R.ofQ (qS (sumE datE))) := by
    refine R.le_of_eqv_of_le (norm_respects (add_respects e03 (neg_respects (eqv_symm eS)))) ?_
    rw [← eT]; exact hE
  have t3 : R.Le (norm (SsumT b h ps + -Pex b h K ps)) (R.ofQ (TB ρ eR K * XBsum ρ ps)) :=
    R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects (Ssum_split b h K ps) (eqv_refl _)) (spt_alg _ _)))
      (tail_boundT b hρ heR K hT ps 0 hr (by rw [hl]))
  have t4 := mom_err hr hl hρ K
  exact R.le_of_eqv_of_le (norm_respects (chain_alg _ _ _ _ _)) (normAddB t1 (normAddB t2 (normAddB t3 t4)))

end Cx

end TDLean.Constructive
