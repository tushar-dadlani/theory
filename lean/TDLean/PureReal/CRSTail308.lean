/-
  TDLean.PureReal.CRSTail308 -- **H264: the tail of the Riemann–Siegel series, with no axioms at all** (the parts of `TDLean.Constructive.CxRSTail` the
  height-308 chain uses).

  Guards: `TDLean/Audit/PureRealWave311.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CRSTerm308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

set_option linter.unusedSimpArgs false

namespace C

/-! ## The crude bound -/

/-- **`‖T_λ(v)‖ ≤ 192 e^{−Re λ}`** for `Re v ≤ ¼`, `Re λ ≥ 1`. -/
theorem crstai_re1 (v0 : Q) :
    Q.Eqv (((qn 48) * (v0)) * (qn 4)) ((qn 192) * (v0)) := by pring

theorem crstai_re2 (v0 v1 : Q) :
    Q.Eqv ((qn 2) * ((v0) * ((qn (6 * (1 + 1) * (1 + 1))) * (v1)))) (((qn 48) * (v0)) * (v1)) := by pring

theorem Tint_crude {v lam : C} {S Kk : Nat} (hS : R.Le (n1 v) (R.ofQ (qn S)))
    (hlam : R.Le (R.ofQ (invSucc Kk)) lam.re) (hv : R.Le v.re (R.ofQ (invSucc 3))) (h1 : R.Le (R.ofQ 1) lam.re) :
    R.Le (n1 (Tint v lam hS hlam)) (R.ofQ (qn 192) * R.exp (-lam.re)) := by
  have hc : R.Le (R.ofQ 0) (R.ofQ (qn 48) * R.exp (-lam.re)) :=
    R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) (R.exp_nonneg _)
  refine R.le_trans (HInt_le _ _ hc fun n u hu => ?_) (R.le_of_eqv (RE.eqv [R.exp (-lam.re)]
    (e1 := .mul (.mul (.const (qn 48)) (.var 0)) (.const (qn 4))) (e2 := .mul (.const (qn 192)) (.var 0))
    fun v => crstai_re1 (v 0)))
  have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le (Q.ofNat_nonneg _)) hu
  -- `Re λ · eᵘ ≥ Re λ + u`: `eᵘ ≥ 1 + u` and `Re λ ≥ 1`
  have hE : R.Le (lam.re + u) (lam.re * R.exp u) := by
    have h2 : R.Le (lam.re * (R.ofQ 1 + u)) (lam.re * R.exp u) :=
      R.mul_le_mul_left (R.le_trans (R.ofQ_le (by decide)) h1) (R.one_add_le_exp hu0)
    refine R.le_trans ?_ h2
    refine R.le_trans (R.le_of_eqv (RE.eqvQ [lam.re, u] (e1 := .add (.var 0) (.var 1))
      (e2 := .add (.mul (.var 0) (.const 1)) (.mul (.const 1) (.var 1))) (by decide +kernel))) ?_
    exact R.le_trans (R.add_le_add (R.le_refl _) (R.mul_le_mul_right_r h1 hu0)) (R.le_of_eqv (RE.eqvQ [lam.re, u]
      (e1 := .add (.mul (.var 0) (.const 1)) (.mul (.var 0) (.var 1))) (e2 := .mul (.var 0) (.add (.const 1) (.var 1)))
      (by decide +kernel)))
  -- the exponent: `Re v · u − Re λ eᵘ ≤ u/4 − Re λ − u ≤ −Re λ − u/2`
  have hX : R.Le (v.re * u + -(lam.re * R.exp u)) (-lam.re + -(R.ofQ (invSucc 1) * u)) := by
    refine R.le_trans (R.add_le_add (R.mul_le_mul_right_r hv hu0) (R.neg_le_neg hE)) ?_
    refine R.le_trans (R.le_of_eqv (RE.eqvQ [lam.re, u] (e1 := .add (.mul (.const (invSucc 3)) (.var 1)) (.neg (.add (.var 0) (.var 1))))
      (e2 := .add (.add (.neg (.var 0)) (.neg (.mul (.const (invSucc 1)) (.var 1)))) (.neg (.mul (.const (invSucc 3)) (.var 1))))
      (by decide +kernel))) ?_
    refine R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.mul_nonneg (R.ofQ_le (Q.invSucc_nonneg _)) hu0))) (R.le_of_eqv ?_)
    exact RE.eqvQ [-lam.re + -(R.ofQ (invSucc 1) * u)] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) (by decide +kernel)
  refine R.le_trans (norm_exp_le2 _) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _))
    (R.le_trans (R.le_of_eqv (R.exp_respects (eE_re v lam u))) (R.le_trans (R.exp_mono hX)
      (R.le_trans (R.le_of_eqv (R.exp_add _ _)) (R.mul_le_mul_left (R.exp_nonneg _)
        (R.le_trans (R.exp_mono (R.neg_le_neg (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg _)) hu)))
          (R.le_trans (R.le_of_eqv (R.exp_respects (R.neg_respects (R.eqv_symm (ofQ_mul2 _ _))))) (exp_neg_lin_le 1 n)))))))) (R.le_of_eqv ?_))
  exact RE.eqv [R.exp (-lam.re), r2 n]
    (e1 := .mul (.const (qn 2)) (.mul (.var 0) (.mul (.const (qn (6 * (1 + 1) * (1 + 1)))) (.var 1))))
    (e2 := .mul (.mul (.const (qn 48)) (.var 0)) (.var 1)) fun v => crstai_re2 (v 0) (v 1)

/-! ## The tail of the series -/

/-- `Re λₙ ≥ ρ (n+1)²` for `ρ = piL · cφ`, `cφ ≤ cos φ`. -/
theorem lamRS_re_ge_rho {φ : Q} {cφ : Q} (hcφ : R.Le (R.ofQ cφ) (R.cos (R.ofQ φ))) (hcφ0 : Q.Le 0 cφ) (n : Nat) :
    R.Le (R.ofQ (piL * cφ * qn ((n + 1) * (n + 1)))) (lamRS n φ).re := by
  refine R.le_of_le_of_eqv ?_ (R.eqv_symm (cexp_re_eqv (⟨R.Lm n, R.ofQ φ⟩ : C)))
  show R.Le _ (R.exp (R.Lm n) * R.cos (R.ofQ φ))
  have hsq : R.Le (R.ofQ 0) (R.ofQ (qn (n + 1)) * R.ofQ (qn (n + 1))) :=
    R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) (R.ofQ_le (Q.ofNat_nonneg _))
  have hpi : R.Le (R.ofQ piL * (R.ofQ (qn (n + 1)) * R.ofQ (qn (n + 1)))) (R.exp (R.Lm n)) :=
    R.le_of_le_of_eqv (R.mul_le_mul_right_r pi_ge_cert2 hsq) (R.eqv_symm (R.exp_Lm n))
  have h0 : R.Le (R.ofQ 0) (R.ofQ piL * (R.ofQ (qn (n + 1)) * R.ofQ (qn (n + 1)))) :=
    R.mul_nonneg (R.ofQ_le (by unfold piL qpiL2 Q.Le; decide)) hsq
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (ofQ_mul2 _ _) (R.mul_respects (ofQ_mul2 _ _) (sq_ofQ n)))) ?_
  refine R.le_trans (R.le_of_eqv (RE.eqvQ [R.ofQ piL, R.ofQ cφ, R.ofQ (qn (n + 1)) * R.ofQ (qn (n + 1))]
    (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.mul (.var 0) (.var 2)) (.var 1)) (by decide +kernel))) ?_
  exact rmul_le2 hpi hcφ (R.exp_nonneg _) (R.ofQ_le hcφ0)

/-- The tail constant. -/
abbrev rsTailC (j : Nat) : Nat := 2 * (192 * (6 * (j + 1) * (j + 1)))

/-- `ρ(N+2+i)² ≥ ρ(N+2)² + i/(j+1)` when `1/(j+1) ≤ 2ρ(N+2)`, `ρ ≥ 0`. -/
theorem crstai_re3 (ρ : Q) (N i : Nat) :
    Q.Eqv (ρ * qn ((N + 1 + i + 1) * (N + 1 + i + 1))) ((ρ * qn ((N + 2) * (N + 2))) + (((qn 2 * ρ * qn (N + 2)) * (qn i)) + ((ρ) * ((qn i) * (qn i))))) := by pring

theorem rho_sq_grow {ρ : Q} (hρ0 : Q.Le 0 ρ) {N j : Nat} (hj : Q.Le (invSucc j) (qn 2 * ρ * qn (N + 2))) (i : Nat) :
    R.Le (R.ofQ (ρ * qn ((N + 2) * (N + 2))) + R.ofQ (invSucc j * qn i))
      (R.ofQ (ρ * qn ((N + 1 + i + 1) * (N + 1 + i + 1)))) := by
  have hi0 : R.Le (R.ofQ 0) (R.ofQ (qn i)) := R.ofQ_le (Q.ofNat_nonneg _)
  have hρ0' : R.Le (R.ofQ 0) (R.ofQ ρ) := R.ofQ_le hρ0
  -- `ρ(N+2+i)² = ρ(N+2)² + (2ρ(N+2)) i + ρ i²`
  have e : R.Eqv (R.ofQ (ρ * qn ((N + 1 + i + 1) * (N + 1 + i + 1))))
      (R.ofQ (ρ * qn ((N + 2) * (N + 2))) + (R.ofQ (qn 2 * ρ * qn (N + 2)) * R.ofQ (qn i) + R.ofQ ρ * (R.ofQ (qn i) * R.ofQ (qn i)))) :=
    RE.eqv [] (e1 := .const (ρ * qn ((N + 1 + i + 1) * (N + 1 + i + 1))))
      (e2 := .add (.const (ρ * qn ((N + 2) * (N + 2)))) (.add (.mul (.const (qn 2 * ρ * qn (N + 2))) (.const (qn i)))
        (.mul (.const ρ) (.mul (.const (qn i)) (.const (qn i)))))) fun v => crstai_re3 ρ N i
  refine R.le_of_le_of_eqv ?_ (R.eqv_symm e)
  refine R.add_le_add (R.le_refl _) ?_
  refine R.le_trans (R.le_of_eqv (ofQ_mul2 _ _)) (R.le_trans (R.mul_le_mul_right_r (R.ofQ_le hj) hi0) ?_)
  exact R.le_trans (R.le_of_eqv (R.eqv_symm (R.add_zero0 _))) (R.add_le_add (R.le_refl _) (R.mul_nonneg hρ0' (R.mul_nonneg hi0 hi0)))

/-- **The tail of the Riemann–Siegel series**: `‖S − Σ_{n ≤ N} Tₙ‖ ≤ rsTailC j · e^{−ρ(N+2)²}` for `ρ = piL·cφ`,
  `cφ ≤ cos φ`, `1 ≤ ρ(N+2)²` and `1/(j+1) ≤ 2ρ(N+2)`. -/
theorem crstai_re4 (v0 v1 : Q) (j : Nat) :
    Q.Eqv ((qn 192) * ((v0) * ((qn (6 * (j + 1) * (j + 1))) * (v1)))) (((qn (192 * (6 * (j + 1) * (j + 1)))) * (v0)) * (v1)) := by pring

theorem crstai_re5 (v0 : Q) (j : Nat) :
    Q.Eqv (((qn (192 * (6 * (j + 1) * (j + 1)))) * (v0)) * (qn (0 + 2))) ((qn (rsTailC j)) * (v0)) := by
  show Q.Eqv (qn (192 * (6 * (j + 1) * (j + 1))) * v0 * qn (0 + 2)) (qn (2 * (192 * (6 * (j + 1) * (j + 1)))) * v0)
  generalize 6 * (j + 1) * (j + 1) = A
  have e : Q.Eqv (qn (2 * (192 * A))) (qn (192 * A) * qn 2) := by generalize 192 * A = B; pring
  refine Q.eqv_trans' ?_ (Q.mul_respects (Q.eqv_symm' e) (Q.eqv_refl' _))
  generalize qn (192 * A) = B; exact show Q.Eqv (B * v0 * qn 2) (B * qn 2 * v0) by pring

theorem Tser_tail {t φ : Q} {Kk : Nat} (hc : CosLow φ Kk) (hφ : Q.Lt 0 φ) {Bb : Nat} (hbB : Q.Le φ (qn Bb))
    {cφ : Q} (hcφ : R.Le (R.ofQ cφ) (R.cos (R.ofQ φ))) (hcφ0 : Q.Le 0 cφ) (N j : Nat)
    (h1 : Q.Le 1 (piL * cφ * qn ((N + 2) * (N + 2)))) (hj : Q.Le (invSucc j) (qn 2 * (piL * cφ) * qn (N + 2))) :
    R.Le (n1 (Tser (wLine (R.ofQ t)) (n1_le_cxM _) hc hφ hbB +
        -dsum (fun n => Tint (wLine (R.ofQ t)) (lamRS n φ) (n1_le_cxM _) (lamRS_re_ge hc hφ n)) N))
      (R.ofQ (qn (rsTailC j)) * R.exp (-R.ofQ (piL * cφ * qn ((N + 2) * (N + 2))))) := by
  have hT := Tser_dbound (n1_le_cxM (wLine (R.ofQ t))) hc hφ hbB
  have hsh := dLim_shiftM hT (N + 1)
  have hρ0 : Q.Le 0 (piL * cφ) := Q.mul_nonneg (by unfold piL qpiL2 Q.Le; decide) hcφ0
  -- `S − Σ_{n ≤ N} = Σ_i T_{N+1+i}`
  have e : Eqv (Tser (wLine (R.ofQ t)) (n1_le_cxM _) hc hφ hbB +
      -dsum (fun n => Tint (wLine (R.ofQ t)) (lamRS n φ) (n1_le_cxM _) (lamRS_re_ge hc hφ n)) N)
      (dLim (fun i => Tint (wLine (R.ofQ t)) (lamRS (N + 1 + i) φ) (n1_le_cxM _) (lamRS_re_ge hc hφ (N + 1 + i)))
        (DBound_shift hT (N + 1))) := by
    refine eqv_trans (add_respects hsh (neg_respects (dsum_esum _ N))) ?_
    exact CE.eqvQ [esum (fun n => Tint (wLine (R.ofQ t)) (lamRS n φ) (n1_le_cxM _) (lamRS_re_ge hc hφ n)) (N + 1),
      dLim (fun i => Tint (wLine (R.ofQ t)) (lamRS (N + 1 + i) φ) (n1_le_cxM _) (lamRS_re_ge hc hφ (N + 1 + i))) (DBound_shift hT (N + 1))]
      (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) (e2 := .var 1) (by decide +kernel) (by decide +kernel)
  have hc0 : R.Le (R.ofQ 0) (R.ofQ (qn (192 * (6 * (j + 1) * (j + 1)))) * R.exp (-R.ofQ (piL * cφ * qn ((N + 2) * (N + 2))))) :=
    R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) (R.exp_nonneg _)
  refine R.le_of_eqv_of_le (n1_respects e) (R.le_trans (dLim_norm_real _ hc0 fun i => ?_) (R.le_of_eqv ?_))
  · -- the term `N + 1 + i`
    have hρ := lamRS_re_ge_rho hcφ hcφ0 (N + 1 + i)
    have hgrow := rho_sq_grow hρ0 (N := N) (j := j) hj i
    have h1' : R.Le (R.ofQ 1) (lamRS (N + 1 + i) φ).re :=
      R.le_trans (R.ofQ_le h1) (R.le_trans (R.le_trans (R.le_of_eqv (R.eqv_symm (R.add_zero0 _)))
        (R.add_le_add (R.le_refl _) (R.ofQ_le (Q.mul_nonneg (Q.invSucc_nonneg _) (Q.ofNat_nonneg _))))) (R.le_trans hgrow hρ))
    have hv : R.Le (wLine (R.ofQ t)).re (R.ofQ (invSucc 3)) := R.le_refl _
    refine R.le_trans (Tint_crude _ _ hv h1') ?_
    -- `e^{−Re λ} ≤ e^{−ρ(N+2)²} e^{−i/(j+1)} ≤ e^{−ρ(N+2)²} · 6(j+1)² (i+1)^{−2}`
    have hexp : R.Le (R.exp (-(lamRS (N + 1 + i) φ).re))
        (R.exp (-R.ofQ (piL * cφ * qn ((N + 2) * (N + 2)))) * R.exp (-R.ofQ (invSucc j * qn i))) :=
      R.le_trans (R.exp_mono (R.neg_le_neg (R.le_trans hgrow hρ))) (R.le_of_eqv (R.eqv_trans (R.exp_respects
        (RE.eqv [] (e1 := .neg (.add (.const (piL * cφ * qn ((N + 2) * (N + 2)))) (.const (invSucc j * qn i))))
          (e2 := .add (.neg (.const (piL * cφ * qn ((N + 2) * (N + 2))))) (.neg (.const (invSucc j * qn i)))) fun vv => by show Q.Eqv (-((piL * cφ * qn ((N + 2) * (N + 2))) + (invSucc j * qn i))) ((-(piL * cφ * qn ((N + 2) * (N + 2)))) + (-(invSucc j * qn i))); pring)) (R.exp_add _ _)))
    refine R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (R.le_trans hexp (R.mul_le_mul_left (R.exp_nonneg _)
      (exp_neg_lin_le j i)))) (R.le_of_eqv ?_)
    exact RE.eqv [R.exp (-R.ofQ (piL * cφ * qn ((N + 2) * (N + 2)))), R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) i]
      (e1 := .mul (.const (qn 192)) (.mul (.var 0) (.mul (.const (qn (6 * (j + 1) * (j + 1)))) (.var 1))))
      (e2 := .mul (.mul (.const (qn (192 * (6 * (j + 1) * (j + 1))))) (.var 0)) (.var 1)) fun v => crstai_re4 (v 0) (v 1) j
  · exact RE.eqv [R.exp (-R.ofQ (piL * cφ * qn ((N + 2) * (N + 2))))]
      (e1 := .mul (.mul (.const (qn (192 * (6 * (j + 1) * (j + 1))))) (.var 0)) (.const (qn (0 + 2))))
      (e2 := .mul (.const (qn (rsTailC j))) (.var 0)) fun v => crstai_re5 (v 0) j

end C

end TDLean.PureReal
