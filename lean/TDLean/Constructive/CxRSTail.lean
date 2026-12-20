/-
  TDLean.Constructive.CxRSTail -- **the tail of the Riemann–Siegel series** (W591, RS6c).

  For `Re λ ≥ 1` and `Re v ≤ ¼` the ray integral is crudely `‖T_λ(v)‖ ≤ 192 e^{−Re λ}` (`Cx.Tint_crude`:
  `Re(vu − λeᵘ) ≤ −Re λ − u/2`). With `Re λₙ ≥ ρ(n+1)²`, `ρ = piL·cos φ`, the terms beyond `N` are
  `≤ 192 e^{−ρ(N+2)²} e^{−i/(j+1)}` for `n = N + 1 + i` once `1/(j+1) ≤ 2ρ(N+2)`, so the tail of the series is
  **`‖S − Σ_{n ≤ N} Tₙ‖ ≤ 2304 (j+1)² e^{−ρ(N+2)²}`** (`Cx.Tser_tail`: `dLim_shiftM`, `exp_neg_lin_le`, `dLim_norm_real`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRSTerm
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The crude bound -/

/-- **`‖T_λ(v)‖ ≤ 192 e^{−Re λ}`** for `Re v ≤ ¼`, `Re λ ≥ 1`. -/
theorem Tint_crude {v lam : Cx} {S Kk : Nat} (hS : R.Le (norm v) (R.ofQ (mq S)))
    (hlam : R.Le (R.ofQ (invSucc Kk)) lam.re) (hv : R.Le v.re (R.ofQ (invSucc 3))) (h1 : R.Le (R.ofQ 1) lam.re) :
    R.Le (norm (Tint v lam hS hlam)) (R.ofQ (mq 192) * R.exp (-lam.re)) := by
  have hc : R.Le (R.ofQ 0) (R.ofQ (mq 48) * R.exp (-lam.re)) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _)
  refine R.le_trans (HInt_le _ _ hc fun n u hu => ?_) (R.le_of_eqv (RE.eqv [R.exp (-lam.re)]
    (e1 := .mul (.mul (.const (mq 48)) (.var 0)) (.const (mq 4))) (e2 := .mul (.const (mq 192)) (.var 0))
    fun v => by simp only [RE.ev]; qeq))
  have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le (ofInt_nonneg _)) hu
  -- `Re λ · eᵘ ≥ Re λ + u`: `eᵘ ≥ 1 + u` and `Re λ ≥ 1`
  have hE : R.Le (lam.re + u) (lam.re * R.exp u) := by
    have h2 : R.Le (lam.re * (R.ofQ 1 + u)) (lam.re * R.exp u) :=
      R.mul_le_mul_left' (R.le_trans (R.ofQ_le (by decide)) h1) (R.one_add_le_exp hu0)
    refine R.le_trans ?_ h2
    refine R.le_trans (R.le_of_eqv (RE.eqv [lam.re, u] (e1 := .add (.var 0) (.var 1))
      (e2 := .add (.mul (.var 0) (.const 1)) (.mul (.const 1) (.var 1))) fun v => by qringc)) ?_
    exact R.le_trans (R.add_le_add (R.le_refl _) (R.mul_le_mul_nonneg h1 hu0)) (R.le_of_eqv (RE.eqv [lam.re, u]
      (e1 := .add (.mul (.var 0) (.const 1)) (.mul (.var 0) (.var 1))) (e2 := .mul (.var 0) (.add (.const 1) (.var 1)))
      fun v => by qringc))
  -- the exponent: `Re v · u − Re λ eᵘ ≤ u/4 − Re λ − u ≤ −Re λ − u/2`
  have hX : R.Le (v.re * u + -(lam.re * R.exp u)) (-lam.re + -(R.ofQ (invSucc 1) * u)) := by
    refine R.le_trans (R.add_le_add (R.mul_le_mul_nonneg hv hu0) (R.neg_le_neg hE)) ?_
    refine R.le_trans (R.le_of_eqv (RE.eqv [lam.re, u] (e1 := .add (.mul (.const (invSucc 3)) (.var 1)) (.neg (.add (.var 0) (.var 1))))
      (e2 := .add (.add (.neg (.var 0)) (.neg (.mul (.const (invSucc 1)) (.var 1)))) (.neg (.mul (.const (invSucc 3)) (.var 1))))
      fun v => by simp only [RE.ev]; qeq)) ?_
    refine R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.mul_nonneg (R.ofQ_le (invSucc_nonneg _)) hu0))) (R.le_of_eqv ?_)
    exact RE.eqv [-lam.re + -(R.ofQ (invSucc 1) * u)] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by qringc
  refine R.le_trans (norm_exp_le2 _) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (R.le_trans (R.le_of_eqv (R.exp_respects (eE_re v lam u))) (R.le_trans (R.exp_mono hX)
      (R.le_trans (R.le_of_eqv (R.exp_add _ _)) (R.mul_le_mul_left' (R.exp_nonneg _)
        (R.le_trans (R.exp_mono (R.neg_le_neg (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg _)) hu)))
          (R.le_trans (R.le_of_eqv (R.exp_respects (R.neg_respects (R.eqv_symm (ofQ_mul2 _ _))))) (exp_neg_lin_le 1 n)))))))) (R.le_of_eqv ?_))
  exact RE.eqv [R.exp (-lam.re), r2 n]
    (e1 := .mul (.const (mq 2)) (.mul (.var 0) (.mul (.const (mq (6 * (1 + 1) * (1 + 1)))) (.var 1))))
    (e2 := .mul (.mul (.const (mq 48)) (.var 0)) (.var 1)) fun v => by simp only [RE.ev]; qeq

/-! ## The tail of the series -/

/-- `Re λₙ ≥ ρ (n+1)²` for `ρ = piL · cφ`, `cφ ≤ cos φ`. -/
theorem lamRS_re_ge_rho {φ : Q} {cφ : Q} (hcφ : R.Le (R.ofQ cφ) (R.cos (R.ofQ φ))) (hcφ0 : Q.Le 0 cφ) (n : Nat) :
    R.Le (R.ofQ (piL * cφ * mq ((n + 1) * (n + 1)))) (lamRS n φ).re := by
  show R.Le _ (R.exp (R.Lm n) * R.cos (R.ofQ φ))
  have hsq : R.Le (R.ofQ 0) (R.ofQ (mq (n + 1)) * R.ofQ (mq (n + 1))) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (ofInt_nonneg _))
  have hpi : R.Le (R.ofQ piL * (R.ofQ (mq (n + 1)) * R.ofQ (mq (n + 1)))) (R.exp (R.Lm n)) :=
    R.le_of_le_of_eqv (R.mul_le_mul_nonneg pi_ge_cert2 hsq) (R.eqv_symm (R.exp_Lm n))
  have h0 : R.Le (R.ofQ 0) (R.ofQ piL * (R.ofQ (mq (n + 1)) * R.ofQ (mq (n + 1)))) :=
    R.mul_nonneg (R.ofQ_le (by unfold piL qpiL2 Q.Le; decide)) hsq
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (ofQ_mul2 _ _) (R.mul_respects (ofQ_mul2 _ _) (sq_ofQ n)))) ?_
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ piL, R.ofQ cφ, R.ofQ (mq (n + 1)) * R.ofQ (mq (n + 1))]
    (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.mul (.var 0) (.var 2)) (.var 1)) fun v => by qring)) ?_
  exact rmul_le2 hpi hcφ (R.exp_nonneg _) (R.ofQ_le hcφ0)

/-- The tail constant. -/
abbrev tailC (j : Nat) : Nat := 2 * (192 * (6 * (j + 1) * (j + 1)))

/-- `ρ(N+2+i)² ≥ ρ(N+2)² + i/(j+1)` when `1/(j+1) ≤ 2ρ(N+2)`, `ρ ≥ 0`. -/
theorem rho_sq_grow {ρ : Q} (hρ0 : Q.Le 0 ρ) {N j : Nat} (hj : Q.Le (invSucc j) (mq 2 * ρ * mq (N + 2))) (i : Nat) :
    R.Le (R.ofQ (ρ * mq ((N + 2) * (N + 2))) + R.ofQ (invSucc j * mq i))
      (R.ofQ (ρ * mq ((N + 1 + i + 1) * (N + 1 + i + 1)))) := by
  have hi0 : R.Le (R.ofQ 0) (R.ofQ (mq i)) := R.ofQ_le (ofInt_nonneg _)
  have hρ0' : R.Le (R.ofQ 0) (R.ofQ ρ) := R.ofQ_le hρ0
  -- `ρ(N+2+i)² = ρ(N+2)² + (2ρ(N+2)) i + ρ i²`
  have e : R.Eqv (R.ofQ (ρ * mq ((N + 1 + i + 1) * (N + 1 + i + 1))))
      (R.ofQ (ρ * mq ((N + 2) * (N + 2))) + (R.ofQ (mq 2 * ρ * mq (N + 2)) * R.ofQ (mq i) + R.ofQ ρ * (R.ofQ (mq i) * R.ofQ (mq i)))) :=
    RE.eqv [] (e1 := .const (ρ * mq ((N + 1 + i + 1) * (N + 1 + i + 1))))
      (e2 := .add (.const (ρ * mq ((N + 2) * (N + 2)))) (.add (.mul (.const (mq 2 * ρ * mq (N + 2))) (.const (mq i)))
        (.mul (.const ρ) (.mul (.const (mq i)) (.const (mq i)))))) fun _ => by
          simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul, Int.natCast_add,
            show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; push_cast; iring
  refine R.le_of_le_of_eqv ?_ (R.eqv_symm e)
  refine R.add_le_add (R.le_refl _) ?_
  refine R.le_trans (R.le_of_eqv (ofQ_mul2 _ _)) (R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le hj) hi0) ?_)
  exact R.le_trans (R.le_of_eqv (R.eqv_symm (R.add_zero0 _))) (R.add_le_add (R.le_refl _) (R.mul_nonneg hρ0' (R.mul_nonneg hi0 hi0)))

/-- **The tail of the Riemann–Siegel series**: `‖S − Σ_{n ≤ N} Tₙ‖ ≤ tailC j · e^{−ρ(N+2)²}` for `ρ = piL·cφ`,
  `cφ ≤ cos φ`, `1 ≤ ρ(N+2)²` and `1/(j+1) ≤ 2ρ(N+2)`. -/
theorem Tser_tail {t φ : Q} {Kk : Nat} (hc : CosLow φ Kk) (hφ : Q.Lt 0 φ) {Bb : Nat} (hbB : Q.Le φ (mq Bb))
    {cφ : Q} (hcφ : R.Le (R.ofQ cφ) (R.cos (R.ofQ φ))) (hcφ0 : Q.Le 0 cφ) (N j : Nat)
    (h1 : Q.Le 1 (piL * cφ * mq ((N + 2) * (N + 2)))) (hj : Q.Le (invSucc j) (mq 2 * (piL * cφ) * mq (N + 2))) :
    R.Le (norm (Tser (wLine (R.ofQ t)) (norm_le_cxM _) hc hφ hbB +
        -dsum (fun n => Tint (wLine (R.ofQ t)) (lamRS n φ) (norm_le_cxM _) (lamRS_re_ge hc hφ n)) N))
      (R.ofQ (mq (tailC j)) * R.exp (-R.ofQ (piL * cφ * mq ((N + 2) * (N + 2))))) := by
  have hT := Tser_dbound (norm_le_cxM (wLine (R.ofQ t))) hc hφ hbB
  have hsh := dLim_shiftM hT (N + 1)
  have hρ0 : Q.Le 0 (piL * cφ) := Q.mul_nonneg (by unfold piL qpiL2 Q.Le; decide) hcφ0
  -- `S − Σ_{n ≤ N} = Σ_i T_{N+1+i}`
  have e : Eqv (Tser (wLine (R.ofQ t)) (norm_le_cxM _) hc hφ hbB +
      -dsum (fun n => Tint (wLine (R.ofQ t)) (lamRS n φ) (norm_le_cxM _) (lamRS_re_ge hc hφ n)) N)
      (dLim (fun i => Tint (wLine (R.ofQ t)) (lamRS (N + 1 + i) φ) (norm_le_cxM _) (lamRS_re_ge hc hφ (N + 1 + i)))
        (DBound_shift hT (N + 1))) := by
    refine eqv_trans (add_respects hsh (neg_respects (dsum_esum _ N))) ?_
    exact CE.eqv [esum (fun n => Tint (wLine (R.ofQ t)) (lamRS n φ) (norm_le_cxM _) (lamRS_re_ge hc hφ n)) (N + 1),
      dLim (fun i => Tint (wLine (R.ofQ t)) (lamRS (N + 1 + i) φ) (norm_le_cxM _) (lamRS_re_ge hc hφ (N + 1 + i))) (DBound_shift hT (N + 1))]
      (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) (e2 := .var 1) (fun v => by cering) (fun v => by cering)
  have hc0 : R.Le (R.ofQ 0) (R.ofQ (mq (192 * (6 * (j + 1) * (j + 1)))) * R.exp (-R.ofQ (piL * cφ * mq ((N + 2) * (N + 2))))) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _)
  refine R.le_of_eqv_of_le (norm_respects e) (R.le_trans (dLim_norm_real _ hc0 fun i => ?_) (R.le_of_eqv ?_))
  · -- the term `N + 1 + i`
    have hρ := lamRS_re_ge_rho hcφ hcφ0 (N + 1 + i)
    have hgrow := rho_sq_grow hρ0 (N := N) (j := j) hj i
    have h1' : R.Le (R.ofQ 1) (lamRS (N + 1 + i) φ).re :=
      R.le_trans (R.ofQ_le h1) (R.le_trans (R.le_trans (R.le_of_eqv (R.eqv_symm (R.add_zero0 _)))
        (R.add_le_add (R.le_refl _) (R.ofQ_le (Q.mul_nonneg (invSucc_nonneg _) (ofInt_nonneg _))))) (R.le_trans hgrow hρ))
    have hv : R.Le (wLine (R.ofQ t)).re (R.ofQ (invSucc 3)) := R.le_refl _
    refine R.le_trans (Tint_crude _ _ hv h1') ?_
    -- `e^{−Re λ} ≤ e^{−ρ(N+2)²} e^{−i/(j+1)} ≤ e^{−ρ(N+2)²} · 6(j+1)² (i+1)^{−2}`
    have hexp : R.Le (R.exp (-(lamRS (N + 1 + i) φ).re))
        (R.exp (-R.ofQ (piL * cφ * mq ((N + 2) * (N + 2)))) * R.exp (-R.ofQ (invSucc j * mq i))) :=
      R.le_trans (R.exp_mono (R.neg_le_neg (R.le_trans hgrow hρ))) (R.le_of_eqv (R.eqv_trans (R.exp_respects
        (RE.eqv [] (e1 := .neg (.add (.const (piL * cφ * mq ((N + 2) * (N + 2)))) (.const (invSucc j * mq i))))
          (e2 := .add (.neg (.const (piL * cφ * mq ((N + 2) * (N + 2))))) (.neg (.const (invSucc j * mq i)))) fun _ => by
            simp only [RE.ev]; generalize piL * cφ * mq ((N + 2) * (N + 2)) = a; generalize invSucc j * mq i = b
            unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; iring))
        (R.exp_add _ _)))
    refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_trans hexp (R.mul_le_mul_left' (R.exp_nonneg _)
      (exp_neg_lin_le j i)))) (R.le_of_eqv ?_)
    exact RE.eqv [R.exp (-R.ofQ (piL * cφ * mq ((N + 2) * (N + 2)))), R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) i]
      (e1 := .mul (.const (mq 192)) (.mul (.var 0) (.mul (.const (mq (6 * (j + 1) * (j + 1)))) (.var 1))))
      (e2 := .mul (.mul (.const (mq (192 * (6 * (j + 1) * (j + 1))))) (.var 0)) (.var 1)) fun v => by
        simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b; unfold Q.Eqv mq ofInt
        simp only [mul_num, mul_den, Int.natCast_mul]; iring
  · exact RE.eqv [R.exp (-R.ofQ (piL * cφ * mq ((N + 2) * (N + 2))))]
      (e1 := .mul (.mul (.const (mq (192 * (6 * (j + 1) * (j + 1))))) (.var 0)) (.const (mq (0 + 2))))
      (e2 := .mul (.const (mq (tailC j))) (.var 0)) fun v => by
        simp only [RE.ev]; unfold tailC; generalize v 0 = a; unfold Q.Eqv mq ofInt
        simp only [mul_num, mul_den, Int.natCast_mul]; iring

end Cx

end TDLean.Constructive
