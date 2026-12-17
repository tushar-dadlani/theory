/-
  TDLean.Constructive.CxBSD800Chi20 -- **the odd character `χ₂₀ = χ₄χ₅` mod 20: Gauss sum, root number and theta
  transformation; the theta transformation of the even `χ₅`**, choice-free.

  UNCONDITIONAL. Mellin variable `u`, `ℓ_n = log(n+1)` (`R.lnat n`):
  * `Cx.chi20v r = χ₄(r mod 4) χ₅(r mod 5)`, the odd primitive character mod 20, with the finitely many decidable
    hypotheses of `Cx.theta_u_odd` (`Cx.chi20_bd`, `Cx.chi20_h0`, `Cx.chi20_odd`, `Cx.chi20_gauss`, `Cx.chi20_negO`);
  * **`Cx.tau20_mul`**: `τ(χ₄χ₅) = τ(χ₄) τ(χ₅)` (classically `χ₄(5)χ₅(4)τ(χ₄)τ(χ₅)`, and `χ₄(5) = χ₅(4) = 1`):
    the double sum `Σ_{a<4, b<5} χ₄(a)χ₅(b) e(a/4 + b/5) = Σ χ₄(a)χ₅(b) e((5a + 4b)/20)` regrouped by the fibres
    of `(a, b) ↦ 5a + 4b mod 20` (`Cx.esum_fiber`, a decidable fibre table);
  * **`Cx.epsO_one_chi20`**: the root number `ε(χ₂₀) = 1` (`τ(χ₂₀) = i√20`), from `τ(χ₄) = 2i`
    (`Cx.epsO_one_chi4`), `τ(χ₅) = √5` (`Cx.eps_one_chi5'`) and `log 20 = log 4 + log 5`;
  * **`Cx.psi20_transform`**: `Ψ₂₀(e^{−u}/20) = e^{3u/2} Ψ₂₀(e^u/20)` for `Ψ₂₀(x) = Σ_{m≥1} χ₂₀(m) m e^{−πm²x}`;
  * **`Cx.psi5_transform`**: `Ψ_χ₅(e^{−u}/5) = e^{u/2} Ψ_χ₅(e^u/5)` for `Ψ_χ₅(x) = Σ_{m≥1} χ₅(m) e^{−πm²x}`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxOddM4
import TDLean.Constructive.CxLMellin7
import TDLean.Constructive.CxPerron1T
import TDLean.Constructive.CxCE
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The character `χ₂₀ = χ₄χ₅` -/

/-- The odd primitive character mod 20, `χ₄χ₅`. -/
def chi20v (r : Nat) : Int := chi4v (r % 4) * chi5v (r % 5)

theorem chi20_bd : ∀ r, r < 19 + 1 → -1 ≤ chi20v r ∧ chi20v r ≤ 1 := by decide

theorem chi20_h0 : chi20v 0 = 0 := by decide

theorem chi20_odd : ∀ r, r < 19 → chi20v (19 - r) = -chi20v (r + 1) := by decide

theorem chi20_negO : ∀ m, m < 19 + 1 → chi20v ((19 * m) % (19 + 1)) = -chi20v m := by decide

theorem chi20_gauss : ∀ m, m < 19 + 1 → ∀ t, t < 19 + 1 →
    fibZ chi20v (fun r => (m * r) % (19 + 1)) (19 + 1) t = chi20v m * chi20v t := by decide

/-! ## `τ(χ₄χ₅) = τ(χ₄)τ(χ₅)` -/

/-- `Σ_{a<A} Σ_{b<B} F(Ba + b) = Σ_{r<BA} F r`. -/
theorem esum_blk (F : Nat → Cx) (B : Nat) : ∀ A,
    Eqv (esum (fun a => esum (fun b => F (B * a + b)) B) A) (esum F (B * A))
  | 0 => by rw [Nat.mul_zero]; exact eqv_refl _
  | A + 1 => by
    rw [Nat.mul_succ]
    exact eqv_trans (add_respects (esum_blk F B A) (eqv_refl _)) (eqv_symm (esum_add F (B * A) B))

/-- The weight `χ₄(a)χ₅(b)` of `r = 5a + b`. -/
def chi20w (r : Nat) : Int := chi4v (r / 5) * chi5v (r % 5)

/-- The phase index `5a + 4b mod 20` of `r = 5a + b`. -/
def chi20s (r : Nat) : Nat := (5 * (r / 5) + 4 * (r % 5)) % 20

theorem chi20_fib : ∀ t, t < 20 → fibZ chi20w chi20s 20 t = chi20v t := by decide

/-- `e(a/4) e(b/5) = e((5a + 4b)/20)`. -/
theorem eQ45 (a b : Nat) : Eqv (eQ 3 a * eQ 4 b) (eQ 19 ((5 * a + 4 * b) % 20)) := by
  refine eqv_trans (ee_add _ _) (eqv_trans ?_ (eQ_mod 19 (5 * a + 4 * b)))
  unfold eQ
  exact ee_respects (RE.eqv [] (e1 := .add (.const (mq a * invSucc 3)) (.const (mq b * invSucc 4)))
    (e2 := .const (mq (5 * a + 4 * b) * invSucc 19)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc
      simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul, Int.natCast_add]; push_cast; iring)

theorem tau20_term (a b : Nat) (hb : b < 5) :
    Eqv ((ofZ (chi4v a) * eQ 3 a) * (ofZ (chi5v b) * eQ 4 b))
      ((fun r => ofZ (chi20w r) * eQ 19 (chi20s r)) (5 * a + b)) := by
  have h1 : (5 * a + b) / 5 = a := by omega
  have h2 : (5 * a + b) % 5 = b := by omega
  show Eqv _ (ofZ (chi4v ((5 * a + b) / 5) * chi5v ((5 * a + b) % 5)) *
    eQ 19 ((5 * ((5 * a + b) / 5) + 4 * ((5 * a + b) % 5)) % 20))
  rw [h1, h2]
  refine eqv_trans (comm4f _ _ _ _) (eqv_trans (mul_respects (eqv_trans (mul_comm _ _) (eqv_symm (ofZ_mul _ _)))
    (eQ45 a b)) (eqv_refl _))

/-- **`τ(χ₄χ₅) = τ(χ₄) τ(χ₅)`**. -/
theorem tau20_mul : Eqv (tauGc 19 chi20v) (tauGc 3 chi4v * tauGc 4 chi5v) := by
  refine eqv_symm (eqv_trans (esum_mul_esum _ _ 5 4) (eqv_trans
    (esum_respects' fun a _ => esum_respects' fun b hb => tau20_term a b hb) ?_))
  refine eqv_trans (esum_blk (fun r => ofZ (chi20w r) * eQ 19 (chi20s r)) 5 4) ?_
  refine eqv_trans (esum_fiber chi20w chi20s (eQ 19) 20 20 fun r _ => Nat.mod_lt _ (by omega)) ?_
  exact esum_respects' fun t ht => by rw [chi20_fib t ht]; exact eqv_refl _

/-! ## The root number `ε(χ₂₀) = 1` -/

/-- `20 e^{−(3/2)ℓ₁₉} = (4 e^{−(3/2)ℓ₃}) e^{−ℓ₄/2}`, from `ℓ₁₉ = ℓ₃ + ℓ₄` and `e^{ℓ₄} = 5`. -/
theorem eps20_real : R.Eqv (R.ofQ (mq (19 + 1)) * R.exp (-(R.ofQ (mq 3 * invSucc 1) * R.lnat 19)))
    ((R.ofQ (mq (3 + 1)) * R.exp (-(R.ofQ (mq 3 * invSucc 1) * R.lnat 3))) *
      R.exp (-(R.ofQ (invSucc 1) * R.lnat 4))) := by
  have l : R.Eqv (R.lnat 3 + R.lnat 4) (R.lnat 19) := lnat_add 3 4
  have s1 : R.Eqv (R.ofQ (mq (19 + 1)) * R.exp (-(R.ofQ (mq 3 * invSucc 1) * R.lnat 19)))
      (R.ofQ (mq (3 + 1)) * (R.ofQ (mq (4 + 1)) * R.exp (-(R.ofQ (mq 3 * invSucc 1) * (R.lnat 3 + R.lnat 4))))) := by
    refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.exp_respects (R.neg_respects
      (R.mul_respects (R.eqv_refl _) (R.eqv_symm l))))) ?_
    exact RE.eqv [R.exp (-(R.ofQ (mq 3 * invSucc 1) * (R.lnat 3 + R.lnat 4)))]
      (e1 := .mul (.const (mq (19 + 1))) (.var 0)) (e2 := .mul (.const (mq (3 + 1))) (.mul (.const (mq (4 + 1))) (.var 0)))
      fun v => by qrz
  refine R.eqv_trans s1 ?_
  have s2 : R.Eqv (R.ofQ (mq (4 + 1)) * R.exp (-(R.ofQ (mq 3 * invSucc 1) * (R.lnat 3 + R.lnat 4))))
      (R.exp (-(R.ofQ (mq 3 * invSucc 1) * R.lnat 3)) * R.exp (-(R.ofQ (invSucc 1) * R.lnat 4))) := by
    refine R.eqv_trans (R.mul_respects (R.eqv_symm (R.exp_lnat 4)) (R.eqv_refl _)) (R.eqv_trans
      (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects ?_) (R.exp_add _ _)))
    exact RE.eqv [R.lnat 3, R.lnat 4]
      (e1 := .add (.var 1) (.neg (.mul (.const (mq 3 * invSucc 1)) (.add (.var 0) (.var 1)))))
      (e2 := .add (.neg (.mul (.const (mq 3 * invSucc 1)) (.var 0))) (.neg (.mul (.const (invSucc 1)) (.var 1))))
      fun v => by qrz
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) s2) ?_
  exact RE.eqv [R.exp (-(R.ofQ (mq 3 * invSucc 1) * R.lnat 3)), R.exp (-(R.ofQ (invSucc 1) * R.lnat 4))]
    (e1 := .mul (.const (mq (3 + 1))) (.mul (.var 0) (.var 1)))
    (e2 := .mul (.mul (.const (mq (3 + 1))) (.var 0)) (.var 1)) fun v => by qrz

/-- **The root number of `χ₂₀ = χ₄χ₅` is `1`**: `τ(χ₂₀) = i√20`. -/
theorem epsO_one_chi20 : Eqv (epsO 19 chi20v) (ofR (R.ofQ 1)) := by
  have e4 : Eqv ((ofR (R.ofQ (mq (3 + 1))) * -(I * tauGc 3 chi4v)) *
      ofR (R.exp (-(R.ofQ (mq 3 * invSucc 1) * R.lnat 3)))) (ofR (R.ofQ 1)) := epsO_one_chi4
  have e5 : Eqv (tauGc 4 chi5v * ofR (R.exp (-(R.ofQ (invSucc 1) * R.lnat 4)))) (ofR (R.ofQ 1)) := eps_one_chi5'
  show Eqv ((ofR (R.ofQ (mq (19 + 1))) * -(I * tauGc 19 chi20v)) *
    ofR (R.exp (-(R.ofQ (mq 3 * invSucc 1) * R.lnat 19)))) (ofR (R.ofQ 1))
  have er : Eqv (ofR (R.ofQ (mq (19 + 1))) * ofR (R.exp (-(R.ofQ (mq 3 * invSucc 1) * R.lnat 19))))
      ((ofR (R.ofQ (mq (3 + 1))) * ofR (R.exp (-(R.ofQ (mq 3 * invSucc 1) * R.lnat 3)))) *
        ofR (R.exp (-(R.ofQ (invSucc 1) * R.lnat 4)))) :=
    eqv_trans (eqv_symm (ofR_mul' _ _)) (eqv_trans (ofR_respects' eps20_real) (eqv_trans (ofR_mul' _ _)
      (mul_respects (ofR_mul' _ _) (eqv_refl _))))
  refine eqv_trans (CE.eqv [ofR (R.ofQ (mq (19 + 1))), I, tauGc 19 chi20v,
    ofR (R.exp (-(R.ofQ (mq 3 * invSucc 1) * R.lnat 19)))]
    (e1 := .mul (.mul (.var 0) (.neg (.mul (.var 1) (.var 2)))) (.var 3))
    (e2 := .mul (.mul (.var 0) (.var 3)) (.neg (.mul (.var 1) (.var 2)))) (fun v => by cering) (fun v => by cering)) ?_
  refine eqv_trans (mul_respects er (neg_respects (mul_respects (eqv_refl _) tau20_mul))) ?_
  refine eqv_trans (CE.eqv [ofR (R.ofQ (mq (3 + 1))), ofR (R.exp (-(R.ofQ (mq 3 * invSucc 1) * R.lnat 3))),
    ofR (R.exp (-(R.ofQ (invSucc 1) * R.lnat 4))), I, tauGc 3 chi4v, tauGc 4 chi5v]
    (e1 := .mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.neg (.mul (.var 3) (.mul (.var 4) (.var 5)))))
    (e2 := .mul (.mul (.mul (.var 0) (.neg (.mul (.var 3) (.var 4)))) (.var 1)) (.mul (.var 5) (.var 2)))
    (fun v => by cering) (fun v => by cering)) ?_
  exact eqv_trans (mul_respects e4 e5) (one_mul_eqv _)

/-! ## The theta transformations -/

/-- `Ψ₂₀(e^x) = Σ_{m≥1} χ₂₀(m) m e^{−πm²e^x}`. -/
abbrev psiC20 (x : R) : Cx := PsiO 19 chi20v chi20_bd x

theorem psiC20_respects {u u' : R} (h : R.Eqv u u') : Eqv (psiC20 u) (psiC20 u') := PsiO_respects 19 chi20v chi20_bd h

/-- **`Ψ₂₀(e^{−u}/20) = e^{3u/2} Ψ₂₀(e^u/20)`** (from `Cx.theta_u_odd` and `ε(χ₂₀) = 1`). -/
theorem psi20_transform (u : R) :
    Eqv (psiC20 (-u + -R.lnat 19)) (ofR (R.exp (R.ofQ (mq 3 * invSucc 1) * u)) * psiC20 (u + -R.lnat 19)) := by
  have T := theta_u_odd 19 chi20v chi20_bd chi20_h0 chi20_odd chi20_gauss chi20_negO u
    (dbound_ofZ_mul (z := fun i => vN 19 chi20v (i + 1)) (fun i => vN_bd' 19 chi20v chi20_bd (i + 1))
      (qto_dbound (R.abs_le_bound1 (-u + -R.lnat 19))))
    (dbound_ofZ_mul (z := fun i => vN 19 chi20v (i + 1)) (fun i => vN_bd' 19 chi20v chi20_bd (i + 1))
      (qto_dbound (R.abs_le_bound1 (u + -R.lnat 19))))
  change Eqv (psiC20 (-u + -R.lnat 19)) (ofR _ * (tauN 19 chi20v * psiC20 (u + -R.lnat 19))) at T
  refine eqv_trans T ?_
  have e : Eqv (ofR (R.exp (R.ofQ (mq 3 * invSucc 1) * (u + -R.lnat 19))))
      (ofR (R.exp (R.ofQ (mq 3 * invSucc 1) * u)) * ofR (R.exp (-(R.ofQ (mq 3 * invSucc 1) * R.lnat 19)))) :=
    eqv_trans (ofR_respects' (R.eqv_trans (R.exp_respects (RE.eqv [u, R.lnat 19]
      (e1 := .mul (.const (mq 3 * invSucc 1)) (.add (.var 0) (.neg (.var 1))))
      (e2 := .add (.mul (.const (mq 3 * invSucc 1)) (.var 0)) (.neg (.mul (.const (mq 3 * invSucc 1)) (.var 1))))
      fun v => by qring)) (R.exp_add _ _))) (ofR_mul' _ _)
  have eps := epsO_one_chi20
  unfold epsO at eps
  refine eqv_trans (mul_respects e (eqv_refl _)) ?_
  refine eqv_trans (CE.eqv [ofR (R.exp (R.ofQ (mq 3 * invSucc 1) * u)),
    ofR (R.exp (-(R.ofQ (mq 3 * invSucc 1) * R.lnat 19))), tauN 19 chi20v, psiC20 (u + -R.lnat 19)]
    (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
    (e2 := .mul (.var 0) (.mul (.mul (.var 2) (.var 1)) (.var 3))) (fun v => by cering) (fun v => by cering)) ?_
  refine mul_respects (eqv_refl _) (eqv_trans (mul_respects eps (eqv_refl _)) ?_)
  exact CE.eqv [psiC20 (u + -R.lnat 19)] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) (fun v => by cering)
    (fun v => by cering)

/-- `Ψ_χ₅(e^x) = Σ_{m≥1} χ₅(m) e^{−πm²e^x}`. -/
abbrev psiX5 (x : R) : Cx := PsiNc 4 chi5v chi5_bd x

theorem psiX5_respects {u u' : R} (h : R.Eqv u u') : Eqv (psiX5 u) (psiX5 u') := PsiN_respects 4 chi5v chi5_bd h

/-- **`Ψ_χ₅(e^{−u}/5) = e^{u/2} Ψ_χ₅(e^u/5)`** (from `Cx.theta_u_chi` and `τ(χ₅) = √5`). -/
theorem psi5_transform (u : R) :
    Eqv (psiX5 (-u + -R.lnat 4)) (ofR (R.exp (R.ofQ (invSucc 1) * u)) * psiX5 (u + -R.lnat 4)) := by
  have T := theta_u_chi 4 chi5v chi5_bd (by decide) (by decide) (by decide) chi5_gauss (by decide) u
    (dbound_ofZ_mul (z := fun i => vN 4 chi5v (i + 1)) (fun i => vN_bd' 4 chi5v chi5_bd (i + 1))
      (qt_dbound (R.abs_le_bound1 (-u + -R.lnat 4))))
    (dbound_ofZ_mul (z := fun i => vN 4 chi5v (i + 1)) (fun i => vN_bd' 4 chi5v chi5_bd (i + 1))
      (qt_dbound (R.abs_le_bound1 (u + -R.lnat 4))))
  change Eqv (psiX5 (-u + -R.lnat 4)) (ofR _ * (tauGc 4 chi5v * psiX5 (u + -R.lnat 4))) at T
  refine eqv_trans T ?_
  have e : Eqv (ofR (R.exp (R.ofQ (invSucc 1) * (u + -R.lnat 4))))
      (ofR (R.exp (R.ofQ (invSucc 1) * u)) * ofR (R.exp (-(R.ofQ (invSucc 1) * R.lnat 4)))) :=
    eqv_trans (ofR_respects' (R.eqv_trans (R.exp_respects (RE.eqv [u, R.lnat 4]
      (e1 := .mul (.const (invSucc 1)) (.add (.var 0) (.neg (.var 1))))
      (e2 := .add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.const (invSucc 1)) (.var 1))))
      fun v => by qring)) (R.exp_add _ _))) (ofR_mul' _ _)
  have eps : Eqv (tauGc 4 chi5v * ofR (R.exp (-(R.ofQ (invSucc 1) * R.lnat 4)))) (ofR (R.ofQ 1)) := eps_one_chi5'
  refine eqv_trans (mul_respects e (eqv_refl _)) ?_
  refine eqv_trans (CE.eqv [ofR (R.exp (R.ofQ (invSucc 1) * u)),
    ofR (R.exp (-(R.ofQ (invSucc 1) * R.lnat 4))), tauGc 4 chi5v, psiX5 (u + -R.lnat 4)]
    (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
    (e2 := .mul (.var 0) (.mul (.mul (.var 2) (.var 1)) (.var 3))) (fun v => by cering) (fun v => by cering)) ?_
  refine mul_respects (eqv_refl _) (eqv_trans (mul_respects eps (eqv_refl _)) ?_)
  exact one_mul_eqv _

end Cx

end TDLean.Constructive
