/-
  TDLean.Constructive.CxOddM2 -- **W1360: the half-line integrands of a weighted twisted theta series at scale `1/N`**
  (Dirichlet L-function layer, odd characters, rung L3j).

  UNCONDITIONAL, generic:
  * **`owexp_bound`**: `e^{σℓ} (m+1) e^{σ(s−ℓ) − π(m+1)²e^{s−ℓ}} ≤ e^P (S+2)! e^{(S+2)(P+1)} (n+1)^{−2} (m+1)^{−2}` for
    `σ ≤ S`, `s ≥ n`, `0 ≤ ℓ ≤ P` — the weight `m+1` is absorbed by `oexp_key` (shift by `log 2`) and the even
    estimate `shexp_bound` at `σ − ½`, `ℓ + log 2`;
  * `Cx.hTo c v P m u = e^{vℓ} c(m+1)(m+1) e^{v(u⁺−ℓ) − π(m+1)²e^{u⁺−ℓ}}` satisfies the right product bound for **every**
    `v` (`Cx.hTo_rpb`);
  * `Cx.Hvo c v P u = e^{vu⁺} Σ_{m≥1} c(m) m e^{−πm²e^{u⁺}/N}` and `Cx.Ivo c v P = ∫_0^∞ Hvo`, defined for every `v`.
  Nothing about zeros.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxOddM1
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **The weighted estimate at scale `e^{L−ℓ}`**. -/
theorem owexp_bound {S n m P : Nat} {σ ℓ s : R} (hσ : R.Le σ (R.ofQ (mq S)))
    (hs : R.Le (R.ofQ (mq n)) s) (hℓ0 : R.Le (R.ofQ 0) ℓ) (hℓ1 : R.Le ℓ (R.ofQ (mq P))) :
    R.Le (R.exp (σ * ℓ) * (R.ofQ (mq (m + 1)) * R.exp (σ * (s + -ℓ) + -(R.exp (R.Lm m) * R.exp (s + -ℓ)))))
      (R.ofQ (mq (eB P)) * (R.ofQ (mq (fact (S + 2))) * (R.ofQ (mq (eB ((S + 2) * (P + 1)))) *
        (R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) m)))) := by
  -- the weight, via the key estimate at `x = s − ℓ`
  have e_u : R.Eqv (R.exp (s + -ℓ)) (R.exp (s + -ℓ + -R.lnat 1) * R.ofQ (mq 2)) :=
    R.eqv_trans (R.exp_respects (RE.eqv [s + -ℓ, R.lnat 1] (e1 := .var 0)
      (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) fun v => by qrv))
      (R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.eqv_refl _) (R.exp_lnat 1)))
  have hF : R.Eqv (R.exp (R.Lm m) * R.exp (s + -ℓ))
      (R.ofQ 2 * (R.exp (R.Lm m) * R.exp (s + -ℓ + -R.lnat 1))) :=
    R.eqv_trans (R.mul_respects (R.eqv_refl _) e_u) (RE.eqv [R.exp (R.Lm m), R.exp (s + -ℓ + -R.lnat 1)]
      (e1 := .mul (.var 0) (.mul (.var 1) (.const (mq 2)))) (e2 := .mul (.const 2) (.mul (.var 0) (.var 1)))
      fun v => by qrw)
  have hX : R.Le (R.Lm m + (s + -ℓ)) (R.exp (R.Lm m) * R.exp (s + -ℓ)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [R.Lm m + (s + -ℓ)] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0))
      fun v => by qrv)) (R.le_trans (R.sig_le_exp (R.ofQ_le (by unfold Q.Le; decide))
        (R.le_refl _) (R.Lm m + (s + -ℓ))) (R.le_of_eqv (R.exp_add _ _)))
  have hk := oexp_key (l := R.lnat m) (σ := σ) (ℓ := R.lnat 1) (Lm_ge m) hX hF
  have w1 : R.Le (R.ofQ (mq (m + 1)) * R.exp (σ * (s + -ℓ) + -(R.exp (R.Lm m) * R.exp (s + -ℓ))))
      (R.exp ((σ + -R.ofQ (invSucc 1)) * R.lnat 1 + ((σ + -R.ofQ (invSucc 1)) * (s + -ℓ + -R.lnat 1) +
        -(R.exp (R.Lm m) * R.exp (s + -ℓ + -R.lnat 1))))) :=
    R.le_trans (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_symm (R.exp_lnat m)) (R.eqv_refl _))
      (R.eqv_symm (R.exp_add _ _)))) (R.exp_mono hk)
  -- regroup the exponent around `ℓ' = ℓ + log 2`
  have hE : R.Eqv (R.exp (R.Lm m) * R.exp (s + -ℓ + -R.lnat 1)) (R.exp (R.Lm m) * R.exp (s + -(ℓ + R.lnat 1))) :=
    R.mul_respects (R.eqv_refl _) (R.exp_respects (RE.eqv [s, ℓ, R.lnat 1]
      (e1 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.var 2)))
      (e2 := .add (.var 0) (.neg (.add (.var 1) (.var 2)))) fun v => by qrv))
  generalize R.exp (R.Lm m) * R.exp (s + -ℓ + -R.lnat 1) = E at w1 hE
  have reg : R.Eqv (σ * ℓ + ((σ + -R.ofQ (invSucc 1)) * R.lnat 1 + ((σ + -R.ofQ (invSucc 1)) *
      (s + -ℓ + -R.lnat 1) + -E)))
      (ℓ * R.ofQ (invSucc 1) + ((σ + -R.ofQ (invSucc 1)) * (ℓ + R.lnat 1) + ((σ + -R.ofQ (invSucc 1)) *
        (s + -(ℓ + R.lnat 1)) + -(R.exp (R.Lm m) * R.exp (s + -(ℓ + R.lnat 1)))))) := by
    refine R.eqv_trans ?_ (R.add_respects (R.eqv_refl _) (R.add_respects (R.eqv_refl _)
      (R.add_respects (R.eqv_refl _) (R.neg_respects hE))))
    exact RE.eqv [σ, ℓ, s, R.lnat 1, E]
      (e1 := .add (.mul (.var 0) (.var 1)) (.add (.mul (.add (.var 0) (.neg (.const (invSucc 1)))) (.var 3))
        (.add (.mul (.add (.var 0) (.neg (.const (invSucc 1))))
          (.add (.add (.var 2) (.neg (.var 1))) (.neg (.var 3)))) (.neg (.var 4)))))
      (e2 := .add (.mul (.var 1) (.const (invSucc 1))) (.add (.mul (.add (.var 0) (.neg (.const (invSucc 1))))
        (.add (.var 1) (.var 3))) (.add (.mul (.add (.var 0) (.neg (.const (invSucc 1))))
          (.add (.var 2) (.neg (.add (.var 1) (.var 3))))) (.neg (.var 4))))) fun v => by qrv
  have hσ' : R.Le (σ + -R.ofQ (invSucc 1)) (R.ofQ (mq S)) := R.le_trans (sub_half_le σ) hσ
  have hℓ' : R.Le (ℓ + R.lnat 1) (R.ofQ (mq (P + 1))) :=
    R.le_trans (R.add_le_add hℓ1 (R.lnat_le_nat 1)) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (mq P)) (.const (mq 1))) (e2 := .const (mq (P + 1))) fun v => by qrv))
  have b := shexp_bound (m := m) hσ' hs hℓ' (Lm_ge m)
  have hh : R.Le (R.exp (ℓ * R.ofQ (invSucc 1))) (R.ofQ (mq (eB P))) :=
    rexp_le_eB' (R.le_trans (R.le_trans (R.mul_le_mul_left' hℓ0 (R.ofQ_le (invSucc_le_one 1)))
      (R.le_of_eqv (RE.eqv [ℓ] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by qrv))) hℓ1)
  refine R.le_trans (R.mul_le_mul_left' (R.exp_nonneg _) w1) (R.le_trans (R.le_of_eqv
    (R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects reg) (R.eqv_trans (R.exp_add _ _)
      (R.mul_respects (R.eqv_refl _) (R.exp_add _ _)))))) ?_)
  exact R.le_trans (R.mul_le_mul_nonneg hh (R.mul_nonneg (R.exp_nonneg _) (R.exp_nonneg _)))
    (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) b)

/-! ## The half-line terms -/

/-- `hTo c v P m u = e^{vℓ} c(m+1)(m+1) e^{v(u⁺−ℓ) − π(m+1)²e^{u⁺−ℓ}}` with `ℓ = log(P+1)`. -/
abbrev hTo (c : Nat → Int) (v : Cx) (P m : Nat) (u : R) : Cx :=
  exp (v * ofR (R.lnat P)) * thTo c v m (R.rpos u + -R.lnat P)

abbrev hKo (S P : Nat) : Nat := 4 * (eB P * (fact (S + 2) * eB ((S + 2) * (P + 1))))

/-- **The right product bound for every `v`** with `‖v‖ ≤ S`. -/
theorem hTo_rpb {c : Nat → Int} (hc : ∀ i, -1 ≤ c i ∧ c i ≤ 1) {S : Nat} {v : Cx}
    (hS : R.Le (norm v) (R.ofQ (mq S))) (P : Nat) : RPB (hTo c v P) (hKo S P) 0 := by
  intro m n u hu
  show R.Le (norm (exp (v * ofR (R.lnat P)) * (ofZ (c (m + 1)) * (ofR (R.ofQ (mq (m + 1))) *
    thT v m (R.rpos u + -R.lnat P))))) _
  generalize R.rpos u = s at hu ⊢
  have hre1 : R.Eqv (v * ofR (R.lnat P)).re (v.re * R.lnat P) :=
    RE.eqv [v.re, v.im, R.lnat P] (e1 := .add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0))))
      (e2 := .mul (.var 0) (.var 2)) fun v => by qringc
  have hre2 : R.Eqv (v * ofR (s + -R.lnat P) + -ofR (R.exp (R.Lm m) * R.exp (s + -R.lnat P))).re
      (v.re * (s + -R.lnat P) + -(R.exp (R.Lm m) * R.exp (s + -R.lnat P))) :=
    RE.eqv [v.re, v.im, s + -R.lnat P, R.exp (R.Lm m) * R.exp (s + -R.lnat P)]
      (e1 := .add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0)))) (.neg (.var 3)))
      (e2 := .add (.mul (.var 0) (.var 2)) (.neg (.var 3))) fun v => by qringc
  have h2 : R.Le (R.ofQ 0) (R.ofQ (mq 2)) := R.ofQ_le (ofInt_nonneg _)
  have hA0 : R.Le (R.ofQ 0) (R.ofQ (mq (m + 1))) := R.ofQ_le (ofInt_nonneg _)
  have n1 : R.Le (norm (exp (v * ofR (R.lnat P)))) (R.ofQ (mq 2) * R.exp (v.re * R.lnat P)) :=
    R.le_trans (norm_exp_le2 _) (R.mul_le_mul_left' h2 (R.le_of_eqv (R.exp_respects hre1)))
  have n2 : R.Le (norm (ofZ (c (m + 1)) * (ofR (R.ofQ (mq (m + 1))) * thT v m (s + -R.lnat P))))
      (R.ofQ (mq 1) * (R.ofQ (mq (m + 1)) * (R.ofQ (mq 2) * R.exp (v.re * (s + -R.lnat P) +
        -(R.exp (R.Lm m) * R.exp (s + -R.lnat P)))))) :=
    R.le_trans (norm_mul_le_of (ofZ_le1 (hc (m + 1)).1 (hc (m + 1)).2)) (R.mul_le_mul_left'
      (R.ofQ_le (ofInt_nonneg _)) (R.le_of_eqv_of_le (norm_ofR_mul _ _) (R.le_trans (R.mul_le_mul_nonneg
        (R.le_of_eqv (R.abs_of_nonneg hA0)) (norm_nonneg _)) (R.mul_le_mul_left' hA0
          (R.le_trans (norm_exp_le2 _) (R.mul_le_mul_left' h2 (R.le_of_eqv (R.exp_respects hre2))))))))
  have b := owexp_bound (m := m) (re_le_S hS) hu (R.lnat_nonneg P) (R.lnat_le_nat P)
  have b4 : R.Le (R.ofQ (mq 4) * (R.exp (v.re * R.lnat P) * (R.ofQ (mq (m + 1)) *
      R.exp (v.re * (s + -R.lnat P) + -(R.exp (R.Lm m) * R.exp (s + -R.lnat P))))))
      (R.ofQ (mq 4) * (R.ofQ (mq (eB P)) * (R.ofQ (mq (fact (S + 2))) * (R.ofQ (mq (eB ((S + 2) * (P + 1)))) *
        (R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) m))))) :=
    R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) b
  have eL : R.Eqv ((R.ofQ (mq 2) * R.exp (v.re * R.lnat P)) * (R.ofQ (mq 1) * (R.ofQ (mq (m + 1)) *
      (R.ofQ (mq 2) * R.exp (v.re * (s + -R.lnat P) + -(R.exp (R.Lm m) * R.exp (s + -R.lnat P)))))))
      (R.ofQ (mq 4) * (R.exp (v.re * R.lnat P) * (R.ofQ (mq (m + 1)) *
        R.exp (v.re * (s + -R.lnat P) + -(R.exp (R.Lm m) * R.exp (s + -R.lnat P)))))) :=
    RE.eqv [R.exp (v.re * R.lnat P), R.ofQ (mq (m + 1)),
      R.exp (v.re * (s + -R.lnat P) + -(R.exp (R.Lm m) * R.exp (s + -R.lnat P)))]
      (e1 := .mul (.mul (.const (mq 2)) (.var 0)) (.mul (.const (mq 1)) (.mul (.var 1) (.mul (.const (mq 2)) (.var 2)))))
      (e2 := .mul (.const (mq 4)) (.mul (.var 0) (.mul (.var 1) (.var 2)))) fun v => by qrz
  have eR : R.Eqv (R.ofQ (mq 4) * (R.ofQ (mq (eB P)) * (R.ofQ (mq (fact (S + 2))) *
      (R.ofQ (mq (eB ((S + 2) * (P + 1)))) *
        (R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) m)))))
      ((R.ofQ (mq (hKo S P)) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) m) * r2 n) :=
    RE.eqv [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n, R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) m]
      (e1 := .mul (.const (mq 4)) (.mul (.const (mq (eB P))) (.mul (.const (mq (fact (S + 2))))
        (.mul (.const (mq (eB ((S + 2) * (P + 1))))) (.mul (.var 0) (.var 1))))))
      (e2 := .mul (.mul (.const (mq (hKo S P))) (.var 1)) (.var 0)) fun v => by
        simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b; unfold hKo
        generalize fact (S + 2) = F; generalize eB ((S + 2) * (P + 1)) = E; generalize eB P = E'
        unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring
  exact R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 n1 n2 (R.mul_nonneg h2 (R.exp_nonneg _))
    (norm_nonneg _)) (R.le_trans (R.le_of_eqv eL) (R.le_trans b4 (R.le_of_eqv eR))))

/-- The modulus of continuity of `hTo`. -/
abbrev hToω (c : Nat → Int) (v : Cx) (P m : Nat) : Nat → Nat → Nat := fun A k =>
  thTω v m (A + 2 ^ P) (cxM (ofR (R.ofQ (mq (m + 1)))) *
    (cxM (ofZ (c (m + 1))) * (cxM (exp (v * ofR (R.lnat P))) * (k + 1) + 1) + 1))

theorem hTo_locuc (c : Nat → Int) (v : Cx) (P m : Nat) : LocUC (hTo c v P m) (hToω c v P m) := by
  have h1 : LocUC (fun u => thTo c v m (u + -R.lnat P)) (fun A k => thTω v m (A + 2 ^ P)
      (cxM (ofR (R.ofQ (mq (m + 1)))) * (cxM (ofZ (c (m + 1))) * (k + 1) + 1))) :=
    locuc_shift (thTo_locuc c v m) (lnat_abs_neg P)
  have h2 : LocUC (fun u => thTo c v m (R.rpos u + -R.lnat P)) (fun A k => thTω v m (A + 2 ^ P)
      (cxM (ofR (R.ofQ (mq (m + 1)))) * (cxM (ofZ (c (m + 1))) * (k + 1) + 1))) :=
    locuc_rpos (f := fun u => thTo c v m (u + -R.lnat P)) h1
  exact locuc_cmul (g := fun u => thTo c v m (R.rpos u + -R.lnat P)) (ω := fun A k => thTω v m (A + 2 ^ P)
      (cxM (ofR (R.ofQ (mq (m + 1)))) * (cxM (ofZ (c (m + 1))) * (k + 1) + 1))) (exp (v * ofR (R.lnat P))) h2

/-- **`H_v(u) = e^{vu⁺} Σ_{m≥1} c(m) m e^{−πm²e^{u⁺}/N}`**. -/
def Hvo (c : Nat → Int) (hc : ∀ i, -1 ≤ c i ∧ c i ≤ 1) (v : Cx) {S : Nat} (hS : R.Le (norm v) (R.ofQ (mq S)))
    (P : Nat) (u : R) : Cx :=
  tsumR (hTo c v P) (hTo_rpb hc hS P) u

theorem Hvo_locuc (c : Nat → Int) (hc : ∀ i, -1 ≤ c i ∧ c i ≤ 1) (v : Cx) {S : Nat}
    (hS : R.Le (norm v) (R.ofQ (mq S))) (P : Nat) :
    LocUC (Hvo c hc v hS P) (fun A k => ωS (hToω c v P) (dμ (hKo S P) 0 (3 * k + 2)) A (3 * k + 2)) :=
  locuc_tsumR (fun m => hTo_locuc c v P m) (hTo_rpb hc hS P)

theorem Hvo_rdecay (c : Nat → Int) (hc : ∀ i, -1 ≤ c i ∧ c i ≤ 1) (v : Cx) {S : Nat}
    (hS : R.Le (norm v) (R.ofQ (mq S))) (P : Nat) : RDecay (Hvo c hc v hS P) (hKo S P * (0 + 2)) :=
  rdecay_tsumR (hTo_rpb hc hS P)

/-- **`I_c(v) = ∫_0^∞ e^{vu} Σ_{m≥1} c(m) m e^{−πm²e^u/N} du`**, defined for every `v`. -/
def Ivo (c : Nat → Int) (hc : ∀ i, -1 ≤ c i ∧ c i ≤ 1) (v : Cx) {S : Nat} (hS : R.Le (norm v) (R.ofQ (mq S)))
    (P : Nat) : Cx :=
  HInt (Hvo c hc v hS P) (Hvo_locuc c hc v hS P) (Hvo_rdecay c hc v hS P)

/-- `I_c(v)` does not depend on the bound `S`, and respects `v ≈ v'`. -/
theorem Ivo_congr (c : Nat → Int) (hc : ∀ i, -1 ≤ c i ∧ c i ≤ 1) {v v' : Cx} (e : Eqv v v') {S S' : Nat}
    (hS : R.Le (norm v) (R.ofQ (mq S))) (hS' : R.Le (norm v') (R.ofQ (mq S'))) (P : Nat) :
    Eqv (Ivo c hc v hS P) (Ivo c hc v' hS' P) :=
  HInt_congr _ _ _ _ fun _ => dLim_congr _ _ fun m =>
    mul_respects (exp_respects (mul_respects e (eqv_refl _)))
      (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (thT_respects_w e m _)))

end Cx

end TDLean.Constructive
