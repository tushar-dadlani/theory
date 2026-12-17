/-
  TDLean.Constructive.CxLMellin2 -- **W1345: the half-line integrands of a twisted theta series at scale `1/N`**
  (Dirichlet L-function layer, rung L2j).

  UNCONDITIONAL, generic:
  * **`Cx.shexp_bound`**: `e^{σℓ} e^{σ(s−ℓ) − e^L e^{s−ℓ}} ≤ (S+2)! e^{(S+2)P} (m+1)^{−2} (n+1)^{−2}` for
    `σ ≤ S`, `s ≥ n`, `0 ≤ ℓ ≤ P`, `L ≥ 2 log(m+1)` — via `e^{σx − e^x} ≤ k! e^{(σ−k)x}`;
  * `Cx.hT c v P m u = e^{vℓ} c(m+1) e^{v(u⁺−ℓ) − π(m+1)²e^{u⁺−ℓ}}` (`ℓ = log N`), i.e.
    `c(m+1) e^{vu⁺ − π(m+1)²e^{u⁺}/N}`, satisfies the right product bound for **every** `v` (`Cx.hT_rpb`);
  * `Cx.Hv c v P u = Σ_m hT c v P m u = e^{vu⁺} Σ_{m≥1} c(m) e^{−πm²e^{u⁺}/N}`, locally uniformly continuous and
    decaying to the right, so `I_c(v) = ∫_0^∞ Hv` is defined for every `v` (`Cx.Iv`).
  Nothing about zeros.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLMellin1
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

macro "qrz" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; (try unfold invSucc); (try simp only [add_num, add_den, neg_num,
    neg_den, mul_num, mul_den, mq, ofInt, Int.natCast_mul, Int.natCast_add, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]); (try push_cast); (try iring)))

namespace Cx

/-! ## The real estimate -/

theorem shexp_alg (σ ℓ s L x : R) (hx : R.Eqv x (s + -ℓ + L)) (k : R) :
    R.Eqv ((σ + -k) * x + -(σ * (L + -ℓ))) ((σ + -k) * s + (k * ℓ + -(k * L))) := by
  refine R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) hx) (R.eqv_refl _)) ?_
  exact RE.eqv [σ, ℓ, s, L, k]
    (e1 := .add (.mul (.add (.var 0) (.neg (.var 4))) (.add (.add (.var 2) (.neg (.var 1))) (.var 3)))
      (.neg (.mul (.var 0) (.add (.var 3) (.neg (.var 1))))))
    (e2 := .add (.mul (.add (.var 0) (.neg (.var 4))) (.var 2))
      (.add (.mul (.var 4) (.var 1)) (.neg (.mul (.var 4) (.var 3))))) fun v => by qring

theorem shexp_alg0 (σ ℓ s L x : R) (hx : R.Eqv x (s + -ℓ + L)) (ex : R) :
    R.Eqv (σ * ℓ + (σ * (s + -ℓ) + -ex)) ((σ * x + -ex) + -(σ * (L + -ℓ))) := by
  refine R.eqv_symm (R.eqv_trans (R.add_respects (R.add_respects (R.mul_respects (R.eqv_refl _) hx)
    (R.eqv_refl _)) (R.eqv_refl _)) ?_)
  exact RE.eqv [σ, ℓ, s, L, ex]
    (e1 := .add (.add (.mul (.var 0) (.add (.add (.var 2) (.neg (.var 1))) (.var 3))) (.neg (.var 4)))
      (.neg (.mul (.var 0) (.add (.var 3) (.neg (.var 1))))))
    (e2 := .add (.mul (.var 0) (.var 1)) (.add (.mul (.var 0) (.add (.var 2) (.neg (.var 1))))
      (.neg (.var 4)))) fun v => by qring

/-- The exponent estimate: `(σ−k)s + kℓ − kL ≤ kP − 2 log(n+1) − 2 log(m+1)` for `k = S + 2`. -/
theorem shexp_lin {S n m P : Nat} {σ ℓ s L : R} (hσ : R.Le σ (R.ofQ (mq S)))
    (hs : R.Le (R.ofQ (mq n)) s) (hℓ1 : R.Le ℓ (R.ofQ (mq P)))
    (hL : R.Le (R.lnat m + R.lnat m) L) :
    R.Le ((σ + -R.ofQ (mq (S + 2))) * s + (R.ofQ (mq (S + 2)) * ℓ + -(R.ofQ (mq (S + 2)) * L)))
      (R.ofQ (mq ((S + 2) * P)) + (-(R.ofQ (mq 2) * R.lnat n) + -(R.ofQ (mq 2) * R.lnat m))) := by
  have hs0 : R.Le (R.ofQ 0) s := R.le_trans (R.ofQ_le (ofInt_nonneg _)) hs
  have hk : R.Le (σ + -R.ofQ (mq (S + 2))) (-R.ofQ (mq 2)) :=
    R.le_trans (R.add_le_add hσ (R.le_refl _)) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (mq S)) (.neg (.const (mq (S + 2))))) (e2 := .neg (.const (mq 2)))
      fun v => by qrz))
  have hL0 : R.Le (R.ofQ 0) (R.lnat m + R.lnat m) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0))
      fun v => by qrz)) (R.add_le_add (R.lnat_nonneg m) (R.lnat_nonneg m))
  -- `(σ − k) s ≤ −2 s ≤ −2 log(n+1)`
  have h1 : R.Le ((σ + -R.ofQ (mq (S + 2))) * s) (-(R.ofQ (mq 2) * R.lnat n)) :=
    R.le_trans (R.mul_le_mul_nonneg hk hs0) (R.le_trans (R.le_of_eqv (RE.eqv [s]
      (e1 := .mul (.neg (.const (mq 2))) (.var 0)) (e2 := .neg (.mul (.const (mq 2)) (.var 0)))
      fun v => by qring)) (R.neg_le_neg (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
        (R.le_trans (R.lnat_le_nat n) hs))))
  -- `kℓ ≤ kP`
  have h2 : R.Le (R.ofQ (mq (S + 2)) * ℓ) (R.ofQ (mq ((S + 2) * P))) :=
    R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hℓ1) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq (S + 2))) (.const (mq P))) (e2 := .const (mq ((S + 2) * P)))
      fun v => by qrz))
  -- `−kL ≤ −2 log(m+1)`
  have h3 : R.Le (-(R.ofQ (mq (S + 2)) * L)) (-(R.ofQ (mq 2) * R.lnat m)) := by
    refine R.neg_le_neg (R.le_trans (R.le_of_eqv (RE.eqv [R.lnat m]
      (e1 := .mul (.const (mq 2)) (.var 0)) (e2 := .add (.var 0) (.var 0)) fun v => by qrz))
      (R.le_trans hL ?_))
    have hL' : R.Le (R.ofQ 0) L := R.le_trans hL0 hL
    refine R.le_trans (R.le_of_eqv (RE.eqv [L] (e1 := .var 0)
      (e2 := .add (.var 0) (.mul (.const (mq (S + 1))) (.const 0))) fun v => by qrz))
      (R.le_trans (R.add_le_add (R.le_refl _) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hL'))
        (R.le_of_eqv (RE.eqv [L] (e1 := .add (.var 0) (.mul (.const (mq (S + 1))) (.var 0)))
          (e2 := .mul (.const (mq (S + 2))) (.var 0)) fun v => by qrz)))
  exact R.le_trans (R.add_le_add h1 (R.add_le_add h2 h3)) (R.le_of_eqv (RE.eqv
    [R.ofQ (mq 2) * R.lnat n, R.ofQ (mq ((S + 2) * P)), R.ofQ (mq 2) * R.lnat m]
    (e1 := .add (.neg (.var 0)) (.add (.var 1) (.neg (.var 2))))
    (e2 := .add (.var 1) (.add (.neg (.var 0)) (.neg (.var 2)))) fun v => by qring))

/-- **The estimate at scale `e^{L−ℓ}`**: for `σ ≤ S`, `s ≥ n`, `0 ≤ ℓ ≤ P`, `L ≥ 2 log(m+1)`,
  `e^{σℓ} e^{σ(s−ℓ) − e^L e^{s−ℓ}} ≤ (S+2)! e^{(S+2)P} (n+1)^{−2} (m+1)^{−2}`. -/
theorem shexp_bound {S n m P : Nat} {σ ℓ s L : R} (hσ : R.Le σ (R.ofQ (mq S)))
    (hs : R.Le (R.ofQ (mq n)) s) (hℓ1 : R.Le ℓ (R.ofQ (mq P)))
    (hL : R.Le (R.lnat m + R.lnat m) L) :
    R.Le (R.exp (σ * ℓ) * R.exp (σ * (s + -ℓ) + -(R.exp L * R.exp (s + -ℓ))))
      (R.ofQ (mq (fact (S + 2))) * (R.ofQ (mq (eB ((S + 2) * P))) *
        (R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) m))) := by
  have hx : R.Eqv (R.exp L * R.exp (s + -ℓ)) (R.exp (s + -ℓ + L)) :=
    R.eqv_trans (R.mul_comm _ _) (R.eqv_symm (R.exp_add _ _))
  generalize hX : s + -ℓ + L = x at hx
  have hxe : R.Eqv x (s + -ℓ + L) := by rw [hX]; exact R.eqv_refl _
  have hr0 := R.rpow_nonneg (R.ofQ 1 + R.ofQ (invSucc 0)) n
  have e1 : R.Eqv (R.exp (σ * ℓ) * R.exp (σ * (s + -ℓ) + -(R.exp L * R.exp (s + -ℓ))))
      (R.exp (σ * x + -R.exp x) * R.exp (-(σ * (L + -ℓ)))) :=
    R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects (R.eqv_trans
      (R.add_respects (R.eqv_refl _) (R.add_respects (R.eqv_refl _) (R.neg_respects hx)))
      (shexp_alg0 σ ℓ s L x hxe _))) (R.exp_add _ _))
  have e2 : R.Eqv ((R.ofQ (mq (fact (S + 2))) * R.exp ((σ + -R.ofQ (mq (S + 2))) * x)) *
      R.exp (-(σ * (L + -ℓ))))
      (R.ofQ (mq (fact (S + 2))) * R.exp ((σ + -R.ofQ (mq (S + 2))) * s +
        (R.ofQ (mq (S + 2)) * ℓ + -(R.ofQ (mq (S + 2)) * L)))) :=
    R.eqv_trans (R.mul_assoc _ _ _) (R.mul_respects (R.eqv_refl _) (R.eqv_trans
      (R.eqv_symm (R.exp_add _ _)) (R.exp_respects (shexp_alg σ ℓ s L x hxe _))))
  refine R.le_trans (R.le_of_eqv e1) (R.le_trans (R.mul_le_mul_nonneg (gexp_bound σ x (S + 2))
    (R.exp_nonneg _)) (R.le_trans (R.le_of_eqv e2) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
      (R.le_trans (R.exp_mono (shexp_lin hσ hs hℓ1 hL)) ?_))))
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.eqv_refl _)
    (R.exp_add _ _)))) ?_
  refine R.le_trans (R.mul_le_mul_nonneg (rexp_le_eB' (R.le_refl _))
    (R.mul_nonneg (R.exp_nonneg _) (R.exp_nonneg _))) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) ?_)
  exact R.le_trans (R.mul_le_mul_nonneg (R.le_of_eqv (two_rpow n)) (R.exp_nonneg _))
    (R.mul_le_mul_left' hr0 (R.le_of_eqv (two_rpow m)))

/-! ## The half-line terms -/

/-- `hT c v P m u = e^{vℓ} c(m+1) e^{v(u⁺−ℓ) − π(m+1)²e^{u⁺−ℓ}}` with `ℓ = log(P+1)`. -/
abbrev hT (c : Nat → Int) (v : Cx) (P m : Nat) (u : R) : Cx :=
  exp (v * ofR (R.lnat P)) * thTw c v m (R.rpos u + -R.lnat P)

abbrev hK (S P : Nat) : Nat := 4 * (fact (S + 2) * eB ((S + 2) * P))

theorem Lm_ge (m : Nat) : R.Le (R.lnat m + R.lnat m) (R.Lm m) :=
  R.le_trans (R.le_of_eqv (RE.eqv [R.lnat m + R.lnat m] (e1 := .var 0) (e2 := .add (.const 0) (.var 0))
    fun v => by qringc)) (R.add_le_add R.lpi_nonneg (R.le_refl _))

/-- **The right product bound for every `v`** with `‖v‖ ≤ S`. -/
theorem hT_rpb {c : Nat → Int} (hc : ∀ i, -1 ≤ c i ∧ c i ≤ 1) {S : Nat} {v : Cx}
    (hS : R.Le (norm v) (R.ofQ (mq S))) (P : Nat) : RPB (hT c v P) (hK S P) 0 := by
  intro m n u hu
  show R.Le (norm (exp (v * ofR (R.lnat P)) * (ofZ (c (m + 1)) * thT v m (R.rpos u + -R.lnat P)))) _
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
  have n1 : R.Le (norm (exp (v * ofR (R.lnat P)))) (R.ofQ (mq 2) * R.exp (v.re * R.lnat P)) :=
    R.le_trans (norm_exp_le2 _) (R.mul_le_mul_left' h2 (R.le_of_eqv (R.exp_respects hre1)))
  have n2 : R.Le (norm (ofZ (c (m + 1)) * thT v m (s + -R.lnat P)))
      (R.ofQ (mq 1) * (R.ofQ (mq 2) * R.exp (v.re * (s + -R.lnat P) +
        -(R.exp (R.Lm m) * R.exp (s + -R.lnat P))))) :=
    R.le_trans (norm_mul_le_of (ofZ_le1 (hc (m + 1)).1 (hc (m + 1)).2)) (R.mul_le_mul_left'
      (R.ofQ_le (ofInt_nonneg _)) (R.le_trans (norm_exp_le2 _) (R.mul_le_mul_left' h2
        (R.le_of_eqv (R.exp_respects hre2)))))
  have b := shexp_bound (re_le_S hS) hu (R.lnat_le_nat P) (Lm_ge m)
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 n1 n2 (R.mul_nonneg h2 (R.exp_nonneg _))
    (norm_nonneg _)) ?_)
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.exp (v.re * R.lnat P), R.exp (v.re * (s + -R.lnat P) +
      -(R.exp (R.Lm m) * R.exp (s + -R.lnat P)))]
    (e1 := .mul (.mul (.const (mq 2)) (.var 0)) (.mul (.const (mq 1)) (.mul (.const (mq 2)) (.var 1))))
    (e2 := .mul (.const (mq 4)) (.mul (.var 0) (.var 1))) fun v => by qrz))
    (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) b) (R.le_of_eqv ?_))
  exact RE.eqv [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n, R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) m]
    (e1 := .mul (.const (mq 4)) (.mul (.const (mq (fact (S + 2)))) (.mul (.const (mq (eB ((S + 2) * P))))
      (.mul (.var 0) (.var 1)))))
    (e2 := .mul (.mul (.const (mq (hK S P))) (.var 1)) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b; unfold hK
      generalize fact (S + 2) = F; generalize eB ((S + 2) * P) = E
      unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring

/-- The modulus of continuity of `hT`. -/
abbrev hTω (c : Nat → Int) (v : Cx) (P m : Nat) : Nat → Nat → Nat := fun A k =>
  thTω v m (A + 2 ^ P) (cxM (ofZ (c (m + 1))) * (cxM (exp (v * ofR (R.lnat P))) * (k + 1) + 1))

theorem hT_locuc (c : Nat → Int) (v : Cx) (P m : Nat) : LocUC (hT c v P m) (hTω c v P m) := by
  have h1 : LocUC (fun u => thTw c v m (u + -R.lnat P))
      (fun A k => thTω v m (A + 2 ^ P) (cxM (ofZ (c (m + 1))) * (k + 1))) :=
    locuc_shift (thTw_locuc c v m) (lnat_abs_neg P)
  have h2 : LocUC (fun u => thTw c v m (R.rpos u + -R.lnat P))
      (fun A k => thTω v m (A + 2 ^ P) (cxM (ofZ (c (m + 1))) * (k + 1))) :=
    locuc_rpos (f := fun u => thTw c v m (u + -R.lnat P)) h1
  exact locuc_cmul (g := fun u => thTw c v m (R.rpos u + -R.lnat P))
    (ω := fun A k => thTω v m (A + 2 ^ P) (cxM (ofZ (c (m + 1))) * (k + 1))) (exp (v * ofR (R.lnat P))) h2

/-- **`H_v(u) = e^{vu⁺} Σ_{m≥1} c(m) e^{−πm²e^{u⁺}/N}`**. -/
def Hv (c : Nat → Int) (hc : ∀ i, -1 ≤ c i ∧ c i ≤ 1) (v : Cx) {S : Nat} (hS : R.Le (norm v) (R.ofQ (mq S)))
    (P : Nat) (u : R) : Cx :=
  tsumR (hT c v P) (hT_rpb hc hS P) u

theorem Hv_locuc (c : Nat → Int) (hc : ∀ i, -1 ≤ c i ∧ c i ≤ 1) (v : Cx) {S : Nat}
    (hS : R.Le (norm v) (R.ofQ (mq S))) (P : Nat) :
    LocUC (Hv c hc v hS P) (fun A k => ωS (hTω c v P) (dμ (hK S P) 0 (3 * k + 2)) A (3 * k + 2)) :=
  locuc_tsumR (fun m => hT_locuc c v P m) (hT_rpb hc hS P)

theorem Hv_rdecay (c : Nat → Int) (hc : ∀ i, -1 ≤ c i ∧ c i ≤ 1) (v : Cx) {S : Nat}
    (hS : R.Le (norm v) (R.ofQ (mq S))) (P : Nat) : RDecay (Hv c hc v hS P) (hK S P * (0 + 2)) :=
  rdecay_tsumR (hT_rpb hc hS P)

/-- **`I_c(v) = ∫_0^∞ e^{vu} Σ_{m≥1} c(m) e^{−πm²e^u/N} du`**, defined for every `v`. -/
def Iv (c : Nat → Int) (hc : ∀ i, -1 ≤ c i ∧ c i ≤ 1) (v : Cx) {S : Nat} (hS : R.Le (norm v) (R.ofQ (mq S)))
    (P : Nat) : Cx :=
  HInt (Hv c hc v hS P) (Hv_locuc c hc v hS P) (Hv_rdecay c hc v hS P)

/-- `I_c(v)` does not depend on the bound `S`, and respects `v ≈ v'`. -/
theorem Iv_congr (c : Nat → Int) (hc : ∀ i, -1 ≤ c i ∧ c i ≤ 1) {v v' : Cx} (e : Eqv v v') {S S' : Nat}
    (hS : R.Le (norm v) (R.ofQ (mq S))) (hS' : R.Le (norm v') (R.ofQ (mq S'))) (P : Nat) :
    Eqv (Iv c hc v hS P) (Iv c hc v' hS' P) :=
  HInt_congr _ _ _ _ fun _ => dLim_congr _ _ fun m =>
    mul_respects (exp_respects (mul_respects e (eqv_refl _)))
      (mul_respects (eqv_refl _) (thT_respects_w e m _))

end Cx

end TDLean.Constructive
