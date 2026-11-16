/-
  TDLean.PureReal.CEEmod308 -- **H257: the `eE` family with explicit moduli, with no axioms at all** (the
  parts of `TDLean.Constructive.CxIBP`, `TDLean.Constructive.CxEEmod`, `TDLean.Constructive.CxGaussReal` and
  `TDLean.Constructive.CxEFJoin1` the height-308 Riemann–Siegel chain uses).

  `eE c a x = exp(c x + a eˣ)` along the reals, its derivative with the chain-rule modulus written out as data
  (`C.eE_hasDerivRM'`, modulus `ωEE`), its uniform continuity (`C.eE_uci'`, modulus `ωEU`), the difference of two
  uniformly continuous integrands (`C.uci_sub`), and `∫ −conj g = −conj ∫ g` (`C.intI_negc`).

  The modulus of `exp` is the pure one (`cexp_hasDeriv`: `ωe (cxB M (k+1))`), so `ωexp` differs from the
  Constructive one; every other modulus is the same expression in it.

  Guards: `TDLean/Audit/PureRealWave304.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CThetaArc308
import TDLean.PureReal.CRSRot308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-! ## The exponent and `eE` (`CxIBP`) -/

/-- The exponent `c w + a eʷ`. -/
abbrev eKf (c a w : C) : C := c * w + a * cexp w

/-- Its derivative `c·1 + a eʷ`. -/
abbrev eKdv (c a w : C) : C := c * ofR (R.ofQ 1) + a * cexp w

/-- `E(x) = exp(c x + a eˣ)` along the reals. -/
abbrev eE (c a : C) (x : R) : C := cexp (eKf c a (ofR x))

theorem eKf_resp (c a : C) {w w' : C} (e : Eqv w w') : Eqv (eKf c a w) (eKf c a w') :=
  add_respects (mul_respects (eqv_refl c) e) (mul_respects (eqv_refl a) (cexp_respects e))

theorem eE_resp (c a : C) (x y : R) (e : R.Eqv x y) : Eqv (eE c a x) (eE c a y) :=
  cexp_respects (eKf_resp c a (ofR_respects' e))

/-- Ball bound for the exponent. -/
abbrev eMF (c a : C) (M : Nat) : Nat := cxM c * M + cxM a * cxB M + 1

/-- Common bound for `exp` on the image and for `K′`. -/
abbrev eBd (c a : C) (M : Nat) : Nat := cxB (eMF c a M) + (cxM c + cxM a * cxB M)

theorem mq_add_mul (p q r s : Nat) :
    R.Eqv (R.ofQ (qn p) * R.ofQ (qn q) + R.ofQ (qn r) * R.ofQ (qn s)) (R.ofQ (qn (p * q + r * s))) :=
  RE.eqv [] (e1 := .add (.mul (.const (qn p)) (.const (qn q))) (.mul (.const (qn r)) (.const (qn s))))
    (e2 := .const (qn (p * q + r * s))) fun _ =>
      show Q.Eqv (qn p * qn q + qn r * qn s) (qn (p * q + r * s)) by pring

theorem eKf_bd (c a : C) {M : Nat} {w : C} (hw : R.Le (n1 w) (R.ofQ (qn M))) :
    R.Le (n1 (eKf c a w)) (R.ofQ (qn (eMF c a M))) :=
  R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add
    (R.le_trans (n1_mul_le_ofQ (n1_le_cxM c)) (R.mul_le_mul_ofQ (Q.ofNat_nonneg _) hw))
    (R.le_trans (n1_mul_le_ofQ (n1_le_cxM a)) (R.mul_le_mul_ofQ (Q.ofNat_nonneg _) (n1_cexp_le hw))))
    (R.le_trans (R.le_of_eqv (mq_add_mul _ _ _ _)) (R.le_mq (R.le_refl _) (Nat.le_succ _))))

theorem eKd_bd (c a : C) {M : Nat} {w : C} (hw : R.Le (n1 w) (R.ofQ (qn M))) :
    R.Le (n1 (eKdv c a w)) (R.ofQ (qn (eBd c a M))) := by
  refine R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add
    (R.le_trans (n1_mul_le_ofQ (n1_le_cxM c)) (R.mul_le_mul_ofQ (Q.ofNat_nonneg _) (R.le_of_eqv n1_ofR_one)))
    (R.le_trans (n1_mul_le_ofQ (n1_le_cxM a)) (R.mul_le_mul_ofQ (Q.ofNat_nonneg _) (n1_cexp_le hw)))) ?_)
  refine R.le_trans (R.le_of_eqv ?_) (R.le_mq (R.le_refl _) (Nat.le_add_left (cxM c + cxM a * cxB M) (cxB (eMF c a M))))
  exact RE.eqv [] (e1 := .add (.mul (.const (qn (cxM c))) (.const 1)) (.mul (.const (qn (cxM a))) (.const (qn (cxB M)))))
    (e2 := .const (qn (cxM c + cxM a * cxB M))) fun _ =>
      show Q.Eqv (qn (cxM c) * 1 + qn (cxM a) * qn (cxB M)) (qn (cxM c + cxM a * cxB M)) by
        generalize cxM c = A; generalize cxM a = B; generalize cxB M = D; pring

theorem nofR_le {x : R} {M : Nat} (hx : R.Le (R.abs x) (R.ofQ (qn M))) : R.Le (n1 (ofR x)) (R.ofQ (qn M)) :=
  R.le_of_eqv_of_le (n1_ofR x) hx

/-- A complex derivative restricted to a real line `L` (`CxDeriv.HasDerivOn.line`). -/
theorem ee_line {F G : C → C} {M : Nat} {ω : Nat → Nat} (hD : HasDerivOn F G M ω)
    (hF : ∀ {z w : C}, Eqv z w → Eqv (F z) (F w)) {L : R → C}
    (hL : ∀ x h, Eqv (L (x + h)) (L x + L h)) (hn : ∀ x, R.Eqv (n1 (L x)) (R.abs x))
    (k : Nat) (x h : R) (hx : R.Le (R.abs x) (R.ofQ (qn M))) (hh : R.Le (R.abs h) (R.ofQ (qn M)))
    (hs : R.Le (R.abs h) (R.ofQ (invSucc (ω k)))) :
    R.Le (n1 (F (L (x + h)) + -F (L x) + -(G (L x) * L h))) (R.ofQ (invSucc k) * R.abs h) :=
  R.le_of_eqv_of_le (n1_respects (add_respects (add_respects (hF (hL x h)) (eqv_refl _))
    (eqv_refl _))) (R.le_of_le_of_eqv (hD k (L x) (L h) (R.le_of_eqv_of_le (hn x) hx)
      (R.le_of_eqv_of_le (hn h) hh) (R.le_of_eqv_of_le (hn h) hs))
      (R.mul_respects (R.eqv_refl _) (hn h)))

/-! ## Explicit moduli (`CxEEmod`) -/

/-- The modulus of `exp′ = exp` on `‖z‖ ≤ M` (the pure `cexp_hasDeriv`). -/
abbrev ωexp (M : Nat) : Nat → Nat := fun k => ωe (cxB M * (k + 1))

/-- The modulus of `K(w) = cw + aeʷ`. -/
abbrev ωKf (c a : C) (M : Nat) : Nat → Nat :=
  fun k => (fun _ => 0) (cxM c * (2 * k + 1 + 1)) + ωexp M (cxM a * (2 * k + 1 + 1))

theorem eKf_hd (c a : C) (M : Nat) : HasDerivOn (eKf c a) (eKdv c a) M (ωKf c a M) := by
  have h := HasDerivOn.add (HasDerivOn.const_mul c (n1_le_cxM c) (HasDerivOn.id M (fun _ => 0)))
    (HasDerivOn.const_mul a (n1_le_cxM a) (cexp_hasDeriv M))
  exact h

/-- The modulus of `E = exp ∘ K` along the reals. -/
abbrev ωEE (c a : C) (M : Nat) : Nat → Nat :=
  fun k => ωKf c a M (eBd c a M * (2 * k + 1 + 1)) + (eBd c a M + 1) * (ωexp (eMF c a M) ((eBd c a M + 1) * (2 * k + 1 + 1)) + 1)

theorem eE_hasDerivRM' (c a : C) (M : Nat) :
    HasDerivRM (eE c a) (fun x => eE c a x * eKdv c a (ofR x)) M (ωEE c a M) := by
  have hC := HasDerivOn.comp (F := cexp) (G := cexp) (K := eKf c a) (GK := eKdv c a) (B := eBd c a M)
    (cexp_hasDeriv (eMF c a M)) (eKf_hd c a M) (fun h => cexp_respects h) (fun z hz => eKf_bd c a hz)
    (fun y hy => R.le_mq (n1_cexp_le hy) (Nat.le_add_right _ _)) (fun z hz => eKd_bd c a hz) (Nat.le_add_left 1 _)
  exact fun k x h hx hh hs => ee_line hC (fun e => cexp_respects (eKf_resp c a e)) ofR_add n1_ofR k x h hx hh hs

/-- The modulus of `eE c a` on `[−M, M]`. -/
abbrev ωEU (c a : C) (M : Nat) : Nat → Nat := fun k => ωEE c a M 0 + (cxB (eMF c a M) * eBd c a M + 1) * (k + 1)

theorem eE_uci' (c a : C) {M : Nat} (hM : 1 ≤ M) : UCI (eE c a) M (ωEU c a M) :=
  uci_of_derivRM hM (eE_hasDerivRM' c a M) (Bg := cxB (eMF c a M) * eBd c a M) (fun x hx =>
    R.le_trans (n1_mul_le_ofQ (n1_cexp_le (eKf_bd c a (nofR_le hx))))
      (R.le_trans (R.mul_le_mul_ofQ (Q.ofNat_nonneg _) (eKd_bd c a (nofR_le hx)))
        (R.le_of_eqv (qn_mul_eqv _ _))))
    (eE_resp c a)

/-! ## Differences and conjugates of integrands (`CxGaussReal`, `CxEFJoin1`) -/

theorem uci_sub {g1 g2 : R → C} {M : Nat} {ω1 ω2 : Nat → Nat} (h1 : UCI g1 M ω1) (h2 : UCI g2 M ω2) :
    UCI (fun x => g1 x + -g2 x) M (fun k => ω1 (2 * k + 1) + ω2 (2 * k + 1)) :=
  uci_add h1 (uci_neg h2)

theorem ee_conj_sub (a b : C) : Eqv (conj a + -conj b) (conj (a + -b)) :=
  ⟨R.eqv_refl _, RE.eqvQ [a.im, b.im] (e1 := .add (.neg (.var 0)) (.neg (.neg (.var 1))))
    (e2 := .neg (.add (.var 0) (.neg (.var 1)))) (by decide +kernel)⟩

theorem uci_conj {g : R → C} {M : Nat} {ω : Nat → Nat} (hg : UCI g M ω) : UCI (fun t => conj (g t)) M ω :=
  fun k x y hx hy hxy => R.le_of_eqv_of_le (R.eqv_symm (R.eqv_trans (n1_respects (ee_conj_sub _ _)) (n1_conj _)))
    (hg k x y hx hy hxy)

theorem intI_negc {g : R → C} {M : Nat} {ω ω' : Nat → Nat} (hg : UCI g M ω) (h : UCI (fun t => -conj (g t)) M ω')
    {a b : Q} (ha : Q.Le (Q.abs a) (qn M)) (hb : Q.Le (Q.abs b) (qn M)) :
    Eqv (intI (fun t => -conj (g t)) h ha hb) (-conj (intI g hg ha hb)) :=
  eqv_trans (intI_neg (uci_conj hg) h ha hb) (neg_respects (intI_conj hg (uci_conj hg) ha hb))

end C

end TDLean.PureReal
