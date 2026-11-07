/-
  TDLean.PureReal.CHoloBase308 -- **H147: products of uniformly continuous paths and the Lipschitz bound from a
  derivative, with no axioms at all** (the parts of `TDLean.Constructive.CxBacklund` and `CxZetaArg` the height-308
  chain uses).

  * `A = (A − B) + B` (`C.bk3`) and `−|w| ≤ w` (`C.neg_abs_le`).
  * **A product of uniformly continuous bounded paths is uniformly continuous** (`C.uci_mul`), with the modulus
    `k ↦ ω₁(B₂(2k + 2)) + ω₂(B₁(2k + 2))` as data.
  * **A derivative bounded by `B` gives `‖F a − F b‖ ≤ (B + 1)‖a − b‖`** on a domain `D`, for `‖a − b‖` below the
    first window of the modulus (`C.deriv_lip_dep`).

  Guards: `TDLean/Audit/PureRealWave187.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CHoloCalc
import TDLean.PureReal.CCircle
import TDLean.PureReal.CCauchyPrep
import TDLean.PureReal.CGammaRec
import TDLean.PureReal.CPoly

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

theorem bk3 (A B : C) : Eqv A ((A + -B) + B) :=
  ⟨RE.eqvQ [A.re, A.im, B.re, B.im] (e1 := .var 0)
    (e2 := .add (.add (.var 0) (.neg (.var 2))) (.var 2)) (by decide +kernel),
  RE.eqvQ [A.re, A.im, B.re, B.im] (e1 := .var 1)
    (e2 := .add (.add (.var 1) (.neg (.var 3))) (.var 3)) (by decide +kernel)⟩

theorem neg_abs_le (w : R) : R.Le (-R.abs w) w :=
  R.le_trans (R.neg_le_neg (R.neg_le_abs w)) (R.le_of_eqv (RE.eqvQ [w] (e1 := .neg (.neg (.var 0)))
    (e2 := .var 0) (by decide +kernel)))

theorem qinv_qn_le (B p m : Nat) (h : B * (m + 1) ≤ p + 1) : Q.Le (invSucc p * qn B) (invSucc m) :=
  Q.le_trans (Q.le_of_eqv (Q.mul_comm _ _)) (Q.ofNat_mul_invSucc_le h)

theorem qn_qinv_le (B p m : Nat) (h : B * (m + 1) ≤ p + 1) : Q.Le (qn B * invSucc p) (invSucc m) :=
  Q.ofNat_mul_invSucc_le h

/-- **A product of uniformly continuous bounded paths is uniformly continuous.** -/
theorem uci_mul {f g : R → C} {M : Nat} {ω1 ω2 : Nat → Nat} {B1 B2 : Nat}
    (h1 : UCI f M ω1) (h2 : UCI g M ω2) (hB1 : ∀ t, R.Le (n1 (f t)) (R.ofQ (qn B1)))
    (hB2 : ∀ t, R.Le (n1 (g t)) (R.ofQ (qn B2))) :
    UCI (fun t => f t * g t) M (fun k => ω1 (B2 * (2 * k + 1 + 1)) + ω2 (B1 * (2 * k + 1 + 1))) := by
  intro k s t hs ht hst
  have e1 := h1 (B2 * (2 * k + 1 + 1)) s t hs ht
    (R.le_trans hst (R.ofQ_le (Q.invSucc_anti (Nat.le_add_right _ _))))
  have e2 := h2 (B1 * (2 * k + 1 + 1)) s t hs ht
    (R.le_trans hst (R.ofQ_le (Q.invSucc_anti (Nat.le_add_left _ _))))
  have T1 : R.Le (n1 ((f s + -f t) * g s)) (R.ofQ (invSucc (2 * k + 1))) :=
    R.le_trans (n1_mul_le_ofQ e1) (R.le_trans (R.mul_le_mul_ofQ (Q.invSucc_nonneg _) (hB2 s))
      (R.le_of_eqv_of_le (R.ofQ_mulE _ _) (R.ofQ_le (qinv_qn_le B2 _ _ (Nat.le_succ _)))))
  have T2 : R.Le (n1 (f t * (g s + -g t))) (R.ofQ (invSucc (2 * k + 1))) :=
    R.le_trans (n1_mul_le_ofQ (hB1 t)) (R.le_trans (R.mul_le_mul_ofQ (Q.ofNat_nonneg _) e2)
      (R.le_of_eqv_of_le (R.ofQ_mulE _ _) (R.ofQ_le (qn_qinv_le B1 _ _ (Nat.le_succ _)))))
  exact R.le_of_eqv_of_le (n1_respects (uci_alg _ _ _ _)) (R.le_trans (n1_add_le _ _)
    (R.le_trans (R.add_le_add T1 T2) (R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le (Q.le_of_eqv
      (Q.invSucc_double k))))))

theorem qlip_alg (B : Nat) (x : Q) : Q.Eqv (invSucc 0 * x + qn B * x) (qn (B + 1) * x) := by pring

/-- **A bounded derivative gives a Lipschitz bound** `‖F a − F b‖ ≤ (B + 1)‖a − b‖`. -/
theorem deriv_lip_dep {D : C → Prop} (hDe : ∀ {a b : C}, Eqv a b → D a → D b) {F : C → C}
    {G : (z : C) → D z → C} {ω : Nat → Nat} {B : Nat} (hF : HasDerivOnD D (fun z _ => F z) G ω)
    (hB : ∀ z hz, R.Le (n1 (G z hz)) (R.ofQ (qn B)))
    (hFe : ∀ {a b : C}, Eqv a b → Eqv (F a) (F b)) {a b : C} (ha : D a) (hb : D b)
    (hab : R.Le (n1 (a + -b)) (R.ofQ (invSucc (ω 0)))) :
    R.Le (n1 (F a + -F b)) (R.ofQ (qn (B + 1)) * n1 (a + -b)) := by
  have hsh := shift_eqv a b
  have rem := hF 0 b (a + -b) hb (hDe hsh ha) hab
  refine R.le_of_eqv_of_le (n1_respects (eqv_trans (add_respects (hFe hsh) (eqv_refl _))
    (diff_alg' _ _ (G b hb) (a + -b)))) (R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add
      rem (n1_mul_le_ofQ (hB b hb))) (R.le_of_eqv ?_)))
  exact RE.eqv [n1 (a + -b)] (e1 := .add (.mul (.const (invSucc 0)) (.var 0))
    (.mul (.const (qn B)) (.var 0))) (e2 := .mul (.const (qn (B + 1))) (.var 0)) fun v => qlip_alg B (v 0)

end C

end TDLean.PureReal
