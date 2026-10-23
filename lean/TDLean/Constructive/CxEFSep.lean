/-
  TDLean.Constructive.CxEFSep -- **EF5b: model roots stay away from a boundary where `|G|` is bounded below**.

  If `‖G(x)‖ ≥ g` on `∂r`, `G` is Lipschitz at small scales near `∂r` (derivative bounded by `B`) and the model
  satisfies `‖G − κp‖ ≤ ε` there, then every root `z` of `p` has `‖x − z‖ ≥ ρ` for all `x ∈ ∂r`, as soon as
  `(B+1)ρ + ε < g` and `ρ ≤ 1/(ω₀+1)` (`Cx.root_far`). Constructively: `ρ ≤ ‖x − z‖` is a negative statement, so
  we may assume `‖x − z‖ ≤ ρ`; then `z` lies in the domain, `‖G(x)‖ ≤ ‖G(x) − G(z)‖ + ‖G(z) − κp(z)‖ ≤ (B+1)ρ + ε`,
  a contradiction.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEFRootBd

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem gz_alg (Gx Gz P : Cx) : Eqv Gx (Gx + -Gz + (Gz + -P) + P) :=
  ⟨RE.eqv [Gx.re, Gz.re, P.re] (e1 := .var 0)
    (e2 := .add (.add (.add (.var 0) (.neg (.var 1))) (.add (.var 1) (.neg (.var 2)))) (.var 2)) fun v => by qrpr,
   RE.eqv [Gx.im, Gz.im, P.im] (e1 := .var 0)
    (e2 := .add (.add (.add (.var 0) (.neg (.var 1))) (.add (.var 1) (.neg (.var 2)))) (.var 2)) fun v => by qrpr⟩

/-- **A model root is `ρ`-far from every boundary point.** -/
theorem root_far {D : Cx → Prop} (hDe : ∀ {a b : Cx}, Eqv a b → D a → D b) {G G' : Cx → Cx} {ω : Nat → Nat}
    {B : Nat} (hG : HasDerivOnD D (fun z _ => G z) (fun z _ => G' z) ω)
    (hB : ∀ z, D z → R.Le (norm (G' z)) (R.ofQ (mq B))) (hGe : ∀ {a b : Cx}, Eqv a b → Eqv (G a) (G b))
    {κ : Cx} {p : List Cx} {ε ρ g : Q} (hmod : ∀ w, D w → R.Le (norm (G w + -(κ * peval p w))) (R.ofQ ε))
    {r : Rct} (hnb : OnBd r (fun x => D x ∧ ∀ w, R.Le (norm (w + -x)) (R.ofQ ρ) → D w))
    (hlow : OnBd r (fun x => R.Le (R.ofQ g) (norm (G x))))
    (hρω : Q.Le ρ (invSucc (ω 0))) (hc : Q.Lt (mq (B + 1) * ρ + ε) g)
    {z : Cx} (hz : Eqv (peval p z) (ofR (R.ofQ 0))) :
    OnBd r (fun x => R.Le (R.ofQ ρ) (norm (x + -z))) := by
  have key : ∀ x, (D x ∧ ∀ w, R.Le (norm (w + -x)) (R.ofQ ρ) → D w) → R.Le (R.ofQ g) (norm (G x)) →
      R.Le (R.ofQ ρ) (norm (x + -z)) := by
    intro x hx hgx
    refine R.le_of_le_imp fun hxz => ?_
    have hzD : D z := hx.2 z (R.le_of_eqv_of_le (norm_sub_comm _ _) hxz)
    have hl := deriv_lip hDe hG hB hGe hx.1 hzD (R.le_trans hxz (R.ofQ_le hρω))
    have hκ : R.Le (norm (κ * peval p z)) (R.ofQ 0) :=
      R.le_of_eqv (R.eqv_trans (norm_respects (eqv_trans (mul_respects (eqv_refl κ) hz) (mulz_alg κ)))
        (norm_zero_eqv (eqv_refl _)))
    have hup : R.Le (norm (G x)) (R.ofQ (mq (B + 1) * ρ + ε)) := by
      refine R.le_trans (R.le_of_eqv (norm_respects (gz_alg (G x) (G z) (κ * peval p z))))
        (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (norm_add_le _ _)
          (R.add_le_add (R.le_trans hl (R.mul_le_mul_ofQ (ofInt_nonneg _) hxz)) (hmod z hzD))) hκ)
            (R.le_of_eqv ?_)))
      exact RE.eqv [] (e1 := .add (.add (.mul (.const (mq (B + 1))) (.const ρ)) (.const ε)) (.const 0))
        (e2 := .const (mq (B + 1) * ρ + ε)) fun v => by qrpr
    exact absurd (Q.lt_of_lt_of_le hc (R.ofQ_le_reflect (R.le_trans hgx hup))) (Q.lt_irrefl _)
  exact fun t => ⟨key _ (hnb t).1 (hlow t).1, key _ (hnb t).2.1 (hlow t).2.1, key _ (hnb t).2.2.1 (hlow t).2.2.1,
    key _ (hnb t).2.2.2 (hlow t).2.2.2⟩

end Cx

end TDLean.Constructive
