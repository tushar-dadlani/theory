/-
  TDLean.Constructive.CxLogdTransfer -- **W337: EF10f, from the model's `p′/p` to `G′/G`**.

  If `G`, `G′` are within `ε`, `ε′` of the model `κp(s − c)`, `κp′(s − c)` (`Cx.Hp`, `Cx.Hp'`), every root of `p` is
  separated from `u = s − c` (so the clamped root sum `Q = Σ 1/(u − a)` satisfies `Q·p(u) = p′(u)`,
  `Cx.pfactor_logder`), `‖Q‖ ≤ q` and `|G| ≥ g`, then (`Cx.logd_line`)
  **`‖G′/G − Q‖ ≤ e`** under `4(ε′ + qε)² ≤ (ge)²` (`Cx.logd_norm`), hence **`‖G′/G‖ ≤ e + q`** (`Cx.logd_line_bd`).
  With `Q` bounded by Landau's lemma on a chosen line (`Cx.zeta_below2`), this bounds `ζ′/ζ` there.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZetaBelow2

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem q3_alg (Qv κ P : Cx) : Eqv (Qv * (κ * P)) (κ * (P * Qv)) :=
  ⟨RE.eqv [Qv.re, Qv.im, κ.re, κ.im, P.re, P.im]
      (e1 := .add (.mul (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))
        (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))))))
      (e2 := .add (.mul (.var 2) (.add (.mul (.var 4) (.var 0)) (.neg (.mul (.var 5) (.var 1)))))
        (.neg (.mul (.var 3) (.add (.mul (.var 4) (.var 1)) (.mul (.var 5) (.var 0)))))) fun v => by qrpr,
    RE.eqv [Qv.re, Qv.im, κ.re, κ.im, P.re, P.im]
      (e1 := .add (.mul (.var 0) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))))
        (.mul (.var 1) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))))
      (e2 := .add (.mul (.var 2) (.add (.mul (.var 4) (.var 1)) (.mul (.var 5) (.var 0))))
        (.mul (.var 3) (.add (.mul (.var 4) (.var 0)) (.neg (.mul (.var 5) (.var 1)))))) fun v => by qrpr⟩

section
variable {n : Nat} {p : List Cx} (hlen : p.length = n + 1) (hlead : Eqv (pcoef p n) (ofR (R.ofQ 1))) {mw : Nat}
  {c s κ G G' : Cx} {ε ε' q g e : Q} (a : Apart0 G)
  (hex : ∀ z, z ∈ (pfactor n p hlen hlead).1 → R.Le (R.ofQ (invSucc 0)) (R.ofQ (mq (mw * mw)) * dsq 0 0 ((s + -c) + -z)))
  (hGP : R.Le (norm (G + -Hp c κ p s)) (R.ofQ ε)) (hGP' : R.Le (norm (G' + -Hp' c κ p s)) (R.ofQ ε'))
  (hQb : R.Le (norm (wsumL (pfactor n p hlen hlead).1 mw (s + -c))) (R.ofQ q)) (hG : R.Le (R.ofQ g) (norm G))
  (hg : 0 < g.num) (heg : 0 < (g * e).num) (hcond : Q.Le (mq 4 * ((ε' + q * ε) * (ε' + q * ε))) ((g * e) * (g * e)))
include hex hGP hGP' hQb hG hg heg hcond

/-- **`G′/G` is the model's `p′/p` up to `e`.** -/
theorem logd_line :
    R.Le (norm (G' * inv G a + -wsumL (pfactor n p hlen hlead).1 mw (s + -c))) (R.ofQ e) := by
  have hQP : Eqv (wsumL (pfactor n p hlen hlead).1 mw (s + -c) * Hp c κ p s) (Hp' c κ p s) := by
    show Eqv (wsumL (pfactor n p hlen hlead).1 mw (s + -c) * (κ * peval p (s + -c))) (κ * peval (pder p) (s + -c))
    refine eqv_trans (q3_alg _ _ _) (mul_respects (eqv_refl _) ?_)
    exact eqv_trans (mul_respects ((pfactor n p hlen hlead).2.2 _) (eqv_refl _))
      (eqv_symm (pfactor_logder mw (s + -c) n p hlen hlead hex))
  exact logd_norm a hGP hGP' hQP hQb hG hg heg hcond

/-- **`‖G′/G‖ ≤ e + q`.** -/
theorem logd_line_bd : R.Le (norm (G' * inv G a)) (R.ofQ e + R.ofQ q) := by
  have h := logd_line hlen hlead a hex hGP hGP' hQb hG hg heg hcond
  refine R.le_of_eqv_of_le (norm_respects (show Eqv (G' * inv G a)
      ((G' * inv G a + -wsumL (pfactor n p hlen hlead).1 mw (s + -c)) + wsumL (pfactor n p hlen hlead).1 mw (s + -c)) from
    ⟨RE.eqv [(G' * inv G a).re, (wsumL (pfactor n p hlen hlead).1 mw (s + -c)).re] (e1 := .var 0)
        (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) fun v => by qrpr,
      RE.eqv [(G' * inv G a).im, (wsumL (pfactor n p hlen hlead).1 mw (s + -c)).im] (e1 := .var 0)
        (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) fun v => by qrpr⟩))
    (R.le_trans (norm_add_le _ _) (R.add_le_add h hQb))

end

end Cx

end TDLean.Constructive
