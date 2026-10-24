/-
  TDLean.Constructive.CxLandau -- **W293: Landau's inequality through a zero, and the 3–4–1 bound**.

  * **Through a zero** (`Cx.logd_zero`): for the model `H = κ(x − ρ)q(x − c)` of `G = (s − 1)ζ`, with
    `Q = 1/(x − ρ) + Σ 1/(x − c − z)` over the roots `z` of `q`: `Q H = H′`, so the comparison
    (`Cx.logd_cmp`) gives **`Re(−ζ′/ζ)(x) ≤ Re 1/(x − 1) − Re 1/(x − ρ) − Re Σ 1/(x − c − z) + e`**.
  * **3–4–1** (`Cx.landau_341`): if `3A₀ + 4A₁ + A₂ ≥ 0`, `A₀ ≤ M + C₀`, `A₁ ≤ c₁ − w`, `A₂ ≤ c₂` and
    `w(σ − β) = 1` with `σ − β ≥ 0`, then **`σ − β ≥ 4/K`**, `K = 3(M + C₀) + 4c₁ + c₂`; with `σ = 1 + 1/M`
    and `M ≥ 2K`... (the parameter choice is the next wave) this is `β ≤ 1 − c/K`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRootSum

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem qh_alg (I W k d Pq : Cx) : Eqv ((I + W) * (k * (d * Pq))) (k * ((d * I) * Pq + d * (Pq * W))) :=
  ⟨RE.eqv [(I).re, (I).im, (W).re, (W).im, (k).re, (k).im, (d).re, (d).im, (Pq).re, (Pq).im]
      (e1 := (.add (.mul (.add (.var 0) (.var 2)) (.add (.mul (.var 4) (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9))))) (.neg (.mul (.var 5) (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8))))))) (.neg (.mul (.add (.var 1) (.var 3)) (.add (.mul (.var 4) (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8)))) (.mul (.var 5) (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9))))))))))
      (e2 := (.add (.mul (.var 4) (.add (.add (.mul (.add (.mul (.var 6) (.var 0)) (.neg (.mul (.var 7) (.var 1)))) (.var 8)) (.neg (.mul (.add (.mul (.var 6) (.var 1)) (.mul (.var 7) (.var 0))) (.var 9)))) (.add (.mul (.var 6) (.add (.mul (.var 8) (.var 2)) (.neg (.mul (.var 9) (.var 3))))) (.neg (.mul (.var 7) (.add (.mul (.var 8) (.var 3)) (.mul (.var 9) (.var 2)))))))) (.neg (.mul (.var 5) (.add (.add (.mul (.add (.mul (.var 6) (.var 0)) (.neg (.mul (.var 7) (.var 1)))) (.var 9)) (.mul (.add (.mul (.var 6) (.var 1)) (.mul (.var 7) (.var 0))) (.var 8))) (.add (.mul (.var 6) (.add (.mul (.var 8) (.var 3)) (.mul (.var 9) (.var 2)))) (.mul (.var 7) (.add (.mul (.var 8) (.var 2)) (.neg (.mul (.var 9) (.var 3)))))))))))
      fun v => by qrc,
    RE.eqv [(I).re, (I).im, (W).re, (W).im, (k).re, (k).im, (d).re, (d).im, (Pq).re, (Pq).im]
      (e1 := (.add (.mul (.add (.var 0) (.var 2)) (.add (.mul (.var 4) (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8)))) (.mul (.var 5) (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9))))))) (.mul (.add (.var 1) (.var 3)) (.add (.mul (.var 4) (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9))))) (.neg (.mul (.var 5) (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8)))))))))
      (e2 := (.add (.mul (.var 4) (.add (.add (.mul (.add (.mul (.var 6) (.var 0)) (.neg (.mul (.var 7) (.var 1)))) (.var 9)) (.mul (.add (.mul (.var 6) (.var 1)) (.mul (.var 7) (.var 0))) (.var 8))) (.add (.mul (.var 6) (.add (.mul (.var 8) (.var 3)) (.mul (.var 9) (.var 2)))) (.mul (.var 7) (.add (.mul (.var 8) (.var 2)) (.neg (.mul (.var 9) (.var 3)))))))) (.mul (.var 5) (.add (.add (.mul (.add (.mul (.var 6) (.var 0)) (.neg (.mul (.var 7) (.var 1)))) (.var 8)) (.neg (.mul (.add (.mul (.var 6) (.var 1)) (.mul (.var 7) (.var 0))) (.var 9)))) (.add (.mul (.var 6) (.add (.mul (.var 8) (.var 2)) (.neg (.mul (.var 9) (.var 3))))) (.neg (.mul (.var 7) (.add (.mul (.var 8) (.var 3)) (.mul (.var 9) (.var 2))))))))))
      fun v => by qrc⟩

/-- **The log-derivative model through a zero.** -/
theorem logd_zero {L i G G' κ x ρ c Iρ : Cx} {q : List Cx} {n m : Nat} (hlen : q.length = n + 1)
    (hlead : Eqv (pcoef q n) (ofR (R.ofQ 1)))
    (hd : ∀ z, z ∈ (pfactor n q hlen hlead).1 → R.Le (R.ofQ (invSucc 0)) (R.ofQ (mq (m * m)) * dsq 0 0 ((x + -c) + -z)))
    (hI : Eqv ((x + -ρ) * Iρ) (ofR (R.ofQ 1)))
    {ε ε' qb g e : Q} (hLG : Eqv ((L + -i) * G) (-G'))
    (hGP : R.Le (norm (G + -(κ * ((x + -ρ) * peval q (x + -c))))) (R.ofQ ε))
    (hGP' : R.Le (norm (G' + -(κ * (ofR (R.ofQ 1) * peval q (x + -c) + (x + -ρ) * peval (pder q) (x + -c))))) (R.ofQ ε'))
    (hQb : R.Le (norm (Iρ + wsumL (pfactor n q hlen hlead).1 m (x + -c))) (R.ofQ qb))
    (hG : R.Le (R.ofQ g) (norm G)) (hg : 0 < g.num) (heg : 0 < (g * e).num)
    (hcond : Q.Le (mq 2 * ((ε' + qb * ε) * (ε' + qb * ε))) ((g * e) * (g * e))) :
    R.Le (L + -i + (Iρ + wsumL (pfactor n q hlen hlead).1 m (x + -c))).re (R.ofQ e) := by
  have hq' : Eqv (peval q (x + -c) * wsumL (pfactor n q hlen hlead).1 m (x + -c)) (peval (pder q) (x + -c)) :=
    eqv_trans (mul_respects ((pfactor n q hlen hlead).2.2 _) (eqv_refl _))
      (eqv_symm (pfactor_logder m (x + -c) n q hlen hlead hd))
  exact logd_cmp hLG hGP hGP' (eqv_trans (qh_alg _ _ _ _ _) (mul_respects (eqv_refl κ)
    (add_respects (mul_respects hI (eqv_refl _)) (mul_respects (eqv_refl _) hq')))) hQb hG hg heg hcond

/-- **The 3–4–1 bound**: `σ − β ≥ 4/K`. -/
theorem landau_341 {A0 A1 A2 w d : R} {M C0 c1 c2 : Q}
    (h341 : R.Le (R.ofQ 0) (R.ofQ 3 * A0 + R.ofQ 4 * A1 + A2)) (h0 : R.Le A0 (R.ofQ (M + C0)))
    (h1 : R.Le A1 (R.ofQ c1 + -w)) (h2 : R.Le A2 (R.ofQ c2)) (hwd : R.Eqv (w * d) (R.ofQ 1)) (hd : R.Le (R.ofQ 0) d)
    (hK : 0 < (3 * (M + C0) + 4 * c1 + c2).num) :
    R.Le (R.ofQ (Q.inv (3 * (M + C0) + 4 * c1 + c2) hK * 4)) d := by
  -- `4w ≤ K`
  have h4 : R.Le (R.ofQ 4 * w) (R.ofQ (3 * (M + C0) + 4 * c1 + c2)) := by
    have t := R.le_trans h341 (R.add_le_add (R.add_le_add (R.mul_le_mul_ofQ (by decide) h0)
      (R.mul_le_mul_ofQ (by decide) h1)) h2)
    refine R.le_trans (R.le_of_eqv (RE.eqv [w] (e1 := .mul (.const 4) (.var 0))
      (e2 := .add (.mul (.const 4) (.var 0)) (.const 0)) fun v => by qr34)) (R.le_trans (R.add_le_add (R.le_refl _) t)
        (R.le_of_eqv ?_))
    exact RE.eqv [w] (e1 := .add (.mul (.const 4) (.var 0)) (.add (.add (.mul (.const 3) (.const (M + C0)))
      (.mul (.const 4) (.add (.const c1) (.neg (.var 0))))) (.const c2)))
      (e2 := .const (3 * (M + C0) + 4 * c1 + c2)) fun v => by qr34
  -- `4 = 4wd ≤ K d`
  have h5 : R.Le (R.ofQ 4) (R.ofQ (3 * (M + C0) + 4 * c1 + c2) * d) :=
    R.le_trans (R.le_of_eqv (R.eqv_trans (RE.eqv [] (e1 := .const 4) (e2 := .mul (.const 4) (.const 1)) fun _ =>
      show Q.Eqv 4 (4 * 1) by decide) (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_symm hwd))
        (RE.eqv [w, d] (e1 := .mul (.const 4) (.mul (.var 0) (.var 1))) (e2 := .mul (.mul (.const 4) (.var 0)) (.var 1))
          fun v => by qr34)))) (R.mul_le_mul_nonneg h4 hd)
  have t := R.mul_le_mul_left' (R.ofQ_le (qinv_nonneg hK)) h5
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (Q.inv (3 * (M + C0) + 4 * c1 + c2) hK * 4))
    (e2 := .mul (.const (Q.inv (3 * (M + C0) + 4 * c1 + c2) hK)) (.const 4)) fun _ => Q.eqv_refl _))
    (R.le_trans t (R.le_of_eqv (RE.eqv [d] (e1 := .mul (.const (Q.inv (3 * (M + C0) + 4 * c1 + c2) hK))
      (.mul (.const (3 * (M + C0) + 4 * c1 + c2)) (.var 0))) (e2 := .var 0) fun v => ?_)))
  simp only [RE.ev]; exact Q.eqv_symm (qinv_cancel hK _)

end Cx

end TDLean.Constructive
