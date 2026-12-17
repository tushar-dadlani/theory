/-
  TDLean.Constructive.CxEFZetaB -- **EF5d-iii: the boundary of a `ζ` box**.

  * **Model roots `c + aᵢ` are `ρ`-far from the boundary** (`Cx.root_far_c`, the centred form of `Cx.root_far`).
  * **The root sum is bounded on the boundary without the degree** (`Cx.wsum_pt`): there
    `Σ 1/(x − c − aᵢ) = p′(x − c)/p(x − c) = H′(x)/H(x)` with `H = κp(· − c)`, and `‖H′‖ ≤ ‖G′‖ + ε′`,
    `‖H‖ ≥ ‖G‖ − ε`, so `‖Σ‖ ≤ (B′ + ε′)·2(2k+2)` when `|G| ≥ 1/(k+1)` and `ε` is below half of that.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEFZetaA
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem ef4m_alg (A B C D : Cx) : Eqv (A * B * (C * D)) (A * C * (B * D)) :=
  ⟨RE.eqv [(A).re, (A).im, (B).re, (B).im, (C).re, (C).im, (D).re, (D).im]
      (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))))))
      (e2 := (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7))))) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6)))))))
      fun v => by qr2,
   RE.eqv [(A).re, (A).im, (B).re, (B).im, (C).re, (C).im, (D).re, (D).im]
      (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))))))
      (e2 := (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6)))) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7)))))))
      fun v => by qr2⟩

theorem efone_alg (X : Cx) : Eqv (ofR (R.ofQ 1) * X) (X) :=
  ⟨RE.eqv [(X).re, (X).im]
      (e1 := (.add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.var 1)))))
      (e2 := (.var 0))
      fun v => by qr2,
   RE.eqv [(X).re, (X).im]
      (e1 := (.add (.mul (.const 1) (.var 1)) (.mul (.const 0) (.var 0))))
      (e2 := (.var 1))
      fun v => by qr2⟩

theorem efca_alg (C A : Cx) : Eqv (C + A + -C) (A) :=
  ⟨RE.eqv [(C).re, (C).im, (A).re, (A).im]
      (e1 := (.add (.add (.var 0) (.var 2)) (.neg (.var 0))))
      (e2 := (.var 2))
      fun v => by qr2,
   RE.eqv [(C).re, (C).im, (A).re, (A).im]
      (e1 := (.add (.add (.var 1) (.var 3)) (.neg (.var 1))))
      (e2 := (.var 3))
      fun v => by qr2⟩


/-- **A root `c + a` of the centred model is `ρ`-far from every boundary point.** -/
theorem root_far_c {D : Cx → Prop} (hDe : ∀ {a b : Cx}, Eqv a b → D a → D b) {G G' : Cx → Cx} {ω : Nat → Nat}
    {B : Nat} (hG : HasDerivOnD D (fun z _ => G z) (fun z _ => G' z) ω)
    (hB : ∀ z, D z → R.Le (norm (G' z)) (R.ofQ (mq B))) (hGe : ∀ {a b : Cx}, Eqv a b → Eqv (G a) (G b))
    {c κ : Cx} {p : List Cx} {ε ρ g : Q} (hmod : ∀ w, D w → R.Le (norm (G w + -Hp c κ p w)) (R.ofQ ε))
    {r : Rct} (hnb : OnBd r (fun x => D x ∧ ∀ w, R.Le (norm (w + -x)) (R.ofQ ρ) → D w))
    (hlow : OnBd r (fun x => R.Le (R.ofQ g) (norm (G x))))
    (hρω : Q.Le ρ (invSucc (ω 0))) (hc : Q.Lt (mq (B + 1) * ρ + ε) g)
    {a : Cx} (ha : Eqv (peval p a) (ofR (R.ofQ 0))) :
    OnBd r (fun x => R.Le (R.ofQ ρ) (norm (x + -(c + a)))) := by
  have key : ∀ x, (D x ∧ ∀ w, R.Le (norm (w + -x)) (R.ofQ ρ) → D w) → R.Le (R.ofQ g) (norm (G x)) →
      R.Le (R.ofQ ρ) (norm (x + -(c + a))) := by
    intro x hx hgx
    refine R.le_of_le_imp fun hxz => ?_
    have hzD : D (c + a) := hx.2 (c + a) (R.le_of_eqv_of_le (norm_sub_comm _ _) hxz)
    have hl := deriv_lip hDe hG hB hGe hx.1 hzD (R.le_trans hxz (R.ofQ_le hρω))
    have hκ : R.Le (norm (Hp c κ p (c + a))) (R.ofQ 0) :=
      R.le_of_eqv (R.eqv_trans (norm_respects (eqv_trans (mul_respects (eqv_refl κ)
        (eqv_trans (peval_respects_arg p (efca_alg c a)) ha)) (mulz_alg κ))) (norm_zero_eqv (eqv_refl _)))
    have hup : R.Le (norm (G x)) (R.ofQ (mq (B + 1) * ρ + ε)) := by
      refine R.le_trans (R.le_of_eqv (norm_respects (gz_alg (G x) (G (c + a)) (Hp c κ p (c + a)))))
        (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (norm_add_le _ _)
          (R.add_le_add (R.le_trans hl (R.mul_le_mul_ofQ (ofInt_nonneg _) hxz)) (hmod _ hzD))) hκ)
            (R.le_of_eqv ?_)))
      exact RE.eqv [] (e1 := .add (.add (.mul (.const (mq (B + 1))) (.const ρ)) (.const ε)) (.const 0))
        (e2 := .const (mq (B + 1) * ρ + ε)) fun v => by qrpr
    exact absurd (Q.lt_of_lt_of_le hc (R.ofQ_le_reflect (R.le_trans hgx hup))) (Q.lt_irrefl _)
  exact fun t => ⟨key _ (hnb t).1 (hlow t).1, key _ (hnb t).2.1 (hlow t).2.1, key _ (hnb t).2.2.1 (hlow t).2.2.1,
    key _ (hnb t).2.2.2 (hlow t).2.2.2⟩

theorem half_q (kg : Nat) : Q.Eqv (invSucc kg * invSucc 1) (invSucc (2 * kg + 1)) := by
  unfold Q.Eqv invSucc; simp only [mul_num, mul_den]; push_cast; iring

/-- **The root sum on the boundary, without the degree**: `‖Σ 1/(x − c − aᵢ)‖ ≤ (B′ + ε′)·2(2k+2)`. -/
theorem wsum_pt {c x Gx G'x : Cx} {p : List Cx} {deg : Nat} (hlen : p.length = deg + 1)
    (hlead : Eqv (pcoef p deg) (ofR (R.ofQ 1))) {K kg m0 : Nat} {ε ε' : Q} {BD : Nat}
    (h1 : R.Le (norm (Gx + -Hp c (ofR (R.ofQ (invSucc K))) p x)) (R.ofQ ε))
    (h2 : R.Le (norm (G'x + -Hp' c (ofR (R.ofQ (invSucc K))) p x)) (R.ofQ ε'))
    (h3 : R.Le (R.ofQ (invSucc kg)) (norm Gx)) (hG' : R.Le (norm G'x) (R.ofQ (mq BD)))
    (hε : Q.Le (ε + invSucc (2 * kg + 1)) (invSucc kg))
    (hf : ∀ a ∈ (pfactor deg p hlen hlead).1, R.Le (R.ofQ (invSucc m0)) (norm (x + -(c + a)))) :
    R.Le (norm (wsumL (pfactor deg p hlen hlead).1 (4 * m0 + 3 + 1) (x + -c)))
      (R.ofQ ((mq BD + ε') * mq (2 * (2 * kg + 1 + 1)))) := by
  have hHp : R.Le (R.ofQ (invSucc (2 * kg + 1))) (norm (Hp c (ofR (R.ofQ (invSucc K))) p x)) := by
    have s := sub_le_norm (a := Hp c (ofR (R.ofQ (invSucc K))) p x) (b := Gx) (e := R.ofQ ε)
      (R.le_of_eqv_of_le (norm_sub_comm _ _) h1)
    refine R.le_trans ?_ (R.le_trans (R.add_le_add h3 (R.le_refl _)) s)
    refine R.le_trans (R.ofQ_le (q := invSucc kg + -ε) ?_) (R.le_of_eqv (RE.eqv []
      (e1 := .const (invSucc kg + -ε)) (e2 := .add (.const (invSucc kg)) (.neg (.const ε))) fun _ => Q.eqv_refl _))
    have := Q.add_le_add hε (Q.le_refl (-ε))
    refine Q.le_trans (Q.le_of_eqv ?_) (Q.le_trans this (Q.le_of_eqv ?_))
    · unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring
    · exact Q.eqv_refl _
  have hκn : R.Le (norm (ofR (R.ofQ (invSucc K)))) (R.ofQ 1) :=
    R.le_of_eqv_of_le (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg K))))
      (R.ofQ_le (invSucc_le_one K))
  have hP : R.Le (R.ofQ (invSucc (2 * kg + 1))) (norm (peval p (x + -c))) :=
    R.le_trans hHp (R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_nonneg hκn (norm_nonneg _))
      (R.le_of_eqv (RE.eqv [norm (peval p (x + -c))] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0)
        fun v => by qrpr))))
  have aκ : Apart0 (ofR (R.ofQ (invSucc K))) := ⟨K, R.le_of_eqv (R.eqv_symm (R.eqv_trans (norm_ofR _)
    (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg K)))))⟩
  have ap : Apart0 (peval p (x + -c)) := ⟨2 * kg + 1, hP⟩
  let aH : Apart0 (Hp c (ofR (R.ofQ (invSucc K))) p x) := ⟨2 * kg + 1, hHp⟩
  have hd : ∀ a ∈ (pfactor deg p hlen hlead).1,
      R.Le (R.ofQ (invSucc 0)) (R.ofQ (mq ((4 * m0 + 3 + 1) * (4 * m0 + 3 + 1))) * dsq 0 0 (x + -c + -a)) :=
    fun a ha => dsq_of_far (invSucc_nonneg m0) (R.le_of_le_of_eqv (hf a ha) (norm_respects (shalg_ef x c a))) (hm_q m0)
  have ew := pfactor_logder_inv (m := 4 * m0 + 3 + 1) hlen hlead hd ap
  -- `p′/p = H′/H`
  have eH : Eqv (Hp' c (ofR (R.ofQ (invSucc K))) p x * inv (Hp c (ofR (R.ofQ (invSucc K))) p x) aH)
      (peval (pder p) (x + -c) * inv (peval p (x + -c)) ap) :=
    eqv_trans (mul_respects (eqv_refl _) (inv_mul_split aκ ap aH)) (eqv_trans (ef4m_alg _ _ _ _)
      (eqv_trans (mul_respects (mul_inv _ aκ) (eqv_refl _)) (efone_alg _)))
  have hH' : R.Le (norm (Hp' c (ofR (R.ofQ (invSucc K))) p x)) (R.ofQ (mq BD) + R.ofQ ε') :=
    R.le_trans (le_add_sub h2) (R.add_le_add hG' (R.le_refl _))
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans (eqv_symm ew) (eqv_symm eH))) (R.le_trans (norm_mul_le _ _)
    (R.le_trans (rmul_le2 hH' (inv_bdK (K := 2 * kg + 1) aH rfl) (R.add_nonneg' (R.ofQ_le (ofInt_nonneg _)) (R.le_trans (norm_nonneg _) h2))
      (norm_nonneg _)) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .mul (.add (.const (mq BD)) (.const ε')) (.const (mq (2 * (2 * kg + 1 + 1)))))
    (e2 := .const ((mq BD + ε') * mq (2 * (2 * kg + 1 + 1)))) fun _ => Q.eqv_refl _

end Cx

end TDLean.Constructive
