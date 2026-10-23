/-
  TDLean.Constructive.CxZeroModel -- **W291: the model through a zero, and its derivative error**.

  * **Through a zero** (`Cx.zm_shift`): with `q = pquo p u_ρ` (`p(u) = p(u_ρ) + (u − u_ρ) q(u)`,
    `Cx.pquo_eval`), `H(s) = κ (s − ρ) q(s − c)` has `‖G − H‖ ≤ ‖G − κp‖ + ‖G(ρ) − κp(u_ρ)‖` when `G(ρ) = 0`:
    the model keeps its error and gets `ρ` as an exact root; `q` is again monic (`Cx.pquo_lead`).
  * **Derivatives**: `s ↦ p(s − c)` has a uniform derivative on a disc where `‖s − c‖ ≤ R`
    (`Cx.polyc_hasDeriv`), so `H` does (`Cx.H_der`).
  * **The derivative error** (`Cx.model_deriv_err`): if `G` has a uniform derivative on the disc and
    `‖G − H‖ ≤ ε₀` on `DS` with `(K+1)ε₀ ≤ 1`, then `(K+1)‖G′(s) − H′(s)‖ ≤ 4β` inside, by Cauchy's estimate
    (`Cx.cauchy_deriv`) on `(K+1)(G − H)`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZModel

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem subw_alg (z h w : Cx) : Eqv (((z + h) + -w) + -(z + -w) + -(ofR (R.ofQ 1) * h)) (ofR (R.ofQ 0)) :=
  ⟨RE.eqv [(z).re, (z).im, (h).re, (h).im, (w).re, (w).im]
      (e1 := (.add (.add (.add (.add (.var 0) (.var 2)) (.neg (.var 4))) (.neg (.add (.var 0) (.neg (.var 4))))) (.neg (.add (.mul (.const 1) (.var 2)) (.neg (.mul (.const 0) (.var 3)))))))
      (e2 := (.const 0))
      fun v => by qrc,
    RE.eqv [(z).re, (z).im, (h).re, (h).im, (w).re, (w).im]
      (e1 := (.add (.add (.add (.add (.var 1) (.var 3)) (.neg (.var 5))) (.neg (.add (.var 1) (.neg (.var 5))))) (.neg (.add (.mul (.const 1) (.var 3)) (.mul (.const 0) (.var 2))))))
      (e2 := (.const 0))
      fun v => by qrc⟩

theorem subw_hasDerivOnD (D : Cx → Prop) (w : Cx) :
    HasDerivOnD D (fun z _ => z + -w) (fun _ _ => ofR (R.ofQ 1)) (fun _ => 0) :=
  fun k z h _ _ _ => R.le_trans (R.le_of_eqv (norm_zero_eqv (subw_alg z h w)))
    (R.ofQ_mul_nonneg (invSucc_nonneg k) (norm_nonneg _))

theorem pq_alg (k A x r Q : Cx) : Eqv (k * (A + (x + -r) * Q)) (k * A + k * ((x + -r) * Q)) :=
  ⟨RE.eqv [(k).re, (k).im, (A).re, (A).im, (x).re, (x).im, (r).re, (r).im, (Q).re, (Q).im]
      (e1 := (.add (.mul (.var 0) (.add (.var 2) (.add (.mul (.add (.var 4) (.neg (.var 6))) (.var 8)) (.neg (.mul (.add (.var 5) (.neg (.var 7))) (.var 9)))))) (.neg (.mul (.var 1) (.add (.var 3) (.add (.mul (.add (.var 4) (.neg (.var 6))) (.var 9)) (.mul (.add (.var 5) (.neg (.var 7))) (.var 8))))))))
      (e2 := (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.var 0) (.add (.mul (.add (.var 4) (.neg (.var 6))) (.var 8)) (.neg (.mul (.add (.var 5) (.neg (.var 7))) (.var 9))))) (.neg (.mul (.var 1) (.add (.mul (.add (.var 4) (.neg (.var 6))) (.var 9)) (.mul (.add (.var 5) (.neg (.var 7))) (.var 8))))))))
      fun v => by qrc,
    RE.eqv [(k).re, (k).im, (A).re, (A).im, (x).re, (x).im, (r).re, (r).im, (Q).re, (Q).im]
      (e1 := (.add (.mul (.var 0) (.add (.var 3) (.add (.mul (.add (.var 4) (.neg (.var 6))) (.var 9)) (.mul (.add (.var 5) (.neg (.var 7))) (.var 8))))) (.mul (.var 1) (.add (.var 2) (.add (.mul (.add (.var 4) (.neg (.var 6))) (.var 8)) (.neg (.mul (.add (.var 5) (.neg (.var 7))) (.var 9))))))))
      (e2 := (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 0) (.add (.mul (.add (.var 4) (.neg (.var 6))) (.var 9)) (.mul (.add (.var 5) (.neg (.var 7))) (.var 8)))) (.mul (.var 1) (.add (.mul (.add (.var 4) (.neg (.var 6))) (.var 8)) (.neg (.mul (.add (.var 5) (.neg (.var 7))) (.var 9))))))))
      fun v => by qrc⟩

theorem gh_alg (G k A H : Cx) : Eqv (G + -H) ((G + -(k * A + H)) + k * A) :=
  ⟨RE.eqv [(G).re, (G).im, (k).re, (k).im, (A).re, (A).im, (H).re, (H).im]
      (e1 := (.add (.var 0) (.neg (.var 6))))
      (e2 := (.add (.add (.var 0) (.neg (.add (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))) (.var 6)))) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))))
      fun v => by qrc,
    RE.eqv [(G).re, (G).im, (k).re, (k).im, (A).re, (A).im, (H).re, (H).im]
      (e1 := (.add (.var 1) (.neg (.var 7))))
      (e2 := (.add (.add (.var 1) (.neg (.add (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))) (.var 7)))) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))))
      fun v => by qrc⟩

theorem xrc_alg (s c r : Cx) : Eqv ((s + -c) + -(r + -c)) (s + -r) :=
  ⟨RE.eqv [s.re, c.re, r.re] (e1 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.add (.var 2) (.neg (.var 1)))))
      (e2 := .add (.var 0) (.neg (.var 2))) fun v => by qrc,
    RE.eqv [s.im, c.im, r.im] (e1 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.add (.var 2) (.neg (.var 1)))))
      (e2 := .add (.var 0) (.neg (.var 2))) fun v => by qrc⟩

/-- **The model through a zero.** -/
theorem zm_shift (p : List Cx) {G κ s ρ c Gρ : Cx} {e e0 : Q}
    (hs : R.Le (norm (G + -(κ * peval p (s + -c)))) (R.ofQ e))
    (hρ : R.Le (norm (Gρ + -(κ * peval p (ρ + -c)))) (R.ofQ e0)) (hz : Eqv Gρ (ofR (R.ofQ 0))) :
    R.Le (norm (G + -(κ * ((s + -ρ) * peval (pquo p (ρ + -c)) (s + -c))))) (R.ofQ (e + e0)) := by
  have e1 : Eqv (κ * peval p (s + -c)) (κ * peval p (ρ + -c) + κ * ((s + -ρ) * peval (pquo p (ρ + -c)) (s + -c))) :=
    eqv_trans (mul_respects (eqv_refl κ) (eqv_trans (pquo_eval (ρ + -c) (s + -c) p) (add_respects (eqv_refl _)
      (mul_respects (xrc_alg s c ρ) (eqv_refl _))))) (pq_alg _ _ _ _ _)
  have hk : R.Le (norm (κ * peval p (ρ + -c))) (R.ofQ e0) :=
    R.le_of_eqv_of_le (R.eqv_trans (R.eqv_symm (norm_neg _)) (norm_respects (eqv_trans (eqv_symm (zero_add' _))
      (add_respects (eqv_symm hz) (eqv_refl _))))) hρ
  refine R.le_of_eqv_of_le (norm_respects (gh_alg G κ (peval p (ρ + -c)) _)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add (R.le_of_eqv_of_le (norm_respects (add_respects (eqv_refl G) (neg_respects (eqv_symm e1))))
      hs) hk) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const e) (.const e0)) (e2 := .const (e + e0)) fun _ => Q.eqv_refl _))))

/-! ## Derivatives of the model -/

section
variable {z0 : Cx} {m : Nat} (c : Cx) {Rc : Nat} (hR : ∀ z, DB z0 m z → R.Le (norm (z + -c)) (R.ofQ (mq Rc)))

include hR in
/-- `s ↦ p(s − c)` has a uniform derivative on the disc. -/
theorem polyc_hasDeriv (p : List Cx) : HasDerivOnD (DB z0 m) (fun z _ => peval p (z + -c))
    (fun z _ => peval (pder p) (z + -c)) (fun k => R.bound (Dc p (R.ofQ (mq Rc))) * (k + 1)) := by
  intro k z h hz hzh hh
  have hρ : R.Le (R.ofQ 0) (R.ofQ (mq Rc)) := R.ofQ_le (ofInt_nonneg _)
  have e := zsh_alg z h c
  have hzh1 : R.Le (norm ((z + -c) + h)) (R.ofQ (mq Rc)) := R.le_of_eqv_of_le (norm_respects (eqv_symm e)) (hR _ hzh)
  have hD := peval_D hρ p (z + -c) h (hR _ hz) hzh1
  have hn := norm_nonneg h
  refine R.le_of_eqv_of_le (norm_respects (add_respects (add_respects (peval_respects_arg p e) (eqv_refl _))
    (eqv_refl _))) ?_
  refine R.le_trans hD (R.le_trans (R.mul_le_mul_nonneg (le_bound_mq _) (R.mul_nonneg hn hn)) ?_)
  refine R.le_trans (R.le_of_eqv (RE.eqv [norm h] (e1 := .mul (.const (mq (R.bound (Dc p (R.ofQ (mq Rc))))))
    (.mul (.var 0) (.var 0))) (e2 := .mul (.mul (.const (mq (R.bound (Dc p (R.ofQ (mq Rc)))))) (.var 0)) (.var 0))
      fun v => by qringc)) (R.mul_le_mul_nonneg (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) hh) ?_) hn)
  exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (R.bound (Dc p (R.ofQ (mq Rc))))))
    (.const (invSucc (R.bound (Dc p (R.ofQ (mq Rc))) * (k + 1)))))
    (e2 := .const (ofInt ((R.bound (Dc p (R.ofQ (mq Rc))) : Nat) : Int) *
      invSucc (R.bound (Dc p (R.ofQ (mq Rc))) * (k + 1)))) fun _ => Q.eqv_refl _))
    (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _)))

/-- A bound for `p(s − c)` on the disc. -/
abbrev pcBd (p : List Cx) (Rc : Nat) : Nat := R.bound (pS p * R.pw (R.ofQ (mq Rc) + R.ofQ 1) p.length)

include hR in
theorem polyc_bd (p : List Cx) (z : Cx) (hz : DB z0 m z) : R.Le (norm (peval p (z + -c))) (R.ofQ (mq (pcBd p Rc))) :=
  R.le_trans (peval_bound (R.ofQ_le (ofInt_nonneg _)) p _ (hR z hz)) (le_bound_mq _)

/-- `H(s) = κ (s − ρ) q(s − c)` and `H′(s) = κ (q(s − c) + (s − ρ) q′(s − c))`. -/
abbrev Hm (κ ρ : Cx) (q : List Cx) (s : Cx) : Cx := κ * ((s + -ρ) * peval q (s + -c))
abbrev Hm' (κ ρ : Cx) (q : List Cx) (s : Cx) : Cx :=
  κ * (ofR (R.ofQ 1) * peval q (s + -c) + (s + -ρ) * peval (pder q) (s + -c))

include hR in
/-- **`H` has a uniform derivative on the disc.** -/
def H_der {κ ρ : Cx} {Cκ Bρ : Nat} (hκ : R.Le (norm κ) (R.ofQ (mq Cκ)))
    (hρB : ∀ z, DB z0 m z → R.Le (norm (z + -ρ)) (R.ofQ (mq Bρ))) (q : List Cx) :
    {ω : Nat → Nat // HasDerivOnD (DB z0 m) (fun s _ => Hm c κ ρ q s) (fun s _ => Hm' c κ ρ q s) ω} :=
  ⟨_, cmulD (mulD (subw_hasDerivOnD _ ρ) (polyc_hasDeriv c hR q) (fun z hz => hρB z hz) (fun _ _ => one_le_mq1)
    (fun z hz => polyc_bd c hR q z hz) (fun z hz => polyc_bd c hR (pder q) z hz)) κ hκ⟩

end

theorem Kn_bd (n : Nat) : R.Le (norm (ofR (R.ofQ (mq n)))) (R.ofQ (mq n)) :=
  R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (ofInt_nonneg _))))

theorem normKn (n : Nat) (z : Cx) : R.Eqv (norm (ofR (R.ofQ (mq n)) * z)) (R.ofQ (mq n) * norm z) :=
  R.eqv_trans (norm_ofR_mul _ _) (R.mul_respects (R.abs_of_nonneg (R.ofQ_le (ofInt_nonneg _))) (R.eqv_refl _))

section
variable {z0 : Cx} {m : Nat} {G G' H H' : Cx → Cx} {ωG ωH : Nat → Nat} {BG BG' BH BH' : Nat}
  (hG : HasDerivOnD (DB z0 m) (fun z _ => G z) (fun z _ => G' z) ωG)
  (hH : HasDerivOnD (DB z0 m) (fun z _ => H z) (fun z _ => H' z) ωH)
  (hGe : ∀ {a b : Cx}, Eqv a b → Eqv (G a) (G b)) (hG'e : ∀ {a b : Cx}, Eqv a b → Eqv (G' a) (G' b))
  (hHe : ∀ {a b : Cx}, Eqv a b → Eqv (H a) (H b)) (hH'e : ∀ {a b : Cx}, Eqv a b → Eqv (H' a) (H' b))
  (hBG : ∀ z, DB z0 m z → R.Le (norm (G z)) (R.ofQ (mq BG)))
  (hBG' : ∀ z, DB z0 m z → R.Le (norm (G' z)) (R.ofQ (mq BG')))
  (hBH : ∀ z, DB z0 m z → R.Le (norm (H z)) (R.ofQ (mq BH)))
  (hBH' : ∀ z, DB z0 m z → R.Le (norm (H' z)) (R.ofQ (mq BH')))
  {KK : Nat} {ε0 : Q} (herr : ∀ w, DS z0 m w → R.Le (norm (G w + -H w)) (R.ofQ ε0))
  (hK : Q.Le (mq (KK + 1) * ε0) (mq 1))

theorem sumbd {K a b : Nat} {x y : Cx} (hx : R.Le (norm x) (R.ofQ (mq a))) (hy : R.Le (norm y) (R.ofQ (mq b))) :
    R.Le (norm (ofR (R.ofQ (mq K)) * (x + cm1 * y))) (R.ofQ (mq (K * (a + b)))) :=
  R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (Kn_bd K) (R.le_trans (norm_add_le _ _) (R.add_le_add hx
    (R.le_trans (norm_mul_le _ _) (rmul_le2 cm1_bd hy (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)))))
    (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq K)) (.add (.const (mq a)) (.mul (.const (mq 1)) (.const (mq b)))))
      (e2 := .const (mq (K * (a + b)))) fun v => by qrc)))

include hG hH hGe hG'e hHe hH'e hBG hBG' hBH hBH' herr hK in
/-- **The derivative error of a model**: `(K+1)‖G′(s) − H′(s)‖ ≤ 4β`, by Cauchy's estimate on `(K+1)(G − H)`. -/
theorem model_deriv_err {r α β : Q} (hr : Q.Le r (invSucc (4 * m + 3))) (hr0 : Q.Le 0 r) (hα : Q.Le 0 α)
    (hβ : Q.Le 0 β) (hc1 : Q.Le ((1 + α) * (mq (m + 1) * r) + -α) 0)
    (hc2 : Q.Le ((1 + α) * mq (m + 1) + (β * (mq (m + 1) * r) + -β)) 0) {s : Cx} {r1 : Q} {j : Nat}
    (hs : R.Le (norm (s + -z0)) (R.ofQ r1)) (hj : Q.Le (r1 + invSucc j) r) :
    R.Le (R.ofQ (mq (KK + 1)) * norm (G' s + -H' s)) (R.ofQ (mq (2 * (1 * 2)) * β)) := by
  have hF := cmulD (addD hG (cmulD hH cm1 cm1_bd)) (ofR (R.ofQ (mq (KK + 1)))) (Kn_bd (KK + 1))
  have d := cauchy_deriv (F := fun z => ofR (R.ofQ (mq (KK + 1))) * (G z + cm1 * H z))
    (F' := fun z => ofR (R.ofQ (mq (KK + 1))) * (G' z + cm1 * H' z)) hF
    (fun e => mul_respects (eqv_refl _) (add_respects (hGe e) (mul_respects (eqv_refl _) (hHe e))))
    (fun e => mul_respects (eqv_refl _) (add_respects (hG'e e) (mul_respects (eqv_refl _) (hH'e e))))
    (fun z hz => sumbd (hBG z hz) (hBH z hz)) (fun z hz => sumbd (hBG' z hz) (hBH' z hz))
    (fun w hw => R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (Kn_bd (KK + 1))
      (R.le_of_eqv_of_le (norm_respects (cm1_alg _ _)) (herr w hw)) (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))
      (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (KK + 1))) (.const ε0))
        (e2 := .const (mq (KK + 1) * ε0)) fun _ => Q.eqv_refl _)) (R.ofQ_le hK))))
    hr hr0 hα hβ hc1 hc2 hs hj
  exact R.le_of_eqv_of_le (R.eqv_symm (R.eqv_trans (norm_respects (mul_respects (eqv_refl _) (cm1_alg _ _)))
    (normKn _ _))) d

end

end Cx

end TDLean.Constructive
