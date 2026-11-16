/-
  TDLean.PureReal.CIntDeriv308 -- **H306: from interval integrals to a derivative, and the weighted bound, with no axioms at all** (the parts of `TDLean.Constructive.CxIntDeriv` the
  height-308 chain uses).

  Guards: `TDLean/Audit/PureRealWave406.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CSideVRe308
import TDLean.PureReal.CQuadEnc308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

set_option linter.unusedSimpArgs false

namespace C

/-- A constant function is uniformly continuous. -/
theorem R.ucOn_constR (C : R) (M : Nat) : R.UCOn (fun _ => C) M (fun k => k) := fun k _ _ _ _ _ =>
  R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects (RE.eqvQ [C] (e1 := .add (.var 0) (.neg (.var 0)))
    (e2 := .const 0) (by decide +kernel))) (R.abs_of_nonneg' (R.le_refl _)))) (R.ofQ_le (Q.invSucc_nonneg k))

/-- `x ↦ C x` has derivative `C`. -/
theorem R.hasDerivIQ_cmul (C : R) (a b : Q) : R.HasDerivIQ (fun x => C * x) (fun _ => C) a b (fun k => k) :=
  fun k t t' _ _ _ _ => R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects (RE.eqvQ [C, R.ofQ t, R.ofQ t']
      (e1 := .add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 0) (.var 1))))
      (.neg (.mul (.var 0) (.add (.var 2) (.neg (.var 1))))))
      (e2 := .const 0)
      (by decide +kernel))) (R.abs_of_nonneg' (R.le_refl _))))
    (R.mul_nonneg (R.ofQ_le (Q.invSucc_nonneg k)) (R.abs_nonneg _))

/-- **`∫ₐᵇ C = C (b − a)`.** -/
theorem R.integral_constR (C : R) {M : Nat} {a b : Q} (hab : Q.Le a b) (ha : Q.Le (Q.abs a) (qn M))
    (hb : Q.Le (Q.abs b) (qn M)) :
    R.Eqv (R.integral (R.ucOn_constR C M) ha hb) (C * (R.ofQ b + -R.ofQ a)) :=
  R.eqv_trans (R.integral_eq_of_derivI (R.ucOn_constR C M) hab (R.hasDerivIQ_cmul C a b)
    (fun _ _ e => R.mul_respects (R.eqv_refl _) e) ha hb)
    (RE.eqvQ [C, R.ofQ a, R.ofQ b]
      (e1 := .add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 0) (.var 1))))
      (e2 := .mul (.var 0) (.add (.var 2) (.neg (.var 1))))
      (by decide +kernel))

/-- `|q − t| ≤ t' − t` for `t ≤ q ≤ t'`. -/
theorem abs_sub_between {t q t' : Q} (h1 : Q.Le t q) (h2 : Q.Le q t') :
    R.Le (R.abs (R.ofQ q + -R.ofQ t)) (R.ofQ t' + -R.ofQ t) :=
  R.abs_le_of_both' (R.add_le_add (R.ofQ_le h2) (R.le_refl _))
    (R.le_trans (R.le_of_eqv (RE.eqvQ [R.ofQ q, R.ofQ t]
      (e1 := .neg (.add (.var 0) (.neg (.var 1))))
      (e2 := .add (.var 1) (.neg (.var 0)))
      (by decide +kernel)))
      (R.le_trans (R.add_le_add (R.ofQ_le h1) (R.le_refl _)) (R.le_trans (R.le_of_eqv (RE.eqvQ [R.ofQ q, R.ofQ t]
      (e1 := .add (.var 0) (.neg (.var 0)))
      (e2 := .add (.var 1) (.neg (.var 1)))
      (by decide +kernel)))
        (R.add_le_add (R.ofQ_le (Q.le_trans h1 h2)) (R.le_refl _)))))

theorem R.ucOn_neg {f : R → R} {M : Nat} {ω : Nat → Nat} (hf : R.UCOn f M ω) : R.UCOn (fun x => -f x) M ω :=
  fun k x y hx hy hxy => R.le_of_eqv_of_le (R.eqv_trans (R.abs_respects (RE.eqvQ [f x, f y]
    (e1 := .add (.neg (.var 0)) (.neg (.neg (.var 1)))) (e2 := .neg (.add (.var 0) (.neg (.var 1)))) (by decide +kernel)))
    (R.abs_neg_eqv _)) (hf k x y hx hy hxy)

/-- **`f ≤ g` on `[a, b]` ⇒ `∫ₐᵇ f ≤ ∫ₐᵇ g`.** -/
theorem R.integral_mono' {f g : R → R} {M : Nat} {ωf ωg : Nat → Nat} (hf : R.UCOn f M ωf) (hg : R.UCOn g M ωg)
    {a b : Q} (ha : Q.Le (Q.abs a) (qn M)) (hb : Q.Le (Q.abs b) (qn M)) (hab : Q.Le a b)
    (h : ∀ q, Q.Le a q → Q.Le q b → R.Le (f (R.ofQ q)) (g (R.ofQ q))) :
    R.Le (R.integral hf ha hb) (R.integral hg ha hb) := by
  have hd := R.ucOn_add hg (R.ucOn_neg hf)
  have e : R.Eqv (R.integral hd ha hb) (R.integral hg ha hb + -R.integral hf ha hb) :=
    R.integral_unique (R.integral_spec hd ha hb)
      (R.IsIntegralOn_add (R.integral_spec hg ha hb) (R.IsIntegralOn_neg (R.integral_spec hf ha hb)))
  have hge := R.integral_ge_on (C := 0) hd hab (fun q h1 h2 => R.le_trans (R.le_of_eqv (RE.eqvQ [f (R.ofQ q)]
      (e1 := .const 0) (e2 := .add (.var 0) (.neg (.var 0))) (by decide +kernel)))
      (R.add_le_add (h q h1 h2) (R.le_refl _))) ha hb
  refine R.ge_of_sub_nonneg' (R.le_trans (R.le_of_eqv ?_) (R.le_trans hge (R.le_of_eqv e)))
  exact RE.eqv [] (e1 := .const 0) (e2 := .const (0 * (b - a))) fun _ => show Q.Eqv 0 (0 * (b - a)) by
    generalize b - a = d; pring

/-- **Interval integrals give the derivative**: `∫ₛᵗ h = Ψ(t) − Ψ(s)` at the rational points of `[y₁, y₂]` and `h`
  uniformly continuous ⇒ `Ψ' = h` at those points. -/
theorem R.hasDerivIQ_of_int {h Ψ : R → R} {M : Nat} {ω : Nat → Nat} (hh : R.UCOn h M ω) {y1 y2 : Q}
    (h1 : Q.Le (Q.abs y1) (qn M)) (h2 : Q.Le (Q.abs y2) (qn M))
    (hI : ∀ (s t : Q) (hs : Q.Le (Q.abs s) (qn M)) (ht : Q.Le (Q.abs t) (qn M)), Q.Le y1 s → Q.Le s t → Q.Le t y2 →
      R.Eqv (R.integral hh hs ht) (Ψ (R.ofQ t) + -Ψ (R.ofQ s))) :
    R.HasDerivIQ Ψ h y1 y2 ω := by
  intro k t t' ht htt' ht' hsm
  have hts := abs_between ht (Q.le_trans htt' ht') h1 h2
  have hts' := abs_between (Q.le_trans ht htt') ht' h1 h2
  have hD0 : R.Le (R.ofQ 0) (R.ofQ t' + -R.ofQ t) := R.le_trans (R.le_of_eqv (RE.eqvQ [R.ofQ t]
      (e1 := .const 0)
      (e2 := .add (.var 0) (.neg (.var 0)))
      (by decide +kernel))) (R.add_le_add (R.ofQ_le htt') (R.le_refl _))
  have hDs : R.Le (R.ofQ t' + -R.ofQ t) (R.ofQ (invSucc (ω k))) := R.le_trans (R.le_of_eqv (RE.eqv []
    (e1 := .add (.const t') (.neg (.const t))) (e2 := .const (t' + -t)) fun _ => Q.eqv_refl' _)) (R.ofQ_le hsm)
  have hloc : ∀ q, Q.Le t q → Q.Le q t' → R.Le (R.abs (h (R.ofQ q) + -h (R.ofQ t))) (R.ofQ (invSucc k)) := fun q hq1 hq2 =>
    hh k _ _ (R.abs_ofQ_le (abs_between (Q.le_trans ht hq1) (Q.le_trans hq2 ht') h1 h2)) (R.abs_ofQ_le hts)
      (R.le_trans (abs_sub_between hq1 hq2) hDs)
  have up := R.integral_mono' hh (R.ucOn_constR (h (R.ofQ t) + R.ofQ (invSucc k)) M) hts hts' htt' fun q hq1 hq2 =>
    R.le_trans (R.le_of_eqv (RE.eqvQ [h (R.ofQ q), h (R.ofQ t)] (e1 := .var 0)
      (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1)))) (by decide +kernel)))
      (R.add_le_add (R.le_refl _) (R.le_trans (R.le_abs_self' _) (hloc q hq1 hq2)))
  have lo := R.integral_mono' (R.ucOn_constR (h (R.ofQ t) + -R.ofQ (invSucc k)) M) hh hts hts' htt' fun q hq1 hq2 =>
    R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.le_trans (R.le_abs_self' _)
      (R.le_trans (R.le_of_eqv (R.abs_neg_eqv _)) (hloc q hq1 hq2)))))
      (R.le_of_eqv (RE.eqvQ [h (R.ofQ q), h (R.ofQ t)] (e1 := .add (.var 1) (.neg (.neg (.add (.var 0) (.neg (.var 1))))))
        (e2 := .var 0) (by decide +kernel)))
  have eI := hI t t' hts hts' ht htt' ht'
  have eU := R.integral_constR (h (R.ofQ t) + R.ofQ (invSucc k)) htt' hts hts'
  have eL := R.integral_constR (h (R.ofQ t) + -R.ofQ (invSucc k)) htt' hts hts'
  have up' : R.Le (Ψ (R.ofQ t') + -Ψ (R.ofQ t)) ((h (R.ofQ t) + R.ofQ (invSucc k)) * (R.ofQ t' + -R.ofQ t)) :=
    R.le_trans (R.le_of_eqv (R.eqv_symm eI)) (R.le_trans up (R.le_of_eqv eU))
  have lo' : R.Le ((h (R.ofQ t) + -R.ofQ (invSucc k)) * (R.ofQ t' + -R.ofQ t)) (Ψ (R.ofQ t') + -Ψ (R.ofQ t)) :=
    R.le_trans (R.le_of_eqv (R.eqv_symm eL)) (R.le_trans lo (R.le_of_eqv eI))
  generalize Ψ (R.ofQ t') + -Ψ (R.ofQ t) = X at up' lo'
  generalize h (R.ofQ t) = H at up' lo'
  refine R.le_trans (R.abs_le_of_both' (R.le_trans (R.add_le_add up' (R.le_refl _)) (R.le_of_eqv ?_))
    (R.le_trans (R.neg_le_neg (R.add_le_add lo' (R.le_refl (-(H * (R.ofQ t' + -R.ofQ t)))))) (R.le_of_eqv ?_)))
    (R.le_of_eqv (R.mul_respects (R.eqv_refl _)
      (R.eqv_symm (R.abs_of_nonneg' hD0))))
  · exact (RE.eqvQ [H, R.ofQ t' + -R.ofQ t, R.ofQ (invSucc k)] (e1 := .add (.mul (.add (.var 0) (.var 2)) (.var 1))
        (.neg (.mul (.var 0) (.var 1)))) (e2 := .mul (.var 2) (.var 1)) (by decide +kernel))
  · exact RE.eqvQ [H, R.ofQ t' + -R.ofQ t, R.ofQ (invSucc k)] (e1 := .neg (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 1))
      (.neg (.mul (.var 0) (.var 1))))) (e2 := .mul (.var 2) (.var 1)) (by decide +kernel)

/-- **Integration by parts against `t − b`**: `Ψ' = h` at the rational points of `[y₁, y₂]` gives
  `∫ (t − b) h = (y₂ − b)Ψ(y₂) − (y₁ − b)Ψ(y₁) − ∫ Ψ`. -/
theorem R.integral_lin_ibp {h Ψ : R → R} {M : Nat} {ωΨ ωW ωD : Nat → Nat} {y1 y2 b : Q} {Bc Bu : Nat}
    (hΨ : R.UCOn Ψ M ωΨ) (hW : R.UCOn (fun x => (x + -R.ofQ b) * h x) M ωW) (hy : Q.Le y1 y2)
    (h1 : Q.Le (Q.abs y1) (qn M)) (h2 : Q.Le (Q.abs y2) (qn M)) (hD : R.HasDerivIQ Ψ h y1 y2 ωD)
    (hΨe : ∀ x y, R.Eqv x y → R.Eqv (Ψ x) (Ψ y))
    (hc : ∀ t : Q, Q.Le y1 t → Q.Le t y2 → R.Le (R.abs (R.ofQ t + -R.ofQ b)) (R.ofQ (qn Bc)))
    (hu : ∀ t : Q, Q.Le y1 t → Q.Le t y2 → R.Le (R.abs (h (R.ofQ t))) (R.ofQ (qn Bu))) :
    R.Eqv (R.integral hW h1 h2)
      (((R.ofQ y2 + -R.ofQ b) * Ψ (R.ofQ y2) + -((R.ofQ y1 + -R.ofQ b) * Ψ (R.ofQ y1))) + -R.integral hΨ h1 h2) := by
  have hS := R.ucOn_add hΨ hW
  have e1 := R.integral_eq_of_derivI hS hy (hD.lin_mul hc hu)
    (fun x y e => R.mul_respects (R.add_respects e (R.eqv_refl _)) (hΨe x y e)) h1 h2
  have e2 := R.integral_add_fn hΨ hW hS h1 h2
  generalize R.integral hW h1 h2 = IW at e2 ⊢
  generalize R.integral hΨ h1 h2 = IP at e2 ⊢
  generalize R.integral hS h1 h2 = IS at e1 e2
  generalize (R.ofQ y2 + -R.ofQ b) * Ψ (R.ofQ y2) = A at e1 ⊢
  generalize (R.ofQ y1 + -R.ofQ b) * Ψ (R.ofQ y1) = B at e1 ⊢
  refine R.eqv_trans (RE.eqvQ [IW, IP] (e1 := .var 0) (e2 := .add (.add (.var 1) (.var 0)) (.neg (.var 1)))
    (by decide +kernel)) (R.eqv_trans (R.add_respects (R.eqv_trans (R.eqv_symm e2) e1) (R.eqv_refl _)) (R.eqv_refl _))

/-- **The weighted bound**: with `|Ψ| ≤ δ`, `|∫_{y₁}^{y₂} (t − b) h| ≤ |y₂ − b| δ + |y₁ − b| δ + δ |y₂ − y₁|`. -/
theorem R.integral_lin_weight_bd {h Ψ : R → R} {M : Nat} {ωΨ ωW ωD : Nat → Nat} {y1 y2 b : Q} {Bc Bu : Nat}
    (hΨ : R.UCOn Ψ M ωΨ) (hW : R.UCOn (fun x => (x + -R.ofQ b) * h x) M ωW) (hy : Q.Le y1 y2)
    (h1 : Q.Le (Q.abs y1) (qn M)) (h2 : Q.Le (Q.abs y2) (qn M)) (hD : R.HasDerivIQ Ψ h y1 y2 ωD)
    (hΨe : ∀ x y, R.Eqv x y → R.Eqv (Ψ x) (Ψ y))
    (hc : ∀ t : Q, Q.Le y1 t → Q.Le t y2 → R.Le (R.abs (R.ofQ t + -R.ofQ b)) (R.ofQ (qn Bc)))
    (hu : ∀ t : Q, Q.Le y1 t → Q.Le t y2 → R.Le (R.abs (h (R.ofQ t))) (R.ofQ (qn Bu)))
    {δ : R} (hδ : R.Le (R.ofQ 0) δ) (hΨB : ∀ x, R.Le (R.abs (Ψ x)) δ) :
    R.Le (R.abs (R.integral hW h1 h2))
      ((R.abs (R.ofQ y2 + -R.ofQ b) * δ + R.abs (R.ofQ y1 + -R.ofQ b) * δ) + δ * R.ofQ (Q.abs (y2 - y1))) := by
  refine R.le_of_eqv_of_le (R.abs_respects (R.integral_lin_ibp hΨ hW hy h1 h2 hD hΨe hc hu))
    (R.le_trans (R.abs_add_le _ _) (R.add_le_add (R.le_trans (R.abs_add_le _ _) (R.add_le_add ?_ ?_)) ?_))
  · exact R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (R.mul_le_mul_left (R.abs_nonneg _) (hΨB _))
  · exact R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_neg_eqv _) (R.abs_mul_eqv _ _)))
      (R.mul_le_mul_left (R.abs_nonneg _) (hΨB _))
  · exact R.le_trans (R.le_of_eqv (R.abs_neg_eqv _)) (R.integral_abs_le_R hΨ hδ (fun y _ => hΨB y) h1 h2)

end C

end TDLean.PureReal
