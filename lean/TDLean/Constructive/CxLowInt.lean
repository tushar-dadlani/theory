/-
  TDLean.Constructive.CxLowInt -- **L4b (Selberg): the lower bound for `∫|Re F_K|`**.

  `|Re f|`, `|Im f|` and `‖f‖` inherit the modulus of `f` (`Cx.uci_absre`, `Cx.uci_absim`, `Cx.uci_nrm`); in the `ℓ¹` norm
  **`‖∫ₚ^q g‖ ≤ ∫ₚ^q ‖g‖`** (`Cx.norm_int_le`). With the pointwise bound of W541 and the first moment of W540:
  **`∫ₚ^q |Re F_K| ≥ c·(x₀y₀²(q−p) − 8Σ|x|(Σ|y|)²) − ε(q−p)`** (`Cx.low_int`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLowPt
import TDLean.Constructive.CxFE1
import TDLean.Constructive.CxIntChain
import TDLean.Constructive.CxHardyPos

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem uci_absre {f : R → Cx} {M : Nat} {ω : Nat → Nat} (h : UCI f M ω) : UCI (fun t => ofR (R.abs (f t).re)) M ω :=
  fun k x y hx hy hxy => by
    have E : R.Eqv (norm (ofR (R.abs (f x).re) + -ofR (R.abs (f y).re))) (R.abs (R.abs (f x).re + -R.abs (f y).re)) :=
      R.eqv_trans (norm_respects (show Eqv (ofR (R.abs (f x).re) + -ofR (R.abs (f y).re)) (ofR (R.abs (f x).re + -R.abs (f y).re)) from
        ⟨R.eqv_refl _, RE.eqv [] (e1 := .add (.const 0) (.neg (.const 0))) (e2 := .const 0) fun _ => by qfm⟩)) (norm_ofR _)
    exact R.le_trans (R.le_of_eqv E) (R.le_trans (R.abs_abs_sub _ _) (R.le_trans (abs_re_le (f x + -f y)) (h k x y hx hy hxy)))

theorem uci_absim {f : R → Cx} {M : Nat} {ω : Nat → Nat} (h : UCI f M ω) : UCI (fun t => ofR (R.abs (f t).im)) M ω :=
  fun k x y hx hy hxy => by
    have E : R.Eqv (norm (ofR (R.abs (f x).im) + -ofR (R.abs (f y).im))) (R.abs (R.abs (f x).im + -R.abs (f y).im)) :=
      R.eqv_trans (norm_respects (show Eqv (ofR (R.abs (f x).im) + -ofR (R.abs (f y).im)) (ofR (R.abs (f x).im + -R.abs (f y).im)) from
        ⟨R.eqv_refl _, RE.eqv [] (e1 := .add (.const 0) (.neg (.const 0))) (e2 := .const 0) fun _ => by qfm⟩)) (norm_ofR _)
    exact R.le_trans (R.le_of_eqv E) (R.le_trans (R.abs_abs_sub _ _) (R.le_trans (abs_im_le (f x + -f y)) (h k x y hx hy hxy)))

theorem norm_abs_sub (a b : Cx) : R.Le (R.abs (norm a + -norm b)) (norm (a + -b)) := by
  show R.Le (R.abs ((R.abs a.re + R.abs a.im) + -(R.abs b.re + R.abs b.im))) (R.abs (a + -b).re + R.abs (a + -b).im)
  refine R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [R.abs a.re, R.abs a.im, R.abs b.re, R.abs b.im]
    (e1 := .add (.add (.var 0) (.var 1)) (.neg (.add (.var 2) (.var 3))))
    (e2 := .add (.add (.var 0) (.neg (.var 2))) (.add (.var 1) (.neg (.var 3)))) fun _ => by qfm)))
    (R.le_trans (R.abs_add_le _ _) (R.add_le_add (R.abs_abs_sub _ _) (R.abs_abs_sub _ _)))

theorem uci_nrm {f : R → Cx} {M : Nat} {ω : Nat → Nat} (h : UCI f M ω) : UCI (fun t => ofR (norm (f t))) M ω :=
  fun k x y hx hy hxy => by
    have E : R.Eqv (norm (ofR (norm (f x)) + -ofR (norm (f y)))) (R.abs (norm (f x) + -norm (f y))) :=
      R.eqv_trans (norm_respects (show Eqv (ofR (norm (f x)) + -ofR (norm (f y))) (ofR (norm (f x) + -norm (f y))) from
        ⟨R.eqv_refl _, RE.eqv [] (e1 := .add (.const 0) (.neg (.const 0))) (e2 := .const 0) fun _ => by qfm⟩)) (norm_ofR _)
    exact R.le_trans (R.le_of_eqv E) (R.le_trans (norm_abs_sub _ _) (h k x y hx hy hxy))

/-- `‖b‖ − ‖a − b‖ ≤ ‖a‖`. -/
theorem nrm_lb (a b : Cx) : R.Le (norm b + -norm (a + -b)) (norm a) := by
  have h : R.Le (norm b) (norm a + norm (a + -b)) := by
    refine R.le_trans (R.le_of_eqv (norm_respects (show Eqv b (a + -(a + -b)) from ⟨RE.eqv [a.re, b.re]
      (e1 := .var 1) (e2 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1))))) fun _ => by qfm, RE.eqv [a.im, b.im]
      (e1 := .var 1) (e2 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1))))) fun _ => by qfm⟩)))
      (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_refl _) (R.le_of_eqv (norm_neg _))))
  refine R.le_trans (R.add_le_add h (R.le_refl _)) (R.le_of_eqv ?_)
  exact RE.eqv [norm a, norm (a + -b)] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 1))) (e2 := .var 0) fun _ => by qfm

theorem nrm_split (z : Cx) : Eqv (ofR (R.abs z.re) + ofR (R.abs z.im)) (ofR (norm z)) :=
  ⟨R.eqv_refl _, RE.eqv [] (e1 := .add (.const 0) (.const 0)) (e2 := .const 0) fun _ => by qfm⟩

/-- **`‖∫ₚ^q g‖ ≤ ∫ₚ^q ‖g‖`** (`ℓ¹` norm). -/
theorem norm_int_le {g : R → Cx} {M : Nat} {ω ω' : Nat → Nat} (hg : UCI g M ω) (hn : UCI (fun t => ofR (norm (g t))) M ω')
    (hM : 1 ≤ M) {p q : Q} (hp : Q.Le (Q.abs p) (mq M)) (hq : Q.Le (Q.abs q) (mq M)) (hpq : Q.Le p q) :
    R.Le (norm (intI g hg hp hq)) (intI _ hn hp hq).re := by
  have hr := uci_absre hg
  have hi := uci_absim hg
  -- the real part
  have r1 : R.Le (intI g hg hp hq).re (intI _ hr hp hq).re :=
    intI_re_mono' hg hr hM hp hq hpq fun y _ _ => R.le_abs_self' _
  have r2 : R.Le (-(intI g hg hp hq).re) (intI _ hr hp hq).re := by
    have e := intI_neg hg (uci_neg hg) hp hq
    refine R.le_trans (R.le_of_eqv (R.eqv_symm e.1)) (intI_re_mono' (uci_neg hg) hr hM hp hq hpq fun y _ _ => ?_)
    exact R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.abs_neg_eqv _))
  -- the imaginary part, as the real part of `−i·g`
  have hc := uci_cmul (⟨R.ofQ 0, -R.ofQ 1⟩ : Cx) hg
  have ec := intI_cmul (⟨R.ofQ 0, -R.ofQ 1⟩ : Cx) hg hc hp hq
  have reI : ∀ z : Cx, R.Eqv ((⟨R.ofQ 0, -R.ofQ 1⟩ : Cx) * z).re z.im := fun z =>
    RE.eqv [z.re, z.im] (e1 := .add (.mul (.const 0) (.var 0)) (.neg (.mul (.neg (.const 1)) (.var 1)))) (e2 := .var 1) fun _ => by qfm
  have e1 : R.Eqv (intI g hg hp hq).im (intI _ hc hp hq).re := R.eqv_trans (R.eqv_symm (reI _)) (R.eqv_symm ec.1)
  have i1 : R.Le (intI g hg hp hq).im (intI _ hi hp hq).re := by
    refine R.le_trans (R.le_of_eqv e1) ?_
    exact intI_re_mono' hc hi hM hp hq hpq fun y _ _ => R.le_trans (R.le_of_eqv (reI _)) (R.le_abs_self' _)
  have i2 : R.Le (-(intI g hg hp hq).im) (intI _ hi hp hq).re := by
    have en := intI_neg hc (uci_neg hc) hp hq
    have e0 : R.Eqv (-(intI g hg hp hq).im) (intI _ (uci_neg hc) hp hq).re :=
      R.eqv_trans (R.neg_respects e1) (R.eqv_symm en.1)
    refine R.le_trans (R.le_of_eqv e0) (intI_re_mono' (uci_neg hc) hi hM hp hq hpq fun y _ _ => ?_)
    exact R.le_trans (R.neg_respects (reI _) |> R.le_of_eqv) (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.abs_neg_eqv _)))
  have es : Eqv (intI _ hn hp hq) (intI _ hr hp hq + intI _ hi hp hq) :=
    eqv_trans (intI_congr hn (uci_add hr hi) hp hq hp hq fun t => eqv_symm (nrm_split (g t))) (intI_add hr hi (uci_add hr hi) hp hq)
  show R.Le (R.abs (intI g hg hp hq).re + R.abs (intI g hg hp hq).im) _
  exact R.le_trans (R.add_le_add (R.abs_le_of_both r1 r2) (R.abs_le_of_both i1 i2)) (R.le_of_eqv (R.eqv_symm es.1))

/-- **The lower bound for `∫|Re F_K|`**: `∫ₚ^q |Re F_K| ≥ c(x₀y₀²(q−p) − 8Σ|x|(Σ|y|)²) − ε(q−p)`. -/
theorem low_int {FK : R → Cx} {M : Nat} {ωF : Nat → Nat} (hF : UCI FK M ωF) (hM : 1 ≤ M) (x y : Nat → R) (N0 N : Nat) {p q : Q}
    (hp : Q.Le (Q.abs p) (mq M)) (hq : Q.Le (Q.abs q) (mq M)) (hpq : Q.Le p q) {c e : R} (hc : R.Le (R.ofQ 0) c)
    (hpt : ∀ t, R.Le (R.ofQ p) t → R.Le t (R.ofQ q) → R.Le (c * norm (G3 x y N0 N t) + -e) (R.abs (FK t).re)) :
    R.Le (c * (x 0 * (y 0 * y 0) * (R.ofQ q + -R.ofQ p) + -(R.ofQ (mq 8) * (R.sumR (fun n => R.abs (x n)) N0 *
        (R.sumR (fun a => R.abs (y a)) N * R.sumR (fun a => R.abs (y a)) N)))) + -(e * (R.ofQ q + -R.ofQ p)))
      (intI _ (uci_absre hF) hp hq).re := by
  have hG := uci_G3 x y N0 N hM
  have hn := uci_nrm hG
  have hcn := uci_cmul (ofR c) hn
  have hk := uciC (ofR e) M
  have hL := uci_add hcn (uci_neg hk)
  -- the pointwise comparison
  have hmono := intI_re_mono' hL (uci_absre hF) hM hp hq hpq fun t h1 h2 => by
    refine R.le_trans (R.le_of_eqv ?_) (hpt t h1 h2)
    exact RE.eqv [c, norm (G3 x y N0 N t), e] (e1 := .add (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.const 0)))) (.neg (.var 2)))
      (e2 := .add (.mul (.var 0) (.var 1)) (.neg (.var 2))) fun _ => by qfm
  refine R.le_trans ?_ hmono
  -- linearity
  have eL : Eqv (intI _ hL hp hq) (ofR c * intI _ hn hp hq + -(ofR e * ofR (R.ofQ q + -R.ofQ p))) :=
    eqv_trans (intI_add hcn (uci_neg hk) hL hp hq) (add_respects (intI_cmul _ hn hcn hp hq)
      (eqv_trans (intI_neg hk (uci_neg hk) hp hq) (neg_respects (intI_const _ hM hp hq))))
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm eL.1))
  -- the first moment
  have hfm := fmom_bd x y N0 N hM hp hq
  have hni := norm_int_le hG hn hM hp hq hpq
  have hD : R.Le (x 0 * (y 0 * y 0) * (R.ofQ q + -R.ofQ p)) (norm (ofR (x 0 * (y 0 * y 0)) * ofR (R.ofQ q + -R.ofQ p))) :=
    R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.eqv_symm (R.eqv_trans (norm_ofR_mul _ _) (R.eqv_trans
      (R.mul_respects (R.eqv_refl _) (norm_ofR _)) (R.eqv_symm (R.abs_mul_eqv _ _))))))
  have hlow : R.Le (x 0 * (y 0 * y 0) * (R.ofQ q + -R.ofQ p) + -(R.ofQ (mq 8) * (R.sumR (fun n => R.abs (x n)) N0 *
      (R.sumR (fun a => R.abs (y a)) N * R.sumR (fun a => R.abs (y a)) N)))) (intI _ hn hp hq).re := by
    refine R.le_trans (R.add_le_add hD (R.neg_le_neg hfm)) (R.le_trans ?_ hni)
    exact nrm_lb _ _
  refine R.le_trans (R.add_le_add (R.mul_le_mul_left' hc hlow) (R.le_refl _)) (R.le_of_eqv ?_)
  exact RE.eqv [c, (intI _ hn hp hq).re, (intI _ hn hp hq).im, e, R.ofQ q + -R.ofQ p]
    (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 3) (.var 4))))
    (e2 := .add (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.var 2))))
      (.neg (.add (.mul (.var 3) (.var 4)) (.neg (.mul (.const 0) (.const 0)))))) fun _ => by qfm

end Cx

end TDLean.Constructive
