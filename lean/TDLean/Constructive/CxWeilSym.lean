/-
  TDLean.Constructive.CxWeilSym -- **the explicit formula, step 1: the symmetry of the contour** (Move 7, stage 3; W860).

  * `Cx.tfS_even`, `Cx.tfH_even`: `f̂(−z) = f̂(z)` (the odd coefficients vanish), so `h(−z) = h(z)`;
  * `Cx.tfW_refl`: the weight in `ξ`'s variable is symmetric, `tfW(1/2 − w) = tfW(w)`;
  * `Cx.wFh_odd`: the integrand `F = tfW·ξ′·kern(ξ)` of `∮ h ξ′/ξ` is odd about `w = 1/4`: `F(1/2 − w) = −F(w)`
    (`ξ(1/2 − w) = ξ(w)`, `ξ′(1/2 − w) = −ξ′(w)`);
  * **`Cx.rint_odd`**: for any `F` odd about `1/4` and a rectangle symmetric about `Re w = 1/4` and the real axis,
    `∮_{∂r} F = 2·(bottom + right)`: the top side is minus the bottom, the left side minus the right;
  * **`Cx.windh_sym`**: so `∮_{∂r} tfW ξ′/ξ = 2·(∫_{bottom} + ∫_{right})`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxSplineFT
import TDLean.Constructive.CxEFJoin1
import TDLean.Constructive.CxSubst
import TDLean.Constructive.CxXiSym

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Evenness of `h` -/

theorem tfa_odd : ∀ k, Q.Eqv (tfa (2 * k + 1)) 0
  | 0 => by decide
  | k + 1 => by
    show Q.Eqv (-(tfa (2 * k + 1) * (invSucc (2 * k + 1 + 2) * invSucc (2 * k + 1 + 3)))) 0
    have ih := tfa_odd k
    generalize tfa (2 * k + 1) = a at ih ⊢
    generalize invSucc (2 * k + 1 + 2) * invSucc (2 * k + 1 + 3) = b
    unfold Q.Eqv at ih ⊢
    simp only [neg_num, mul_num, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at ih ⊢
    simp only [Int.zero_mul, Int.natCast_one, Int.mul_one, Int.cast_ofNat_Int] at ih ⊢
    rw [ih]; simp only [Int.zero_mul, Int.neg_zero]

theorem pow_m1 : ∀ k, Eqv (pow (ofR (R.ofQ (-1))) (2 * k)) (ofR (R.ofQ 1)) ∧
    Eqv (pow (ofR (R.ofQ (-1))) (2 * k + 1)) (ofR (R.ofQ (-1)))
  | 0 => ⟨eqv_refl _, CE.eqv [] (e1 := .mul (.const 1) (.const (-1))) (e2 := .const (-1)) (fun v => by
      simp only [CE.ri, RE.ev]; decide) (fun v => by simp only [CE.ri, RE.ev]; decide)⟩
  | k + 1 => by
    have ih := (pow_m1 k).2
    have h0 : Eqv (pow (ofR (R.ofQ (-1))) (2 * (k + 1))) (pow (ofR (R.ofQ (-1))) (2 * k + 1) * ofR (R.ofQ (-1))) := by
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega]; exact eqv_refl _
    have e0 : Eqv (pow (ofR (R.ofQ (-1))) (2 * (k + 1))) (ofR (R.ofQ 1)) :=
      eqv_trans h0 (eqv_trans (mul_respects ih (eqv_refl _)) (CE.eqv [] (e1 := .mul (.const (-1)) (.const (-1)))
        (e2 := .const 1) (fun v => by simp only [CE.ri, RE.ev]; decide) (fun v => by simp only [CE.ri, RE.ev]; decide)))
    refine ⟨e0, ?_⟩
    show Eqv (pow (ofR (R.ofQ (-1))) (2 * (k + 1)) * ofR (R.ofQ (-1))) _
    exact eqv_trans (mul_respects e0 (eqv_refl _)) (CE.eqv [] (e1 := .mul (.const 1) (.const (-1))) (e2 := .const (-1))
      (fun v => by simp only [CE.ri, RE.ev]; decide) (fun v => by simp only [CE.ri, RE.ev]; decide))

theorem nat_parity : ∀ n : Nat, ∃ k, n = 2 * k ∨ n = 2 * k + 1
  | 0 => ⟨0, Or.inl rfl⟩
  | n + 1 => by
    obtain ⟨k, h | h⟩ := nat_parity n
    · exact ⟨k, Or.inr (by omega)⟩
    · exact ⟨k + 1, Or.inl (by omega)⟩

theorem tfc_sign (n : Nat) : Eqv (tfc n * pow (ofR (R.ofQ (-1))) n) (tfc n) := by
  obtain ⟨k, h | h⟩ := nat_parity n
  · subst h; exact eqv_trans (mul_respects (eqv_refl _) (pow_m1 k).1) (mul_one _)
  · subst h
    have z : Eqv (tfc (2 * k + 1)) (ofR (R.ofQ 0)) := ⟨R.ofQ_eqv (tfa_odd k), R.eqv_refl _⟩
    exact eqv_trans (mul_respects z (eqv_refl _)) (eqv_trans (fc5 _) (eqv_symm z))

theorem norm_m1 : R.Le (norm (ofR (R.ofQ (-1)))) (R.ofQ (mq 1)) :=
  R.le_of_eqv (RE.eqv [] (e1 := .add (.abs (.const (-1))) (.abs (.const 0))) (e2 := .const (mq 1)) fun v => by
    simp only [RE.ev]; decide)

/-- **`f̂(−z) = f̂(z)`.** -/
theorem tfS_even (z : Cx) : Eqv (tfS (-z)) (tfS z) := by
  have e : Eqv (-z) (ofR (R.ofQ (-1)) * z) := CE.eqv [z] (e1 := .neg (.var 0)) (e2 := .mul (.const (-1)) (.var 0))
    (fun v => by cering) (fun v => by cering)
  exact eqv_trans (tfEnt.eF e) (eqv_trans (psum_scale tfa_exp norm_m1 z) (psum_coeff _ _ tfc_sign z))

/-- **`h(−z) = h(z)`.** -/
theorem tfH_even (z : Cx) : Eqv (tfH (-z)) (tfH z) := mul_respects (tfS_even z) (tfS_even z)

theorem tfW_refl_alg (z : Cx) : Eqv (wC * (hf + -z) + wD) (-(wC * z + wD)) :=
  ⟨RE.eqv [z.re, z.im] (e1 := .add (.add (.mul (.const 0) (.add (.const (invSucc 1)) (.neg (.var 0))))
      (.neg (.mul (.const (-mq 2)) (.add (.const 0) (.neg (.var 1)))))) (.const 0))
      (e2 := .neg (.add (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.const (-mq 2)) (.var 1)))) (.const 0))) fun v => by qrc,
    RE.eqv [z.re, z.im] (e1 := .add (.add (.mul (.const 0) (.add (.const 0) (.neg (.var 1))))
      (.mul (.const (-mq 2)) (.add (.const (invSucc 1)) (.neg (.var 0))))) (.const (invSucc 1)))
      (e2 := .neg (.add (.add (.mul (.const 0) (.var 1)) (.mul (.const (-mq 2)) (.var 0))) (.const (invSucc 1)))) fun v => by qrc⟩

/-- **`tfW(1/2 − w) = tfW(w)`.** -/
theorem tfW_refl (z : Cx) : Eqv (tfW (hf + -z)) (tfW z) :=
  eqv_trans (tfHEnt.eF (tfW_refl_alg z)) (tfH_even _)

/-- **The integrand of `∮ tfW ξ′/ξ` is odd about `1/4`.** -/
theorem wFh_odd (m : Nat) (z : Cx) : Eqv (wFh tfW Xi Xid m (hf + -z)) (-wFh tfW Xi Xid m z) := by
  show Eqv (tfW (hf + -z) * (Xid (hf + -z) * kern 0 0 m (Xi (hf + -z)))) (-(tfW z * (Xid z * kern 0 0 m (Xi z))))
  refine eqv_trans (mul_respects (tfW_refl z) (mul_respects (Xid_symm z) (kern_respects 0 0 m (Xi_symm z)))) ?_
  exact CE.eqv [tfW z, Xid z, kern 0 0 m (Xi z)] (e1 := .mul (.var 0) (.mul (.neg (.var 1)) (.var 2)))
    (e2 := .neg (.mul (.var 0) (.mul (.var 1) (.var 2)))) (fun v => by cering) (fun v => by cering)

/-! ## Odd functions on symmetric rectangles -/

theorem uci_reflc {g : R → Cx} {M : Nat} {ω : Nat → Nat} (c : Q) (hc : Q.Le (Q.abs c) (mq 1)) (hg : UCI g (M + 1) ω) :
    UCI (fun x => g (R.ofQ c + -x)) M ω := by
  intro k x y hx hy h
  have bx : ∀ t : R, R.Le (R.abs t) (R.ofQ (mq M)) → R.Le (R.abs (R.ofQ c + -t)) (R.ofQ (mq (M + 1))) := fun t ht =>
    R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add (R.abs_ofQ_le hc) (R.le_of_eqv_of_le (R.abs_neg_eqv t) ht))
      (R.le_trans (R.le_of_eqv (mq_add _ _)) (R.ofQ_le (mq_le_of (by omega)))))
  refine hg k _ _ (bx x hx) (bx y hy) (R.le_of_eqv_of_le (R.eqv_trans (R.abs_respects (RE.eqv [x, y, R.ofQ c]
    (e1 := .add (.add (.var 2) (.neg (.var 0))) (.neg (.add (.var 2) (.neg (.var 1))))) (e2 := .neg (.add (.var 0) (.neg (.var 1))))
    fun v => by qrc)) (R.abs_neg_eqv _)) h)

theorem wsub_le {c a b : Q} (h : Q.Le a b) : Q.Le (c - b) (c - a) := Q.add_le_add (Q.le_refl c) (Q.neg_le_neg' h)

theorem negneg_c (a : Cx) : Eqv (- -a) a :=
  CE.eqv [a] (e1 := .neg (.neg (.var 0))) (e2 := .var 0) (fun v => by cering) (fun v => by cering)

/-- `1/2` as a rational. -/
abbrev hfQ : Q := invSucc 1

section Odd
variable {F : Cx → Cx} (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b)) (hodd : ∀ z, Eqv (F (hf + -z)) (-F z))
  {r : Rct} (hxs : Q.Eqv (hfQ - r.x2) r.x1) (hxs' : Q.Eqv (hfQ - r.x1) r.x2) (hys : Q.Eqv (0 - r.y2) r.y1)
  (hys' : Q.Eqv (0 - r.y1) r.y2) {ω : Nat → Nat} (hF : UCS r.In F ω) {M : Nat} (hM : r.Bd M)

theorem hfQ_abs : Q.Le (Q.abs hfQ) (mq 1) := by unfold Q.Le Q.abs mq ofInt hfQ invSucc; decide

theorem refl_pt (q y : Q) {y' : Q} (hy : Q.Eqv (0 - y) y') : Eqv (hf + -(⟨R.ofQ q, R.ofQ y⟩ : Cx)) ⟨R.ofQ hfQ + -R.ofQ q, R.ofQ y'⟩ :=
  ⟨RE.eqv [R.ofQ q] (e1 := .add (.const hfQ) (.neg (.var 0))) (e2 := .add (.const hfQ) (.neg (.var 0))) fun v => by qrc,
    R.eqv_trans (RE.eqv [] (e1 := .add (.const 0) (.neg (.const y))) (e2 := .const (0 - y)) fun v => by
      simp only [RE.ev, Q.sub_def]; exact Q.eqv_refl _) (R.ofQ_eqv hy)⟩

include hFe hodd hxs hxs' hys hys' in
/-- **`∮` of an odd function over a symmetric rectangle**: `= 2·(bottom + right)`. -/
theorem rint_odd :
    Eqv (rint F r hF hM)
      ((intI (fun t => F (hp r.y1 r.x1 r.x2 t)) (hp_uci hF (Q.le_refl _) (Q.le_of_lt r.hy) M) hM.x1 hM.x2 +
        intI (fun t => F (vp r.x2 r.y1 r.y2 t) * cI) (vp_uci hF (Q.le_of_lt r.hx) (Q.le_refl _) M) hM.y1 hM.y2) +
       (intI (fun t => F (hp r.y1 r.x1 r.x2 t)) (hp_uci hF (Q.le_refl _) (Q.le_of_lt r.hy) M) hM.x1 hM.x2 +
        intI (fun t => F (vp r.x2 r.y1 r.y2 t) * cI) (vp_uci hF (Q.le_of_lt r.hx) (Q.le_refl _) M) hM.y1 hM.y2)) := by
  have hxab : Q.Le r.x1 r.x2 := Q.le_of_lt r.hx
  have hyab : Q.Le r.y1 r.y2 := Q.le_of_lt r.hy
  -- the top side
  have uB1 := hp_uci hF (Q.le_refl _) hyab (M + 1)
  have uB := hp_uci hF (Q.le_refl _) hyab M
  have uT := hp_uci hF hyab (Q.le_refl _) M
  have uBr := uci_reflc hfQ hfQ_abs uB1
  have geB : ∀ x y : R, R.Eqv x y → Eqv (F (hp r.y1 r.x1 r.x2 x)) (F (hp r.y1 r.x1 r.x2 y)) := fun x y h => hFe (hp_resp _ _ _ h)
  have a1 : Q.Le (Q.abs (hfQ - r.x2)) (mq (M + 1)) := Q.le_trans (Q.le_of_eqv (Q.abs_respects hxs))
    (Q.le_trans hM.x1 (mq_le_of (Nat.le_succ _)))
  have b1 : Q.Le (Q.abs (hfQ - r.x1)) (mq (M + 1)) := Q.le_trans (Q.le_of_eqv (Q.abs_respects hxs'))
    (Q.le_trans hM.x2 (mq_le_of (Nat.le_succ _)))
  have rT := intI_refl hfQ uB1 uBr geB hxab hM.x1 hM.x2 a1 b1
  have eT := intI_endpoints uB1 uB geB hxs hxs' a1 b1 hM.x1 hM.x2
  have cT : Eqv (intI (fun t => F (hp r.y2 r.x1 r.x2 t)) uT hM.x1 hM.x2)
      (intI (fun x => -F (hp r.y1 r.x1 r.x2 (R.ofQ hfQ + -x))) (uci_neg uBr) hM.x1 hM.x2) := by
    refine intI_congr_on uT (uci_neg uBr) hM.x1 hM.x2 hM.x1 hM.x2 hxab fun q h0 h1 => ?_
    have hq' : Q.Le r.x1 (hfQ - q) ∧ Q.Le (hfQ - q) r.x2 := by
      constructor
      · exact Q.le_of_eqv_of_le hxs (wsub_le h1)
      · exact Q.le_of_le_of_eqv (wsub_le h0) hxs'
    have p1 : Eqv (hp r.y2 r.x1 r.x2 (R.ofQ q)) ⟨R.ofQ q, R.ofQ r.y2⟩ := ⟨clamp_self h0 h1, R.eqv_refl _⟩
    have p2 : Eqv (hp r.y1 r.x1 r.x2 (R.ofQ hfQ + -R.ofQ q)) (hf + -(⟨R.ofQ q, R.ofQ r.y2⟩ : Cx)) := by
      refine eqv_symm (eqv_trans (refl_pt q r.y2 hys) ⟨?_, R.eqv_refl _⟩)
      show R.Eqv (R.ofQ hfQ + -R.ofQ q) (R.clampQ r.x1 r.x2 (R.ofQ hfQ + -R.ofQ q))
      refine R.eqv_symm (R.eqv_trans (R.clampQ_respects _ _ (RE.eqv [] (e1 := .add (.const hfQ) (.neg (.const q)))
        (e2 := .const (hfQ - q)) fun v => by simp only [RE.ev, Q.sub_def]; exact Q.eqv_refl _)) (R.eqv_trans
          (clamp_self hq'.1 hq'.2) (RE.eqv [] (e1 := .const (hfQ - q)) (e2 := .add (.const hfQ) (.neg (.const q)))
            fun v => by simp only [RE.ev, Q.sub_def]; exact Q.eqv_refl _)))
    exact eqv_trans (hFe p1) (eqv_trans (eqv_symm (negneg_c _)) (neg_respects (eqv_trans (eqv_symm (hodd _))
      (hFe (eqv_symm p2)))))
  have hT : Eqv (intI (fun t => F (hp r.y2 r.x1 r.x2 t)) uT hM.x1 hM.x2)
      (-intI (fun t => F (hp r.y1 r.x1 r.x2 t)) uB hM.x1 hM.x2) :=
    eqv_trans cT (eqv_trans (intI_neg uBr (uci_neg uBr) hM.x1 hM.x2) (neg_respects (eqv_trans rT eT)))
  -- the left side
  have uR1 := vp_uci hF (Q.le_of_lt r.hx) (Q.le_refl _) (M + 1)
  have uR := vp_uci hF (Q.le_of_lt r.hx) (Q.le_refl _) M
  have uL := vp_uci hF (Q.le_refl _) (Q.le_of_lt r.hx) M
  have uRr := uci_reflc 0 (zero_abs_le 1) uR1
  have geR : ∀ x y : R, R.Eqv x y → Eqv (F (vp r.x2 r.y1 r.y2 x) * cI) (F (vp r.x2 r.y1 r.y2 y) * cI) :=
    fun x y h => mul_respects (hFe (vp_resp _ _ _ h)) (eqv_refl _)
  have a2 : Q.Le (Q.abs (0 - r.y2)) (mq (M + 1)) := Q.le_trans (Q.le_of_eqv (Q.abs_respects hys))
    (Q.le_trans hM.y1 (mq_le_of (Nat.le_succ _)))
  have b2 : Q.Le (Q.abs (0 - r.y1)) (mq (M + 1)) := Q.le_trans (Q.le_of_eqv (Q.abs_respects hys'))
    (Q.le_trans hM.y2 (mq_le_of (Nat.le_succ _)))
  have rL := intI_refl 0 uR1 uRr geR hyab hM.y1 hM.y2 a2 b2
  have eL := intI_endpoints uR1 uR geR hys hys' a2 b2 hM.y1 hM.y2
  have cL : Eqv (intI (fun t => F (vp r.x1 r.y1 r.y2 t) * cI) uL hM.y1 hM.y2)
      (intI (fun x => -(F (vp r.x2 r.y1 r.y2 (R.ofQ 0 + -x)) * cI)) (uci_neg uRr) hM.y1 hM.y2) := by
    refine intI_congr_on uL (uci_neg uRr) hM.y1 hM.y2 hM.y1 hM.y2 hyab fun q h0 h1 => ?_
    have hq' : Q.Le r.y1 (0 - q) ∧ Q.Le (0 - q) r.y2 := by
      constructor
      · exact Q.le_of_eqv_of_le hys (wsub_le h1)
      · exact Q.le_of_le_of_eqv (wsub_le h0) hys'
    have p1 : Eqv (vp r.x1 r.y1 r.y2 (R.ofQ q)) ⟨R.ofQ r.x1, R.ofQ q⟩ := ⟨R.eqv_refl _, clamp_self h0 h1⟩
    have p2 : Eqv (vp r.x2 r.y1 r.y2 (R.ofQ 0 + -R.ofQ q)) (hf + -(⟨R.ofQ r.x1, R.ofQ q⟩ : Cx)) := by
      refine ⟨?_, ?_⟩
      · show R.Eqv (R.ofQ r.x2) (R.ofQ hfQ + -R.ofQ r.x1)
        exact R.eqv_trans (R.ofQ_eqv (Q.eqv_symm hxs')) (RE.eqv [] (e1 := .const (hfQ - r.x1))
          (e2 := .add (.const hfQ) (.neg (.const r.x1))) fun v => by simp only [RE.ev, Q.sub_def]; exact Q.eqv_refl _)
      · show R.Eqv (R.clampQ r.y1 r.y2 (R.ofQ 0 + -R.ofQ q)) (R.ofQ 0 + -R.ofQ q)
        refine R.eqv_trans (R.clampQ_respects _ _ (RE.eqv [] (e1 := .add (.const 0) (.neg (.const q)))
          (e2 := .const (0 - q)) fun v => by simp only [RE.ev, Q.sub_def]; exact Q.eqv_refl _)) (R.eqv_trans
            (clamp_self hq'.1 hq'.2) (RE.eqv [] (e1 := .const (0 - q)) (e2 := .add (.const 0) (.neg (.const q)))
              fun v => by simp only [RE.ev, Q.sub_def]; exact Q.eqv_refl _))
    refine eqv_trans (mul_respects (hFe p1) (eqv_refl cI)) ?_
    refine eqv_trans (mul_respects (eqv_trans (eqv_symm (negneg_c _)) (neg_respects (eqv_trans (eqv_symm (hodd _))
      (hFe (eqv_symm p2))))) (eqv_refl cI)) ?_
    exact CE.eqv [F (vp r.x2 r.y1 r.y2 (R.ofQ 0 + -R.ofQ q)), cI] (e1 := .mul (.neg (.var 0)) (.var 1))
      (e2 := .neg (.mul (.var 0) (.var 1))) (fun v => by cering) (fun v => by cering)
  have hL : Eqv (intI (fun t => F (vp r.x1 r.y1 r.y2 t) * cI) uL hM.y1 hM.y2)
      (-intI (fun t => F (vp r.x2 r.y1 r.y2 t) * cI) uR hM.y1 hM.y2) :=
    eqv_trans cL (eqv_trans (intI_neg uRr (uci_neg uRr) hM.y1 hM.y2) (neg_respects (eqv_trans rL eL)))
  unfold rint
  refine eqv_trans (add_respects (add_respects (eqv_refl _) (neg_respects hT)) (neg_respects hL)) ?_
  exact CE.eqv [intI (fun t => F (hp r.y1 r.x1 r.x2 t)) uB hM.x1 hM.x2, intI (fun t => F (vp r.x2 r.y1 r.y2 t) * cI) uR hM.y1 hM.y2]
    (e1 := .add (.add (.add (.var 0) (.var 1)) (.neg (.neg (.var 0)))) (.neg (.neg (.var 1))))
    (e2 := .add (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1))) (fun v => by cering) (fun v => by cering)

end Odd

/-- **`∮_{∂r} tfW ξ′/ξ = 2·(bottom + right)`** on a rectangle symmetric about `Re w = 1/4` and the real axis. -/
theorem windh_sym {r : Rct} (hxs : Q.Eqv (hfQ - r.x2) r.x1) (hxs' : Q.Eqv (hfQ - r.x1) r.x2) (hys : Q.Eqv (0 - r.y2) r.y1)
    (hys' : Q.Eqv (0 - r.y1) r.y2) {M : Nat} (hM : r.Bd M) (m : Nat) :
    Eqv (windh (tfWEnt.holo hM) (xiHolo hM) m hM)
      ((intI (fun t => wFh tfW Xi Xid m (hp r.y1 r.x1 r.x2 t))
          (hp_uci (ucs_wFh (tfWEnt.holo hM) (xiHolo hM) m).2 (Q.le_refl _) (Q.le_of_lt r.hy) M) hM.x1 hM.x2 +
        intI (fun t => wFh tfW Xi Xid m (vp r.x2 r.y1 r.y2 t) * cI)
          (vp_uci (ucs_wFh (tfWEnt.holo hM) (xiHolo hM) m).2 (Q.le_of_lt r.hx) (Q.le_refl _) M) hM.y1 hM.y2) +
       (intI (fun t => wFh tfW Xi Xid m (hp r.y1 r.x1 r.x2 t))
          (hp_uci (ucs_wFh (tfWEnt.holo hM) (xiHolo hM) m).2 (Q.le_refl _) (Q.le_of_lt r.hy) M) hM.x1 hM.x2 +
        intI (fun t => wFh tfW Xi Xid m (vp r.x2 r.y1 r.y2 t) * cI)
          (vp_uci (ucs_wFh (tfWEnt.holo hM) (xiHolo hM) m).2 (Q.le_of_lt r.hx) (Q.le_refl _) M) hM.y1 hM.y2)) :=
  rint_odd (fun e => mul_respects (tfWEnt.eF e) (mul_respects (Xid_respects e) (kern_respects 0 0 m (Xi_respects e))))
    (wFh_odd m) hxs hxs' hys hys' _ hM

end Cx

end TDLean.Constructive
