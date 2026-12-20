/-
  TDLean.Constructive.CxEFGT -- **EF6c: `|G| ≥ 1/(k+1)` on the boundary of a concrete box at height `T`**.

  On the clamp box of `η`, `G = 1 + (s−1)η = (s−1)ζ(s)` (`Cx.GT_zeta`), and `|s − 1|² ≥ 2` when `|Im s| ≥ 2`, so
  `|ζ| ≥ 1/(K+1)` gives `|G| ≥ 1/(K+1)²` (`Cx.GT_low`). The box at height `T`:
  `r = [1/(X+1), 9/8] × [y₁, y₂]`, `y₁ ∈ T ± 1/4`, `y₂ ∈ T + 2 ± 1/4`, with its margin `1/(2X+2)`
  (`Cx.Fat`), lies in the zone of the model centred at `9/8 + i(T+1)` (`Cx.fatT_zone`) and in the clamp box
  `[1/(2X+2), 4 + 1/(2X+2)] × [T−1, T+3]` (`Cx.fatT_box`), on which `η` is defined (`Cx.boxT_edom`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEFEdge
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem gtz_alg (X I E : Cx) : Eqv (X * I + X * E) (X * (I + E)) :=
  ⟨RE.eqv [(X).re, (X).im, (I).re, (I).im, (E).re, (E).im]
      (e1 := (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5))))))
      (e2 := (.add (.mul (.var 0) (.add (.var 2) (.var 4))) (.neg (.mul (.var 1) (.add (.var 3) (.var 5))))))
      fun v => by qr2,
   RE.eqv [(X).re, (X).im, (I).re, (I).im, (E).re, (E).im]
      (e1 := (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))))
      (e2 := (.add (.mul (.var 0) (.add (.var 3) (.var 5))) (.mul (.var 1) (.add (.var 2) (.var 4)))))
      fun v => by qr2⟩


/-- **`G = (s − 1)ζ(s)`** on the clamp box. -/
theorem GT_zeta {j S : Nat} {x0 y0 w : Q} (hw : Q.Le 0 w) (hbox : ∀ s, Box x0 y0 w s → EDom j S s) {x : Cx}
    (hx : Box x0 y0 w x) (a : Apart x (ofR (R.ofQ 1))) :
    Eqv (GT hw hbox x) ((x + -ofR (R.ofQ 1)) * zetaC j S x (hbox x hx).1 (hbox x hx).2 a) := by
  have e1 : Eqv (eT hw hbox x) (eta j S x (hbox x hx).1 (hbox x hx).2) := eta_eqv _ _ _ _ (clampSq_eqv hx)
  exact eqv_trans (add_respects (eqv_symm (mul_inv _ a)) (mul_respects (eqv_refl _) e1)) (gtz_alg _ _ _)

/-- **`|G| ≥ 1/(K+1)²`** from `|ζ| ≥ 1/(K+1)`, where `|Im s| ≥ 2`. -/
theorem GT_low {j S : Nat} {x0 y0 w : Q} (hw : Q.Le 0 w) (hbox : ∀ s, Box x0 y0 w s → EDom j S s) {x : Cx}
    (hx : Box x0 y0 w x) (hy : R.Le (R.ofQ (mq 2)) (R.abs x.im)) {K : Nat}
    (hz : ∀ {j' S' : Nat} (hs : ZStrip j' x) (hS : R.Le (norm x) (R.ofQ (mq S'))) (a : Apart x (ofR (R.ofQ 1))),
      R.Le (R.ofQ (invSucc K)) (norm (zetaC j' S' x hs hS a))) :
    R.Le (R.ofQ (invSucc (K * K + 2 * K))) (norm (GT hw hbox x)) := by
  have ht1 : R.Le (R.ofQ 1) (R.abs x.im) := R.le_trans (R.ofQ_le (by unfold Q.Le mq ofInt; decide)) hy
  have e := GT_zeta hw hbox hx (apart1 ht1)
  have hZ := hz (hbox x hx).1 (hbox x hx).2 (apart1 ht1)
  generalize zetaC j S x (hbox x hx).1 (hbox x hx).2 (apart1 ht1) = Z at e hZ
  have h2 : R.Le (R.ofQ (mq 2)) (normSq (x + -ofR (R.ofQ 1))) :=
    normSq_ge2 (R.le_trans hy (R.le_trans (R.le_of_eqv (R.eqv_symm (abs_im_sub1 x))) (abs_im_le _)))
  have iK : R.Le (R.ofQ 0) (R.ofQ (invSucc K)) := R.ofQ_le (invSucc_nonneg K)
  have nZ : R.Le (R.ofQ (invSucc 1) * (R.ofQ (invSucc K) * R.ofQ (invSucc K))) (normSq Z) :=
    R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) (rmul_le2 hZ hZ (norm_nonneg Z) iK)) (normSq_ge_half Z)
  have prod := rmul_le2 h2 nZ (normSq_nonneg' _) (R.mul_nonneg (R.ofQ_le (invSucc_nonneg 1)) (R.mul_nonneg iK iK))
  refine norm_ge_of_normSq (R.le_trans (R.le_of_eqv ?_) (R.le_trans prod (R.le_of_eqv (R.eqv_symm
    (R.eqv_trans (normSq_respects e) (normSq_mul _ _))))))
  exact RE.eqv [] (e1 := .const (invSucc (K * K + 2 * K)))
    (e2 := .mul (.const (mq 2)) (.mul (.const (invSucc 1)) (.mul (.const (invSucc K)) (.const (invSucc K))))) fun v => by qrpr

/-! ## The box at height `T` and its margin -/

/-- The `μ`-neighbourhood of a box, coordinatewise. -/
abbrev Fat (r : Rct) (μ : Q) (v : Cx) : Prop :=
  (R.Le (R.ofQ (r.x1 + -μ)) v.re ∧ R.Le v.re (R.ofQ (r.x2 + μ))) ∧
    (R.Le (R.ofQ (r.y1 + -μ)) v.im ∧ R.Le v.im (R.ofQ (r.y2 + μ)))

theorem Fat_respects {r : Rct} {μ : Q} {a b : Cx} (h : Eqv a b) (ha : Fat r μ a) : Fat r μ b :=
  ⟨⟨R.le_trans ha.1.1 (R.le_of_eqv h.1), R.le_trans (R.le_of_eqv (R.eqv_symm h.1)) ha.1.2⟩,
    ⟨R.le_trans ha.2.1 (R.le_of_eqv h.2), R.le_trans (R.le_of_eqv (R.eqv_symm h.2)) ha.2.2⟩⟩

/-- `|b − a| ≤ μ` and `p ≤ a ≤ q` give `p − μ ≤ b ≤ q + μ`. -/
theorem coord_near {a b : R} {p q μ : Q} (hp : R.Le (R.ofQ p) a) (hq : R.Le a (R.ofQ q))
    (h : R.Le (R.abs (b + -a)) (R.ofQ μ)) : R.Le (R.ofQ (p + -μ)) b ∧ R.Le b (R.ofQ (q + μ)) := by
  have h1 : R.Le (-R.ofQ μ) (b + -a) := R.le_trans (R.neg_le_neg h) (R.neg_abs_le_self' _)
  have h2 : R.Le (b + -a) (R.ofQ μ) := R.le_trans (R.le_abs_self' _) h
  constructor
  · refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (p + -μ)) (e2 := .add (.const p) (.neg (.const μ)))
      fun _ => Q.eqv_refl _)) (R.le_trans (R.add_le_add hp h1) (R.le_of_eqv ?_))
    exact RE.eqv [a, b] (e1 := .add (.var 0) (.add (.var 1) (.neg (.var 0)))) (e2 := .var 1) fun v => by qrpr
  · refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.add_le_add hq h2) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const q) (.const μ)) (e2 := .const (q + μ)) fun _ => Q.eqv_refl _)))
    exact RE.eqv [a, b] (e1 := .var 1) (e2 := .add (.var 0) (.add (.var 1) (.neg (.var 0)))) fun v => by qrpr

theorem fat_of_near {r : Rct} {μ : Q} {x v : Cx} (hx : r.In x) (h : R.Le (norm (v + -x)) (R.ofQ μ)) : Fat r μ v :=
  ⟨coord_near (a := x.re) (b := v.re) hx.1.1 hx.1.2 (R.le_trans (abs_re_le (v + -x)) h),
    coord_near (a := x.im) (b := v.im) hx.2.1 hx.2.2 (R.le_trans (abs_im_le (v + -x)) h)⟩

/-- `a ≤ u ≤ b` ⇒ `|u − c| ≤ d` when `−d ≤ a − c`, `b − c ≤ d`. -/
theorem abs_subq_le {u : R} {a b c d : Q} (h1 : R.Le (R.ofQ a) u) (h2 : R.Le u (R.ofQ b)) (ha : Q.Le (-d) (a + -c))
    (hb : Q.Le (b + -c) d) : R.Le (R.abs (u + -R.ofQ c)) (R.ofQ d) :=
  abs_btw (R.le_trans (R.le_of_eqv (ofQ_sub' a c)) (R.add_le_add h1 (R.le_refl _)))
    (R.le_trans (R.add_le_add h2 (R.le_refl _)) (R.le_of_eqv (R.eqv_symm (ofQ_sub' b c)))) ha hb


theorem qlt_X (X : Nat) : Q.Lt (invSucc X) σc := by
  simp only [Q.Lt, invSucc, σc]; push_cast; omega

/-- **The box at height `T`**: `[1/(X+1), 9/8] × [y₁, y₂]`. -/
def boxT (X : Nat) (y1 y2 : Q) (hy : Q.Lt y1 y2) : Rct := ⟨invSucc X, σc, y1, y2, qlt_X X, hy⟩

/-- The centre of the clamp box. -/
abbrev x0T (X : Nat) : Q := mq 2 + invSucc (2 * X + 1)

macro "qfx" : tactic =>
  `(tactic| (simp only [Q.Le, Q.Lt, invSucc, mq, ofInt, σc, s17, x0T, add_num, add_den, neg_num, neg_den, mul_num,
    mul_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl] <;> push_cast <;> (try iring_nf) <;> omega))

section
variable {X T : Nat} {y1 y2 : Q} {hy : Q.Lt y1 y2} {μ : Q}

theorem fatT_re (hμ : Q.Le μ (invSucc (2 * X + 1))) {v : Cx} (hv : Fat (boxT X y1 y2 hy) μ v) :
    R.Le (R.ofQ (invSucc (2 * X + 1))) v.re ∧ R.Le v.re (R.ofQ (σc + invSucc 1)) := by
  constructor
  · refine R.le_trans ?_ hv.1.1
    refine R.ofQ_le (Q.le_trans ?_ (Q.add_le_add (Q.le_refl _) (Q.neg_le_neg' hμ)))
    show Q.Le (invSucc (2 * X + 1)) (invSucc X + -invSucc (2 * X + 1))
    qfx
  · exact R.le_trans hv.1.2 (R.ofQ_le (Q.add_le_add (Q.le_refl _) (Q.le_trans hμ (invSucc_anti (by omega)))))

theorem fatT_im (hμ : Q.Le μ (invSucc 1)) (hy1 : Q.Le (mq T + -invSucc 3) y1) (hy2 : Q.Le y2 (mq (T + 2) + invSucc 3))
    {v : Cx} (hv : Fat (boxT X y1 y2 hy) μ v) :
    R.Le (R.ofQ (mq T + -invSucc 3 + -invSucc 1)) v.im ∧ R.Le v.im (R.ofQ (mq (T + 2) + invSucc 3 + invSucc 1)) :=
  ⟨R.le_trans (R.ofQ_le (Q.add_le_add hy1 (Q.neg_le_neg' hμ))) hv.2.1,
    R.le_trans hv.2.2 (R.ofQ_le (Q.add_le_add hy2 hμ))⟩

theorem fatT_zone (hT : 2 ≤ T) (hμ : Q.Le μ (invSucc (2 * X + 1))) (hy1 : Q.Le (mq T + -invSucc 3) y1)
    (hy2 : Q.Le y2 (mq (T + 2) + invSucc 3)) {v : Cx} (hv : Fat (boxT X y1 y2 hy) μ v) : ZoneJ (T + 1) v := by
  have hμ1 : Q.Le μ (invSucc 1) := Q.le_trans hμ (invSucc_anti (by omega))
  obtain ⟨re1, re2⟩ := fatT_re hμ hv
  obtain ⟨im1, im2⟩ := fatT_im hμ1 hy1 hy2 hv
  have hre0 : R.Le (R.ofQ 0) v.re := R.le_trans (R.ofQ_le (invSucc_nonneg _)) re1
  refine ⟨?_, ?_, ?_, ?_⟩
  · show R.Le (R.abs (v.re + -R.ofQ σc) + R.abs (v.im + -R.ofQ (mq (T + 1)))) (R.ofQ (mq 4))
    refine R.le_trans (R.add_le_add (abs_subq_le (d := σc) re1 re2 (by qfx) (by qfx))
      (abs_subq_le (d := mq 1 + invSucc 3 + invSucc 1) im1 im2 (by qfx) (by qfx))) (R.le_trans (R.le_of_eqv
        (RE.eqv [] (e1 := .add (.const σc) (.const (mq 1 + invSucc 3 + invSucc 1)))
          (e2 := .const (σc + (mq 1 + invSucc 3 + invSucc 1))) fun _ => Q.eqv_refl _)) (R.ofQ_le (by qfx)))
  · show R.Le (R.abs v.re + R.abs v.im) (R.ofQ (mq (T + 1 + 6)))
    refine R.le_trans (R.add_le_add (abs_btw (c := mq 2) re1 re2 (by qfx) (by qfx))
      (abs_btw (c := mq (T + 3)) im1 im2 (by qfx) (by qfx))) (R.le_trans (R.le_of_eqv (mq_addR _ _)) (mq_cast_le (by omega)))
  · refine R.le_trans ?_ (R.le_trans (R.le_of_eqv (R.eqv_symm (abs_im_sub1 v))) (abs_im_le _))
    exact R.le_trans (R.ofQ_le (show Q.Le (invSucc 0) (mq T + -invSucc 3 + -invSucc 1) by qfx))
      (R.le_trans im1 (R.le_abs_self' _))
  · refine R.le_trans ?_ (R.add_le_add hre0 (R.le_refl _))
    exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.add (.const 1) (.const (invSucc 15))) (.const (invSucc 15)))
      (e2 := .const (1 + invSucc 15 + invSucc 15)) fun _ => Q.eqv_refl _)) (R.le_trans (R.ofQ_le (show Q.Le
        (1 + invSucc 15 + invSucc 15) (0 + mq 4) by decide)) (R.le_of_eqv (RE.eqv [] (e1 := .const (0 + mq 4))
          (e2 := .add (.const 0) (.const (mq 4))) fun _ => Q.eqv_refl _)))

theorem fatT_box (hμ : Q.Le μ (invSucc (2 * X + 1))) (hy1 : Q.Le (mq T + -invSucc 3) y1)
    (hy2 : Q.Le y2 (mq (T + 2) + invSucc 3)) {v : Cx} (hv : Fat (boxT X y1 y2 hy) μ v) :
    Box (x0T X) (mq (T + 1)) (mq 2) v := by
  have hμ1 : Q.Le μ (invSucc 1) := Q.le_trans hμ (invSucc_anti (by omega))
  obtain ⟨re1, re2⟩ := fatT_re hμ hv
  obtain ⟨im1, im2⟩ := fatT_im hμ1 hy1 hy2 hv
  exact ⟨abs_subq_le re1 re2 (by qfx) (by qfx), abs_subq_le im1 im2 (by qfx) (by qfx)⟩

end

/-- **`η` is defined on the clamp box.** -/
theorem boxT_edom (X T : Nat) : ∀ s, Box (x0T X) (mq (T + 1)) (mq 2) s → EDom (2 * X + 1) (T + 8) s := by
  intro s hs
  obtain ⟨re1, re2⟩ := coord_near (a := R.ofQ (x0T X)) (b := s.re) (R.le_refl _) (R.le_refl _) hs.1
  obtain ⟨im1, im2⟩ := coord_near (a := R.ofQ (mq (T + 1))) (b := s.im) (R.le_refl _) (R.le_refl _) hs.2
  refine ⟨R.le_trans (R.ofQ_le (by qfx)) re1, ?_⟩
  show R.Le (R.abs s.re + R.abs s.im) (R.ofQ (mq (T + 8)))
  exact R.le_trans (R.add_le_add (abs_btw (c := mq 5) re1 re2 (by qfx) (by qfx))
    (abs_btw (c := mq (T + 3)) im1 im2 (by qfx) (by qfx))) (R.le_trans (R.le_of_eqv (mq_addR _ _)) (mq_cast_le (by omega)))


theorem mq2_nonneg : Q.Le 0 (mq 2) := ofInt_nonneg _

/-- The constant of `Cx.GT_onBdT`. -/
abbrev kgT (X T c : Nat) : Nat := KZb X (T + 3) c * KZb X (T + 3) c + 2 * KZb X (T + 3) c

/-- **`|G| ≥ 1/(k+1)` on the boundary of the box at height `T`.** -/
theorem GT_onBdT {X T c : Nat} {y1 y2 : Q} {hy : Q.Lt y1 y2} (hX1 : 1 ≤ X) (hXL : 4 * zXT (T + 3) + 3 ≤ X)
    (hL1 : HLine y1 c) (hL2 : HLine y2 c) (hZy : Q.Le (mq (2 * 2)) y1)
    (hy1 : Q.Le (mq T + -invSucc 3) y1) (hy2 : Q.Le y2 (mq (T + 2) + invSucc 3)) :
    OnBd (boxT X y1 y2 hy) (fun x => R.Le (R.ofQ (invSucc (kgT X T c))) (norm (GT mq2_nonneg (boxT_edom X T) x))) := by
  have hy2' : Q.Le y2 (mq (T + 3)) := Q.le_trans hy2 (by qfx)
  have hz := zeta_onBd (boxT X y1 y2 hy) (c := c) (j := X) (T' := T + 3) hL1 hL2 (Q.le_refl _) (invSucc_anti hX1)
    (invSucc_anti hXL) (show Q.Le (1 + invSucc 7) σc by qfx) (show Q.Le σc s17 by qfx) hZy hy2'
  refine OnBd_of_in hz hz (fun x hx h _ => GT_low (K := KZb X (T + 3) c) mq2_nonneg (boxT_edom X T)
    (fatT_box (μ := 0) (invSucc_nonneg _) hy1 hy2 (fat_of_near hx (self_near (Q.le_refl 0)))) ?_ h)
  exact R.le_trans (R.ofQ_le (Q.le_trans (mq_le_of (show 2 ≤ 2 * 2 by decide)) hZy))
    (R.le_trans hx.2.1 (R.le_abs_self' _))

end Cx

end TDLean.Constructive
