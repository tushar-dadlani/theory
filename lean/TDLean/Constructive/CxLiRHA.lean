/-
  TDLean.Constructive.CxLiRHA -- **W1064: the pieces of the damped Li contour under RH** (move 14, L4).

  Helpers for the assembly: points of the pieces are away from the clamp square around `w = 1/2`
  (`Cx.la_far_le`, `Cx.la_far_ge`, `Cx.la_far_ile`, `Cx.la_far_ige`) or from the critical line (`Cx.la_off_le`,
  `Cx.la_off_ge`); `|ξ| ≥ 1/(c+1)` on the boundary of a piece off the line (`Cx.la_low_off`) and on the strip piece
  `[−1/4, 1/2 − b] × [−y, y]` (`Cx.la_low_strip`: `WSide.low` below, `ξ(w̄) = \overline{ξ(w)}` above).

  RH is open; nothing here bears on it. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLiGlue

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Away from the clamp square and from the line -/

theorem la_far_le {E0 : Nat} {q : Q} (hq : Q.Le (invSucc E0) q) {z : Cx} (h : R.Le z.re (R.ofQ (invSucc 1 + -q))) :
    Far (invSucc 1) 0 E0 z := by
  refine Or.inl (R.le_trans (R.ofQ_le hq) (R.le_trans ?_ (R.neg_le_abs _)))
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const q) (e2 := .neg (.add (.const (invSucc 1 + -q))
    (.neg (.const (invSucc 1))))) fun v => by qrc)) (R.neg_le_neg (R.add_le_add h (R.le_refl _)))

theorem la_far_ge {E0 : Nat} {q : Q} (hq : Q.Le (invSucc E0) q) {z : Cx} (h : R.Le (R.ofQ (invSucc 1 + q)) z.re) :
    Far (invSucc 1) 0 E0 z := by
  refine Or.inl (R.le_trans (R.ofQ_le hq) (R.le_trans ?_ (R.le_abs_self' _)))
  exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const q) (e2 := .add (.const (invSucc 1 + q))
    (.neg (.const (invSucc 1)))) fun v => by qrc)) (R.add_le_add h (R.le_refl _))

theorem la_far_ile {E0 : Nat} {q : Q} (hq : Q.Le (invSucc E0) q) {z : Cx} (h : R.Le z.im (R.ofQ (-q))) :
    Far (invSucc 1) 0 E0 z := by
  refine Or.inr (R.le_trans (R.ofQ_le hq) (R.le_trans ?_ (R.neg_le_abs _)))
  exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const q) (e2 := .neg (.add (.const (-q)) (.neg (.const 0))))
    fun v => by qrc)) (R.neg_le_neg (R.add_le_add h (R.le_refl _)))

theorem la_far_ige {E0 : Nat} {q : Q} (hq : Q.Le (invSucc E0) q) {z : Cx} (h : R.Le (R.ofQ q) z.im) :
    Far (invSucc 1) 0 E0 z := by
  refine Or.inr (R.le_trans (R.ofQ_le hq) (R.le_trans ?_ (R.le_abs_self' _)))
  exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const q) (e2 := .add (.const q) (.neg (.const 0)))
    fun v => by qrc)) (R.add_le_add h (R.le_refl _))

theorem la_off_le {q : Q} {x : R} (h : R.Le x (R.ofQ (invSucc 3 + -q))) :
    R.Le (R.ofQ q) (R.abs (x + -R.ofQ (invSucc 3))) := by
  refine R.le_trans ?_ (R.neg_le_abs _)
  exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const q) (e2 := .neg (.add (.const (invSucc 3 + -q))
    (.neg (.const (invSucc 3))))) fun v => by qrc)) (R.neg_le_neg (R.add_le_add h (R.le_refl _)))

theorem la_off_ge {q : Q} {x : R} (h : R.Le (R.ofQ (invSucc 3 + q)) x) :
    R.Le (R.ofQ q) (R.abs (x + -R.ofQ (invSucc 3))) := by
  refine R.le_trans ?_ (R.le_abs_self' _)
  exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const q) (e2 := .add (.const (invSucc 3 + q))
    (.neg (.const (invSucc 3)))) fun v => by qrc)) (R.add_le_add h (R.le_refl _))

/-! ## `|ξ|` on the boundary of the pieces -/

/-- `|ξ| ≥ 1/(c+1)` on all of a piece off the line, hence on its boundary. -/
theorem la_low_off {r : Rct} {M c : Nat} (hM : r.Bd M)
    (hc : ∀ w : Cx, R.Le (norm w) (R.ofQ (mq (2 * M))) → R.Le (R.ofQ (invSucc 8)) (R.abs (w.re + -R.ofQ (invSucc 3))) →
      R.Le (R.ofQ (invSucc c)) (norm (Xi w)))
    (hoff : ∀ z, r.In z → R.Le (R.ofQ (invSucc 8)) (R.abs (z.re + -R.ofQ (invSucc 3)))) : BdLowF r Xi c := fun t =>
  have g : ∀ z, r.In z → R.Le (R.ofQ (invSucc c)) (norm (Xi z)) := fun z hz => hc z (in_ballR hM hz) (hoff z hz)
  ⟨g _ (hp_in r (Q.le_refl _) (Q.le_of_lt r.hy) t), g _ (hp_in r (Q.le_of_lt r.hy) (Q.le_refl _) t),
    g _ (vp_in r (Q.le_refl _) (Q.le_of_lt r.hx) t), g _ (vp_in r (Q.le_of_lt r.hx) (Q.le_refl _) t)⟩

theorem la_low_mono {r : Rct} {F : Cx → Cx} {c c' : Nat} (h : c ≤ c') (hl : BdLowF r F c) : BdLowF r F c' := fun t =>
  have e := R.ofQ_le (invSucc_anti h)
  ⟨R.le_trans e (hl t).1, R.le_trans e (hl t).2.1, R.le_trans e (hl t).2.2.1, R.le_trans e (hl t).2.2.2⟩

/-- **`|ξ|` on the boundary of the strip piece** `[−1/4, x₂] × [−y, y]`, `x₂ ≤ 3/4`. -/
theorem la_low_strip {k Kg : Nat} (G : WSide k Kg) {x2 : Q} (hx : Q.Lt (-invSucc 3) x2)
    (hx2 : Q.Le x2 (invSucc 3 + invSucc 1)) {M c : Nat} (hM : (⟨-invSucc 3, x2, -G.y, G.y, hx, ylt_k G⟩ : Rct).Bd M)
    (hc : ∀ w : Cx, R.Le (norm w) (R.ofQ (mq (2 * M))) → R.Le (R.ofQ (invSucc 8)) (R.abs (w.re + -R.ofQ (invSucc 3))) →
      R.Le (R.ofQ (invSucc c)) (norm (Xi w)))
    (hoffL : R.Le (R.ofQ (invSucc 8)) (R.abs (R.ofQ (-invSucc 3) + -R.ofQ (invSucc 3))))
    (hoffR : R.Le (R.ofQ (invSucc 8)) (R.abs (R.ofQ x2 + -R.ofQ (invSucc 3)))) :
    BdLowF (⟨-invSucc 3, x2, -G.y, G.y, hx, ylt_k G⟩ : Rct) Xi (c + G.c) := fun t => by
  have hre1 : R.Le (R.ofQ (-invSucc 3)) (R.clampQ (-invSucc 3) x2 t) := R.clampQ_lo _ _ _
  have hre2 : R.Le (R.clampQ (-invSucc 3) x2 t) (R.ofQ (invSucc 3 + invSucc 1)) :=
    R.le_trans (R.clampQ_hi (Q.le_of_lt hx) t) (R.ofQ_le hx2)
  have hb := G.low _ hre1 hre2
  have eG := R.ofQ_le (invSucc_anti (Nat.le_add_left G.c c))
  have ec := R.ofQ_le (invSucc_anti (Nat.le_add_right c G.c))
  have hv : ∀ x : Q, R.Le (R.ofQ (invSucc 8)) (R.abs (R.ofQ x + -R.ofQ (invSucc 3))) →
      ∀ (s : R), R.Le (R.ofQ (-G.y)) s → R.Le s (R.ofQ G.y) → (R.Le (R.ofQ (-invSucc 3)) (R.ofQ x) ∧ R.Le (R.ofQ x) (R.ofQ x2)) →
      R.Le (R.ofQ (invSucc (c + G.c))) (norm (Xi ⟨R.ofQ x, s⟩)) := fun x hxo s h1 h2 h3 =>
    R.le_trans ec (hc _ (in_ballR hM ⟨h3, h1, h2⟩) hxo)
  refine ⟨R.le_trans eG hb, R.le_trans eG (R.le_trans hb (R.le_of_eqv (R.eqv_trans (R.eqv_symm (norm_conj _))
    (norm_respects (eqv_trans (cj_Xi _) (Xi_respects (eqv_symm (topW_eqv _ _)))))))), ?_, ?_⟩
  · exact hv _ hoffL _ (R.clampQ_lo _ _ t) (R.clampQ_hi (Q.le_of_lt (ylt_k G)) t) ⟨R.le_refl _, R.ofQ_le (Q.le_of_lt hx)⟩
  · exact hv _ hoffR _ (R.clampQ_lo _ _ t) (R.clampQ_hi (Q.le_of_lt (ylt_k G)) t) ⟨R.ofQ_le (Q.le_of_lt hx), R.le_refl _⟩

end Cx

end TDLean.Constructive
