/-
  TDLean.Constructive.CxSideVRe -- **the real part of the first moment along a vertical side** (W614, Turing's bound TB5,
  part 1).

  On the vertical side `s = x + it`, `t ∈ [y₁, y₂]`, the integrand of the weighted winding integral is `wF1 · i`
  (the side term of `rint`), whose real part is `−(x − a) Im(F'/F) − (t − b) Re(F'/F)` for the centre `c₀ = a + ib`.
  With `(log |F(x + it)|)' = −Im(F'/F)` (`Cx.sideUv_deriv`, W610) and the fundamental theorem at rational points:

    **`Re ∫_side (s − c₀) F'/F ds = (x − a)(V(y₂) − V(y₁)) − ∫_{y₁}^{y₂} (t − b) Re(F'/F)(x + it) dt`**   (`Cx.sideV_re`),

  `V(t) = log |F(x + it)|`. The companion of `Cx.side_re_ibp` (W609) for the horizontal sides.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZetaLogBd
import TDLean.Constructive.CxMomentExact
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The real part of the vertical-side integrand `wF1 · i`. -/
theorem wF1cI_re (F F' : Cx → Cx) (m : Nat) (c0 z : Cx) :
    R.Eqv (wF1 F F' m c0 z * cI).re (-((z.re + -c0.re) * (wF F F' m z).im + (z.im + -c0.im) * (wF F F' m z).re)) := by
  show R.Eqv ((wF1 F F' m c0 z).re * R.ofQ 0 + -((wF1 F F' m c0 z).im * R.ofQ 1))
    (-((z.re + -c0.re) * (wF F F' m z).im + (z.im + -c0.im) * (wF F F' m z).re))
  have e : R.Eqv (wF1 F F' m c0 z).im ((z.re + -c0.re) * (wF F F' m z).im + (z.im + -c0.im) * (wF F F' m z).re) :=
    R.eqv_refl _
  refine R.eqv_trans (RE.eqv [(wF1 F F' m c0 z).re, (wF1 F F' m c0 z).im]
    (e1 := .add (.mul (.var 0) (.const 0)) (.neg (.mul (.var 1) (.const 1)))) (e2 := .neg (.var 1)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv
      simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; iring) ?_
  exact R.neg_respects e

section Side
variable {r : Rct} {F F' : Cx → Cx} (hF : HoloR r F F') {x : Q} (hx1 : Q.Le r.x1 x) (hx2 : Q.Le x r.x2)

include hF hx1 hx2 in
/-- **The real part of the first moment along a vertical side.** -/
theorem sideV_re {c E' : Nat} (hE : 2 * (2 * c + 1) + 1 ≤ E')
    (hlow : ∀ t, R.Le (R.ofQ (invSucc c)) (norm (F (vp x r.y1 r.y2 t)))) {M : Nat} (hM : r.Bd M)
    {a b : Q} {Ba : Nat} (ha0 : Q.Le (Q.abs a) (mq Ba))
    {ωg ω1 : Nat → Nat} (hg : UCI (fun t => wF1 F F' (E' + 1) (ctr a b) (vp x r.y1 r.y2 t) * cI) M ωg)
    (h1 : R.UCOn (fun t => (t + -R.ofQ b) * (wF F F' (E' + 1) (vp x r.y1 r.y2 t)).re) M ω1) :
    R.Eqv (intI _ hg hM.y1 hM.y2).re
      ((R.ofQ x + -R.ofQ a) * (sideUv F r x c (R.ofQ r.y2) + -sideUv F r x c (R.ofQ r.y1)) + -R.integral h1 hM.y1 hM.y2) := by
  obtain ⟨ω, hU⟩ := sideUv_deriv hF hx1 hx2 hE hlow
  have hUe : ∀ s s', R.Eqv s s' → R.Eqv (sideUv F r x c s) (sideUv F r x c s') := fun s s' h =>
    R.mul_respects (R.eqv_refl _) (R.logC_respects _ (normSq_respects (hF.eF (vp_resp x r.y1 r.y2 h))))
  have sV := R.ftcI (Q.le_of_lt r.hy) hU hUe
  have hxM : Q.Le (Q.abs x) (mq M) := abs_between hx1 hx2 hM.x1 hM.x2
  have hxa : R.Le (R.abs (R.ofQ x + -R.ofQ a)) (R.ofQ (mq (M + Ba))) := lin_bdQ ha0 (R.abs_ofQ_le hxM)
  have s4 := R.IsIntegralOn_add (R.IsIntegralOn_smul (R.ofQ x + -R.ofQ a) hxa sV)
    (R.IsIntegralOn_neg (R.integral_spec h1 hM.y1 hM.y2))
  have s5 := R.IsIntegralOn_congr_on (Q.le_of_lt r.hy)
    (g := fun t => (wF1 F F' (E' + 1) (ctr a b) (vp x r.y1 r.y2 t) * cI).re)
    (fun q hq1 hq2 => by
      have hcl : R.Eqv (R.clampQ r.y1 r.y2 (R.ofQ q)) (R.ofQ q) := R.clampQ_eqv (R.ofQ_le hq1) (R.ofQ_le hq2)
      refine R.eqv_symm (R.eqv_trans (wF1cI_re F F' (E' + 1) (ctr a b) (vp x r.y1 r.y2 (R.ofQ q))) ?_)
      exact R.eqv_trans (RE.eqv [R.ofQ x + -R.ofQ a, (wF F F' (E' + 1) (vp x r.y1 r.y2 (R.ofQ q))).im,
          R.clampQ r.y1 r.y2 (R.ofQ q) + -R.ofQ b, (wF F F' (E' + 1) (vp x r.y1 r.y2 (R.ofQ q))).re]
        (e1 := .neg (.add (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3))))
        (e2 := .add (.mul (.var 0) (.neg (.var 1))) (.neg (.mul (.var 2) (.var 3)))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv
          simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, Int.natCast_mul]; iring)
        (R.add_respects (R.eqv_refl _) (R.neg_respects (R.mul_respects (R.add_respects hcl (R.eqv_refl _)) (R.eqv_refl _)))))
    s4
  exact R.integral_unique (R.integral_spec (reUCI hg) hM.y1 hM.y2) s5


/-! ## Littlewood's lemma, first-moment form -/

/-- A corner of the rectangle seen from the horizontal and from the vertical side. -/
theorem corner_eqv (r : Rct) {x y : Q} (hx1 : Q.Le r.x1 x) (hx2 : Q.Le x r.x2) (hy1 : Q.Le r.y1 y) (hy2 : Q.Le y r.y2) :
    Eqv (hp y r.x1 r.x2 (R.ofQ x)) (vp x r.y1 r.y2 (R.ofQ y)) :=
  ⟨R.clampQ_eqv (R.ofQ_le hx1) (R.ofQ_le hx2), R.eqv_symm (R.clampQ_eqv (R.ofQ_le hy1) (R.ofQ_le hy2))⟩

/-- **Littlewood's lemma in first-moment form.** For `F` holomorphic on `r`, `|F| ≥ 1/(c+1)` on `∂r`, and the centre
  `c₀ = a + ib`: the real part of `∮_{∂r} (s − c₀) F'/F ds` is
  `−∫ log|F(t+iy₁)| + ∫ log|F(t+iy₂)| − (y₁ − b) Im ∫_bottom F'/F + (y₂ − b) Im ∫_top F'/F − ∫ (t − b) Re(F'/F)(x₂+it)
   + ∫ (t − b) Re(F'/F)(x₁+it)` -- the corner terms cancel. -/
theorem wind1_re {r : Rct} {F F' : Cx → Cx} (hF : HoloR r F F') {c : Nat} (hlow : BdLowF r F c) {M : Nat} (hM : r.Bd M)
    {a b : Q} {Ba Bb Bc : Nat} (ha0 : Q.Le (Q.abs a) (mq Ba)) (hb0 : Q.Le (Q.abs b) (mq Bb))
    (hc : R.Le (norm (ctr a b)) (R.ofQ (mq Bc)))
    {ωB ωT ωR ωL ωIB ωIT : Nat → Nat}
    (hUB : R.UCOn (sideUs F r r.y1 c) M ωB) (hUT : R.UCOn (sideUs F r r.y2 c) M ωT)
    (hWR : R.UCOn (fun t => (t + -R.ofQ b) * (wF F F' (mK c) (vp r.x2 r.y1 r.y2 t)).re) M ωR)
    (hWL : R.UCOn (fun t => (t + -R.ofQ b) * (wF F F' (mK c) (vp r.x1 r.y1 r.y2 t)).re) M ωL)
    (hIB : UCI (fun t => wF F F' (mK c) (hp r.y1 r.x1 r.x2 t)) M ωIB)
    (hIT : UCI (fun t => wF F F' (mK c) (hp r.y2 r.x1 r.x2 t)) M ωIT) :
    R.Eqv (wind1 hF (mK c) hM (ctr a b) hc).re
      (-R.integral hUB hM.x1 hM.x2 + R.integral hUT hM.x1 hM.x2 +
        -((R.ofQ r.y1 + -R.ofQ b) * (intI _ hIB hM.x1 hM.x2).im) + (R.ofQ r.y2 + -R.ofQ b) * (intI _ hIT hM.x1 hM.x2).im +
        -R.integral hWR hM.y1 hM.y2 + R.integral hWL hM.y1 hM.y2) := by
  have lx := Q.le_of_lt r.hx
  have ly := Q.le_of_lt r.hy
  have hU := (ucs_wF1 hF (mK c) hM (ctr a b) hc).2
  have eB := side_re_ibp hF (Q.le_refl _) ly (Nat.le_refl _) (fun t => (hlow t).1) hM ha0 hb0
    (hp_uci hU (Q.le_refl _) ly M) hIB hUB
  have eT := side_re_ibp hF ly (Q.le_refl _) (Nat.le_refl _) (fun t => (hlow t).2.1) hM ha0 hb0
    (hp_uci hU ly (Q.le_refl _) M) hIT hUT
  have eR := sideV_re hF lx (Q.le_refl _) (Nat.le_refl _) (fun t => (hlow t).2.2.2) hM ha0
    (vp_uci hU lx (Q.le_refl _) M) hWR
  have eL := sideV_re hF (Q.le_refl _) lx (Nat.le_refl _) (fun t => (hlow t).2.2.1) hM ha0
    (vp_uci hU (Q.le_refl _) lx M) hWL
  -- the four corners
  have k : ∀ {x y : Q}, Q.Le r.x1 x → Q.Le x r.x2 → Q.Le r.y1 y → Q.Le y r.y2 →
      R.Eqv (sideUs F r y c (R.ofQ x)) (sideUv F r x c (R.ofQ y)) := fun h1 h2 h3 h4 =>
    R.mul_respects (R.eqv_refl _) (R.logC_respects _ (normSq_respects (hF.eF (corner_eqv r h1 h2 h3 h4))))
  have k1 := k (Q.le_refl _) lx (Q.le_refl _) ly
  have k2 := k lx (Q.le_refl _) (Q.le_refl _) ly
  have k3 := k (Q.le_refl _) lx ly (Q.le_refl _)
  have k4 := k lx (Q.le_refl _) ly (Q.le_refl _)
  show R.Eqv ((intI _ (hp_uci hU (Q.le_refl _) ly M) hM.x1 hM.x2).re + (intI _ (vp_uci hU lx (Q.le_refl _) M) hM.y1 hM.y2).re +
    -(intI _ (hp_uci hU ly (Q.le_refl _) M) hM.x1 hM.x2).re + -(intI _ (vp_uci hU (Q.le_refl _) lx M) hM.y1 hM.y2).re) _
  rw [show (intI _ (hp_uci hU (Q.le_refl _) ly M) hM.x1 hM.x2).re = _ from rfl] at eB
  refine R.eqv_trans (R.add_respects (R.add_respects (R.add_respects eB eR) (R.neg_respects eT)) (R.neg_respects eL)) ?_
  generalize sideUs F r r.y1 c (R.ofQ r.x1) = B1 at k1 ⊢
  generalize sideUs F r r.y1 c (R.ofQ r.x2) = B2 at k2 ⊢
  generalize sideUs F r r.y2 c (R.ofQ r.x1) = T1 at k3 ⊢
  generalize sideUs F r r.y2 c (R.ofQ r.x2) = T2 at k4 ⊢
  generalize sideUv F r r.x1 c (R.ofQ r.y1) = L1 at k1 ⊢
  generalize sideUv F r r.x2 c (R.ofQ r.y1) = R1 at k2 ⊢
  generalize sideUv F r r.x1 c (R.ofQ r.y2) = L2 at k3 ⊢
  generalize sideUv F r r.x2 c (R.ofQ r.y2) = R2 at k4 ⊢
  refine R.eqv_trans (R.add_respects (R.add_respects (R.add_respects
    (R.add_respects (R.add_respects (R.add_respects (R.mul_respects (R.eqv_refl _) k2) (R.neg_respects
      (R.mul_respects (R.eqv_refl _) k1))) (R.eqv_refl _)) (R.eqv_refl _))
    (R.eqv_refl _)) (R.neg_respects (R.add_respects (R.add_respects (R.add_respects (R.mul_respects (R.eqv_refl _) k4)
      (R.neg_respects (R.mul_respects (R.eqv_refl _) k3))) (R.eqv_refl _)) (R.eqv_refl _))))
    (R.eqv_refl _)) ?_
  exact RE.eqv [R.ofQ r.x2 + -R.ofQ a, R.ofQ r.x1 + -R.ofQ a, R1, L1, R2, L2,
      R.integral hUB hM.x1 hM.x2, R.integral hUT hM.x1 hM.x2,
      (R.ofQ r.y1 + -R.ofQ b) * (intI _ hIB hM.x1 hM.x2).im, (R.ofQ r.y2 + -R.ofQ b) * (intI _ hIT hM.x1 hM.x2).im,
      R.integral hWR hM.y1 hM.y2, R.integral hWL hM.y1 hM.y2]
    (e1 := .add (.add (.add
      (.add (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.neg (.var 6))) (.neg (.var 8)))
      (.add (.mul (.var 0) (.add (.var 4) (.neg (.var 2)))) (.neg (.var 10))))
      (.neg (.add (.add (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.neg (.var 7))) (.neg (.var 9)))))
      (.neg (.add (.mul (.var 1) (.add (.var 5) (.neg (.var 3)))) (.neg (.var 11)))))
    (e2 := .add (.add (.add (.add (.add (.neg (.var 6)) (.var 7)) (.neg (.var 8))) (.var 9)) (.neg (.var 10))) (.var 11))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv
      simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, Int.natCast_mul]; iring

end Side

end Cx

end TDLean.Constructive
