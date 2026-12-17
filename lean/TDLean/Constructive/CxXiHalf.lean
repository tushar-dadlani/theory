/-
  TDLean.Constructive.CxXiHalf -- **the first moment of `ξ` folded onto the right half** (W616, Turing's bound TB5, part 3).

  * Generic: a real function even about `¼` on the rational points of `[¼, x₂]`, with `x₁ + x₂ = ½`, has
    `∫_{x₁}^{x₂} f = 2 ∫_{¼}^{x₂} f` (`R.integral_half`: split at `¼`, `R.integral_refl`, `R.integral_endpoints`).
  * Along a horizontal side of a rectangle with `x₁ + x₂ = ½`: `log |ξ|` is even about `Re w = ¼`
    (`Cx.sideUs_xi_even`, from `ξ(½ − w̄) = conj ξ(w)`) and so is `Im(ξ'/ξ)` (`Cx.wXi_im_even`, from `Cx.wXi_refl`).
  * Hence (`Cx.wind1_re_xi_half`): **`Re ∮ (w − c₀) ξ'/ξ dw = 2 [−∫_{¼}^{x₂} log|ξ(t+iy₁)| + ∫_{¼}^{x₂} log|ξ(t+iy₂)|
    − (y₁ − b) Im ∫_{¼}^{x₂} ξ'/ξ(t+iy₁) + (y₂ − b) Im ∫_{¼}^{x₂} ξ'/ξ(t+iy₂) − ∫ (t − b) Re(ξ'/ξ)(x₂+it)]`** --
    only the right half of the rectangle, where `ξ = (Γ-factor) · ζ` with `ζ` explicit, is needed.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxXiFirst
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

/-- **`∫_{x₁}^{x₂} f = 2 ∫_{¼}^{x₂} f`** for `f` even about `¼` and `x₁ + x₂ = ½`. -/
theorem R.integral_half {f : R → R} {M : Nat} {ω ω' : Nat → Nat} (hf : R.UCOn f (M + 1) ω) (hf0 : R.UCOn f M ω')
    (hfe : ∀ x y, R.Eqv x y → R.Eqv (f x) (f y)) {x1 x2 : Q} (hx : Q.Eqv (x1 + x2) (invSucc 1))
    (hx1 : Q.Lt x1 (invSucc 3)) (hx2 : Q.Lt (invSucc 3) x2)
    (h1M : Q.Le (Q.abs x1) (mq M)) (h2M : Q.Le (Q.abs x2) (mq M)) (h4M : Q.Le (Q.abs (invSucc 3)) (mq M))
    (heven : ∀ q, Q.Le (invSucc 3) q → Q.Le q x2 → R.Eqv (f (R.ofQ (invSucc 1) + -R.ofQ q)) (f (R.ofQ q))) :
    R.Eqv (R.integral hf0 h1M h2M) (R.integral hf0 h4M h2M + R.integral hf0 h4M h2M) := by
  have hMM : Q.Le (mq M) (mq (M + 1)) := ofInt_le (by omega)
  have hg : R.UCOn (fun x => f (R.ofQ (invSucc 1) + -x)) M ω := fun k x y hx' hy' hxy => by
    have hb : ∀ z, R.Le (R.abs z) (R.ofQ (mq M)) → R.Le (R.abs (R.ofQ (invSucc 1) + -z)) (R.ofQ (mq (M + 1))) := fun z hz =>
      R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add (R.abs_ofQ_le (t := invSucc 1) (c := 1)
        (by unfold Q.abs Q.Le invSucc; decide : Q.Le (Q.abs (invSucc 1)) 1)) (R.le_of_eqv_of_le (R.abs_neg_eqv _) hz))
        (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (by unfold Q.Eqv; simp only [add_num, add_den, mq, ofInt,
          show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring)))))
    refine hf k _ _ (hb x hx') (hb y hy') (R.le_of_eqv_of_le (R.abs_respects ?_) (R.le_of_eqv_of_le (R.abs_neg_eqv _) hxy))
    exact RE.eqv [x, y] (e1 := .add (.add (.const (invSucc 1)) (.neg (.var 0))) (.neg (.add (.const (invSucc 1)) (.neg (.var 1)))))
      (e2 := .neg (.add (.var 0) (.neg (.var 1)))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring
  have eA : Q.Eqv (invSucc 1 - x2) x1 := Cx.q_end1 hx
  have eB : Q.Eqv (invSucc 1 - invSucc 3) (invSucc 3) := by unfold Q.Eqv invSucc; decide
  have ha' : Q.Le (Q.abs (invSucc 1 - x2)) (mq (M + 1)) := Q.le_trans (Q.le_of_eqv_of_le (Q.abs_respects (Q.eqv_symm eA)) h1M) hMM
  have hb' : Q.Le (Q.abs (invSucc 1 - invSucc 3)) (mq (M + 1)) :=
    Q.le_trans (Q.le_of_eqv_of_le (Q.abs_respects (Q.eqv_symm eB)) h4M) hMM
  have s := R.integral_add hf0 hfe h1M h4M h2M hx1 hx2
  have r := R.integral_refl (invSucc 1) hf hg hfe (Q.le_of_lt hx2) h4M h2M ha' hb'
  have en := R.integral_endpoints hf hf0 hfe eA eB ha' hb' h1M h4M
  have ev : R.Eqv (R.integral hg h4M h2M) (R.integral hf0 h4M h2M) :=
    R.integral_unique (R.integral_spec hg h4M h2M)
      (R.IsIntegralOn_congr_on (Q.le_of_lt hx2) (fun q h1 h2 => R.eqv_symm (heven q h1 h2)) (R.integral_spec hf0 h4M h2M))
  exact R.eqv_trans s (R.add_respects (R.eqv_trans (R.eqv_symm en) (R.eqv_trans (R.eqv_symm r) ev)) (R.eqv_refl _))

namespace Cx

/-- The imaginary part of an interval integral, as a real integral (generic, so the projection is cheap). -/
theorem intI_im {g : R → Cx} {M : Nat} {ω : Nat → Nat} (hg : UCI g M ω) {a b : Q} (ha : Q.Le (Q.abs a) (mq M))
    (hb : Q.Le (Q.abs b) (mq M)) : R.Eqv (intI g hg ha hb).im (R.integral (imUCI hg) ha hb) := R.eqv_refl _

/-- The horizontal side point reflected in the critical line. -/
theorem hp_half_refl {r : Rct} (hx : R.Eqv (R.ofQ r.x1 + R.ofQ r.x2) (R.ofQ (invSucc 1))) (y : Q) {q : Q}
    (h1 : Q.Le r.x1 q) (h2 : Q.Le q r.x2) :
    Eqv (hp y r.x1 r.x2 (R.ofQ (invSucc 1) + -R.ofQ q)) (hf + -conj (hp y r.x1 r.x2 (R.ofQ q))) :=
  ⟨R.eqv_symm (refl_clamp hx (R.ofQ_le h1) (R.ofQ_le h2)),
   RE.eqv [R.ofQ y] (e1 := .var 0) (e2 := .add (.const 0) (.neg (.neg (.var 0)))) fun v => by qringc⟩

/-- **`log |ξ|` is even about `Re w = ¼`** along a horizontal side. -/
theorem sideUs_xi_even {r : Rct} (hx : R.Eqv (R.ofQ r.x1 + R.ofQ r.x2) (R.ofQ (invSucc 1))) (y : Q) (c : Nat) {q : Q}
    (h1 : Q.Le r.x1 q) (h2 : Q.Le q r.x2) :
    R.Eqv (sideUs Xi r y c (R.ofQ (invSucc 1) + -R.ofQ q)) (sideUs Xi r y c (R.ofQ q)) := by
  have e : Eqv (Xi (hp y r.x1 r.x2 (R.ofQ (invSucc 1) + -R.ofQ q))) (conj (Xi (hp y r.x1 r.x2 (R.ofQ q)))) :=
    eqv_trans (Xi_respects (hp_half_refl hx y h1 h2)) (eqv_trans (Xi_symm _) (eqv_symm (cj_Xi _)))
  refine R.mul_respects (R.eqv_refl _) (R.logC_respects _ (R.eqv_trans (normSq_respects e) ?_))
  exact RE.eqv [(Xi (hp y r.x1 r.x2 (R.ofQ q))).re, (Xi (hp y r.x1 r.x2 (R.ofQ q))).im]
    (e1 := .add (.mul (.var 0) (.var 0)) (.mul (.neg (.var 1)) (.neg (.var 1))))
    (e2 := .add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) fun v => by qringc

/-- **`Im(ξ'/ξ)` is even about `Re w = ¼`** along a horizontal side. -/
theorem wXi_im_even {r : Rct} (hx : R.Eqv (R.ofQ r.x1 + R.ofQ r.x2) (R.ofQ (invSucc 1))) (y : Q) (m : Nat) {q : Q}
    (h1 : Q.Le r.x1 q) (h2 : Q.Le q r.x2) :
    R.Eqv (wF Xi Xid m (hp y r.x1 r.x2 (R.ofQ (invSucc 1) + -R.ofQ q))).im (wF Xi Xid m (hp y r.x1 r.x2 (R.ofQ q))).im :=
  R.eqv_trans (eqv_trans (wXi_respects m (hp_half_refl hx y h1 h2)) (wXi_refl m _)).2
    (RE.eqv [(wF Xi Xid m (hp y r.x1 r.x2 (R.ofQ q))).im] (e1 := .neg (.neg (.var 0))) (e2 := .var 0) fun v => by qringc)


/-- **The first moment of `ξ` folded onto the right half of a rectangle symmetric about the critical line.** -/
theorem wind1_re_xi_half {r : Rct} {M : Nat} (hM : r.Bd M) (hx : Q.Eqv (r.x1 + r.x2) (invSucc 1))
    (hx1 : Q.Lt r.x1 (invSucc 3)) (hx2 : Q.Lt (invSucc 3) r.x2) (h4M : Q.Le (Q.abs (invSucc 3)) (mq M)) {c : Nat}
    (hlow : BdLowF r Xi c) {a b : Q} {Ba Bb Bc : Nat} (ha0 : Q.Le (Q.abs a) (mq Ba)) (hb0 : Q.Le (Q.abs b) (mq Bb))
    (hc : R.Le (norm (ctr a b)) (R.ofQ (mq Bc)))
    {ωB ωB' ωT ωT' ωR ωL ωIB ωIB' ωIT ωIT' : Nat → Nat}
    (hUB : R.UCOn (sideUs Xi r r.y1 c) M ωB) (hUB' : R.UCOn (sideUs Xi r r.y1 c) (M + 1) ωB')
    (hUT : R.UCOn (sideUs Xi r r.y2 c) M ωT) (hUT' : R.UCOn (sideUs Xi r r.y2 c) (M + 1) ωT')
    (hWR : R.UCOn (fun t => (t + -R.ofQ b) * (wF Xi Xid (mK c) (vp r.x2 r.y1 r.y2 t)).re) M ωR)
    (hWL : R.UCOn (fun t => (t + -R.ofQ b) * (wF Xi Xid (mK c) (vp r.x1 r.y1 r.y2 t)).re) M ωL)
    (hIB : UCI (fun t => wF Xi Xid (mK c) (hp r.y1 r.x1 r.x2 t)) M ωIB)
    (hIB' : UCI (fun t => wF Xi Xid (mK c) (hp r.y1 r.x1 r.x2 t)) (M + 1) ωIB')
    (hIT : UCI (fun t => wF Xi Xid (mK c) (hp r.y2 r.x1 r.x2 t)) M ωIT)
    (hIT' : UCI (fun t => wF Xi Xid (mK c) (hp r.y2 r.x1 r.x2 t)) (M + 1) ωIT') :
    R.Eqv (wind1 (xiHolo hM) (mK c) hM (ctr a b) hc).re
      (R.ofQ 2 * (-R.integral hUB h4M hM.x2 + R.integral hUT h4M hM.x2 +
        -((R.ofQ r.y1 + -R.ofQ b) * (intI _ hIB h4M hM.x2).im) + (R.ofQ r.y2 + -R.ofQ b) * (intI _ hIT h4M hM.x2).im +
        -R.integral hWR hM.y1 hM.y2)) := by
  have hxR : R.Eqv (R.ofQ r.x1 + R.ofQ r.x2) (R.ofQ (invSucc 1)) := R.eqv_trans R.ofQ_add (R.ofQ_eqv hx)
  have lx := Q.le_of_lt r.hx
  have e := wind1_re_xi hM hx hlow ha0 hb0 hc hUB hUT hWR hWL hIB hIT
  have hUe : ∀ y : Q, ∀ s s', R.Eqv s s' → R.Eqv (sideUs Xi r y c s) (sideUs Xi r y c s') := fun y s s' h =>
    R.mul_respects (R.eqv_refl _) (R.logC_respects _ (normSq_respects (Xi_respects (hp_resp y r.x1 r.x2 h))))
  have hIe : ∀ y : Q, ∀ s s', R.Eqv s s' →
      R.Eqv (wF Xi Xid (mK c) (hp y r.x1 r.x2 s)).im (wF Xi Xid (mK c) (hp y r.x1 r.x2 s')).im := fun y s s' h =>
    (wXi_respects (mK c) (hp_resp y r.x1 r.x2 h)).2
  have range : ∀ q : Q, Q.Le (invSucc 3) q → Q.Le q r.x2 → Q.Le r.x1 q := fun q h _ =>
    Q.le_trans (Q.le_of_lt hx1) h
  have dB := R.integral_half hUB' hUB (hUe r.y1) hx hx1 hx2 hM.x1 hM.x2 h4M
    (fun q h1 h2 => sideUs_xi_even hxR r.y1 c (range q h1 h2) h2)
  have dT := R.integral_half hUT' hUT (hUe r.y2) hx hx1 hx2 hM.x1 hM.x2 h4M
    (fun q h1 h2 => sideUs_xi_even hxR r.y2 c (range q h1 h2) h2)
  have iB := R.integral_half (imUCI hIB') (imUCI hIB) (hIe r.y1) hx hx1 hx2 hM.x1 hM.x2 h4M
    (fun q h1 h2 => wXi_im_even hxR r.y1 (mK c) (range q h1 h2) h2)
  have iT := R.integral_half (imUCI hIT') (imUCI hIT) (hIe r.y2) hx hx1 hx2 hM.x1 hM.x2 h4M
    (fun q h1 h2 => wXi_im_even hxR r.y2 (mK c) (range q h1 h2) h2)
  have iB' : R.Eqv (intI _ hIB hM.x1 hM.x2).im ((intI _ hIB h4M hM.x2).im + (intI _ hIB h4M hM.x2).im) :=
    R.eqv_trans (intI_im hIB hM.x1 hM.x2) (R.eqv_trans iB (R.add_respects (R.eqv_symm (intI_im hIB h4M hM.x2))
      (R.eqv_symm (intI_im hIB h4M hM.x2))))
  have iT' : R.Eqv (intI _ hIT hM.x1 hM.x2).im ((intI _ hIT h4M hM.x2).im + (intI _ hIT h4M hM.x2).im) :=
    R.eqv_trans (intI_im hIT hM.x1 hM.x2) (R.eqv_trans iT (R.add_respects (R.eqv_symm (intI_im hIT h4M hM.x2))
      (R.eqv_symm (intI_im hIT h4M hM.x2))))
  refine R.eqv_trans e (R.eqv_trans (R.add_respects (R.add_respects (R.add_respects (R.add_respects
    (R.neg_respects dB) dT) (R.neg_respects (R.mul_respects (R.eqv_refl _) iB'))) (R.mul_respects (R.eqv_refl _) iT'))
    (R.eqv_refl _)) ?_)
  exact RE.eqv [R.integral hUB h4M hM.x2, R.integral hUT h4M hM.x2, R.ofQ r.y1 + -R.ofQ b,
      (intI _ hIB h4M hM.x2).im, R.ofQ r.y2 + -R.ofQ b, (intI _ hIT h4M hM.x2).im,
      R.integral hWR hM.y1 hM.y2]
    (e1 := .add (.add (.add (.add (.neg (.add (.var 0) (.var 0))) (.add (.var 1) (.var 1)))
      (.neg (.mul (.var 2) (.add (.var 3) (.var 3))))) (.mul (.var 4) (.add (.var 5) (.var 5)))) (.neg (.add (.var 6) (.var 6))))
    (e2 := .mul (.const 2) (.add (.add (.add (.add (.neg (.var 0)) (.var 1)) (.neg (.mul (.var 2) (.var 3))))
      (.mul (.var 4) (.var 5))) (.neg (.var 6)))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv
      simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, Int.natCast_mul, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl]; iring

end Cx

end TDLean.Constructive
