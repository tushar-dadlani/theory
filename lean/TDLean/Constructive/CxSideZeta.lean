/-
  TDLean.Constructive.CxSideZeta -- **the terms `Z_T`, `Z_B` of Turing's bound: `∫ log|ξ| − ∫ log|G|` along a horizontal
  side is `O(log T) + O(x₂)`** (W638, Turing's bound TB5, part 25).

  On a horizontal side `Im w = y` of Turing's rectangle `r` (for `ξ`) and of its right half `rHalf` (for `G`), at every
  rational `q ∈ [¼, x₂]` the difference of the `log|·|`-integrands is the `ζ`-part:
    `½ log|ξ(q + iy)|² − ½ log|G(q + iy)|² = ½ log|Z|²`
  for any value `Z` of `ζ(2q + 2iy)` bounded below (`Cx.zpart_pt`, from `Cx.xi_logsplit`, `Cx.zetaC_eqv2`; the cut-off
  of the logarithm is that of `Z`'s lower bound). Splitting `[¼, x₂]` at `17/20` (`R.integral_add`), the near part is
  `ζ` along the segment `σ ∈ [½, 17/10]` at the height `2y` (`Cx.zseg`, bounded by the unconditional-height estimate
  `Cx.side_zlow_bd`, passed in as `hN`), and the far part is `ζ` on `σ ∈ [17/10, 2x₂]` (`Cx.zfar`, `Cx.side_zfar_bd`):
    **`|∫_{¼}^{x₂} log|ξ| − ∫_{¼}^{x₂} log|G|| ≤ B_near + B_far`**   (`Cx.zside_bd`), `B_far` any bound for the far
    integral of `log|ζ|` taken at the rate `|ζ| ≥ 1/8` (`Cx.zfar_low7`); `Cx.side_zfar_bd` gives one linear in `x₂`.
  `Cx.side_zlow_bd` now also exports the lower bound `|ζ| ≥ 1/(zLB T + 1)` on its segment, which the split needs.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxTuringInst
import TDLean.Constructive.CxSideZLog
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

namespace Cx

theorem R.ucOn_negF {g : R → R} {M : Nat} {ω : Nat → Nat} (hg : R.UCOn g M ω) : R.UCOn (fun x => -g x) M ω :=
  fun k x y hx hy hxy => R.le_of_eqv_of_le (R.abs_respects (RE.eqv [g x, g y]
    (e1 := .add (.neg (.var 0)) (.neg (.neg (.var 1)))) (e2 := .neg (.add (.var 0) (.neg (.var 1)))) fun v => by qringc))
    (R.le_of_eqv_of_le (R.abs_neg_eqv _) (hg k x y hx hy hxy))

theorem zp_alg (B C : R) : R.Eqv (R.ofQ qhalf * (B + C) + -(R.ofQ qhalf * B)) (R.ofQ qhalf * C) :=
  RE.eqv [B, C] (e1 := .add (.mul (.const qhalf) (.add (.var 0) (.var 1))) (.neg (.mul (.const qhalf) (.var 0))))
    (e2 := .mul (.const qhalf) (.var 1)) fun v => by qringc

/-- `2q` as a point of `[a', b']` when `q ∈ [a, b]` and `2a = a'`, `2b = b'`. -/
theorem two_q_clamp {a b a' b' q : Q} (ha : Q.Eqv (qr 2 0 * a) a') (hb : Q.Eqv (qr 2 0 * b) b') (h1 : Q.Le a q)
    (h2 : Q.Le q b) : R.Eqv (R.clampQ a' b' (R.ofQ (qr 2 0) * R.ofQ q)) (R.ofQ (qr 2 0) * R.ofQ q) :=
  R.clampQ_eqv (R.le_trans (R.le_of_eqv (R.eqv_trans (R.ofQ_eqv (Q.eqv_symm ha)) (ofQ_mul2 _ _)))
      (R.mul_le_mul_left' qr2_nonneg (R.ofQ_le h1)))
    (R.le_trans (R.mul_le_mul_left' qr2_nonneg (R.ofQ_le h2))
      (R.le_of_eqv (R.eqv_trans (R.eqv_symm (ofQ_mul2 _ _)) (R.ofQ_eqv hb))))

/-- `w + w = 2q + 2iy` for the side point `w = q + iy`, as the point `2q` of a side at height `2y`. -/
theorem side_two_eqv {y a b a' b' hS q : Q} (hab1 : Q.Le a q) (hab2 : Q.Le q b) (ha : Q.Eqv (qr 2 0 * a) a')
    (hb : Q.Eqv (qr 2 0 * b) b') (hy : Q.Eqv (y + y) hS) {c d : Q} (hc : Q.Le c q) (hd : Q.Le q d) :
    Eqv (hp y c d (R.ofQ q) + hp y c d (R.ofQ q)) (hp hS a' b' (R.ofQ (qr 2 0) * R.ofQ q)) :=
  ⟨R.eqv_trans (R.add_respects (R.clampQ_eqv (R.ofQ_le hc) (R.ofQ_le hd)) (R.clampQ_eqv (R.ofQ_le hc) (R.ofQ_le hd)))
      (R.eqv_trans (RE.eqv [R.ofQ q] (e1 := .add (.var 0) (.var 0)) (e2 := .mul (.const (qr 2 0)) (.var 0))
        fun v => by simp only [RE.ev]; unfold Q.Eqv qr mq ofInt invSucc; simp only [Q.add_num, Q.add_den, Q.mul_num, Q.mul_den]; push_cast; iring)
      (R.eqv_symm (two_q_clamp ha hb hab1 hab2))),
    R.eqv_trans R.ofQ_add (R.ofQ_eqv hy)⟩

section
variable {j S : Nat} {rC : Rct} (hC : ∀ w, rC.In w → GD j S w)

/-- **The `ζ`-part of the `log|·|`-integrands at a side point**: `½ log|ξ|² − ½ log|G|² = ½ log|Z|²`. -/
theorem zpart_pt {r rg : Rct} {y q : Q} {c cG kz : Nat} (hr : Q.Le r.x1 q) (hr' : Q.Le q r.x2)
    (hg : Q.Le rg.x1 q) (hg' : Q.Le q rg.x2) (hFD : FD j S kz (hp y rg.x1 rg.x2 (R.ofQ q)))
    (hrC : rC.In (hp y rg.x1 rg.x2 (R.ofQ q)))
    (hG : R.Le (R.ofQ (invSucc cG)) (norm (GmT hC (hp y rg.x1 rg.x2 (R.ofQ q)))))
    (hX : R.Le (R.ofQ (invSucc c)) (norm (Xi (hp y r.x1 r.x2 (R.ofQ q)))))
    {Z : Cx} {cz : Nat} (hZ : R.Le (R.ofQ (invSucc cz)) (norm Z)) (hZe : Eqv (Zw hFD) Z) :
    R.Eqv (sideUs Xi r y c (R.ofQ q) + -sideUs (GmT hC) rg y cG (R.ofQ q)) (R.ofQ qhalf * R.logC (c2i cz) (normSq Z)) := by
  have e : Eqv (hp y r.x1 r.x2 (R.ofQ q)) (hp y rg.x1 rg.x2 (R.ofQ q)) :=
    ⟨R.eqv_trans (R.clampQ_eqv (R.ofQ_le hr) (R.ofQ_le hr')) (R.eqv_symm (R.clampQ_eqv (R.ofQ_le hg) (R.ofQ_le hg'))),
      R.eqv_refl _⟩
  have hX' := R.le_of_le_of_eqv hX (norm_respects (Xi_respects e))
  have hZw : R.Le (R.ofQ (invSucc (c2i cz))) (normSq (Zw hFD)) :=
    R.le_of_le_of_eqv (normSq_low hZ) (normSq_respects (eqv_symm hZe))
  have s := xi_logsplit hC hFD hrC (normSq_low hG) hZw (normSq_low hX')
  refine R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _)
    (R.eqv_trans (R.logC_respects _ (normSq_respects (Xi_respects e))) s)) (R.eqv_refl _)) ?_
  exact R.eqv_trans (zp_alg _ _) (R.mul_respects (R.eqv_refl _) (R.logC_respects _ (normSq_respects hZe)))

/-- **`Z_T`, `Z_B`: the `log|ζ|`-part of a horizontal side is `B_near + O(x₂)`.** -/
theorem zside_bd {r : Rct} (hx2 : Q.Lt (invSucc 3) r.x2) {M : Nat} (hM : r.Bd M)
    (h4M : Q.Le (Q.abs (invSucc 3)) (mq M)) (hx1q : Q.Le r.x1 (invSucc 3)) (h17 : Q.Lt (qr 17 19) r.x2)
    (h17M : Q.Le (Q.abs (qr 17 19)) (mq M)) {y : Q} {c cG : Nat}
    (hX : ∀ t, R.Le (R.ofQ (invSucc c)) (norm (Xi (hp y r.x1 r.x2 t))))
    (hG : ∀ t, R.Le (R.ofQ (invSucc cG)) (norm (GmT hC (hp y (invSucc 3) r.x2 t))))
    {kz : Nat} (hFD : ∀ t, FD j S kz (hp y (invSucc 3) r.x2 t)) (hrC : ∀ t, rC.In (hp y (invSucc 3) r.x2 t))
    {ωX ωG : Nat → Nat} (hUX : R.UCOn (sideUs Xi r y c) M ωX)
    (hUG : R.UCOn (sideUs (GmT hC) (rHalf r hx2) y cG) M ωG)
    {hS : Q} {H Bb cL : Nat} (hh1 : Q.Le 1 hS) (hhH : Q.Le (Q.abs hS) (mq H)) (hyS : Q.Eqv (y + y) hS)
    (hl : ∀ x, R.Le (R.ofQ (invSucc cL)) (norm (zseg hS H hh1 hhH x))) {Bn : R}
    (hN : ∀ {h : R → R} {M : Nat} {ωh : Nat → Nat} (hh : R.UCOn h M ωh) (h1 : Q.Le (Q.abs (invSucc 3)) (mq M))
      (h2 : Q.Le (Q.abs (qr 17 19)) (mq M)),
      (∀ q, Q.Le (invSucc 3) q → Q.Le q (qr 17 19) →
        R.Eqv (h (R.ofQ q)) (logAbsU (zseg hS H hh1 hhH) cL (R.ofQ (qr 2 0) * R.ofQ q))) →
      R.Le (R.abs (R.integral hh h1 h2)) Bn)
    (hb : Q.Le s17 (qr 2 0 * r.x2)) (hbB : Q.Le (Q.abs (qr 2 0 * r.x2)) (mq Bb))
    {BnF : R} (hF : ∀ {hS : Q} {H : Nat} (hhH : Q.Le (Q.abs hS) (mq H)) {h : R → R} {M : Nat} {ωh : Nat → Nat} (hh : R.UCOn h M ωh) (h1 : Q.Le (Q.abs (qr 17 19)) (mq M)) (h2 : Q.Le (Q.abs r.x2) (mq M)), (∀ q, Q.Le (qr 17 19) q → Q.Le q r.x2 → R.Eqv (h (R.ofQ q)) (logAbsU (zfar hS (qr 2 0 * r.x2) H Bb hb hbB hhH) 7 (R.ofQ (qr 2 0) * R.ofQ q))) → R.Le (R.abs (R.integral hh h1 h2)) BnF) :
    R.Le (R.abs (R.integral hUX h4M hM.x2 + -R.integral hUG h4M hM.x2)) (Bn + BnF) := by
  have q417 : Q.Lt (invSucc 3) (qr 17 19) := by unfold Q.Lt qr invSucc; decide
  have hd := R.ucOn_add hUX (R.ucOn_negF hUG)
  have hde : ∀ x x', R.Eqv x x' → R.Eqv (sideUs Xi r y c x + -sideUs (GmT hC) (rHalf r hx2) y cG x)
      (sideUs Xi r y c x' + -sideUs (GmT hC) (rHalf r hx2) y cG x') := fun x x' e =>
    R.add_respects (R.mul_respects (R.eqv_refl _) (R.logC_respects _ (normSq_respects (Xi_respects (hp_resp _ _ _ e)))))
      (R.neg_respects (R.mul_respects (R.eqv_refl _)
        (R.logC_respects _ (normSq_respects (GmT_resp hC (hp_resp _ _ _ e))))))
  have e1 := R.integral_sub_congr_on hUX hUG hd (Q.le_of_lt hx2) h4M hM.x2 fun q _ _ => R.eqv_refl _
  have e2 := R.integral_add hd hde h4M h17M hM.x2 q417 h17
  have pt := fun (q : Q) (h1 : Q.Le (invSucc 3) q) (h2 : Q.Le q r.x2) {Z : Cx} {cz : Nat}
      (hZ : R.Le (R.ofQ (invSucc cz)) (norm Z)) (hZe : Eqv (Zw (hFD (R.ofQ q))) Z) =>
    zpart_pt hC (r := r) (rg := rHalf r hx2) (Q.le_trans hx1q h1) h2 h1 h2 (hFD (R.ofQ q)) (hrC (R.ofQ q))
      (hG (R.ofQ q)) (hX (R.ofQ q)) hZ hZe
  have near := hN hd h4M h17M fun q h1 h2 => pt q h1 (Q.le_trans h2 (Q.le_of_lt h17)) (hl _) (by
    unfold zseg
    exact zetaC_eqv2 (side_two_eqv h1 h2 (by unfold Q.Eqv qr invSucc; decide) (by unfold Q.Eqv qr s17; decide) hyS
      h1 (Q.le_trans h2 (Q.le_of_lt h17))) _ _ _ _ _ _)
  have far := hF hhH hd h17M hM.x2 fun q h1 h2 =>
    pt q (Q.le_trans (Q.le_of_lt q417) h1) h2 (zfar_low7 hb hbB hhH _) (by
      unfold zfar
      exact zetaC_eqv2 (side_two_eqv h1 h2 (by unfold Q.Eqv qr s17; decide) (Q.eqv_refl _) hyS
        (Q.le_trans (Q.le_of_lt q417) h1) h2) _ _ _ _ _ _)
  refine R.le_of_eqv_of_le (R.abs_respects (R.eqv_trans (R.eqv_symm e1) e2))
    (R.le_trans (R.abs_add_le _ _) (R.add_le_add near far))

end

end Cx

end TDLean.Constructive
