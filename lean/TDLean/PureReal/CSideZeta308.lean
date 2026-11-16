/-
  TDLean.PureReal.CSideZeta308 -- **H338: the terms `Z_T`, `Z_B` of Turing's bound: `∫ log|ξ| − ∫ log|G|` along a horizontal side is `O(log T) + O(x₂)`, with no axioms at all** (the parts of `TDLean.Constructive.CxSideZeta` the
  height-308 chain uses).

  Guards: `TDLean/Audit/PureRealWave438.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CRgtWeightL308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

theorem R.ucOn_negF {g : R → R} {M : Nat} {ω : Nat → Nat} (hg : R.UCOn g M ω) : R.UCOn (fun x => -g x) M ω :=
  fun k x y hx hy hxy => R.le_of_eqv_of_le (R.abs_respects (RE.eqvQ [g x, g y]
    (e1 := .add (.neg (.var 0)) (.neg (.neg (.var 1)))) (e2 := .neg (.add (.var 0) (.neg (.var 1)))) (by decide +kernel)))
    (R.le_of_eqv_of_le (R.abs_neg_eqv _) (hg k x y hx hy hxy))

theorem zp_alg (B D : R) : R.Eqv (R.ofQ C.qhalf * (B + D) + -(R.ofQ C.qhalf * B)) (R.ofQ C.qhalf * D) :=
  RE.eqvQ [B, D, R.ofQ C.qhalf]
      (e1 := .add (.mul (.var 2) (.add (.var 0) (.var 1))) (.neg (.mul (.var 2) (.var 0))))
      (e2 := .mul (.var 2) (.var 1))
      (by decide +kernel)

/-- `2q` as a point of `[a', b']` when `q ∈ [a, b]` and `2a = a'`, `2b = b'`. -/
theorem two_q_clamp {a b a' b' q : Q} (ha : Q.Eqv (qr 2 0 * a) a') (hb : Q.Eqv (qr 2 0 * b) b') (h1 : Q.Le a q)
    (h2 : Q.Le q b) : R.Eqv (R.clampQ a' b' (R.ofQ (qr 2 0) * R.ofQ q)) (R.ofQ (qr 2 0) * R.ofQ q) :=
  R.clampQ_eqv (R.le_trans (R.le_of_eqv (R.eqv_trans (R.ofQ_eqv (Q.eqv_symm' ha)) (ofQ_mul2 _ _)))
      (R.mul_le_mul_left qr2_nonneg (R.ofQ_le h1)))
    (R.le_trans (R.mul_le_mul_left qr2_nonneg (R.ofQ_le h2))
      (R.le_of_eqv (R.eqv_trans (R.eqv_symm (ofQ_mul2 _ _)) (R.ofQ_eqv hb))))

/-- `w + w = 2q + 2iy` for the side point `w = q + iy`, as the point `2q` of a side at height `2y`. -/
theorem csidez_re1 (v0 : Q) :
    Q.Eqv ((v0) + (v0)) ((qr 2 0) * (v0)) := by pring

theorem side_two_eqv {y a b a' b' hS q : Q} (hab1 : Q.Le a q) (hab2 : Q.Le q b) (ha : Q.Eqv (qr 2 0 * a) a')
    (hb : Q.Eqv (qr 2 0 * b) b') (hy : Q.Eqv (y + y) hS) {c d : Q} (hc : Q.Le c q) (hd : Q.Le q d) :
    Eqv (hp y c d (R.ofQ q) + hp y c d (R.ofQ q)) (hp hS a' b' (R.ofQ (qr 2 0) * R.ofQ q)) :=
  ⟨R.eqv_trans (R.add_respects (R.clampQ_eqv (R.ofQ_le hc) (R.ofQ_le hd)) (R.clampQ_eqv (R.ofQ_le hc) (R.ofQ_le hd)))
      (R.eqv_trans (RE.eqv [R.ofQ q] (e1 := .add (.var 0) (.var 0)) (e2 := .mul (.const (qr 2 0)) (.var 0))
        fun v => csidez_re1 (v 0))
      (R.eqv_symm (two_q_clamp ha hb hab1 hab2))),
    R.eqv_trans R.ofQ_add (R.ofQ_eqv hy)⟩

section
variable {j S : Nat} {rC : Rct} (hC : ∀ w, rC.In w → GD j S w)

/-- **The `ζ`-part of the `log|·|`-integrands at a side point**: `½ log|ξ|² − ½ log|G|² = ½ log|Z|²`. -/
theorem zpart_pt {r rg : Rct} {y q : Q} {c cG kz : Nat} (hr : Q.Le r.x1 q) (hr' : Q.Le q r.x2)
    (hg : Q.Le rg.x1 q) (hg' : Q.Le q rg.x2) (hFD : FD j S kz (hp y rg.x1 rg.x2 (R.ofQ q)))
    (hrC : rC.In (hp y rg.x1 rg.x2 (R.ofQ q)))
    (hG : R.Le (R.ofQ (invSucc cG)) (n1 (GmT hC (hp y rg.x1 rg.x2 (R.ofQ q)))))
    (hX : R.Le (R.ofQ (invSucc c)) (n1 (Xi (hp y r.x1 r.x2 (R.ofQ q)))))
    {Z : C} {cz : Nat} (hZ : R.Le (R.ofQ (invSucc cz)) (n1 Z)) (hZe : Eqv (Zw hFD) Z) :
    R.Eqv (sideUs Xi r y c (R.ofQ q) + -sideUs (GmT hC) rg y cG (R.ofQ q)) (R.ofQ C.qhalf * R.logC (c2i cz) (normSq Z)) := by
  have e : Eqv (hp y r.x1 r.x2 (R.ofQ q)) (hp y rg.x1 rg.x2 (R.ofQ q)) :=
    ⟨R.eqv_trans (R.clampQ_eqv (R.ofQ_le hr) (R.ofQ_le hr')) (R.eqv_symm (R.clampQ_eqv (R.ofQ_le hg) (R.ofQ_le hg'))),
      R.eqv_refl _⟩
  have hX' := R.le_of_le_of_eqv hX (n1_respects (Xi_respects e))
  have hZw : R.Le (R.ofQ (invSucc (c2i cz))) (normSq (Zw hFD)) :=
    R.le_of_le_of_eqv (normSq_low hZ) (normSq_respects (eqv_symm hZe))
  have s := xi_logsplit hC hFD hrC (normSq_low hG) hZw (normSq_low hX')
  refine R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _)
    (R.eqv_trans (R.logC_respects _ (normSq_respects (Xi_respects e))) s)) (R.eqv_refl _)) ?_
  exact R.eqv_trans (zp_alg _ _) (R.mul_respects (R.eqv_refl _) (R.logC_respects _ (normSq_respects hZe)))

end

end C

end TDLean.PureReal
