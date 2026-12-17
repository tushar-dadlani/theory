/-
  TDLean.Constructive.CxCountSym -- **the zero count from the top-right side alone: `πn = Im R − 2 Im T`** (W628,
  Turing's bound TB5, part 15).

  On the symmetric rectangle `[½ − x₂, x₂] × [−Y, Y]` (`w = s/2`) the count `n` of zeros of `ξ` satisfies
  `2πi n = ∮ ξ'/ξ = 2(B + R − T)` (`Cx.xiCount_right`: the right halves of the bottom and top sides and the right side). By
  `ξ(w̄) = conj ξ(w)` the total winding integrand is conjugate-symmetric (`Cx.wXi_conj`), so the bottom half is the
  conjugate of the top half (`Cx.rBot_conj`, through `Cx.cj_intI`), `Im B = −Im T`, and

    **`π n = Im R − 2 Im T`**   (`Cx.count_sym`),

  with no condition on `ζ` (unlike `Cx.count_formula`, which needs `Re ζ > 0` on the top side). This is the exact
  relation that turns the bottom side of Turing's rectangle at height `Y` into the zero count `N(2Y)`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxCountSides
import TDLean.Constructive.CxXiFirst
import TDLean.Constructive.CxEFConj
import TDLean.Constructive.CxEFJoin1
import TDLean.Core.Ring

namespace TDLean.Constructive

set_option linter.unusedSimpArgs false

open Q

namespace Cx

/-- **The total winding integrand of `ξ` is conjugate-symmetric.** -/
theorem wXi_conj (m : Nat) (z : Cx) : Eqv (conj (wF Xi Xid m z)) (wF Xi Xid m (conj z)) :=
  eqv_trans (cj_mul _ _) (mul_respects (cj_Xid z) (eqv_trans (eqv_symm (kern_conj 0 m _)) (kern_respects 0 0 m (cj_Xi z))))

/-- **The bottom right half is the conjugate of the top right half** when `y₁ = −y₂`. -/
theorem rBot_conj {r : Rct} {M : Nat} (hM : r.Bd M) (m : Nat) (hc : Q.Le (Q.abs (invSucc 3)) (mq M))
    (hy1 : Q.Eqv r.y1 (-r.y2)) :
    Eqv (rBotR ((xiHolo hM).ucs m).2 hM hc) (conj (rTopR ((xiHolo hM).ucs m).2 hM hc)) :=
  eqv_symm (cj_intI _ _ hc hM.x2 fun u => eqv_trans (wXi_conj m _)
    (wXi_respects m (eqv_trans (eqv_symm (hp_conj r.y2 r.x1 r.x2 u)) ⟨R.eqv_refl _, R.ofQ_eqv (Q.eqv_symm hy1)⟩)))

theorem count_alg (N P b ρ τ : R) (e : R.Eqv (R.ofQ 2 * P * N) (((b + ρ) + -τ) + ((b + ρ) + -τ)))
    (hb : R.Eqv b (-τ)) : R.Eqv (N * P) (ρ + -(τ + τ)) := by
  refine R.eqv_trans (RE.eqv [N, P] (e1 := .mul (.var 0) (.var 1))
    (e2 := .mul (.const (invSucc 1)) (.mul (.mul (.const 2) (.var 1)) (.var 0))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv invSucc; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
        Int.natCast_mul, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; push_cast; iring) ?_
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_trans e (R.add_respects
    (R.add_respects (R.add_respects hb (R.eqv_refl _)) (R.eqv_refl _))
    (R.add_respects (R.add_respects hb (R.eqv_refl _)) (R.eqv_refl _))))) ?_
  exact RE.eqv [ρ, τ] (e1 := .mul (.const (invSucc 1)) (.add (.add (.add (.neg (.var 1)) (.var 0)) (.neg (.var 1)))
    (.add (.add (.neg (.var 1)) (.var 0)) (.neg (.var 1))))) (e2 := .add (.var 0) (.neg (.add (.var 1) (.var 1))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv invSucc; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
        Int.natCast_mul, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; push_cast; iring

/-- **`π n = Im R − 2 Im T`** on the symmetric rectangle. -/
theorem count_sym {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) (c : Nat) (hlow : BdLowF r Xi c)
    (hc : Q.Le (Q.abs (invSucc 3)) (mq M)) (h1s : Q.Lt r.x1 (invSucc 3)) (h2 : Q.Lt (invSucc 3) r.x2)
    (hx : Q.Eqv (r.x1 + r.x2) (invSucc 1)) (hy : Q.Eqv (r.y1 + r.y2) 0) (hy1 : Q.Eqv r.y1 (-r.y2)) :
    ∃ n : Int, Eqv (xiCount hM c) (c2pi * ofR (R.ofQ (ofInt n))) ∧
      R.Eqv (R.ofQ (ofInt n) * R.pi)
        ((rRgt ((xiHolo hM).ucs (2 * (2 * c + 1) + 1 + 1)).2 hM).im +
          -((rTopR ((xiHolo hM).ucs (2 * (2 * c + 1) + 1 + 1)).2 hM hc).im +
            (rTopR ((xiHolo hM).ucs (2 * (2 * c + 1) + 1 + 1)).2 hM hc).im)) := by
  obtain ⟨n, hn⟩ := xi_count_int hM hM1 hlow
  refine ⟨n, hn, ?_⟩
  have hR := xiCount_right hM c hx hy hc h1s h2
  have hB := rBot_conj hM (2 * (2 * c + 1) + 1 + 1) hc hy1
  have e := (eqv_trans (eqv_symm hn) hR).2
  generalize rTopR ((xiHolo hM).ucs (2 * (2 * c + 1) + 1 + 1)).2 hM hc = T at e hB ⊢
  generalize rRgt ((xiHolo hM).ucs (2 * (2 * c + 1) + 1 + 1)).2 hM = Rt at e ⊢
  generalize rBotR ((xiHolo hM).ucs (2 * (2 * c + 1) + 1 + 1)).2 hM hc = B at e hB
  exact count_alg _ _ B.im Rt.im T.im (R.eqv_trans (R.eqv_symm (c2pi_im' _)) e) hB.2

end Cx

end TDLean.Constructive
