/-
  TDLean.PureReal.CCountSym308 -- **H309: the zero count from the top-right side alone: `πn = Im R − 2 Im T`, with no axioms at all** (the parts of `TDLean.Constructive.CxCountSym` the
  height-308 chain uses).

  Guards: `TDLean/Audit/PureRealWave409.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CRightHalf308
import TDLean.PureReal.CXiHalf308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

set_option linter.unusedSimpArgs false

open Q (invSucc)
open R (qn)

namespace C

/-- The horizontal side at `−y` is the conjugate of the side at `y` (from `TDLean.Constructive.CxEFJoin1`). -/
theorem hp_conj (y a b : Q) (t : R) : Eqv (hp (-y) a b t) (conj (hp y a b t)) :=
  ⟨R.eqv_refl _, RE.eqv [] (e1 := .const (-y)) (e2 := .neg (.const y)) fun _ => Q.eqv_refl' _⟩

/-- `Im (2πi x) = 2π x` (from `TDLean.Constructive.CxCountSides`). -/
theorem c2pi_im' (x : R) : R.Eqv (c2pi * ofR x).im ((R.ofQ 2 * R.pi) * x) := by
  show R.Eqv (R.ofQ 0 * R.ofQ 0 + (R.pi + R.pi) * x) ((R.ofQ 2 * R.pi) * x)
  exact RE.eqvQ [R.pi, x] (e1 := .add (.mul (.const 0) (.const 0)) (.mul (.add (.var 0) (.var 0)) (.var 1)))
    (e2 := .mul (.mul (.const 2) (.var 0)) (.var 1)) (by decide +kernel)

/-- **The total winding integrand of `ξ` is conjugate-symmetric.** -/
theorem wXi_conj (m : Nat) (z : C) : Eqv (conj (wF Xi Xid m z)) (wF Xi Xid m (conj z)) :=
  eqv_trans (cj_mul _ _) (mul_respects (cj_Xid z) (eqv_trans (eqv_symm (kern_conj 0 m _)) (kern_respects 0 0 m (cj_Xi z))))

/-- **The bottom right half is the conjugate of the top right half** when `y₁ = −y₂`. -/
theorem rBot_conj {r : Rct} {M : Nat} (hM : r.Bd M) (m : Nat) (hc : Q.Le (Q.abs (invSucc 3)) (qn M))
    (hy1 : Q.Eqv r.y1 (-r.y2)) :
    Eqv (rBotR ((xiHolo hM).ucs m).2 hM hc) (conj (rTopR ((xiHolo hM).ucs m).2 hM hc)) :=
  eqv_symm (cj_intI _ _ hc hM.x2 fun u => eqv_trans (wXi_conj m _)
    (wXi_respects m (eqv_trans (eqv_symm (hp_conj r.y2 r.x1 r.x2 u)) ⟨R.eqv_refl _, R.ofQ_eqv (Q.eqv_symm' hy1)⟩)))

theorem count_alg (N P b ρ τ : R) (e : R.Eqv (R.ofQ 2 * P * N) (((b + ρ) + -τ) + ((b + ρ) + -τ)))
    (hb : R.Eqv b (-τ)) : R.Eqv (N * P) (ρ + -(τ + τ)) := by
  refine R.eqv_trans (RE.eqvQ [N, P] (e1 := .mul (.var 0) (.var 1))
    (e2 := .mul (.const (invSucc 1)) (.mul (.mul (.const 2) (.var 1)) (.var 0))) (by decide +kernel)) ?_
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_trans e (R.add_respects
    (R.add_respects (R.add_respects hb (R.eqv_refl _)) (R.eqv_refl _))
    (R.add_respects (R.add_respects hb (R.eqv_refl _)) (R.eqv_refl _))))) ?_
  exact RE.eqvQ [ρ, τ] (e1 := .mul (.const (invSucc 1)) (.add (.add (.add (.neg (.var 1)) (.var 0)) (.neg (.var 1)))
    (.add (.add (.neg (.var 1)) (.var 0)) (.neg (.var 1))))) (e2 := .add (.var 0) (.neg (.add (.var 1) (.var 1))))
    (by decide +kernel)

/-- **`π n = Im R − 2 Im T`** on the symmetric rectangle. -/
theorem count_sym {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) (c : Nat) (hlow : BdLowF r Xi c)
    (hc : Q.Le (Q.abs (invSucc 3)) (qn M)) (h1s : Q.Lt r.x1 (invSucc 3)) (h2 : Q.Lt (invSucc 3) r.x2)
    (hx : Q.Eqv (r.x1 + r.x2) (invSucc 1)) (hy : Q.Eqv (r.y1 + r.y2) 0) (hy1 : Q.Eqv r.y1 (-r.y2)) :
    ∃ n : Z, Eqv (xiCount hM c) (c2pi * ofR (R.ofQ (Q.ofZ n))) ∧
      R.Eqv (R.ofQ (Q.ofZ n) * R.pi)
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

end C

end TDLean.PureReal
