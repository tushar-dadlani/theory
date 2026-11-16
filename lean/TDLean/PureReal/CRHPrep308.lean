/-
  TDLean.PureReal.CRHPrep308 -- **H280: the inputs of the RH-to-308 assembly not covered elsewhere, with no axioms at all**
  (from `TDLean.Constructive.CxTuringZRe`, `CxTuringZRe308`, `CxTuringZRe344` and `CxTuring100`):
  `ZReNum y 3` from a segment bound at `T = y + y` (`C.zre_num_of`), the instances `C.zre154`, `C.zre172` from the
  pure segment bounds `C.zsegHalf308`, `C.zsegHalf344`, and the winding hypothesis `hnz` of Turing's criterion
  (`C.hnz_of`).

  Guards: `TDLean/Audit/PureRealWave327.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CSideBox308
import TDLean.PureReal.CXiLowWide308
import TDLean.PureReal.CWindNonneg308
import TDLean.PureReal.CWindLin308
import TDLean.PureReal.CWindIter308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-- `ζ` does not depend on its domain data (a local copy of `C.zetaC_eqv2`). -/
theorem rhp_zetaC_eqv2 {j S j' S' : Nat} {s s' : C} (h : Eqv s s') (hs : ZStrip j s) (hS : R.Le (n1 s) (R.ofQ (qn S)))
    (a : Apart s (ofR (R.ofQ 1))) (hs' : ZStrip j' s') (hS' : R.Le (n1 s') (R.ofQ (qn S')))
    (a' : Apart s' (ofR (R.ofQ 1))) : Eqv (zetaC j S s hs hS a) (zetaC j' S' s' hs' hS' a') :=
  add_respects (inv_resp (add_respects h (eqv_refl _)) _ _) (eta_eqv _ _ _ _ h)

/-- A segment bound at `T = y + y` is the input `ZReNum y 3` of `xi_low_wide`. -/
theorem zre_num_of {y t : Q} (hyt : Q.Eqv (y + y) t) (hseg : ZSegHalf t) : ZReNum y 3 := by
  intro x h1 h2 j S hs hS a
  have e : Eqv (⟨x, R.ofQ (y + y)⟩ : C) ⟨x, R.ofQ t⟩ := ⟨R.eqv_refl _, R.ofQ_eqv hyt⟩
  have hS' : R.Le (n1 ⟨x, R.ofQ t⟩) (R.ofQ (qn S)) := R.le_trans (R.le_of_eqv (n1_respects (eqv_symm e))) hS
  have a' : Apart ⟨x, R.ofQ t⟩ (ofR (R.ofQ 1)) := Apart0.congr a (add_respects e (eqv_refl _))
  have hs' : ZStrip j ⟨x, R.ofQ t⟩ := hs
  refine R.le_trans (R.ofQ_le (Q.invSucc_anti (by decide : 1 ≤ 3))) ?_
  exact R.le_of_le_of_eqv (hseg h1 h2 hs' hS' a') (rhp_zetaC_eqv2 (eqv_symm e) _ _ _ _ _ _).1

/-- **`Re ζ(σ + 308i) ≥ ½`**, the input at height `308`. -/
theorem zre154 : ZReNum (154 : Q) 3 := zre_num_of (by decide) zsegHalf308

/-- **`Re ζ(σ + 344i) ≥ ½`**, the input at height `344`. -/
theorem zre172 : ZReNum (172 : Q) 3 := zre_num_of (by decide) zsegHalf344

theorem rhp_le_two_succ (a : Nat) : a ≤ 2 * a + 1 :=
  have e : a + a = 2 * a := by nring
  Nat.le_succ_of_le (e ▸ Nat.le_add_right a a)

/-- **The winding hypothesis `hnz` of Turing's criterion**: `∮ ξ'/ξ = 2πi·n`, `n : Nat`, at the kernel index the
  criterion uses (`wind_nonneg` at a larger index, then `windI_mod`). -/
theorem hnz_of {r : Rct} {M c : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) (hlow : BdLowF r Xi c) {x0 y0 : Q} {Kq B0 : Nat}
    (hxq : Q.Le (Q.abs x0) (qn B0)) (hyq : Q.Le (Q.abs y0) (qn B0))
    (hin : ∀ z, r.In z → R.Le (n1 (z + -ctr x0 y0)) (R.ofQ (qn (Kq + 1) * invSucc 7))) :
    ∃ nt : Nat, Eqv (windI (xiHolo hM) (2 * (2 * c + 1) + 1 + 1) hM) (c2pi * ofR (R.ofQ (qn nt))) := by
  have hin4 : ∀ z, r.In z → R.Le (n1 (z + -ctr x0 y0)) (R.ofQ (qn (Kq + 1) * invSucc 3)) := fun z hz =>
    R.le_trans (hin z hz) (R.ofQ_le (Q.mul_le_mul_left' (Q.ofNat_nonneg _) (Q.invSucc_anti (by decide : 3 ≤ 7))))
  obtain ⟨n, hn⟩ := wind_nonneg (xiHolo hM) (xiHolo (bigSq_bd hxq hyq (4 * pw32 0 Kq - 1))) (hin_lift hin4 0)
    (hsub_sq x0 y0 0 Kq) (E' := 2 * (2 * (2 * c + 1) + 1) + 1) (Nat.le_refl _) hM hM1 hlow
  exact ⟨n, eqv_trans (windI_mod (xiHolo hM) (E1 := 2 * (2 * c + 1) + 1) (E2 := 2 * (2 * (2 * c + 1) + 1) + 1)
    (Nat.le_refl _) (rhp_le_two_succ _) hM hlow) hn⟩

end C

end TDLean.PureReal
