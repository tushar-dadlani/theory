/-
  TDLean.PureReal.CSideBoxL -- **H244: a box of `ζ_C` from one Euler–Maclaurin piece, without importing the lines, with no
  axioms at all**: the statements `C.zcEL` and `C.zcBoxNL` are those of `C.zcE` and `C.zcBoxN` (`CSideBox308`), which
  imports `ZLine308` and `ZLine344` and so maps every `ZE308*`/`ZE344*` module (about 2.7 GB of oleans). A chunk that needs
  the box of one piece imports this module and that piece only, which keeps its memory well under the 8 GB cap.

  Guards: `TDLean/Audit/PureRealWave284.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CSideFarNum308

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

theorem sbxL_q {a : Q} {N0 : Nat} (h : Q.Le (a + 2) (qn (N0 + 2))) : Q.Le a (qn N0) := by
  have e : Q.Eqv (qn (N0 + 2)) (qn N0 + 2) := by pring
  exact Q.le_of_add_le_add_right (Q.le_of_le_of_eqv h e)

theorem sbxL_one {j : Nat} {s : C} (hσ : R.Le (R.ofQ 0) s.re) : R.Le (R.ofQ 1 + R.ofQ (invSucc j)) (s.re + R.ofQ (qn 4)) :=
  R.le_trans (R.add_le_add (R.ofQ_le (by decide : Q.Le 1 (qn 2))) (R.ofQ_le (Q.le_trans (Q.invSucc_le_one j) (by decide))))
    (R.le_trans (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (by decide : Q.Eqv (qn 2 + qn 2) (0 + qn 4)))))
      (R.le_trans (R.le_of_eqv (R.eqv_symm R.ofQ_add)) (R.add_le_add hσ (R.le_refl _))))

/-- **`ζ_E = ζ_C`** for the data of a certificate (any strip data on the `ζ_C` side). -/
theorem zcEL {j S N0 : Nat} {s : C} {σS : Q} (h0 : Q.Le 0 σS) (hS : R.Le (n1 s) (R.ofQ σS))
    (hσ : R.Le (R.ofQ 0) s.re) (a : CApart (s + -one)) (hN : Q.Le (σS + 2) (qn (N0 + 2)))
    (hs : ZStrip j s) (hS' : R.Le (n1 s) (R.ofQ (qn S))) (a' : Apart s (ofR (R.ofQ 1))) :
    Eqv (zetaE s h0 hS hσ a N0 hN) (zetaC j S s hs hS' a') :=
  zetaE_eqv_zetaC' h0 hS hσ a hN hs hS' a'
    (emtail_dbound (S := N0) (k := a'.k) (j := 0) (R.le_trans hS (R.ofQ_le (sbxL_q hN))) a'.bound (Nat.le_refl _)
      (sbxL_one hσ))

/-- **A certificate gives a box of `ζ_C`** over its σ-interval. -/
theorem zcBoxNL {σ1 σ2 τ p2 c : Q} {N0 J : Nat} {bs : Nat → TC.PBox} {ds : Nat → TC.TDP}
    (hterms : ∀ n, n ≤ N0 + 1 → TC.TermOK σ1 σ2 τ n (ds n) (bs n)) (hp2 : (ds (N0 + 1)).p2 = p2)
    (hok : ZOKN σ1 σ2 τ p2 N0 J bs c) {x : R} (hx1 : R.Le (R.ofQ σ1) x) (hx2 : R.Le x (R.ofQ σ2))
    {j S : Nat} (hs : ZStrip j ⟨x, R.ofQ τ⟩) (hS : R.Le (n1 ⟨x, R.ofQ τ⟩) (R.ofQ (qn S)))
    (a : Apart ⟨x, R.ofQ τ⟩ (ofR (R.ofQ 1))) :
    TC.InPB (zetaC j S ⟨x, R.ofQ τ⟩ hs hS a) (zBoxN σ1 σ2 τ p2 N0 J bs) :=
  inPB_eqv (eqv_symm (zcEL (zokN_h0 hok) (zokN_hS hok hx1 hx2) (zokN_hσ hok hx1) (normSqPB a) (zokN_hN hok) hs hS a))
    (zcertBoxN hterms hp2 hok hx1 hx2 (normSqPB a))

end C

end TDLean.PureReal
