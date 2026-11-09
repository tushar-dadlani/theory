/-
  TDLean.PureReal.CSideBox308 -- **H242: boxes of `ζ` and `Re ζ ≥ ½` on the near sides at heights 308 and 344, with no
  axioms at all**: the Euler–Maclaurin certificates of the pure tower agree with the continuation `ζ_C` for any strip
  data (`C.zcE`, through `C.zetaE_eqv_zetaC'`), so every `ZE308*`/`ZE344*` piece gives a box of `ζ_C(x + iτ)` over its
  σ-interval (`C.zcBoxN`); and `½ ≤ Re ζ_C(x + iτ)` on `[½, 33/16]` at `τ = 308, 344` (`C.zsegHalf308`,
  `C.zsegHalf344`, from `PZLine308.re_zeta_ge`, `PZLine344.re_zeta_ge`), hence `|ζ| ≥ ½` along the near segment
  (`C.zseg_low_of`) — the inputs of `C.side_num_bd` and `C.piece_logbox` (W739's `zseg308`, `zseg_low_of`, `qb308_*`).

  Guards: `TDLean/Audit/PureRealWave282.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CSideFarNum308
import TDLean.PureReal.ZLine308
import TDLean.PureReal.ZLine344

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

theorem sbx_q {a : Q} {N0 : Nat} (h : Q.Le (a + 2) (qn (N0 + 2))) : Q.Le a (qn N0) := by
  have e : Q.Eqv (qn (N0 + 2)) (qn N0 + 2) := by pring
  exact Q.le_of_add_le_add_right (Q.le_of_le_of_eqv h e)

theorem sbx_one {j : Nat} {s : C} (hσ : R.Le (R.ofQ 0) s.re) : R.Le (R.ofQ 1 + R.ofQ (invSucc j)) (s.re + R.ofQ (qn 4)) :=
  R.le_trans (R.add_le_add (R.ofQ_le (by decide : Q.Le 1 (qn 2))) (R.ofQ_le (Q.le_trans (Q.invSucc_le_one j) (by decide))))
    (R.le_trans (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (by decide : Q.Eqv (qn 2 + qn 2) (0 + qn 4)))))
      (R.le_trans (R.le_of_eqv (R.eqv_symm R.ofQ_add)) (R.add_le_add hσ (R.le_refl _))))

/-- **`ζ_E = ζ_C`** for the data of a certificate (any strip data on the `ζ_C` side). -/
theorem zcE {j S N0 : Nat} {s : C} {σS : Q} (h0 : Q.Le 0 σS) (hS : R.Le (n1 s) (R.ofQ σS))
    (hσ : R.Le (R.ofQ 0) s.re) (a : CApart (s + -one)) (hN : Q.Le (σS + 2) (qn (N0 + 2)))
    (hs : ZStrip j s) (hS' : R.Le (n1 s) (R.ofQ (qn S))) (a' : Apart s (ofR (R.ofQ 1))) :
    Eqv (zetaE s h0 hS hσ a N0 hN) (zetaC j S s hs hS' a') :=
  zetaE_eqv_zetaC' h0 hS hσ a hN hs hS' a'
    (emtail_dbound (S := N0) (k := a'.k) (j := 0) (R.le_trans hS (R.ofQ_le (sbx_q hN))) a'.bound (Nat.le_refl _)
      (sbx_one hσ))

/-- **A certificate gives a box of `ζ_C`** over its σ-interval. -/
theorem zcBoxN {σ1 σ2 τ p2 c : Q} {N0 J : Nat} {bs : Nat → TC.PBox} {ds : Nat → TC.TDP}
    (hterms : ∀ n, n ≤ N0 + 1 → TC.TermOK σ1 σ2 τ n (ds n) (bs n)) (hp2 : (ds (N0 + 1)).p2 = p2)
    (hok : ZOKN σ1 σ2 τ p2 N0 J bs c) {x : R} (hx1 : R.Le (R.ofQ σ1) x) (hx2 : R.Le x (R.ofQ σ2))
    {j S : Nat} (hs : ZStrip j ⟨x, R.ofQ τ⟩) (hS : R.Le (n1 ⟨x, R.ofQ τ⟩) (R.ofQ (qn S)))
    (a : Apart ⟨x, R.ofQ τ⟩ (ofR (R.ofQ 1))) :
    TC.InPB (zetaC j S ⟨x, R.ofQ τ⟩ hs hS a) (zBoxN σ1 σ2 τ p2 N0 J bs) :=
  inPB_eqv (eqv_symm (zcE (zokN_h0 hok) (zokN_hS hok hx1 hx2) (zokN_hσ hok hx1) (normSqPB a) (zokN_hN hok) hs hS a))
    (zcertBoxN hterms hp2 hok hx1 hx2 (normSqPB a))

/-- `½ ≤ Re ζ_C(x + iτ)` on `[½, 33/16]`. -/
abbrev ZSegHalf (t : Q) : Prop :=
  ∀ {x : R}, R.Le (R.ofQ (invSucc 1)) x → R.Le x (R.ofQ (Q.frac 33 15)) → ∀ {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ t⟩) (hS : R.Le (n1 ⟨x, R.ofQ t⟩) (R.ofQ (qn S)))
    (a : Apart ⟨x, R.ofQ t⟩ (ofR (R.ofQ 1))), R.Le (R.ofQ (invSucc 1)) (zetaC j S ⟨x, R.ofQ t⟩ hs hS a).re

theorem zsegHalf308 : ZSegHalf PZLine308.tau := fun {x} h1 h2 {j S} hs hS a => by
  have hx1 : R.Le (R.ofQ PZLine308.sL) x := R.le_trans (R.ofQ_le (by decide)) h1
  have hx2 : R.Le x (R.ofQ PZLine308.sR) := R.le_trans h2 (R.ofQ_le (by decide))
  exact R.le_trans (R.ofQ_le (by decide)) (R.le_of_le_of_eqv (PZLine308.re_zeta_ge hx1 hx2 (normSqPB a))
    (zcE PZLine308.h0 (PZLine308.hS hx1 hx2) (PZLine308.hσ hx1) (normSqPB a) PZLine308.hN hs hS a).1)

theorem zsegHalf344 : ZSegHalf PZLine344.tau := fun {x} h1 h2 {j S} hs hS a => by
  have hx1 : R.Le (R.ofQ PZLine344.sL) x := R.le_trans (R.ofQ_le (by decide)) h1
  have hx2 : R.Le x (R.ofQ PZLine344.sR) := R.le_trans h2 (R.ofQ_le (by decide))
  exact R.le_trans (R.ofQ_le (by decide)) (R.le_of_le_of_eqv (PZLine344.re_zeta_ge hx1 hx2 (normSqPB a))
    (zcE PZLine344.h0 (PZLine344.hS hx1 hx2) (PZLine344.hσ hx1) (normSqPB a) PZLine344.hN hs hS a).1)

/-- **`|ζ| ≥ ½` along the near segment** from `ZSegHalf`. -/
theorem zseg_low_of {h : Q} {H : Nat} (hh1 : Q.Le 1 h) (hhH : Q.Le (Q.abs h) (qn H)) (hseg : ZSegHalf h) (x : R) :
    R.Le (R.ofQ (invSucc 1)) (n1 (zseg h H hh1 hhH x)) :=
  R.le_trans (hseg (x := R.clampQ (invSucc 1) s17 x) (R.clampQ_lo _ _ x)
    (R.le_trans (R.clampQ_hi q_half_le_s17 x) (R.ofQ_le (by decide))) (zsp_strip h x) (zsp_norm hhH x) ⟨0, zsp_far hh1 x⟩)
    (R.le_trans (R.le_abs_self' _) (abs_re_le _))

end C

end TDLean.PureReal
