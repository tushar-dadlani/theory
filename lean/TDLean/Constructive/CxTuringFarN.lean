/-
  TDLean.Constructive.CxTuringFarN -- **Turing's criterion with the far part of each side per height** (W694).

  In the chain `zside_bd` → `turing_moment_bound` → `turing_partial` → `turing_certify` → `turing_certify_uc` → the
  numeric-side criteria of W690 (`turing_certify_logT_num`, `_dom_num`, `_gam_num`), the far part
  `∫_{17/20}^{x₂} log |ζ(2t + ih)| dt` of a horizontal side was one hypothesis `hF` for *every* height `h` with one
  bound `BnF`, so it could only be discharged by theory (`side_zfar_dec`, `179/10 + (x₂ − 8)/8000`, four times
  about `17.9` in the budget). `zside_bd` only ever applies it at its own side's height, so here the chain is
  restated (generated from the originals) with two hypotheses, `hFB` at `σB` and `hFT` at `σT`, with their own
  bounds `BnFB`, `BnFT`; every other hypothesis is unchanged. `turing_certify_wideF` is `turing_certify_wide`
  (W691) in this form.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxXiLowWide

namespace TDLean.Constructive

open Q

namespace Cx

set_option linter.style.longLine false

section
variable {j S : Nat} {rC : Rct} (hC : ∀ w, rC.In w → GD j S w)

/-- `zside_bd` with the far bound at this side’s height only. -/
theorem zside_bdF {r : Rct} (hx2 : Q.Lt (invSucc 3) r.x2) {M : Nat} (hM : r.Bd M)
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
    {BnF : R} (hF : ∀ {h : R → R} {M : Nat} {ωh : Nat → Nat} (hh : R.UCOn h M ωh) (h1 : Q.Le (Q.abs (qr 17 19)) (mq M)) (h2 : Q.Le (Q.abs r.x2) (mq M)), (∀ q, Q.Le (qr 17 19) q → Q.Le q r.x2 → R.Eqv (h (R.ofQ q)) (logAbsU (zfar hS (qr 2 0 * r.x2) H Bb hb hbB hhH) 7 (R.ofQ (qr 2 0) * R.ofQ q))) → R.Le (R.abs (R.integral hh h1 h2)) BnF) :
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
  have far := hF hd h17M hM.x2 fun q h1 h2 =>
    pt q (Q.le_trans (Q.le_of_lt q417) h1) h2 (zfar_low7 hb hbB hhH _) (by
      unfold zfar
      exact zetaC_eqv2 (side_two_eqv h1 h2 (by unfold Q.Eqv qr s17; decide) (Q.eqv_refl _) hyS
        (Q.le_trans (Q.le_of_lt q417) h1) h2) _ _ _ _ _ _)
  refine R.le_of_eqv_of_le (R.abs_respects (R.eqv_trans (R.eqv_symm e1) e2))
    (R.le_trans (R.abs_add_le _ _) (R.add_le_add near far))

end

set_option linter.unusedVariables false in
theorem turing_moment_boundF {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M)
    (hx : Q.Eqv (r.x1 + r.x2) (invSucc 1)) (hx1 : Q.Lt r.x1 (invSucc 3)) (hx2 : Q.Lt (invSucc 3) r.x2)
    (h4M : Q.Le (Q.abs (invSucc 3)) (mq M)) (hy0 : Q.Lt 0 r.y1)
    {c : Nat} (hlow : BdLowF r Xi c) (hlowl : BdLowF (rLow r hy0) Xi c)
    (hlowR : ∀ t, R.Le (R.ofQ (invSucc c)) (norm (Xi (vp r.x2 0 r.y1 t))))
    {k : Nat} (h14 : Q.Le (invSucc 3) r.x2) (hk : Q.Le (invSucc k) (r.x2 + -invSucc 1))
    (he : Q.Le (invSucc 1) (r.x2 + -invSucc 1)) (hZx : Q.Le (mq Z0) r.x2) (hσ : Q.Le (mq sig0) (r.x2 + r.x2))
    {n : Nat} (hn : 2 ≤ n) (hσn : Q.Le (mq (2 + n)) (r.x2 + r.x2))
    {Ba Bb Bc : Nat} (ha0 : Q.Le (Q.abs (invSucc 3)) (mq Ba)) (hb0 : Q.Le (Q.abs r.y2) (mq Bb))
    (hc : R.Le (norm (ctr (invSucc 3) r.y2)) (R.ofQ (mq Bc)))
    {j S K : Nat} {rC rB : Rct} (hC : ∀ w, rC.In w → GD j S w) {m m' : Nat}
    (hsubB : ∀ z, rB.In z → ∀ w, DB z m w → rC.In w)
    (hsubR : ∀ z, (rHalf r hx2).In z → ∀ w, DB z m' w → rB.In w)
    (hxK : Q.Le r.x2 (mq K)) (hy2 : Q.Le (mq 2) r.y1)
    {kG eG : Nat} (hkG : Q.Le (invSucc kG) r.y1) (heG : Q.Le (invSucc eG) r.y1) (hZy : Q.Le (mq Z0) r.y1)
    {jw Sw kw ew Sw' : Nat} (hS1 : 1 ≤ Sw) (hSw : 1 ≤ Sw')
    (hw : ∀ s : Q, Q.Le (invSucc 3) s → Q.Le s r.x2 → FD (2 * jw + 1) Sw kw (hp r.y1 (invSucc 3) r.x2 (R.ofQ s)))
    (hw2 : ∀ s : Q, Q.Le (invSucc 3) s → Q.Le s r.x2 → LD ew Sw' (-cI * (hp r.y1 (invSucc 3) r.x2 (R.ofQ s) + -hf)))
    (hwZ : ∀ s : Q, Q.Le (invSucc 3) s → Q.Le s r.x2 →
      R.Le (R.ofQ (mq Z0)) (norm (hp r.y1 (invSucc 3) r.x2 (R.ofQ s))))
    {ωB ωB' ωT ωT' ωR ωL ωIB ωIB' ωIT ωIT' : Nat → Nat}
    (hUB : R.UCOn (sideUs Xi r r.y1 c) M ωB) (hUB' : R.UCOn (sideUs Xi r r.y1 c) (M + 1) ωB')
    (hUT : R.UCOn (sideUs Xi r r.y2 c) M ωT) (hUT' : R.UCOn (sideUs Xi r r.y2 c) (M + 1) ωT')
    (hWR : R.UCOn (fun t => (t + -R.ofQ r.y2) * (wF Xi Xid (mK c) (vp r.x2 r.y1 r.y2 t)).re) M ωR)
    (hWL : R.UCOn (fun t => (t + -R.ofQ r.y2) * (wF Xi Xid (mK c) (vp r.x1 r.y1 r.y2 t)).re) M ωL)
    (hIB : UCI (fun t => wF Xi Xid (mK c) (hp r.y1 r.x1 r.x2 t)) M ωIB)
    (hIB' : UCI (fun t => wF Xi Xid (mK c) (hp r.y1 r.x1 r.x2 t)) (M + 1) ωIB')
    (hIT : UCI (fun t => wF Xi Xid (mK c) (hp r.y2 r.x1 r.x2 t)) M ωIT)
    (hIT' : UCI (fun t => wF Xi Xid (mK c) (hp r.y2 r.x1 r.x2 t)) (M + 1) ωIT')
    {γB γT γR γL γIB γIT : Nat → Nat}
    (gUB : R.UCOn (sideUs (GmT hC) (rHalf r hx2) r.y1 (gfLowC S K)) M γB)
    (gUT : R.UCOn (sideUs (GmT hC) (rHalf r hx2) r.y2 (gfLowC S K)) M γT)
    (gWR : R.UCOn (fun t => (t + -R.ofQ r.y2) *
      (wF (GmT hC) (GmTD hC) (mK (gfLowC S K)) (vp r.x2 r.y1 r.y2 t)).re) M γR)
    (gWL : R.UCOn (fun t => (t + -R.ofQ r.y2) *
      (wF (GmT hC) (GmTD hC) (mK (gfLowC S K)) (vp (invSucc 3) r.y1 r.y2 t)).re) M γL)
    (gIB : UCI (fun t => wF (GmT hC) (GmTD hC) (mK (gfLowC S K)) (hp r.y1 (invSucc 3) r.x2 t)) M γIB)
    (gIT : UCI (fun t => wF (GmT hC) (GmTD hC) (mK (gfLowC S K)) (hp r.y2 (invSucc 3) r.x2 t)) M γIT)
    {kj : Nat} (hFDj : ∀ w, (rHalf r hx2).In w → FD j S kj w)
    (h17 : Q.Lt (qr 17 19) r.x2) (h17M : Q.Le (Q.abs (qr 17 19)) (mq M)) {Bb2 : Nat}
    (hb2 : Q.Le s17 (qr 2 0 * r.x2)) (hbB2 : Q.Le (Q.abs (qr 2 0 * r.x2)) (mq Bb2))
    {σB : Q} {H1 cL1 : Nat} (hh11 : Q.Le 1 σB) (hhH1 : Q.Le (Q.abs σB) (mq H1)) (hyS1 : Q.Eqv (r.y1 + r.y1) σB)
    (hl1 : ∀ x, R.Le (R.ofQ (invSucc cL1)) (norm (zseg σB H1 hh11 hhH1 x))) {BnB : R}
    (hNB : ∀ {h : R → R} {M : Nat} {ωh : Nat → Nat} (hh : R.UCOn h M ωh) (h1 : Q.Le (Q.abs (invSucc 3)) (mq M))
      (h2 : Q.Le (Q.abs (qr 17 19)) (mq M)),
      (∀ q, Q.Le (invSucc 3) q → Q.Le q (qr 17 19) →
        R.Eqv (h (R.ofQ q)) (logAbsU (zseg σB H1 hh11 hhH1) cL1 (R.ofQ (qr 2 0) * R.ofQ q))) →
      R.Le (R.abs (R.integral hh h1 h2)) BnB)
    {BnFB : R} (hFB : ∀ {h : R → R} {M : Nat} {ωh : Nat → Nat} (hh : R.UCOn h M ωh) (h1 : Q.Le (Q.abs (qr 17 19)) (mq M)) (h2 : Q.Le (Q.abs r.x2) (mq M)), (∀ q, Q.Le (qr 17 19) q → Q.Le q r.x2 → R.Eqv (h (R.ofQ q)) (logAbsU (zfar σB (qr 2 0 * r.x2) H1 Bb2 hb2 hbB2 hhH1) 7 (R.ofQ (qr 2 0) * R.ofQ q))) → R.Le (R.abs (R.integral hh h1 h2)) BnFB)
    {σT : Q} {H2 cL2 : Nat} (hh12 : Q.Le 1 σT) (hhH2 : Q.Le (Q.abs σT) (mq H2)) (hyS2 : Q.Eqv (r.y2 + r.y2) σT)
    (hl2 : ∀ x, R.Le (R.ofQ (invSucc cL2)) (norm (zseg σT H2 hh12 hhH2 x))) {BnT : R}
    (hNT : ∀ {h : R → R} {M : Nat} {ωh : Nat → Nat} (hh : R.UCOn h M ωh) (h1 : Q.Le (Q.abs (invSucc 3)) (mq M))
      (h2 : Q.Le (Q.abs (qr 17 19)) (mq M)),
      (∀ q, Q.Le (invSucc 3) q → Q.Le q (qr 17 19) →
        R.Eqv (h (R.ofQ q)) (logAbsU (zseg σT H2 hh12 hhH2) cL2 (R.ofQ (qr 2 0) * R.ofQ q))) →
      R.Le (R.abs (R.integral hh h1 h2)) BnT)
    {BnFT : R} (hFT : ∀ {h : R → R} {M : Nat} {ωh : Nat → Nat} (hh : R.UCOn h M ωh) (h1 : Q.Le (Q.abs (qr 17 19)) (mq M)) (h2 : Q.Le (Q.abs r.x2) (mq M)), (∀ q, Q.Le (qr 17 19) q → Q.Le q r.x2 → R.Eqv (h (R.ofQ q)) (logAbsU (zfar σT (qr 2 0 * r.x2) H2 Bb2 hb2 hbB2 hhH2) 7 (R.ofQ (qr 2 0) * R.ofQ q))) → R.Le (R.abs (R.integral hh h1 h2)) BnFT) :
    ∃ N : Int, Eqv (xiCount (rLow_bd hM hy0) c) (c2pi * ofR (R.ofQ (ofInt N))) ∧
      R.Le (R.abs ((wind1 (xiHolo hM) (mK c) hM (ctr (invSucc 3) r.y2) hc).re +
          -(R.integral (lftTheta_uc (rHalf_bd hM h4M hx2) q5_le_q3 hkG heG hZy M) hM.y1 hM.y2 +
            R.integral (lftTheta_uc (rHalf_bd hM h4M hx2) q5_le_q3 hkG heG hZy M) hM.y1 hM.y2) +
          -((R.ofQ r.y2 + -R.ofQ r.y1) * ((R.piHalf + R.piHalf) + -(R.ofQ (ofInt N) * R.pi)))))
        (((((BnT + BnFT) + (BnT + BnFT)) + ((BnB + BnFB) + (BnB + BnFB))) +
          (R.ofQ r.y2 + -R.ofQ r.y1) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)) + R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)))) +
          (((R.abs (R.ofQ r.y2 + -R.ofQ r.y2) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) + R.abs (R.ofQ r.y1 + -R.ofQ r.y2) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)))) +
              (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) * R.ofQ (Q.abs (r.y2 - r.y1))) +
            ((R.abs (R.ofQ r.y2 + -R.ofQ r.y2) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) + R.abs (R.ofQ r.y1 + -R.ofQ r.y2) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)))) +
              (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) * R.ofQ (Q.abs (r.y2 - r.y1))))) := by
  obtain ⟨N, hN, hB⟩ := turing_moment_inst hM hM1 hx hx1 hx2 h4M hy0 hlow hlowl hlowR h14 hk he hZx hσ hn hσn ha0 hb0 hc
    hC hsubB hsubR hxK hy2 hkG heG hZy hS1 hSw hw hw2 hwZ hUB hUB' hUT hUT' hWR hWL hIB hIB' hIT hIT' gUB gUT gWR gWL gIB gIT
  refine ⟨N, hN, R.le_trans hB ?_⟩
  have hMG := rHalf_bd hM h4M hx2
  have hsub := rsub_C hsubB hsubR
  have hlG := gf_low_r hC hsubB hsubR (Q.le_refl _) hxK hy2
  have hrC : ∀ w, (rHalf r hx2).In w → rC.In w := fun w hw => rB_sub_rC hsubB (rB_sub_rC hsubR hw)
  have hW := w_diff_bd hC hsub hFDj hMG h14 hk hσ hM1 (cX := c) (cG := gfLowC S K) (Nat.le_refl _) (Nat.le_refl _)
    (fun t => (hlow t).2.2.2) (fun t => hlG _ (vp_in (rHalf r hx2) (Q.le_of_lt hx2) (Q.le_refl _) t)) he hZx hn hσn hb0
    hWR gWR
  have hZT := zside_bdF hC hx2 hM h4M (Q.le_of_lt hx1) h17 h17M (fun t => (hlow t).2.1)
    (fun t => hlG _ (hp_in (rHalf r hx2) (Q.le_of_lt r.hy) (Q.le_refl _) t))
    (fun t => hFDj _ (hp_in (rHalf r hx2) (Q.le_of_lt r.hy) (Q.le_refl _) t))
    (fun t => hrC _ (hp_in (rHalf r hx2) (Q.le_of_lt r.hy) (Q.le_refl _) t)) hUT gUT hh12 hhH2 hyS2 hl2 hNT hb2 hbB2 hFT
  have hZB := zside_bdF hC hx2 hM h4M (Q.le_of_lt hx1) h17 h17M (fun t => (hlow t).1)
    (fun t => hlG _ (hp_in (rHalf r hx2) (Q.le_refl _) (Q.le_of_lt r.hy) t))
    (fun t => hFDj _ (hp_in (rHalf r hx2) (Q.le_refl _) (Q.le_of_lt r.hy) t))
    (fun t => hrC _ (hp_in (rHalf r hx2) (Q.le_refl _) (Q.le_of_lt r.hy) t)) hUB gUB hh11 hhH1 hyS1 hl1 hNB hb2 hbB2 hFB
  exact R.add_le_add (R.add_le_add (R.add_le_add (R.add_le_add hZT hZT) (R.add_le_add hZB hZB)) (R.le_refl _))
    (R.add_le_add hW hW)

set_option linter.unusedVariables false in
theorem turing_partialF {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M)
    (hx : Q.Eqv (r.x1 + r.x2) (invSucc 1)) (hx1 : Q.Lt r.x1 (invSucc 3)) (hx2 : Q.Lt (invSucc 3) r.x2)
    (h4M : Q.Le (Q.abs (invSucc 3)) (mq M)) (hy0 : Q.Lt 0 r.y1)
    {c : Nat} (hlow : BdLowF r Xi c) (hlowl : BdLowF (rLow r hy0) Xi c)
    (hlowR : ∀ t, R.Le (R.ofQ (invSucc c)) (norm (Xi (vp r.x2 0 r.y1 t))))
    {k : Nat} (h14 : Q.Le (invSucc 3) r.x2) (hk : Q.Le (invSucc k) (r.x2 + -invSucc 1))
    (he : Q.Le (invSucc 1) (r.x2 + -invSucc 1)) (hZx : Q.Le (mq Z0) r.x2) (hσ : Q.Le (mq sig0) (r.x2 + r.x2))
    {n : Nat} (hn : 2 ≤ n) (hσn : Q.Le (mq (2 + n)) (r.x2 + r.x2))
    {Ba Bb Bc : Nat} (ha0 : Q.Le (Q.abs (invSucc 3)) (mq Ba)) (hb0 : Q.Le (Q.abs r.y2) (mq Bb))
    (hc : R.Le (norm (ctr (invSucc 3) r.y2)) (R.ofQ (mq Bc)))
    {j S K : Nat} {rC rB : Rct} (hC : ∀ w, rC.In w → GD j S w) {m m' : Nat}
    (hsubB : ∀ z, rB.In z → ∀ w, DB z m w → rC.In w)
    (hsubR : ∀ z, (rHalf r hx2).In z → ∀ w, DB z m' w → rB.In w)
    (hxK : Q.Le r.x2 (mq K)) (hy2 : Q.Le (mq 2) r.y1)
    {kG eG : Nat} (hkG : Q.Le (invSucc kG) r.y1) (heG : Q.Le (invSucc eG) r.y1) (hZy : Q.Le (mq Z0) r.y1)
    {jw Sw kw ew Sw' : Nat} (hS1 : 1 ≤ Sw) (hSw : 1 ≤ Sw')
    (hw : ∀ s : Q, Q.Le (invSucc 3) s → Q.Le s r.x2 → FD (2 * jw + 1) Sw kw (hp r.y1 (invSucc 3) r.x2 (R.ofQ s)))
    (hw2 : ∀ s : Q, Q.Le (invSucc 3) s → Q.Le s r.x2 → LD ew Sw' (-cI * (hp r.y1 (invSucc 3) r.x2 (R.ofQ s) + -hf)))
    (hwZ : ∀ s : Q, Q.Le (invSucc 3) s → Q.Le s r.x2 →
      R.Le (R.ofQ (mq Z0)) (norm (hp r.y1 (invSucc 3) r.x2 (R.ofQ s))))
    {ωB ωB' ωT ωT' ωR ωL ωIB ωIB' ωIT ωIT' : Nat → Nat}
    (hUB : R.UCOn (sideUs Xi r r.y1 c) M ωB) (hUB' : R.UCOn (sideUs Xi r r.y1 c) (M + 1) ωB')
    (hUT : R.UCOn (sideUs Xi r r.y2 c) M ωT) (hUT' : R.UCOn (sideUs Xi r r.y2 c) (M + 1) ωT')
    (hWR : R.UCOn (fun t => (t + -R.ofQ r.y2) * (wF Xi Xid (mK c) (vp r.x2 r.y1 r.y2 t)).re) M ωR)
    (hWL : R.UCOn (fun t => (t + -R.ofQ r.y2) * (wF Xi Xid (mK c) (vp r.x1 r.y1 r.y2 t)).re) M ωL)
    (hIB : UCI (fun t => wF Xi Xid (mK c) (hp r.y1 r.x1 r.x2 t)) M ωIB)
    (hIB' : UCI (fun t => wF Xi Xid (mK c) (hp r.y1 r.x1 r.x2 t)) (M + 1) ωIB')
    (hIT : UCI (fun t => wF Xi Xid (mK c) (hp r.y2 r.x1 r.x2 t)) M ωIT)
    (hIT' : UCI (fun t => wF Xi Xid (mK c) (hp r.y2 r.x1 r.x2 t)) (M + 1) ωIT')
    {γB γT γR γL γIB γIT : Nat → Nat}
    (gUB : R.UCOn (sideUs (GmT hC) (rHalf r hx2) r.y1 (gfLowC S K)) M γB)
    (gUT : R.UCOn (sideUs (GmT hC) (rHalf r hx2) r.y2 (gfLowC S K)) M γT)
    (gWR : R.UCOn (fun t => (t + -R.ofQ r.y2) *
      (wF (GmT hC) (GmTD hC) (mK (gfLowC S K)) (vp r.x2 r.y1 r.y2 t)).re) M γR)
    (gWL : R.UCOn (fun t => (t + -R.ofQ r.y2) *
      (wF (GmT hC) (GmTD hC) (mK (gfLowC S K)) (vp (invSucc 3) r.y1 r.y2 t)).re) M γL)
    (gIB : UCI (fun t => wF (GmT hC) (GmTD hC) (mK (gfLowC S K)) (hp r.y1 (invSucc 3) r.x2 t)) M γIB)
    (gIT : UCI (fun t => wF (GmT hC) (GmTD hC) (mK (gfLowC S K)) (hp r.y2 (invSucc 3) r.x2 t)) M γIT)
    {kj : Nat} (hFDj : ∀ w, (rHalf r hx2).In w → FD j S kj w)
    (h17 : Q.Lt (qr 17 19) r.x2) (h17M : Q.Le (Q.abs (qr 17 19)) (mq M)) {Bb2 : Nat}
    (hb2 : Q.Le s17 (qr 2 0 * r.x2)) (hbB2 : Q.Le (Q.abs (qr 2 0 * r.x2)) (mq Bb2))
    {σB : Q} {H1 cL1 : Nat} (hh11 : Q.Le 1 σB) (hhH1 : Q.Le (Q.abs σB) (mq H1)) (hyS1 : Q.Eqv (r.y1 + r.y1) σB)
    (hl1 : ∀ x, R.Le (R.ofQ (invSucc cL1)) (norm (zseg σB H1 hh11 hhH1 x))) {BnB : R}
    (hNB : ∀ {h : R → R} {M : Nat} {ωh : Nat → Nat} (hh : R.UCOn h M ωh) (h1 : Q.Le (Q.abs (invSucc 3)) (mq M))
      (h2 : Q.Le (Q.abs (qr 17 19)) (mq M)),
      (∀ q, Q.Le (invSucc 3) q → Q.Le q (qr 17 19) →
        R.Eqv (h (R.ofQ q)) (logAbsU (zseg σB H1 hh11 hhH1) cL1 (R.ofQ (qr 2 0) * R.ofQ q))) →
      R.Le (R.abs (R.integral hh h1 h2)) BnB)
    {BnFB : R} (hFB : ∀ {h : R → R} {M : Nat} {ωh : Nat → Nat} (hh : R.UCOn h M ωh) (h1 : Q.Le (Q.abs (qr 17 19)) (mq M)) (h2 : Q.Le (Q.abs r.x2) (mq M)), (∀ q, Q.Le (qr 17 19) q → Q.Le q r.x2 → R.Eqv (h (R.ofQ q)) (logAbsU (zfar σB (qr 2 0 * r.x2) H1 Bb2 hb2 hbB2 hhH1) 7 (R.ofQ (qr 2 0) * R.ofQ q))) → R.Le (R.abs (R.integral hh h1 h2)) BnFB)
    {σT : Q} {H2 cL2 : Nat} (hh12 : Q.Le 1 σT) (hhH2 : Q.Le (Q.abs σT) (mq H2)) (hyS2 : Q.Eqv (r.y2 + r.y2) σT)
    (hl2 : ∀ x, R.Le (R.ofQ (invSucc cL2)) (norm (zseg σT H2 hh12 hhH2 x))) {BnT : R}
    (hNT : ∀ {h : R → R} {M : Nat} {ωh : Nat → Nat} (hh : R.UCOn h M ωh) (h1 : Q.Le (Q.abs (invSucc 3)) (mq M))
      (h2 : Q.Le (Q.abs (qr 17 19)) (mq M)),
      (∀ q, Q.Le (invSucc 3) q → Q.Le q (qr 17 19) →
        R.Eqv (h (R.ofQ q)) (logAbsU (zseg σT H2 hh12 hhH2) cL2 (R.ofQ (qr 2 0) * R.ofQ q))) →
      R.Le (R.abs (R.integral hh h1 h2)) BnT)
    {BnFT : R} (hFT : ∀ {h : R → R} {M : Nat} {ωh : Nat → Nat} (hh : R.UCOn h M ωh) (h1 : Q.Le (Q.abs (qr 17 19)) (mq M)) (h2 : Q.Le (Q.abs r.x2) (mq M)), (∀ q, Q.Le (qr 17 19) q → Q.Le q r.x2 → R.Eqv (h (R.ofQ q)) (logAbsU (zfar σT (qr 2 0 * r.x2) H2 Bb2 hb2 hbB2 hhH2) 7 (R.ofQ (qr 2 0) * R.ofQ q))) → R.Le (R.abs (R.integral hh h1 h2)) BnFT)
    {x0 y0 : Q} {Kq A MB B0 : Nat} (hxq : Q.Le (Q.abs x0) (mq B0)) (hyq : Q.Le (Q.abs y0) (mq B0))
    (hin : ∀ z, r.In z → R.Le (norm (z + -ctr x0 y0)) (R.ofQ (mq (Kq + 1) * invSucc 7)))
    (nz : Nat) (hMB : (bigSq x0 y0 (4 * pw32 nz Kq - 1)).Bd MB) (zs : Nat → ZPt r M)
    (h0s : ∀ i, i < nz → Eqv (Xi (zs i).z) (ofR (R.ofQ 0)))
    (hap : ∀ i j, i < nz → j < nz → i ≠ j → R.Le (R.ofQ (invSucc A)) (norm ((zs i).z + -(zs j).z)))
    {nt : Nat} (hnz : Eqv (windI (xiHolo hM) (2 * (2 * c + 1) + 1 + 1) hM) (c2pi * ofR (R.ofQ (mq nt)))) :
∃ N : Int, ∃ m : Nat, Eqv (xiCount (rLow_bd hM hy0) c) (c2pi * ofR (R.ofQ (ofInt N))) ∧ nt = nz + m ∧
      R.Le ((R.ofQ 2 * R.pi * sumH (R.ofQ r.y2) zs nz) +
          -(R.integral (lftTheta_uc (rHalf_bd hM h4M hx2) q5_le_q3 hkG heG hZy M) hM.y1 hM.y2 +
            R.integral (lftTheta_uc (rHalf_bd hM h4M hx2) q5_le_q3 hkG heG hZy M) hM.y1 hM.y2) +
          -((R.ofQ r.y2 + -R.ofQ r.y1) * ((R.piHalf + R.piHalf) + -(R.ofQ (ofInt N) * R.pi))))
        (((((BnT + BnFT) + (BnT + BnFT)) + ((BnB + BnFB) + (BnB + BnFB))) +
          (R.ofQ r.y2 + -R.ofQ r.y1) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)) + R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)))) +
          (((R.abs (R.ofQ r.y2 + -R.ofQ r.y2) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) + R.abs (R.ofQ r.y1 + -R.ofQ r.y2) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)))) +
              (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) * R.ofQ (Q.abs (r.y2 - r.y1))) +
            ((R.abs (R.ofQ r.y2 + -R.ofQ r.y2) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) + R.abs (R.ofQ r.y1 + -R.ofQ r.y2) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)))) +
              (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) * R.ofQ (Q.abs (r.y2 - r.y1))))) ∧
      R.Le (-(((((BnT + BnFT) + (BnT + BnFT)) + ((BnB + BnFB) + (BnB + BnFB))) +
          (R.ofQ r.y2 + -R.ofQ r.y1) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)) + R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)))) +
          (((R.abs (R.ofQ r.y2 + -R.ofQ r.y2) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) + R.abs (R.ofQ r.y1 + -R.ofQ r.y2) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)))) +
              (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) * R.ofQ (Q.abs (r.y2 - r.y1))) +
            ((R.abs (R.ofQ r.y2 + -R.ofQ r.y2) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) + R.abs (R.ofQ r.y1 + -R.ofQ r.y2) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)))) +
              (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) * R.ofQ (Q.abs (r.y2 - r.y1))))))
        (((R.ofQ 2 * R.pi * sumH (R.ofQ r.y2) zs nz) + R.ofQ (mq m) * ((R.ofQ 2 * R.pi) * (R.ofQ r.y2 + -R.ofQ r.y1))) +
          -(R.integral (lftTheta_uc (rHalf_bd hM h4M hx2) q5_le_q3 hkG heG hZy M) hM.y1 hM.y2 +
            R.integral (lftTheta_uc (rHalf_bd hM h4M hx2) q5_le_q3 hkG heG hZy M) hM.y1 hM.y2) +
          -((R.ofQ r.y2 + -R.ofQ r.y1) * ((R.piHalf + R.piHalf) + -(R.ofQ (ofInt N) * R.pi)))) := by
  obtain ⟨N, hN, hB⟩ := turing_moment_boundF hM hM1 hx hx1 hx2 h4M hy0 hlow hlowl hlowR h14 hk he hZx hσ hn hσn ha0 hb0 hc hC hsubB hsubR hxK hy2 hkG heG hZy hS1 hSw hw hw2 hwZ hUB hUB' hUT hUT' hWR hWL hIB hIB' hIT hIT' gUB gUT gWR gWL gIB gIT hFDj h17 h17M hb2 hbB2 hh11 hhH1 hyS1 hl1 hNB hFB hh12 hhH2 hyS2 hl2 hNT hFT
  obtain ⟨m, hm, lo, hi⟩ := mom_partial_top hM hM1 hxq hyq hin (A := A) (invSucc 3) hc nz (xiHolo hM) (xiHolo hMB) zs h0s hap
    hlow hnz
  exact ⟨N, m, hN, hm, tp_lo lo hB, tp_hi hi hB⟩

set_option linter.unusedVariables false in
theorem turing_certifyF {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M)
    (hx : Q.Eqv (r.x1 + r.x2) (invSucc 1)) (hx1 : Q.Lt r.x1 (invSucc 3)) (hx2 : Q.Lt (invSucc 3) r.x2)
    (h4M : Q.Le (Q.abs (invSucc 3)) (mq M)) (hy0 : Q.Lt 0 r.y1)
    {c : Nat} (hlow : BdLowF r Xi c) (hlowl : BdLowF (rLow r hy0) Xi c)
    (hlowR : ∀ t, R.Le (R.ofQ (invSucc c)) (norm (Xi (vp r.x2 0 r.y1 t))))
    {k : Nat} (h14 : Q.Le (invSucc 3) r.x2) (hk : Q.Le (invSucc k) (r.x2 + -invSucc 1))
    (he : Q.Le (invSucc 1) (r.x2 + -invSucc 1)) (hZx : Q.Le (mq Z0) r.x2) (hσ : Q.Le (mq sig0) (r.x2 + r.x2))
    {n : Nat} (hn : 2 ≤ n) (hσn : Q.Le (mq (2 + n)) (r.x2 + r.x2))
    {Ba Bb Bc : Nat} (ha0 : Q.Le (Q.abs (invSucc 3)) (mq Ba)) (hb0 : Q.Le (Q.abs r.y2) (mq Bb))
    (hc : R.Le (norm (ctr (invSucc 3) r.y2)) (R.ofQ (mq Bc)))
    {j S K : Nat} {rC rB : Rct} (hC : ∀ w, rC.In w → GD j S w) {m m' : Nat}
    (hsubB : ∀ z, rB.In z → ∀ w, DB z m w → rC.In w)
    (hsubR : ∀ z, (rHalf r hx2).In z → ∀ w, DB z m' w → rB.In w)
    (hxK : Q.Le r.x2 (mq K)) (hy2 : Q.Le (mq 2) r.y1)
    {kG eG : Nat} (hkG : Q.Le (invSucc kG) r.y1) (heG : Q.Le (invSucc eG) r.y1) (hZy : Q.Le (mq Z0) r.y1)
    {jw Sw kw ew Sw' : Nat} (hS1 : 1 ≤ Sw) (hSw : 1 ≤ Sw')
    (hw : ∀ s : Q, Q.Le (invSucc 3) s → Q.Le s r.x2 → FD (2 * jw + 1) Sw kw (hp r.y1 (invSucc 3) r.x2 (R.ofQ s)))
    (hw2 : ∀ s : Q, Q.Le (invSucc 3) s → Q.Le s r.x2 → LD ew Sw' (-cI * (hp r.y1 (invSucc 3) r.x2 (R.ofQ s) + -hf)))
    (hwZ : ∀ s : Q, Q.Le (invSucc 3) s → Q.Le s r.x2 →
      R.Le (R.ofQ (mq Z0)) (norm (hp r.y1 (invSucc 3) r.x2 (R.ofQ s))))
    {ωB ωB' ωT ωT' ωR ωL ωIB ωIB' ωIT ωIT' : Nat → Nat}
    (hUB : R.UCOn (sideUs Xi r r.y1 c) M ωB) (hUB' : R.UCOn (sideUs Xi r r.y1 c) (M + 1) ωB')
    (hUT : R.UCOn (sideUs Xi r r.y2 c) M ωT) (hUT' : R.UCOn (sideUs Xi r r.y2 c) (M + 1) ωT')
    (hWR : R.UCOn (fun t => (t + -R.ofQ r.y2) * (wF Xi Xid (mK c) (vp r.x2 r.y1 r.y2 t)).re) M ωR)
    (hWL : R.UCOn (fun t => (t + -R.ofQ r.y2) * (wF Xi Xid (mK c) (vp r.x1 r.y1 r.y2 t)).re) M ωL)
    (hIB : UCI (fun t => wF Xi Xid (mK c) (hp r.y1 r.x1 r.x2 t)) M ωIB)
    (hIB' : UCI (fun t => wF Xi Xid (mK c) (hp r.y1 r.x1 r.x2 t)) (M + 1) ωIB')
    (hIT : UCI (fun t => wF Xi Xid (mK c) (hp r.y2 r.x1 r.x2 t)) M ωIT)
    (hIT' : UCI (fun t => wF Xi Xid (mK c) (hp r.y2 r.x1 r.x2 t)) (M + 1) ωIT')
    {γB γT γR γL γIB γIT : Nat → Nat}
    (gUB : R.UCOn (sideUs (GmT hC) (rHalf r hx2) r.y1 (gfLowC S K)) M γB)
    (gUT : R.UCOn (sideUs (GmT hC) (rHalf r hx2) r.y2 (gfLowC S K)) M γT)
    (gWR : R.UCOn (fun t => (t + -R.ofQ r.y2) *
      (wF (GmT hC) (GmTD hC) (mK (gfLowC S K)) (vp r.x2 r.y1 r.y2 t)).re) M γR)
    (gWL : R.UCOn (fun t => (t + -R.ofQ r.y2) *
      (wF (GmT hC) (GmTD hC) (mK (gfLowC S K)) (vp (invSucc 3) r.y1 r.y2 t)).re) M γL)
    (gIB : UCI (fun t => wF (GmT hC) (GmTD hC) (mK (gfLowC S K)) (hp r.y1 (invSucc 3) r.x2 t)) M γIB)
    (gIT : UCI (fun t => wF (GmT hC) (GmTD hC) (mK (gfLowC S K)) (hp r.y2 (invSucc 3) r.x2 t)) M γIT)
    {kj : Nat} (hFDj : ∀ w, (rHalf r hx2).In w → FD j S kj w)
    (h17 : Q.Lt (qr 17 19) r.x2) (h17M : Q.Le (Q.abs (qr 17 19)) (mq M)) {Bb2 : Nat}
    (hb2 : Q.Le s17 (qr 2 0 * r.x2)) (hbB2 : Q.Le (Q.abs (qr 2 0 * r.x2)) (mq Bb2))
    {σB : Q} {H1 cL1 : Nat} (hh11 : Q.Le 1 σB) (hhH1 : Q.Le (Q.abs σB) (mq H1)) (hyS1 : Q.Eqv (r.y1 + r.y1) σB)
    (hl1 : ∀ x, R.Le (R.ofQ (invSucc cL1)) (norm (zseg σB H1 hh11 hhH1 x))) {BnB : R}
    (hNB : ∀ {h : R → R} {M : Nat} {ωh : Nat → Nat} (hh : R.UCOn h M ωh) (h1 : Q.Le (Q.abs (invSucc 3)) (mq M))
      (h2 : Q.Le (Q.abs (qr 17 19)) (mq M)),
      (∀ q, Q.Le (invSucc 3) q → Q.Le q (qr 17 19) →
        R.Eqv (h (R.ofQ q)) (logAbsU (zseg σB H1 hh11 hhH1) cL1 (R.ofQ (qr 2 0) * R.ofQ q))) →
      R.Le (R.abs (R.integral hh h1 h2)) BnB)
    {BnFB : R} (hFB : ∀ {h : R → R} {M : Nat} {ωh : Nat → Nat} (hh : R.UCOn h M ωh) (h1 : Q.Le (Q.abs (qr 17 19)) (mq M)) (h2 : Q.Le (Q.abs r.x2) (mq M)), (∀ q, Q.Le (qr 17 19) q → Q.Le q r.x2 → R.Eqv (h (R.ofQ q)) (logAbsU (zfar σB (qr 2 0 * r.x2) H1 Bb2 hb2 hbB2 hhH1) 7 (R.ofQ (qr 2 0) * R.ofQ q))) → R.Le (R.abs (R.integral hh h1 h2)) BnFB)
    {σT : Q} {H2 cL2 : Nat} (hh12 : Q.Le 1 σT) (hhH2 : Q.Le (Q.abs σT) (mq H2)) (hyS2 : Q.Eqv (r.y2 + r.y2) σT)
    (hl2 : ∀ x, R.Le (R.ofQ (invSucc cL2)) (norm (zseg σT H2 hh12 hhH2 x))) {BnT : R}
    (hNT : ∀ {h : R → R} {M : Nat} {ωh : Nat → Nat} (hh : R.UCOn h M ωh) (h1 : Q.Le (Q.abs (invSucc 3)) (mq M))
      (h2 : Q.Le (Q.abs (qr 17 19)) (mq M)),
      (∀ q, Q.Le (invSucc 3) q → Q.Le q (qr 17 19) →
        R.Eqv (h (R.ofQ q)) (logAbsU (zseg σT H2 hh12 hhH2) cL2 (R.ofQ (qr 2 0) * R.ofQ q))) →
      R.Le (R.abs (R.integral hh h1 h2)) BnT)
    {BnFT : R} (hFT : ∀ {h : R → R} {M : Nat} {ωh : Nat → Nat} (hh : R.UCOn h M ωh) (h1 : Q.Le (Q.abs (qr 17 19)) (mq M)) (h2 : Q.Le (Q.abs r.x2) (mq M)), (∀ q, Q.Le (qr 17 19) q → Q.Le q r.x2 → R.Eqv (h (R.ofQ q)) (logAbsU (zfar σT (qr 2 0 * r.x2) H2 Bb2 hb2 hbB2 hhH2) 7 (R.ofQ (qr 2 0) * R.ofQ q))) → R.Le (R.abs (R.integral hh h1 h2)) BnFT)
    {x0 y0 : Q} {Kq A MB B0 : Nat} (hxq : Q.Le (Q.abs x0) (mq B0)) (hyq : Q.Le (Q.abs y0) (mq B0))
    (hin : ∀ z, r.In z → R.Le (norm (z + -ctr x0 y0)) (R.ofQ (mq (Kq + 1) * invSucc 7)))
    (nz : Nat) (hMB : (bigSq x0 y0 (4 * pw32 nz Kq - 1)).Bd MB) (zs : Nat → ZPt r M)
    (h0s : ∀ i, i < nz → Eqv (Xi (zs i).z) (ofR (R.ofQ 0)))
    (hap : ∀ i j, i < nz → j < nz → i ≠ j → R.Le (R.ofQ (invSucc A)) (norm ((zs i).z + -(zs j).z)))
    {nt : Nat} (hnz : Eqv (windI (xiHolo hM) (2 * (2 * c + 1) + 1 + 1) hM) (c2pi * ofR (R.ofQ (mq nt))))
    (Nf : Int)
    (hcrit : R.Lt ((((((BnT + BnFT) + (BnT + BnFT)) + ((BnB + BnFB) + (BnB + BnFB))) +
          (R.ofQ r.y2 + -R.ofQ r.y1) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)) + R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)))) +
          (((R.abs (R.ofQ r.y2 + -R.ofQ r.y2) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) + R.abs (R.ofQ r.y1 + -R.ofQ r.y2) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)))) +
              (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) * R.ofQ (Q.abs (r.y2 - r.y1))) +
            ((R.abs (R.ofQ r.y2 + -R.ofQ r.y2) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) + R.abs (R.ofQ r.y1 + -R.ofQ r.y2) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)))) +
              (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) * R.ofQ (Q.abs (r.y2 - r.y1))))) + (R.integral (lftTheta_uc (rHalf_bd hM h4M hx2) q5_le_q3 hkG heG hZy M) hM.y1 hM.y2 + R.integral (lftTheta_uc (rHalf_bd hM h4M hx2) q5_le_q3 hkG heG hZy M) hM.y1 hM.y2) + (R.ofQ r.y2 + -R.ofQ r.y1) * (R.piHalf + R.piHalf) + -(R.ofQ 2 * R.pi * sumH (R.ofQ r.y2) zs nz))
      (R.ofQ (ofInt (Nf + 1)) * ((R.ofQ r.y2 + -R.ofQ r.y1) * R.pi))) :
    ∃ N : Int, Eqv (xiCount (rLow_bd hM hy0) c) (c2pi * ofR (R.ofQ (ofInt N))) ∧ N ≤ Nf := by
  obtain ⟨N, m, hN, _, lo, _⟩ := turing_partialF hM hM1 hx hx1 hx2 h4M hy0 hlow hlowl hlowR h14 hk he hZx hσ hn hσn ha0 hb0 hc hC hsubB hsubR hxK hy2 hkG heG hZy hS1 hSw hw hw2 hwZ hUB hUB' hUT hUT' hWR hWL hIB hIB' hIT hIT' gUB gUT gWR gWL gIB gIT hFDj h17 h17M hb2 hbB2 hh11 hhH1 hyS1 hl1 hNB hFB hh12 hhH2 hyS2 hl2 hNT hFT hxq hyq hin (A := A) nz hMB zs h0s hap hnz
  exact ⟨N, hN, turing_cert_alg lo (R.sub_nonneg (R.ofQ_le (Q.le_of_lt r.hy))) hcrit⟩

set_option linter.unusedVariables false in
theorem turing_certify_ucF {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M)
    (hx : Q.Eqv (r.x1 + r.x2) (invSucc 1)) (hx1 : Q.Lt r.x1 (invSucc 3)) (hx2 : Q.Lt (invSucc 3) r.x2)
    (h4M : Q.Le (Q.abs (invSucc 3)) (mq M)) (hy0 : Q.Lt 0 r.y1)
    {c : Nat} (hlow : BdLowF r Xi c) (hlowl : BdLowF (rLow r hy0) Xi c)
    (hlowR : ∀ t, R.Le (R.ofQ (invSucc c)) (norm (Xi (vp r.x2 0 r.y1 t))))
    {k : Nat} (h14 : Q.Le (invSucc 3) r.x2) (hk : Q.Le (invSucc k) (r.x2 + -invSucc 1))
    (he : Q.Le (invSucc 1) (r.x2 + -invSucc 1)) (hZx : Q.Le (mq Z0) r.x2) (hσ : Q.Le (mq sig0) (r.x2 + r.x2))
    {n : Nat} (hn : 2 ≤ n) (hσn : Q.Le (mq (2 + n)) (r.x2 + r.x2))
    {Ba Bb Bc : Nat} (ha0 : Q.Le (Q.abs (invSucc 3)) (mq Ba)) (hb0 : Q.Le (Q.abs r.y2) (mq Bb))
    (hc : R.Le (norm (ctr (invSucc 3) r.y2)) (R.ofQ (mq Bc)))
    {j S K : Nat} {rC rB : Rct} (hC : ∀ w, rC.In w → GD j S w) {m m' : Nat}
    (hsubB : ∀ z, rB.In z → ∀ w, DB z m w → rC.In w)
    (hsubR : ∀ z, (rHalf r hx2).In z → ∀ w, DB z m' w → rB.In w)
    (hxK : Q.Le r.x2 (mq K)) (hy2 : Q.Le (mq 2) r.y1)
    {kG eG : Nat} (hkG : Q.Le (invSucc kG) r.y1) (heG : Q.Le (invSucc eG) r.y1) (hZy : Q.Le (mq Z0) r.y1)
    {jw Sw kw ew Sw' : Nat} (hS1 : 1 ≤ Sw) (hSw : 1 ≤ Sw')
    (hw : ∀ s : Q, Q.Le (invSucc 3) s → Q.Le s r.x2 → FD (2 * jw + 1) Sw kw (hp r.y1 (invSucc 3) r.x2 (R.ofQ s)))
    (hw2 : ∀ s : Q, Q.Le (invSucc 3) s → Q.Le s r.x2 → LD ew Sw' (-cI * (hp r.y1 (invSucc 3) r.x2 (R.ofQ s) + -hf)))
    (hwZ : ∀ s : Q, Q.Le (invSucc 3) s → Q.Le s r.x2 →
      R.Le (R.ofQ (mq Z0)) (norm (hp r.y1 (invSucc 3) r.x2 (R.ofQ s))))
    {kj : Nat} (hFDj : ∀ w, (rHalf r hx2).In w → FD j S kj w)
    (h17 : Q.Lt (qr 17 19) r.x2) (h17M : Q.Le (Q.abs (qr 17 19)) (mq M)) {Bb2 : Nat}
    (hb2 : Q.Le s17 (qr 2 0 * r.x2)) (hbB2 : Q.Le (Q.abs (qr 2 0 * r.x2)) (mq Bb2))
    {σB : Q} {H1 cL1 : Nat} (hh11 : Q.Le 1 σB) (hhH1 : Q.Le (Q.abs σB) (mq H1)) (hyS1 : Q.Eqv (r.y1 + r.y1) σB)
    (hl1 : ∀ x, R.Le (R.ofQ (invSucc cL1)) (norm (zseg σB H1 hh11 hhH1 x))) {BnB : R}
    (hNB : ∀ {h : R → R} {M : Nat} {ωh : Nat → Nat} (hh : R.UCOn h M ωh) (h1 : Q.Le (Q.abs (invSucc 3)) (mq M))
      (h2 : Q.Le (Q.abs (qr 17 19)) (mq M)),
      (∀ q, Q.Le (invSucc 3) q → Q.Le q (qr 17 19) →
        R.Eqv (h (R.ofQ q)) (logAbsU (zseg σB H1 hh11 hhH1) cL1 (R.ofQ (qr 2 0) * R.ofQ q))) →
      R.Le (R.abs (R.integral hh h1 h2)) BnB)
    {BnFB : R} (hFB : ∀ {h : R → R} {M : Nat} {ωh : Nat → Nat} (hh : R.UCOn h M ωh) (h1 : Q.Le (Q.abs (qr 17 19)) (mq M)) (h2 : Q.Le (Q.abs r.x2) (mq M)), (∀ q, Q.Le (qr 17 19) q → Q.Le q r.x2 → R.Eqv (h (R.ofQ q)) (logAbsU (zfar σB (qr 2 0 * r.x2) H1 Bb2 hb2 hbB2 hhH1) 7 (R.ofQ (qr 2 0) * R.ofQ q))) → R.Le (R.abs (R.integral hh h1 h2)) BnFB)
    {σT : Q} {H2 cL2 : Nat} (hh12 : Q.Le 1 σT) (hhH2 : Q.Le (Q.abs σT) (mq H2)) (hyS2 : Q.Eqv (r.y2 + r.y2) σT)
    (hl2 : ∀ x, R.Le (R.ofQ (invSucc cL2)) (norm (zseg σT H2 hh12 hhH2 x))) {BnT : R}
    (hNT : ∀ {h : R → R} {M : Nat} {ωh : Nat → Nat} (hh : R.UCOn h M ωh) (h1 : Q.Le (Q.abs (invSucc 3)) (mq M))
      (h2 : Q.Le (Q.abs (qr 17 19)) (mq M)),
      (∀ q, Q.Le (invSucc 3) q → Q.Le q (qr 17 19) →
        R.Eqv (h (R.ofQ q)) (logAbsU (zseg σT H2 hh12 hhH2) cL2 (R.ofQ (qr 2 0) * R.ofQ q))) →
      R.Le (R.abs (R.integral hh h1 h2)) BnT)
    {BnFT : R} (hFT : ∀ {h : R → R} {M : Nat} {ωh : Nat → Nat} (hh : R.UCOn h M ωh) (h1 : Q.Le (Q.abs (qr 17 19)) (mq M)) (h2 : Q.Le (Q.abs r.x2) (mq M)), (∀ q, Q.Le (qr 17 19) q → Q.Le q r.x2 → R.Eqv (h (R.ofQ q)) (logAbsU (zfar σT (qr 2 0 * r.x2) H2 Bb2 hb2 hbB2 hhH2) 7 (R.ofQ (qr 2 0) * R.ofQ q))) → R.Le (R.abs (R.integral hh h1 h2)) BnFT)
    {x0 y0 : Q} {Kq A MB B0 : Nat} (hxq : Q.Le (Q.abs x0) (mq B0)) (hyq : Q.Le (Q.abs y0) (mq B0))
    (hin : ∀ z, r.In z → R.Le (norm (z + -ctr x0 y0)) (R.ofQ (mq (Kq + 1) * invSucc 7)))
    (nz : Nat) (hMB : (bigSq x0 y0 (4 * pw32 nz Kq - 1)).Bd MB) (zs : Nat → ZPt r M)
    (h0s : ∀ i, i < nz → Eqv (Xi (zs i).z) (ofR (R.ofQ 0)))
    (hap : ∀ i j, i < nz → j < nz → i ≠ j → R.Le (R.ofQ (invSucc A)) (norm ((zs i).z + -(zs j).z)))
    {nt : Nat} (hnz : Eqv (windI (xiHolo hM) (2 * (2 * c + 1) + 1 + 1) hM) (c2pi * ofR (R.ofQ (mq nt))))
    (Nf : Int)
    (hcrit : R.Lt ((((((BnT + BnFT) + (BnT + BnFT)) + ((BnB + BnFB) + (BnB + BnFB))) +
          (R.ofQ r.y2 + -R.ofQ r.y1) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)) + R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)))) +
          (((R.abs (R.ofQ r.y2 + -R.ofQ r.y2) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) + R.abs (R.ofQ r.y1 + -R.ofQ r.y2) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)))) +
              (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) * R.ofQ (Q.abs (r.y2 - r.y1))) +
            ((R.abs (R.ofQ r.y2 + -R.ofQ r.y2) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) + R.abs (R.ofQ r.y1 + -R.ofQ r.y2) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)))) +
              (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) * R.ofQ (Q.abs (r.y2 - r.y1))))) + (R.integral (lftTheta_uc (rHalf_bd hM h4M hx2) q5_le_q3 hkG heG hZy M) hM.y1 hM.y2 + R.integral (lftTheta_uc (rHalf_bd hM h4M hx2) q5_le_q3 hkG heG hZy M) hM.y1 hM.y2) + (R.ofQ r.y2 + -R.ofQ r.y1) * (R.piHalf + R.piHalf) + -(R.ofQ 2 * R.pi * sumH (R.ofQ r.y2) zs nz))
      (R.ofQ (ofInt (Nf + 1)) * ((R.ofQ r.y2 + -R.ofQ r.y1) * R.pi))) :
    ∃ N : Int, Eqv (xiCount (rLow_bd hM hy0) c) (c2pi * ofR (R.ofQ (ofInt N))) ∧ N ≤ Nf := by
  have hy := Q.le_of_lt r.hy
  have hxh := Q.le_of_lt (rHalf r hx2).hx
  have hX := xiHolo hM
  have hG := gfHolo hC (rsub_C (r := rHalf r hx2) hsubB hsubR)
  have lG := gf_bdlow hC (r := rHalf r hx2) hsubB hsubR (Q.le_refl _) hxK hy2
  obtain ⟨_, hUB⟩ := bot_uc hX hlow M
  obtain ⟨_, hUB'⟩ := bot_uc hX hlow (M + 1)
  obtain ⟨_, hUT⟩ := top_uc hX hlow M
  obtain ⟨_, hUT'⟩ := top_uc hX hlow (M + 1)
  obtain ⟨_, hWR⟩ := vert_lin_uc hX (Q.le_of_lt r.hx) (Q.le_refl _) (mK c) M (b := r.y2) hb0
  obtain ⟨_, hWL⟩ := vert_lin_uc hX (Q.le_refl _) (Q.le_of_lt r.hx) (mK c) M (b := r.y2) hb0
  obtain ⟨_, hIB⟩ := hp_uci_ex hX (mK c) (Q.le_refl _) hy M
  obtain ⟨_, hIB'⟩ := hp_uci_ex hX (mK c) (Q.le_refl _) hy (M + 1)
  obtain ⟨_, hIT⟩ := hp_uci_ex hX (mK c) hy (Q.le_refl _) M
  obtain ⟨_, hIT'⟩ := hp_uci_ex hX (mK c) hy (Q.le_refl _) (M + 1)
  obtain ⟨_, gUB⟩ := bot_uc hG lG M
  obtain ⟨_, gUT⟩ := top_uc hG lG M
  obtain ⟨_, gWR⟩ := vert_lin_uc hG hxh (Q.le_refl _) (mK (gfLowC S K)) M (b := r.y2) hb0
  obtain ⟨_, gWL⟩ := vert_lin_uc hG (Q.le_refl _) hxh (mK (gfLowC S K)) M (b := r.y2) hb0
  obtain ⟨_, gIB⟩ := hp_uci_ex hG (mK (gfLowC S K)) (Q.le_refl _) hy M
  obtain ⟨_, gIT⟩ := hp_uci_ex hG (mK (gfLowC S K)) hy (Q.le_refl _) M
  exact turing_certifyF hM hM1 hx hx1 hx2 h4M hy0 hlow hlowl hlowR h14 hk he hZx hσ hn hσn ha0 hb0 hc hC hsubB hsubR hxK hy2 hkG heG hZy hS1 hSw hw hw2 hwZ hUB hUB' hUT hUT' hWR hWL hIB hIB' hIT hIT' gUB gUT gWR gWL gIB gIT hFDj h17 h17M hb2 hbB2 hh11 hhH1 hyS1 hl1 hNB hFB hh12 hhH2 hyS2 hl2 hNT hFT hxq hyq hin (A := A) nz hMB zs h0s hap hnz Nf hcrit

set_option linter.unusedVariables false in
theorem turing_certify_logT_numF {σB : Q} {H1 cL1 : Nat} (hh11 : Q.Le 1 σB) (hhH1 : Q.Le (Q.abs σB) (mq H1))
    (hl1 : ∀ x, R.Le (R.ofQ (invSucc cL1)) (norm (zseg σB H1 hh11 hhH1 x))) {BnB : R}
    (hNB : ∀ {h : R → R} {M : Nat} {ωh : Nat → Nat} (hh : R.UCOn h M ωh) (h1 : Q.Le (Q.abs (invSucc 3)) (mq M))
      (h2 : Q.Le (Q.abs (qr 17 19)) (mq M)),
      (∀ q, Q.Le (invSucc 3) q → Q.Le q (qr 17 19) →
        R.Eqv (h (R.ofQ q)) (logAbsU (zseg σB H1 hh11 hhH1) cL1 (R.ofQ (qr 2 0) * R.ofQ q))) →
      R.Le (R.abs (R.integral hh h1 h2)) BnB)
    {σT : Q} {H2 cL2 : Nat} (hh12 : Q.Le 1 σT) (hhH2 : Q.Le (Q.abs σT) (mq H2))
    (hl2 : ∀ x, R.Le (R.ofQ (invSucc cL2)) (norm (zseg σT H2 hh12 hhH2 x))) {BnT : R}
    (hNT : ∀ {h : R → R} {M : Nat} {ωh : Nat → Nat} (hh : R.UCOn h M ωh) (h1 : Q.Le (Q.abs (invSucc 3)) (mq M))
      (h2 : Q.Le (Q.abs (qr 17 19)) (mq M)),
      (∀ q, Q.Le (invSucc 3) q → Q.Le q (qr 17 19) →
        R.Eqv (h (R.ofQ q)) (logAbsU (zseg σT H2 hh12 hhH2) cL2 (R.ofQ (qr 2 0) * R.ofQ q))) →
      R.Le (R.abs (R.integral hh h1 h2)) BnT) :
    ∀ {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M)
    (hx : Q.Eqv (r.x1 + r.x2) (invSucc 1)) (hx1 : Q.Lt r.x1 (invSucc 3)) (hx2 : Q.Lt (invSucc 3) r.x2)
    (h4M : Q.Le (Q.abs (invSucc 3)) (mq M)) (hy0 : Q.Lt 0 r.y1)
    {c : Nat} (hlow : BdLowF r Xi c) (hlowl : BdLowF (rLow r hy0) Xi c)
    (hlowR : ∀ t, R.Le (R.ofQ (invSucc c)) (norm (Xi (vp r.x2 0 r.y1 t))))
    {k : Nat} (h14 : Q.Le (invSucc 3) r.x2) (hk : Q.Le (invSucc k) (r.x2 + -invSucc 1))
    (he : Q.Le (invSucc 1) (r.x2 + -invSucc 1)) (hZx : Q.Le (mq Z0) r.x2) (hσ : Q.Le (mq sig0) (r.x2 + r.x2))
    {n : Nat} (hn : 2 ≤ n) (hσn : Q.Le (mq (2 + n)) (r.x2 + r.x2))
    {Ba Bb Bc : Nat} (ha0 : Q.Le (Q.abs (invSucc 3)) (mq Ba)) (hb0 : Q.Le (Q.abs r.y2) (mq Bb))
    (hc : R.Le (norm (ctr (invSucc 3) r.y2)) (R.ofQ (mq Bc)))
    {j S K : Nat} {rC rB : Rct} (hC : ∀ w, rC.In w → GD j S w) {m m' : Nat}
    (hsubB : ∀ z, rB.In z → ∀ w, DB z m w → rC.In w)
    (hsubR : ∀ z, (rHalf r hx2).In z → ∀ w, DB z m' w → rB.In w)
    (hxK : Q.Le r.x2 (mq K)) (hy2 : Q.Le (mq 2) r.y1)
    {kG eG : Nat} (hkG : Q.Le (invSucc kG) r.y1) (heG : Q.Le (invSucc eG) r.y1) (hZy : Q.Le (mq Z0) r.y1)
    {jw Sw kw ew Sw' : Nat} (hS1 : 1 ≤ Sw) (hSw : 1 ≤ Sw')
    (hw : ∀ s : Q, Q.Le (invSucc 3) s → Q.Le s r.x2 → FD (2 * jw + 1) Sw kw (hp r.y1 (invSucc 3) r.x2 (R.ofQ s)))
    (hw2 : ∀ s : Q, Q.Le (invSucc 3) s → Q.Le s r.x2 → LD ew Sw' (-cI * (hp r.y1 (invSucc 3) r.x2 (R.ofQ s) + -hf)))
    (hwZ : ∀ s : Q, Q.Le (invSucc 3) s → Q.Le s r.x2 →
      R.Le (R.ofQ (mq Z0)) (norm (hp r.y1 (invSucc 3) r.x2 (R.ofQ s))))
    {kj : Nat} (hFDj : ∀ w, (rHalf r hx2).In w → FD j S kj w)
    (h17 : Q.Lt (qr 17 19) r.x2) (h17M : Q.Le (Q.abs (qr 17 19)) (mq M)) {Bb2 : Nat}
    (hb2 : Q.Le s17 (qr 2 0 * r.x2)) (hbB2 : Q.Le (Q.abs (qr 2 0 * r.x2)) (mq Bb2)) {BnFB : R} (hFB : ∀ {h : R → R} {M : Nat} {ωh : Nat → Nat} (hh : R.UCOn h M ωh) (h1 : Q.Le (Q.abs (qr 17 19)) (mq M)) (h2 : Q.Le (Q.abs r.x2) (mq M)), (∀ q, Q.Le (qr 17 19) q → Q.Le q r.x2 → R.Eqv (h (R.ofQ q)) (logAbsU (zfar σB (qr 2 0 * r.x2) H1 Bb2 hb2 hbB2 hhH1) 7 (R.ofQ (qr 2 0) * R.ofQ q))) → R.Le (R.abs (R.integral hh h1 h2)) BnFB) {BnFT : R} (hFT : ∀ {h : R → R} {M : Nat} {ωh : Nat → Nat} (hh : R.UCOn h M ωh) (h1 : Q.Le (Q.abs (qr 17 19)) (mq M)) (h2 : Q.Le (Q.abs r.x2) (mq M)), (∀ q, Q.Le (qr 17 19) q → Q.Le q r.x2 → R.Eqv (h (R.ofQ q)) (logAbsU (zfar σT (qr 2 0 * r.x2) H2 Bb2 hb2 hbB2 hhH2) 7 (R.ofQ (qr 2 0) * R.ofQ q))) → R.Le (R.abs (R.integral hh h1 h2)) BnFT)
    (hyS1 : Q.Eqv (r.y1 + r.y1) σB) (hyS2 : Q.Eqv (r.y2 + r.y2) σT)
    {x0 y0 : Q} {Kq A MB B0 : Nat} (hxq : Q.Le (Q.abs x0) (mq B0)) (hyq : Q.Le (Q.abs y0) (mq B0))
    (hin : ∀ z, r.In z → R.Le (norm (z + -ctr x0 y0)) (R.ofQ (mq (Kq + 1) * invSucc 7)))
    (nz : Nat) (hMB : (bigSq x0 y0 (4 * pw32 nz Kq - 1)).Bd MB) (zs : Nat → ZPt r M)
    (h0s : ∀ i, i < nz → Eqv (Xi (zs i).z) (ofR (R.ofQ 0)))
    (hap : ∀ i j, i < nz → j < nz → i ≠ j → R.Le (R.ofQ (invSucc A)) (norm ((zs i).z + -(zs j).z)))
    {nt : Nat} (hnz : Eqv (windI (xiHolo hM) (2 * (2 * c + 1) + 1 + 1) hM) (c2pi * ofR (R.ofQ (mq nt))))
    (Nf : Int)
    (hcrit : R.Lt ((((((BnT + BnFT) + (BnT + BnFT)) + ((BnB + BnFB) + (BnB + BnFB))) +
          (R.ofQ r.y2 + -R.ofQ r.y1) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)) + R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)))) +
          (((R.abs (R.ofQ r.y2 + -R.ofQ r.y2) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) + R.abs (R.ofQ r.y1 + -R.ofQ r.y2) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)))) +
              (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) * R.ofQ (Q.abs (r.y2 - r.y1))) +
            ((R.abs (R.ofQ r.y2 + -R.ofQ r.y2) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) + R.abs (R.ofQ r.y1 + -R.ofQ r.y2) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)))) +
              (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) * R.ofQ (Q.abs (r.y2 - r.y1))))) + (R.integral (lftTheta_uc (rHalf_bd hM h4M hx2) q5_le_q3 hkG heG hZy M) hM.y1 hM.y2 + R.integral (lftTheta_uc (rHalf_bd hM h4M hx2) q5_le_q3 hkG heG hZy M) hM.y1 hM.y2) + (R.ofQ r.y2 + -R.ofQ r.y1) * (R.piHalf + R.piHalf) + -(R.ofQ 2 * R.pi * sumH (R.ofQ r.y2) zs nz))
      (R.ofQ (ofInt (Nf + 1)) * ((R.ofQ r.y2 + -R.ofQ r.y1) * R.pi))),
    ∃ N : Int, Eqv (xiCount (rLow_bd hM hy0) c) (c2pi * ofR (R.ofQ (ofInt N))) ∧ N ≤ Nf := by
  intro r M hM hM1 hx hx1 hx2 h4M hy0 c hlow hlowl hlowR k h14 hk he hZx hσ n hn hσn Ba Bb Bc ha0 hb0 hc j S K rC rB hC m m' hsubB hsubR hxK hy2 kG eG hkG heG hZy jw Sw kw ew Sw' hS1 hSw hw hw2 hwZ kj hFDj h17 h17M Bb2 hb2 hbB2 BnFB hFB BnFT hFT hyS1 hyS2 x0 y0 Kq A MB B0 hxq hyq hin nz hMB zs h0s hap nt hnz Nf hcrit
  exact turing_certify_ucF hM hM1 hx hx1 hx2 h4M hy0 hlow hlowl hlowR h14 hk he hZx hσ hn hσn ha0 hb0 hc hC hsubB hsubR hxK hy2 hkG heG hZy hS1 hSw hw hw2 hwZ hFDj h17 h17M hb2 hbB2 hh11 hhH1 hyS1 hl1 hNB hFB hh12 hhH2 hyS2 hl2 hNT hFT hxq hyq hin (A := A) nz hMB zs h0s hap hnz Nf hcrit

set_option linter.unusedVariables false in
theorem turing_certify_dom_numF {σB : Q} {H1 cL1 : Nat} (hh11 : Q.Le 1 σB) (hhH1 : Q.Le (Q.abs σB) (mq H1))
    (hl1 : ∀ x, R.Le (R.ofQ (invSucc cL1)) (norm (zseg σB H1 hh11 hhH1 x))) {BnB : R}
    (hNB : ∀ {h : R → R} {M : Nat} {ωh : Nat → Nat} (hh : R.UCOn h M ωh) (h1 : Q.Le (Q.abs (invSucc 3)) (mq M))
      (h2 : Q.Le (Q.abs (qr 17 19)) (mq M)),
      (∀ q, Q.Le (invSucc 3) q → Q.Le q (qr 17 19) →
        R.Eqv (h (R.ofQ q)) (logAbsU (zseg σB H1 hh11 hhH1) cL1 (R.ofQ (qr 2 0) * R.ofQ q))) →
      R.Le (R.abs (R.integral hh h1 h2)) BnB)
    {σT : Q} {H2 cL2 : Nat} (hh12 : Q.Le 1 σT) (hhH2 : Q.Le (Q.abs σT) (mq H2))
    (hl2 : ∀ x, R.Le (R.ofQ (invSucc cL2)) (norm (zseg σT H2 hh12 hhH2 x))) {BnT : R}
    (hNT : ∀ {h : R → R} {M : Nat} {ωh : Nat → Nat} (hh : R.UCOn h M ωh) (h1 : Q.Le (Q.abs (invSucc 3)) (mq M))
      (h2 : Q.Le (Q.abs (qr 17 19)) (mq M)),
      (∀ q, Q.Le (invSucc 3) q → Q.Le q (qr 17 19) →
        R.Eqv (h (R.ofQ q)) (logAbsU (zseg σT H2 hh12 hhH2) cL2 (R.ofQ (qr 2 0) * R.ofQ q))) →
      R.Le (R.abs (R.integral hh h1 h2)) BnT) :
    ∀ {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M)
    (hx : Q.Eqv (r.x1 + r.x2) (invSucc 1)) (hx1 : Q.Lt r.x1 (invSucc 3)) (hx2 : Q.Lt (invSucc 3) r.x2)
    (h4M : Q.Le (Q.abs (invSucc 3)) (mq M)) (hy0 : Q.Lt 0 r.y1)
    {c : Nat} (hlow : BdLowF r Xi c) (hlowl : BdLowF (rLow r hy0) Xi c)
    (hlowR : ∀ t, R.Le (R.ofQ (invSucc c)) (norm (Xi (vp r.x2 0 r.y1 t))))
    {k : Nat} (h14 : Q.Le (invSucc 3) r.x2) (hk : Q.Le (invSucc k) (r.x2 + -invSucc 1))
    (he : Q.Le (invSucc 1) (r.x2 + -invSucc 1)) (hZx : Q.Le (mq Z0) r.x2) (hσ : Q.Le (mq sig0) (r.x2 + r.x2))
    {n : Nat} (hn : 2 ≤ n) (hσn : Q.Le (mq (2 + n)) (r.x2 + r.x2))
    {Ba Bb Bc : Nat} (ha0 : Q.Le (Q.abs (invSucc 3)) (mq Ba)) (hb0 : Q.Le (Q.abs r.y2) (mq Bb))
    (hc : R.Le (norm (ctr (invSucc 3) r.y2)) (R.ofQ (mq Bc)))
    {j S K : Nat} {rC rB : Rct} (hC : ∀ w, rC.In w → GD j S w) {m m' : Nat}
    (hsubB : ∀ z, rB.In z → ∀ w, DB z m w → rC.In w)
    (hsubR : ∀ z, (rHalf r hx2).In z → ∀ w, DB z m' w → rB.In w)
    (hxK : Q.Le r.x2 (mq K)) (hy2 : Q.Le (mq 2) r.y1)
    {kG eG : Nat} (hkG : Q.Le (invSucc kG) r.y1) (heG : Q.Le (invSucc eG) r.y1) (hZy : Q.Le (mq Z0) r.y1)
    (hj : 2 * 1 + 1 ≤ j) (hS : M + M ≤ S)
    (h17 : Q.Lt (qr 17 19) r.x2) (h17M : Q.Le (Q.abs (qr 17 19)) (mq M)) {Bb2 : Nat}
    (hb2 : Q.Le s17 (qr 2 0 * r.x2)) (hbB2 : Q.Le (Q.abs (qr 2 0 * r.x2)) (mq Bb2)) {BnFB : R} (hFB : ∀ {h : R → R} {M : Nat} {ωh : Nat → Nat} (hh : R.UCOn h M ωh) (h1 : Q.Le (Q.abs (qr 17 19)) (mq M)) (h2 : Q.Le (Q.abs r.x2) (mq M)), (∀ q, Q.Le (qr 17 19) q → Q.Le q r.x2 → R.Eqv (h (R.ofQ q)) (logAbsU (zfar σB (qr 2 0 * r.x2) H1 Bb2 hb2 hbB2 hhH1) 7 (R.ofQ (qr 2 0) * R.ofQ q))) → R.Le (R.abs (R.integral hh h1 h2)) BnFB) {BnFT : R} (hFT : ∀ {h : R → R} {M : Nat} {ωh : Nat → Nat} (hh : R.UCOn h M ωh) (h1 : Q.Le (Q.abs (qr 17 19)) (mq M)) (h2 : Q.Le (Q.abs r.x2) (mq M)), (∀ q, Q.Le (qr 17 19) q → Q.Le q r.x2 → R.Eqv (h (R.ofQ q)) (logAbsU (zfar σT (qr 2 0 * r.x2) H2 Bb2 hb2 hbB2 hhH2) 7 (R.ofQ (qr 2 0) * R.ofQ q))) → R.Le (R.abs (R.integral hh h1 h2)) BnFT)
    (hyS1 : Q.Eqv (r.y1 + r.y1) σB) (hyS2 : Q.Eqv (r.y2 + r.y2) σT)
    {x0 y0 : Q} {Kq A MB B0 : Nat} (hxq : Q.Le (Q.abs x0) (mq B0)) (hyq : Q.Le (Q.abs y0) (mq B0))
    (hin : ∀ z, r.In z → R.Le (norm (z + -ctr x0 y0)) (R.ofQ (mq (Kq + 1) * invSucc 7)))
    (nz : Nat) (hMB : (bigSq x0 y0 (4 * pw32 nz Kq - 1)).Bd MB) (zs : Nat → ZPt r M)
    (h0s : ∀ i, i < nz → Eqv (Xi (zs i).z) (ofR (R.ofQ 0)))
    (hap : ∀ i j, i < nz → j < nz → i ≠ j → R.Le (R.ofQ (invSucc A)) (norm ((zs i).z + -(zs j).z)))
    {nt : Nat} (hnz : Eqv (windI (xiHolo hM) (2 * (2 * c + 1) + 1 + 1) hM) (c2pi * ofR (R.ofQ (mq nt))))
    (Nf : Int)
    (hcrit : R.Lt ((((((BnT + BnFT) + (BnT + BnFT)) + ((BnB + BnFB) + (BnB + BnFB))) +
          (R.ofQ r.y2 + -R.ofQ r.y1) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)) + R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)))) +
          (((R.abs (R.ofQ r.y2 + -R.ofQ r.y2) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) + R.abs (R.ofQ r.y1 + -R.ofQ r.y2) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)))) +
              (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) * R.ofQ (Q.abs (r.y2 - r.y1))) +
            ((R.abs (R.ofQ r.y2 + -R.ofQ r.y2) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) + R.abs (R.ofQ r.y1 + -R.ofQ r.y2) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)))) +
              (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) * R.ofQ (Q.abs (r.y2 - r.y1))))) + (R.integral (lftTheta_uc (rHalf_bd hM h4M hx2) q5_le_q3 hkG heG hZy M) hM.y1 hM.y2 + R.integral (lftTheta_uc (rHalf_bd hM h4M hx2) q5_le_q3 hkG heG hZy M) hM.y1 hM.y2) + (R.ofQ r.y2 + -R.ofQ r.y1) * (R.piHalf + R.piHalf) + -(R.ofQ 2 * R.pi * sumH (R.ofQ r.y2) zs nz))
      (R.ofQ (ofInt (Nf + 1)) * ((R.ofQ r.y2 + -R.ofQ r.y1) * R.pi))),
    ∃ N : Int, Eqv (xiCount (rLow_bd hM hy0) c) (c2pi * ofR (R.ofQ (ofInt N))) ∧ N ≤ Nf := by
  intro r M hM hM1 hx hx1 hx2 h4M hy0 c hlow hlowl hlowR k h14 hk he hZx hσ n hn hσn Ba Bb Bc ha0 hb0 hc j S K rC rB hC m m' hsubB hsubR hxK hy2 kG eG hkG heG hZy hj hS h17 h17M Bb2 hb2 hbB2 BnFB hFB BnFT hFT hyS1 hyS2 x0 y0 Kq A MB B0 hxq hyq hin nz hMB zs h0s hap nt hnz Nf hcrit
  have hB := rHalf_bd hM h4M hx2
  have hkA : Q.Le (invSucc kG) (Q.abs r.y1) := Q.le_trans hkG (Q.le_abs_self _)
  have hZA : Q.Le (mq Z0) (Q.abs r.y1) := Q.le_trans hZy (Q.le_abs_self _)
  exact (turing_certify_logT_numF hh11 hhH1 hl1 hNB hh12 hhH2 hl2 hNT) hM hM1 hx hx1 hx2 h4M hy0 hlow hlowl hlowR h14 hk he hZx hσ hn hσn ha0 hb0 hc hC hsubB hsubR hxK hy2
    hkG heG hZy (jw := 1) (Sw := M + M) (kw := kG) (ew := eG) (Sw' := M + M + 1) (by omega) (by omega)
    (fun s h1 h2 => hp_FD hB hM.y1 hkA h1 h1 h2) (fun s h1 h2 => hp_LDmi hB hM.y1 heG h1 h2)
    (fun s _ _ => hp_Z hZA) (kj := kG) (fun w hw => FD_mono hj hS (Nat.le_refl _) (rHalf_FD hM h4M hx2 hkG hw))
    h17 h17M hb2 hbB2 hFB hFT hyS1 hyS2 hxq hyq hin (A := A) nz hMB zs h0s hap hnz Nf hcrit

set_option linter.unusedVariables false in
theorem turing_certify_gam_numF {σB : Q} {H1 cL1 : Nat} (hh11 : Q.Le 1 σB) (hhH1 : Q.Le (Q.abs σB) (mq H1))
    (hl1 : ∀ x, R.Le (R.ofQ (invSucc cL1)) (norm (zseg σB H1 hh11 hhH1 x))) {BnB : R}
    (hNB : ∀ {h : R → R} {M : Nat} {ωh : Nat → Nat} (hh : R.UCOn h M ωh) (h1 : Q.Le (Q.abs (invSucc 3)) (mq M))
      (h2 : Q.Le (Q.abs (qr 17 19)) (mq M)),
      (∀ q, Q.Le (invSucc 3) q → Q.Le q (qr 17 19) →
        R.Eqv (h (R.ofQ q)) (logAbsU (zseg σB H1 hh11 hhH1) cL1 (R.ofQ (qr 2 0) * R.ofQ q))) →
      R.Le (R.abs (R.integral hh h1 h2)) BnB)
    {σT : Q} {H2 cL2 : Nat} (hh12 : Q.Le 1 σT) (hhH2 : Q.Le (Q.abs σT) (mq H2))
    (hl2 : ∀ x, R.Le (R.ofQ (invSucc cL2)) (norm (zseg σT H2 hh12 hhH2 x))) {BnT : R}
    (hNT : ∀ {h : R → R} {M : Nat} {ωh : Nat → Nat} (hh : R.UCOn h M ωh) (h1 : Q.Le (Q.abs (invSucc 3)) (mq M))
      (h2 : Q.Le (Q.abs (qr 17 19)) (mq M)),
      (∀ q, Q.Le (invSucc 3) q → Q.Le q (qr 17 19) →
        R.Eqv (h (R.ofQ q)) (logAbsU (zseg σT H2 hh12 hhH2) cL2 (R.ofQ (qr 2 0) * R.ofQ q))) →
      R.Le (R.abs (R.integral hh h1 h2)) BnT) :
    ∀ {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M)
    (hx : Q.Eqv (r.x1 + r.x2) (invSucc 1)) (hx1 : Q.Lt r.x1 (invSucc 3)) (hx2 : Q.Lt (invSucc 3) r.x2)
    (h4M : Q.Le (Q.abs (invSucc 3)) (mq M)) (hy0 : Q.Lt 0 r.y1)
    {c : Nat} (hlow : BdLowF r Xi c) (hlowl : BdLowF (rLow r hy0) Xi c)
    (hlowR : ∀ t, R.Le (R.ofQ (invSucc c)) (norm (Xi (vp r.x2 0 r.y1 t))))
    {k : Nat} (h14 : Q.Le (invSucc 3) r.x2) (hk : Q.Le (invSucc k) (r.x2 + -invSucc 1))
    (he : Q.Le (invSucc 1) (r.x2 + -invSucc 1)) (hZx : Q.Le (mq Z0) r.x2) (hσ : Q.Le (mq sig0) (r.x2 + r.x2))
    {n : Nat} (hn : 2 ≤ n) (hσn : Q.Le (mq (2 + n)) (r.x2 + r.x2))
    {Ba Bb Bc : Nat} (ha0 : Q.Le (Q.abs (invSucc 3)) (mq Ba)) (hb0 : Q.Le (Q.abs r.y2) (mq Bb))
    (hc : R.Le (norm (ctr (invSucc 3) r.y2)) (R.ofQ (mq Bc)))
    {K : Nat}
    (hxK : Q.Le r.x2 (mq K)) (hy2 : Q.Le (mq 2) r.y1)
    {kG eG : Nat} (hkG : Q.Le (invSucc kG) r.y1) (heG : Q.Le (invSucc eG) r.y1) (hZy : Q.Le (mq Z0) r.y1)
    (h17 : Q.Lt (qr 17 19) r.x2) (h17M : Q.Le (Q.abs (qr 17 19)) (mq M)) {Bb2 : Nat}
    (hb2 : Q.Le s17 (qr 2 0 * r.x2)) (hbB2 : Q.Le (Q.abs (qr 2 0 * r.x2)) (mq Bb2)) {BnFB : R} (hFB : ∀ {h : R → R} {M : Nat} {ωh : Nat → Nat} (hh : R.UCOn h M ωh) (h1 : Q.Le (Q.abs (qr 17 19)) (mq M)) (h2 : Q.Le (Q.abs r.x2) (mq M)), (∀ q, Q.Le (qr 17 19) q → Q.Le q r.x2 → R.Eqv (h (R.ofQ q)) (logAbsU (zfar σB (qr 2 0 * r.x2) H1 Bb2 hb2 hbB2 hhH1) 7 (R.ofQ (qr 2 0) * R.ofQ q))) → R.Le (R.abs (R.integral hh h1 h2)) BnFB) {BnFT : R} (hFT : ∀ {h : R → R} {M : Nat} {ωh : Nat → Nat} (hh : R.UCOn h M ωh) (h1 : Q.Le (Q.abs (qr 17 19)) (mq M)) (h2 : Q.Le (Q.abs r.x2) (mq M)), (∀ q, Q.Le (qr 17 19) q → Q.Le q r.x2 → R.Eqv (h (R.ofQ q)) (logAbsU (zfar σT (qr 2 0 * r.x2) H2 Bb2 hb2 hbB2 hhH2) 7 (R.ofQ (qr 2 0) * R.ofQ q))) → R.Le (R.abs (R.integral hh h1 h2)) BnFT)
    (hyS1 : Q.Eqv (r.y1 + r.y1) σB) (hyS2 : Q.Eqv (r.y2 + r.y2) σT)
    {x0 y0 : Q} {Kq A MB B0 : Nat} (hxq : Q.Le (Q.abs x0) (mq B0)) (hyq : Q.Le (Q.abs y0) (mq B0))
    (hin : ∀ z, r.In z → R.Le (norm (z + -ctr x0 y0)) (R.ofQ (mq (Kq + 1) * invSucc 7)))
    (nz : Nat) (hMB : (bigSq x0 y0 (4 * pw32 nz Kq - 1)).Bd MB) (zs : Nat → ZPt r M)
    (h0s : ∀ i, i < nz → Eqv (Xi (zs i).z) (ofR (R.ofQ 0)))
    (hap : ∀ i j, i < nz → j < nz → i ≠ j → R.Le (R.ofQ (invSucc A)) (norm ((zs i).z + -(zs j).z)))
    {nt : Nat} (hnz : Eqv (windI (xiHolo hM) (2 * (2 * c + 1) + 1 + 1) hM) (c2pi * ofR (R.ofQ (mq nt))))
    (Nf : Int)
    (hcrit : R.Lt ((((((BnT + BnFT) + (BnT + BnFT)) + ((BnB + BnFB) + (BnB + BnFB))) +
          (R.ofQ r.y2 + -R.ofQ r.y1) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)) + R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)))) +
          (((R.abs (R.ofQ r.y2 + -R.ofQ r.y2) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) + R.abs (R.ofQ r.y1 + -R.ofQ r.y2) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)))) +
              (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) * R.ofQ (Q.abs (r.y2 - r.y1))) +
            ((R.abs (R.ofQ r.y2 + -R.ofQ r.y2) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) + R.abs (R.ofQ r.y1 + -R.ofQ r.y2) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)))) +
              (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) * R.ofQ (Q.abs (r.y2 - r.y1))))) + (R.integral (lftTheta_uc (rHalf_bd hM h4M hx2) q5_le_q3 hkG heG hZy M) hM.y1 hM.y2 + R.integral (lftTheta_uc (rHalf_bd hM h4M hx2) q5_le_q3 hkG heG hZy M) hM.y1 hM.y2) + (R.ofQ r.y2 + -R.ofQ r.y1) * (R.piHalf + R.piHalf) + -(R.ofQ 2 * R.pi * sumH (R.ofQ r.y2) zs nz))
      (R.ofQ (ofInt (Nf + 1)) * ((R.ofQ r.y2 + -R.ofQ r.y1) * R.pi))),
    ∃ N : Int, Eqv (xiCount (rLow_bd hM hy0) c) (c2pi * ofR (R.ofQ (ofInt N))) ∧ N ≤ Nf := by
  intro r M hM hM1 hx hx1 hx2 h4M hy0 c hlow hlowl hlowR k h14 hk he hZx hσ n hn hσn Ba Bb Bc ha0 hb0 hc K hxK hy2 kG eG hkG heG hZy h17 h17M Bb2 hb2 hbB2 BnFB hFB BnFT hFT hyS1 hyS2 x0 y0 Kq A MB B0 hxq hyq hin nz hMB zs h0s hap nt hnz Nf hcrit
  exact (turing_certify_dom_numF hh11 hhH1 hl1 hNB hh12 hhH2 hl2 hNT) hM hM1 hx hx1 hx2 h4M hy0 hlow hlowl hlowR h14 hk he hZx hσ hn hσn ha0 hb0 hc
    (fun w hw => grow2_GD hM h4M hx2 hw) (fun z hz w hw => grow_DB hz hw) (fun z hz w hw => grow_DB hz hw)
    hxK hy2 hkG heG hZy (by omega) (by omega)
    h17 h17M hb2 hbB2 hFB hFT hyS1 hyS2 hxq hyq hin (A := A) nz hMB zs h0s hap hnz Nf hcrit

set_option linter.unusedVariables false in
/-- **Turing's criterion on the wide rectangle with every side bound per height**: `turing_certify_wide` with the far
  part of each horizontal side (`σ ∈ [17/10, 2x₂]`) a hypothesis `hFB`, `hFT` at that side's own height instead of one
  bound for all heights, so that both can be computed. -/
theorem turing_certify_wideF {σB : Q} {H1 cL1 : Nat} (hh11 : Q.Le 1 σB) (hhH1 : Q.Le (Q.abs σB) (mq H1))
    (hl1 : ∀ x, R.Le (R.ofQ (invSucc cL1)) (norm (zseg σB H1 hh11 hhH1 x))) {BnB : R}
    (hNB : ∀ {h : R → R} {M : Nat} {ωh : Nat → Nat} (hh : R.UCOn h M ωh) (h1 : Q.Le (Q.abs (invSucc 3)) (mq M))
      (h2 : Q.Le (Q.abs (qr 17 19)) (mq M)),
      (∀ q, Q.Le (invSucc 3) q → Q.Le q (qr 17 19) →
        R.Eqv (h (R.ofQ q)) (logAbsU (zseg σB H1 hh11 hhH1) cL1 (R.ofQ (qr 2 0) * R.ofQ q))) →
      R.Le (R.abs (R.integral hh h1 h2)) BnB)
    {σT : Q} {H2 cL2 : Nat} (hh12 : Q.Le 1 σT) (hhH2 : Q.Le (Q.abs σT) (mq H2))
    (hl2 : ∀ x, R.Le (R.ofQ (invSucc cL2)) (norm (zseg σT H2 hh12 hhH2 x))) {BnT : R}
    (hNT : ∀ {h : R → R} {M : Nat} {ωh : Nat → Nat} (hh : R.UCOn h M ωh) (h1 : Q.Le (Q.abs (invSucc 3)) (mq M))
      (h2 : Q.Le (Q.abs (qr 17 19)) (mq M)),
      (∀ q, Q.Le (invSucc 3) q → Q.Le q (qr 17 19) →
        R.Eqv (h (R.ofQ q)) (logAbsU (zseg σT H2 hh12 hhH2) cL2 (R.ofQ (qr 2 0) * R.ofQ q))) →
      R.Le (R.abs (R.integral hh h1 h2)) BnT) :
    ∀ {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M)
    (hx : Q.Eqv (r.x1 + r.x2) (invSucc 1)) (hx1 : Q.Lt r.x1 (invSucc 3)) (hx2 : Q.Lt (invSucc 3) r.x2)
    (h4M : Q.Le (Q.abs (invSucc 3)) (mq M)) (hy0 : Q.Lt 0 r.y1)
    {k : Nat} (h14 : Q.Le (invSucc 3) r.x2) (hk : Q.Le (invSucc k) (r.x2 + -invSucc 1))
    {Nx e : Nat} (hN : Q.Le r.x2 (mq Nx)) (h1x : Q.Le 1 r.x2) (hky : Q.Le (invSucc k) r.y1) (he3 : 3 ≤ e)
    (hZ1 : ZReNum r.y1 e) (hZ2 : ZReNum r.y2 e)
    (he : Q.Le (invSucc 1) (r.x2 + -invSucc 1)) (hZx : Q.Le (mq Z0) r.x2) (hσ : Q.Le (mq sig0) (r.x2 + r.x2))
    {n : Nat} (hn : 2 ≤ n) (hσn : Q.Le (mq (2 + n)) (r.x2 + r.x2))
    {Ba Bb Bc : Nat} (ha0 : Q.Le (Q.abs (invSucc 3)) (mq Ba)) (hb0 : Q.Le (Q.abs r.y2) (mq Bb))
    (hc : R.Le (norm (ctr (invSucc 3) r.y2)) (R.ofQ (mq Bc)))
    {K : Nat}
    (hxK : Q.Le r.x2 (mq K)) (hy2 : Q.Le (mq 2) r.y1)
    {kG eG : Nat} (hkG : Q.Le (invSucc kG) r.y1) (heG : Q.Le (invSucc eG) r.y1) (hZy : Q.Le (mq Z0) r.y1)
    (h17 : Q.Lt (qr 17 19) r.x2) (h17M : Q.Le (Q.abs (qr 17 19)) (mq M)) {Bb2 : Nat}
    (hb2 : Q.Le s17 (qr 2 0 * r.x2)) (hbB2 : Q.Le (Q.abs (qr 2 0 * r.x2)) (mq Bb2)) {BnFB : R} (hFB : ∀ {h : R → R} {M : Nat} {ωh : Nat → Nat} (hh : R.UCOn h M ωh) (h1 : Q.Le (Q.abs (qr 17 19)) (mq M)) (h2 : Q.Le (Q.abs r.x2) (mq M)), (∀ q, Q.Le (qr 17 19) q → Q.Le q r.x2 → R.Eqv (h (R.ofQ q)) (logAbsU (zfar σB (qr 2 0 * r.x2) H1 Bb2 hb2 hbB2 hhH1) 7 (R.ofQ (qr 2 0) * R.ofQ q))) → R.Le (R.abs (R.integral hh h1 h2)) BnFB) {BnFT : R} (hFT : ∀ {h : R → R} {M : Nat} {ωh : Nat → Nat} (hh : R.UCOn h M ωh) (h1 : Q.Le (Q.abs (qr 17 19)) (mq M)) (h2 : Q.Le (Q.abs r.x2) (mq M)), (∀ q, Q.Le (qr 17 19) q → Q.Le q r.x2 → R.Eqv (h (R.ofQ q)) (logAbsU (zfar σT (qr 2 0 * r.x2) H2 Bb2 hb2 hbB2 hhH2) 7 (R.ofQ (qr 2 0) * R.ofQ q))) → R.Le (R.abs (R.integral hh h1 h2)) BnFT)
    (hyS1 : Q.Eqv (r.y1 + r.y1) σB) (hyS2 : Q.Eqv (r.y2 + r.y2) σT)
    {x0 y0 : Q} {Kq A MB B0 : Nat} (hxq : Q.Le (Q.abs x0) (mq B0)) (hyq : Q.Le (Q.abs y0) (mq B0))
    (hin : ∀ z, r.In z → R.Le (norm (z + -ctr x0 y0)) (R.ofQ (mq (Kq + 1) * invSucc 7)))
    (nz : Nat) (hMB : (bigSq x0 y0 (4 * pw32 nz Kq - 1)).Bd MB) (zs : Nat → ZPt r M)
    (h0s : ∀ i, i < nz → Eqv (Xi (zs i).z) (ofR (R.ofQ 0)))
    (hap : ∀ i j, i < nz → j < nz → i ≠ j → R.Le (R.ofQ (invSucc A)) (norm ((zs i).z + -(zs j).z)))
    {nt : Nat} (hnz : Eqv (windI (xiHolo hM) (2 * (2 * (cXW k (4 ^ Nx - 1) (GLA (M + M)) e) + 1) + 1 + 1) hM) (c2pi * ofR (R.ofQ (mq nt))))
    (Nf : Int)
    (hcrit : R.Lt ((((((BnT + BnFT) + (BnT + BnFT)) + ((BnB + BnFB) + (BnB + BnFB))) +
          (R.ofQ r.y2 + -R.ofQ r.y1) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)) + R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)))) +
          (((R.abs (R.ofQ r.y2 + -R.ofQ r.y2) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) + R.abs (R.ofQ r.y1 + -R.ofQ r.y2) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)))) +
              (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) * R.ofQ (Q.abs (r.y2 - r.y1))) +
            ((R.abs (R.ofQ r.y2 + -R.ofQ r.y2) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) + R.abs (R.ofQ r.y1 + -R.ofQ r.y2) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)))) +
              (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) * R.ofQ (Q.abs (r.y2 - r.y1))))) + (R.integral (lftTheta_uc (rHalf_bd hM h4M hx2) q5_le_q3 hkG heG hZy M) hM.y1 hM.y2 + R.integral (lftTheta_uc (rHalf_bd hM h4M hx2) q5_le_q3 hkG heG hZy M) hM.y1 hM.y2) + (R.ofQ r.y2 + -R.ofQ r.y1) * (R.piHalf + R.piHalf) + -(R.ofQ 2 * R.pi * sumH (R.ofQ r.y2) zs nz))
      (R.ofQ (ofInt (Nf + 1)) * ((R.ofQ r.y2 + -R.ofQ r.y1) * R.pi))),
    ∃ N : Int, Eqv (xiCount (rLow_bd hM hy0) (cXW k (4 ^ Nx - 1) (GLA (M + M)) e)) (c2pi * ofR (R.ofQ (ofInt N))) ∧ N ≤ Nf := by
  intro r M hM hM1 hx hx1 hx2 h4M hy0 k h14 hk Nx e hN h1x hky he3 hZ1 hZ2 he hZx hσ n hn hσn Ba Bb Bc ha0 hb0 hc K hxK hy2 kG eG hkG heG hZy h17 h17M Bb2 hb2 hbB2 BnFB hFB BnFT hFT hyS1 hyS2 x0 y0 Kq A MB B0 hxq hyq hin nz hMB zs h0s hap nt hnz Nf hcrit
  obtain ⟨l1, l2, l3⟩ := xi_low_wide hM hx hx1 h1x hN hy0 hky hk he3 hZ1 hZ2
  exact (turing_certify_gam_numF hh11 hhH1 hl1 hNB hh12 hhH2 hl2 hNT) hM hM1 hx hx1 hx2 h4M hy0 l1 l2 l3 h14 hk he hZx hσ hn hσn
    ha0 hb0 hc hxK hy2 hkG heG hZy h17 h17M hb2 hbB2 hFB hFT hyS1 hyS2 hxq hyq hin (A := A) nz hMB zs h0s hap hnz Nf hcrit

end Cx

end TDLean.Constructive
