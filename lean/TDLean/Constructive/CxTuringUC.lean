/-
  TDLean.Constructive.CxTuringUC -- **the continuity data of Turing's bound, supplied** (W648, Turing's bound TB5, part 35).

  The sixteen uniform-continuity hypotheses of `Cx.turing_certify` (`log|F|` along the horizontal sides, the weighted
  vertical integrands `(t − y₂) Re(F'/F)`, and `F'/F` along the horizontal sides, for `F = ξ` on Turing's rectangle and
  `F = G` on its right half) are constructed from the holomorphy data: `Cx.sideUs_ucOn` with the boundary lower bound
  (`Cx.bot_uc`, `Cx.top_uc`), `Cx.vp_uci0` with `R.ucOn_mul` (`Cx.vert_lin_uc`) and `Cx.hp_uci` (`Cx.hp_uci_ex`).
  **`Cx.turing_certify_uc`** is the completeness criterion without them.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxTuringCert

namespace TDLean.Constructive

open Q

namespace Cx

section
variable {r : Rct} {F F' : Cx → Cx} (hF : HoloR r F F')

include hF in
theorem bot_uc {c : Nat} (hlow : BdLowF r F c) (M : Nat) : ∃ ω, R.UCOn (sideUs F r r.y1 c) M ω :=
  ⟨_, sideUs_ucOn hF (Q.le_refl _) (Q.le_of_lt r.hy) (fun t => (hlow t).1) M⟩

include hF in
theorem top_uc {c : Nat} (hlow : BdLowF r F c) (M : Nat) : ∃ ω, R.UCOn (sideUs F r r.y2 c) M ω :=
  ⟨_, sideUs_ucOn hF (Q.le_of_lt r.hy) (Q.le_refl _) (fun t => (hlow t).2.1) M⟩

include hF in
theorem vert_lin_uc {x : Q} (h1 : Q.Le r.x1 x) (h2 : Q.Le x r.x2) (m M : Nat) {b : Q} {Bb : Nat}
    (hb : Q.Le (Q.abs b) (mq Bb)) :
    ∃ ω, R.UCOn (fun t => (t + -R.ofQ b) * (wF F F' m (vp x r.y1 r.y2 t)).re) M ω :=
  ⟨_, R.ucOn_mul (R.ucOn_lin b M) (reUCI (vp_uci0 (hF.ucs m).2 h1 h2 M)) (fun _ hx => lin_bdQ hb hx)
    (fun t _ => R.le_trans (abs_re_le _) (wF_bd_r hF m (vp_in r h1 h2 t)))⟩

include hF in
theorem hp_uci_ex (m : Nat) {y : Q} (h1 : Q.Le r.y1 y) (h2 : Q.Le y r.y2) (M : Nat) :
    ∃ ω, UCI (fun t => wF F F' m (hp y r.x1 r.x2 t)) M ω :=
  ⟨_, hp_uci (hF.ucs m).2 h1 h2 M⟩

end

set_option linter.unusedVariables false in
/-- **Turing's completeness criterion, with the continuity data built in** (`Cx.turing_certify` without the sixteen
  uniform-continuity hypotheses).: if the zeros found in the box above make
  `E + 2∫Θ + hπ − 2π Σᵢ (y₂ − γᵢ) < (N_f + 1) hπ`, the count `N` of the box below is at most `N_f`.: for `k` listed zeros out of `n = k + m` in the box,
  `2π Σᵢ (y₂ − γᵢ) − 2∫Θ − (y₂ − y₁)(π − Nπ) ≤ E` and `−E ≤ 2π Σᵢ (y₂ − γᵢ) + 2πm(y₂ − y₁) − 2∫Θ − (y₂ − y₁)(π − Nπ)`. -/
theorem turing_certify_uc {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M)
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
    (hb2 : Q.Le s17 (qr 2 0 * r.x2)) (hbB2 : Q.Le (Q.abs (qr 2 0 * r.x2)) (mq Bb2)) {BnF : R} (hF : ∀ {hS : Q} {H : Nat} (hhH : Q.Le (Q.abs hS) (mq H)) {h : R → R} {M : Nat} {ωh : Nat → Nat} (hh : R.UCOn h M ωh) (h1 : Q.Le (Q.abs (qr 17 19)) (mq M)) (h2 : Q.Le (Q.abs r.x2) (mq M)), (∀ q, Q.Le (qr 17 19) q → Q.Le q r.x2 → R.Eqv (h (R.ofQ q)) (logAbsU (zfar hS (qr 2 0 * r.x2) H Bb2 hb2 hbB2 hhH) 7 (R.ofQ (qr 2 0) * R.ofQ q))) → R.Le (R.abs (R.integral hh h1 h2)) BnF)
    {σB : Q} {H1 cL1 : Nat} (hh11 : Q.Le 1 σB) (hhH1 : Q.Le (Q.abs σB) (mq H1)) (hyS1 : Q.Eqv (r.y1 + r.y1) σB)
    (hl1 : ∀ x, R.Le (R.ofQ (invSucc cL1)) (norm (zseg σB H1 hh11 hhH1 x))) {BnB : R}
    (hNB : ∀ {h : R → R} {M : Nat} {ωh : Nat → Nat} (hh : R.UCOn h M ωh) (h1 : Q.Le (Q.abs (invSucc 3)) (mq M))
      (h2 : Q.Le (Q.abs (qr 17 19)) (mq M)),
      (∀ q, Q.Le (invSucc 3) q → Q.Le q (qr 17 19) →
        R.Eqv (h (R.ofQ q)) (logAbsU (zseg σB H1 hh11 hhH1) cL1 (R.ofQ (qr 2 0) * R.ofQ q))) →
      R.Le (R.abs (R.integral hh h1 h2)) BnB)
    {σT : Q} {H2 cL2 : Nat} (hh12 : Q.Le 1 σT) (hhH2 : Q.Le (Q.abs σT) (mq H2)) (hyS2 : Q.Eqv (r.y2 + r.y2) σT)
    (hl2 : ∀ x, R.Le (R.ofQ (invSucc cL2)) (norm (zseg σT H2 hh12 hhH2 x))) {BnT : R}
    (hNT : ∀ {h : R → R} {M : Nat} {ωh : Nat → Nat} (hh : R.UCOn h M ωh) (h1 : Q.Le (Q.abs (invSucc 3)) (mq M))
      (h2 : Q.Le (Q.abs (qr 17 19)) (mq M)),
      (∀ q, Q.Le (invSucc 3) q → Q.Le q (qr 17 19) →
        R.Eqv (h (R.ofQ q)) (logAbsU (zseg σT H2 hh12 hhH2) cL2 (R.ofQ (qr 2 0) * R.ofQ q))) →
      R.Le (R.abs (R.integral hh h1 h2)) BnT)
    {x0 y0 : Q} {Kq A MB B0 : Nat} (hxq : Q.Le (Q.abs x0) (mq B0)) (hyq : Q.Le (Q.abs y0) (mq B0))
    (hin : ∀ z, r.In z → R.Le (norm (z + -ctr x0 y0)) (R.ofQ (mq (Kq + 1) * invSucc 7)))
    (nz : Nat) (hMB : (bigSq x0 y0 (4 * pw32 nz Kq - 1)).Bd MB) (zs : Nat → ZPt r M)
    (h0s : ∀ i, i < nz → Eqv (Xi (zs i).z) (ofR (R.ofQ 0)))
    (hap : ∀ i j, i < nz → j < nz → i ≠ j → R.Le (R.ofQ (invSucc A)) (norm ((zs i).z + -(zs j).z)))
    {nt : Nat} (hnz : Eqv (windI (xiHolo hM) (2 * (2 * c + 1) + 1 + 1) hM) (c2pi * ofR (R.ofQ (mq nt))))
    (Nf : Int)
    (hcrit : R.Lt ((((((BnT + BnF) + (BnT + BnF)) + ((BnB + BnF) + (BnB + BnF))) +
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
  exact turing_certify hM hM1 hx hx1 hx2 h4M hy0 hlow hlowl hlowR h14 hk he hZx hσ hn hσn ha0 hb0 hc hC hsubB hsubR hxK hy2 hkG heG hZy hS1 hSw hw hw2 hwZ hUB hUB' hUT hUT' hWR hWL hIB hIB' hIT hIT' gUB gUT gWR gWL gIB gIT hFDj h17 h17M hb2 hbB2 hF hh11 hhH1 hyS1 hl1 hNB hh12 hhH2 hyS2 hl2 hNT hxq hyq hin (A := A) nz hMB zs h0s hap hnz Nf hcrit

end Cx

end TDLean.Constructive
