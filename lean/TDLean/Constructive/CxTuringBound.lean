/-
  TDLean.Constructive.CxTuringBound -- **Turing's bound in moment form with explicit error terms** (W639, Turing's bound
  TB5, part 26).

  `Cx.turing_moment_inst` with its remaining terms bounded: the top and bottom `log|ζ|`-parts by `Cx.zside_bd` (the near
  part by the unconditional-height estimate of `Cx.side_zlow_bd`, passed in as `hNT`, `hNB` with the segment lower
  bounds `hl2`, `hl1`, and the far part `O(x₂)`), and the weighted right sides by `Cx.w_diff_bd` (`O(2^{−n})`):

    **`|Re M₁ − 2∫_{y₁}^{y₂} Θ − (y₂ − y₁)(π − Nπ)| ≤ 2(B_T + F) + 2(B_B + F) + 2(y₂ − y₁)·4/2^n + 2W_b`**   (`Cx.turing_moment_bound`),

  with `F = ½ (lg 49 + lg(c₂(zK 7) + 1)) |2x₂ − 17/10|`, `W_b = (|y₁ − y₂| + |y₂ − y₁|)·4/2^n`, and `N` the zero count
  of the box `[x₁, x₂] × [−y₁, y₁]`. With `B_T, B_B = O(log T)` (`Cx.side_zlow_bd`) and `x₂ ≈ log T`, the right side
  is `O(log T)` plus `O((y₂ − y₁) 2^{−n})`.
  `Cx.turing_moment_logT` takes the heights from `Cx.side_zlow_bd`: there is `K_z` such that for all `T₁, T₂ ≥ 5`
  there are heights `h_{T₁}, h_{T₂}` (on the lines of `Cx.zC_line`) for which every rectangle with `2y₁ = h_{T₁}`,
  `2y₂ = h_{T₂}` satisfies the bound with `B_B = ½ K_z lg(T₁ + 8)·6/5`, `B_T = ½ K_z lg(T₂ + 8)·6/5`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRgtWeightL
import TDLean.Constructive.CxSideZeta

namespace TDLean.Constructive

open Q

namespace Cx

/-- **Turing's bound in moment form with explicit error terms.** -/
theorem turing_moment_bound {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M)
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
      R.Le (R.abs (R.integral hh h1 h2)) BnT) :
    ∃ N : Int, Eqv (xiCount (rLow_bd hM hy0) c) (c2pi * ofR (R.ofQ (ofInt N))) ∧
      R.Le (R.abs ((wind1 (xiHolo hM) (mK c) hM (ctr (invSucc 3) r.y2) hc).re +
          -(R.integral (lftTheta_uc (rHalf_bd hM h4M hx2) q5_le_q3 hkG heG hZy M) hM.y1 hM.y2 +
            R.integral (lftTheta_uc (rHalf_bd hM h4M hx2) q5_le_q3 hkG heG hZy M) hM.y1 hM.y2) +
          -((R.ofQ r.y2 + -R.ofQ r.y1) * ((R.piHalf + R.piHalf) + -(R.ofQ (ofInt N) * R.pi)))))
        (((((BnT + BnF) + (BnT + BnF)) + ((BnB + BnF) + (BnB + BnF))) +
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
  have hZT := zside_bd hC hx2 hM h4M (Q.le_of_lt hx1) h17 h17M (fun t => (hlow t).2.1)
    (fun t => hlG _ (hp_in (rHalf r hx2) (Q.le_of_lt r.hy) (Q.le_refl _) t))
    (fun t => hFDj _ (hp_in (rHalf r hx2) (Q.le_of_lt r.hy) (Q.le_refl _) t))
    (fun t => hrC _ (hp_in (rHalf r hx2) (Q.le_of_lt r.hy) (Q.le_refl _) t)) hUT gUT hh12 hhH2 hyS2 hl2 hNT hb2 hbB2 hF
  have hZB := zside_bd hC hx2 hM h4M (Q.le_of_lt hx1) h17 h17M (fun t => (hlow t).1)
    (fun t => hlG _ (hp_in (rHalf r hx2) (Q.le_refl _) (Q.le_of_lt r.hy) t))
    (fun t => hFDj _ (hp_in (rHalf r hx2) (Q.le_refl _) (Q.le_of_lt r.hy) t))
    (fun t => hrC _ (hp_in (rHalf r hx2) (Q.le_refl _) (Q.le_of_lt r.hy) t)) hUB gUB hh11 hhH1 hyS1 hl1 hNB hb2 hbB2 hF
  exact R.add_le_add (R.add_le_add (R.add_le_add (R.add_le_add hZT hZT) (R.add_le_add hZB hZB)) (R.le_refl _))
    (R.add_le_add hW hW)

set_option linter.unusedVariables false in
/-- `turing_moment_logT` at chosen lines `iy₁, iy₂` with the `|ζ|` lower bounds `hl₁, hl₂` supplied and `K₁ = 3`, `K₀ = 24` explicit (W738; `8`, `28` in W737, `17`, `41` in W736, `44` in W735, `75`, `449` from W685). -/
theorem turing_moment_logT_at {T1 : Nat} (hT1 : 24 ≤ T1) {T2 : Nat} (hT2 : 24 ≤ T2)
    {iy1 : Nat} (hiy1 : iy1 ≤ zKc T1) {iy2 : Nat} (hiy2 : iy2 ≤ zKc T2)
    (hl1 : ∀ x, R.Le (R.ofQ (invSucc (zLB T1))) (norm (zseg (zHt T1 iy1) (T1 + 1) (zHt_ge (le24_5 hT1)) (zHt_abs (le24_5 hT1) hiy1) x)))
    (hl2 : ∀ x, R.Le (R.ofQ (invSucc (zLB T2))) (norm (zseg (zHt T2 iy2) (T2 + 1) (zHt_ge (le24_5 hT2)) (zHt_abs (le24_5 hT2) hiy2) x))) :
    ∀ {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) (hx : Q.Eqv (r.x1 + r.x2) (invSucc 1)) (hx1 : Q.Lt r.x1 (invSucc 3)) (hx2 : Q.Lt (invSucc 3) r.x2) (h4M : Q.Le (Q.abs (invSucc 3)) (mq M)) (hy0 : Q.Lt 0 r.y1) {c : Nat} (hlow : BdLowF r Xi c) (hlowl : BdLowF (rLow r hy0) Xi c) (hlowR : ∀ t, R.Le (R.ofQ (invSucc c)) (norm (Xi (vp r.x2 0 r.y1 t)))) {k : Nat} (h14 : Q.Le (invSucc 3) r.x2) (hk : Q.Le (invSucc k) (r.x2 + -invSucc 1)) (he : Q.Le (invSucc 1) (r.x2 + -invSucc 1)) (hZx : Q.Le (mq Z0) r.x2) (hσ : Q.Le (mq sig0) (r.x2 + r.x2)) {n : Nat} (hn : 2 ≤ n) (hσn : Q.Le (mq (2 + n)) (r.x2 + r.x2)) {Ba Bb Bc : Nat} (ha0 : Q.Le (Q.abs (invSucc 3)) (mq Ba)) (hb0 : Q.Le (Q.abs r.y2) (mq Bb)) (hc : R.Le (norm (ctr (invSucc 3) r.y2)) (R.ofQ (mq Bc))) {j S K : Nat} {rC rB : Rct} (hC : ∀ w, rC.In w → GD j S w) {m m' : Nat} (hsubB : ∀ z, rB.In z → ∀ w, DB z m w → rC.In w) (hsubR : ∀ z, (rHalf r hx2).In z → ∀ w, DB z m' w → rB.In w) (hxK : Q.Le r.x2 (mq K)) (hy2 : Q.Le (mq 2) r.y1) {kG eG : Nat} (hkG : Q.Le (invSucc kG) r.y1) (heG : Q.Le (invSucc eG) r.y1) (hZy : Q.Le (mq Z0) r.y1) {jw Sw kw ew Sw' : Nat} (hS1 : 1 ≤ Sw) (hSw : 1 ≤ Sw') (hw : ∀ s : Q, Q.Le (invSucc 3) s → Q.Le s r.x2 → FD (2 * jw + 1) Sw kw (hp r.y1 (invSucc 3) r.x2 (R.ofQ s))) (hw2 : ∀ s : Q, Q.Le (invSucc 3) s → Q.Le s r.x2 → LD ew Sw' (-cI * (hp r.y1 (invSucc 3) r.x2 (R.ofQ s) + -hf))) (hwZ : ∀ s : Q, Q.Le (invSucc 3) s → Q.Le s r.x2 → R.Le (R.ofQ (mq Z0)) (norm (hp r.y1 (invSucc 3) r.x2 (R.ofQ s)))) {ωB ωB' ωT ωT' ωR ωL ωIB ωIB' ωIT ωIT' : Nat → Nat} (hUB : R.UCOn (sideUs Xi r r.y1 c) M ωB) (hUB' : R.UCOn (sideUs Xi r r.y1 c) (M + 1) ωB') (hUT : R.UCOn (sideUs Xi r r.y2 c) M ωT) (hUT' : R.UCOn (sideUs Xi r r.y2 c) (M + 1) ωT') (hWR : R.UCOn (fun t => (t + -R.ofQ r.y2) * (wF Xi Xid (mK c) (vp r.x2 r.y1 r.y2 t)).re) M ωR) (hWL : R.UCOn (fun t => (t + -R.ofQ r.y2) * (wF Xi Xid (mK c) (vp r.x1 r.y1 r.y2 t)).re) M ωL) (hIB : UCI (fun t => wF Xi Xid (mK c) (hp r.y1 r.x1 r.x2 t)) M ωIB) (hIB' : UCI (fun t => wF Xi Xid (mK c) (hp r.y1 r.x1 r.x2 t)) (M + 1) ωIB') (hIT : UCI (fun t => wF Xi Xid (mK c) (hp r.y2 r.x1 r.x2 t)) M ωIT) (hIT' : UCI (fun t => wF Xi Xid (mK c) (hp r.y2 r.x1 r.x2 t)) (M + 1) ωIT') {γB γT γR γL γIB γIT : Nat → Nat} (gUB : R.UCOn (sideUs (GmT hC) (rHalf r hx2) r.y1 (gfLowC S K)) M γB) (gUT : R.UCOn (sideUs (GmT hC) (rHalf r hx2) r.y2 (gfLowC S K)) M γT) (gWR : R.UCOn (fun t => (t + -R.ofQ r.y2) * (wF (GmT hC) (GmTD hC) (mK (gfLowC S K)) (vp r.x2 r.y1 r.y2 t)).re) M γR) (gWL : R.UCOn (fun t => (t + -R.ofQ r.y2) * (wF (GmT hC) (GmTD hC) (mK (gfLowC S K)) (vp (invSucc 3) r.y1 r.y2 t)).re) M γL) (gIB : UCI (fun t => wF (GmT hC) (GmTD hC) (mK (gfLowC S K)) (hp r.y1 (invSucc 3) r.x2 t)) M γIB) (gIT : UCI (fun t => wF (GmT hC) (GmTD hC) (mK (gfLowC S K)) (hp r.y2 (invSucc 3) r.x2 t)) M γIT) {kj : Nat} (hFDj : ∀ w, (rHalf r hx2).In w → FD j S kj w) (h17 : Q.Lt (qr 17 19) r.x2) (h17M : Q.Le (Q.abs (qr 17 19)) (mq M)) {Bb2 : Nat} (hb2 : Q.Le s17 (qr 2 0 * r.x2)) (hbB2 : Q.Le (Q.abs (qr 2 0 * r.x2)) (mq Bb2)) {BnF : R} (hF : ∀ {hS : Q} {H : Nat} (hhH : Q.Le (Q.abs hS) (mq H)) {h : R → R} {M : Nat} {ωh : Nat → Nat} (hh : R.UCOn h M ωh) (h1 : Q.Le (Q.abs (qr 17 19)) (mq M)) (h2 : Q.Le (Q.abs r.x2) (mq M)), (∀ q, Q.Le (qr 17 19) q → Q.Le q r.x2 → R.Eqv (h (R.ofQ q)) (logAbsU (zfar hS (qr 2 0 * r.x2) H Bb2 hb2 hbB2 hhH) 7 (R.ofQ (qr 2 0) * R.ofQ q))) → R.Le (R.abs (R.integral hh h1 h2)) BnF) (hyS1 : Q.Eqv (r.y1 + r.y1) (zHt T1 iy1)) (hyS2 : Q.Eqv (r.y2 + r.y2) (zHt T2 iy2)),
    ∃ N : Int, Eqv (xiCount (rLow_bd hM hy0) c) (c2pi * ofR (R.ofQ (ofInt N))) ∧
      R.Le (R.abs ((wind1 (xiHolo hM) (mK c) hM (ctr (invSucc 3) r.y2) hc).re +
          -(R.integral (lftTheta_uc (rHalf_bd hM h4M hx2) q5_le_q3 hkG heG hZy M) hM.y1 hM.y2 +
            R.integral (lftTheta_uc (rHalf_bd hM h4M hx2) q5_le_q3 hkG heG hZy M) hM.y1 hM.y2) +
          -((R.ofQ r.y2 + -R.ofQ r.y1) * ((R.piHalf + R.piHalf) + -(R.ofQ (ofInt N) * R.pi)))))
        ((((((R.ofQ (invSucc 1) * R.ofQ (mq (3 * lg2N (T2 + 8) + 24) * Q.abs (s17 - invSucc 1))) + BnF) + ((R.ofQ (invSucc 1) * R.ofQ (mq (3 * lg2N (T2 + 8) + 24) * Q.abs (s17 - invSucc 1))) + BnF)) + (((R.ofQ (invSucc 1) * R.ofQ (mq (3 * lg2N (T1 + 8) + 24) * Q.abs (s17 - invSucc 1))) + BnF) + ((R.ofQ (invSucc 1) * R.ofQ (mq (3 * lg2N (T1 + 8) + 24) * Q.abs (s17 - invSucc 1))) + BnF))) +
          (R.ofQ r.y2 + -R.ofQ r.y1) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)) + R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)))) +
          (((R.abs (R.ofQ r.y2 + -R.ofQ r.y2) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) + R.abs (R.ofQ r.y1 + -R.ofQ r.y2) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)))) +
              (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) * R.ofQ (Q.abs (r.y2 - r.y1))) +
            ((R.abs (R.ofQ r.y2 + -R.ofQ r.y2) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) + R.abs (R.ofQ r.y1 + -R.ofQ r.y2) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)))) +
              (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) * R.ofQ (Q.abs (r.y2 - r.y1))))) := by
  intro r M hM hM1 hx hx1 hx2 h4M hy0 c hlow hlowl hlowR k h14 hk he hZx hσ n hn hσn Ba Bb Bc ha0 hb0 hc j S K rC rB hC m m' hsubB hsubR hxK hy2 kG eG hkG heG hZy jw Sw kw ew Sw' hS1 hSw hw hw2 hwZ ωB ωB' ωT ωT' ωR ωL ωIB ωIB' ωIT ωIT' hUB hUB' hUT hUT' hWR hWL hIB hIB' hIT hIT' γB γT γR γL γIB γIT gUB gUT gWR gWL gIB gIT kj hFDj h17 h17M Bb2 hb2 hbB2 BnF hF hyS1 hyS2
  exact turing_moment_bound hM hM1 hx hx1 hx2 h4M hy0 hlow hlowl hlowR h14 hk he hZx hσ hn hσn ha0 hb0 hc hC hsubB hsubR hxK hy2 hkG heG hZy hS1 hSw hw hw2 hwZ hUB hUB' hUT hUT' hWR hWL hIB hIB' hIT hIT' gUB gUT gWR gWL gIB gIT hFDj h17 h17M hb2 hbB2 hF (zHt_ge (le24_5 hT1)) (zHt_abs (le24_5 hT1) hiy1) hyS1 hl1 (side_zlow_at hT1 hiy1 hl1) (zHt_ge (le24_5 hT2)) (zHt_abs (le24_5 hT2) hiy2) hyS2 hl2 (side_zlow_at hT2 hiy2 hl2)

set_option linter.unusedVariables false in
/-- **Turing's bound in moment form at the unconditional heights**: for the heights `y₁, y₂` with `2yᵢ` on the lines of
  `Cx.zC_line`, the near parts are `½ K lg(Tᵢ + 8)·6/5`, so the right side is `O(log T₁ + log T₂ + x₂)` plus
  `O((y₂ − y₁) 2^{−n})`. -/
theorem turing_moment_logT : ∃ K1 K0 : Nat, ∀ (T1 : Nat) (hT1 : 24 ≤ T1) (T2 : Nat) (hT2 : 24 ≤ T2),
    ∃ iy1, ∃ hiy1 : iy1 ≤ zKc T1, ∃ iy2, ∃ hiy2 : iy2 ≤ zKc T2,
    ∀ {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) (hx : Q.Eqv (r.x1 + r.x2) (invSucc 1)) (hx1 : Q.Lt r.x1 (invSucc 3)) (hx2 : Q.Lt (invSucc 3) r.x2) (h4M : Q.Le (Q.abs (invSucc 3)) (mq M)) (hy0 : Q.Lt 0 r.y1) {c : Nat} (hlow : BdLowF r Xi c) (hlowl : BdLowF (rLow r hy0) Xi c) (hlowR : ∀ t, R.Le (R.ofQ (invSucc c)) (norm (Xi (vp r.x2 0 r.y1 t)))) {k : Nat} (h14 : Q.Le (invSucc 3) r.x2) (hk : Q.Le (invSucc k) (r.x2 + -invSucc 1)) (he : Q.Le (invSucc 1) (r.x2 + -invSucc 1)) (hZx : Q.Le (mq Z0) r.x2) (hσ : Q.Le (mq sig0) (r.x2 + r.x2)) {n : Nat} (hn : 2 ≤ n) (hσn : Q.Le (mq (2 + n)) (r.x2 + r.x2)) {Ba Bb Bc : Nat} (ha0 : Q.Le (Q.abs (invSucc 3)) (mq Ba)) (hb0 : Q.Le (Q.abs r.y2) (mq Bb)) (hc : R.Le (norm (ctr (invSucc 3) r.y2)) (R.ofQ (mq Bc))) {j S K : Nat} {rC rB : Rct} (hC : ∀ w, rC.In w → GD j S w) {m m' : Nat} (hsubB : ∀ z, rB.In z → ∀ w, DB z m w → rC.In w) (hsubR : ∀ z, (rHalf r hx2).In z → ∀ w, DB z m' w → rB.In w) (hxK : Q.Le r.x2 (mq K)) (hy2 : Q.Le (mq 2) r.y1) {kG eG : Nat} (hkG : Q.Le (invSucc kG) r.y1) (heG : Q.Le (invSucc eG) r.y1) (hZy : Q.Le (mq Z0) r.y1) {jw Sw kw ew Sw' : Nat} (hS1 : 1 ≤ Sw) (hSw : 1 ≤ Sw') (hw : ∀ s : Q, Q.Le (invSucc 3) s → Q.Le s r.x2 → FD (2 * jw + 1) Sw kw (hp r.y1 (invSucc 3) r.x2 (R.ofQ s))) (hw2 : ∀ s : Q, Q.Le (invSucc 3) s → Q.Le s r.x2 → LD ew Sw' (-cI * (hp r.y1 (invSucc 3) r.x2 (R.ofQ s) + -hf))) (hwZ : ∀ s : Q, Q.Le (invSucc 3) s → Q.Le s r.x2 → R.Le (R.ofQ (mq Z0)) (norm (hp r.y1 (invSucc 3) r.x2 (R.ofQ s)))) {ωB ωB' ωT ωT' ωR ωL ωIB ωIB' ωIT ωIT' : Nat → Nat} (hUB : R.UCOn (sideUs Xi r r.y1 c) M ωB) (hUB' : R.UCOn (sideUs Xi r r.y1 c) (M + 1) ωB') (hUT : R.UCOn (sideUs Xi r r.y2 c) M ωT) (hUT' : R.UCOn (sideUs Xi r r.y2 c) (M + 1) ωT') (hWR : R.UCOn (fun t => (t + -R.ofQ r.y2) * (wF Xi Xid (mK c) (vp r.x2 r.y1 r.y2 t)).re) M ωR) (hWL : R.UCOn (fun t => (t + -R.ofQ r.y2) * (wF Xi Xid (mK c) (vp r.x1 r.y1 r.y2 t)).re) M ωL) (hIB : UCI (fun t => wF Xi Xid (mK c) (hp r.y1 r.x1 r.x2 t)) M ωIB) (hIB' : UCI (fun t => wF Xi Xid (mK c) (hp r.y1 r.x1 r.x2 t)) (M + 1) ωIB') (hIT : UCI (fun t => wF Xi Xid (mK c) (hp r.y2 r.x1 r.x2 t)) M ωIT) (hIT' : UCI (fun t => wF Xi Xid (mK c) (hp r.y2 r.x1 r.x2 t)) (M + 1) ωIT') {γB γT γR γL γIB γIT : Nat → Nat} (gUB : R.UCOn (sideUs (GmT hC) (rHalf r hx2) r.y1 (gfLowC S K)) M γB) (gUT : R.UCOn (sideUs (GmT hC) (rHalf r hx2) r.y2 (gfLowC S K)) M γT) (gWR : R.UCOn (fun t => (t + -R.ofQ r.y2) * (wF (GmT hC) (GmTD hC) (mK (gfLowC S K)) (vp r.x2 r.y1 r.y2 t)).re) M γR) (gWL : R.UCOn (fun t => (t + -R.ofQ r.y2) * (wF (GmT hC) (GmTD hC) (mK (gfLowC S K)) (vp (invSucc 3) r.y1 r.y2 t)).re) M γL) (gIB : UCI (fun t => wF (GmT hC) (GmTD hC) (mK (gfLowC S K)) (hp r.y1 (invSucc 3) r.x2 t)) M γIB) (gIT : UCI (fun t => wF (GmT hC) (GmTD hC) (mK (gfLowC S K)) (hp r.y2 (invSucc 3) r.x2 t)) M γIT) {kj : Nat} (hFDj : ∀ w, (rHalf r hx2).In w → FD j S kj w) (h17 : Q.Lt (qr 17 19) r.x2) (h17M : Q.Le (Q.abs (qr 17 19)) (mq M)) {Bb2 : Nat} (hb2 : Q.Le s17 (qr 2 0 * r.x2)) (hbB2 : Q.Le (Q.abs (qr 2 0 * r.x2)) (mq Bb2)) {BnF : R} (hF : ∀ {hS : Q} {H : Nat} (hhH : Q.Le (Q.abs hS) (mq H)) {h : R → R} {M : Nat} {ωh : Nat → Nat} (hh : R.UCOn h M ωh) (h1 : Q.Le (Q.abs (qr 17 19)) (mq M)) (h2 : Q.Le (Q.abs r.x2) (mq M)), (∀ q, Q.Le (qr 17 19) q → Q.Le q r.x2 → R.Eqv (h (R.ofQ q)) (logAbsU (zfar hS (qr 2 0 * r.x2) H Bb2 hb2 hbB2 hhH) 7 (R.ofQ (qr 2 0) * R.ofQ q))) → R.Le (R.abs (R.integral hh h1 h2)) BnF) (hyS1 : Q.Eqv (r.y1 + r.y1) (zHt T1 iy1)) (hyS2 : Q.Eqv (r.y2 + r.y2) (zHt T2 iy2)),
    ∃ N : Int, Eqv (xiCount (rLow_bd hM hy0) c) (c2pi * ofR (R.ofQ (ofInt N))) ∧
      R.Le (R.abs ((wind1 (xiHolo hM) (mK c) hM (ctr (invSucc 3) r.y2) hc).re +
          -(R.integral (lftTheta_uc (rHalf_bd hM h4M hx2) q5_le_q3 hkG heG hZy M) hM.y1 hM.y2 +
            R.integral (lftTheta_uc (rHalf_bd hM h4M hx2) q5_le_q3 hkG heG hZy M) hM.y1 hM.y2) +
          -((R.ofQ r.y2 + -R.ofQ r.y1) * ((R.piHalf + R.piHalf) + -(R.ofQ (ofInt N) * R.pi)))))
        ((((((R.ofQ (invSucc 1) * R.ofQ (mq (K1 * lg2N (T2 + 8) + K0) * Q.abs (s17 - invSucc 1))) + BnF) + ((R.ofQ (invSucc 1) * R.ofQ (mq (K1 * lg2N (T2 + 8) + K0) * Q.abs (s17 - invSucc 1))) + BnF)) + (((R.ofQ (invSucc 1) * R.ofQ (mq (K1 * lg2N (T1 + 8) + K0) * Q.abs (s17 - invSucc 1))) + BnF) + ((R.ofQ (invSucc 1) * R.ofQ (mq (K1 * lg2N (T1 + 8) + K0) * Q.abs (s17 - invSucc 1))) + BnF))) +
          (R.ofQ r.y2 + -R.ofQ r.y1) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)) + R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)))) +
          (((R.abs (R.ofQ r.y2 + -R.ofQ r.y2) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) + R.abs (R.ofQ r.y1 + -R.ofQ r.y2) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)))) +
              (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) * R.ofQ (Q.abs (r.y2 - r.y1))) +
            ((R.abs (R.ofQ r.y2 + -R.ofQ r.y2) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) + R.abs (R.ofQ r.y1 + -R.ofQ r.y2) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)))) +
              (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) * R.ofQ (Q.abs (r.y2 - r.y1))))) :=
  ⟨3, 24, fun T1 hT1 T2 hT2 => by
    obtain ⟨iy1, hiy1, hl1, -⟩ := zeta_logint T1 (le24_5 hT1)
    obtain ⟨iy2, hiy2, hl2, -⟩ := zeta_logint T2 (le24_5 hT2)
    exact ⟨iy1, hiy1, iy2, hiy2, turing_moment_logT_at hT1 hT2 hiy1 hiy2 hl1 hl2⟩⟩

end Cx

end TDLean.Constructive
