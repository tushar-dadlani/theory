/-
  TDLean.Constructive.CxTuringPartial -- **Turing's bound with a partial list of zeros** (W646, Turing's bound TB5, part 33).

  `Cx.turing_moment_bound` (`|Re M₁ − 2∫Θ − (y₂ − y₁)(π − Nπ)| ≤ E`) with the one-sided moment inequality
  `Cx.mom_partial_top` (`2π Σᵢ (y₂ − γᵢ) ≤ Re M₁ ≤ 2π Σᵢ (y₂ − γᵢ) + 2πm(y₂ − y₁)` for `k` listed zeros out of `n = k + m`):
  **`2π Σᵢ (y₂ − γᵢ) − 2∫Θ − (y₂ − y₁)(π − Nπ) ≤ E`** and
  **`−E ≤ 2π Σᵢ (y₂ − γᵢ) + 2πm(y₂ − y₁) − 2∫Θ − (y₂ − y₁)(π − Nπ)`** (`Cx.turing_partial`), for any list of found zeros —
  no completeness assumption. `Θ(t) = θ(2t) + π/2` (`Cx.theta_bridge`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxMomPartial
import TDLean.Constructive.CxTuringList

namespace TDLean.Constructive

open Q

namespace Cx

theorem tp_lo {X L A B E : R} (hL : R.Le L X) (h : R.Le (R.abs (X + -A + -B)) E) : R.Le (L + -A + -B) E :=
  R.le_trans (R.add_le_add (R.add_le_add hL (R.le_refl _)) (R.le_refl _)) (R.le_trans (R.le_abs_self' _) h)

theorem tp_hi {X U A B E : R} (hU : R.Le X U) (h : R.Le (R.abs (X + -A + -B)) E) : R.Le (-E) (U + -A + -B) := by
  refine R.le_trans (R.neg_le_neg h) (R.le_trans ?_ (R.add_le_add (R.add_le_add hU (R.le_refl _)) (R.le_refl _)))
  refine R.le_trans (R.neg_le_neg (R.neg_le_abs _)) (R.le_of_eqv ?_)
  exact RE.eqv [X + -A + -B] (e1 := .neg (.neg (.var 0))) (e2 := .var 0) fun v => by qringc

set_option linter.unusedVariables false in
/-- **Turing's bound with a partial list of zeros**: for `k` listed zeros out of `n = k + m` in the box,
  `2π Σᵢ (y₂ − γᵢ) − 2∫Θ − (y₂ − y₁)(π − Nπ) ≤ E` and `−E ≤ 2π Σᵢ (y₂ − γᵢ) + 2πm(y₂ − y₁) − 2∫Θ − (y₂ − y₁)(π − Nπ)`. -/
theorem turing_partial {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M)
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
    {nt : Nat} (hnz : Eqv (windI (xiHolo hM) (2 * (2 * c + 1) + 1 + 1) hM) (c2pi * ofR (R.ofQ (mq nt)))) :
∃ N : Int, ∃ m : Nat, Eqv (xiCount (rLow_bd hM hy0) c) (c2pi * ofR (R.ofQ (ofInt N))) ∧ nt = nz + m ∧
      R.Le ((R.ofQ 2 * R.pi * sumH (R.ofQ r.y2) zs nz) +
          -(R.integral (lftTheta_uc (rHalf_bd hM h4M hx2) q5_le_q3 hkG heG hZy M) hM.y1 hM.y2 +
            R.integral (lftTheta_uc (rHalf_bd hM h4M hx2) q5_le_q3 hkG heG hZy M) hM.y1 hM.y2) +
          -((R.ofQ r.y2 + -R.ofQ r.y1) * ((R.piHalf + R.piHalf) + -(R.ofQ (ofInt N) * R.pi))))
        (((((BnT + R.ofQ (invSucc 1) * R.ofQ (mq (lg2N (7 * 7) + lg2N (c2i (zK 7) + 1)) * Q.abs (qr 2 0 * r.x2 - s17))) + (BnT + R.ofQ (invSucc 1) * R.ofQ (mq (lg2N (7 * 7) + lg2N (c2i (zK 7) + 1)) * Q.abs (qr 2 0 * r.x2 - s17)))) + ((BnB + R.ofQ (invSucc 1) * R.ofQ (mq (lg2N (7 * 7) + lg2N (c2i (zK 7) + 1)) * Q.abs (qr 2 0 * r.x2 - s17))) + (BnB + R.ofQ (invSucc 1) * R.ofQ (mq (lg2N (7 * 7) + lg2N (c2i (zK 7) + 1)) * Q.abs (qr 2 0 * r.x2 - s17))))) +
          (R.ofQ r.y2 + -R.ofQ r.y1) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)) + R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)))) +
          (((R.abs (R.ofQ r.y2 + -R.ofQ r.y2) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) + R.abs (R.ofQ r.y1 + -R.ofQ r.y2) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)))) +
              (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) * R.ofQ (Q.abs (r.y2 - r.y1))) +
            ((R.abs (R.ofQ r.y2 + -R.ofQ r.y2) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) + R.abs (R.ofQ r.y1 + -R.ofQ r.y2) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)))) +
              (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) * R.ofQ (Q.abs (r.y2 - r.y1))))) ∧
      R.Le (-(((((BnT + R.ofQ (invSucc 1) * R.ofQ (mq (lg2N (7 * 7) + lg2N (c2i (zK 7) + 1)) * Q.abs (qr 2 0 * r.x2 - s17))) + (BnT + R.ofQ (invSucc 1) * R.ofQ (mq (lg2N (7 * 7) + lg2N (c2i (zK 7) + 1)) * Q.abs (qr 2 0 * r.x2 - s17)))) + ((BnB + R.ofQ (invSucc 1) * R.ofQ (mq (lg2N (7 * 7) + lg2N (c2i (zK 7) + 1)) * Q.abs (qr 2 0 * r.x2 - s17))) + (BnB + R.ofQ (invSucc 1) * R.ofQ (mq (lg2N (7 * 7) + lg2N (c2i (zK 7) + 1)) * Q.abs (qr 2 0 * r.x2 - s17))))) +
          (R.ofQ r.y2 + -R.ofQ r.y1) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)) + R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)))) +
          (((R.abs (R.ofQ r.y2 + -R.ofQ r.y2) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) + R.abs (R.ofQ r.y1 + -R.ofQ r.y2) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)))) +
              (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) * R.ofQ (Q.abs (r.y2 - r.y1))) +
            ((R.abs (R.ofQ r.y2 + -R.ofQ r.y2) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) + R.abs (R.ofQ r.y1 + -R.ofQ r.y2) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)))) +
              (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) * R.ofQ (Q.abs (r.y2 - r.y1))))))
        (((R.ofQ 2 * R.pi * sumH (R.ofQ r.y2) zs nz) + R.ofQ (mq m) * ((R.ofQ 2 * R.pi) * (R.ofQ r.y2 + -R.ofQ r.y1))) +
          -(R.integral (lftTheta_uc (rHalf_bd hM h4M hx2) q5_le_q3 hkG heG hZy M) hM.y1 hM.y2 +
            R.integral (lftTheta_uc (rHalf_bd hM h4M hx2) q5_le_q3 hkG heG hZy M) hM.y1 hM.y2) +
          -((R.ofQ r.y2 + -R.ofQ r.y1) * ((R.piHalf + R.piHalf) + -(R.ofQ (ofInt N) * R.pi)))) := by
  obtain ⟨N, hN, hB⟩ := turing_moment_bound hM hM1 hx hx1 hx2 h4M hy0 hlow hlowl hlowR h14 hk he hZx hσ hn hσn ha0 hb0 hc hC hsubB hsubR hxK hy2 hkG heG hZy hS1 hSw hw hw2 hwZ hUB hUB' hUT hUT' hWR hWL hIB hIB' hIT hIT' gUB gUT gWR gWL gIB gIT hFDj h17 h17M hb2 hbB2 hh11 hhH1 hyS1 hl1 hNB hh12 hhH2 hyS2 hl2 hNT
  obtain ⟨m, hm, lo, hi⟩ := mom_partial_top hM hM1 hxq hyq hin (A := A) (invSucc 3) hc nz (xiHolo hM) (xiHolo hMB) zs h0s hap
    hlow hnz
  exact ⟨N, m, hN, hm, tp_lo lo hB, tp_hi hi hB⟩

end Cx

end TDLean.Constructive
