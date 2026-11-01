/-
  TDLean.Constructive.CxTuringCert -- **Turing's completeness criterion** (W647, Turing's bound TB5, part 34).

  From the lower half of `Cx.turing_partial`, `2π Σᵢ (y₂ − γᵢ) − 2∫Θ − h(π − Nπ) ≤ E` with `h = y₂ − y₁` and `N` the
  (integer) zero count of the box `[x₁, x₂] × [−y₁, y₁]` below: `N hπ ≤ E + 2∫Θ + hπ − 2π Σᵢ (y₂ − γᵢ)`. So if the zeros
  found in Turing's rectangle make the right side **less than `(N_f + 1) hπ`**, then **`N ≤ N_f`** (`Cx.turing_certify`):
  an integer below `N_f + 1`. With `N_f` zeros listed in the box below (`Cx.wind_ge`: `N ≥ N_f`) the count is exactly
  `N_f` (`Cx.count_exact`), i.e. the list is complete. Everything on the right side is computable from the found zeros:
  `∫Θ = ∫(θ(2t) + π/2)` (`Cx.theta_int_bridge`) and `E` is explicit.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxTuringPartial

namespace TDLean.Constructive

open Q

namespace Cx

theorem pi_nonneg' : R.Le (R.ofQ 0) R.pi := R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) R.two_le_pi

/-- **The integer step**: `L − 2I − h(P − Nπ) ≤ E` and `E + 2I + hP − L < (N_f + 1) hπ` give `N ≤ N_f`. -/
theorem turing_cert_alg {L I h E P : R} {N Nf : Int}
    (hlo : R.Le (L + -(I + I) + -(h * (P + -(R.ofQ (ofInt N) * R.pi)))) E) (hh : R.Le (R.ofQ 0) h)
    (hcrit : R.Lt (E + (I + I) + h * P + -L) (R.ofQ (ofInt (Nf + 1)) * (h * R.pi))) : N ≤ Nf := by
  rcases Int.lt_or_le Nf N with h1 | h1
  · exfalso
    have hhp : R.Le (R.ofQ 0) (h * R.pi) := R.mul_nonneg hh pi_nonneg'
    have a1 : R.Le (R.ofQ (ofInt (Nf + 1)) * (h * R.pi)) (R.ofQ (ofInt N) * (h * R.pi)) :=
      R.mul_le_mul_nonneg (R.ofQ_le (ofInt_le (by omega))) hhp
    have a2 : R.Le (R.ofQ (ofInt N) * (h * R.pi)) (E + (I + I) + h * P + -L) := by
      refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.add_le_add (R.add_le_add hlo (R.le_refl (E + (I + I) + h * P + -L))) (R.le_refl (-E)))
        (R.le_of_eqv ?_))
      · exact RE.eqv [L, I, h, E, P, R.pi]
          (e1 := .mul (.const (ofInt N)) (.mul (.var 2) (.var 5)))
          (e2 := .add (.add (.add (.add (.var 0) (.neg (.add (.var 1) (.var 1))))
              (.neg (.mul (.var 2) (.add (.var 4) (.neg (.mul (.const (ofInt N)) (.var 5)))))))
            (.add (.add (.add (.var 3) (.add (.var 1) (.var 1))) (.mul (.var 2) (.var 4))) (.neg (.var 0)))) (.neg (.var 3)))
          fun v => by qringc
      · exact RE.eqv [L, I, h, E, P]
          (e1 := .add (.add (.var 3) (.add (.add (.add (.var 3) (.add (.var 1) (.var 1))) (.mul (.var 2) (.var 4))) (.neg (.var 0))))
            (.neg (.var 3)))
          (e2 := .add (.add (.add (.var 3) (.add (.var 1) (.var 1))) (.mul (.var 2) (.var 4))) (.neg (.var 0)))
          fun v => by qringc
    exact R.not_lt_of_le (R.le_trans a1 a2) hcrit
  · exact h1

/-- **A count bounded both ways is exact**: `W = 2πi m` with `n ≤ m` (`Cx.wind_ge`) and `W = 2πi N` with `N ≤ N_f = n`
  (`Cx.turing_certify`) give `W = 2πi n`. -/
theorem count_exact {W : Cx} {m : Nat} {N Nf : Int} {n : Nat} (hm : Eqv W (c2pi * ofR (R.ofQ (mq m))))
    (hN : Eqv W (c2pi * ofR (R.ofQ (ofInt N)))) (hnm : n ≤ m) (hNf : N ≤ Nf) (hn : Nf = (n : Int)) :
    Eqv W (c2pi * ofR (R.ofQ (mq n))) := by
  have h1 : R.Le (norm (c2pi * ofR (R.ofQ (ofInt N)) + -(c2pi * ofR (R.ofQ (ofInt ((m : Nat) : Int)))))) (R.ofQ 1) :=
    R.le_trans (R.le_of_eqv (norm_zero_eqv (eqv_trans (add_respects (eqv_trans (eqv_symm hN) hm) (eqv_refl _))
      (sub_self_zero _)))) (R.ofQ_le (by unfold Q.Le; decide))
  have := int_close h1
  have hmn : m = n := by omega
  subst hmn; exact hm

set_option linter.unusedVariables false in
/-- **Turing's completeness criterion**: if the zeros found in the box above make
  `E + 2∫Θ + hπ − 2π Σᵢ (y₂ − γᵢ) < (N_f + 1) hπ`, the count `N` of the box below is at most `N_f`.: for `k` listed zeros out of `n = k + m` in the box,
  `2π Σᵢ (y₂ − γᵢ) − 2∫Θ − (y₂ − y₁)(π − Nπ) ≤ E` and `−E ≤ 2π Σᵢ (y₂ − γᵢ) + 2πm(y₂ − y₁) − 2∫Θ − (y₂ − y₁)(π − Nπ)`. -/
theorem turing_certify {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M)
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
  obtain ⟨N, m, hN, _, lo, _⟩ := turing_partial hM hM1 hx hx1 hx2 h4M hy0 hlow hlowl hlowR h14 hk he hZx hσ hn hσn ha0 hb0 hc hC hsubB hsubR hxK hy2 hkG heG hZy hS1 hSw hw hw2 hwZ hUB hUB' hUT hUT' hWR hWL hIB hIB' hIT hIT' gUB gUT gWR gWL gIB gIT hFDj h17 h17M hb2 hbB2 hF hh11 hhH1 hyS1 hl1 hNB hh12 hhH2 hyS2 hl2 hNT hxq hyq hin (A := A) nz hMB zs h0s hap hnz
  exact ⟨N, hN, turing_cert_alg lo (R.sub_nonneg (R.ofQ_le (Q.le_of_lt r.hy))) hcrit⟩

end Cx

end TDLean.Constructive
