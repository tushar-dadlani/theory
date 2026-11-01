/-
  TDLean.Constructive.CxTuringList -- **Turing's bound for listed zeros: `∫ N(t) dt` against `∫ θ`** (W640, Turing's bound
  TB5, part 27).

  When the zeros of `ξ` in Turing's rectangle are listed (`n` apart zeros `zᵢ = βᵢ + iγᵢ`, and the winding number of `ξ`
  around the rectangle is `2πi n`, so the list is complete), `Cx.wind1_exact` gives `M₁ = 2πi Σ (zᵢ − c₀)`, whose real part
  with `c₀ = ¼ + iy₂` is **`Re M₁ = 2π Σᵢ (y₂ − γᵢ)`** (`Cx.moment_list_re`) — and `Σᵢ (y₂ − γᵢ) = ∫_{y₁}^{y₂} #{i : γᵢ ≤ t} dt`
  is the integrated zero count. With `Cx.turing_moment_bound` (`Cx.turing_list`):

    **`|2π Σᵢ (y₂ − γᵢ) − 2∫_{y₁}^{y₂} Θ − (y₂ − y₁)(π − Nπ)| ≤ 2(B_T + F) + 2(B_B + F) + 2(y₂ − y₁)·4/2^n + 2W_b`**,

  Turing's bound on `∫ S` in Littlewood's integrated form, for any rectangle whose zeros are listed (classically: always).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxTuringBound
import TDLean.Constructive.CxMomentExact

namespace TDLean.Constructive

open Q

namespace Cx

/-- `Σ_{i<n} (y − Im zᵢ)`. -/
def sumH {r : Rct} {M : Nat} (y : R) : (Nat → ZPt r M) → Nat → R
  | _, 0 => R.ofQ 0
  | zs, n + 1 => (y + -(zs 0).z.im) + sumH y (fun i => zs (i + 1)) n

theorem sumZ_im {r : Rct} {M : Nat} (c0 : Cx) : ∀ (zs : Nat → ZPt r M) (n : Nat),
    R.Eqv (sumZ c0 zs n).im (-sumH c0.im zs n)
  | _, 0 => RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun _ => by
      simp only [RE.ev]; unfold Q.Eqv; simp [show (0 : Q).num = 0 from rfl]
  | zs, n + 1 => by
    show R.Eqv (((zs 0).z.im + -c0.im) + (sumZ c0 (fun i => zs (i + 1)) n).im)
      (-((c0.im + -(zs 0).z.im) + sumH c0.im (fun i => zs (i + 1)) n))
    refine R.eqv_trans (R.add_respects (R.eqv_refl _) (sumZ_im c0 (fun i => zs (i + 1)) n)) ?_
    exact RE.eqv [(zs 0).z.im, c0.im, sumH c0.im (fun i => zs (i + 1)) n]
      (e1 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.var 2)))
      (e2 := .neg (.add (.add (.var 1) (.neg (.var 0))) (.var 2))) fun v => by qringc

theorem c2pi_mul_re (W : Cx) : R.Eqv (c2pi * W).re (-(R.ofQ 2 * R.pi * W.im)) :=
  RE.eqv [W.re, W.im, R.pi] (e1 := .add (.mul (.const 0) (.var 0)) (.neg (.mul (.mul (.const 2) (.var 2)) (.var 1))))
    (e2 := .neg (.mul (.mul (.const 2) (.var 2)) (.var 1))) fun v => by qringc

/-- **`Re M₁ = 2π Σ (y₂ − γᵢ)`** for a complete list of zeros. -/
theorem moment_list_re {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {x0 y0 : Q} {K A MB : Nat}
    (hin : ∀ z, r.In z → R.Le (norm (z + -ctr x0 y0)) (R.ofQ (mq (K + 1) * invSucc 3))) (a b : Q) {Bc : Nat}
    (hc : R.Le (norm (ctr a b)) (R.ofQ (mq Bc))) (n : Nat) (hMB : (bigSq x0 y0 (4 * pw32 n K - 1)).Bd MB)
    (zs : Nat → ZPt r M) (h0s : ∀ i, i < n → Eqv (Xi (zs i).z) (ofR (R.ofQ 0)))
    (hap : ∀ i j, i < n → j < n → i ≠ j → R.Le (R.ofQ (invSucc A)) (norm ((zs i).z + -(zs j).z)))
    {c : Nat} (hlow : BdLowF r Xi c) (hn : Eqv (windI (xiHolo hM) (2 * (2 * c + 1) + 1 + 1) hM) (c2pi * ofR (R.ofQ (mq n)))) :
    R.Eqv (wind1 (xiHolo hM) (mK c) hM (ctr a b) hc).re (R.ofQ 2 * R.pi * sumH (R.ofQ b) zs n) := by
  have e := (wind1_exact hM hM1 hin (ctr a b) hc n (xiHolo hM) (xiHolo hMB) zs h0s hap hlow hn).1
  refine R.eqv_trans e (R.eqv_trans (c2pi_mul_re _) ?_)
  refine R.eqv_trans (R.neg_respects (R.mul_respects (R.eqv_refl _) (sumZ_im _ zs n))) ?_
  exact RE.eqv [R.pi, sumH (R.ofQ b) zs n] (e1 := .neg (.mul (.mul (.const 2) (.var 0)) (.neg (.var 1))))
    (e2 := .mul (.mul (.const 2) (.var 0)) (.var 1)) fun v => by qringc

/-- **Turing's bound for listed zeros**: `|2π Σ (y₂ − γᵢ) − 2∫Θ − (y₂ − y₁)(π − Nπ)| ≤ E`. -/
theorem turing_list {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M)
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
    {x0 y0 : Q} {Kq A MB : Nat} (hin : ∀ z, r.In z → R.Le (norm (z + -ctr x0 y0)) (R.ofQ (mq (Kq + 1) * invSucc 3)))
    (nz : Nat) (hMB : (bigSq x0 y0 (4 * pw32 nz Kq - 1)).Bd MB) (zs : Nat → ZPt r M)
    (h0s : ∀ i, i < nz → Eqv (Xi (zs i).z) (ofR (R.ofQ 0)))
    (hap : ∀ i j, i < nz → j < nz → i ≠ j → R.Le (R.ofQ (invSucc A)) (norm ((zs i).z + -(zs j).z)))
    (hnz : Eqv (windI (xiHolo hM) (2 * (2 * c + 1) + 1 + 1) hM) (c2pi * ofR (R.ofQ (mq nz)))) :
∃ N : Int, Eqv (xiCount (rLow_bd hM hy0) c) (c2pi * ofR (R.ofQ (ofInt N))) ∧
      R.Le (R.abs ((R.ofQ 2 * R.pi * sumH (R.ofQ r.y2) zs nz) +
          -(R.integral (lftTheta_uc (rHalf_bd hM h4M hx2) q5_le_q3 hkG heG hZy M) hM.y1 hM.y2 +
            R.integral (lftTheta_uc (rHalf_bd hM h4M hx2) q5_le_q3 hkG heG hZy M) hM.y1 hM.y2) +
          -((R.ofQ r.y2 + -R.ofQ r.y1) * ((R.piHalf + R.piHalf) + -(R.ofQ (ofInt N) * R.pi)))))
        (((((BnT + BnF) + (BnT + BnF)) + ((BnB + BnF) + (BnB + BnF))) +
          (R.ofQ r.y2 + -R.ofQ r.y1) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)) + R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)))) +
          (((R.abs (R.ofQ r.y2 + -R.ofQ r.y2) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) + R.abs (R.ofQ r.y1 + -R.ofQ r.y2) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)))) +
              (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) * R.ofQ (Q.abs (r.y2 - r.y1))) +
            ((R.abs (R.ofQ r.y2 + -R.ofQ r.y2) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) + R.abs (R.ofQ r.y1 + -R.ofQ r.y2) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)))) +
              (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) * R.ofQ (Q.abs (r.y2 - r.y1))))) := by
  obtain ⟨N, hN, hB⟩ := turing_moment_bound hM hM1 hx hx1 hx2 h4M hy0 hlow hlowl hlowR h14 hk he hZx hσ hn hσn ha0 hb0 hc hC hsubB hsubR hxK hy2 hkG heG hZy hS1 hSw hw hw2 hwZ hUB hUB' hUT hUT' hWR hWL hIB hIB' hIT hIT' gUB gUT gWR gWL gIB gIT hFDj h17 h17M hb2 hbB2 hF hh11 hhH1 hyS1 hl1 hNB hh12 hhH2 hyS2 hl2 hNT
  refine ⟨N, hN, R.le_of_eqv_of_le (R.abs_respects (R.add_respects (R.add_respects
    (R.eqv_symm (moment_list_re hM hM1 hin (invSucc 3) r.y2 hc nz hMB zs h0s hap hlow hnz)) (R.eqv_refl _))
    (R.eqv_refl _))) hB⟩

end Cx

end TDLean.Constructive
