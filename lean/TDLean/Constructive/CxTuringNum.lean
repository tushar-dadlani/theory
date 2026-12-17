/-
  TDLean.Constructive.CxTuringNum -- **Turing's criterion with the near sides as hypotheses** (W690, numeric Turing
  sides, part 2).

  The chain `turing_certify_logT_at → _dom_at → _gam_at → _dec_at` with the two near-side bounds left open:
  `Cx.turing_certify_dec_num` takes, for each horizontal side, any height `σ` (`2y = σ`), a lower bound `1/(c + 1)` of
  `|ζ|` along the segment `[½, 17/10] + iσ` and a bound `Bn` of `|∫ log |ζ||` over it, and has `Bn_T`, `Bn_B` in the error
  term where `Cx.turing_certify_dec_at` has `½ (75 lg(Tᵢ + 8) + 449)·6/5`. The bounds can come from the enclosures of
  `Cx.R.integral_enc` on finitely many certified values of `ζ` (the sides measure `≈ ±1` at heights near 100); the far
  parts keep the decaying bound `179/10 + (x₂ − 8)/8000` of `Cx.side_zfar_dec`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxTuringDec
import TDLean.Constructive.CxQuadEnc
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

namespace Cx

theorem abs_le_bothN {x : R} {c : Q} (h1 : R.Le (R.ofQ (-c)) x) (h2 : R.Le x (R.ofQ c)) : R.Le (R.abs x) (R.ofQ c) :=
  R.abs_le_of_both h2 (R.le_trans (R.neg_le_neg h1) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (-c))) (e2 := .const c)
    fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [neg_num, neg_den]; iring)))

/-- **A near side from a piecewise enclosure**: if `t ↦ log |ζ(2t + iσ)|` has the piece data `L` on `[¼, 17/20]` with
  `−Bn ≤ Σ loⱼ Δⱼ` and `Σ hiⱼ Δⱼ ≤ Bn`, the hypothesis `hN` of `Cx.turing_certify_dec_num` holds with `Bn`. -/
theorem side_num_bd {σ : Q} {H c : Nat} (hh1 : Q.Le 1 σ) (hhH : Q.Le (Q.abs σ) (mq H))
    (hl : ∀ x, R.Le (R.ofQ (invSucc c)) (norm (zseg σ H hh1 hhH x)))
    (L : List (Q × Q × Q)) (x : Q × Q × Q)
    (hP : PcOK (fun t => logAbsU (zseg σ H hh1 hhH) c (R.ofQ (qr 2 0) * t)) 1 (invSucc 3) (x :: L))
    (hend : pcEnd (invSucc 3) (x :: L) = qr 17 19) {Bn : Q}
    (hlo : Q.Le (-Bn) (pcLo (invSucc 3) (x :: L))) (hhi : Q.Le (pcHi (invSucc 3) (x :: L)) Bn) :
    ∀ {h : R → R} {M : Nat} {ωh : Nat → Nat} (hh : R.UCOn h M ωh) (h1 : Q.Le (Q.abs (invSucc 3)) (mq M))
      (h2 : Q.Le (Q.abs (qr 17 19)) (mq M)),
      (∀ q, Q.Le (invSucc 3) q → Q.Le q (qr 17 19) →
        R.Eqv (h (R.ofQ q)) (logAbsU (zseg σ H hh1 hhH) c (R.ofQ (qr 2 0) * R.ofQ q))) →
      R.Le (R.abs (R.integral hh h1 h2)) (R.ofQ Bn) := by
  intro h M ωh hh h1 h2 hagree
  have hU := logAbsU_ucOn hl (fun x => zseg_upper hh1 hhH x) (zseg_uc hh1 hhH) (2 * 1)
  have hg := R.ucOn_double hU
  have hfe : ∀ x y, R.Eqv x y → R.Eqv (logAbsU (zseg σ H hh1 hhH) c (R.ofQ (qr 2 0) * x))
      (logAbsU (zseg σ H hh1 hhH) c (R.ofQ (qr 2 0) * y)) := fun x y e =>
    R.mul_respects (R.eqv_refl _) (R.logC_respects _ (normSq_respects (zetaC_resp (zsp_cdom hh1 hhH _) (zsp_cdom hh1 hhH _)
      ⟨R.clampQ_respects _ _ (R.mul_respects (R.eqv_refl _) e), R.eqv_refl _⟩)))
  have q1 : Q.Le (Q.abs (invSucc 3)) (mq 1) := by unfold Q.Le Q.abs invSucc mq ofInt; decide
  obtain ⟨b1, b2⟩ := R.integral_enc hg hfe L x (invSucc 3) hP q1
  have sp := R.integral_spec hg q1 (pcEnd_abs (x :: L) (invSucc 3) hP q1)
  generalize R.integral hg q1 (pcEnd_abs (x :: L) (invSucc 3) hP q1) = I at b1 b2 sp
  rw [hend] at sp
  have hc : R.Eqv (R.integral hh h1 h2) I :=
    R.integral_unique (R.integral_spec hh h1 h2)
      (R.IsIntegralOn_congr_on (f := fun t => logAbsU (zseg σ H hh1 hhH) c (R.ofQ (qr 2 0) * t)) (g := h)
        (by unfold Q.Le qr mq ofInt invSucc; decide)
        (fun q hq1 hq2 => R.eqv_symm (hagree q hq1 hq2)) sp)
  exact R.le_of_eqv_of_le (R.abs_respects hc) (abs_le_bothN (R.le_trans (R.ofQ_le hlo) b1) (R.le_trans b2 (R.ofQ_le hhi)))

set_option linter.unusedVariables false in
theorem turing_certify_logT_num {σB : Q} {H1 cL1 : Nat} (hh11 : Q.Le 1 σB) (hhH1 : Q.Le (Q.abs σB) (mq H1))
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
    (hb2 : Q.Le s17 (qr 2 0 * r.x2)) (hbB2 : Q.Le (Q.abs (qr 2 0 * r.x2)) (mq Bb2)) {BnF : R} (hF : ∀ {hS : Q} {H : Nat} (hhH : Q.Le (Q.abs hS) (mq H)) {h : R → R} {M : Nat} {ωh : Nat → Nat} (hh : R.UCOn h M ωh) (h1 : Q.Le (Q.abs (qr 17 19)) (mq M)) (h2 : Q.Le (Q.abs r.x2) (mq M)), (∀ q, Q.Le (qr 17 19) q → Q.Le q r.x2 → R.Eqv (h (R.ofQ q)) (logAbsU (zfar hS (qr 2 0 * r.x2) H Bb2 hb2 hbB2 hhH) 7 (R.ofQ (qr 2 0) * R.ofQ q))) → R.Le (R.abs (R.integral hh h1 h2)) BnF)
    (hyS1 : Q.Eqv (r.y1 + r.y1) σB) (hyS2 : Q.Eqv (r.y2 + r.y2) σT)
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
      (R.ofQ (ofInt (Nf + 1)) * ((R.ofQ r.y2 + -R.ofQ r.y1) * R.pi))),
    ∃ N : Int, Eqv (xiCount (rLow_bd hM hy0) c) (c2pi * ofR (R.ofQ (ofInt N))) ∧ N ≤ Nf := by
  intro r M hM hM1 hx hx1 hx2 h4M hy0 c hlow hlowl hlowR k h14 hk he hZx hσ n hn hσn Ba Bb Bc ha0 hb0 hc j S K rC rB hC m m' hsubB hsubR hxK hy2 kG eG hkG heG hZy jw Sw kw ew Sw' hS1 hSw hw hw2 hwZ kj hFDj h17 h17M Bb2 hb2 hbB2 BnF hF hyS1 hyS2 x0 y0 Kq A MB B0 hxq hyq hin nz hMB zs h0s hap nt hnz Nf hcrit
  exact turing_certify_uc hM hM1 hx hx1 hx2 h4M hy0 hlow hlowl hlowR h14 hk he hZx hσ hn hσn ha0 hb0 hc hC hsubB hsubR hxK hy2 hkG heG hZy hS1 hSw hw hw2 hwZ hFDj h17 h17M hb2 hbB2 hF hh11 hhH1 hyS1 hl1 hNB hh12 hhH2 hyS2 hl2 hNT hxq hyq hin (A := A) nz hMB zs h0s hap hnz Nf hcrit

set_option linter.unusedVariables false in
theorem turing_certify_dom_num {σB : Q} {H1 cL1 : Nat} (hh11 : Q.Le 1 σB) (hhH1 : Q.Le (Q.abs σB) (mq H1))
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
    (hb2 : Q.Le s17 (qr 2 0 * r.x2)) (hbB2 : Q.Le (Q.abs (qr 2 0 * r.x2)) (mq Bb2)) {BnF : R} (hF : ∀ {hS : Q} {H : Nat} (hhH : Q.Le (Q.abs hS) (mq H)) {h : R → R} {M : Nat} {ωh : Nat → Nat} (hh : R.UCOn h M ωh) (h1 : Q.Le (Q.abs (qr 17 19)) (mq M)) (h2 : Q.Le (Q.abs r.x2) (mq M)), (∀ q, Q.Le (qr 17 19) q → Q.Le q r.x2 → R.Eqv (h (R.ofQ q)) (logAbsU (zfar hS (qr 2 0 * r.x2) H Bb2 hb2 hbB2 hhH) 7 (R.ofQ (qr 2 0) * R.ofQ q))) → R.Le (R.abs (R.integral hh h1 h2)) BnF)
    (hyS1 : Q.Eqv (r.y1 + r.y1) σB) (hyS2 : Q.Eqv (r.y2 + r.y2) σT)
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
      (R.ofQ (ofInt (Nf + 1)) * ((R.ofQ r.y2 + -R.ofQ r.y1) * R.pi))),
    ∃ N : Int, Eqv (xiCount (rLow_bd hM hy0) c) (c2pi * ofR (R.ofQ (ofInt N))) ∧ N ≤ Nf := by
  intro r M hM hM1 hx hx1 hx2 h4M hy0 c hlow hlowl hlowR k h14 hk he hZx hσ n hn hσn Ba Bb Bc ha0 hb0 hc j S K rC rB hC m m' hsubB hsubR hxK hy2 kG eG hkG heG hZy hj hS h17 h17M Bb2 hb2 hbB2 BnF hF hyS1 hyS2 x0 y0 Kq A MB B0 hxq hyq hin nz hMB zs h0s hap nt hnz Nf hcrit
  have hB := rHalf_bd hM h4M hx2
  have hkA : Q.Le (invSucc kG) (Q.abs r.y1) := Q.le_trans hkG (Q.le_abs_self _)
  have hZA : Q.Le (mq Z0) (Q.abs r.y1) := Q.le_trans hZy (Q.le_abs_self _)
  exact (turing_certify_logT_num hh11 hhH1 hl1 hNB hh12 hhH2 hl2 hNT) hM hM1 hx hx1 hx2 h4M hy0 hlow hlowl hlowR h14 hk he hZx hσ hn hσn ha0 hb0 hc hC hsubB hsubR hxK hy2
    hkG heG hZy (jw := 1) (Sw := M + M) (kw := kG) (ew := eG) (Sw' := M + M + 1) (by omega) (by omega)
    (fun s h1 h2 => hp_FD hB hM.y1 hkA h1 h1 h2) (fun s h1 h2 => hp_LDmi hB hM.y1 heG h1 h2)
    (fun s _ _ => hp_Z hZA) (kj := kG) (fun w hw => FD_mono hj hS (Nat.le_refl _) (rHalf_FD hM h4M hx2 hkG hw))
    h17 h17M hb2 hbB2 hF hyS1 hyS2 hxq hyq hin (A := A) nz hMB zs h0s hap hnz Nf hcrit

set_option linter.unusedVariables false in
theorem turing_certify_gam_num {σB : Q} {H1 cL1 : Nat} (hh11 : Q.Le 1 σB) (hhH1 : Q.Le (Q.abs σB) (mq H1))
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
    (hb2 : Q.Le s17 (qr 2 0 * r.x2)) (hbB2 : Q.Le (Q.abs (qr 2 0 * r.x2)) (mq Bb2)) {BnF : R} (hF : ∀ {hS : Q} {H : Nat} (hhH : Q.Le (Q.abs hS) (mq H)) {h : R → R} {M : Nat} {ωh : Nat → Nat} (hh : R.UCOn h M ωh) (h1 : Q.Le (Q.abs (qr 17 19)) (mq M)) (h2 : Q.Le (Q.abs r.x2) (mq M)), (∀ q, Q.Le (qr 17 19) q → Q.Le q r.x2 → R.Eqv (h (R.ofQ q)) (logAbsU (zfar hS (qr 2 0 * r.x2) H Bb2 hb2 hbB2 hhH) 7 (R.ofQ (qr 2 0) * R.ofQ q))) → R.Le (R.abs (R.integral hh h1 h2)) BnF)
    (hyS1 : Q.Eqv (r.y1 + r.y1) σB) (hyS2 : Q.Eqv (r.y2 + r.y2) σT)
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
      (R.ofQ (ofInt (Nf + 1)) * ((R.ofQ r.y2 + -R.ofQ r.y1) * R.pi))),
    ∃ N : Int, Eqv (xiCount (rLow_bd hM hy0) c) (c2pi * ofR (R.ofQ (ofInt N))) ∧ N ≤ Nf := by
  intro r M hM hM1 hx hx1 hx2 h4M hy0 c hlow hlowl hlowR k h14 hk he hZx hσ n hn hσn Ba Bb Bc ha0 hb0 hc K hxK hy2 kG eG hkG heG hZy h17 h17M Bb2 hb2 hbB2 BnF hF hyS1 hyS2 x0 y0 Kq A MB B0 hxq hyq hin nz hMB zs h0s hap nt hnz Nf hcrit
  exact (turing_certify_dom_num hh11 hhH1 hl1 hNB hh12 hhH2 hl2 hNT) hM hM1 hx hx1 hx2 h4M hy0 hlow hlowl hlowR h14 hk he hZx hσ hn hσn ha0 hb0 hc
    (fun w hw => grow2_GD hM h4M hx2 hw) (fun z hz w hw => grow_DB hz hw) (fun z hz w hw => grow_DB hz hw)
    hxK hy2 hkG heG hZy (by omega) (by omega)
    h17 h17M hb2 hbB2 hF hyS1 hyS2 hxq hyq hin (A := A) nz hMB zs h0s hap hnz Nf hcrit

set_option linter.unusedVariables false in
theorem turing_certify_dec_num {σB : Q} {H1 cL1 : Nat} (hh11 : Q.Le 1 σB) (hhH1 : Q.Le (Q.abs σB) (mq H1))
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
    (hb2 : Q.Le s17 (qr 2 0 * r.x2)) (hbB2 : Q.Le (Q.abs (qr 2 0 * r.x2)) (mq Bb2)) (hyS1 : Q.Eqv (r.y1 + r.y1) σB) (hyS2 : Q.Eqv (r.y2 + r.y2) σT)
    {x0 y0 : Q} {Kq A MB B0 : Nat} (hxq : Q.Le (Q.abs x0) (mq B0)) (hyq : Q.Le (Q.abs y0) (mq B0))
    (hin : ∀ z, r.In z → R.Le (norm (z + -ctr x0 y0)) (R.ofQ (mq (Kq + 1) * invSucc 7)))
    (nz : Nat) (hMB : (bigSq x0 y0 (4 * pw32 nz Kq - 1)).Bd MB) (zs : Nat → ZPt r M)
    (h0s : ∀ i, i < nz → Eqv (Xi (zs i).z) (ofR (R.ofQ 0)))
    (hap : ∀ i j, i < nz → j < nz → i ≠ j → R.Le (R.ofQ (invSucc A)) (norm ((zs i).z + -(zs j).z)))
    {nt : Nat} (hnz : Eqv (windI (xiHolo hM) (2 * (2 * c + 1) + 1 + 1) hM) (c2pi * ofR (R.ofQ (mq nt))))
    (Nf : Int)
    (hcrit : R.Lt ((((((BnT + R.ofQ (qr 179 9 + invSucc 7999 * Q.abs (r.x2 - mq 8))) + (BnT + R.ofQ (qr 179 9 + invSucc 7999 * Q.abs (r.x2 - mq 8)))) + ((BnB + R.ofQ (qr 179 9 + invSucc 7999 * Q.abs (r.x2 - mq 8))) + (BnB + R.ofQ (qr 179 9 + invSucc 7999 * Q.abs (r.x2 - mq 8))))) +
          (R.ofQ r.y2 + -R.ofQ r.y1) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)) + R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)))) +
          (((R.abs (R.ofQ r.y2 + -R.ofQ r.y2) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) + R.abs (R.ofQ r.y1 + -R.ofQ r.y2) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)))) +
              (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) * R.ofQ (Q.abs (r.y2 - r.y1))) +
            ((R.abs (R.ofQ r.y2 + -R.ofQ r.y2) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) + R.abs (R.ofQ r.y1 + -R.ofQ r.y2) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)))) +
              (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) * R.ofQ (Q.abs (r.y2 - r.y1))))) + (R.integral (lftTheta_uc (rHalf_bd hM h4M hx2) q5_le_q3 hkG heG hZy M) hM.y1 hM.y2 + R.integral (lftTheta_uc (rHalf_bd hM h4M hx2) q5_le_q3 hkG heG hZy M) hM.y1 hM.y2) + (R.ofQ r.y2 + -R.ofQ r.y1) * (R.piHalf + R.piHalf) + -(R.ofQ 2 * R.pi * sumH (R.ofQ r.y2) zs nz))
      (R.ofQ (ofInt (Nf + 1)) * ((R.ofQ r.y2 + -R.ofQ r.y1) * R.pi))),
    ∃ N : Int, Eqv (xiCount (rLow_bd hM hy0) c) (c2pi * ofR (R.ofQ (ofInt N))) ∧ N ≤ Nf := by
  intro r M hM hM1 hx hx1 hx2 h4M hy0 c hlow hlowl hlowR k h14 hk he hZx hσ n hn hσn Ba Bb Bc ha0 hb0 hc K hxK hy2 kG eG hkG heG hZy h17 h17M Bb2 hb2 hbB2 hyS1 hyS2 x0 y0 Kq A MB B0 hxq hyq hin nz hMB zs h0s hap nt hnz Nf hcrit
  exact (turing_certify_gam_num hh11 hhH1 hl1 hNB hh12 hhH2 hl2 hNT) hM hM1 hx hx1 hx2 h4M hy0 hlow hlowl hlowR h14 hk he hZx hσ hn hσn ha0 hb0 hc hxK hy2 hkG heG hZy
    h17 h17M hb2 hbB2 (fun hhH _ _ _ hh h1 h2 hag => side_zfar_dec hb2 hbB2 hhH hh h1 h2 (Q.lt_of_lt_of_le (mq_lt_mq (by decide : 8 < Z0)) hZx) hag)
    hyS1 hyS2 hxq hyq hin (A := A) nz hMB zs h0s hap hnz Nf hcrit

end Cx

end TDLean.Constructive
