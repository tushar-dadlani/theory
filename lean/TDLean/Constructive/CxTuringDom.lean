/-
  TDLean.Constructive.CxTuringDom -- **the Stirling domains of Turing's rectangle** (W650, Turing's bound TB5, part 37).

  The domain hypotheses of `Cx.turing_certify_logT` on the right half `[1/4, x₂] × [y₁, y₂]` follow from the
  rectangle's geometry: its points lie in the strip domain `FD 3 (2M) k` once `1/(k+1) ≤ y₁` (`Cx.rHalf_FD`), and
  the bottom side is in `FD`, its rotation `−i(w − ½)` in `LD`, and `|w| ≥ Z₀` once `Z₀ ≤ y₁` (`Cx.hp_FD`,
  `Cx.hp_LDmi`, `Cx.hp_Z`). **`Cx.turing_certify_dom`** is the criterion without them.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxTuringLogT

namespace TDLean.Constructive

open Q

namespace Cx

/-- Points of the right half are in the strip domain. -/
theorem rHalf_FD {r : Rct} {M : Nat} (hM : r.Bd M) (h4M : Q.Le (Q.abs (invSucc 3)) (mq M))
    (hx2 : Q.Lt (invSucc 3) r.x2) {k : Nat} (hk : Q.Le (invSucc k) r.y1) {w : Cx} (hw : (rHalf r hx2).In w) :
    FD (2 * 1 + 1) (M + M) k w := by
  refine ⟨hw.1.1, in_norm_le (rHalf_bd hM h4M hx2) hw, ?_⟩
  have him : R.Eqv (w + -hf).im w.im := RE.eqv [w.im] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0)
    fun v => by first | qr2 | qrh2 | qringc
  exact R.le_trans (R.ofQ_le hk) (R.le_trans hw.2.1 (R.le_trans (R.le_of_eqv (R.eqv_symm him)) (im_le_norm _)))

/-- `turing_certify_dom` at chosen lines `iy₁, iy₂` with the `|ζ|` lower bounds `hl₁, hl₂` supplied and `K₁ = 3`, `K₀ = 24` explicit (W738; `8`, `28` in W737, `17`, `41` in W736, `44` in W735, `75`, `449` from W685). -/
theorem turing_certify_dom_at {T1 : Nat} (hT1 : 24 ≤ T1) {T2 : Nat} (hT2 : 24 ≤ T2)
    {iy1 : Nat} (hiy1 : iy1 ≤ zKc T1) {iy2 : Nat} (hiy2 : iy2 ≤ zKc T2)
    (hl1 : ∀ x, R.Le (R.ofQ (invSucc (zLB T1))) (norm (zseg (zHt T1 iy1) (T1 + 1) (zHt_ge (le24_5 hT1)) (zHt_abs (le24_5 hT1) hiy1) x)))
    (hl2 : ∀ x, R.Le (R.ofQ (invSucc (zLB T2))) (norm (zseg (zHt T2 iy2) (T2 + 1) (zHt_ge (le24_5 hT2)) (zHt_abs (le24_5 hT2) hiy2) x))) :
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
    (hyS1 : Q.Eqv (r.y1 + r.y1) (zHt T1 iy1)) (hyS2 : Q.Eqv (r.y2 + r.y2) (zHt T2 iy2))
    {x0 y0 : Q} {Kq A MB B0 : Nat} (hxq : Q.Le (Q.abs x0) (mq B0)) (hyq : Q.Le (Q.abs y0) (mq B0))
    (hin : ∀ z, r.In z → R.Le (norm (z + -ctr x0 y0)) (R.ofQ (mq (Kq + 1) * invSucc 7)))
    (nz : Nat) (hMB : (bigSq x0 y0 (4 * pw32 nz Kq - 1)).Bd MB) (zs : Nat → ZPt r M)
    (h0s : ∀ i, i < nz → Eqv (Xi (zs i).z) (ofR (R.ofQ 0)))
    (hap : ∀ i j, i < nz → j < nz → i ≠ j → R.Le (R.ofQ (invSucc A)) (norm ((zs i).z + -(zs j).z)))
    {nt : Nat} (hnz : Eqv (windI (xiHolo hM) (2 * (2 * c + 1) + 1 + 1) hM) (c2pi * ofR (R.ofQ (mq nt))))
    (Nf : Int)
    (hcrit : R.Lt (((((((R.ofQ (invSucc 1) * R.ofQ (mq (3 * lg2N (T2 + 8) + 24) * Q.abs (s17 - invSucc 1))) + BnF) + ((R.ofQ (invSucc 1) * R.ofQ (mq (3 * lg2N (T2 + 8) + 24) * Q.abs (s17 - invSucc 1))) + BnF)) + (((R.ofQ (invSucc 1) * R.ofQ (mq (3 * lg2N (T1 + 8) + 24) * Q.abs (s17 - invSucc 1))) + BnF) + ((R.ofQ (invSucc 1) * R.ofQ (mq (3 * lg2N (T1 + 8) + 24) * Q.abs (s17 - invSucc 1))) + BnF))) +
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
  exact (turing_certify_logT_at hT1 hT2 hiy1 hiy2 hl1 hl2) hM hM1 hx hx1 hx2 h4M hy0 hlow hlowl hlowR h14 hk he hZx hσ hn hσn ha0 hb0 hc hC hsubB hsubR hxK hy2
    hkG heG hZy (jw := 1) (Sw := M + M) (kw := kG) (ew := eG) (Sw' := M + M + 1) (by omega) (by omega)
    (fun s h1 h2 => hp_FD hB hM.y1 hkA h1 h1 h2) (fun s h1 h2 => hp_LDmi hB hM.y1 heG h1 h2)
    (fun s _ _ => hp_Z hZA) (kj := kG) (fun w hw => FD_mono hj hS (Nat.le_refl _) (rHalf_FD hM h4M hx2 hkG hw))
    h17 h17M hb2 hbB2 hF hyS1 hyS2 hxq hyq hin (A := A) nz hMB zs h0s hap hnz Nf hcrit

/-- **Turing's completeness criterion** with the Stirling domains supplied by the rectangle's geometry (`3 ≤ j`,
  `2M ≤ S` for the strip domain of `G`). -/
theorem turing_certify_dom : ∃ K1 K0 : Nat, ∀ (T1 : Nat) (hT1 : 24 ≤ T1) (T2 : Nat) (hT2 : 24 ≤ T2),
    ∃ iy1, ∃ hiy1 : iy1 ≤ zKc T1, ∃ iy2, ∃ hiy2 : iy2 ≤ zKc T2,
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
    (hyS1 : Q.Eqv (r.y1 + r.y1) (zHt T1 iy1)) (hyS2 : Q.Eqv (r.y2 + r.y2) (zHt T2 iy2))
    {x0 y0 : Q} {Kq A MB B0 : Nat} (hxq : Q.Le (Q.abs x0) (mq B0)) (hyq : Q.Le (Q.abs y0) (mq B0))
    (hin : ∀ z, r.In z → R.Le (norm (z + -ctr x0 y0)) (R.ofQ (mq (Kq + 1) * invSucc 7)))
    (nz : Nat) (hMB : (bigSq x0 y0 (4 * pw32 nz Kq - 1)).Bd MB) (zs : Nat → ZPt r M)
    (h0s : ∀ i, i < nz → Eqv (Xi (zs i).z) (ofR (R.ofQ 0)))
    (hap : ∀ i j, i < nz → j < nz → i ≠ j → R.Le (R.ofQ (invSucc A)) (norm ((zs i).z + -(zs j).z)))
    {nt : Nat} (hnz : Eqv (windI (xiHolo hM) (2 * (2 * c + 1) + 1 + 1) hM) (c2pi * ofR (R.ofQ (mq nt))))
    (Nf : Int)
    (hcrit : R.Lt (((((((R.ofQ (invSucc 1) * R.ofQ (mq (K1 * lg2N (T2 + 8) + K0) * Q.abs (s17 - invSucc 1))) + BnF) + ((R.ofQ (invSucc 1) * R.ofQ (mq (K1 * lg2N (T2 + 8) + K0) * Q.abs (s17 - invSucc 1))) + BnF)) + (((R.ofQ (invSucc 1) * R.ofQ (mq (K1 * lg2N (T1 + 8) + K0) * Q.abs (s17 - invSucc 1))) + BnF) + ((R.ofQ (invSucc 1) * R.ofQ (mq (K1 * lg2N (T1 + 8) + K0) * Q.abs (s17 - invSucc 1))) + BnF))) +
          (R.ofQ r.y2 + -R.ofQ r.y1) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)) + R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)))) +
          (((R.abs (R.ofQ r.y2 + -R.ofQ r.y2) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) + R.abs (R.ofQ r.y1 + -R.ofQ r.y2) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)))) +
              (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) * R.ofQ (Q.abs (r.y2 - r.y1))) +
            ((R.abs (R.ofQ r.y2 + -R.ofQ r.y2) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) + R.abs (R.ofQ r.y1 + -R.ofQ r.y2) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)))) +
              (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) * R.ofQ (Q.abs (r.y2 - r.y1))))) + (R.integral (lftTheta_uc (rHalf_bd hM h4M hx2) q5_le_q3 hkG heG hZy M) hM.y1 hM.y2 + R.integral (lftTheta_uc (rHalf_bd hM h4M hx2) q5_le_q3 hkG heG hZy M) hM.y1 hM.y2) + (R.ofQ r.y2 + -R.ofQ r.y1) * (R.piHalf + R.piHalf) + -(R.ofQ 2 * R.pi * sumH (R.ofQ r.y2) zs nz))
      (R.ofQ (ofInt (Nf + 1)) * ((R.ofQ r.y2 + -R.ofQ r.y1) * R.pi))),
    ∃ N : Int, Eqv (xiCount (rLow_bd hM hy0) c) (c2pi * ofR (R.ofQ (ofInt N))) ∧ N ≤ Nf :=
  ⟨3, 24, fun T1 hT1 T2 hT2 => by
    obtain ⟨iy1, hiy1, hl1, -⟩ := zeta_logint T1 (le24_5 hT1)
    obtain ⟨iy2, hiy2, hl2, -⟩ := zeta_logint T2 (le24_5 hT2)
    exact ⟨iy1, hiy1, iy2, hiy2, turing_certify_dom_at hT1 hT2 hiy1 hiy2 hl1 hl2⟩⟩

end Cx

end TDLean.Constructive
