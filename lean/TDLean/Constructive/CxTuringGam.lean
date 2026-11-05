/-
  TDLean.Constructive.CxTuringGam -- **the Γ-factor rectangles of Turing's bound** (W651, Turing's bound TB5, part 38).

  The rectangle data `rC ⊇ rB ⊇ rHalf` of `Cx.turing_certify_dom` (discs of radius `4ρ_m` around points of the inner
  rectangle stay in the outer one, and the outer one is in the Γ-strip domain `GD j S`) are built by growing the right
  half `[1/4, x₂] × [y₁, y₂]` twice by `1/16 = 4ρ₆₃` (`Cx.rGrow`, `Cx.grow_DB`): the result lies in `Re ≥ 1/8` and in
  `[−(M+1), M+1]²` (`Cx.grow2_GD`). **`Cx.turing_certify_gam`** is the criterion without the Γ data.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxTuringDom

namespace TDLean.Constructive

open Q

namespace Cx

theorem grow_neg_le : Q.Le (-invSucc 15) (invSucc 15) := by unfold Q.Le; decide

/-- The rectangle grown by `1/16` on every side. -/
abbrev rGrow (r : Rct) : Rct :=
  ⟨r.x1 + -invSucc 15, r.x2 + invSucc 15, r.y1 + -invSucc 15, r.y2 + invSucc 15,
    Q.add_lt_add_of_lt_of_le r.hx grow_neg_le, Q.add_lt_add_of_lt_of_le r.hy grow_neg_le⟩

theorem grow_lo {a d : Q} {u v w : R} (h : R.Le (R.ofQ a) u) (hv : R.Le (R.abs v) (R.ofQ d)) (e : R.Eqv (u + v) w) :
    R.Le (R.ofQ (a + -d)) w :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (a + -d)) (e2 := .add (.const a) (.neg (.const d))) fun _ => Q.eqv_refl _))
    (R.le_trans (R.add_le_add h (R.le_trans (R.neg_le_neg hv) (neg_abs_le v))) (R.le_of_eqv e))

theorem grow_hi {b d : Q} {u v w : R} (h : R.Le u (R.ofQ b)) (hv : R.Le (R.abs v) (R.ofQ d)) (e : R.Eqv (u + v) w) :
    R.Le w (R.ofQ (b + d)) :=
  R.le_trans (R.le_of_eqv (R.eqv_symm e)) (R.le_trans (R.add_le_add h (R.le_trans (R.le_abs_self' v) hv))
    (R.le_of_eqv (RE.eqv [] (e1 := .add (.const b) (.const d)) (e2 := .const (b + d)) fun _ => Q.eqv_refl _)))

theorem rho63 : Q.Eqv (mq 4 * rho 63) (invSucc 15) := by unfold Q.Eqv mq ofInt rho invSucc; decide

/-- Discs of radius `4ρ₆₃` around points of `r` lie in the grown rectangle. -/
theorem grow_DB {r : Rct} {z : Cx} (hz : r.In z) {w : Cx} (hw : DB z 63 w) : (rGrow r).In w := by
  have hn : R.Le (norm (w + -z)) (R.ofQ (invSucc 15)) := R.le_trans hw (R.le_of_eqv (R.ofQ_eqv rho63))
  have hr := R.le_trans (abs_re_le _) hn
  have hi := R.le_trans (abs_im_le _) hn
  have er : R.Eqv (z.re + (w + -z).re) w.re := RE.eqv [z.re, w.re] (e1 := .add (.var 0) (.add (.var 1) (.neg (.var 0))))
    (e2 := .var 1) fun v => by qringc
  have ei : R.Eqv (z.im + (w + -z).im) w.im := RE.eqv [z.im, w.im] (e1 := .add (.var 0) (.add (.var 1) (.neg (.var 0))))
    (e2 := .var 1) fun v => by qringc
  exact ⟨⟨grow_lo hz.1.1 hr er, grow_hi hz.1.2 hr er⟩, ⟨grow_lo hz.2.1 hi ei, grow_hi hz.2.2 hi ei⟩⟩

theorem grow_abs {x : Q} {M : Nat} (h : Q.Le (Q.abs x) (mq M)) :
    Q.Le (Q.abs (x + -invSucc 15)) (mq (M + 1)) ∧ Q.Le (Q.abs (x + invSucc 15)) (mq (M + 1)) := by
  have h1 : Q.Le (invSucc 15) (mq 1) := by unfold Q.Le mq ofInt invSucc; decide
  have hn : Q.Le (Q.abs (-invSucc 15)) (mq 1) := Q.le_trans (Q.le_of_eqv (Q.abs_neg _)) (Q.le_trans (Q.le_of_eqv (abs_invSucc 15)) h1)
  have hp : Q.Le (Q.abs (invSucc 15)) (mq 1) := Q.le_trans (Q.le_of_eqv (abs_invSucc 15)) h1
  exact ⟨Q.le_trans (Q.abs_add_le _ _) (Q.le_trans (Q.add_le_add h hn) (Q.le_of_eqv (mq_addQ M 1))),
    Q.le_trans (Q.abs_add_le _ _) (Q.le_trans (Q.add_le_add h hp) (Q.le_of_eqv (mq_addQ M 1)))⟩

theorem grow_bd {r : Rct} {M : Nat} (hM : r.Bd M) : (rGrow r).Bd (M + 1) :=
  ⟨(grow_abs hM.x1).1, (grow_abs hM.x2).2, (grow_abs hM.y1).1, (grow_abs hM.y2).2⟩

/-- The twice-grown right half is in the Γ-strip domain. -/
theorem grow2_GD {r : Rct} {M : Nat} (hM : r.Bd M) (h4M : Q.Le (Q.abs (invSucc 3)) (mq M))
    (hx2 : Q.Lt (invSucc 3) r.x2) {w : Cx} (hw : (rGrow (rGrow (rHalf r hx2))).In w) :
    GD 7 (M + 1 + 1 + (M + 1 + 1)) w :=
  ⟨R.le_trans (R.ofQ_le (show Q.Le (invSucc 7) (invSucc 3 + -invSucc 15 + -invSucc 15) by unfold Q.Le invSucc; decide)) hw.1.1,
    in_norm_le (grow_bd (grow_bd (rHalf_bd hM h4M hx2))) hw⟩

/-- `turing_certify_gam` at chosen lines `iy₁, iy₂` with the `|ζ|` lower bounds `hl₁, hl₂` supplied and `K₁ = 3`, `K₀ = 24` explicit (W738; `8`, `28` in W737, `17`, `41` in W736, `44` in W735, `75`, `449` from W685). -/
theorem turing_certify_gam_at {T1 : Nat} (hT1 : 24 ≤ T1) {T2 : Nat} (hT2 : 24 ≤ T2)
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
    {K : Nat}
    (hxK : Q.Le r.x2 (mq K)) (hy2 : Q.Le (mq 2) r.y1)
    {kG eG : Nat} (hkG : Q.Le (invSucc kG) r.y1) (heG : Q.Le (invSucc eG) r.y1) (hZy : Q.Le (mq Z0) r.y1)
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
  intro r M hM hM1 hx hx1 hx2 h4M hy0 c hlow hlowl hlowR k h14 hk he hZx hσ n hn hσn Ba Bb Bc ha0 hb0 hc K hxK hy2 kG eG hkG heG hZy h17 h17M Bb2 hb2 hbB2 BnF hF hyS1 hyS2 x0 y0 Kq A MB B0 hxq hyq hin nz hMB zs h0s hap nt hnz Nf hcrit
  exact (turing_certify_dom_at hT1 hT2 hiy1 hiy2 hl1 hl2) hM hM1 hx hx1 hx2 h4M hy0 hlow hlowl hlowR h14 hk he hZx hσ hn hσn ha0 hb0 hc
    (fun w hw => grow2_GD hM h4M hx2 hw) (fun z hz w hw => grow_DB hz hw) (fun z hz w hw => grow_DB hz hw)
    hxK hy2 hkG heG hZy (by omega) (by omega)
    h17 h17M hb2 hbB2 hF hyS1 hyS2 hxq hyq hin (A := A) nz hMB zs h0s hap hnz Nf hcrit

/-- **Turing's completeness criterion** with the Γ-factor rectangles built from Turing's rectangle. -/
theorem turing_certify_gam : ∃ K1 K0 : Nat, ∀ (T1 : Nat) (hT1 : 24 ≤ T1) (T2 : Nat) (hT2 : 24 ≤ T2),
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
    {K : Nat}
    (hxK : Q.Le r.x2 (mq K)) (hy2 : Q.Le (mq 2) r.y1)
    {kG eG : Nat} (hkG : Q.Le (invSucc kG) r.y1) (heG : Q.Le (invSucc eG) r.y1) (hZy : Q.Le (mq Z0) r.y1)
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
    exact ⟨iy1, hiy1, iy2, hiy2, turing_certify_gam_at hT1 hT2 hiy1 hiy2 hl1 hl2⟩⟩

end Cx

end TDLean.Constructive
