/-
  TDLean.Constructive.CxSideFarNum -- **the far part of a horizontal side by certified quadrature** (W694).

  The far part `∫_{17/20}^{x₂} log |ζ(2t + ih)| dt` of a side of Turing's rectangle was bounded by
  `179/10 + (x₂ − 8)/8000` (`side_zfar_dec`), of which `16.1` is a flat bound `|log |ζ|| ≤ 14` on `t ∈ [17/20, 2]`
  (`σ ∈ [1.7, 4]`, where `|ζ − 1| ≤ 2^{3−σ}` says nothing) and `1.67` the pieces `σ ∈ [4, 8]`. Here
  `t ∈ [17/20, 4]` is enclosed numerically from certified ζ boxes (`piece_logbox_far`, the zfar form of
  `piece_logbox`; pieces as in `side_num_bd`) and only `σ ≥ 8` is left to theory, `4/30 + (x₂ − 8)/8000`
  (`side_far_num`, in the form of the hypotheses `hFB`, `hFT` of `turing_certify_wideF`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxSideQuad

namespace TDLean.Constructive

open Q

namespace Cx

set_option linter.style.longLine false

/-- The rational side conditions of a far piece (`σ ∈ [17/10, b]`, constant `c = 7`). -/
def pcChkF (sa sb b p q m A B : Q) (bx : ZBox) : Bool :=
  decide (Q.Le sa (qr 2 0 * p)) && decide (Q.Le (qr 2 0 * q) sb) && decide (Q.Le s17 (qr 2 0 * p)) &&
  decide (Q.Le (qr 2 0 * q) b) && decide (Q.Le 0 bx.1.1) && decide (Q.Le A (bx.1.1 * bx.1.1)) &&
  decide (Q.Le (-m) bx.2.1) && decide (Q.Le bx.2.2 m) && decide (Q.Le (bx.1.2 * bx.1.2 + m * m) B) &&
  decide (Q.Le (invSucc (c2i 7)) A)

/-- **`α/2 ≤ log |ζ(2r + ih)| ≤ β/2` along the far part**, for every rational `r ∈ [p, q]`. -/
theorem piece_logbox_far {hT b : Q} {H Bb : Nat} (hb : Q.Le s17 b) (hbB : Q.Le (Q.abs b) (mq Bb))
    (hhH : Q.Le (Q.abs hT) (mq H)) {sa sb : Q} {bx : ZBox}
    (hbox : ∀ {x : R}, R.Le (R.ofQ sa) x → R.Le x (R.ofQ sb) → ∀ {j S : Nat} (hs : ZStrip j ⟨x, R.ofQ hT⟩)
      (hS : R.Le (norm ⟨x, R.ofQ hT⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ hT⟩ (ofR (R.ofQ 1))),
      InZB (zetaC j S ⟨x, R.ofQ hT⟩ hs hS a) bx)
    {p q m A B α β : Q} (hc : pcChkF sa sb b p q m A B bx = true)
    (ha : R.Le (R.exp (R.ofQ α)) (R.ofQ A)) (hbe : R.Le (R.ofQ B) (R.exp (R.ofQ β))) :
    ∀ r : Q, Q.Le p r → Q.Le r q →
      R.Le (R.ofQ (qhalf * α)) (logAbsU (zfar hT b H Bb hb hbB hhH) 7 (R.ofQ (qr 2 0) * R.ofQ r)) ∧
      R.Le (logAbsU (zfar hT b H Bb hb hbB hhH) 7 (R.ofQ (qr 2 0) * R.ofQ r)) (R.ofQ (qhalf * β)) := by
  simp only [pcChkF, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩, c10⟩ := hc
  intro r hr1 hr2
  have h2 : Q.Le 0 (qr 2 0) := by decide
  have hx : R.Eqv (R.ofQ (qr 2 0) * R.ofQ r) (R.ofQ (qr 2 0 * r)) := ofQ_mulE _ _
  have h2R : R.Le (R.ofQ 0) (R.ofQ (qr 2 0)) := R.ofQ_le h2
  have r1 : R.Le (R.ofQ (qr 2 0 * p)) (R.ofQ (qr 2 0 * r)) := R.le_trans (R.le_of_eqv (ofQ_mulE' _ _))
    (R.le_trans (R.mul_le_mul_left' h2R (R.ofQ_le hr1)) (R.le_of_eqv hx))
  have r2 : R.Le (R.ofQ (qr 2 0 * r)) (R.ofQ (qr 2 0 * q)) := R.le_trans (R.le_of_eqv (R.eqv_symm hx))
    (R.le_trans (R.mul_le_mul_left' h2R (R.ofQ_le hr2)) (R.le_of_eqv (ofQ_mulE _ _)))
  have hcl : R.Eqv (R.clampQ s17 b (R.ofQ (qr 2 0) * R.ofQ r)) (R.ofQ (qr 2 0 * r)) :=
    R.eqv_trans (R.clampQ_eqv (R.le_trans (R.le_trans (R.ofQ_le c3) r1) (R.le_of_eqv (R.eqv_symm hx)))
      (R.le_trans (R.le_of_eqv hx) (R.le_trans r2 (R.ofQ_le c4)))) hx
  have hz := hbox (x := R.clampQ s17 b (R.ofQ (qr 2 0) * R.ofQ r))
    (R.le_trans (R.le_trans (R.ofQ_le c1) r1) (R.le_of_eqv (R.eqv_symm hcl)))
    (R.le_trans (R.le_of_eqv hcl) (R.le_trans r2 (R.ofQ_le c2)))
    (zfp_strip _) (zfp_norm hb hbB hhH _) ⟨1, zfp_far _⟩
  have hn := normSq_box hz c5 c7 c8
  exact logAbsU_enc (g := zfar hT b H Bb hb hbB hhH) c10 (R.le_trans (R.ofQ_le c6) hn.1) (R.le_trans hn.2 (R.ofQ_le c9)) ha hbe

/-- **The far part of a side, numerically on `t ∈ [17/20, 4]`**: `|∫_{17/20}^{x₂}| ≤ Bn + 4/30 + (x₂ − 8)/8000`. -/
theorem side_far_num {hS x2 : Q} {H Bb : Nat} (hb : Q.Le s17 (qr 2 0 * x2)) (hbB : Q.Le (Q.abs (qr 2 0 * x2)) (mq Bb))
    (hhH : Q.Le (Q.abs hS) (mq H)) (h8 : Q.Lt (mq 8) x2)
    (L : List (Q × Q × Q)) (x : Q × Q × Q)
    (hP : PcOK (fun t => logAbsU (zfar hS (qr 2 0 * x2) H Bb hb hbB hhH) 7 (R.ofQ (qr 2 0) * t)) 4 (qr 17 19) (x :: L))
    (hend : pcEnd (qr 17 19) (x :: L) = mq 4) {Bn : Q}
    (hlo : Q.Le (-Bn) (pcLo (qr 17 19) (x :: L))) (hhi : Q.Le (pcHi (qr 17 19) (x :: L)) Bn) :
    ∀ {h : R → R} {M : Nat} {ωh : Nat → Nat} (hh : R.UCOn h M ωh) (h1 : Q.Le (Q.abs (qr 17 19)) (mq M))
      (h2 : Q.Le (Q.abs x2) (mq M)),
      (∀ q, Q.Le (qr 17 19) q → Q.Le q x2 →
        R.Eqv (h (R.ofQ q)) (logAbsU (zfar hS (qr 2 0 * x2) H Bb hb hbB hhH) 7 (R.ofQ (qr 2 0) * R.ofQ q))) →
      R.Le (R.abs (R.integral hh h1 h2)) (R.ofQ (Bn + (invSucc 29 * Q.abs (mq 8 - mq 4) + invSucc 7999 * Q.abs (x2 - mq 8)))) := by
  intro h M ωh hh h1 h2 hagree
  have hlow := zfar_low7 hb hbB hhH
  have hup := zfar_up hb hbB hhH
  have hU := fun N => logAbsU_ucOn hlow hup (zfar_uc hb hbB hhH) N
  have hfe2 : ∀ x y, R.Eqv x y → R.Eqv (logAbsU (zfar hS (qr 2 0 * x2) H Bb hb hbB hhH) 7 (R.ofQ (qr 2 0) * x))
      (logAbsU (zfar hS (qr 2 0 * x2) H Bb hb hbB hhH) 7 (R.ofQ (qr 2 0) * y)) := fun x y e =>
    R.mul_respects (R.eqv_refl _) (R.logC_respects _ (normSq_respects (zetaC_resp (zfp_cdom hb hbB hhH _)
      (zfp_cdom hb hbB hhH _) ⟨R.clampQ_respects _ _ (R.mul_respects (R.eqv_refl _) e), R.eqv_refl _⟩)))
  have hg := R.ucOn_double (hU (2 * M))
  have h8' : Q.Le (mq 8) x2 := Q.le_of_lt h8
  have hx : Q.Le (qr 17 19) x2 := Q.le_trans (by unfold Q.Le qr mq ofInt invSucc; decide) h8'
  have hc : R.Eqv (R.integral hh h1 h2) (R.integral hg h1 h2) :=
    R.integral_unique (R.integral_spec hh h1 h2)
      (R.IsIntegralOn_congr_on (f := fun x => logAbsU (zfar hS (qr 2 0 * x2) H Bb hb hbB hhH) 7
        (R.ofQ (qr 2 0) * x)) (g := h) hx (fun q hq1 hq2 => R.eqv_symm (hagree q hq1 hq2)) (R.integral_spec hg h1 h2))
  have hm : ∀ j, j ≤ 8 → Q.Le (mq j) x2 := fun j hj => Q.le_trans (mq_le_of hj) h8'
  have hM4 := abs_mq_leX (hm 4 (by decide)) h2
  have hM8 := abs_mq_leX (hm 8 (by decide)) h2
  have s3 := R.integral_add hg hfe2 h1 hM4 h2 (by unfold Q.Lt qr mq ofInt invSucc; decide)
    (Q.lt_of_lt_of_le (mq_lt_mq (by decide : 4 < 8)) h8')
  have s4 := R.integral_add hg hfe2 hM4 hM8 h2 (mq_lt_mq (by decide)) h8
  have q17 : Q.Le (qr 17 19) (mq 2) := by unfold Q.Le qr mq ofInt invSucc; decide
  -- the numeric part
  have hg4 := R.ucOn_double (hU (2 * 4))
  have q4 : Q.Le (Q.abs (qr 17 19)) (mq 4) := by unfold Q.Le Q.abs qr mq ofInt invSucc; decide
  obtain ⟨n1, n2⟩ := R.integral_enc hg4 hfe2 L x (qr 17 19) hP q4
  have sp := R.integral_spec hg4 q4 (pcEnd_abs (x :: L) (qr 17 19) hP q4)
  generalize R.integral hg4 q4 (pcEnd_abs (x :: L) (qr 17 19) hP q4) = I0' at n1 n2 sp
  rw [hend] at sp
  have hc0 : R.Eqv (R.integral hg h1 hM4) I0' := R.integral_unique (R.integral_spec hg h1 hM4) sp
  have b0 : R.Le (R.abs (R.integral hg h1 hM4)) (R.ofQ Bn) :=
    R.le_of_eqv_of_le (R.abs_respects hc0) (abs_le_bothN (R.le_trans (R.ofQ_le hlo) n1) (R.le_trans n2 (R.ofQ_le hhi)))
  -- the theoretical tail
  have b3 := R.integral_abs_le_on (C := invSucc 29) (invSucc_nonneg 29) hg (Q.le_of_lt (mq_lt_mq (by decide : 4 < 8)))
    (fun r hr1 hr2 => far_piece hb hbB hhH (k := 6) (by unfold Q.Le; decide) (by unfold Q.Le; decide)
      (by unfold Q.Le; decide) (by unfold Q.Le; decide) r (Q.le_trans (Q.le_trans q17 (mq_le_of (by decide))) hr1)
      (Q.le_trans hr2 (hm 8 (by decide))) (two_mul_le hr1)) hM4 hM8
  have b4 := R.integral_abs_le_on (C := invSucc 7999) (invSucc_nonneg 7999) hg h8'
    (fun r hr1 hr2 => far_piece hb hbB hhH (k := 14) (by unfold Q.Le; decide) (by unfold Q.Le; decide)
      (by unfold Q.Le; decide) (by unfold Q.Le; decide) r (Q.le_trans (Q.le_trans q17 (mq_le_of (by decide))) hr1)
      hr2 (two_mul_le hr1)) hM8 h2
  generalize R.integral hg h1 h2 = I at hc s3
  generalize R.integral hg h1 hM4 = I0 at s3 b0
  generalize R.integral hg hM4 h2 = J3 at s3 s4
  generalize R.integral hg hM4 hM8 = I3 at s4 b3
  generalize R.integral hg hM8 h2 = I4 at s4 b4
  generalize R.integral hh h1 h2 = Ih at hc ⊢
  have eI : R.Eqv Ih (I0 + (I3 + I4)) := R.eqv_trans hc (R.eqv_trans s3 (R.add_respects (R.eqv_refl _) s4))
  refine R.le_trans (R.le_of_eqv (R.abs_respects eI)) (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add b0
    (R.le_trans (R.abs_add_le _ _) (R.add_le_add b3 b4))) (R.le_of_eqv ?_)))
  exact R.eqv_trans (R.add_respects (R.eqv_refl _) (R.eqv_symm R.ofQ_add)) (R.eqv_symm R.ofQ_add)

end Cx

end TDLean.Constructive
