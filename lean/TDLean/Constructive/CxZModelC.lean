/-
  TDLean.Constructive.CxZModelC -- **the model of `(s − 1)ζ` centred on a Turing side** (W728, sharp Turing sides,
  part 11: the `ζ` instance, step 1).

  The side `σ ∈ [½, 17/10]` at height `h` has midpoint `11/10 + ih`; with the Poisson centre there the segment is
  `[−3/5, 3/5]`, symmetric, as `Cx.pj_side` needs. Here:
  * the centre `c = 11/10 + ih` (`Cx.zcS`) and the model `p = mon K_η (gpoly c N₀ D)` with the budget of `Cx.zmodel`
    (`Cx.zpH`), for any rational height `|h − T| ≤ 1/4`, `T ≥ 24`;
  * the box `‖v‖ ≤ 4`, `Re v ≥ −5/2` (`Cx.zboxH`): every condition of `Cx.zeta_taylor` (`Re(c + v) ≥ −7/5`);
  * **`‖(s − 1)ζ_E(s) − κ p(s − c)‖ ≤ 1/A`** there (`Cx.zmodelH`);
  * the centre without losing the height: `|ζ(c)| ≥ 1/24` (`Cx.zeta_lower` at `Re c = 1 + 1/10`) and `|c − 1| ≥ h`, so
    **`|(c − 1)ζ(c)|² ≥ h²/1152`** (`Cx.zcentreH`), and **`|κ p(0)|² ≥ h²/1300`** for `A ≥ 26` (`Cx.zmodelH_c0`, by
    `α|x + y|² ≤ α(1 + α)|x|² + (1 + α)|y|²` at `α = 1/16`). The Jensen route kept only `‖(c − 1)ζ(c)‖ ≥ 1/(2z_K + 2)`;
    the Poisson–Jensen bound weighs the centre by `W ≈ 2.6`, so the `log h` is needed;
  * the samples `R₁ω^j`, `R₁ ≤ 5/2`: **`‖κ p(R₁ω^j)‖ ≤ X_L′ + X_m + 1`** (`Cx.zmodelH_up`, from `Cx.zsamp_s`, the bound
    `Cx.zsamp_bd2` at any point with `Re s ≥ −13/8`, `|Im s − T| ≤ 4`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZetaJensen

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `11/10`, the midpoint of the side. -/
def qC : Q := mq 11 * invSucc 9
/-- `5/2`, the left reach of the box. -/
def qL52 : Q := mq 5 * invSucc 1

/-- The centre `11/10 + ih`. -/
abbrev zcS (h : Q) : Cx := ctr qC h
/-- The monic model polynomial at the centre `11/10 + ih` (in `u = s − c`). -/
abbrev zpH (z T : Nat) (h : Q) : List Cx := mon (bpKη z (T + 6)) (gpoly (zcS h) (bpN0 z (T + 6)) (bpD z (T + 6)))

theorem zpH_len (z T : Nat) (h : Q) : (zpH z T h).length = bpD z (T + 6) + 3 + 1 := by
  show (mon _ _).length = _; rw [mon_length, gpoly_length]

theorem zpH_lead (z T : Nat) (h : Q) : Eqv (pcoef (zpH z T h) (bpD z (T + 6) + 3)) (ofR (R.ofQ 1)) := by
  have hm := mon_lead (bpKη z (T + 6)) (gpoly (zcS h) (bpN0 z (T + 6)) (bpD z (T + 6)))
  rw [gpoly_length] at hm; exact hm

/-- **`‖(s − 1)ζ_E(s)‖ ≤ X_L′ + X_m`** at any `s` with `Re s ≥ −13/8`, `|Im s − T| ≤ 4`, `T ≥ 24` (`Cx.zsamp_bd2` for
  any point: `Cx.E_left_T2` if `Re s ≤ −1/16`, `Cx.zetaE_bitsG3` if `Re s ≥ −1/8`). -/
theorem zsamp_s {T : Nat} (h8 : 24 ≤ T) {s : Cx}
    (hu : R.Le (-(R.ofQ q138)) s.re) (him1 : R.Le (R.ofQ (mq T + -mq 4)) s.im) (him2 : R.Le s.im (R.ofQ (mq T + mq 4))) (hS : R.Le (norm (s)) (R.ofQ (mq (T + 6))))
    (hk : R.Le (R.ofQ (invSucc 0)) (norm (s + -ofR (R.ofQ 1)))) {N0 K j : Nat}
    (a : Apart0 (s + -ofR (R.ofQ 1))) (hD : DBound (fun m => emterm (s) (N0 + 1 + m)) K j) :
    R.Le (norm ((s + -ofR (R.ofQ 1)) * zetaE N0 (s) a hD)) (R.ofQ (mq (XL2 T + zXm T))) := by
  have ca := coord_in (abs_seq_le' (s).re 31)
  generalize (s).re.seq 31 = q at ca
  rcases q_split3 q with hq | hq
  · -- left of the strip: the functional equation
    have hre1 : R.Le (R.ofQ (-q13e)) (s).re := R.le_trans (cle (a := -q13e) (b := -q138) (fun _ => rfl)
      (fun _ => rfl) (by unfold q13e q138 Q.Le invSucc mq ofInt; decide)) hu
    have hre2 : R.Le (s).re (R.ofQ (-invSucc 15)) := R.le_trans ca.2 (R.ofQ_le hq)
    exact R.le_trans (E_left_T2 h8 hre1 hre2 him1 him2 a hD) (R.ofQ_le (mq_le_addR _ _))
  · -- the middle: Euler–Maclaurin with `p = 1/8`, `r = 11/4`
    have hu' : R.Le (-(R.ofQ (invSucc 7))) (s).re := R.le_trans (cle (a := -invSucc 7) (b := -invSucc 7)
      (fun _ => rfl) (fun _ => rfl) (Q.le_refl _)) (R.le_trans (R.ofQ_le hq) ca.1)
    have hσm : R.Le (R.ofQ 1 + R.ofQ (invSucc 15) + R.ofQ (mq 11 * invSucc 3)) ((s).re + R.ofQ (mq 4)) :=
      R.le_trans (cle (a := 1 + invSucc 15 + mq 11 * invSucc 3) (b := -invSucc 7 + mq 4) (fun _ => rfl) (fun _ => rfl)
        (by unfold Q.Le invSucc mq ofInt; decide)) (R.add_le_add hu' (R.le_refl _))
    have hsp : R.Le (-(R.ofQ 0)) (s + ofR (R.ofQ 1)).re :=
      R.le_trans (cle (a := -0) (b := -invSucc 7 + 1) (fun _ => rfl) (fun _ => rfl)
        (by unfold Q.Le invSucc; decide)) (R.add_le_add hu' (R.le_refl _))
    have hG := zetaE_bitsG3 (S := T + 6) (k := 0) (j := 15) (a := zma T) (d := zmd T) (K := zmK T) (ch := zmch T)
      (c1 := zmc1 T) (c2 := zmc2 T) (c3 := 0) (p := invSucc 7) (r := mq 11 * invSucc 3) (p3 := 0) hS hk (zma_hN T)
      (by unfold Q.Le invSucc; decide) hu' (by unfold Q.Le invSucc mq ofInt; decide) hσm
      (by unfold Q.Le invSucc mq ofInt zmd; simp only [mul_num, mul_den]; push_cast; omega) (zmK_ok T)
      (by unfold Q.Le invSucc mq ofInt zmch; simp only [mul_num, mul_den]; push_cast; omega)
      (by unfold Q.Le invSucc mq ofInt zmc1; simp only [mul_num, mul_den, add_num, add_den,
        show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega)
      (by unfold Q.Le invSucc mq ofInt zmc2; simp only [mul_num, mul_den]; push_cast; omega)
      (Q.le_refl _) hsp (q0_mul_le _)
    have ez : Eqv (zetaE N0 (s) a hD) (zetaE (2 ^ zma T - 1) (s) ⟨0, hk⟩
        (emtail_bits hS hk (zma_hN T) (by unfold Q.Le invSucc mq ofInt; decide) hσm
          (by unfold Q.Le invSucc mq ofInt zmd; simp only [mul_num, mul_den]; push_cast; omega) (zmK_ok T))) := by
      refine eqv_trans (zetaE_acongr a ⟨0, hk⟩ hD) ?_
      rcases Nat.le_total N0 (2 ^ zma T - 1) with h | h
      · exact zetaE_indep h _ _ _
      · exact eqv_symm (zetaE_indep h _ _ _)
    exact R.le_trans (R.le_of_eqv_of_le (norm_respects (mul_respects (eqv_refl _) ez)) hG) (R.ofQ_le (mq_le_addL _ _))


/-- The samples `R₁ω^j`, `R₁ ≤ 5/2`, lie in the box: `‖R₁ω^j‖ ≤ 4` (`ℓ¹`: `‖v‖² ≤ 2|v|² ≤ 25/2`). -/
theorem norm_Rω {R1 : Q} (hR0 : Q.Le 0 R1) (hR1 : Q.Le R1 qL52) (m jj : Nat) :
    R.Le (norm (ofR (R.ofQ R1) * pow (ωm m) jj)) (R.ofQ (mq 4)) := by
  have h1 := norm_sq_le_two (ofR (R.ofQ R1) * pow (ωm m) jj)
  have e : R.Eqv (normSq (ofR (R.ofQ R1) * pow (ωm m) jj)) (R.ofQ R1 * R.ofQ R1 * R.ofQ 1) :=
    R.eqv_trans (normSq_mul _ _) (R.mul_respects (normSq_ofR _) (normSq_ωpow jj))
  have hRR : R.Le (R.ofQ R1 * R.ofQ R1 * R.ofQ 1) (R.ofQ qL52 * R.ofQ qL52 * R.ofQ 1) :=
    R.mul_le_mul_nonneg (rmul_le2 (R.ofQ_le hR1) (R.ofQ_le hR1) (R.ofQ_le (Q.le_trans hR0 hR1)) (R.ofQ_le hR0))
      (R.ofQ_le (by decide))
  refine R.le_of_sq_le_q (by unfold mq ofInt; decide) (norm_nonneg _) (R.le_trans h1
    (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) (R.le_trans (R.le_of_eqv e) hRR)) ?_))
  exact cle (a := mq 2 * (qL52 * qL52 * 1)) (b := mq 4 * mq 4) (fun _ => rfl) (fun _ => rfl)
    (by unfold qL52 Q.Le mq ofInt invSucc; decide)

theorem re_Rω {R1 : Q} (hR0 : Q.Le 0 R1) (m jj : Nat) : R.Le (-(R.ofQ R1)) (ofR (R.ofQ R1) * pow (ωm m) jj).re := by
  have h1 : R.Le (-(R.ofQ 1)) (pow (ωm m) jj).re := R.le_trans (R.neg_le_neg (ωpow_re_le m jj)) (negabs_le _)
  have h2 := R.mul_le_mul_left' (R.ofQ_le hR0) h1
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans h2 (R.le_of_eqv ?_))
  · exact RE.eqv [] (e1 := .neg (.const R1)) (e2 := .mul (.const R1) (.neg (.const 1))) fun v => by qringc
  · exact RE.eqv [(pow (ωm m) jj).re, (pow (ωm m) jj).im] (e1 := .mul (.const R1) (.var 0))
      (e2 := .add (.mul (.const R1) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) fun v => by qringc

theorem im_Rω {R1 : Q} (hR0 : Q.Le 0 R1) (m jj : Nat) : R.Le (R.abs (ofR (R.ofQ R1) * pow (ωm m) jj).im) (R.ofQ R1) := by
  have e : R.Eqv (ofR (R.ofQ R1) * pow (ωm m) jj).im (R.ofQ R1 * (pow (ωm m) jj).im) :=
    RE.eqv [(pow (ωm m) jj).re, (pow (ωm m) jj).im] (e1 := .add (.mul (.const R1) (.var 1)) (.mul (.const 0) (.var 0)))
      (e2 := .mul (.const R1) (.var 1)) fun v => by qringc
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects e) (R.eqv_trans (R.abs_mul_eqv _ _)
    (R.mul_respects (R.abs_of_nonneg (R.ofQ_le hR0)) (R.eqv_refl _))))) ?_
  exact R.le_trans (R.mul_le_mul_left' (R.ofQ_le hR0) (ωpow_im_le m jj)) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const R1) (.const 1))
    (e2 := .const R1) fun v => by qringc))

section Box
variable {T : Nat} {h : Q} (hT : 24 ≤ T) (hh1 : Q.Le (mq T + -invSucc 3) h) (hh2 : Q.Le h (mq T + invSucc 3))

include hT hh1 in
theorem zh_ge : Q.Le (mq 23) h :=
  Q.le_trans (by unfold Q.Le invSucc mq ofInt; simp only [add_num, add_den, neg_num, neg_den]; push_cast; omega) hh1

include hT hh1 hh2 in
theorem zh_abs : R.Le (R.abs (R.ofQ h)) (R.ofQ (mq T + invSucc 3)) :=
  abs_btw (c := mq T + invSucc 3) (R.ofQ_le hh1) (R.ofQ_le hh2)
    (by unfold Q.Le invSucc mq ofInt; simp only [add_num, add_den, neg_num, neg_den]; push_cast; omega) (Q.le_refl _)

include hT hh1 hh2 in
/-- **The box** `‖v‖ ≤ 4`, `Re v ≥ −5/2` around `11/10 + ih`: the conditions of `Cx.zeta_taylor`. -/
theorem zboxH {v : Cx} (hv : R.Le (norm v) (R.ofQ (mq 4))) (hre : R.Le (-R.ofQ qL52) v.re) :
    R.Le (norm (zcS h + v)) (R.ofQ (mq (T + 6))) ∧ R.Le (R.ofQ (invSucc 0)) (norm (zcS h + v + -ofR (R.ofQ 1))) ∧
    R.Le (R.ofQ 1 + R.ofQ (invSucc 15) + R.ofQ (invSucc 15)) ((zcS h + v).re + R.ofQ (mq 4)) ∧
    R.Le (R.ofQ 1 + R.ofQ (invSucc 15)) ((zcS h + v).re + R.ofQ (mq 4)) := by
  have hS : R.Le (norm (ctr qC h + v)) (R.ofQ (mq (T + 6))) := by
    refine R.le_trans (box_norm hv) (R.le_trans (R.add_le_add (R.add_le_add (R.abs_ofQ_le (c := qC)
      (by unfold qC Q.abs Q.Le mq ofInt invSucc; decide)) (zh_abs hT hh1 hh2)) (R.le_refl _)) ?_)
    refine cle (a := qC + (mq T + invSucc 3) + mq 4) (b := mq (T + 6)) (fun _ => rfl) (fun _ => rfl) ?_
    unfold qC Q.Le; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc]; push_cast; omega
  have hk : R.Le (R.ofQ (invSucc 0)) (norm (ctr qC h + v + -ofR (R.ofQ 1))) :=
    box_im hv (R.le_trans (cle (a := 1 + mq 4) (b := mq 23) (fun _ => rfl) (fun _ => rfl)
      (by unfold Q.Le mq ofInt; decide)) (R.ofQ_le (zh_ge hT hh1)))
  have hre' : R.Le (R.ofQ (qC + -qL52)) (ctr qC h + v).re :=
    R.le_trans (R.le_of_eqv (ofQ_sub' _ _)) (R.add_le_add (R.le_refl _) hre)
  have hσ : R.Le (R.ofQ 1 + R.ofQ (invSucc 15) + R.ofQ (invSucc 15)) ((ctr qC h + v).re + R.ofQ (mq 4)) :=
    R.le_trans (cle (a := 1 + invSucc 15 + invSucc 15) (b := qC + -qL52 + mq 4) (fun _ => rfl) (fun _ => rfl)
      (by unfold qC qL52 Q.Le invSucc mq ofInt; decide)) (R.add_le_add hre' (R.le_refl _))
  have hσ' : R.Le (R.ofQ 1 + R.ofQ (invSucc 15)) ((ctr qC h + v).re + R.ofQ (mq 4)) :=
    R.le_trans (cle (a := 1 + invSucc 15) (b := qC + -qL52 + mq 4) (fun _ => rfl) (fun _ => rfl)
      (by unfold qC qL52 Q.Le invSucc mq ofInt; decide)) (R.add_le_add hre' (R.le_refl _))
  exact ⟨hS, hk, hσ, hσ'⟩

include hT hh1 hh2 in
/-- **The model on a side**: `‖(s − 1)ζ_E(s) − κ p(s − c)‖ ≤ 1/A` on the box, `c = 11/10 + ih`. -/
theorem zmodelH (z : Nat) {u : Cx} (hu : R.Le (norm u) (R.ofQ (mq 4))) (hre : R.Le (-R.ofQ qL52) u.re) :
    R.Le (norm ((zcS h + u + -ofR (R.ofQ 1)) * zetaE (bpN0 z (T + 6)) (zcS h + u) ⟨0, (zboxH hT hh1 hh2 hu hre).2.1⟩
        (emtail_dbound (zboxH hT hh1 hh2 hu hre).1 (zboxH hT hh1 hh2 hu hre).2.1
          (Nat.add_le_add_right (bp_hN0 z (T + 6)) 2) (zboxH hT hh1 hh2 hu hre).2.2.2) +
        -(ofR (R.ofQ (invSucc (bpKη z (T + 6)))) * peval (zpH z T h) u)))
      (R.ofQ (invSucc (bpA z (T + 6) - 1))) := by
  obtain ⟨hS, hk, hσ, -⟩ := zboxH hT hh1 hh2 hu hre
  have hlen : (gpoly (zcS h) (bpN0 z (T + 6)) (bpD z (T + 6))).length = bpD z (T + 6) + 3 := gpoly_length _ _ _
  refine R.le_trans (zeta_taylor (Rr := 4) (D := bpD z (T + 6)) (Kη := bpKη z (T + 6)) (j := 15) (i := 15)
    (cle (a := 0) (b := qC) (fun _ => rfl) (fun _ => rfl) (by unfold qC Q.Le mq ofInt invSucc; decide))
    (cle (a := 0) (b := qC + -1) (fun _ => rfl) (fun _ => rfl) (by unfold qC Q.Le mq ofInt invSucc; decide))
    (cle (a := 0) (b := qC + 1) (fun _ => rfl) (fun _ => rfl) (by unfold qC Q.Le mq ofInt invSucc; decide))
    hu hS hk (Nat.add_le_add_right (bp_hN0 z (T + 6)) 2) hσ (bpk z (T + 6))) ?_
  rw [hlen]
  exact zErr_le (Nat.le_of_eq (bp_hr _ _)) (bp_hD _ _) (bp_hD2 _ _) (bp_hr1 _ _) (bp_hT5 _ _) (bp_hk _ _) (bp_hKη _ _)

include hT hh1 in
/-- **The centre, keeping the height**: `|(c − 1)ζ(c)|² ≥ h²/1152` at `c = 11/10 + ih` (`|ζ(c)| ≥ 1/24` by
  `Cx.zeta_lower` at `Re c = 1 + 1/10`, `|c − 1| ≥ h`). -/
theorem zcentreH {S N0 K j' : Nat} (hS : R.Le (norm (zcS h + ofR (R.ofQ 0))) (R.ofQ (mq S)))
    (hk : R.Le (R.ofQ (invSucc 0)) (norm (zcS h + ofR (R.ofQ 0) + -ofR (R.ofQ 1))))
    (hD : DBound (fun m => emterm (zcS h + ofR (R.ofQ 0)) (N0 + 1 + m)) K j') :
    R.Le (R.ofQ h * R.ofQ h * R.ofQ (invSucc 1151))
      (normSq ((zcS h + ofR (R.ofQ 0) + -ofR (R.ofQ 1)) * zetaE N0 (zcS h + ofR (R.ofQ 0)) ⟨0, hk⟩ hD)) := by
  have hre : R.Eqv (zcS h + ofR (R.ofQ 0)).re (R.ofQ qC) :=
    RE.eqv [] (e1 := .add (.const qC) (.const 0)) (e2 := .const qC) fun v => by qringc
  have h9 : ZHalf 9 (zcS h + ofR (R.ofQ 0)) := R.le_of_le_of_eqv (cle (a := 1 + invSucc 9) (b := qC)
    (fun _ => rfl) (fun _ => rfl) (by unfold qC Q.Le mq ofInt invSucc; decide)) (R.eqv_symm hre)
  have h0 : ZStrip 0 (zcS h + ofR (R.ofQ 0)) := R.le_of_le_of_eqv (cle (a := invSucc 0) (b := qC)
    (fun _ => rfl) (fun _ => rfl) (by unfold qC Q.Le mq ofInt invSucc; decide)) (R.eqv_symm hre)
  have ez : Eqv (zetaE N0 (zcS h + ofR (R.ofQ 0)) ⟨0, hk⟩ hD) (zeta 9 (zcS h + ofR (R.ofQ 0)) h9) :=
    eqv_trans (eqv_symm (zetaE_eqv_zetaC h0 hS ⟨0, hk⟩ hD)) (eqv_symm (zeta_eqv_zetaC h9 h0 hS ⟨0, hk⟩))
  have hz := R.le_of_le_of_eqv (zeta_lower h9) (norm_respects (eqv_symm ez))
  have hz0 := R.ofQ_le (invSucc_nonneg (zK 9))
  have hns : R.Le (R.ofQ (invSucc 1) * (R.ofQ (invSucc (zK 9)) * R.ofQ (invSucc (zK 9))))
      (normSq (zetaE N0 (zcS h + ofR (R.ofQ 0)) ⟨0, hk⟩ hD)) :=
    R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) (rmul_le2 hz hz (R.le_trans hz0 hz) hz0))
      (normSq_ge_half _)
  have hh0 : R.Le (R.ofQ 0) (R.ofQ h) := R.ofQ_le (Q.le_trans (by unfold Q.Le mq ofInt; decide) (zh_ge hT hh1))
  have hc1 : R.Le (R.ofQ h * R.ofQ h) (normSq (zcS h + ofR (R.ofQ 0) + -ofR (R.ofQ 1))) := by
    refine R.le_trans ?_ (im_sq_le _)
    have e : R.Eqv (zcS h + ofR (R.ofQ 0) + -ofR (R.ofQ 1)).im (R.ofQ h) :=
      R.eqv_trans (im_cu1 qC h _) (RE.eqv [] (e1 := .add (.const h) (.const 0)) (e2 := .const h) fun v => by qringc)
    exact R.le_of_eqv (R.mul_respects (R.eqv_symm e) (R.eqv_symm e))
  refine R.le_trans ?_ (R.le_of_le_of_eqv (rmul_le2 hc1 hns (normSq_nonneg _) (R.mul_nonneg (R.ofQ_le (invSucc_nonneg 1))
    (R.mul_self_nonneg _))) (R.eqv_symm (normSq_mul (zcS h + ofR (R.ofQ 0) + -ofR (R.ofQ 1))
      (zetaE N0 (zcS h + ofR (R.ofQ 0)) ⟨0, hk⟩ hD))))
  exact R.le_of_eqv (RE.eqv [R.ofQ h] (e1 := .mul (.mul (.var 0) (.var 0)) (.const (invSucc 1151)))
    (e2 := .mul (.mul (.var 0) (.var 0)) (.mul (.const (invSucc 1)) (.mul (.const (invSucc 23)) (.const (invSucc 23)))))
    fun v => by simp only [RE.ev]; unfold Q.Eqv invSucc; simp only [mul_num, mul_den]; push_cast; ring)

include hT hh1 hh2 in
/-- **The model at the centre**: `|κ p(0)|² ≥ h²/1300` for `A ≥ 26`. -/
theorem zmodelH_c0 (z : Nat) (hA : 26 ≤ bpA z (T + 6)) :
    R.Le (R.ofQ h * R.ofQ h * R.ofQ (invSucc 1299))
      (normSq (ofR (R.ofQ (invSucc (bpKη z (T + 6)))) * peval (zpH z T h) (ofR (R.ofQ 0)))) := by
  have hu0 : R.Le (norm (ofR (R.ofQ 0))) (R.ofQ (mq 4)) :=
    R.le_of_eqv_of_le (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.le_refl _))) (R.ofQ_le (ofInt_nonneg _))
  have hre0 : R.Le (-R.ofQ qL52) (ofR (R.ofQ 0)).re :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const qL52)) (e2 := .const (-qL52)) fun v => Q.eqv_refl _))
      (R.ofQ_le (by unfold qL52 Q.Le mq ofInt invSucc; decide))
  have m := zmodelH hT hh1 hh2 z hu0 hre0
  have hG := zcentreH (S := T + 6) hT hh1 (zboxH hT hh1 hh2 hu0 hre0).1 (zboxH hT hh1 hh2 hu0 hre0).2.1
    (emtail_dbound (zboxH hT hh1 hh2 hu0 hre0).1 (zboxH hT hh1 hh2 hu0 hre0).2.1
      (Nat.add_le_add_right (bp_hN0 z (T + 6)) 2) (zboxH hT hh1 hh2 hu0 hre0).2.2.2)
  generalize (zcS h + ofR (R.ofQ 0) + -ofR (R.ofQ 1)) * zetaE _ _ _ _ = G at m hG
  generalize ofR (R.ofQ (invSucc (bpKη z (T + 6)))) * peval (zpH z T h) (ofR (R.ofQ 0)) = P at m ⊢
  -- `|G − P|² ≤ 1/A² ≤ 1/676`
  have hiA : R.Le (R.ofQ (invSucc (bpA z (T + 6) - 1))) (R.ofQ (invSucc 25)) := R.ofQ_le (invSucc_anti (by omega))
  have hE : R.Le (normSq (G + -P)) (R.ofQ (invSucc 25) * R.ofQ (invSucc 25)) :=
    R.le_trans (normSq_le_norm_sq _) (rmul_le2 (R.le_trans m hiA) (R.le_trans m hiA) (R.ofQ_le (invSucc_nonneg _))
      (norm_nonneg _))
  have hsp := ns_split (α := R.ofQ (invSucc 15)) (R.ofQ_le (invSucc_nonneg 15)) P (G + -P)
  have eG : Eqv (P + (G + -P)) G :=
    ⟨RE.eqv [P.re, G.re] (e1 := .add (.var 0) (.add (.var 1) (.neg (.var 0)))) (e2 := .var 1) fun v => by qringc,
     RE.eqv [P.im, G.im] (e1 := .add (.var 0) (.add (.var 1) (.neg (.var 0)))) (e2 := .var 1) fun v => by qringc⟩
  rw [show normSq (P + (G + -P)) = normSq (P + (G + -P)) from rfl] at hsp
  have hsp' := R.le_of_eqv_of_le (R.mul_respects (R.eqv_refl _) (normSq_respects (eqv_symm eG))) hsp
  generalize normSq G = nG at hG hsp'
  generalize normSq P = nP at hsp' ⊢
  generalize normSq (G + -P) = nE at hE hsp'
  have hH : R.Le (R.ofQ (mq 529)) (R.ofQ h * R.ofQ h) := by
    have h23 : R.Le (R.ofQ (mq 23)) (R.ofQ h) := R.ofQ_le (zh_ge hT hh1)
    exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq 529)) (e2 := .mul (.const (mq 23)) (.const (mq 23)))
      fun v => by simp only [RE.ev]; unfold Q.Eqv mq ofInt; decide)) (rmul_le2 h23 h23 (R.le_trans (R.ofQ_le (by unfold Q.Le mq ofInt; decide)) h23) (R.ofQ_le (by unfold Q.Le mq ofInt; decide)))
  generalize R.ofQ h * R.ofQ h = H at hH hG ⊢
  -- `0 ≤ X₀ + X₁ + X₂ + X₃ + X₄ = (17/256)(nP − y₀H)`
  refine cancel_qmul (q := invSucc 15 * (1 + invSucc 15)) (by unfold invSucc; decide) (R.le_of_sub_nonneg ?_)
  have d0 : Q.Le 0 (invSucc 15 * invSucc 1151 + -(invSucc 15 * (1 + invSucc 15) * invSucc 1299)) := by
    unfold Q.Le invSucc; decide
  have X0 : R.Le (R.ofQ 0) (R.ofQ ((invSucc 15 * invSucc 1151 + -(invSucc 15 * (1 + invSucc 15) * invSucc 1299)) * mq 529 +
      -((1 + invSucc 15) * (invSucc 25 * invSucc 25)))) := R.ofQ_le (by unfold Q.Le mq ofInt invSucc; decide)
  have X1 := R.sub_nonneg (R.mul_le_mul_left' (R.ofQ_le d0) hH)
  have X2 := R.sub_nonneg (R.mul_le_mul_left' (R.add_nn (R.ofQ_le (by decide : Q.Le 0 1)) (R.ofQ_le (invSucc_nonneg 15))) hE)
  have X3 := R.sub_nonneg (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 15)) hG)
  have X4 := R.sub_nonneg hsp'
  refine R.le_of_le_of_eqv (R.add_nn (R.add_nn (R.add_nn (R.add_nn X0 X1) X2) X3) X4) ?_
  exact RE.eqv [H, nP, nE, nG]
    (e1 := .add (.add (.add (.add (.const ((invSucc 15 * invSucc 1151 + -(invSucc 15 * (1 + invSucc 15) * invSucc 1299)) * mq 529 +
      -((1 + invSucc 15) * (invSucc 25 * invSucc 25))))
      (.add (.mul (.const (invSucc 15 * invSucc 1151 + -(invSucc 15 * (1 + invSucc 15) * invSucc 1299))) (.var 0))
        (.neg (.mul (.const (invSucc 15 * invSucc 1151 + -(invSucc 15 * (1 + invSucc 15) * invSucc 1299))) (.const (mq 529))))))
      (.add (.mul (.add (.const 1) (.const (invSucc 15))) (.mul (.const (invSucc 25)) (.const (invSucc 25))))
        (.neg (.mul (.add (.const 1) (.const (invSucc 15))) (.var 2)))))
      (.add (.mul (.const (invSucc 15)) (.var 3)) (.neg (.mul (.const (invSucc 15)) (.mul (.var 0) (.const (invSucc 1151)))))))
      (.add (.add (.mul (.mul (.const (invSucc 15)) (.add (.const 1) (.const (invSucc 15)))) (.var 1))
        (.mul (.add (.const 1) (.const (invSucc 15))) (.var 2))) (.neg (.mul (.const (invSucc 15)) (.var 3)))))
    (e2 := .add (.mul (.const (invSucc 15 * (1 + invSucc 15))) (.var 1))
      (.neg (.mul (.const (invSucc 15 * (1 + invSucc 15))) (.mul (.var 0) (.const (invSucc 1299)))))) fun v => by qrc

include hT hh1 hh2 in
/-- **The samples**: `‖κ p(R₁ω^j)‖ ≤ X_L′ + X_m + 1` for `0 ≤ R₁ ≤ 5/2`, at any precision `z`. -/
theorem zmodelH_up (z : Nat) {R1 : Q} (hR0 : Q.Le 0 R1) (hR1 : Q.Le R1 qL52) (m jj : Nat) :
    R.Le (norm (ofR (R.ofQ (invSucc (bpKη z (T + 6)))) * peval (zpH z T h) (ofR (R.ofQ R1) * pow (ωm m) jj)))
      (R.ofQ (mq (XL2 T + zXm T + 1))) := by
  have hv := norm_Rω hR0 hR1 m jj
  have hre : R.Le (-R.ofQ qL52) (ofR (R.ofQ R1) * pow (ωm m) jj).re :=
    R.le_trans (R.neg_le_neg (R.ofQ_le hR1)) (re_Rω hR0 m jj)
  obtain ⟨hS, hk, hσ, hσ'⟩ := zboxH hT hh1 hh2 hv hre
  have md := zmodelH hT hh1 hh2 z hv hre
  have hu : R.Le (-(R.ofQ q138)) (zcS h + ofR (R.ofQ R1) * pow (ωm m) jj).re :=
    R.le_trans (cle (a := -q138) (b := qC + -qL52) (fun _ => rfl) (fun _ => rfl)
      (by unfold q138 qC qL52 Q.Le mq ofInt invSucc; decide)) (R.add_le_add (R.le_refl _) hre)
  have hi := im_Rω hR0 m jj
  have hi1 : R.Le (-R.ofQ qL52) (ofR (R.ofQ R1) * pow (ωm m) jj).im :=
    R.le_trans (R.neg_le_neg (R.le_trans hi (R.ofQ_le hR1))) (negabs_le _)
  have hi2 : R.Le (ofR (R.ofQ R1) * pow (ωm m) jj).im (R.ofQ qL52) :=
    R.le_trans (R.le_abs_self' _) (R.le_trans hi (R.ofQ_le hR1))
  have him1 : R.Le (R.ofQ (mq T + -mq 4)) (zcS h + ofR (R.ofQ R1) * pow (ωm m) jj).im :=
    R.le_trans (R.ofQ_le (Q.le_trans (by unfold qL52 Q.Le mq ofInt invSucc; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; push_cast; omega :
      Q.Le (mq T + -mq 4) (mq T + -invSucc 3 + -qL52)) (Q.add_le_add hh1 (Q.le_refl _))))
      (R.le_trans (R.le_of_eqv (ofQ_sub' _ _)) (R.add_le_add (R.le_refl _) hi1))
  have him2 : R.Le (zcS h + ofR (R.ofQ R1) * pow (ωm m) jj).im (R.ofQ (mq T + mq 4)) :=
    R.le_trans (R.add_le_add (R.le_refl _) hi2) (R.le_trans (R.le_of_eqv (R.eqv_symm (ofq_add _ _)))
      (R.ofQ_le (Q.le_trans (Q.add_le_add hh2 (Q.le_refl _)) (by unfold qL52 Q.Le mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]; push_cast; omega))))
  have hG := zsamp_s hT hu him1 him2 hS hk ⟨0, hk⟩ (emtail_dbound hS hk (Nat.add_le_add_right (bp_hN0 z (T + 6)) 2) hσ')
  exact R.le_trans (le_add_sub md) (R.le_trans (R.add_le_add hG (R.ofQ_le (invSucc_le_one _)))
    (R.le_of_eqv (R.eqv_symm (mq_succ_eqv _))))

end Box

end Cx

end TDLean.Constructive
