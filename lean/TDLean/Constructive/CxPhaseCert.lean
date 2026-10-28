/-
  TDLean.Constructive.CxPhaseCert -- **a kernel certificate for the phase `B(t) = Im E(t)`** of
  `π^{−w}Γ(w)` on the critical line, `w = ¼ + it/2` (W572): rational bounds `B(t) ∈ [B₁, B₂]` for rational `t`.

  By `Cx.phE_im` and `Cx.phk0_im`, `B(t) = −(t/2) log π + (Re w − ½)·Im log w + Im w·Re log w − Im w + Im ρ(w)`
  with `Im log w = arctan(2t)` and `Re log w = ½ log(1/16 + t²/4)`. The real logarithms are bracketed through
  the exponential enclosures (`Cx.log_lo`, `Cx.log_hi`: `e^a ≤ v ≤ e^b ⇒ a ≤ log v ≤ b`, hence `Cx.lpi_lo`,
  `Cx.lpi_hi` for `log π`); the arctangent through `arctan(2t) = π/2 − arctan(1/(2t))` (`R.arctan_add_inv`) and
  **`|arctan u − γ| ≤ |u − tan γ|`** at a rational `γ` (`Cx.atan_near`: `R.arctan_tan`, `R.arctan_lip` with
  constant `1`, `tan γ` bracketed by the `cos`/`sin` enclosures); `|Im ρ(w)| ≤ rhoBd Y'` is W569. The datum
  `Cx.PhaseD` is checked by `Cx.phOK`, and **`B(t) ∈ phBox`** (`Cx.phase_box`); the width is `2·rhoBd ≈ 0.024` at
  `t = 30`, everything else `≈ 10⁻¹⁵`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZetaBox
import TDLean.Constructive.CxStirPhase

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Logarithm brackets -/

/-- `a ≤ log v` from `e^a ≤ u ≤ v`. -/
theorem log_lo {v : R} (hv : R.PosBound v) {a u : Q} {K : Nat} (h1 : expOK a K = true) (h2 : Q.Le (expHi a K) u)
    (hu : R.Le (R.ofQ u) v) : R.Le (R.ofQ a) (R.log v hv) :=
  R.le_of_exp_le (R.le_of_le_of_eqv (R.le_trans (expEnc_spec h1).2 (R.le_trans (R.ofQ_le h2) hu))
    (R.eqv_symm (R.exp_log v hv)))

/-- `log v ≤ b` from `v ≤ u ≤ e^b`. -/
theorem log_hi {v : R} (hv : R.PosBound v) {b u : Q} {K : Nat} (h1 : expOK b K = true) (hu : R.Le v (R.ofQ u))
    (h2 : Q.Le u (expLo b K)) : R.Le (R.log v hv) (R.ofQ b) :=
  R.le_of_exp_le (R.le_of_eqv_of_le (R.exp_log v hv) (R.le_trans hu (R.le_trans (R.ofQ_le h2) (expEnc_spec h1).1)))

/-- **`log π ∈ [a, b]`.** -/
theorem lpi_lo {a : Q} {K : Nat} (h1 : expOK a K = true) (h2 : Q.Le (expHi a K) piL) : R.Le (R.ofQ a) R.lpi :=
  log_lo R.piPB h1 h2 pi_ge_cert2

theorem lpi_hi {b : Q} {K : Nat} (h1 : expOK b K = true) (h2 : Q.Le piU (expLo b K)) : R.Le R.lpi (R.ofQ b) :=
  log_hi R.piPB h1 pi_le_cert2 h2

/-! ## The arctangent near a rational point -/

/-- Series length for `cos γ`, `sin γ` at `0 ≤ γ ≤ 1`. -/
abbrev KAT : Nat := 30
abbrev acL (γ : Q) : Q := (cpStep PRC γ KAT).2.1 + -(tm (mq 1) KAT)
abbrev acH (γ : Q) : Q := (cpStep PRC γ KAT).2.2 + tm (mq 1) KAT
abbrev asL (γ : Q) : Q := (spStep PRC γ KAT).2.1 + -(tm (mq 1) KAT)
abbrev asH (γ : Q) : Q := (spStep PRC γ KAT).2.2 + tm (mq 1) KAT
/-- `tan γ ∈ [atL, atH]`. -/
abbrev atL (γ : Q) : Q := encLo (asL γ) (asH γ) (qinvS (acH γ))
abbrev atH (γ : Q) : Q := encHi (asL γ) (asH γ) (qinvS (acL γ))
/-- `|u − tan γ| ≤ aeps`. -/
abbrev aeps (u γ : Q) : Q := Q.abs (u + -atL γ) + Q.abs (atH γ + -u)

def atOK (u γ : Q) : Bool :=
  decide (Q.Le 0 γ) && decide (Q.Le γ 1) && decide (Q.Le (invSucc 1) (acL γ)) &&
  decide (Q.Eqv (acL γ * qinvS (acL γ)) 1) && decide (Q.Le 0 (qinvS (acL γ))) &&
  decide (Q.Eqv (acH γ * qinvS (acH γ)) 1) && decide (Q.Le 0 (qinvS (acH γ))) && decide (Q.Le 0 (asL γ)) &&
  decide (Q.Le (Q.abs u) 1) && decide (Q.Le 0 (atL γ)) && decide (Q.Le (atH γ) 1)

/-- `1/x ≤ 1/c` for `c ≤ x`, `c ≥ 1/2`. -/
theorem inv_le_q {x : R} (hx : R.PosBound x) {c : Q} (hX : R.Le (R.ofQ (invSucc 1)) x) (hc : R.Le (R.ofQ c) x)
    (h1 : Q.Eqv (c * qinvS c) 1) (h0 : Q.Le 0 (qinvS c)) : R.Le (R.inv x hx) (R.ofQ (qinvS c)) :=
  R.le_cancel hX (R.le_trans (R.le_of_eqv (R.mul_inv x hx)) (R.le_trans (R.le_of_eqv (R.eqv_trans (R.ofQ_eqv (Q.eqv_symm h1))
    (ofQ_mul2 _ _))) (R.mul_le_mul_nonneg hc (R.ofQ_le h0))))

theorem q_le_inv {x : R} (hx : R.PosBound x) {c : Q} (hX : R.Le (R.ofQ (invSucc 1)) x) (hc : R.Le x (R.ofQ c))
    (h1 : Q.Eqv (c * qinvS c) 1) (h0 : Q.Le 0 (qinvS c)) : R.Le (R.ofQ (qinvS c)) (R.inv x hx) :=
  R.le_cancel hX (R.le_trans (R.mul_le_mul_nonneg hc (R.ofQ_le h0)) (R.le_of_eqv (R.eqv_trans (R.eqv_symm (ofQ_mul2 _ _))
    (R.eqv_trans (R.ofQ_eqv h1) (R.eqv_symm (R.mul_inv x hx))))))

/-- **`arctan u ∈ [γ − ε, γ + ε]`**, `ε = |u − tan γ|` bracketed. -/
theorem atan_near {u γ : Q} (h : atOK u γ = true) :
    R.Le (R.ofQ (γ + -aeps u γ)) (R.arctan (R.ofQ u)) ∧ R.Le (R.arctan (R.ofQ u)) (R.ofQ (γ + aeps u γ)) := by
  simp only [atOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, hh⟩, e1⟩, i1⟩, e2⟩, i2⟩, hs0⟩, hu⟩, hL0⟩, hH1⟩ := h
  have hM : Q.Le (Q.abs γ) (mq 1) := Q.le_trans (Q.le_of_eqv (Q.abs_of_nonneg h0)) h1
  have hc1 := cos_lo_step h0 hM PRC (K := KAT) (by decide)
  have hc2 := cos_hi_step h0 hM PRC (K := KAT) (by decide)
  have hs1 := sin_lo_step h0 hM PRC (K := KAT) (by decide)
  have hs2 := sin_hi_step h0 hM PRC (K := KAT) (by decide)
  have hX : R.Le (R.ofQ (invSucc 1)) (R.cos (R.ofQ γ)) := R.le_trans (R.ofQ_le hh) hc1
  have hpb : R.PosBound (R.cos (R.ofQ γ)) := R.posBound_of_ge 1 hX
  have hI1 := q_le_inv hpb hX hc2 e2 i2
  have hI2 := inv_le_q hpb hX hc1 e1 i1
  have hT1 : R.Le (R.ofQ (atL γ)) (R.tan (R.ofQ γ) hpb) := lo_enc hs1 hs2 hs0 hI1
  have hT2 : R.Le (R.tan (R.ofQ γ) hpb) (R.ofQ (atH γ)) := hi_enc hs1 hs2 hs0 hI2
  -- `|u − tan γ| ≤ ε`
  have hd : R.Le (R.abs (R.ofQ u + -R.tan (R.ofQ γ) hpb)) (R.ofQ (aeps u γ)) := by
    refine R.abs_le_of_both ?_ ?_
    · exact R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg hT1)) (R.le_of_eqv_of_le (RE.eqv []
        (e1 := .add (.const u) (.neg (.const (atL γ)))) (e2 := .const (u + -atL γ)) fun v => by zq)
        (R.ofQ_le (Q.le_trans (Q.le_abs_self _) (Q.le_add_of_nonneg_right (Q.abs_nonneg _)))))
    · exact R.le_trans (R.le_of_eqv_of_le (RE.eqv [R.tan (R.ofQ γ) hpb] (e1 := .neg (.add (.const u) (.neg (.var 0))))
        (e2 := .add (.var 0) (.neg (.const u))) fun v => by zq) (R.add_le_add hT2 (R.le_refl _)))
        (R.le_of_eqv_of_le (RE.eqv [] (e1 := .add (.const (atH γ)) (.neg (.const u))) (e2 := .const (atH γ + -u)) fun v => by zq)
          (R.ofQ_le (Q.le_trans (Q.le_abs_self _) (Q.le_add_of_nonneg_left (Q.abs_nonneg _)))))
  -- `|tan γ| ≤ 1`
  have htan : R.Le (R.abs (R.tan (R.ofQ γ) hpb)) (R.ofQ (mq 1)) :=
    R.abs_le_of_both (R.le_trans hT2 (R.ofQ_le hH1)) (R.le_trans (R.neg_le_neg hT1) (R.le_of_eqv_of_le
      (RE.eqv [] (e1 := .neg (.const (atL γ))) (e2 := .const (-atL γ)) fun v => by zq)
      (R.ofQ_le (Q.le_trans (Q.neg_le_neg' hL0) (by decide)))))
  have lip := R.arctan_lip (M := 1) (by decide) htan (R.abs_ofQ_le hu)
  have hat : R.Eqv (R.arctan (R.tan (R.ofQ γ) hpb)) (R.ofQ γ) :=
    R.arctan_tan (R.le_trans (R.abs_ofQ_le hM) (R.ofQ_le (by decide))) hpb
  have key : R.Le (R.abs (R.arctan (R.ofQ u) + -R.ofQ γ)) (R.ofQ (aeps u γ)) :=
    R.le_of_eqv_of_le (R.abs_respects (R.add_respects (R.eqv_refl _) (R.neg_respects (R.eqv_symm hat))))
      (R.le_trans lip (R.le_of_eqv_of_le (RE.eqv [R.abs (R.ofQ u + -R.tan (R.ofQ γ) hpb)]
        (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by zq) hd))
  exact ⟨(R.le_of_abs_sub key).2, (R.le_of_abs_sub key).1⟩


/-! ## The logarithm of `w = ¼ + it/2` -/

/-- `Im log w = arctan(2t) = π/2 − arctan u`, `u = 1/(2t)`. -/
theorem wl_im_log {t u : Q} (hu : Q.Eqv (mq 2 * t * u) 1) (ht : Q.Le (invSucc 0) (mq 2 * t)) :
    R.Eqv (lzk (wLine (R.ofQ t)) (wLine_hd (R.ofQ t)) 0).im (R.piHalf + -R.arctan (R.ofQ u)) := by
  have ha : R.PosBound (R.ofQ 1) := R.posBound_of_ge 0 (R.ofQ_le (by decide))
  have hb : R.PosBound (R.ofQ (mq 2 * t)) := R.posBound_of_ge 0 (R.ofQ_le ht)
  have hsum := R.arctan_add_inv ha hb
  have e1 : R.Eqv (R.ofQ (mq 2 * t) * R.inv (R.ofQ 1) ha) (R.ofQ (mq 2 * t)) :=
    R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.inv_unique' (R.mul_inv _ ha)
      (RE.eqv [] (e1 := .mul (.const 1) (.const 1)) (e2 := .const 1) fun v => by zq)))
      (RE.eqv [] (e1 := .mul (.const (mq 2 * t)) (.const 1)) (e2 := .const (mq 2 * t)) fun v => by zq)
  have e2 : R.Eqv (R.ofQ 1 * R.inv (R.ofQ (mq 2 * t)) hb) (R.ofQ u) :=
    R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.inv_unique' (R.mul_inv _ hb)
      (R.eqv_trans (R.eqv_symm (ofQ_mul2 _ _)) (R.ofQ_eqv hu))))
      (RE.eqv [] (e1 := .mul (.const 1) (.const u)) (e2 := .const u) fun v => by zq)
  have hsum' : R.Eqv (R.arctan (R.ofQ (mq 2 * t)) + R.arctan (R.ofQ u)) R.piHalf :=
    R.eqv_trans (R.add_respects (R.arctan_respects (R.eqv_symm e1)) (R.arctan_respects (R.eqv_symm e2))) hsum
  -- the argument of the logarithm
  have hinv : R.Eqv (R.inv (wk (wLine (R.ofQ t)) 0).re (R.posBound_of_ge _ (re_shift (wLine_hd (R.ofQ t)) 0))) (R.ofQ (mq 4)) :=
    R.inv_unique' (R.mul_inv _ _) (RE.eqv [] (e1 := .mul (.add (.const (invSucc 3)) (.const (mq 0))) (.const (mq 4)))
      (e2 := .const 1) fun v => by qrh2)
  have harg : R.Eqv ((wk (wLine (R.ofQ t)) 0).im * R.inv (wk (wLine (R.ofQ t)) 0).re
      (R.posBound_of_ge _ (re_shift (wLine_hd (R.ofQ t)) 0))) (R.ofQ (mq 2 * t)) :=
    R.eqv_trans (R.mul_respects (R.eqv_refl _) hinv) (RE.eqv []
      (e1 := .mul (.add (.mul (.const (invSucc 1)) (.const t)) (.const 0)) (.const (mq 4))) (e2 := .const (mq 2 * t)) fun v => by qrh2)
  refine R.eqv_trans (R.arctan_respects harg) ?_
  exact R.eqv_trans (RE.eqv [R.arctan (R.ofQ (mq 2 * t)), R.arctan (R.ofQ u)] (e1 := .var 0)
    (e2 := .add (.add (.var 0) (.var 1)) (.neg (.var 1))) fun v => by zq)
    (R.add_respects hsum' (R.eqv_refl _))

/-- `Re log w = ½ log(1/16 + t²/4)`. -/
theorem wl_re_log {t v : Q} (hv : Q.Eqv (invSucc 15 + invSucc 3 * (t * t)) v) (hv1 : Q.Le (invSucc 0) v) :
    R.Eqv (lzk (wLine (R.ofQ t)) (wLine_hd (R.ofQ t)) 0).re
      (R.ofQ qhalf * R.log (R.ofQ v) (R.posBound_of_ge 0 (R.ofQ_le hv1))) :=
  R.mul_respects (R.eqv_refl _) (R.log_respects _ _ (R.eqv_trans (RE.eqv []
    (e1 := .add (.mul (.add (.const (invSucc 3)) (.const (mq 0))) (.add (.const (invSucc 3)) (.const (mq 0))))
      (.mul (.add (.mul (.const (invSucc 1)) (.const t)) (.const 0)) (.add (.mul (.const (invSucc 1)) (.const t)) (.const 0))))
    (e2 := .const (invSucc 15 + invSucc 3 * (t * t))) fun v => by qrh2) (R.ofQ_eqv hv)))

/-! ## The phase certificate -/

/-- Data: `log π ∈ [ap, bp]`, `v = 1/16 + t²/4`, `log v ∈ [al, bl]`, `u = 1/(2t)`, `γ ≈ arctan u`, `Y' + 1 ≤ t/2`. -/
structure PhaseD where
  ap : Q
  bp : Q
  v : Q
  al : Q
  bl : Q
  u : Q
  γ : Q
  Y' : Nat

def phOK (t : Q) (D : PhaseD) : Bool :=
  expOK D.ap (kE D.ap) && decide (Q.Le (expHi D.ap (kE D.ap)) piL) && expOK D.bp (kE D.bp) && decide (Q.Le piU (expLo D.bp (kE D.bp))) &&
  decide (Q.Eqv (invSucc 15 + invSucc 3 * (t * t)) D.v) && decide (Q.Le (invSucc 0) D.v) &&
  expOK D.al (kE D.al) && decide (Q.Le (expHi D.al (kE D.al)) D.v) && expOK D.bl (kE D.bl) && decide (Q.Le D.v (expLo D.bl (kE D.bl))) &&
  decide (Q.Eqv (mq 2 * t * D.u) 1) && decide (Q.Le (invSucc 0) (mq 2 * t)) && atOK D.u D.γ &&
  decide (Q.Le (mq (D.Y' + 1)) (invSucc 1 * t))

/-- Interval sum, rounded outwards. -/
abbrev ivAdd (a b : Q × Q) : Q × Q := (rdn PRC (a.1 + b.1), rup PRC (a.2 + b.2))

/-- `arctan(2t) ∈ [π/2 − γ − ε, π/2 − γ + ε]`. -/
abbrev phAt (D : PhaseD) : Q × Q := (qpiL2 + -(D.γ + aeps D.u D.γ), qpiU2 + -(D.γ + -aeps D.u D.γ))

/-- The box of `B(t)`: `−(t/2) log π + (¼ − ½) arctan(2t) + (t/2)(½ log v) − t/2 ± rhoBd`. -/
def phBox (t : Q) (D : PhaseD) : Q × Q :=
  ivAdd (ivS (-(invSucc 1 * t)) (D.ap, D.bp))
    (ivAdd (ivAdd (ivAdd (ivS (invSucc 3 + -qhalf) (phAt D)) (ivS (invSucc 1 * t * qhalf) (D.al, D.bl)))
      (-(invSucc 1 * t), -(invSucc 1 * t))) (-rhoBd D.Y', rhoBd D.Y'))

theorem iv_in_add {x y : R} {a b : Q × Q} (hx : R.Le (R.ofQ a.1) x ∧ R.Le x (R.ofQ a.2))
    (hy : R.Le (R.ofQ b.1) y ∧ R.Le y (R.ofQ b.2)) : R.Le (R.ofQ (ivAdd a b).1) (x + y) ∧ R.Le (x + y) (R.ofQ (ivAdd a b).2) :=
  ⟨iv_add_lo hx.1 hy.1, iv_add_hi hx.2 hy.2⟩

theorem iv_in_S {x : R} {i : Q × Q} (c : Q) (hx : R.Le (R.ofQ i.1) x ∧ R.Le x (R.ofQ i.2)) :
    R.Le (R.ofQ (ivS c i).1) (R.ofQ c * x) ∧ R.Le (R.ofQ c * x) (R.ofQ (ivS c i).2) :=
  ⟨ivS_lo hx.1 hx.2, ivS_hi hx.1 hx.2⟩

theorem iv_in_eqv {x y : R} {i : Q × Q} (h : R.Eqv x y) (hx : R.Le (R.ofQ i.1) x ∧ R.Le x (R.ofQ i.2)) :
    R.Le (R.ofQ i.1) y ∧ R.Le y (R.ofQ i.2) :=
  ⟨R.le_of_le_of_eqv hx.1 h, R.le_of_eqv_of_le (R.eqv_symm h) hx.2⟩

/-- **`B(t) ∈ phBox`** for every rational `t` whose phase certificate checks. -/
theorem phase_box {t : Q} (D : PhaseD) (h : phOK t D = true) :
    R.Le (R.ofQ (phBox t D).1) (phE (R.ofQ t)).im ∧ R.Le (phE (R.ofQ t)).im (R.ofQ (phBox t D).2) := by
  simp only [phOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp1, hp2⟩, hp3⟩, hp4⟩, hv⟩, hv1⟩, hl1⟩, hl2⟩, hl3⟩, hl4⟩, hu⟩, ht⟩, hat⟩, hY⟩ := h
  -- the pieces
  have hpi : R.Le (R.ofQ D.ap) R.lpi ∧ R.Le R.lpi (R.ofQ D.bp) := ⟨lpi_lo hp1 hp2, lpi_hi hp3 hp4⟩
  have hlog : R.Le (R.ofQ D.al) (R.log (R.ofQ D.v) (R.posBound_of_ge 0 (R.ofQ_le hv1))) ∧
      R.Le (R.log (R.ofQ D.v) (R.posBound_of_ge 0 (R.ofQ_le hv1))) (R.ofQ D.bl) :=
    ⟨log_lo _ hl1 hl2 (R.le_refl _), log_hi _ hl3 (R.le_refl _) hl4⟩
  have hatn := atan_near hat
  have hA : R.Le (R.ofQ (phAt D).1) (lzk (wLine (R.ofQ t)) (wLine_hd (R.ofQ t)) 0).im ∧
      R.Le (lzk (wLine (R.ofQ t)) (wLine_hd (R.ofQ t)) 0).im (R.ofQ (phAt D).2) :=
    iv_in_eqv (R.eqv_symm (wl_im_log hu ht)) ⟨zx_sub_lo piHalf_ge_cert2 hatn.2, zx_sub_hi piHalf_le_cert2 hatn.1⟩
  have hrho := rhoA_im_bd (wLine_hd (R.ofQ t)) (Y' := D.Y') (R.le_of_le_of_eqv (R.ofQ_le hY) (ofQ_mul2 _ _))
  have hR : R.Le (R.ofQ (-rhoBd D.Y')) (rhoA (wLine_hd (R.ofQ t))).im ∧ R.Le (rhoA (wLine_hd (R.ofQ t))).im (R.ofQ (rhoBd D.Y')) :=
    ⟨R.neg_le_of_abs_le hrho, R.le_trans (R.le_abs_self' _) hrho⟩
  -- assemble along `phE_im` and `phk0_im`
  refine iv_in_eqv (R.eqv_symm (phE_im (R.ofQ t))) (iv_in_add ?_ (iv_in_add (iv_in_eqv (R.eqv_symm (phk0_im _)) (iv_in_add (iv_in_add ?_ ?_) ?_)) hR))
  · exact iv_in_eqv (RE.eqv [R.lpi] (e1 := .mul (.const (-(invSucc 1 * t))) (.var 0))
      (e2 := .neg (.mul (.mul (.const (invSucc 1)) (.const t)) (.var 0))) fun v => by zq) (iv_in_S _ hpi)
  · exact iv_in_eqv (R.mul_respects (RE.eqv [] (e1 := .const (invSucc 3 + -qhalf)) (e2 := .add (.const (invSucc 3)) (.neg (.const qhalf)))
      fun v => by zq) (R.eqv_refl _)) (iv_in_S _ hA)
  · exact iv_in_eqv (R.eqv_trans (RE.eqv [R.log (R.ofQ D.v) (R.posBound_of_ge 0 (R.ofQ_le hv1))]
      (e1 := .mul (.const (invSucc 1 * t * qhalf)) (.var 0))
      (e2 := .mul (.mul (.const (invSucc 1)) (.const t)) (.mul (.const qhalf) (.var 0))) fun v => by zq)
      (R.mul_respects (R.eqv_refl _) (R.eqv_symm (wl_re_log hv hv1)))) (iv_in_S _ hlog)
  · exact ⟨R.le_of_eqv (RE.eqv [] (e1 := .const (-(invSucc 1 * t))) (e2 := .neg (.mul (.const (invSucc 1)) (.const t))) fun v => by zq),
      R.le_of_eqv (RE.eqv [] (e1 := .neg (.mul (.const (invSucc 1)) (.const t))) (e2 := .const (-(invSucc 1 * t))) fun v => by zq)⟩

end Cx

end TDLean.Constructive
