/-
  TDLean.PureReal.CPhaseCert308 -- **H224: a kernel certificate for the phase of the Gamma factor on the critical line, with no axioms at all** (the parts of
  `TDLean.Constructive.CxPhaseCert` the height-308 chain uses).

  Guards: `TDLean/Audit/PureRealWave264.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CZetaCert308
import TDLean.PureReal.CStirPhase308
import TDLean.PureReal.CArctanInv308

set_option Elab.async false


namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

set_option linter.unusedSimpArgs false

namespace C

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

/-- Series length for `cos γ`, `sin γ` at `0 ≤ γ ≤ 2`. -/
abbrev KAT : Nat := 40
def acL (γ : Q) : Q := (cpStep PRC γ KAT).2.1 + -(tm (qn 2) KAT)
def acH (γ : Q) : Q := (cpStep PRC γ KAT).2.2 + tm (qn 2) KAT
def asL (γ : Q) : Q := (spStep PRC γ KAT).2.1 + -(tm (qn 2) KAT)
def asH (γ : Q) : Q := (spStep PRC γ KAT).2.2 + tm (qn 2) KAT
/-- `tan γ ∈ [atL, atH]`. -/
def atL (γ : Q) : Q := encLo (asL γ) (asH γ) (qinvS (acH γ))
def atH (γ : Q) : Q := encHi (asL γ) (asH γ) (qinvS (acL γ))
/-- `|x − tan γ| ≤ aeps`. -/
def aeps (x γ : Q) : Q := Q.abs (x + -atL γ) + Q.abs (atH γ + -x)

/-- The checks: `0 ≤ γ ≤ 2`, `cos γ ≥ 1/(c+1)`, the reciprocals of the `cos` brackets, `sin γ ≥ 0`, and
`|x|, tan γ ≤ M`. -/
abbrev atOK (x γ : Q) (c M : Nat) : Prop :=
  Q.Le 0 γ ∧ Q.Le γ 2 ∧ Q.Le (invSucc c) (acL γ) ∧
  Q.Eqv (acL γ * qinvS (acL γ)) 1 ∧ Q.Le 0 (qinvS (acL γ)) ∧
  Q.Eqv (acH γ * qinvS (acH γ)) 1 ∧ Q.Le 0 (qinvS (acH γ)) ∧ Q.Le 0 (asL γ) ∧
  Q.Le (Q.abs x) (qn M) ∧ Q.Le 0 (atL γ) ∧ Q.Le (atH γ) (qn M) ∧ 1 ≤ M

/-- `1/x ≤ 1/c` for `c ≤ x`. -/
theorem inv_le_q {x : R} (hx : R.PosBound x) {c : Q} {k : Nat} (hX : R.Le (R.ofQ (invSucc k)) x) (hc : R.Le (R.ofQ c) x)
    (h1 : Q.Eqv (c * qinvS c) 1) (h0 : Q.Le 0 (qinvS c)) : R.Le (R.inv x hx) (R.ofQ (qinvS c)) :=
  R.le_cancelS hX (R.le_trans (R.le_of_eqv (R.mul_inv x hx)) (R.le_trans (R.le_of_eqv (R.eqv_trans (R.ofQ_eqv (Q.eqv_symm' h1))
    (ofQ_mul2 _ _))) (R.mul_le_mul_right_r hc (R.ofQ_le h0))))

theorem q_le_inv {x : R} (hx : R.PosBound x) {c : Q} {k : Nat} (hX : R.Le (R.ofQ (invSucc k)) x) (hc : R.Le x (R.ofQ c))
    (h1 : Q.Eqv (c * qinvS c) 1) (h0 : Q.Le 0 (qinvS c)) : R.Le (R.ofQ (qinvS c)) (R.inv x hx) :=
  R.le_cancelS hX (R.le_trans (R.mul_le_mul_right_r hc (R.ofQ_le h0)) (R.le_of_eqv (R.eqv_trans (R.eqv_symm (ofQ_mul2 _ _))
    (R.eqv_trans (R.ofQ_eqv h1) (R.eqv_symm (R.mul_inv x hx))))))

theorem at_c2 (a b : Q) : R.Eqv (R.ofQ (-(a + -b))) (R.ofQ b + -R.ofQ a) :=
  RE.eqv [] (e1 := .const (-(a + -b))) (e2 := .add (.const b) (.neg (.const a))) fun _ => by
    show Q.Eqv (-(a + -b)) (b + -a); pring

theorem le_sum_r (a b : Q) : Q.Le b (Q.abs a + Q.abs b) :=
  Q.le_trans (Q.le_abs_self _) (Q.le_add_of_nonneg_left (Q.abs_nonneg _))

theorem le_sum_l (a b : Q) : Q.Le a (Q.abs a + Q.abs b) :=
  Q.le_trans (Q.le_abs_self _) (Q.le_add_of_nonneg_right (Q.abs_nonneg _))

theorem aeps_r (x γ : Q) : Q.Le (atH γ + -x) (aeps x γ) := le_sum_r _ _

theorem aeps_l (x γ : Q) : Q.Le (x + -atL γ) (aeps x γ) := le_sum_l _ _

theorem at_c1 (a b : Q) : R.Eqv (R.ofQ a + -R.ofQ b) (R.ofQ (a + -b)) :=
  RE.eqv [] (e1 := .add (.const a) (.neg (.const b))) (e2 := .const (a + -b)) fun _ => Q.eqv_refl' _

/-- **`arctan x ∈ [γ − ε, γ + ε]`**, `ε = |x − tan γ|` bracketed (`arctan` is `1`-Lipschitz, `arctan (tan γ) = γ`). -/
theorem atan_near {x γ : Q} {c M : Nat} (h : atOK x γ c M) :
    R.Le (R.ofQ (γ + -aeps x γ)) (R.arctan (R.ofQ x)) ∧ R.Le (R.arctan (R.ofQ x)) (R.ofQ (γ + aeps x γ)) := by
  obtain ⟨h0, h1, hh, e1, i1, e2, i2, hs0, hu, hL0, hH1, hM1⟩ := h
  have hM : Q.Le (Q.abs γ) (qn 2) := Q.le_trans (Q.le_of_eqv (Q.abs_of_nonneg h0)) (Q.le_trans h1 (by decide))
  have hc1 := cos_lo_step h0 hM PRC (K := KAT) (by decide)
  have hc2 := cos_hi_step h0 hM PRC (K := KAT) (by decide)
  have hs1 := sin_lo_step h0 hM PRC (K := KAT) (by decide)
  have hs2 := sin_hi_step h0 hM PRC (K := KAT) (by decide)
  have hX : R.Le (R.ofQ (invSucc c)) (R.cos (R.ofQ γ)) := R.le_trans (R.ofQ_le hh) hc1
  have hpb : R.PosBound (R.cos (R.ofQ γ)) := R.posBound_of_ge c hX
  have hI1 := q_le_inv hpb hX hc2 e2 i2
  have hI2 := inv_le_q hpb hX hc1 e1 i1
  have hT1 : R.Le (R.ofQ (atL γ)) (R.tan (R.ofQ γ) hpb) := lo_enc hs1 hs2 hs0 hI1
  have hT2 : R.Le (R.tan (R.ofQ γ) hpb) (R.ofQ (atH γ)) := hi_enc hs1 hs2 hs0 hI2
  have hd : R.Le (R.abs (R.ofQ x + -R.tan (R.ofQ γ) hpb)) (R.ofQ (aeps x γ)) := by
    refine R.abs_le_of_two ?_ ?_
    · have t1 : R.Le (R.ofQ (-aeps x γ)) (R.ofQ (-(atH γ + -x))) := R.ofQ_le (Q.neg_le_neg' (aeps_r x γ))
      have e : R.Eqv (R.ofQ (-(atH γ + -x))) (R.ofQ x + -R.ofQ (atH γ)) := at_c2 (atH γ) x
      exact R.le_trans t1 (R.le_of_eqv_of_le e (R.add_le_add (R.le_refl _) (R.neg_le_neg hT2)))
    · exact R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg hT1)) (R.le_of_eqv_of_le (at_c1 x (atL γ))
        (R.ofQ_le (aeps_l x γ)))
  have hneg : Q.Le (-(qn M)) 0 := Q.le_trans (Q.neg_le_neg' (Q.ofNat_nonneg M)) (Q.le_of_eqv (by decide : Q.Eqv (-0) 0))
  have htan : R.Le (R.abs (R.tan (R.ofQ γ) hpb)) (R.ofQ (qn M)) :=
    R.abs_le_of_two (R.le_trans (R.ofQ_le (Q.le_trans hneg hL0)) hT1)
      (R.le_trans hT2 (R.ofQ_le hH1))
  have lip := R.arctan_lip hM1 htan (R.abs_ofQ_le hu)
  have hat : R.Eqv (R.arctan (R.tan (R.ofQ γ) hpb)) (R.ofQ γ) := R.arctan_tan (R.abs_ofQ_le hM) hpb
  have one_mul : R.Eqv (R.ofQ 1 * R.abs (R.ofQ x + -R.tan (R.ofQ γ) hpb)) (R.abs (R.ofQ x + -R.tan (R.ofQ γ) hpb)) := by
    generalize R.abs (R.ofQ x + -R.tan (R.ofQ γ) hpb) = A
    exact RE.eqv [A] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by
      show Q.Eqv (1 * v 0) (v 0); generalize v 0 = a; pring
  have key : R.Le (R.abs (R.arctan (R.ofQ x) + -R.ofQ γ)) (R.ofQ (aeps x γ)) :=
    R.le_of_eqv_of_le (R.abs_respects (R.add_respects (R.eqv_refl _) (R.neg_respects (R.eqv_symm hat))))
      (R.le_trans lip (R.le_of_eqv_of_le one_mul hd))
  exact ⟨(R.le_of_abs_sub key).2, (R.le_of_abs_sub key).1⟩


/-! ## The logarithm of `w = ¼ + it/2` -/

/-- `Im log w = arctan(2t) = π/2 − arctan u`, `u = 1/(2t)`. -/
theorem x_re4 (t : Q) :
    Q.Eqv ((qn 2 * t) * (1)) (qn 2 * t) := by pring

theorem x_re5  :
    Q.Eqv (((invSucc 3) + (qn 0)) * (qn 4)) (1) := by pring

theorem x_re6 (t : Q) :
    Q.Eqv ((((invSucc 1) * (t)) + (0)) * (qn 4)) (qn 2 * t) := by pring

theorem wl_im_log (t : Q) :
    R.Eqv (lzk (wLine (R.ofQ t)) (wLine_hd (R.ofQ t)) 0).im (R.arctan (R.ofQ (qn 2 * t))) := by
  have hinv : R.Eqv (R.inv (wk (wLine (R.ofQ t)) 0).re (R.posBound_of_ge _ (re_shift (wLine_hd (R.ofQ t)) 0))) (R.ofQ (qn 4)) :=
    R.inv_unique' (R.mul_inv _ _) (RE.eqv [] (e1 := .mul (.add (.const (invSucc 3)) (.const (qn 0))) (.const (qn 4)))
      (e2 := .const 1) fun v => x_re5 )
  have harg : R.Eqv ((wk (wLine (R.ofQ t)) 0).im * R.inv (wk (wLine (R.ofQ t)) 0).re
      (R.posBound_of_ge _ (re_shift (wLine_hd (R.ofQ t)) 0))) (R.ofQ (qn 2 * t)) :=
    R.eqv_trans (R.mul_respects (R.eqv_refl _) hinv) (RE.eqv []
      (e1 := .mul (.add (.mul (.const (invSucc 1)) (.const t)) (.const 0)) (.const (qn 4))) (e2 := .const (qn 2 * t)) fun v => x_re6 t)
  exact R.arctan_respects harg

/-- `Re log w = ½ log(1/16 + t²/4)`. -/
theorem x_re7 (t : Q) :
    Q.Eqv ((((invSucc 3) + (qn 0)) * ((invSucc 3) + (qn 0))) + ((((invSucc 1) * (t)) + (0)) * (((invSucc 1) * (t)) + (0)))) (invSucc 15 + invSucc 3 * (t * t)) := by pring

theorem wl_re_log {t v : Q} (hv : Q.Eqv (invSucc 15 + invSucc 3 * (t * t)) v) (hv1 : Q.Le (invSucc 0) v) :
    R.Eqv (lzk (wLine (R.ofQ t)) (wLine_hd (R.ofQ t)) 0).re
      (R.ofQ qhalf * R.log (R.ofQ v) (R.posBound_of_ge 0 (R.ofQ_le hv1))) :=
  R.mul_respects (R.eqv_refl _) (R.log_respects _ _ (R.eqv_trans (RE.eqv []
    (e1 := .add (.mul (.add (.const (invSucc 3)) (.const (qn 0))) (.add (.const (invSucc 3)) (.const (qn 0))))
      (.mul (.add (.mul (.const (invSucc 1)) (.const t)) (.const 0)) (.add (.mul (.const (invSucc 1)) (.const t)) (.const 0))))
    (e2 := .const (invSucc 15 + invSucc 3 * (t * t))) fun v => x_re7 t) (R.ofQ_eqv hv)))

/-! ## The phase certificate -/

/-- Data: `log π ∈ [ap, bp]`, `v = 1/16 + t²/4`, `log v ∈ [al, bl]`, `u = 1/(2t)`, `γ ≈ arctan u`, `Y' + 1 ≤ t/2`. -/
structure PhaseD where
  ap : Q
  bp : Q
  v : Q
  al : Q
  bl : Q
  γ : Q
  c : Nat
  M : Nat
  Y' : Nat

/-- The checks of the phase datum: `log π ∈ [ap, bp]`, `v = 1/16 + t²/4`, `log v ∈ [al, bl]`, `γ ≈ arctan (2t)`
(`atOK`), `Y' + 1 ≤ t/2`. -/
abbrev phOK (t : Q) (D : PhaseD) : Prop :=
  expOK D.ap (kE D.ap) = true ∧ Q.Le (expHi D.ap (kE D.ap)) piL ∧ expOK D.bp (kE D.bp) = true ∧
  Q.Le piU (expLo D.bp (kE D.bp)) ∧ Q.Eqv (invSucc 15 + invSucc 3 * (t * t)) D.v ∧ Q.Le (invSucc 0) D.v ∧
  expOK D.al (kE D.al) = true ∧ Q.Le (expHi D.al (kE D.al)) D.v ∧ expOK D.bl (kE D.bl) = true ∧
  Q.Le D.v (expLo D.bl (kE D.bl)) ∧ atOK (qn 2 * t) D.γ D.c D.M ∧ Q.Le (qn (D.Y' + 1)) (invSucc 1 * t)

/-- Interval sum, rounded outwards. -/
abbrev ivAdd (a b : Q × Q) : Q × Q := (rdn PRC (a.1 + b.1), rup PRC (a.2 + b.2))

/-- `arctan(2t) ∈ [γ − ε, γ + ε]`. -/
abbrev phAt (t : Q) (D : PhaseD) : Q × Q := (D.γ + -aeps (qn 2 * t) D.γ, D.γ + aeps (qn 2 * t) D.γ)

/-- The box of `B(t)`: `−(t/2) log π + (¼ − ½) arctan(2t) + (t/2)(½ log v) − t/2 ± rhoBd`. -/
def phBox (t : Q) (D : PhaseD) : Q × Q :=
  ivAdd (ivS (-(invSucc 1 * t)) (D.ap, D.bp))
    (ivAdd (ivAdd (ivAdd (ivS (invSucc 3 + -qhalf) (phAt t D)) (ivS (invSucc 1 * t * qhalf) (D.al, D.bl)))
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
theorem x_re8 (v0 t : Q) :
    Q.Eqv ((-(invSucc 1 * t)) * (v0)) (-(((invSucc 1) * (t)) * (v0))) := by pring

theorem x_re9  :
    Q.Eqv (invSucc 3 + -qhalf) ((invSucc 3) + (-(qhalf))) := by pring

theorem x_re10 (v0 t : Q) :
    Q.Eqv ((invSucc 1 * t * qhalf) * (v0)) (((invSucc 1) * (t)) * ((qhalf) * (v0))) := by pring

theorem x_re11 (t : Q) :
    Q.Eqv (-(invSucc 1 * t)) (-((invSucc 1) * (t))) := by pring

theorem x_re12 (t : Q) :
    Q.Eqv (-((invSucc 1) * (t))) (-(invSucc 1 * t)) := by pring

theorem phase_box {t : Q} (D : PhaseD) (h : phOK t D) :
    R.Le (R.ofQ (phBox t D).1) (phE (R.ofQ t)).im ∧ R.Le (phE (R.ofQ t)).im (R.ofQ (phBox t D).2) := by
  obtain ⟨hp1, hp2, hp3, hp4, hv, hv1, hl1, hl2, hl3, hl4, hat, hY⟩ := h
  -- the pieces
  have hpi : R.Le (R.ofQ D.ap) R.lpi ∧ R.Le R.lpi (R.ofQ D.bp) := ⟨lpi_lo hp1 hp2, lpi_hi hp3 hp4⟩
  have hlog : R.Le (R.ofQ D.al) (R.log (R.ofQ D.v) (R.posBound_of_ge 0 (R.ofQ_le hv1))) ∧
      R.Le (R.log (R.ofQ D.v) (R.posBound_of_ge 0 (R.ofQ_le hv1))) (R.ofQ D.bl) :=
    ⟨log_lo _ hl1 hl2 (R.le_refl _), log_hi _ hl3 (R.le_refl _) hl4⟩
  have hatn := atan_near hat
  have hA : R.Le (R.ofQ (phAt t D).1) (lzk (wLine (R.ofQ t)) (wLine_hd (R.ofQ t)) 0).im ∧
      R.Le (lzk (wLine (R.ofQ t)) (wLine_hd (R.ofQ t)) 0).im (R.ofQ (phAt t D).2) :=
    iv_in_eqv (R.eqv_symm (wl_im_log t)) hatn
  have hrho := rhoA_im_bd (wLine_hd (R.ofQ t)) (Y' := D.Y') (R.le_of_le_of_eqv (R.ofQ_le hY) (ofQ_mul2 _ _))
  have hR : R.Le (R.ofQ (-rhoBd D.Y')) (rhoA (wLine_hd (R.ofQ t))).im ∧ R.Le (rhoA (wLine_hd (R.ofQ t))).im (R.ofQ (rhoBd D.Y')) :=
    ⟨R.neg_le_of_abs_le hrho, R.le_trans (R.le_abs_self' _) hrho⟩
  -- assemble along `phE_im` and `phk0_im`
  refine iv_in_eqv (R.eqv_symm (phE_im (R.ofQ t))) (iv_in_add ?_ (iv_in_add (iv_in_eqv (R.eqv_symm (phk0_im _)) (iv_in_add (iv_in_add ?_ ?_) ?_)) hR))
  · exact iv_in_eqv (RE.eqv [R.lpi] (e1 := .mul (.const (-(invSucc 1 * t))) (.var 0))
      (e2 := .neg (.mul (.mul (.const (invSucc 1)) (.const t)) (.var 0))) fun v => x_re8 (v 0) t) (iv_in_S _ hpi)
  · exact iv_in_eqv (R.mul_respects (RE.eqv [] (e1 := .const (invSucc 3 + -qhalf)) (e2 := .add (.const (invSucc 3)) (.neg (.const qhalf)))
      fun v => x_re9 ) (R.eqv_refl _)) (iv_in_S _ hA)
  · exact iv_in_eqv (R.eqv_trans (RE.eqv [R.log (R.ofQ D.v) (R.posBound_of_ge 0 (R.ofQ_le hv1))]
      (e1 := .mul (.const (invSucc 1 * t * qhalf)) (.var 0))
      (e2 := .mul (.mul (.const (invSucc 1)) (.const t)) (.mul (.const qhalf) (.var 0))) fun v => x_re10 (v 0) t)
      (R.mul_respects (R.eqv_refl _) (R.eqv_symm (wl_re_log hv hv1)))) (iv_in_S _ hlog)
  · exact ⟨R.le_of_eqv (RE.eqv [] (e1 := .const (-(invSucc 1 * t))) (e2 := .neg (.mul (.const (invSucc 1)) (.const t))) fun v => x_re11 t),
      R.le_of_eqv (RE.eqv [] (e1 := .neg (.mul (.const (invSucc 1)) (.const t))) (e2 := .const (-(invSucc 1 * t))) fun v => x_re12 t)⟩

end C

end TDLean.PureReal
