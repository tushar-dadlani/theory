/-
  TDLean.Constructive.CxRSTerm -- **boxes for the terms of the Riemann–Siegel series** (W590, RS6b).

  For `w = ¼ + it/2`, `λₙ = π(n+1)² e^{iφ}` and the ray integral `Tₙ = T_{λₙ}(w)` of `CxRSGam`, rational boxes from
  rational data, each with its kernel-checkable side condition:
  * `λₙ`, `e^{−λₙ}` and `1/λₙ` (`Cx.lam_box`, `Cx.elam_box`, `Cx.invlam_box`), from the `π` brackets, `cos φ`, `sin φ`
    (`cos_near`, `sin_near`) and the exponential of a box (`expBoxN`);
  * **the main term** `λₙ^{−w} Γ(w) = C e^{E − w(Lₙ + iφ)}`, `E = φ(w) + ρ(w)` (`Cx.main_box`): its real part from
    `logGam_re_box` and the brackets of `log π` and `log(n+1)`, its imaginary part from the phase box `phase_box`,
    the constant from `stir_bracket`;
  * **Kummer's chain** for `n` below `√(t/2π)`: `L(w+k) = (1/(w+k))(e^{−λ} + λ L(w+k+1))` (`Lneg_rec`) run down from
    `‖L(w+K)‖ ≤ 48` (`Cx.kum_chain`), and **`Tₙ = C e^{E − w(Lₙ+iφ)} − L(w)`** (`Gam_rot`): `Cx.term_kum`;
  * **the asymptotic chain** for `n` above: `T(w−k) = (1/λ)(e^{−λ} + (w−k−1) T(w−k−1))` (`Tint_rec`) run down from
    `‖T(w−K)‖ ≤ 48 e^{−Re λ}` (`Cx.asy_chain`, `Cx.term_asy`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRSBox
import TDLean.Constructive.CxRSSeries
import TDLean.Constructive.CxStirConst
import TDLean.Core.Ring
import TDLean.Core.SetTac

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- Evaluate a real-expression identity on rationals, whether or not `simp` already closes it. -/
macro "qev" : tactic => `(tactic| (simp only [RE.ev]; first | exact Q.eqv_refl _ | qeq))

/-! ## Rational inverses -/

theorem qinvS_mul {c : Q} (h : 0 < c.num) : Q.Eqv (c * qinvS c) 1 := by
  unfold qinvS; rw [dif_pos h]; unfold Q.Eqv
  simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
  push_cast; rw [Int.toNat_of_nonneg (Int.le_of_lt h)]; iring

theorem qinvS_nonneg (c : Q) : Q.Le 0 (qinvS c) := by
  unfold qinvS; split
  · unfold Q.Le; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; omega
  · exact Q.le_refl _

/-- `1/x ∈ [1/i.2, 1/i.1]` for `x ∈ i`, `x ≥ ½`. -/
theorem inv_in {x : R} (hx : R.PosBound x) {i : Q × Q} (hX : R.Le (R.ofQ (invSucc 1)) x) (hi : InIv x i)
    (h1 : 0 < i.1.num) (h2 : 0 < i.2.num) : InIv (R.inv x hx) (qinvS i.2, qinvS i.1) :=
  ⟨q_le_inv hx hX hi.2 (qinvS_mul h2) (qinvS_nonneg _), inv_le_q hx hX hi.1 (qinvS_mul h1) (qinvS_nonneg _)⟩

/-! ## `π`, `cos φ`, `sin φ`, `λₙ` -/

/-- `π ∈ [piL, piU]`. -/
theorem pi_in : InIv R.pi (piL, piU) := ⟨pi_ge_cert2, pi_le_cert2⟩

/-- The enclosures of `cos φ` and `sin φ` at the rational `φ`. -/
def cφI (φ : Q) : Q × Q :=
  ((cpStep PRC φ KT).2.1 + -(tm (mq MT) KT) + -(CL * (φ + -φ)), (cpStep PRC φ KT).2.2 + tm (mq MT) KT + CL * (φ + -φ))
def sφI (φ : Q) : Q × Q :=
  ((spStep PRC φ KT).2.1 + -(tm (mq MT) KT) + -(CL * (φ + -φ)), (spStep PRC φ KT).2.2 + tm (mq MT) KT + CL * (φ + -φ))

theorem cφI_spec {φ : Q} (h0 : Q.Le 0 φ) (h7 : Q.Le φ (mq MT)) : InIv (R.cos (R.ofQ φ)) (cφI φ) :=
  cos_near h0 (Q.le_refl _) h7 (R.le_refl _) (R.le_refl _)

theorem sφI_spec {φ : Q} (h0 : Q.Le 0 φ) (h7 : Q.Le φ (mq MT)) : InIv (R.sin (R.ofQ φ)) (sφI φ) :=
  sin_near h0 (Q.le_refl _) h7 (R.le_refl _) (R.le_refl _)

/-- `(n+1)²` as an interval. -/
abbrev sqI (n : Nat) : Q × Q := (mq ((n + 1) * (n + 1)), mq ((n + 1) * (n + 1)))

/-- The interval of `π(n+1)²`. -/
def pisqI (n : Nat) : Q × Q := ivMulR (piL, piU) (sqI n)

/-- `Re λₙ ∈ lamRe`, `Im λₙ ∈ lamIm`. -/
def lamRe (φ : Q) (n : Nat) : Q × Q := ivMulR (pisqI n) (cφI φ)
def lamIm (φ : Q) (n : Nat) : Q × Q := ivMulR (pisqI n) (sφI φ)

/-- `(n+1)² = (n+1)·(n+1)` as reals. -/
theorem sq_ofQ (n : Nat) : R.Eqv (R.ofQ (mq ((n + 1) * (n + 1)))) (R.ofQ (mq (n + 1)) * R.ofQ (mq (n + 1))) :=
  R.eqv_trans (R.ofQ_eqv (by unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring))
    (ofQ_mul2 (mq (n + 1)) (mq (n + 1)))

/-- `π(n+1)² ∈ [piL, piU]·(n+1)²`. -/
theorem pisq_in (n : Nat) : InIv (R.pi * (R.ofQ (mq (n + 1)) * R.ofQ (mq (n + 1)))) (pisqI n) :=
  ivMulR_spec pi_in ⟨R.le_of_eqv (sq_ofQ n), R.le_of_eqv (R.eqv_symm (sq_ofQ n))⟩

/-- `1 ≤ (n+1)²`. -/
theorem one_le_sqR (n : Nat) : R.Le (R.ofQ 1) (R.ofQ (mq (n + 1)) * R.ofQ (mq (n + 1))) := by
  have h1 : R.Le (R.ofQ 1) (R.ofQ (mq (n + 1))) := R.ofQ_le (Q.le_of_eqv_of_le (by decide : Q.Eqv (mq 1) 1) (mq_le_of (Nat.succ_pos n)))
  have h0 : R.Le (R.ofQ 0) (R.ofQ 1) := R.ofQ_le (by decide)
  exact R.le_trans (R.le_of_eqv (R.eqv_symm (one_mulR _))) (rmul_le2 h1 h1 (R.le_trans h0 h1) h0)

/-- `2 ≤ π(n+1)²`. -/
theorem pisq_ge_two (n : Nat) : R.Le (R.ofQ (mq 2)) (R.pi * (R.ofQ (mq (n + 1)) * R.ofQ (mq (n + 1)))) := by
  have h0 : R.Le (R.ofQ 0) (R.ofQ 2) := R.ofQ_le (by decide)
  have h1 : R.Le (R.ofQ 0) (R.ofQ 1) := R.ofQ_le (by decide)
  exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq 2)) (e2 := .mul (.const 2) (.const 1)) fun _ => by
    simp only [RE.ev]; decide)) (rmul_le2 R.two_le_pi (one_le_sqR n) (R.le_trans h0 R.two_le_pi) h1)

theorem invSucc_le_mq2 (k : Nat) : Q.Le (invSucc k) (mq 2) :=
  Q.le_trans (invSucc_le_one k) (Q.le_of_eqv_of_le (Q.eqv_symm (by decide : Q.Eqv (mq 1) 1)) (mq_le_of (by decide : 1 ≤ 2)))

def pisq_posBound (n : Nat) : R.PosBound (R.pi * (R.ofQ (mq (n + 1)) * R.ofQ (mq (n + 1)))) :=
  R.posBound_of_ge 0 (R.le_trans (R.ofQ_le (invSucc_le_mq2 0)) (pisq_ge_two n))

/-- **`λₙ ∈ (lamRe, lamIm)`.** -/
theorem lam_box {φ : Q} (h0 : Q.Le 0 φ) (h7 : Q.Le φ (mq MT)) (n : Nat) :
    InZB (lamRS n φ) (lamRe φ n, lamIm φ n) := by
  have hre : InIv (R.exp (R.Lm n) * R.cos (R.ofQ φ)) (lamRe φ n) :=
    iv_in_eqv (R.mul_respects (R.eqv_symm (R.exp_Lm n)) (R.eqv_refl _)) (ivMulR_spec (pisq_in n) (cφI_spec h0 h7))
  have him : InIv (R.exp (R.Lm n) * R.sin (R.ofQ φ)) (lamIm φ n) :=
    iv_in_eqv (R.mul_respects (R.eqv_symm (R.exp_Lm n)) (R.eqv_refl _)) (ivMulR_spec (pisq_in n) (sφI_spec h0 h7))
  exact ⟨hre.1, hre.2, him.1, him.2⟩

/-- **`e^{−λₙ} ∈ expBoxN (−lamRe) lamIm k`.** -/
theorem elam_box {φ : Q} (h0 : Q.Le 0 φ) (h7 : Q.Le φ (mq MT)) (n k : Nat)
    (hk : expBoxOK (ivNegR (lamRe φ n)) (lamIm φ n) k = true) :
    InZB (exp (-lamRS n φ)) (expBoxN (ivNegR (lamRe φ n)) (lamIm φ n) k) := by
  have hl := lam_box h0 h7 n
  refine expBoxN_spec hk (iv_in_negR ⟨hl.1, hl.2.1⟩) ?_
  show InIv (-(-(lamRS n φ).im)) _
  exact iv_in_eqv (RE.eqv [(lamRS n φ).im] (e1 := .var 0) (e2 := .neg (.neg (.var 0))) fun v => by qring) ⟨hl.2.2.1, hl.2.2.2⟩

/-- `1/λₙ = (1/(π(n+1)²)) e^{−iφ}`: the box. -/
def invlamB (φ : Q) (n : Nat) : ZBox :=
  zbMulR ((qinvS (pisqI n).2, qinvS (pisqI n).1), (0, 0)) (cφI φ, ivNegR (sφI φ))

/-- `λₙ e^{−iφ} = π(n+1)²`. -/
theorem lam_mul_conj (φ : Q) (n : Nat) :
    Eqv (lamRS n φ * exp (⟨R.ofQ 0, -R.ofQ φ⟩ : Cx)) (ofR (R.pi * (R.ofQ (mq (n + 1)) * R.ofQ (mq (n + 1))))) := by
  have e1 : Eqv ((⟨R.Lm n, R.ofQ φ⟩ : Cx) + (⟨R.ofQ 0, -R.ofQ φ⟩ : Cx)) (ofR (R.Lm n)) :=
    ⟨R.add_zero0 _, R.add_neg_eqv _⟩
  have e2 : Eqv (exp (ofR (R.Lm n))) (ofR (R.pi * (R.ofQ (mq (n + 1)) * R.ofQ (mq (n + 1))))) :=
    eqv_trans (exp_ofR _) (ofR_respects' (R.exp_Lm n))
  exact eqv_trans (eqv_symm (exp_add _ _)) (eqv_trans (exp_respects e1) e2)

/-- `λₙ · ((1/(π(n+1)²)) e^{−iφ}) = 1`. -/
theorem lam_mul_inv (φ : Q) (n : Nat) :
    Eqv (lamRS n φ * (ofR (R.inv _ (pisq_posBound n)) * exp (⟨R.ofQ 0, -R.ofQ φ⟩ : Cx))) (ofR (R.ofQ 1)) := by
  have e1 := lam_mul_conj φ n
  have e3 : Eqv (ofR (R.pi * (R.ofQ (mq (n + 1)) * R.ofQ (mq (n + 1)))) * ofR (R.inv _ (pisq_posBound n))) (ofR (R.ofQ 1)) :=
    eqv_trans (eqv_symm (ofR_mul' _ _)) (ofR_respects' (R.mul_inv _ _))
  have e4 : Eqv (lamRS n φ * (ofR (R.inv _ (pisq_posBound n)) * exp (⟨R.ofQ 0, -R.ofQ φ⟩ : Cx)))
      ((lamRS n φ * exp (⟨R.ofQ 0, -R.ofQ φ⟩ : Cx)) * ofR (R.inv _ (pisq_posBound n))) :=
    CE.eqv [lamRS n φ, ofR (R.inv _ (pisq_posBound n)), exp (⟨R.ofQ 0, -R.ofQ φ⟩ : Cx)]
      (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.mul (.var 0) (.var 2)) (.var 1))
      (fun v => by cering) (fun v => by cering)
  exact eqv_trans e4 (eqv_trans (mul_respects e1 (eqv_refl _)) e3)

/-- **`1/λₙ ∈ invlamB`.** -/
theorem invlam_box {φ : Q} (h0 : Q.Le 0 φ) (h7 : Q.Le φ (mq MT)) (n : Nat) {Kk : Nat}
    (hlam : R.Le (R.ofQ (invSucc Kk)) (lamRS n φ).re)
    (h1 : 0 < (pisqI n).1.num) (h2 : 0 < (pisqI n).2.num) :
    InZB (inv (lamRS n φ) (apart_of_re hlam)) (invlamB φ n) := by
  have e := inv_unique (mul_inv (lamRS n φ) (apart_of_re hlam)) (lam_mul_inv φ n)
  refine inZB_eqv (eqv_symm e) (inZB_mulR (inZB_ofR ?_) ?_)
  · exact inv_in (pisq_posBound n) (R.le_trans (R.ofQ_le (invSucc_le_mq2 1)) (pisq_ge_two n)) (pisq_in n) h1 h2
  · have hc := cφI_spec h0 h7
    have hs := sφI_spec h0 h7
    have hre : InIv (R.exp (R.ofQ 0) * R.cos (-R.ofQ φ)) (cφI φ) :=
      iv_in_eqv (R.eqv_symm (R.eqv_trans (R.mul_respects R.exp_zero (R.cos_neg _)) (one_mulR _))) hc
    have him : InIv (R.exp (R.ofQ 0) * R.sin (-R.ofQ φ)) (ivNegR (sφI φ)) :=
      iv_in_eqv (R.eqv_symm (R.eqv_trans (R.mul_respects R.exp_zero (R.sin_neg _)) (RE.eqv [R.sin (R.ofQ φ)]
        (e1 := .mul (.const 1) (.neg (.var 0))) (e2 := .neg (.var 0)) fun v => by qringc))) (iv_in_negR hs)
    exact ⟨hre.1, hre.2, him.1, him.2⟩

/-! ## The main term `C e^{E − w(Lₙ + iφ)}` -/

/-- `log π ∈ [ap, bp]` from the phase datum. -/
abbrev lpiI (D : PhaseD) : Q × Q := (D.ap, D.bp)

theorem lpi_in {t : Q} (D : PhaseD) (h : phOK t D = true) : InIv R.lpi (lpiI D) := by
  simp only [phOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp1, hp2⟩, hp3⟩, hp4⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := h
  exact ⟨lpi_lo hp1 hp2, lpi_hi hp3 hp4⟩

/-- `Lₙ = log π + 2 log(n+1)`. -/
def LmI (D : PhaseD) (lI : Q × Q) : Q × Q := ivAdd (lpiI D) (ivS (mq 2) lI)

theorem Lm_in {D : PhaseD} {n : Nat} {lI : Q × Q} (hpi : InIv R.lpi (lpiI D)) (hl : InIv (R.lnat n) lI) :
    InIv (R.Lm n) (LmI D lI) :=
  iv_in_add hpi (iv_in_eqv (RE.eqv [R.lnat n] (e1 := .mul (.const (mq 2)) (.var 0)) (e2 := .add (.var 0) (.var 0))
    fun v => by qev) (iv_in_S _ hl))

/-- The exponent of the main term: `Re = Re E − ¼Lₙ + (t/2)φ`, `Im = Im E − φ/4 − (t/2)Lₙ`. -/
def mReI (t φ : Q) (D : PhaseD) (lI : Q × Q) : Q × Q :=
  ivAdd (ivAdd (phReBox t D) (ivS (-(invSucc 3)) (LmI D lI))) (invSucc 1 * t * φ, invSucc 1 * t * φ)
def mImI (t φ : Q) (D : PhaseD) (lI : Q × Q) : Q × Q :=
  ivAdd (ivAdd (phBox t D) (ivS (invSucc 1 * t) (lpiI D)))
    (ivNegR (ivAdd (invSucc 3 * φ, invSucc 3 * φ) (ivS (invSucc 1 * t) (LmI D lI))))

/-- `φ(w)` and `ρ(w)` at `w = ¼ + it/2`. -/
abbrev PHk (t : Q) : Cx := phk (wLine (R.ofQ t)) (wLine_hd (R.ofQ t)) 0
abbrev RHO (t : Q) : Cx := rhoA (wLine_hd (R.ofQ t))

/-- The exponent of the main term, `E − w(Lₙ + iφ)` with `E = φ(w) + ρ(w)`. -/
abbrev mExp (t : Q) (n : Nat) (φ : Q) : Cx := PHk t + RHO t + -(wLine (R.ofQ t) * (⟨R.Lm n, R.ofQ φ⟩ : Cx))

theorem mexp_re {t φ : Q} (D : PhaseD) (hD : phOK t D = true) {n : Nat} {lI : Q × Q} (hl : InIv (R.lnat n) lI) :
    InIv (mExp t n φ).re (mReI t φ D lI) := by
  have hE : InIv ((PHk t).re + (RHO t).re) (phReBox t D) := logGam_re_box D hD
  have hL := Lm_in (lpi_in D hD) hl
  have e : R.Eqv (mExp t n φ).re (((PHk t).re + (RHO t).re) + R.ofQ (-(invSucc 3)) * R.Lm n + R.ofQ (invSucc 1 * t * φ)) := by
    show R.Eqv (((PHk t).re + (RHO t).re) + -(R.ofQ (invSucc 3) * R.Lm n + -(R.ofQ (invSucc 1) * R.ofQ t * R.ofQ φ))) _
    exact RE.eqv [(PHk t).re + (RHO t).re, R.Lm n] (e1 := .add (.var 0) (.neg (.add (.mul (.const (invSucc 3)) (.var 1))
      (.neg (.mul (.mul (.const (invSucc 1)) (.const t)) (.const φ))))))
      (e2 := .add (.add (.var 0) (.mul (.const (-(invSucc 3))) (.var 1))) (.const (invSucc 1 * t * φ))) fun v => by qev
  exact iv_in_eqv (R.eqv_symm e) (iv_in_add (iv_in_add hE (iv_in_S _ hL)) ⟨R.le_refl _, R.le_refl _⟩)

theorem mexp_im {t φ : Q} (D : PhaseD) (hD : phOK t D = true) {n : Nat} {lI : Q × Q} (hl : InIv (R.lnat n) lI) :
    InIv (mExp t n φ).im (mImI t φ D lI) := by
  have hB := phase_box D hD
  have hpi := lpi_in D hD
  have hL := Lm_in hpi hl
  -- `Im E = B(t) + (t/2) log π`
  have eE : R.Eqv ((phE (R.ofQ t)).im + R.ofQ (invSucc 1 * t) * R.lpi) ((PHk t).im + (RHO t).im) := by
    have h1 := phE_im (R.ofQ t)
    have h2 : R.Eqv ((-(R.ofQ (invSucc 1) * R.ofQ t * R.lpi) + ((PHk t).im + (RHO t).im)) + R.ofQ (invSucc 1 * t) * R.lpi)
        ((PHk t).im + (RHO t).im) :=
      RE.eqv [R.lpi, (PHk t).im + (RHO t).im] (e1 := .add (.add (.neg (.mul (.mul (.const (invSucc 1)) (.const t)) (.var 0))) (.var 1))
        (.mul (.const (invSucc 1 * t)) (.var 0))) (e2 := .var 1) fun v => by qev
    exact R.eqv_trans (R.add_respects h1 (R.eqv_refl _)) h2
  have eX : R.Eqv (R.ofQ (invSucc 3) * R.ofQ φ + R.ofQ (invSucc 1) * R.ofQ t * R.Lm n)
      (R.ofQ (invSucc 3 * φ) + R.ofQ (invSucc 1 * t) * R.Lm n) :=
    RE.eqv [R.Lm n] (e1 := .add (.mul (.const (invSucc 3)) (.const φ)) (.mul (.mul (.const (invSucc 1)) (.const t)) (.var 0)))
      (e2 := .add (.const (invSucc 3 * φ)) (.mul (.const (invSucc 1 * t)) (.var 0))) fun v => by qev
  have e : R.Eqv (mExp t n φ).im (((phE (R.ofQ t)).im + R.ofQ (invSucc 1 * t) * R.lpi) +
      -(R.ofQ (invSucc 3 * φ) + R.ofQ (invSucc 1 * t) * R.Lm n)) := by
    show R.Eqv (((PHk t).im + (RHO t).im) + -(R.ofQ (invSucc 3) * R.ofQ φ + R.ofQ (invSucc 1) * R.ofQ t * R.Lm n)) _
    exact R.add_respects (R.eqv_symm eE) (R.neg_respects eX)
  exact iv_in_eqv (R.eqv_symm e) (iv_in_add (iv_in_add hB (iv_in_S _ hpi)) (iv_in_negR (iv_in_add ⟨R.le_refl _, R.le_refl _⟩ (iv_in_S _ hL))))

/-- The box of the main term `C e^{E − w(Lₙ+iφ)}`: `neg` says that the imaginary part of the exponent is nonpositive. -/
def mainB (t φ : Q) (D : PhaseD) (cI lI : Q × Q) (neg : Bool) (k : Nat) : ZBox :=
  zbMulR (cI, (0, 0)) (expBoxS neg (mReI t φ D lI) (if neg then ivNegR (mImI t φ D lI) else mImI t φ D lI) k)

/-- **The main term lies in `mainB`.** -/
theorem main_box {t φ : Q} (D : PhaseD) (hD : phOK t D = true) {cI : Q × Q} (hC : InIv cStir cI) {n : Nat} {lI : Q × Q}
    (hl : InIv (R.lnat n) lI) (neg : Bool) (k : Nat)
    (hk : expBoxOK (mReI t φ D lI) (if neg then ivNegR (mImI t φ D lI) else mImI t φ D lI) k = true) :
    InZB (ofR cStir * exp (mExp t n φ)) (mainB t φ D cI lI neg k) := by
  refine inZB_mulR (inZB_ofR hC) (expBoxS_spec hk (mexp_re D hD hl) ?_)
  cases neg with
  | true => exact iv_in_negR (mexp_im D hD hl)
  | false => exact mexp_im D hD hl

/-! ## The term as main term minus the left integral -/

theorem tml_alg (T L M : Cx) (h : Eqv (T + L) M) : Eqv T (M + -L) :=
  eqv_trans (CE.eqv [T, L] (e1 := .var 0) (e2 := .add (.add (.var 0) (.var 1)) (.neg (.var 1))) (fun v => by cering)
    (fun v => by cering)) (add_respects h (eqv_refl _))

/-- **`Tₙ(w) = C e^{E − w(Lₙ+iφ)} − L(w)`.** -/
theorem Tint_main {t φ : Q} {Kk : Nat} (hc : CosLow φ Kk) (hφ : Q.Lt 0 φ) {Bb : Nat} (hbB : Q.Le φ (mq Bb)) (n : Nat) :
    Eqv (Tint (wLine (R.ofQ t)) (lamRS n φ) (norm_le_cxM _) (lamRS_re_ge hc hφ n))
      (ofR cStir * exp (mExp t n φ) + -Lneg (wLine (R.ofQ t)) (lamRS n φ) (wLine_hd (R.ofQ t)) (lamRS_re_ge hc hφ n)) := by
  have hG := Gam_rot (wLine_hd (R.ofQ t)) (norm_le_cxM (wLine (R.ofQ t))) hc hφ hbB (R.Lm_nonneg n) (R.Lm_le_pow n)
  have hs := stirling_all (j := 1) (wLine_hd (R.ofQ t)) (norm_le_cxM (wLine (R.ofQ t)))
  iset a := wLine (R.ofQ t) * (⟨R.Lm n, R.ofQ φ⟩ : Cx) with ha
  have e1 : Eqv (Tint (wLine (R.ofQ t)) (lamRS n φ) (norm_le_cxM _) (lamRS_re_ge hc hφ n) +
      Lneg (wLine (R.ofQ t)) (lamRS n φ) (wLine_hd (R.ofQ t)) (lamRS_re_ge hc hφ n)) (exp (-a) * (stirC * exp (PHk t + RHO t))) :=
    eqv_trans (eqv_symm (expneg_cancel _ _)) (mul_respects (eqv_refl _) (eqv_trans hG hs))
  have e2 : Eqv (exp (-a) * (stirC * exp (PHk t + RHO t))) (ofR cStir * exp (mExp t n φ)) :=
    eqv_trans (mul_respects (eqv_refl _) (mul_respects stirC_real (eqv_refl _)))
      (eqv_trans (CE.eqv [exp (-a), ofR cStir, exp (PHk t + RHO t)] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
        (e2 := .mul (.var 1) (.mul (.var 2) (.var 0))) (fun v => by cering) (fun v => by cering))
        (mul_respects (eqv_refl _) (eqv_symm (exp_add _ _))))
  exact tml_alg _ _ _ (eqv_trans e1 e2)

/-! ## Kummer's chain -/

theorem Lneg_resp {v v' lam : Cx} (e : Eqv v v') {j j' Kk : Nat} (hv : ZStrip j v) (hv' : ZStrip j' v')
    (hlam : R.Le (R.ofQ (invSucc Kk)) lam.re) : Eqv (Lneg v lam hv hlam) (Lneg v' lam hv' hlam) :=
  HInt_congr _ _ _ _ fun _ => exp_respects (add_respects (mul_respects e (eqv_refl _)) (eqv_refl _))

/-- `w + k` as a rational complex number. -/
abbrev wkq (t : Q) (k : Nat) : CQ := (invSucc 3 + mq k, invSucc 1 * t)

theorem wk_cq (t : Q) (k : Nat) : Eqv (wk (wLine (R.ofQ t)) k) (cqc (wkq t k)) :=
  ⟨R.ofQ_add, R.eqv_trans (R.add_zero0 _) (R.eqv_symm (ofQ_mul2 _ _))⟩

/-- The box recursion: `kumStep bl bel iw K m` boxes `L(w + (K − m))`, from `‖L(w+K)‖ ≤ 48`. -/
def kumStep (bl bel : ZBox) (iw : Nat → CQ) (K : Nat) : Nat → ZBox
  | 0 => ((-(mq 48), mq 48), (-(mq 48), mq 48))
  | m + 1 => zbMulC (iw (K - (m + 1))) (zbAdd bel (zbMulR bl (kumStep bl bel iw K m)))

theorem wk_re_ge_one {t : Q} {K : Nat} (hK : 1 ≤ K) : R.Le (R.ofQ 1) (wk (wLine (R.ofQ t)) K).re := by
  show R.Le (R.ofQ 1) (R.ofQ (invSucc 3) + R.ofQ (mq K))
  exact R.le_trans (R.ofQ_le (Q.le_of_eqv_of_le (by decide : Q.Eqv (mq 1) 1) (mq_le_of hK)))
    (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq K)) (e2 := .add (.const 0) (.const (mq K))) fun _ => by qrh2))
      (R.add_le_add (R.ofQ_le (invSucc_nonneg _)) (R.le_refl _)))

theorem zstrip_succ {t : Q} (k : Nat) : ZStrip 3 (wk (wLine (R.ofQ t)) k + ofR (R.ofQ 1)) :=
  R.le_of_le_of_eqv (re_shift (wLine_hd (R.ofQ t)) (k + 1)) (wk_succ _ k).1

/-- **Kummer's chain**: with `L(w+K) ∈ [−48, 48]²` and `L(w+k) = (1/(w+k))(e^{−λ} + λ L(w+k+1))`, the boxes
  `kumStep` contain `L(w + (K − m))`. -/
theorem kum_chain {t φ : Q} {Kk : Nat} (hc : CosLow φ Kk) (hφ : Q.Lt 0 φ) (n : Nat) {bl bel : ZBox} {iw : Nat → CQ} {K : Nat}
    (hK : 1 ≤ K) (hbl : InZB (lamRS n φ) bl) (hbel : InZB (exp (-lamRS n φ)) bel)
    (hiw : ∀ k, k < K → Eqv (cqc (iw k) * cqc (wkq t k)) (ofR (R.ofQ 1))) :
    ∀ m k, k + m = K →
      InZB (Lneg (wk (wLine (R.ofQ t)) k) (lamRS n φ) (re_shift (wLine_hd (R.ofQ t)) k) (lamRS_re_ge hc hφ n))
        (kumStep bl bel iw K m)
  | 0, k, hk => by
    have hkK : k = K := by omega
    subst hkK
    exact inZB_of_norm (Lneg_bd _ _ (wk_re_ge_one hK))
  | m + 1, k, hk => by
    have ih := kum_chain hc hφ n hK hbl hbel hiw m (k + 1) (by omega)
    have hrec := Lneg_rec (re_shift (wLine_hd (R.ofQ t)) k) (zstrip_succ k) (lamRS_re_ge hc hφ n)
    have hnext := Lneg_resp (eqv_symm (wk_succ (wLine (R.ofQ t)) k)) (zstrip_succ k) (re_shift (wLine_hd (R.ofQ t)) (k + 1))
      (lamRS_re_ge hc hφ n)
    have hsum : InZB (exp (-lamRS n φ) + lamRS n φ * Lneg (wk (wLine (R.ofQ t)) k + ofR (R.ofQ 1)) (lamRS n φ) (zstrip_succ k)
        (lamRS_re_ge hc hφ n)) (zbAdd bel (zbMulR bl (kumStep bl bel iw K m))) :=
      inZB_add hbel (inZB_mulR hbl (inZB_eqv (eqv_symm hnext) ih))
    have hone := hiw k (by omega)
    have e : Eqv (Lneg (wk (wLine (R.ofQ t)) k) (lamRS n φ) (re_shift (wLine_hd (R.ofQ t)) k) (lamRS_re_ge hc hφ n))
        (cqc (iw k) * (exp (-lamRS n φ) + lamRS n φ * Lneg (wk (wLine (R.ofQ t)) k + ofR (R.ofQ 1)) (lamRS n φ) (zstrip_succ k)
          (lamRS_re_ge hc hφ n))) := by
      refine eqv_trans (eqv_symm (one_mul_eqv' _)) (eqv_trans (mul_respects (eqv_symm hone) (eqv_refl _)) ?_)
      refine eqv_trans (mul_respects (mul_respects (eqv_refl _) (eqv_symm (wk_cq t k))) (eqv_refl _)) ?_
      exact eqv_trans (mul_assoc _ _ _) (mul_respects (eqv_refl _) hrec)
    have hidx : K - (m + 1) = k := by omega
    show InZB _ (zbMulC (iw (K - (m + 1))) (zbAdd bel (zbMulR bl (kumStep bl bel iw K m))))
    rw [hidx]
    exact inZB_eqv (eqv_symm e) (inZB_mulC _ hsum)

/-- **The term by Kummer's chain**: `Tₙ ∈ mainB − kumStep K`. -/
theorem term_kum {t φ : Q} {Kk : Nat} (hc : CosLow φ Kk) (hφ : Q.Lt 0 φ) {Bb : Nat} (hbB : Q.Le φ (mq Bb)) (D : PhaseD)
    (hD : phOK t D = true) {cI : Q × Q} (hC : InIv cStir cI) {n : Nat} {lI : Q × Q} (hl : InIv (R.lnat n) lI) (neg : Bool)
    (kM : Nat) (hkM : expBoxOK (mReI t φ D lI) (if neg then ivNegR (mImI t φ D lI) else mImI t φ D lI) kM = true)
    {bl bel : ZBox} {iw : Nat → CQ} {K : Nat} (hK : 1 ≤ K) (hbl : InZB (lamRS n φ) bl) (hbel : InZB (exp (-lamRS n φ)) bel)
    (hiw : ∀ k, k < K → Eqv (cqc (iw k) * cqc (wkq t k)) (ofR (R.ofQ 1))) :
    InZB (Tint (wLine (R.ofQ t)) (lamRS n φ) (norm_le_cxM _) (lamRS_re_ge hc hφ n))
      (zbAdd (mainB t φ D cI lI neg kM) (zbNeg (kumStep bl bel iw K K))) := by
  have hL := kum_chain hc hφ n hK hbl hbel hiw K 0 (by omega)
  have hL' : InZB (Lneg (wLine (R.ofQ t)) (lamRS n φ) (wLine_hd (R.ofQ t)) (lamRS_re_ge hc hφ n)) (kumStep bl bel iw K K) :=
    inZB_eqv (Lneg_resp (wk_zero _) _ _ _) hL
  exact inZB_eqv (eqv_symm (Tint_main hc hφ hbB n)) (inZB_add (main_box D hD hC hl neg kM hkM) (inZB_neg hL'))

/-! ## The asymptotic chain -/

/-- `w − k` as a rational complex number. -/
abbrev wmq (t : Q) (k : Nat) : CQ := (invSucc 3 + -mq k, invSucc 1 * t)

/-- `w − k`. -/
abbrev wm (w : Cx) (k : Nat) : Cx := w + -ofR (R.ofQ (mq k))

theorem wm_succ (t : Q) (k : Nat) : Eqv (wm (wLine (R.ofQ t)) k + -ofR (R.ofQ 1)) (cqc (wmq t (k + 1))) :=
  ⟨RE.eqv [] (e1 := .add (.add (.const (invSucc 3)) (.neg (.const (mq k)))) (.neg (.const 1)))
      (e2 := .const (invSucc 3 + -mq (k + 1))) fun _ => by qev,
   RE.eqv [R.ofQ t] (e1 := .add (.add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.const 0))) (.neg (.const 0)))
      (e2 := .mul (.const (invSucc 1)) (.var 0)) fun v => by qringc⟩

theorem wm_succ' (t : Q) (k : Nat) : Eqv (wm (wLine (R.ofQ t)) (k + 1)) (cqc (wmq t (k + 1))) :=
  ⟨RE.eqv [] (e1 := .add (.const (invSucc 3)) (.neg (.const (mq (k + 1))))) (e2 := .const (invSucc 3 + -mq (k + 1)))
      fun _ => Q.eqv_refl _,
   RE.eqv [R.ofQ t] (e1 := .add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.const 0))) (e2 := .mul (.const (invSucc 1)) (.var 0))
     fun v => by qringc⟩

theorem wm_zero (t : Q) : Eqv (wm (wLine (R.ofQ t)) 0) (wLine (R.ofQ t)) :=
  ⟨RE.eqv [] (e1 := .add (.const (invSucc 3)) (.neg (.const (mq 0)))) (e2 := .const (invSucc 3)) fun _ => by qrh2,
   RE.eqv [R.ofQ t] (e1 := .add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.const 0))) (e2 := .mul (.const (invSucc 1)) (.var 0))
     fun v => by qringc⟩

/-- `Re(w − K) ≤ −1` for `K ≥ 2`. -/
theorem wm_re_le {t : Q} {K : Nat} (hK : 2 ≤ K) : R.Le (wm (wLine (R.ofQ t)) K).re (-R.ofQ 1) := by
  show R.Le (R.ofQ (invSucc 3) + -R.ofQ (mq K)) _
  have h : Q.Le (invSucc 3 + -mq K) (-1) := by
    unfold Q.Le invSucc mq ofInt; simp only [add_num, add_den, neg_num, neg_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; push_cast; omega
  exact R.le_of_eqv_of_le (R.eqv_symm (ofQ_sub_eqv _ _)) (R.le_of_le_of_eqv (R.ofQ_le h) (R.eqv_symm (ofQ_neg_eqv 1)))

/-- The box recursion: `asyStep … m` boxes `T(w − (K − m))`, from `‖T(w−K)‖ ≤ e`. -/
def asyStep (bl bel binv : ZBox) (t : Q) (K : Nat) (e : Q) : Nat → ZBox
  | 0 => ((-e, e), (-e, e))
  | m + 1 => zbMulR binv (zbAdd bel (zbMulC (wmq t (K - m)) (asyStep bl bel binv t K e m)))

/-- **The asymptotic chain.** -/
theorem asy_chain {t φ : Q} {Kk : Nat} (hc : CosLow φ Kk) (hφ : Q.Lt 0 φ) (n : Nat) {bl bel binv : ZBox} {K : Nat} {e : Q}
    (hK : 2 ≤ K) (hbl : InZB (lamRS n φ) bl) (hbel : InZB (exp (-lamRS n φ)) bel)
    (hbinv : InZB (inv (lamRS n φ) (apart_of_re (lamRS_re_ge hc hφ n))) binv)
    (he : R.Le (R.ofQ (mq 48) * R.exp (-(lamRS n φ).re)) (R.ofQ e)) :
    ∀ m k, k + m = K →
      InZB (Tint (wm (wLine (R.ofQ t)) k) (lamRS n φ) (norm_le_cxM _) (lamRS_re_ge hc hφ n)) (asyStep bl bel binv t K e m)
  | 0, k, hk => by
    have hkK : k = K := by omega
    subst hkK
    exact inZB_of_norm (R.le_trans (Tint_bd _ _ (wm_re_le hK)) he)
  | m + 1, k, hk => by
    have ih := asy_chain (t := t) hc hφ n hK hbl hbel hbinv he m (k + 1) (by omega)
    have hrec := Tint_rec (norm_le_cxM (wm (wLine (R.ofQ t)) k)) (norm_le_cxM (wm (wLine (R.ofQ t)) k + -ofR (R.ofQ 1)))
      (lamRS_re_ge hc hφ n)
    have hnext := Tint_resp (wm_succ t k) (eqv_refl (lamRS n φ)) (norm_le_cxM _) (norm_le_cxM (cqc (wmq t (k + 1))))
      (lamRS_re_ge hc hφ n) (lamRS_re_ge hc hφ n)
    have hnext' : Eqv (Tint (cqc (wmq t (k + 1))) (lamRS n φ) (norm_le_cxM _) (lamRS_re_ge hc hφ n))
        (Tint (wm (wLine (R.ofQ t)) (k + 1)) (lamRS n φ) (norm_le_cxM _) (lamRS_re_ge hc hφ n)) :=
      Tint_resp (eqv_symm (wm_succ' t k)) (eqv_refl _) _ _ _ _
    have hsum : InZB (exp (-lamRS n φ) + (wm (wLine (R.ofQ t)) k + -ofR (R.ofQ 1)) *
        Tint (wm (wLine (R.ofQ t)) k + -ofR (R.ofQ 1)) (lamRS n φ) (norm_le_cxM _) (lamRS_re_ge hc hφ n))
        (zbAdd bel (zbMulC (wmq t (k + 1)) (asyStep bl bel binv t K e m))) :=
      inZB_add hbel (inZB_eqv (mul_respects (eqv_symm (wm_succ t k)) (eqv_symm (eqv_trans hnext hnext')))
        (inZB_mulC _ ih))
    have hone : Eqv (inv (lamRS n φ) (apart_of_re (lamRS_re_ge hc hφ n)) * lamRS n φ) (ofR (R.ofQ 1)) :=
      eqv_trans (mul_comm _ _) (mul_inv _ _)
    have e2 : Eqv (Tint (wm (wLine (R.ofQ t)) k) (lamRS n φ) (norm_le_cxM _) (lamRS_re_ge hc hφ n))
        (inv (lamRS n φ) (apart_of_re (lamRS_re_ge hc hφ n)) * (exp (-lamRS n φ) + (wm (wLine (R.ofQ t)) k + -ofR (R.ofQ 1)) *
          Tint (wm (wLine (R.ofQ t)) k + -ofR (R.ofQ 1)) (lamRS n φ) (norm_le_cxM _) (lamRS_re_ge hc hφ n))) := by
      refine eqv_trans (eqv_symm (one_mul_eqv' _)) (eqv_trans (mul_respects (eqv_symm hone) (eqv_refl _)) ?_)
      exact eqv_trans (mul_assoc _ _ _) (mul_respects (eqv_refl _) hrec)
    have hidx : K - m = k + 1 := by omega
    show InZB _ (zbMulR binv (zbAdd bel (zbMulC (wmq t (K - m)) (asyStep bl bel binv t K e m))))
    rw [hidx]
    exact inZB_eqv (eqv_symm e2) (inZB_mulR hbinv hsum)

/-- **The term by the asymptotic chain**: `Tₙ ∈ asyStep K`. -/
theorem term_asy {t φ : Q} {Kk : Nat} (hc : CosLow φ Kk) (hφ : Q.Lt 0 φ) (n : Nat) {bl bel binv : ZBox} {K : Nat} {e : Q}
    (hK : 2 ≤ K) (hbl : InZB (lamRS n φ) bl) (hbel : InZB (exp (-lamRS n φ)) bel)
    (hbinv : InZB (inv (lamRS n φ) (apart_of_re (lamRS_re_ge hc hφ n))) binv)
    (he : R.Le (R.ofQ (mq 48) * R.exp (-(lamRS n φ).re)) (R.ofQ e)) :
    InZB (Tint (wLine (R.ofQ t)) (lamRS n φ) (norm_le_cxM _) (lamRS_re_ge hc hφ n)) (asyStep bl bel binv t K e K) :=
  inZB_eqv (Tint_resp (wm_zero t) (eqv_refl _) _ _ _ _) (asy_chain hc hφ n hK hbl hbel hbinv he K 0 (by omega))

end Cx

end TDLean.Constructive
