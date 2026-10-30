/-
  TDLean.Constructive.CxThetaRS -- **the Riemann–Siegel theta `θ(t)`, `Z(t) = e^{iθ(t)} ζ(½ + it)`, and Gram points** (W594).

  * **`Cx.thetaRS t := Im E(t)`**, the imaginary part of the Stirling exponent of `π^{−w}Γ(w) = C e^{E(t)}` on the line
    `w = ¼ + it/2` (`CxStirPhase.zGam_phase`): the Riemann–Siegel theta function, a choice-free real function of `t`,
    with its **closed form** `θ(t) = (t/4) log(1/16 + t²/4) − (t/2) log π − t/2 − π/8 + ¼ arctan(1/(2t)) + Im ρ(w)`
    (`Cx.thetaRS_closed`, at rational `t ≥ 1/2`) and `|Im ρ(w)| ≤ (1/12)((Y+2)/Y² + 1/Y)` for `t ≥ 2(Y+1)` (`Cx.thetaRS_rho_bd`);
    the rational box of `θ(t)` from a phase datum (`Cx.thetaRS_box`, the `phase_box` of W572).
  * **`Cx.Zrot t := e^{iθ(t)} ζ(½ + it)`**: it is real (`Cx.Zrot_im`) and its real part is Hardy's `Z` of `CxHardyZ`
    (`Cx.HZ_Zrot`: `Z(t) = Re(e^{iθ(t)} ζ(½+it))`), from `Ξ(t) = −(1/8 + t²/2) C e^{Re E} · e^{iθ} ζ` with `Ξ(t)` real and
    `|P(t)| = (1/8 + t²/2) C e^{Re E}` (`Cx.sqrt_zPf`).
  * **Gram points**: `Cx.GramPt n g` (`θ(g) = nπ`), at which `ζ(½ + ig)` is real and `Z(g) = (−1)ⁿ ζ(½ + ig)`
    (`Cx.zeta_real_at_gram`); the certified version `Cx.GramNear n g ε` (`|θ(g) − nπ| ≤ ε`) from a phase datum at `g`
    (`Cx.gram_near_of`), and Gram's law at a point as a predicate (`Cx.GramLawAt`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPhaseCert
import TDLean.Constructive.CxXiIVT
import TDLean.Constructive.CxStirConst1000
import TDLean.Constructive.CxRSTerm

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

/-- A rational-reading identity that may close under `simp` alone. -/
macro "qrx" : tactic => `(tactic| first | qringc | qev | (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num,
  neg_den, mul_num, mul_den, mq, ofInt, Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
  show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]))

namespace Cx

/-! ## The Riemann–Siegel theta -/

/-- **`θ(t) = Im E(t)`**: the argument of `π^{−w}Γ(w)` on the Stirling branch, `w = ¼ + it/2`. -/
def thetaRS (t : R) : R := (phE t).im

/-- **The box of `θ(t)`** from a phase datum. -/
theorem thetaRS_box {t : Q} (D : PhaseD) (h : phOK t D = true) :
    R.Le (R.ofQ (phBox t D).1) (thetaRS (R.ofQ t)) ∧ R.Le (thetaRS (R.ofQ t)) (R.ofQ (phBox t D).2) :=
  phase_box D h

/-- The closed main term `θ₀(t) = (t/2)(½ log v) − (t/2) log π − t/2 + (¼ − ½)(π/2 − arctan u)`, `v = 1/16 + t²/4`,
  `u = 1/(2t)` (so `θ₀ = (t/4) log v − (t/2) log π − t/2 − π/8 + ¼ arctan(1/(2t))`). -/
def theta0 (t : Q) (v : Q) (hv : R.PosBound (R.ofQ v)) (u : Q) : R :=
  R.ofQ (invSucc 1) * R.ofQ t * (R.ofQ qhalf * R.log (R.ofQ v) hv) + -(R.ofQ (invSucc 1) * R.ofQ t * R.lpi) +
    -(R.ofQ (invSucc 1) * R.ofQ t) + R.ofQ (invSucc 3 + -qhalf) * R.piHalf + -(R.ofQ (invSucc 3 + -qhalf) * R.arctan (R.ofQ u))

/-- **The closed form of `θ`**: `θ(t) = θ₀(t) + Im ρ(w)` at rational `t ≥ 1/2`. -/
theorem thetaRS_closed {t u v : Q} (hu : Q.Eqv (mq 2 * t * u) 1) (ht : Q.Le (invSucc 0) (mq 2 * t))
    (hv : Q.Eqv (invSucc 15 + invSucc 3 * (t * t)) v) (hv1 : Q.Le (invSucc 0) v) :
    R.Eqv (thetaRS (R.ofQ t))
      (theta0 t v (R.posBound_of_ge 0 (R.ofQ_le hv1)) u + (rhoA (wLine_hd (R.ofQ t))).im) := by
  have hA := wl_im_log hu ht
  have hL := wl_re_log hv hv1
  refine R.eqv_trans (phE_im (R.ofQ t)) ?_
  refine R.eqv_trans (R.add_respects (R.eqv_refl _) (R.add_respects (phk0_im _) (R.eqv_refl _))) ?_
  refine R.eqv_trans (R.add_respects (R.eqv_refl _) (R.add_respects (R.add_respects (R.add_respects
    (R.mul_respects (R.eqv_refl _) hA) (R.mul_respects (R.eqv_refl _) hL)) (R.eqv_refl _)) (R.eqv_refl _))) ?_
  unfold theta0
  exact RE.eqv [R.ofQ t, R.lpi, R.piHalf, R.arctan (R.ofQ u), R.log (R.ofQ v) (R.posBound_of_ge 0 (R.ofQ_le hv1)),
      (rhoA (wLine_hd (R.ofQ t))).im]
    (e1 := .add (.neg (.mul (.mul (.const (invSucc 1)) (.var 0)) (.var 1)))
      (.add (.add (.add (.mul (.add (.const (invSucc 3)) (.neg (.const qhalf))) (.add (.var 2) (.neg (.var 3))))
        (.mul (.mul (.const (invSucc 1)) (.var 0)) (.mul (.const qhalf) (.var 4))))
        (.neg (.mul (.const (invSucc 1)) (.var 0)))) (.var 5)))
    (e2 := .add (.add (.add (.add (.add (.mul (.mul (.const (invSucc 1)) (.var 0)) (.mul (.const qhalf) (.var 4)))
      (.neg (.mul (.mul (.const (invSucc 1)) (.var 0)) (.var 1))))
      (.neg (.mul (.const (invSucc 1)) (.var 0)))) (.mul (.const (invSucc 3 + -qhalf)) (.var 2)))
      (.neg (.mul (.const (invSucc 3 + -qhalf)) (.var 3)))) (.var 5))
    fun v => by qringc

/-- **The Stirling remainder in `θ`**: `|θ(t) − θ₀(t)| ≤ rhoBd Y'` for `t ≥ 2(Y' + 1)`. -/
theorem thetaRS_rho_bd {t u v : Q} (hu : Q.Eqv (mq 2 * t * u) 1) (ht : Q.Le (invSucc 0) (mq 2 * t))
    (hv : Q.Eqv (invSucc 15 + invSucc 3 * (t * t)) v) (hv1 : Q.Le (invSucc 0) v) {Y' : Nat}
    (hY : Q.Le (mq (Y' + 1)) (invSucc 1 * t)) :
    R.Le (R.abs (thetaRS (R.ofQ t) + -theta0 t v (R.posBound_of_ge 0 (R.ofQ_le hv1)) u)) (R.ofQ (rhoBd Y')) := by
  have hrho := rhoA_im_bd (wLine_hd (R.ofQ t)) (Y' := Y') (R.le_of_le_of_eqv (R.ofQ_le hY) (ofQ_mul2 _ _))
  refine R.le_of_eqv_of_le (R.abs_respects ?_) hrho
  refine R.eqv_trans (R.add_respects (thetaRS_closed hu ht hv hv1) (R.eqv_refl _)) ?_
  exact RE.eqv [theta0 t v (R.posBound_of_ge 0 (R.ofQ_le hv1)) u, (rhoA (wLine_hd (R.ofQ t))).im]
    (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) (e2 := .var 1) fun v => by qringc

/-! ## `Z(t) = e^{iθ(t)} ζ(½ + it)` -/

/-- **`e^{iθ(t)} ζ(½ + it)`.** -/
def Zrot (t : R) : Cx := cis (thetaRS t) * zLine t

/-- `e^{z} = e^{Re z} · cis (Im z)`. -/
theorem exp_polar (z : Cx) : Eqv (exp z) (ofR (R.exp z.re) * cis z.im) :=
  ⟨RE.eqv [R.exp z.re, R.cos z.im, R.sin z.im] (e1 := .mul (.var 0) (.var 1))
      (e2 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.var 2)))) fun v => by qringc,
   RE.eqv [R.exp z.re, R.cos z.im, R.sin z.im] (e1 := .mul (.var 0) (.var 2))
      (e2 := .add (.mul (.var 0) (.var 2)) (.mul (.const 0) (.var 1))) fun v => by qringc⟩

/-- `C > 0` as a positivity witness (from `2.5064 ≤ C`). -/
def cStir_pb : R.PosBound cStir :=
  R.posBound_of_ge 0 (R.le_trans (R.ofQ_le (by decide)) stir_bracket.1)

/-- The modulus of the factor: `|P(t)| · … `: `π^{−w}Γ(w) = (C e^{Re E}) · cis θ`. -/
theorem zGam_polar (t : R) : Eqv (zGam t) (ofR (cStir * R.exp (phE t).re) * cis (thetaRS t)) := by
  refine eqv_trans (zGam_phase t) (eqv_trans (mul_respects (eqv_refl _) (exp_polar _)) ?_)
  exact eqv_trans (eqv_symm (mul_assoc _ _ _)) (mul_respects (eqv_symm (ofR_mul' _ _)) (eqv_refl _))

/-- `|P(t)| = (1/8 + t²/2) C e^{Re E}`. -/
theorem sqrt_zPf (t : R) : R.Eqv (R.sqrtP (normSq (zPf t)) (pbP t)) (pT t * (cStir * R.exp (phE t).re)) := by
  have hc : R.Le (R.ofQ 0) (pT t * (cStir * R.exp (phE t).re)) :=
    R.mul_nonneg (R.le_trans (R.ofQ_le (invSucc_nonneg 7)) (pT_ge t)) (R.mul_nonneg cStir_nonneg (R.exp_nonneg _))
  refine R.sqrtP_of_sq (pbP t) hc ?_
  have h1 : R.Eqv (normSq (zPf t)) (pT t * pT t * normSq (zGam t)) := normSq_ofR_mul _ _
  have h2 : R.Eqv (normSq (zGam t)) ((cStir * R.exp (phE t).re) * (cStir * R.exp (phE t).re) * R.ofQ 1) :=
    R.eqv_trans (normSq_respects (zGam_polar t)) (R.eqv_trans (normSq_ofR_mul _ _)
      (R.mul_respects (R.eqv_refl _) (normSq_cis _)))
  refine R.eqv_trans h1 (R.eqv_trans (R.mul_respects (R.eqv_refl _) h2) ?_)
  exact RE.eqv [pT t, cStir * R.exp (phE t).re] (e1 := .mul (.mul (.var 0) (.var 0)) (.mul (.mul (.var 1) (.var 1)) (.const 1)))
    (e2 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))) fun v => by qringc

/-- `Ξ(t) = −|P(t)| · e^{iθ} ζ(½+it)` as complex numbers. -/
theorem Xi_Zrot (t : R) : Eqv (Xi (wLine t)) (ofR (-R.sqrtP (normSq (zPf t)) (pbP t)) * Zrot t) := by
  refine eqv_trans (Xi_zGam t) (eqv_trans (mul_respects (eqv_refl _) (mul_respects (zGam_polar t) (eqv_refl _))) ?_)
  -- a·((b·c)·d) ≡ (a·b)·(c·d)
  refine eqv_trans (mul_respects (eqv_refl _) (mul_assoc _ _ _)) (eqv_trans (eqv_symm (mul_assoc _ _ _)) ?_)
  unfold Zrot
  refine mul_respects ?_ (eqv_refl _)
  refine eqv_trans (eqv_symm (ofR_mul' _ _)) (ofR_respects ?_)
  refine R.eqv_trans (RE.eqv [pT t, cStir * R.exp (phE t).re] (e1 := .mul (.neg (.var 0)) (.var 1))
    (e2 := .neg (.mul (.var 0) (.var 1))) fun v => by qringc) ?_
  exact R.neg_respects (R.eqv_symm (sqrt_zPf t))

/-- **`e^{iθ(t)} ζ(½ + it)` is real.** -/
theorem Zrot_im (t : R) : R.Eqv (Zrot t).im (R.ofQ 0) := by
  have h := (Xi_Zrot t).2
  have hX := (Xi_line t).2
  -- Im: 0 = Im Xi = (−s)·Im Zrot + 0·Re Zrot
  have e : R.Eqv ((-R.sqrtP (normSq (zPf t)) (pbP t)) * (Zrot t).im) (R.ofQ 0) := by
    refine R.eqv_trans ?_ (R.eqv_trans (R.eqv_symm h) hX)
    exact RE.eqv [R.sqrtP (normSq (zPf t)) (pbP t), (Zrot t).re, (Zrot t).im]
      (e1 := .mul (.neg (.var 0)) (.var 2)) (e2 := .add (.mul (.neg (.var 0)) (.var 2)) (.mul (.const 0) (.var 1))) fun v => by qringc
  -- Im = Im · (s · s⁻¹) = −((−s)·Im) · s⁻¹ = 0
  have hi : R.Eqv (R.sqrtP (normSq (zPf t)) (pbP t) * hzc t) (R.ofQ 1) := R.mul_inv _ _
  refine R.eqv_trans (RE.eqv [(Zrot t).im] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) fun v => by qringc) ?_
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_symm hi)) ?_
  refine R.eqv_trans (RE.eqv [(Zrot t).im, R.sqrtP (normSq (zPf t)) (pbP t), hzc t]
    (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.neg (.mul (.neg (.var 1)) (.var 0))) (.var 2)) fun v => by qringc) ?_
  refine R.eqv_trans (R.mul_respects (R.neg_respects e) (R.eqv_refl _)) ?_
  exact RE.eqv [hzc t] (e1 := .mul (.neg (.const 0)) (.var 0)) (e2 := .const 0) fun v => by qrx

/-- **Hardy's `Z(t) = Re(e^{iθ(t)} ζ(½ + it))`.** -/
theorem HZ_Zrot (t : R) : R.Eqv (HZ t) (Zrot t).re := by
  have h := (Xi_Zrot t).1
  have hX := (Xi_line t).1
  -- RXi = (−s)·Re Zrot − 0·Im Zrot; HZ = −RXi · (1/s)
  have hR : R.Eqv (RXi t) (-(R.sqrtP (normSq (zPf t)) (pbP t)) * (Zrot t).re) :=
    R.eqv_trans (R.eqv_symm hX) (R.eqv_trans h (RE.eqv [R.sqrtP (normSq (zPf t)) (pbP t), (Zrot t).re, (Zrot t).im]
      (e1 := .add (.mul (.neg (.var 0)) (.var 1)) (.neg (.mul (.const 0) (.var 2)))) (e2 := .mul (.neg (.var 0)) (.var 1))
      fun v => by qringc))
  have hi : R.Eqv (R.sqrtP (normSq (zPf t)) (pbP t) * hzc t) (R.ofQ 1) := R.mul_inv _ _
  show R.Eqv (-(RXi t) * hzc t) (Zrot t).re
  refine R.eqv_trans (R.mul_respects (R.neg_respects hR) (R.eqv_refl _)) ?_
  refine R.eqv_trans (RE.eqv [R.sqrtP (normSq (zPf t)) (pbP t), (Zrot t).re, hzc t]
    (e1 := .mul (.neg (.mul (.neg (.var 0)) (.var 1))) (.var 2)) (e2 := .mul (.var 1) (.mul (.var 0) (.var 2))) fun v => by qringc) ?_
  exact R.eqv_trans (R.mul_respects (R.eqv_refl _) hi) (RE.eqv [(Zrot t).re] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0)
    fun v => by qringc)

/-- `Z(t)² = |ζ(½ + it)|²` once more, now from `|cis θ| = 1`. -/
theorem Zrot_normSq (t : R) : R.Eqv (normSq (Zrot t)) (normSq (zLine t)) :=
  R.eqv_trans (normSq_mul _ _) (R.eqv_trans (R.mul_respects (normSq_cis _) (R.eqv_refl _))
    (RE.eqv [normSq (zLine t)] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qringc))

/-! ## Gram points -/

/-- **A Gram point**: `θ(g) = nπ`. -/
def GramPt (n : Nat) (g : R) : Prop := R.Eqv (thetaRS g) (R.ofQ (mq n) * R.pi)

/-- `(−1)ⁿ` as a rational. -/
def sgnQ (n : Nat) : Q := if n % 2 = 0 then 1 else -1

/-- `cis π = −1`. -/
theorem cis_pi_neg_one : Eqv (cis R.pi) (ofR (R.ofQ (-1))) := by
  have h := cis_pi_add_one
  exact ⟨R.eqv_trans (RE.eqv [(cis R.pi).re] (e1 := .var 0) (e2 := .add (.add (.var 0) (.const 1)) (.neg (.const 1))) fun v => by qringc)
      (R.eqv_trans (R.add_respects h.1 (R.eqv_refl _)) (RE.eqv [] (e1 := .add (.const 0) (.neg (.const 1))) (e2 := .const (-1))
        fun v => by qev)),
    R.eqv_trans (RE.eqv [(cis R.pi).im] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qringc) h.2⟩

/-- `cis (nπ) = (−1)ⁿ`. -/
theorem cis_nat_pi : ∀ n : Nat, Eqv (cis (R.ofQ (mq n) * R.pi)) (ofR (R.ofQ (sgnQ n)))
  | 0 => by
    refine eqv_trans (cis_respects (RE.eqv [R.pi] (e1 := .mul (.const (mq 0)) (.var 0)) (e2 := .const 0) fun v => by qringc)) ?_
    exact ⟨R.eqv_trans R.cos_zero (R.ofQ_eqv (by decide)), R.eqv_trans R.sin_zero (R.ofQ_eqv (by decide))⟩
  | n + 1 => by
    have ih := cis_nat_pi n
    refine eqv_trans (cis_respects (RE.eqv [R.pi] (e1 := .mul (.const (mq (n + 1))) (.var 0))
      (e2 := .add (.mul (.const (mq n)) (.var 0)) (.var 0)) fun v => by qringc)) ?_
    refine eqv_trans (cis_add _ _) (eqv_trans (mul_respects ih cis_pi_neg_one) ?_)
    exact ⟨RE.eqv [] (e1 := .add (.mul (.const (sgnQ n)) (.const (-1))) (.neg (.mul (.const 0) (.const 0))))
        (e2 := .const (sgnQ (n + 1))) fun v => by simp only [RE.ev]; unfold sgnQ; split <;> split <;> first | decide | omega,
      RE.eqv [] (e1 := .add (.mul (.const (sgnQ n)) (.const 0)) (.mul (.const 0) (.const (-1)))) (e2 := .const 0) fun v => by qev⟩

/-- **At a Gram point `ζ(½ + ig)` is real and `Z(g) = (−1)ⁿ ζ(½ + ig)`.** -/
theorem zeta_real_at_gram {n : Nat} {g : R} (hg : GramPt n g) :
    R.Eqv (zLine g).im (R.ofQ 0) ∧ R.Eqv (HZ g) (R.ofQ (sgnQ n) * (zLine g).re) := by
  have hc : Eqv (cis (thetaRS g)) (ofR (R.ofQ (sgnQ n))) := eqv_trans (cis_respects hg) (cis_nat_pi n)
  have hZ : Eqv (Zrot g) (ofR (R.ofQ (sgnQ n)) * zLine g) := mul_respects hc (eqv_refl _)
  have hs2 : R.Eqv (R.ofQ (sgnQ n) * R.ofQ (sgnQ n)) (R.ofQ 1) :=
    RE.eqv [] (e1 := .mul (.const (sgnQ n)) (.const (sgnQ n))) (e2 := .const 1)
      fun v => by simp only [RE.ev]; unfold sgnQ; split <;> decide
  -- Im: 0 = Im Zrot = s · Im ζ with s² = 1
  have him : R.Eqv (R.ofQ (sgnQ n) * (zLine g).im) (R.ofQ 0) :=
    R.eqv_trans (RE.eqv [(zLine g).re, (zLine g).im] (e1 := .mul (.const (sgnQ n)) (.var 1))
      (e2 := .add (.mul (.const (sgnQ n)) (.var 1)) (.mul (.const 0) (.var 0))) fun v => by qrx)
      (R.eqv_trans (R.eqv_symm hZ.2) (Zrot_im g))
  refine ⟨?_, ?_⟩
  · refine R.eqv_trans (RE.eqv [(zLine g).im] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0)) fun v => by qrx) ?_
    refine R.eqv_trans (R.mul_respects (R.eqv_symm hs2) (R.eqv_refl _)) ?_
    refine R.eqv_trans (RE.eqv [(zLine g).im] (e1 := .mul (.mul (.const (sgnQ n)) (.const (sgnQ n))) (.var 0))
      (e2 := .mul (.const (sgnQ n)) (.mul (.const (sgnQ n)) (.var 0))) fun v => by qrx) ?_
    exact R.eqv_trans (R.mul_respects (R.eqv_refl _) him) (RE.eqv [] (e1 := .mul (.const (sgnQ n)) (.const 0))
      (e2 := .const 0) fun v => by simp only [RE.ev]; unfold sgnQ; split <;> decide)
  · refine R.eqv_trans (HZ_Zrot g) (R.eqv_trans hZ.1 ?_)
    exact RE.eqv [(zLine g).re, (zLine g).im] (e1 := .add (.mul (.const (sgnQ n)) (.var 0)) (.neg (.mul (.const 0) (.var 1))))
      (e2 := .mul (.const (sgnQ n)) (.var 0)) fun v => by qrx

/-- **A certified near-Gram point**: `|θ(g) − nπ| ≤ ε`. -/
def GramNear (n : Nat) (g ε : Q) : Prop := R.Le (R.abs (thetaRS (R.ofQ g) + -(R.ofQ (mq n) * R.pi))) (R.ofQ ε)

/-- `GramNear` from a phase datum at `g`: `phBox ⊂ [n·piL − ε, n·piU + ε]`. -/
theorem gram_near_of {n : Nat} {g ε : Q} (D : PhaseD) (h : phOK g D = true)
    (hlo : Q.Le (mq n * piU + -(phBox g D).1) ε) (hhi : Q.Le ((phBox g D).2 + -(mq n * piL)) ε) : GramNear n g ε := by
  have hb := thetaRS_box D h
  have hpi1 : R.Le (R.ofQ (mq n) * R.ofQ piL) (R.ofQ (mq n) * R.pi) := R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) pi_in.1
  have hpi2 : R.Le (R.ofQ (mq n) * R.pi) (R.ofQ (mq n) * R.ofQ piU) := R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) pi_in.2
  refine R.abs_le_of_both ?_ ?_
  · refine R.le_trans (R.add_le_add hb.2 (R.neg_le_neg hpi1)) (R.le_trans (R.le_of_eqv ?_) (R.ofQ_le hhi))
    exact RE.eqv [] (e1 := .add (.const (phBox g D).2) (.neg (.mul (.const (mq n)) (.const piL))))
      (e2 := .const ((phBox g D).2 + -(mq n * piL))) fun _ => by qev
  · refine R.le_trans (R.le_of_eqv (RE.eqv [thetaRS (R.ofQ g), R.ofQ (mq n) * R.pi]
      (e1 := .neg (.add (.var 0) (.neg (.var 1)))) (e2 := .add (.var 1) (.neg (.var 0))) fun v => by qringc)) ?_
    refine R.le_trans (R.add_le_add hpi2 (R.neg_le_neg hb.1)) (R.le_trans (R.le_of_eqv ?_) (R.ofQ_le hlo))
    exact RE.eqv [] (e1 := .add (.mul (.const (mq n)) (.const piU)) (.neg (.const (phBox g D).1)))
      (e2 := .const (mq n * piU + -(phBox g D).1)) fun _ => by qev

/-- **Gram's law at a point**: `(−1)ⁿ Z(g) > 0`. -/
def GramLawAt (n : Nat) (g : R) : Type := R.Lt (R.ofQ 0) (R.ofQ (sgnQ n) * HZ g)

end Cx

end TDLean.Constructive
