/-
  TDLean.Constructive.CxWeilPos -- **W907: Weil's arithmetic side at the hat test function, enclosed and positive**
  (Move 10, first rung).

  `WArith = wPole + wLogPi + wPsi − 2·Σ_{m≤6} wPrimeT m` (CxWeilArith, W868):
  * the pole term in closed form: `f̂(±i/2) = −4(2 − e^{½} − e^{−½})` (from `Cx.tfS_closed`), so
    `wPole = π(f̂(i/2)² + f̂(−i/2)²)` (`Cx.tfS_zp`, `Cx.tfS_zm`, `Cx.pole_real`);
  * **`Cx.WArith_real`**: `WArith ≈ ofR Wr` (real), with
    `Wr = π(S₁² + S₂²) − log π·(2π/3) + Re wPsi − 2Σ_{m≤6} wPrimeT m`;
  * **`Cx.WArith_in`**: `Re WArith ∈ WI` (rational interval from `logpi_in`, `wPrimeT_in`, `wPsi_in'`, `pi_in` and the
    `e^{±½}` evaluators) and `Im WArith ≈ 0`; numerically `WArith ≈ 0.0010615086657582`;
  * **`Cx.weil_pos_hat`**: `0 < Re WArith` (as `R.ofQ wWL ≤ Re WArith` with `wWL > 0`): Weil's form is positive at
    this test function, unconditionally.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPsiInU
import TDLean.Constructive.CxWeilConst
import TDLean.Constructive.CxWeilArith
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

local macro "qkw" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; (try push_cast); (try iring)))

/-! ## `f̂(±i/2)` -/

abbrev zp : Cx := ⟨R.ofQ 0, R.ofQ (invSucc 1)⟩
abbrev zm : Cx := ⟨R.ofQ 0, R.ofQ (-invSucc 1)⟩

/-- `e^{−½}`, `e^{½}`. -/
abbrev eMh : R := R.exp (-R.ofQ (invSucc 1))
abbrev ePh : R := R.exp (R.ofQ (invSucc 1))

theorem sol_alg {S X A B c T : Cx} (hcl : Eqv (X * S + A + B) T) (hc : Eqv (c * X) (ofR (R.ofQ 1))) :
    Eqv S (c * (T + -A + -B)) := by
  have e1 : Eqv S ((c * X) * S) := eqv_trans (CE.eqv [S] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0))
    (fun v => by cering) (fun v => by cering)) (mul_respects (eqv_symm hc) (eqv_refl _))
  have e2 : Eqv ((c * X) * S) (c * ((X * S + A + B) + -A + -B)) :=
    CE.eqv [c, X, S, A, B] (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2))
      (e2 := .mul (.var 0) (.add (.add (.add (.add (.mul (.var 1) (.var 2)) (.var 3)) (.var 4)) (.neg (.var 3))) (.neg (.var 4))))
      (fun v => by cering) (fun v => by cering)
  exact eqv_trans e1 (eqv_trans e2 (mul_respects (eqv_refl _) (add_respects (add_respects hcl (eqv_refl _)) (eqv_refl _))))

theorem ex_r {w : Cx} {x y : R} (h : Eqv w (ofR x)) (e : R.Eqv x y) : Eqv (exp w) (ofR (R.exp y)) :=
  eqv_trans (exp_respects (eqv_trans h (ofR_respR e))) (exp_ofR _)

theorem zz4 (y : Q) (hy : Q.Eqv (-mq 4 * -(y * y)) 1) :
    Eqv (ofR (R.ofQ (-mq 4)) * ((⟨R.ofQ 0, R.ofQ y⟩ : Cx) * ⟨R.ofQ 0, R.ofQ y⟩)) (ofR (R.ofQ 1)) :=
  eqv_trans (iq_rr (rq_refl _) (iq_ii (iq_refl _) (iq_refl _)))
    (ofR_respR (R.eqv_trans (RE.eqv [] (e1 := .mul (.const (-mq 4)) (.neg (.mul (.const y) (.const y))))
      (e2 := .const (-mq 4 * -(y * y))) fun v => Q.eqv_refl _) (R.ofQ_eqv hy)))

theorem cI_i : Eqv cI ⟨R.ofQ 0, R.ofQ 1⟩ := eqv_refl _

theorem mcI_i : Eqv (-cI) ⟨R.ofQ 0, -R.ofQ 1⟩ := iq_ineg cI_i

/-- **`f̂(i/2) = −4(2 − e^{−½} − e^{½})`.** -/
theorem tfS_zp : Eqv (tfS zp) (ofR (R.ofQ (-mq 4) * (R.ofQ 2 + -eMh + -ePh))) := by
  have hA : Eqv (exp (cI * zp)) (ofR eMh) := ex_r (iq_ii cI_i (iq_refl _))
    (RE.eqv [] (e1 := .neg (.mul (.const 1) (.const (invSucc 1)))) (e2 := .neg (.const (invSucc 1))) fun v => by qkw)
  have hB : Eqv (exp (-cI * zp)) (ofR ePh) := ex_r (iq_ii mcI_i (iq_refl _))
    (RE.eqv [] (e1 := .neg (.mul (.neg (.const 1)) (.const (invSucc 1)))) (e2 := .const (invSucc 1)) fun v => by qkw)
  have s := sol_alg (tfS_closed zp) (zz4 (invSucc 1) (by unfold Q.Eqv; decide))
  exact eqv_trans s (iq_rr (rq_refl _) (rq_add (rq_add (rq_refl _) (iq_rneg hA)) (iq_rneg hB)))

/-- **`f̂(−i/2) = −4(2 − e^{½} − e^{−½})`.** -/
theorem tfS_zm : Eqv (tfS zm) (ofR (R.ofQ (-mq 4) * (R.ofQ 2 + -ePh + -eMh))) := by
  have hA : Eqv (exp (cI * zm)) (ofR ePh) := ex_r (iq_ii cI_i (iq_refl _))
    (RE.eqv [] (e1 := .neg (.mul (.const 1) (.const (-invSucc 1)))) (e2 := .const (invSucc 1)) fun v => by qkw)
  have hB : Eqv (exp (-cI * zm)) (ofR eMh) := ex_r (iq_ii mcI_i (iq_refl _))
    (RE.eqv [] (e1 := .neg (.mul (.neg (.const 1)) (.const (-invSucc 1)))) (e2 := .neg (.const (invSucc 1)))
      fun v => by qkw)
  have s := sol_alg (tfS_closed zm) (zz4 (-invSucc 1) (by unfold Q.Eqv; decide))
  exact eqv_trans s (iq_rr (rq_refl _) (rq_add (rq_add (rq_refl _) (iq_rneg hA)) (iq_rneg hB)))

abbrev S1r : R := R.ofQ (-mq 4) * (R.ofQ 2 + -eMh + -ePh)
abbrev S2r : R := R.ofQ (-mq 4) * (R.ofQ 2 + -ePh + -eMh)

theorem pole_real : Eqv wPole (ofR (R.pi * (S1r * S1r + S2r * S2r))) :=
  eqv_trans wPole_h (iq_rr (rq_refl _) (rq_add (iq_rr tfS_zp tfS_zp) (iq_rr tfS_zm tfS_zm)))

/-! ## The real form of `WArith` -/

def psRw (g : Nat → R) : Nat → R
  | 0 => g 0
  | N + 1 => psRw g N + g (N + 1)

theorem dsum_r (g : Nat → R) : ∀ N, Eqv (dsum (fun m => ofR (g m)) N) (ofR (psRw g N))
  | 0 => eqv_refl _
  | N + 1 => rq_add (dsum_r g N) (rq_refl _)

abbrev w0r : R := R.ofQ (invSucc 1) * (R.ofQ (mq 2) * R.pi * R.ofQ (mq 2 * invSucc 2))

/-- `Re WArith` in closed form. -/
abbrev Wr : R :=
  R.pi * (S1r * S1r + S2r * S2r) + -(R.lpi * w0r) + wPsi.re + -(R.ofQ 2 * psRw wPrimeT 6)

/-- **`WArith` is real**: `WArith ≈ ofR Wr`. -/
theorem WArith_real : Eqv WArith (ofR Wr) := by
  show Eqv (wPole + wLogPi + wPsi + -(ofR (R.ofQ 2) * dsum (fun m => ofR (wPrimeT m)) 6)) _
  have hPsi : Eqv wPsi (ofR wPsi.re) := ⟨R.eqv_refl _, wPsi_in'.2⟩
  have hLog : Eqv wLogPi (ofR (-(R.lpi * w0r))) := eqv_trans wLogPi_val (iq_rneg (iq_rr (rq_refl _) (rq_refl _)))
  exact rq_add (rq_add (rq_add pole_real hLog) hPsi) (iq_rneg (iq_rr (rq_refl _) (dsum_r wPrimeT 6)))

/-! ## Intervals -/

def iva (i j : Q × Q) : Q × Q := (i.1 + j.1, i.2 + j.2)

theorem iva_spec {x y : R} {i j : Q × Q} (hx : InIv x i) (hy : InIv y j) : InIv (x + y) (iva i j) :=
  ⟨R.le_trans (R.le_of_eqv (R.eqv_symm R.ofQ_add)) (R.add_le_add hx.1 hy.1),
   R.le_trans (R.add_le_add hx.2 hy.2) (R.le_of_eqv R.ofQ_add)⟩

theorem vonM1 : R.Eqv (R.vonM 1) (R.ofQ 0) := by
  have e : R.vonM 1 = R.ofQ 0 + R.ofQ (mq 0) * R.lg 0 + R.ofQ (mq 0) * R.lg 1 := rfl
  rw [e]
  exact RE.eqv [R.lg 0, R.lg 1] (e1 := .add (.add (.const 0) (.mul (.const (mq 0)) (.var 0))) (.mul (.const (mq 0)) (.var 1)))
    (e2 := .const 0) fun v => by qrc

theorem wP0_in : InIv (wPrimeT 0) (0, 0) := by
  have e : R.Eqv (wPrimeT 0) (R.ofQ 0) := by
    show R.Eqv (R.vonM (0 + 1) * R.exp (-(R.lnat 0 * R.ofQ (invSucc 1))) * R.pi * gSpl (R.lnat 0)) _
    refine R.eqv_trans (R.mul_respects (R.mul_respects (R.mul_respects vonM1 (R.eqv_refl _)) (R.eqv_refl _))
      (R.eqv_refl _)) ?_
    exact RE.eqv [R.exp (-(R.lnat 0 * R.ofQ (invSucc 1))), R.pi, gSpl (R.lnat 0)]
      (e1 := .mul (.mul (.mul (.const 0) (.var 0)) (.var 1)) (.var 2)) (e2 := .const 0) fun v => by qrc
  exact ⟨R.le_of_eqv (R.eqv_symm e), R.le_of_eqv e⟩

abbrev prI : Q × Q :=
  iva (iva (iva (iva (iva (iva (0, 0) (wPI 1)) (wPI 2)) (wPI 3)) (wPI 4)) (wPI 5)) (wPI 6)

theorem pr_in : InIv (psRw wPrimeT 6) prI :=
  iva_spec (iva_spec (iva_spec (iva_spec (iva_spec (iva_spec wP0_in (wPrimeT_in 1 (by decide) (by decide)))
    (wPrimeT_in 2 (by decide) (by decide))) (wPrimeT_in 3 (by decide) (by decide))) (wPrimeT_in 4 (by decide) (by decide)))
    (wPrimeT_in 5 (by decide) (by decide))) (wPrimeT_in 6 (by decide) (by decide))

abbrev eMI : Q × Q := (pnLo (invSucc 1), pnHi (invSucc 1))
abbrev ePI : Q × Q := (pnExpLo (invSucc 1) (pnK (invSucc 1)), pnExpHi (invSucc 1) (pnK (invSucc 1)))

theorem eM_ok : pnLoOK (invSucc 1) = true ∧ pnHiOK (invSucc 1) = true := ⟨by decide +kernel, by decide +kernel⟩
theorem eP_ok : pnExpOK (invSucc 1) (pnK (invSucc 1)) = true := by decide +kernel

theorem eM_in : InIv eMh eMI := ⟨pnLo_spec eM_ok.1, pnHi_spec eM_ok.2⟩
theorem eP_in : InIv ePh ePI := pnEnc_spec eP_ok

abbrev S1I : Q × Q := ivMulR (-mq 4, -mq 4) (iva (iva (2, 2) (ivNegR eMI)) (ivNegR ePI))
abbrev S2I : Q × Q := ivMulR (-mq 4, -mq 4) (iva (iva (2, 2) (ivNegR ePI)) (ivNegR eMI))

theorem S1_in : InIv S1r S1I :=
  ivMulR_spec (const_in _) (iva_spec (iva_spec (const_in _) (iv_in_negR eM_in)) (iv_in_negR eP_in))
theorem S2_in : InIv S2r S2I :=
  ivMulR_spec (const_in _) (iva_spec (iva_spec (const_in _) (iv_in_negR eP_in)) (iv_in_negR eM_in))

abbrev w0I : Q × Q := ivMulR (invSucc 1, invSucc 1) (ivMulR (ivMulR (mq 2, mq 2) (piL, piU)) (mq 2 * invSucc 2, mq 2 * invSucc 2))

theorem w0_in : InIv w0r w0I := ivMulR_spec (const_in _) (ivMulR_spec (ivMulR_spec (const_in _) pi_in) (const_in _))

/-- **The interval of `Re WArith`.** -/
def WI : Q × Q :=
  iva (iva (iva (ivMulR (piL, piU) (iva (ivMulR S1I S1I) (ivMulR S2I S2I))) (ivNegR (ivMulR logPiI w0I))) (wPL, wPU))
    (ivNegR (ivMulR (2, 2) prI))

theorem Wr_in : InIv Wr WI :=
  iva_spec (iva_spec (iva_spec (ivMulR_spec pi_in (iva_spec (ivMulR_spec S1_in S1_in) (ivMulR_spec S2_in S2_in)))
    (iv_in_negR (ivMulR_spec (logpi_in R.piPB) w0_in))) wPsi_in'.1) (iv_in_negR (ivMulR_spec (const_in _) pr_in))

abbrev wWL : Q := ⟨1061508662758, 1000000000000000, by decide⟩
abbrev wWU : Q := ⟨1061508668759, 1000000000000000, by decide⟩

theorem WI_lo : Q.Le wWL WI.1 := by decide +kernel
theorem WI_hi : Q.Le WI.2 wWU := by decide +kernel

/-- **`Re WArith ∈ [wWL, wWU]`, `Im WArith ≈ 0`.** -/
theorem WArith_in : (R.Le (R.ofQ wWL) WArith.re ∧ R.Le WArith.re (R.ofQ wWU)) ∧ R.Eqv WArith.im (R.ofQ 0) :=
  ⟨⟨R.le_trans (R.ofQ_le WI_lo) (R.le_trans Wr_in.1 (R.le_of_eqv (R.eqv_symm WArith_real.1))),
    R.le_trans (R.le_of_eqv WArith_real.1) (R.le_trans Wr_in.2 (R.ofQ_le WI_hi))⟩, WArith_real.2⟩

theorem wWL_pos : Q.Lt 0 wWL := by unfold Q.Lt; decide

/-- **Weil's form is positive at the hat test function**: `0 < wWL ≤ Re WArith`, unconditionally. -/
theorem weil_pos_hat : Q.Lt 0 wWL ∧ R.Le (R.ofQ wWL) WArith.re := ⟨wWL_pos, WArith_in.1.1⟩

end Cx

end TDLean.Constructive
