/-
  TDLean.Constructive.CxSpecPsi0 -- **W924: the hat weight as a spectral weight; its digamma term in closed form**
  (move 10, family certificates; route (b): the diagonal Gram entry in the generic framework).

  * **`Cx.S0`**: the spectral weight with `c₀ = 6`, `(λ, c) = (1, −4), (2, 1)`, i.e.
    `z⁴H = 6 − 4(e^{iz} + e^{−iz}) + (e^{2iz} + e^{−2iz})` (the closed form of `h = f̂²` for the unit hat, `tfS_closed`);
    `g(0) = 2/3`, `M₀ = −3`, `M₁ = 2`; **`Cx.gwInt0_S0`**: `gwInt0 S0.adm = (2/3)π`.
  * `Cx.gwsF_split0`: the `k`-th digamma term `= −(2π/3)·sqT k − (3π/8)·hqT 2 k + (π/2)·hqT 1 k + (π/8)·hqT 2 k·(4E₁ − E₂)`;
    **`Cx.wG0`** `= Σ_k (k+¼)^{−4}(4e^{−2(k+¼)} − e^{−4(k+¼)})`;
  * **`Cx.gwPsi_S0`**: `gwPsi S0.adm = (2π/3)(S − γ) − (3π/8)ζ(4,¼) + (π/2)ζ(3,¼) + (π/8)·G₀` (`S = Cx.digS`);
  * **`Cx.wG0_in`**: `G₀ ∈ [G0Lq, G0Uq]` (9 terms plus a geometric tail).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWeilFam1
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- push_cast-free copy (core `push_cast` loops here). -/
local macro "qk9N" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, qr, mq, ofInt, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
    show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl, show (-1 : Q).num = -1 from rfl,
    show (-1 : Q).den = 1 from rfl]; (try iring)))


local macro "qk9" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, qr, mq, ofInt, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
    show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl, show (-1 : Q).num = -1 from rfl,
    show (-1 : Q).den = 1 from rfl]; (try push_cast); (try iring)))

/-! ## The weight `S₀` -/

/-- The frequency list of `h = f̂²` (unit hat). -/
abbrev S0L : List (Q × Q) := [(mq 1, -mq 4), (mq 2, mq 1)]

/-- **The spectral weight `S₀`** (`Σ c_j λ_j² = −4 + 4 = 0`). -/
def S0 : Spec where
  L := S0L
  m2 := eqv_trans (spM2_q S0L) (ofR_respR (R.ofQ_eqv (by unfold Q.Eqv; decide)))

theorem S0pos : SpecPos S0.L := ⟨by decide, by decide, trivial⟩

theorem S0g0 : Q.Eqv (gS0q S0.L) (qr 2 2) := by unfold Q.Eqv; decide

/-- **`gwInt0 S0.adm = (2/3)π`.** -/
theorem gwInt0_S0 : Eqv (gwInt0 S0.adm) (ofR (R.pi * R.ofQ (qr 2 2))) :=
  eqv_trans (spInt0_val S0 S0pos) (ofR_respR (R.mul_respects (R.eqv_refl _) (R.ofQ_eqv S0g0)))

/-! ## The `k`-th term -/

abbrev wc1Z : R := R.ofQ (-(qr 2 2)) * R.pi
abbrev wc2Z : R := R.ofQ (-(qr 3 7)) * R.pi
abbrev wc3Z : R := R.ofQ (invSucc 1) * R.pi
abbrev wc4Z : R := R.ofQ (invSucc 7) * R.pi

/-- `4E₁ − E₂`. -/
abbrev wD0 (k : Nat) : R := R.ofQ (mq 4) * wEj 1 k + R.ofQ (-mq 1) * wEj 2 k

abbrev wf4Z (k : Nat) : Cx := ofR (R.ofQ ((hqS 2).t k) * wD0 k)

theorem JrS_S0 (k : Nat) : JrS k S0.L = R.ofQ (-mq 4) * Jr1 k (mq 1) + (R.ofQ (mq 1) * Jr1 k (mq 2) + R.ofQ 0) := rfl

theorem wsF_real0 (k : Nat) :
    R.Eqv (R.ofQ (invSucc k) * (R.pi * R.ofQ (qr 2 2)) + -(R.ofQ (-mq 4) * Jr1 k (mq 1) + (R.ofQ (mq 1) * Jr1 k (mq 2) +
      R.ofQ 0)))
      (wc1Z * R.ofQ (sqT k) + (wc2Z * R.ofQ (hqT 2 k) + (wc3Z * R.ofQ (hqT 1 k) + wc4Z * (R.ofQ (hqT 2 k) * wD0 k)))) :=
  RE.eqv [R.pi, wEj 1 k, wEj 2 k] (e1 := .add (.mul (.const (invSucc k)) (.mul (.var 0) (.const (qr 2 2)))) (.neg (.add (.mul (.const (-mq 4)) (.mul (.neg (.mul (.mul (.neg (.mul (.const (mq 2 * invSucc (4 * k))) (.const (mq 2 * invSucc (4 * k))))) (.const (mq 2 * invSucc (4 * k)))) (.const (mq 2 * invSucc (4 * k))))) (.add (.add (.add (.add (.mul (.mul (.const (2)) (.var 0)) (.var 1)) (.mul (.const (-mq 1)) (.mul (.const (2)) (.var 0)))) (.mul (.neg (.const (pyk k))) (.neg (.mul (.mul (.const (2)) (.var 0)) (.mul (.add (.const (0)) (.const (-mq 1))) (.const (1))))))) (.mul (.neg (.neg (.mul (.const (pyk k)) (.const (pyk k))))) (.mul (.mul (.const (2)) (.var 0)) (.mul (.neg (.mul (.add (.const (0)) (.const (-mq 1))) (.add (.const (0)) (.const (-mq 1))))) (.const (invSucc 1)))))) (.mul (.neg (.mul (.neg (.mul (.const (pyk k)) (.const (pyk k)))) (.const (pyk k)))) (.neg (.mul (.mul (.const (2)) (.var 0)) (.mul (.mul (.neg (.mul (.add (.const (0)) (.const (-mq 1))) (.add (.const (0)) (.const (-mq 1))))) (.add (.const (0)) (.const (-mq 1)))) (.const (invSucc 5))))))))) (.add (.mul (.const (mq 1)) (.mul (.neg (.mul (.mul (.neg (.mul (.const (mq 2 * invSucc (4 * k))) (.const (mq 2 * invSucc (4 * k))))) (.const (mq 2 * invSucc (4 * k)))) (.const (mq 2 * invSucc (4 * k))))) (.add (.add (.add (.add (.mul (.mul (.const (2)) (.var 0)) (.var 2)) (.mul (.const (-mq 1)) (.mul (.const (2)) (.var 0)))) (.mul (.neg (.const (pyk k))) (.neg (.mul (.mul (.const (2)) (.var 0)) (.mul (.add (.const (0)) (.const (-mq 2))) (.const (1))))))) (.mul (.neg (.neg (.mul (.const (pyk k)) (.const (pyk k))))) (.mul (.mul (.const (2)) (.var 0)) (.mul (.neg (.mul (.add (.const (0)) (.const (-mq 2))) (.add (.const (0)) (.const (-mq 2))))) (.const (invSucc 1)))))) (.mul (.neg (.mul (.neg (.mul (.const (pyk k)) (.const (pyk k)))) (.const (pyk k)))) (.neg (.mul (.mul (.const (2)) (.var 0)) (.mul (.mul (.neg (.mul (.add (.const (0)) (.const (-mq 2))) (.add (.const (0)) (.const (-mq 2))))) (.add (.const (0)) (.const (-mq 2)))) (.const (invSucc 5))))))))) (.const (0)))))) (e2 := .add (.mul (.mul (.const (-(qr 2 2))) (.var 0)) (.const (sqT k))) (.add (.mul (.mul (.const (-(qr 3 7))) (.var 0)) (.const (hqT 2 k))) (.add (.mul (.mul (.const (invSucc 1)) (.var 0)) (.const (hqT 1 k))) (.mul (.mul (.const (invSucc 7)) (.var 0)) (.mul (.const (hqT 2 k)) (.add (.mul (.const (mq 4)) (.var 1)) (.mul (.const (-mq 1)) (.var 2)))))))) fun v => by
    simp only [RE.ev]; unfold Q.Eqv
    simp only [sqT, hqT, add_num, add_den, neg_num, neg_den, mul_num, mul_den, qr, mq, ofInt, invSucc,
      Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]
    iring

/-- **The `k`-th term of `S₀` in real form.** -/
theorem gwsF_split0 (k : Nat) :
    Eqv (LInt (gwsF S0.adm k) (gwsF_loc S0.adm k).2 (tdecay_m (gws_tpb S0.adm) k))
      (ofR wc1Z * wf1 k + (ofR wc2Z * wf2 k + (ofR wc3Z * wf3 k + ofR wc4Z * wf4Z k))) := by
  refine eqv_trans (gwsF_realS S0 S0pos k) (eqv_trans (rq_add (iq_rr (rq_refl _) gwInt0_S0) (iq_rneg (rq_refl _)))
    (eqv_trans (ofR_respR (R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects (R.eqv_refl _)))
      (wsF_real0 k))) (eqv_symm ?_)))
  exact rq_add (iq_rr (rq_refl _) (rq_refl _)) (rq_add (iq_rr (rq_refl _) (rq_refl _))
    (rq_add (iq_rr (rq_refl _) (rq_refl _)) (iq_rr (rq_refl _) (rq_refl _))))

/-! ## The bound of the exponential term -/

theorem wD0_bd (k : Nat) : R.Le (R.abs (wD0 k)) (R.ofQ (mq 5)) := by
  have t : ∀ (c : Q) (j : Nat) {b : Q}, Q.Le (Q.abs c) b → R.Le (R.abs (R.ofQ c * wEj j k)) (R.ofQ b) := fun c j b hb =>
    R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (R.le_trans (rmul_le2 (R.abs_ofQ_le hb) (exp_abs1 (ej_arg j k))
      (R.ofQ_le (Q.le_trans (Q.abs_nonneg c) hb)) (R.abs_nonneg _)) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const b)
        (.const (mq 1))) (e2 := .const b) fun v => by qk9)))
  refine R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add (t (mq 4) 1 (b := mq 4) (by decide))
    (t (-mq 1) 2 (b := mq 1) (by decide))) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .add (.const (mq 4)) (.const (mq 1))) (e2 := .const (mq 5)) fun v => by qk9

theorem pdb4Z_alg (k : Nat) : R.Eqv (R.ofQ (mq 256 * (invSucc k * invSucc k)) * R.ofQ (mq 5))
    (R.ofQ (mq 1280) * r2 k) :=
  R.eqv_trans (RE.eqv [] (e1 := .mul (.const (mq 256 * (invSucc k * invSucc k))) (.const (mq 5)))
    (e2 := .mul (.const (mq 1280)) (.const (invSucc k * invSucc k))) fun v => by qk9N)
    (R.mul_respects (R.eqv_refl _) (R.eqv_symm (r2_eqv k)))

theorem db4S0 : DBound wf4Z 1280 0 := fun k =>
  R.le_of_eqv_of_le (norm_ofR _) (R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (R.le_trans
    (rmul_le2 (R.le_trans (R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le ((hqS 2).nonneg k)))) (R.ofQ_le (h2_db k)))
      (wD0_bd k) (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _))))
      (R.abs_nonneg _)) (R.le_of_eqv (pdb4Z_alg k))))

/-- **`G₀ = Σ_k (k+¼)^{−4}(4e^{−2(k+¼)} − e^{−4(k+¼)})`.** -/
def wG0 : R := (dLim wf4Z db4S0).re

theorem wG0_eqv : Eqv (dLim wf4Z db4S0) (ofR wG0) := dlim_real db4S0 fun _ => R.eqv_refl _

/-! ## The value -/

/-- **The closed form** `(2π/3)(S − γ) − (3π/8)ζ(4,¼) + (π/2)ζ(3,¼) + (π/8)G₀`. -/
abbrev wPsiR0 : R :=
  R.ofQ (qr 2 2) * R.pi * (digS + -eulerGamma.re) + -(R.ofQ (qr 3 7) * R.pi * hurQ 2) +
    R.ofQ (invSucc 1) * R.pi * hurQ 1 + R.ofQ (invSucc 7) * R.pi * wG0

theorem wPsiR0_alg :
    R.Eqv ((wc1Z * sqS.toR + (wc2Z * (hqS 2).toR + (wc3Z * (hqS 1).toR + wc4Z * wG0))) +
      -eulerGamma.re * (R.pi * R.ofQ (qr 2 2))) wPsiR0 :=
  RE.eqv [R.pi, sqS.toR, (hqS 2).toR, (hqS 1).toR, wG0, eulerGamma.re]
    (e1 := .add (.add (.mul (.mul (.const (-(qr 2 2))) (.var 0)) (.var 1)) (.add (.mul (.mul (.const (-(qr 3 7))) (.var 0)) (.var 2))
      (.add (.mul (.mul (.const (invSucc 1)) (.var 0)) (.var 3)) (.mul (.mul (.const (invSucc 7)) (.var 0)) (.var 4)))))
      (.mul (.neg (.var 5)) (.mul (.var 0) (.const (qr 2 2)))))
    (e2 := .add (.add (.add (.mul (.mul (.const (qr 2 2)) (.var 0)) (.add (.neg (.var 1)) (.neg (.var 5))))
      (.neg (.mul (.mul (.const (qr 3 7)) (.var 0)) (.var 2)))) (.mul (.mul (.const (invSucc 1)) (.var 0)) (.var 3)))
      (.mul (.mul (.const (invSucc 7)) (.var 0)) (.var 4))) fun v => by qk9

/-- **The digamma term of `S₀`**: `gwPsi S0.adm = (2π/3)(S − γ) − (3π/8)ζ(4,¼) + (π/2)ζ(3,¼) + (π/8)G₀`. -/
theorem gwPsi_S0 : Eqv (gwPsi S0.adm) (ofR wPsiR0) := by
  have dbR2 := DBound_add (DBound_cmul (ofR wc3Z) db3) (DBound_cmul (ofR wc4Z) db4S0)
  have dbR1 := DBound_add (DBound_cmul (ofR wc2Z) db2) dbR2
  have dbC := DBound_add (DBound_cmul (ofR wc1Z) db1) dbR1
  have c1 := dLim_congr (lint_dbound (fun k => (gwsF_loc S0.adm k).2) (gws_tpb S0.adm)) dbC gwsF_split0
  have a1 := dLim_add (DBound_cmul (ofR wc1Z) db1) dbR1 dbC
  have a2 := dLim_add (DBound_cmul (ofR wc2Z) db2) dbR2 dbR1
  have a3 := dLim_add (DBound_cmul (ofR wc3Z) db3) (DBound_cmul (ofR wc4Z) db4S0) dbR2
  have m1 := dLim_cmul (ofR wc1Z) db1 (DBound_cmul (ofR wc1Z) db1)
  have m2 := dLim_cmul (ofR wc2Z) db2 (DBound_cmul (ofR wc2Z) db2)
  have m3 := dLim_cmul (ofR wc3Z) db3 (DBound_cmul (ofR wc3Z) db3)
  have m4 := dLim_cmul (ofR wc4Z) db4S0 (DBound_cmul (ofR wc4Z) db4S0)
  have t1 := tser_dlim sqS db1
  have t2 := tser_dlim (hqS 2) db2
  have t3 := tser_dlim (hqS 1) db3
  refine eqv_trans (gwPsi_split S0.adm) (eqv_trans (add_respects (eqv_trans c1 (eqv_trans a1 (add_respects
    (eqv_trans m1 (mul_respects (eqv_refl _) t1)) (eqv_trans a2 (add_respects (eqv_trans m2 (mul_respects (eqv_refl _) t2))
      (eqv_trans a3 (add_respects (eqv_trans m3 (mul_respects (eqv_refl _) t3))
        (eqv_trans m4 (mul_respects (eqv_refl _) wG0_eqv))))))))) (eqv_refl _)) ?_)
  refine eqv_trans (rq_add (rq_add (iq_rr (rq_refl _) (rq_refl _)) (rq_add (iq_rr (rq_refl _) (rq_refl _))
    (rq_add (iq_rr (rq_refl _) (rq_refl _)) (iq_rr (rq_refl _) (rq_refl _))))) (iq_rr (iq_rneg (rq_refl _)) gwInt0_S0)) ?_
  exact ofR_respR wPsiR0_alg

/-! ## The enclosure of `G₀` -/

theorem wD0_geo (n : Nat) : R.Le (R.abs (wD0 n)) (R.ofQ (mq 5 * qp7 n)) := by
  have t : ∀ (c : Q) (j : Nat) {b : Q}, 1 ≤ j → Q.Le (Q.abs c) b → R.Le (R.abs (R.ofQ c * wEj j n)) (R.ofQ (b * qp7 n)) :=
    fun c j b hj hb => R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (R.le_trans (rmul_le2 (R.abs_ofQ_le hb)
      (R.le_of_eqv_of_le (R.abs_of_nonneg (R.exp_nonneg _)) (wEj_geo j n hj))
      (R.ofQ_le (Q.le_trans (Q.abs_nonneg c) hb)) (R.abs_nonneg _)) (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _))))
  refine R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add (t (mq 4) 1 (b := mq 4) (Nat.le_refl _) (by decide))
      (t (-mq 1) 2 (b := mq 1) (by decide) (by decide))) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .add (.const (mq 4 * qp7 n)) (.const (mq 1 * qp7 n)))
    (e2 := .const (mq 5 * qp7 n)) fun v => by simp only [RE.ev]; generalize qp7 n = x; (unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, qr, mq, ofInt, invSucc, Int.natCast_mul]; push_cast; iring)

/-- The tail constant `5·hqT 2 (K+1)`. -/
abbrev gcT0 (K : Nat) : Q := hqT 2 (K + 1) * mq 5

theorem wf4Z_tb {K n : Nat} (h : K + 1 ≤ n) : R.Le (norm (wf4Z n)) (R.ofQ (gcT0 K * qp7 n)) := by
  refine R.le_of_eqv_of_le (norm_ofR _) (R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (R.le_trans
    (rmul_le2 (R.le_trans (R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le ((hqS 2).nonneg n)))) (R.ofQ_le (hq2_anti h)))
      (wD0_geo n) (R.ofQ_le ((hqS 2).nonneg _)) (R.abs_nonneg _)) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .mul (.const (hqT 2 (K + 1))) (.const (mq 5 * qp7 n)))
    (e2 := .const (hqT 2 (K + 1) * mq 5 * qp7 n)) fun v => by
      simp only [RE.ev]; generalize hqT 2 (K + 1) = a; generalize qp7 n = x; (unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, qr, mq, ofInt, invSucc, Int.natCast_mul]; push_cast; iring)

theorem tail_norm0 (K : Nat) : ∀ d, R.Le (norm (dsum wf4Z (K + d) + -dsum wf4Z K)) (R.ofQ (gcT0 K * tsQ K d))
  | 0 => R.le_trans (R.le_of_eqv (norm_zero_eqv (add_neg _)))
      (R.ofQ_le (Q.le_of_eqv (show Q.Eqv 0 (gcT0 K * tsQ K 0) by show Q.Eqv 0 (gcT0 K * 0); generalize gcT0 K = c; glq)))
  | d + 1 => by
    have ih := tail_norm0 K d
    have tb := wf4Z_tb (K := K) (n := K + d + 1) (by omega)
    show R.Le (norm (dsum wf4Z (K + d) + wf4Z (K + d + 1) + -dsum wf4Z K)) (R.ofQ (gcT0 K * (tsQ K d + qp7 (K + d + 1))))
    have e : Eqv (dsum wf4Z (K + d) + wf4Z (K + d + 1) + -dsum wf4Z K)
        ((dsum wf4Z (K + d) + -dsum wf4Z K) + wf4Z (K + d + 1)) :=
      CE.eqv [dsum wf4Z (K + d), wf4Z (K + d + 1), dsum wf4Z K]
        (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 2))) (e2 := .add (.add (.var 0) (.neg (.var 2))) (.var 1))
        (fun v => by cering) (fun v => by cering)
    refine R.le_of_eqv_of_le (norm_respects e) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add ih tb)
      (R.le_of_eqv ?_)))
    exact RE.eqv [] (e1 := .add (.const (gcT0 K * tsQ K d)) (.const (gcT0 K * qp7 (K + d + 1))))
      (e2 := .const (gcT0 K * (tsQ K d + qp7 (K + d + 1)))) fun v => by
        simp only [RE.ev]; generalize gcT0 K = c; generalize tsQ K d = x; generalize qp7 (K + d + 1) = y; glq

/-- `g_k = hqT 2 k·(4E₁ − E₂)`. -/
abbrev g0k (k : Nat) : R := R.ofQ ((hqS 2).t k) * wD0 k

def g0Rs : Nat → R
  | 0 => g0k 0
  | N + 1 => g0Rs N + g0k (N + 1)

theorem dsum_re4Z : ∀ N, R.Eqv (dsum wf4Z N).re (g0Rs N)
  | 0 => R.eqv_refl _
  | N + 1 => R.add_respects (dsum_re4Z N) (R.eqv_refl _)

/-- **`|G₀ − Σ_{k ≤ K} g_k| ≤ gcT0 K·7^{−K}/6`.** -/
theorem wG0_near (K : Nat) : R.Le (R.abs (wG0 + -g0Rs K)) (R.ofQ (gcT0 K * (qp7 K * invSucc 5))) := by
  have h := dlim_tail db4S0 K (T := gcT0 K * (qp7 K * invSucc 5)) fun d =>
    R.le_trans (tail_norm0 K d) (R.ofQ_le (Q.mul_le_mul_left' (Q.mul_nonneg ((hqS 2).nonneg _) (ofInt_nonneg _))
      (tsQ_le K d)))
  show R.Le (R.abs ((dLim wf4Z db4S0).re + -g0Rs K)) _
  exact R.le_trans (R.le_of_eqv (R.abs_respects (R.add_respects (R.eqv_refl _) (R.neg_respects
    (R.eqv_symm (dsum_re4Z K)))))) (R.le_trans (abs_re_le (dLim wf4Z db4S0 + -dsum wf4Z K)) h)

abbrev g0lo (k : Nat) : Q := hqT 2 k * (mq 4 * pnLo (gyj 1 k) + -mq 1 * pnHi (gyj 2 k))
abbrev g0hi (k : Nat) : Q := hqT 2 k * (mq 4 * pnHi (gyj 1 k) + -mq 1 * pnLo (gyj 2 k))

def g0ok (k : Nat) : Bool :=
  pnLoOK (gyj 1 k) && pnHiOK (gyj 1 k) && pnLoOK (gyj 2 k) && pnHiOK (gyj 2 k)

def g0chk : Nat → Bool
  | 0 => g0ok 0
  | n + 1 => g0chk n && g0ok (n + 1)

theorem g0q_alg (h a b : Q) : R.Eqv (R.ofQ (h * (mq 4 * a + -mq 1 * b)))
    (R.ofQ h * (R.ofQ (mq 4) * R.ofQ a + R.ofQ (-mq 1) * R.ofQ b)) :=
  RE.eqv [] (e1 := .const (h * (mq 4 * a + -mq 1 * b)))
    (e2 := .mul (.const h) (.add (.mul (.const (mq 4)) (.const a)) (.mul (.const (-mq 1)) (.const b)))) fun v => Q.eqv_refl _

theorem g0ok_spec {k : Nat} (h : g0ok k = true) : R.Le (R.ofQ (g0lo k)) (g0k k) ∧ R.Le (g0k k) (R.ofQ (g0hi k)) := by
  simp only [g0ok, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have l1 := R.le_of_le_of_eqv (pnLo_spec h1) (R.eqv_symm (ej_y 1 k))
  have u1 := R.le_of_eqv_of_le (ej_y 1 k) (pnHi_spec h2)
  have l2 := R.le_of_le_of_eqv (pnLo_spec h3) (R.eqv_symm (ej_y 2 k))
  have u2 := R.le_of_eqv_of_le (ej_y 2 k) (pnHi_spec h4)
  have hp : R.Le (R.ofQ 0) (R.ofQ ((hqS 2).t k)) := R.ofQ_le ((hqS 2).nonneg k)
  have h4p : R.Le (R.ofQ 0) (R.ofQ (mq 4)) := R.ofQ_le (ofInt_nonneg _)
  have c1 : Q.Le (-mq 1) 0 := by decide
  refine ⟨R.le_trans (R.le_of_eqv (g0q_alg _ _ _)) (R.mul_le_mul_left' hp (R.add_le_add
    (R.mul_le_mul_left' h4p l1) (negc_lo c1 u2))),
    R.le_trans (R.mul_le_mul_left' hp (R.add_le_add (R.mul_le_mul_left' h4p u1) (negc_hi c1 l2)))
      (R.le_of_eqv (R.eqv_symm (g0q_alg _ _ _)))⟩

theorem g0R_in (N : Nat) (h : g0chk N = true) :
    R.Le (R.ofQ (tqsum g0lo N)) (g0Rs N) ∧ R.Le (g0Rs N) (R.ofQ (tqsum g0hi N)) := by
  induction N with
  | zero => simp only [g0chk] at h; exact g0ok_spec h
  | succ N ih =>
    simp only [g0chk, Bool.and_eq_true] at h
    have ih' := ih h.1
    have t := g0ok_spec h.2
    exact ⟨R.le_trans (R.le_of_eqv (R.eqv_symm (tq_succ g0lo N))) (R.add_le_add ih'.1 t.1),
      R.le_trans (R.add_le_add ih'.2 t.2) (R.le_of_eqv (tq_succ g0hi N))⟩

def G0Lq : Q := tqsum g0lo 8 + -(gcT0 8 * (qp7 8 * invSucc 5))
def G0Uq : Q := tqsum g0hi 8 + gcT0 8 * (qp7 8 * invSucc 5)

theorem g0chk8 : g0chk 8 = true := by decide +kernel

/-- **`G₀ ∈ [G0Lq, G0Uq]`.** -/
theorem wG0_in : R.Le (R.ofQ G0Lq) wG0 ∧ R.Le wG0 (R.ofQ G0Uq) :=
  abs_enc (wG0_near 8) (g0R_in 8 g0chk8).1 (g0R_in 8 g0chk8).2

end Cx

end TDLean.Constructive
