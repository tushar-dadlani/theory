/-
  TDLean.Constructive.CxSpecPsiH -- **W928: the half-translate weight `cos(z/2)·h(z)`; its digamma term in closed form
  and enclosed** (move 10, family certificates; the `k = 3` rung `t = 0, ½, 1`).

  * **`Cx.SH`**: the spectral weight with `c₀ = 0`, `(λ, c) = (½, 1), (3/2, −3/2), (5/2, ½)`, i.e.
    `z⁴H = (e^{iz/2} + e^{−iz/2}) − (3/2)(e^{3iz/2} + e^{−3iz/2}) + ½(e^{5iz/2} + e^{−5iz/2}) = z⁴ cos(z/2)·h(z)`, the
    symmetrised Gram entry of `(hat, hat(x − ½))`; `g(0) = 23/48`, `M₀ = 0`, `M₁ = ½`; `Cx.gwInt0_SH` (`= 23π/48`).
  * `Cx.gwsF_splitH`: the `k`-th digamma term `= −(23π/48)·sqT k + (π/8)·hqT 1 k + (π/8)·hqT 2 k·(−E_{1/2} + (3/2)E_{3/2} − ½E_{5/2})`
    (`E_l = e^{l p_k}`, `Cx.wEh`); **`Cx.wGH`** `= Σ_k (k+¼)^{−4}(−e^{−(k+¼)} + (3/2)e^{−3(k+¼)} − ½e^{−5(k+¼)})`;
  * **`Cx.gwPsi_SH`**: `gwPsi SH.adm = (23π/48)(S − γ) + (π/8)ζ(3,¼) + (π/8)·G_H` (no `ζ(4,¼)`: `M₀ = 0`);
  * `Cx.eh_geo0` (`e^{p_n/2} ≤ 2^{−n}`), **`Cx.wGH_in`**: `G_H ∈ [GHLq, GHUq]` (13 terms plus a geometric tail).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxSpecHat
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- push_cast-free copy (core `push_cast` loops here). -/
local macro "qkhN" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, qr, mq, ofInt, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
    show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl, show (-1 : Q).num = -1 from rfl,
    show (-1 : Q).den = 1 from rfl]; (try iring)))


local macro "qkh" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, qr, mq, ofInt, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
    show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl, show (-1 : Q).num = -1 from rfl,
    show (-1 : Q).den = 1 from rfl]; (try push_cast); (try iring)))

/-! ## The weight `S_H` -/

/-- The frequency list of `cos(z/2)·h(z)`. -/
abbrev SHL : List (Q × Q) := [(invSucc 1, mq 1), (qr 3 1, -(qr 3 1)), (qr 5 1, invSucc 1)]

/-- **The spectral weight `S_H`** (`Σ c_j λ_j² = 1/4 − 27/8 + 25/8 = 0`). -/
def SH : Spec where
  L := SHL
  m2 := eqv_trans (spM2_q SHL) (ofR_respR (R.ofQ_eqv (by unfold Q.Eqv; decide)))

theorem SHpos : SpecPos SH.L := ⟨by decide, by decide, by decide, trivial⟩

theorem SHg0 : Q.Eqv (gS0q SH.L) (qr 23 47) := by unfold Q.Eqv; decide

/-- **`gwInt0 SH.adm = 23π/48`.** -/
theorem gwInt0_SH : Eqv (gwInt0 SH.adm) (ofR (R.pi * R.ofQ (qr 23 47))) :=
  eqv_trans (spInt0_val SH SHpos) (ofR_respR (R.mul_respects (R.eqv_refl _) (R.ofQ_eqv SHg0)))

/-! ## The `k`-th term -/

/-- `e^{l p_k}` in the form produced by `Cx.Jr1`. -/
abbrev wEh (l : Q) (k : Nat) : R := R.exp (-((R.ofQ 0 + R.ofQ (-l)) * pR k))

abbrev wc1H : R := R.ofQ (-(qr 23 47)) * R.pi
abbrev wc2H : R := R.ofQ 0 * R.pi
abbrev wc3H : R := R.ofQ (invSucc 7) * R.pi
abbrev wc4H : R := R.ofQ (invSucc 7) * R.pi

/-- `−E_{1/2} + (3/2)E_{3/2} − ½E_{5/2}`. -/
abbrev wDH (k : Nat) : R :=
  R.ofQ (-mq 1) * wEh (invSucc 1) k + R.ofQ (qr 3 1) * wEh (qr 3 1) k + R.ofQ (-invSucc 1) * wEh (qr 5 1) k

abbrev wf4H (k : Nat) : Cx := ofR (R.ofQ ((hqS 2).t k) * wDH k)

theorem JrS_SH (k : Nat) : JrS k SH.L = R.ofQ (mq 1) * Jr1 k (invSucc 1) + (R.ofQ (-(qr 3 1)) * Jr1 k (qr 3 1) +
    (R.ofQ (invSucc 1) * Jr1 k (qr 5 1) + R.ofQ 0)) := rfl

theorem wsF_realH (k : Nat) :
    R.Eqv (R.ofQ (invSucc k) * (R.pi * R.ofQ (qr 23 47)) + -(R.ofQ (mq 1) * Jr1 k (invSucc 1) + (R.ofQ (-(qr 3 1)) * Jr1 k (qr 3 1) +
      (R.ofQ (invSucc 1) * Jr1 k (qr 5 1) + R.ofQ 0))))
      (wc1H * R.ofQ (sqT k) + (wc2H * R.ofQ (hqT 2 k) + (wc3H * R.ofQ (hqT 1 k) + wc4H * (R.ofQ (hqT 2 k) * wDH k)))) :=
  RE.eqv [R.pi, wEh (invSucc 1) k, wEh (qr 3 1) k, wEh (qr 5 1) k] (e1 := .add (.mul (.const (invSucc k)) (.mul (.var 0) (.const (qr 23 47)))) (.neg (.add (.mul (.const (mq 1)) (.mul (.neg (.mul (.mul (.neg (.mul (.const (mq 2 * invSucc (4 * k))) (.const (mq 2 * invSucc (4 * k))))) (.const (mq 2 * invSucc (4 * k)))) (.const (mq 2 * invSucc (4 * k))))) (.add (.add (.add (.add (.mul (.mul (.const (2)) (.var 0)) (.var 1)) (.mul (.const (-mq 1)) (.mul (.const (2)) (.var 0)))) (.mul (.neg (.const (pyk k))) (.neg (.mul (.mul (.const (2)) (.var 0)) (.mul (.add (.const (0)) (.const (-invSucc 1))) (.const (1))))))) (.mul (.neg (.neg (.mul (.const (pyk k)) (.const (pyk k))))) (.mul (.mul (.const (2)) (.var 0)) (.mul (.neg (.mul (.add (.const (0)) (.const (-invSucc 1))) (.add (.const (0)) (.const (-invSucc 1))))) (.const (invSucc 1)))))) (.mul (.neg (.mul (.neg (.mul (.const (pyk k)) (.const (pyk k)))) (.const (pyk k)))) (.neg (.mul (.mul (.const (2)) (.var 0)) (.mul (.mul (.neg (.mul (.add (.const (0)) (.const (-invSucc 1))) (.add (.const (0)) (.const (-invSucc 1))))) (.add (.const (0)) (.const (-invSucc 1)))) (.const (invSucc 5))))))))) (.add (.mul (.const (-(qr 3 1))) (.mul (.neg (.mul (.mul (.neg (.mul (.const (mq 2 * invSucc (4 * k))) (.const (mq 2 * invSucc (4 * k))))) (.const (mq 2 * invSucc (4 * k)))) (.const (mq 2 * invSucc (4 * k))))) (.add (.add (.add (.add (.mul (.mul (.const (2)) (.var 0)) (.var 2)) (.mul (.const (-mq 1)) (.mul (.const (2)) (.var 0)))) (.mul (.neg (.const (pyk k))) (.neg (.mul (.mul (.const (2)) (.var 0)) (.mul (.add (.const (0)) (.const (-(qr 3 1)))) (.const (1))))))) (.mul (.neg (.neg (.mul (.const (pyk k)) (.const (pyk k))))) (.mul (.mul (.const (2)) (.var 0)) (.mul (.neg (.mul (.add (.const (0)) (.const (-(qr 3 1)))) (.add (.const (0)) (.const (-(qr 3 1)))))) (.const (invSucc 1)))))) (.mul (.neg (.mul (.neg (.mul (.const (pyk k)) (.const (pyk k)))) (.const (pyk k)))) (.neg (.mul (.mul (.const (2)) (.var 0)) (.mul (.mul (.neg (.mul (.add (.const (0)) (.const (-(qr 3 1)))) (.add (.const (0)) (.const (-(qr 3 1)))))) (.add (.const (0)) (.const (-(qr 3 1))))) (.const (invSucc 5))))))))) (.add (.mul (.const (invSucc 1)) (.mul (.neg (.mul (.mul (.neg (.mul (.const (mq 2 * invSucc (4 * k))) (.const (mq 2 * invSucc (4 * k))))) (.const (mq 2 * invSucc (4 * k)))) (.const (mq 2 * invSucc (4 * k))))) (.add (.add (.add (.add (.mul (.mul (.const (2)) (.var 0)) (.var 3)) (.mul (.const (-mq 1)) (.mul (.const (2)) (.var 0)))) (.mul (.neg (.const (pyk k))) (.neg (.mul (.mul (.const (2)) (.var 0)) (.mul (.add (.const (0)) (.const (-(qr 5 1)))) (.const (1))))))) (.mul (.neg (.neg (.mul (.const (pyk k)) (.const (pyk k))))) (.mul (.mul (.const (2)) (.var 0)) (.mul (.neg (.mul (.add (.const (0)) (.const (-(qr 5 1)))) (.add (.const (0)) (.const (-(qr 5 1)))))) (.const (invSucc 1)))))) (.mul (.neg (.mul (.neg (.mul (.const (pyk k)) (.const (pyk k)))) (.const (pyk k)))) (.neg (.mul (.mul (.const (2)) (.var 0)) (.mul (.mul (.neg (.mul (.add (.const (0)) (.const (-(qr 5 1)))) (.add (.const (0)) (.const (-(qr 5 1)))))) (.add (.const (0)) (.const (-(qr 5 1))))) (.const (invSucc 5))))))))) (.const (0))))))) (e2 := .add (.mul (.mul (.const (-(qr 23 47))) (.var 0)) (.const (sqT k))) (.add (.mul (.mul (.const (0)) (.var 0)) (.const (hqT 2 k))) (.add (.mul (.mul (.const (invSucc 7)) (.var 0)) (.const (hqT 1 k))) (.mul (.mul (.const (invSucc 7)) (.var 0)) (.mul (.const (hqT 2 k)) (.add (.add (.mul (.const (-mq 1)) (.var 1)) (.mul (.const (qr 3 1)) (.var 2))) (.mul (.const (-invSucc 1)) (.var 3)))))))) fun v => by
    simp only [RE.ev]; unfold Q.Eqv
    simp only [sqT, hqT, add_num, add_den, neg_num, neg_den, mul_num, mul_den, qr, mq, ofInt, invSucc,
      Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]
    iring

/-- **The `k`-th term of `S_H` in real form.** -/
theorem gwsF_splitH (k : Nat) :
    Eqv (LInt (gwsF SH.adm k) (gwsF_loc SH.adm k).2 (tdecay_m (gws_tpb SH.adm) k))
      (ofR wc1H * wf1 k + (ofR wc2H * wf2 k + (ofR wc3H * wf3 k + ofR wc4H * wf4H k))) := by
  refine eqv_trans (gwsF_realS SH SHpos k) (eqv_trans (rq_add (iq_rr (rq_refl _) gwInt0_SH) (iq_rneg (rq_refl _)))
    (eqv_trans (ofR_respR (R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects (R.eqv_refl _)))
      (wsF_realH k))) (eqv_symm ?_)))
  exact rq_add (iq_rr (rq_refl _) (rq_refl _)) (rq_add (iq_rr (rq_refl _) (rq_refl _))
    (rq_add (iq_rr (rq_refl _) (rq_refl _)) (iq_rr (rq_refl _) (rq_refl _))))

/-! ## Bounds of the exponential term -/

/-- `e^{l p_k} ≤ e^{p_k/2}` for `l ≥ ½`. -/
theorem wEh_le (l : Q) (hd : Q.Le 0 (l + -invSucc 1)) (n : Nat) : R.Le (wEh l n) (R.exp (R.ofQ (pyk n * invSucc 1))) := by
  refine R.exp_mono ?_
  have hp : R.Le (pR n) (R.ofQ 0) := R.ofQ_le (pyk_np n)
  refine R.le_trans (R.le_of_eqv (RE.eqv [pR n] (e1 := .neg (.mul (.add (.const 0) (.const (-l))) (.var 0)))
    (e2 := .add (.mul (.const (invSucc 1)) (.var 0)) (.mul (.const (l + -invSucc 1)) (.var 0))) fun v => by
      simp only [RE.ev]; generalize l = a; generalize v 0 = x; glq)) ?_
  refine R.le_trans (R.add_le_add (R.le_refl _) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le hd) hp)
    (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (l + -invSucc 1)) (.const 0)) (e2 := .const 0) fun v => by
      simp only [RE.ev]; generalize l + -invSucc 1 = a; glq)))) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .add (.mul (.const (invSucc 1)) (.const (pyk n))) (.const 0)) (e2 := .const (pyk n * invSucc 1))
    fun v => by simp only [RE.ev]; generalize pyk n = a; glq

theorem eh_le1 (n : Nat) : R.Le (R.exp (R.ofQ (pyk n * invSucc 1))) (R.ofQ 1) :=
  exp_le1 (R.ofQ_le (Q.le_trans (Q.le_of_eqv (show Q.Eqv (pyk n * invSucc 1) (invSucc 1 * pyk n) by
    generalize pyk n = a; glq)) (Q.le_trans (Q.mul_le_mul_left' (invSucc_nonneg 1) (pyk_np n))
      (Q.le_of_eqv (by unfold Q.Eqv; decide)))))

theorem wDH_bd (k : Nat) : R.Le (R.abs (wDH k)) (R.ofQ (mq 3)) := by
  have t : ∀ (c l : Q) {b : Q}, Q.Le 0 (l + -invSucc 1) → Q.Le (Q.abs c) b → R.Le (R.abs (R.ofQ c * wEh l k)) (R.ofQ b) :=
    fun c l b hl hb => R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (R.le_trans (rmul_le2 (R.abs_ofQ_le hb)
      (R.le_of_eqv_of_le (R.abs_of_nonneg (R.exp_nonneg _)) (R.le_trans (wEh_le l hl k) (R.le_trans (eh_le1 k)
        (R.ofQ_le (by decide : Q.Le 1 (mq 1))))))
      (R.ofQ_le (Q.le_trans (Q.abs_nonneg c) hb)) (R.abs_nonneg _)) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const b)
        (.const (mq 1))) (e2 := .const b) fun v => by simp only [RE.ev]; generalize b = x; glq)))
  refine R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (R.abs_add_le _ _)
    (R.add_le_add (t (-mq 1) (invSucc 1) (b := mq 1) (by decide) (by decide))
      (t (qr 3 1) (qr 3 1) (b := qr 3 1) (by decide) (by decide))))
    (t (-invSucc 1) (qr 5 1) (b := invSucc 1) (by decide) (by decide))) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .add (.add (.const (mq 1)) (.const (qr 3 1))) (.const (invSucc 1))) (e2 := .const (mq 3))
    fun v => by qkh

theorem pdb4H_alg (k : Nat) : R.Eqv (R.ofQ (mq 256 * (invSucc k * invSucc k)) * R.ofQ (mq 3))
    (R.ofQ (mq 768) * r2 k) :=
  R.eqv_trans (RE.eqv [] (e1 := .mul (.const (mq 256 * (invSucc k * invSucc k))) (.const (mq 3)))
    (e2 := .mul (.const (mq 768)) (.const (invSucc k * invSucc k))) fun v => by qkhN)
    (R.mul_respects (R.eqv_refl _) (R.eqv_symm (r2_eqv k)))

theorem db4SH : DBound wf4H 768 0 := fun k =>
  R.le_of_eqv_of_le (norm_ofR _) (R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (R.le_trans
    (rmul_le2 (R.le_trans (R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le ((hqS 2).nonneg k)))) (R.ofQ_le (h2_db k)))
      (wDH_bd k) (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _))))
      (R.abs_nonneg _)) (R.le_of_eqv (pdb4H_alg k))))

/-- **`G_H = Σ_k (k+¼)^{−4}(−e^{−(k+¼)} + (3/2)e^{−3(k+¼)} − ½e^{−5(k+¼)})`.** -/
def wGH : R := (dLim wf4H db4SH).re

theorem wGH_eqv : Eqv (dLim wf4H db4SH) (ofR wGH) := dlim_real db4SH fun _ => R.eqv_refl _

/-! ## The value -/

/-- **The closed form** `(23π/48)(S − γ) + (π/8)ζ(3,¼) + (π/8)G_H`. -/
abbrev wPsiRH : R :=
  R.ofQ (qr 23 47) * R.pi * (digS + -eulerGamma.re) + R.ofQ (invSucc 7) * R.pi * hurQ 1 + R.ofQ (invSucc 7) * R.pi * wGH

theorem wPsiRH_alg :
    R.Eqv ((wc1H * sqS.toR + (wc2H * (hqS 2).toR + (wc3H * (hqS 1).toR + wc4H * wGH))) +
      -eulerGamma.re * (R.pi * R.ofQ (qr 23 47))) wPsiRH :=
  RE.eqv [R.pi, sqS.toR, (hqS 2).toR, (hqS 1).toR, wGH, eulerGamma.re]
    (e1 := .add (.add (.mul (.mul (.const (-(qr 23 47))) (.var 0)) (.var 1)) (.add (.mul (.mul (.const 0) (.var 0)) (.var 2))
      (.add (.mul (.mul (.const (invSucc 7)) (.var 0)) (.var 3)) (.mul (.mul (.const (invSucc 7)) (.var 0)) (.var 4)))))
      (.mul (.neg (.var 5)) (.mul (.var 0) (.const (qr 23 47)))))
    (e2 := .add (.add (.mul (.mul (.const (qr 23 47)) (.var 0)) (.add (.neg (.var 1)) (.neg (.var 5))))
      (.mul (.mul (.const (invSucc 7)) (.var 0)) (.var 3))) (.mul (.mul (.const (invSucc 7)) (.var 0)) (.var 4))) fun v => by qkh

/-- **The digamma term of `S_H`**: `gwPsi SH.adm = (23π/48)(S − γ) + (π/8)ζ(3,¼) + (π/8)G_H`. -/
theorem gwPsi_SH : Eqv (gwPsi SH.adm) (ofR wPsiRH) := by
  have dbR2 := DBound_add (DBound_cmul (ofR wc3H) db3) (DBound_cmul (ofR wc4H) db4SH)
  have dbR1 := DBound_add (DBound_cmul (ofR wc2H) db2) dbR2
  have dbC := DBound_add (DBound_cmul (ofR wc1H) db1) dbR1
  have c1 := dLim_congr (lint_dbound (fun k => (gwsF_loc SH.adm k).2) (gws_tpb SH.adm)) dbC gwsF_splitH
  have a1 := dLim_add (DBound_cmul (ofR wc1H) db1) dbR1 dbC
  have a2 := dLim_add (DBound_cmul (ofR wc2H) db2) dbR2 dbR1
  have a3 := dLim_add (DBound_cmul (ofR wc3H) db3) (DBound_cmul (ofR wc4H) db4SH) dbR2
  have m1 := dLim_cmul (ofR wc1H) db1 (DBound_cmul (ofR wc1H) db1)
  have m2 := dLim_cmul (ofR wc2H) db2 (DBound_cmul (ofR wc2H) db2)
  have m3 := dLim_cmul (ofR wc3H) db3 (DBound_cmul (ofR wc3H) db3)
  have m4 := dLim_cmul (ofR wc4H) db4SH (DBound_cmul (ofR wc4H) db4SH)
  have t1 := tser_dlim sqS db1
  have t2 := tser_dlim (hqS 2) db2
  have t3 := tser_dlim (hqS 1) db3
  refine eqv_trans (gwPsi_split SH.adm) (eqv_trans (add_respects (eqv_trans c1 (eqv_trans a1 (add_respects
    (eqv_trans m1 (mul_respects (eqv_refl _) t1)) (eqv_trans a2 (add_respects (eqv_trans m2 (mul_respects (eqv_refl _) t2))
      (eqv_trans a3 (add_respects (eqv_trans m3 (mul_respects (eqv_refl _) t3))
        (eqv_trans m4 (mul_respects (eqv_refl _) wGH_eqv))))))))) (eqv_refl _)) ?_)
  refine eqv_trans (rq_add (rq_add (iq_rr (rq_refl _) (rq_refl _)) (rq_add (iq_rr (rq_refl _) (rq_refl _))
    (rq_add (iq_rr (rq_refl _) (rq_refl _)) (iq_rr (rq_refl _) (rq_refl _))))) (iq_rr (iq_rneg (rq_refl _)) gwInt0_SH)) ?_
  exact ofR_respR wPsiRH_alg

/-! ## Geometric bound, ratio `1/2` -/

/-- `2^{−n}`. -/
def qp2 : Nat → Q
  | 0 => 1
  | n + 1 => qp2 n * invSucc 1

theorem qp2_nn : ∀ n, Q.Le 0 (qp2 n)
  | 0 => by unfold Q.Le; decide
  | n + 1 => Q.mul_nonneg (qp2_nn n) (invSucc_nonneg 1)

theorem em1_le : R.Le (R.exp (-R.ofQ (mq 1))) (R.ofQ (invSucc 1)) :=
  R.le_trans (pnHi_spec (by decide +kernel)) (R.ofQ_le (by decide +kernel))

theorem eh_geo0 : ∀ n, R.Le (R.exp (R.ofQ (pyk n * invSucc 1))) (R.ofQ (qp2 n))
  | 0 => eh_le1 0
  | n + 1 => by
    have e : R.Eqv (R.ofQ (pyk (n + 1) * invSucc 1)) (R.ofQ (pyk n * invSucc 1) + -R.ofQ (mq 1)) :=
      RE.eqv [] (e1 := .const (pyk (n + 1) * invSucc 1)) (e2 := .add (.const (pyk n * invSucc 1)) (.neg (.const (mq 1))))
        fun v => by qkh
    exact R.le_trans (R.le_of_eqv (R.eqv_trans (R.exp_respects e) (R.exp_add _ _)))
      (R.le_trans (rmul_le2 (eh_geo0 n) em1_le (R.ofQ_le (qp2_nn n)) (R.exp_nonneg _))
        (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _))))

/-- `Σ_{n=a+1}^{a+d} 2^{−n}`. -/
def tsQ2 (a : Nat) : Nat → Q
  | 0 => 0
  | d + 1 => tsQ2 a d + qp2 (a + d + 1)

theorem tsQ2_eq (a : Nat) : ∀ d, Q.Eqv (tsQ2 a d + qp2 (a + d)) (qp2 a)
  | 0 => by show Q.Eqv (0 + qp2 a) _; generalize qp2 a = x; glq
  | d + 1 => by
    have ih := tsQ2_eq a d
    show Q.Eqv ((tsQ2 a d + qp2 (a + d) * invSucc 1) + qp2 (a + d) * invSucc 1) _
    generalize tsQ2 a d = X at ih ⊢
    generalize qp2 (a + d) = y at ih ⊢
    exact Q.eqv_trans (by glq : Q.Eqv ((X + y * invSucc 1) + y * invSucc 1) (X + y)) ih

theorem tsQ2_le (a d : Nat) : Q.Le (tsQ2 a d) (qp2 a) :=
  Q.le_trans (Q.le_add_of_nonneg_right (qp2_nn _)) (Q.le_of_eqv (tsQ2_eq a d))

theorem wDH_geo (n : Nat) : R.Le (R.abs (wDH n)) (R.ofQ (mq 3 * qp2 n)) := by
  have t : ∀ (c l : Q) {b : Q}, Q.Le 0 (l + -invSucc 1) → Q.Le (Q.abs c) b →
      R.Le (R.abs (R.ofQ c * wEh l n)) (R.ofQ (b * qp2 n)) :=
    fun c l b hl hb => R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (R.le_trans (rmul_le2 (R.abs_ofQ_le hb)
      (R.le_of_eqv_of_le (R.abs_of_nonneg (R.exp_nonneg _)) (R.le_trans (wEh_le l hl n) (eh_geo0 n)))
      (R.ofQ_le (Q.le_trans (Q.abs_nonneg c) hb)) (R.abs_nonneg _)) (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _))))
  refine R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (R.abs_add_le _ _)
    (R.add_le_add (t (-mq 1) (invSucc 1) (b := mq 1) (by decide) (by decide))
      (t (qr 3 1) (qr 3 1) (b := qr 3 1) (by decide) (by decide))))
    (t (-invSucc 1) (qr 5 1) (b := invSucc 1) (by decide) (by decide))) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .add (.add (.const (mq 1 * qp2 n)) (.const (qr 3 1 * qp2 n))) (.const (invSucc 1 * qp2 n)))
    (e2 := .const (mq 3 * qp2 n)) fun v => by simp only [RE.ev]; generalize qp2 n = x; (unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, qr, mq, ofInt, invSucc, Int.natCast_mul]; push_cast; iring)

/-- The tail constant `3·hqT 2 (K+1)`. -/
abbrev gcTH (K : Nat) : Q := hqT 2 (K + 1) * mq 3

theorem wf4H_tb {K n : Nat} (h : K + 1 ≤ n) : R.Le (norm (wf4H n)) (R.ofQ (gcTH K * qp2 n)) := by
  refine R.le_of_eqv_of_le (norm_ofR _) (R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (R.le_trans
    (rmul_le2 (R.le_trans (R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le ((hqS 2).nonneg n)))) (R.ofQ_le (hq2_anti h)))
      (wDH_geo n) (R.ofQ_le ((hqS 2).nonneg _)) (R.abs_nonneg _)) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .mul (.const (hqT 2 (K + 1))) (.const (mq 3 * qp2 n)))
    (e2 := .const (hqT 2 (K + 1) * mq 3 * qp2 n)) fun v => by
      simp only [RE.ev]; generalize hqT 2 (K + 1) = a; generalize qp2 n = x; (unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, qr, mq, ofInt, invSucc, Int.natCast_mul]; push_cast; iring)

theorem tail_normH (K : Nat) : ∀ d, R.Le (norm (dsum wf4H (K + d) + -dsum wf4H K)) (R.ofQ (gcTH K * tsQ2 K d))
  | 0 => R.le_trans (R.le_of_eqv (norm_zero_eqv (add_neg _)))
      (R.ofQ_le (Q.le_of_eqv (show Q.Eqv 0 (gcTH K * tsQ2 K 0) by show Q.Eqv 0 (gcTH K * 0); generalize gcTH K = c; glq)))
  | d + 1 => by
    have ih := tail_normH K d
    have tb := wf4H_tb (K := K) (n := K + d + 1) (by omega)
    show R.Le (norm (dsum wf4H (K + d) + wf4H (K + d + 1) + -dsum wf4H K)) (R.ofQ (gcTH K * (tsQ2 K d + qp2 (K + d + 1))))
    have e : Eqv (dsum wf4H (K + d) + wf4H (K + d + 1) + -dsum wf4H K)
        ((dsum wf4H (K + d) + -dsum wf4H K) + wf4H (K + d + 1)) :=
      CE.eqv [dsum wf4H (K + d), wf4H (K + d + 1), dsum wf4H K]
        (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 2))) (e2 := .add (.add (.var 0) (.neg (.var 2))) (.var 1))
        (fun v => by cering) (fun v => by cering)
    refine R.le_of_eqv_of_le (norm_respects e) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add ih tb)
      (R.le_of_eqv ?_)))
    exact RE.eqv [] (e1 := .add (.const (gcTH K * tsQ2 K d)) (.const (gcTH K * qp2 (K + d + 1))))
      (e2 := .const (gcTH K * (tsQ2 K d + qp2 (K + d + 1)))) fun v => by
        simp only [RE.ev]; generalize gcTH K = c; generalize tsQ2 K d = x; generalize qp2 (K + d + 1) = y; glq

abbrev gHk (k : Nat) : R := R.ofQ ((hqS 2).t k) * wDH k

def gHRs : Nat → R
  | 0 => gHk 0
  | N + 1 => gHRs N + gHk (N + 1)

theorem dsum_re4H : ∀ N, R.Eqv (dsum wf4H N).re (gHRs N)
  | 0 => R.eqv_refl _
  | N + 1 => R.add_respects (dsum_re4H N) (R.eqv_refl _)

/-- **`|G_H − Σ_{k ≤ K} g_k| ≤ gcTH K·2^{−K}`.** -/
theorem wGH_near (K : Nat) : R.Le (R.abs (wGH + -gHRs K)) (R.ofQ (gcTH K * qp2 K)) := by
  have h := dlim_tail db4SH K (T := gcTH K * qp2 K) fun d =>
    R.le_trans (tail_normH K d) (R.ofQ_le (Q.mul_le_mul_left' (Q.mul_nonneg ((hqS 2).nonneg _) (ofInt_nonneg _))
      (tsQ2_le K d)))
  show R.Le (R.abs ((dLim wf4H db4SH).re + -gHRs K)) _
  exact R.le_trans (R.le_of_eqv (R.abs_respects (R.add_respects (R.eqv_refl _) (R.neg_respects
    (R.eqv_symm (dsum_re4H K)))))) (R.le_trans (abs_re_le (dLim wf4H db4SH + -dsum wf4H K)) h)

/-- `l·(2k + ½)`. -/
abbrev gyh (l : Q) (k : Nat) : Q := -(l * pyk k)

theorem eh_y (l : Q) (k : Nat) : R.Eqv (wEh l k) (R.exp (-R.ofQ (gyh l k))) :=
  R.exp_respects (RE.eqv [] (e1 := .neg (.mul (.add (.const 0) (.const (-l))) (.const (pyk k))))
    (e2 := .neg (.const (-(l * pyk k)))) fun v => by simp only [RE.ev]; generalize l = a; generalize pyk k = b; glq)

abbrev gHlo (k : Nat) : Q :=
  hqT 2 k * (-mq 1 * pnHi (gyh (invSucc 1) k) + qr 3 1 * pnLo (gyh (qr 3 1) k) + -invSucc 1 * pnHi (gyh (qr 5 1) k))
abbrev gHhi (k : Nat) : Q :=
  hqT 2 k * (-mq 1 * pnLo (gyh (invSucc 1) k) + qr 3 1 * pnHi (gyh (qr 3 1) k) + -invSucc 1 * pnLo (gyh (qr 5 1) k))

def gHok (k : Nat) : Bool :=
  pnLoOK (gyh (invSucc 1) k) && pnHiOK (gyh (invSucc 1) k) && pnLoOK (gyh (qr 3 1) k) && pnHiOK (gyh (qr 3 1) k) &&
    pnLoOK (gyh (qr 5 1) k) && pnHiOK (gyh (qr 5 1) k)

def gHchk : Nat → Bool
  | 0 => gHok 0
  | n + 1 => gHchk n && gHok (n + 1)

theorem gHq_alg (h a b c : Q) : R.Eqv (R.ofQ (h * (-mq 1 * a + qr 3 1 * b + -invSucc 1 * c)))
    (R.ofQ h * (R.ofQ (-mq 1) * R.ofQ a + R.ofQ (qr 3 1) * R.ofQ b + R.ofQ (-invSucc 1) * R.ofQ c)) :=
  RE.eqv [] (e1 := .const (h * (-mq 1 * a + qr 3 1 * b + -invSucc 1 * c)))
    (e2 := .mul (.const h) (.add (.add (.mul (.const (-mq 1)) (.const a)) (.mul (.const (qr 3 1)) (.const b)))
      (.mul (.const (-invSucc 1)) (.const c)))) fun v => Q.eqv_refl _

theorem gHok_spec {k : Nat} (h : gHok k = true) : R.Le (R.ofQ (gHlo k)) (gHk k) ∧ R.Le (gHk k) (R.ofQ (gHhi k)) := by
  simp only [gHok, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have l1 := R.le_of_le_of_eqv (pnLo_spec h1) (R.eqv_symm (eh_y (invSucc 1) k))
  have u1 := R.le_of_eqv_of_le (eh_y (invSucc 1) k) (pnHi_spec h2)
  have l2 := R.le_of_le_of_eqv (pnLo_spec h3) (R.eqv_symm (eh_y (qr 3 1) k))
  have u2 := R.le_of_eqv_of_le (eh_y (qr 3 1) k) (pnHi_spec h4)
  have l3 := R.le_of_le_of_eqv (pnLo_spec h5) (R.eqv_symm (eh_y (qr 5 1) k))
  have u3 := R.le_of_eqv_of_le (eh_y (qr 5 1) k) (pnHi_spec h6)
  have hp : R.Le (R.ofQ 0) (R.ofQ ((hqS 2).t k)) := R.ofQ_le ((hqS 2).nonneg k)
  have h3p : R.Le (R.ofQ 0) (R.ofQ (qr 3 1)) := R.ofQ_le (by decide)
  have c1 : Q.Le (-mq 1) 0 := by decide
  have c2 : Q.Le (-invSucc 1) 0 := by decide
  refine ⟨R.le_trans (R.le_of_eqv (gHq_alg _ _ _ _)) (R.mul_le_mul_left' hp (R.add_le_add (R.add_le_add
    (negc_lo c1 u1) (R.mul_le_mul_left' h3p l2)) (negc_lo c2 u3))),
    R.le_trans (R.mul_le_mul_left' hp (R.add_le_add (R.add_le_add (negc_hi c1 l1) (R.mul_le_mul_left' h3p u2))
      (negc_hi c2 l3))) (R.le_of_eqv (R.eqv_symm (gHq_alg _ _ _ _)))⟩

theorem gHR_in (N : Nat) (h : gHchk N = true) :
    R.Le (R.ofQ (tqsum gHlo N)) (gHRs N) ∧ R.Le (gHRs N) (R.ofQ (tqsum gHhi N)) := by
  induction N with
  | zero => simp only [gHchk] at h; exact gHok_spec h
  | succ N ih =>
    simp only [gHchk, Bool.and_eq_true] at h
    have ih' := ih h.1
    have t := gHok_spec h.2
    exact ⟨R.le_trans (R.le_of_eqv (R.eqv_symm (tq_succ gHlo N))) (R.add_le_add ih'.1 t.1),
      R.le_trans (R.add_le_add ih'.2 t.2) (R.le_of_eqv (tq_succ gHhi N))⟩

def GHLq : Q := tqsum gHlo 12 + -(gcTH 12 * qp2 12)
def GHUq : Q := tqsum gHhi 12 + gcTH 12 * qp2 12

theorem gHchk12 : gHchk 12 = true := by decide +kernel

/-- **`G_H ∈ [GHLq, GHUq]`.** -/
theorem wGH_in : R.Le (R.ofQ GHLq) wGH ∧ R.Le wGH (R.ofQ GHUq) :=
  abs_enc (wGH_near 12) (gHR_in 12 gHchk12).1 (gHR_in 12 gHchk12).2

end Cx

end TDLean.Constructive
