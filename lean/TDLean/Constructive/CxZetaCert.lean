/-
  TDLean.Constructive.CxZetaCert -- **a kernel certificate for `ζ(s)` at rational `s`, and for `ζ(1/2 + it)`**
  (W571, second half). From the term boxes of `CxZetaBox` and the sharp Euler–Maclaurin tail of `CxEMTay`:
  the datum `Cx.ZD` (head length `N₀`, `‖s‖ ≤ S`, `1/(s−1)` as a rational complex number, the term data and their
  boxes) is checked by `Cx.zdOK` together with one kernel call per term (`Cx.ZDTerms`), and under it `ζ_E(s)` lies in
  the box `Cx.zdBox` (`Cx.zetaE_box`). The three correction terms at
  `N₀ + 1` are rational multiples of the single box of `(N₀+2)^{−s}` (`Cx.npow_sub_one`, `Cx.npow_succ_s`), the
  inverse `1/(s−1)` is identified with its rational value by uniqueness (`Cx.inv_cqc`), the exact Taylor
  coefficients `S_k(s)` are evaluated in rational complex arithmetic (`Cx.emS_cq`), and the tail bound
  `Cx.emtail_tay` becomes a rational number `Cx.zdTail` (`Cx.tail_box`). On the critical line
  `ζ_E = ζ_C = ζ(1/2 + it)` (`Cx.zetaE_eqv_zetaC`), so **`ζ(1/2 + it) ∈ zdBox`** (`Cx.zline_box`) for every rational
  `t ≥ 0` whose certificate checks -- about `2t` terms, each four exponential and two trigonometric enclosures,
  a few seconds of kernel time at `t = 30`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZetaBox
import TDLean.Constructive.CxEMAgree
import TDLean.Constructive.CxHardyZ
import TDLean.Constructive.CxZetaLip
import TDLean.Constructive.CxRHalf
import TDLean.Constructive.CxKnData
import TDLean.Constructive.Tagged

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Rational complex evaluation of the Euler–Maclaurin coefficients -/

/-- `cqc (1, 0) = 1`, `cqc (q, 0) = ofR q` definitionally. -/
abbrev qc1 : CQ := ((1 : Q), (0 : Q))
abbrev qcR (a : Q) : CQ := (a, (0 : Q))

def qcPow (c : CQ) : Nat → CQ
  | 0 => qc1
  | k + 1 => qcMul (qcPow c k) c

theorem pow_cq (c : CQ) : ∀ k, Eqv (pow (cqc c) k) (cqc (qcPow c k))
  | 0 => eqv_refl _
  | k + 1 => eqv_trans (mul_respects (pow_cq c k) (eqv_refl _)) (eqv_symm (qcMul_spec _ _))

abbrev emAQ (c : CQ) : CQ := qcMul (qcAdd c (qcNeg qc1)) (qcR (invSucc 1))
abbrev emBQ (c : CQ) : CQ := qcMul (qcMul c (qcAdd c (qcNeg qc1))) (qcR (invSucc 11))
abbrev emc1Q (c : CQ) : CQ := qcAdd (emAQ c) (qcAdd (emBQ c) (emBQ c))
abbrev emc2Q (c : CQ) : CQ := qcNeg (emBQ c)
abbrev emc3Q (c : CQ) : CQ := qcAdd (qcAdd (emAQ c) (emBQ c)) qc1
abbrev emc4Q (c : CQ) : CQ := qcAdd (qcNeg (emAQ c)) (qcNeg (qcAdd (emBQ c) (emBQ c)))
abbrev emc5Q (c : CQ) : CQ := emBQ c
abbrev emb3Q (c : CQ) : CQ := qcAdd qc1 (qcNeg c)
abbrev emb4Q (c : CQ) : CQ := qcNeg c
abbrev emb5Q (c : CQ) : CQ := qcNeg (qcAdd c qc1)

/-- `S_k(s)` in rational complex arithmetic. -/
def emSQ (c : CQ) (k : Nat) : CQ :=
  qcAdd (qcAdd (qcAdd (qcAdd (qcMul (emc1Q c) (qcPow qc1 k)) (qcMul (emc2Q c) (qcPow (qcR 2) k)))
    (qcMul (emc3Q c) (qcPow (emb3Q c) k))) (qcMul (emc4Q c) (qcPow (emb4Q c) k))) (qcMul (emc5Q c) (qcPow (emb5Q c) k))

theorem term_cq {z w : Cx} {a b : CQ} (hz : Eqv z (cqc a)) (hw : Eqv w (cqc b)) (k : Nat) :
    Eqv (z * pow w k) (cqc (qcMul a (qcPow b k))) :=
  eqv_trans (mul_respects hz (eqv_trans (pow_respects hw k) (pow_cq b k))) (eqv_symm (qcMul_spec _ _))

section Coef
variable {s : Cx} {c : CQ} (hs : Eqv s (cqc c))
include hs

theorem sm1_cq : Eqv (s + -ofR (R.ofQ 1)) (cqc (qcAdd c (qcNeg qc1))) :=
  eqv_symm (eqv_trans (qcAdd_spec _ _) (add_respects (eqv_symm hs) (qcNeg_spec _)))

theorem emA_cq : Eqv (emA s) (cqc (emAQ c)) :=
  eqv_symm (eqv_trans (qcMul_spec _ _) (mul_respects (eqv_symm (sm1_cq hs)) (eqv_refl _)))

theorem emB_cq : Eqv (emB s) (cqc (emBQ c)) :=
  eqv_symm (eqv_trans (qcMul_spec _ _) (mul_respects (eqv_trans (qcMul_spec _ _)
    (mul_respects (eqv_symm hs) (eqv_symm (sm1_cq hs)))) (eqv_refl _)))

theorem emc5_cq : Eqv (emc5 s) (cqc (emc5Q c)) := emB_cq hs

theorem emc1_cq : Eqv (emc1 s) (cqc (emc1Q c)) :=
  eqv_symm (eqv_trans (qcAdd_spec _ _) (add_respects (eqv_symm (emA_cq hs)) (eqv_trans (qcAdd_spec _ _)
    (add_respects (eqv_symm (emB_cq hs)) (eqv_symm (emB_cq hs))))))

theorem emc2_cq : Eqv (emc2 s) (cqc (emc2Q c)) :=
  eqv_symm (eqv_trans (qcNeg_spec _) (neg_respects (eqv_symm (emB_cq hs))))

theorem emc3_cq : Eqv (emc3 s) (cqc (emc3Q c)) :=
  eqv_symm (eqv_trans (qcAdd_spec _ _) (add_respects (eqv_trans (qcAdd_spec _ _)
    (add_respects (eqv_symm (emA_cq hs)) (eqv_symm (emB_cq hs)))) (eqv_refl _)))

theorem emc4_cq : Eqv (emc4 s) (cqc (emc4Q c)) :=
  eqv_symm (eqv_trans (qcAdd_spec _ _) (add_respects (eqv_trans (qcNeg_spec _) (neg_respects (eqv_symm (emA_cq hs))))
    (eqv_trans (qcNeg_spec _) (neg_respects (eqv_trans (qcAdd_spec _ _)
      (add_respects (eqv_symm (emB_cq hs)) (eqv_symm (emB_cq hs))))))))

theorem emb3_cq : Eqv (emb3 s) (cqc (emb3Q c)) :=
  eqv_symm (eqv_trans (qcAdd_spec _ _) (add_respects (eqv_refl _) (eqv_trans (qcNeg_spec _) (neg_respects (eqv_symm hs)))))

theorem emb4_cq : Eqv (emb4 s) (cqc (emb4Q c)) :=
  eqv_symm (eqv_trans (qcNeg_spec _) (neg_respects (eqv_symm hs)))

theorem emb5_cq : Eqv (emb5 s) (cqc (emb5Q c)) :=
  eqv_symm (eqv_trans (qcNeg_spec _) (neg_respects (eqv_trans (qcAdd_spec _ _) (add_respects (eqv_symm hs) (eqv_refl _)))))

/-- **`S_k(s)` is the rational complex number `emSQ c k`.** -/
theorem emS_cq (k : Nat) : Eqv (emS s k) (cqc (emSQ c k)) := by
  have t1 : Eqv (emc1 s * pow emb1 k) (cqc (qcMul (emc1Q c) (qcPow qc1 k))) := term_cq (emc1_cq hs) (eqv_refl (cqc qc1)) k
  have t2 : Eqv (emc2 s * pow emb2 k) (cqc (qcMul (emc2Q c) (qcPow (qcR 2) k))) :=
    term_cq (emc2_cq hs) (eqv_refl (cqc (qcR 2))) k
  have t3 : Eqv (emc3 s * pow (emb3 s) k) (cqc (qcMul (emc3Q c) (qcPow (emb3Q c) k))) := term_cq (emc3_cq hs) (emb3_cq hs) k
  have t4 : Eqv (emc4 s * pow (emb4 s) k) (cqc (qcMul (emc4Q c) (qcPow (emb4Q c) k))) := term_cq (emc4_cq hs) (emb4_cq hs) k
  have t5 : Eqv (emc5 s * pow (emb5 s) k) (cqc (qcMul (emc5Q c) (qcPow (emb5Q c) k))) := term_cq (emc5_cq hs) (emb5_cq hs) k
  have a12 := eqv_trans (add_respects t1 t2) (eqv_symm (qcAdd_spec _ _))
  have a123 := eqv_trans (add_respects a12 t3) (eqv_symm (qcAdd_spec _ _))
  have a1234 := eqv_trans (add_respects a123 t4) (eqv_symm (qcAdd_spec _ _))
  exact eqv_trans (add_respects a1234 t5) (eqv_symm (qcAdd_spec _ _))

/-- **`1/(s−1)` is the rational complex number `iv`** once `(s−1)·iv = 1` checks. -/
theorem inv_cqc (a : Apart0 (s + -ofR (R.ofQ 1))) {iv : CQ} (h1 : Q.Eqv (qcMul (qcAdd c (qcNeg qc1)) iv).1 1)
    (h2 : Q.Eqv (qcMul (qcAdd c (qcNeg qc1)) iv).2 0) : Eqv (inv (s + -ofR (R.ofQ 1)) a) (cqc iv) :=
  inv_unique (mul_inv _ a) (eqv_trans (mul_respects (sm1_cq hs) (eqv_refl _))
    (eqv_trans (eqv_symm (qcMul_spec _ _)) (cq_respects h1 h2)))

end Coef

/-! ## The correction terms -/

/-- `(n+1)^{−(s−1)} = (n+1) (n+1)^{−s}`. -/
theorem npow_sub_one (s : Cx) (n : Nat) :
    Eqv (npow (s + -ofR (R.ofQ 1)) n) (npow s n * cqc (qcR (mq (n + 1)))) := by
  have e : Eqv (s + -ofR (R.ofQ 1)) (s + ofR (-(R.ofQ 1))) :=
    ⟨R.eqv_refl _, RE.eqv [s.im] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .add (.var 0) (.const 0)) fun v => by zq⟩
  have e2 : R.Eqv (R.exp (-(-(R.ofQ 1) * R.lnat n))) (R.ofQ (mq (n + 1))) :=
    R.eqv_trans (R.exp_respects (RE.eqv [R.lnat n] (e1 := .neg (.mul (.neg (.const 1)) (.var 0))) (e2 := .var 0)
      fun v => by zq)) (R.exp_lnat n)
  exact eqv_trans (npow_respects e n) (eqv_trans (npow_shift s (-(R.ofQ 1)) n) (mul_respects (eqv_refl _) (ofR_respects e2)))

theorem zc_t1_alg (P A B : Cx) : Eqv ((P * A) * B) ((A * B) * P) :=
  ⟨RE.eqv [(P).re, (P).im, (A).re, (A).im, (B).re, (B).im]
      (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 4)) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 5)))))
      (e2 := (.add (.mul (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))) (.var 0)) (.neg (.mul (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))) (.var 1)))))
      fun v => by qringc,
    RE.eqv [(P).re, (P).im, (A).re, (A).im, (B).re, (B).im]
      (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 5)) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 4))))
      (e2 := (.add (.mul (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))) (.var 1)) (.mul (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))) (.var 0))))
      fun v => by qringc⟩

theorem zc_t3_alg (A B C P : Cx) : Eqv ((A * B) * (P * C)) (((A * B) * C) * P) :=
  ⟨RE.eqv [(A).re, (A).im, (B).re, (B).im, (C).re, (C).im, (P).re, (P).im]
      (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.var 6) (.var 4)) (.neg (.mul (.var 7) (.var 5))))) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 6) (.var 5)) (.mul (.var 7) (.var 4)))))))
      (e2 := (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 4)) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 5)) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 4))) (.var 7)))))
      fun v => by qringc,
    RE.eqv [(A).re, (A).im, (B).re, (B).im, (C).re, (C).im, (P).re, (P).im]
      (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.var 6) (.var 5)) (.mul (.var 7) (.var 4)))) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 6) (.var 4)) (.neg (.mul (.var 7) (.var 5)))))))
      (e2 := (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 4)) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 5)))) (.var 7)) (.mul (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 5)) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 4))) (.var 6))))
      fun v => by qringc⟩

/-! ## The certificate -/

/-- Number of Taylor coefficients in the tail bound beyond the first five: `k = 5, …, 12`. -/
abbrev zK' : Nat := 7

/-- Certificate data for `ζ(s)`, `s = σ + iτ`. -/
structure ZD where
  N0 : Nat
  S : Nat
  kA : Nat
  iv : CQ
  ds : List TD
  bs : List ZBox

/-- The datum and the box of the correction index `N₀ + 1`. -/
abbrev zdD (D : ZD) : TD := D.ds.getD (D.N0 + 1) td0
abbrev zdB (D : ZD) : ZBox := D.bs.getD (D.N0 + 1) zb0

/-- The per-term checks, `n ≤ N₀ + 1`: proved one kernel call at a time. -/
abbrev ZDTerms (σ τ : Q) (D : ZD) : Prop := ∀ n, n ≤ D.N0 + 1 → tchk σ τ n (D.ds.getD n td0) (D.bs.getD n zb0) = true

/-- The rational tail bound of `Cx.emtail_tay`. -/
def zdTail (σ τ : Q) (D : ZD) : Q :=
  rup PRC (mq 2 * (zdD D).p2 *
    (sumTo (fun i => tm (mq 1) (i + 5) * (qcNrm (qcMul D.iv (emSQ (σ, τ) (i + 5))) * Q.qpw (invSucc D.N0) (i + 2))) zK' +
      qcNrm D.iv * (emCK D.S (zK' + 5) * Q.qpw (invSucc D.N0) (zK' + 3))) * invSucc D.N0)

/-- The global checks (the per-term ones are `ZDTerms`). -/
def zdOK (σ τ : Q) (D : ZD) : Bool :=
  decide (Q.Le 0 σ) && decide (Q.Le 0 τ) && decide (Q.Le (Q.abs σ + Q.abs τ) (mq D.S)) &&
  decide (D.S + 2 ≤ D.N0 + 2) && decide (Q.Le (invSucc D.kA) (Q.abs (σ + -1) + Q.abs τ)) &&
  decide (Q.Eqv (qcMul (qcAdd (σ, τ) (qcNeg qc1)) D.iv).1 1) && decide (Q.Eqv (qcMul (qcAdd (σ, τ) (qcNeg qc1)) D.iv).2 0)

/-- The box of `ζ_E(s)`. -/
def zdBox (σ τ : Q) (D : ZD) : ZBox :=
  zbAdd (zbAdd (zbAdd (zbAdd (zbSumB D.bs D.N0)
    (zbMulC (qcMul (qcR (mq (D.N0 + 1 + 1))) D.iv) (zdB D)))
    (zbMulC (qcR (invSucc 1)) (zdB D)))
    (zbMulC (qcMul (qcMul (σ, τ) (qcR (invSucc 11))) (qcR (invSucc (D.N0 + 1)))) (zdB D)))
    ((-zdTail σ τ D, zdTail σ τ D), (-zdTail σ τ D, zdTail σ τ D))

section Cert
variable {s : Cx} {σ τ : Q} (hre : R.Eqv s.re (R.ofQ σ)) (him : R.Eqv s.im (R.ofQ τ))
include hre him

theorem s_cq : Eqv s (cqc (σ, τ)) := ⟨hre, him⟩

theorem norm_s_eqv : R.Eqv (norm s) (R.ofQ (Q.abs σ + Q.abs τ)) :=
  R.eqv_trans (R.add_respects (R.eqv_trans (R.abs_respects hre) (R.abs_ofQ_eqv _))
    (R.eqv_trans (R.abs_respects him) (R.abs_ofQ_eqv _))) R.ofQ_add

theorem norm_sm1_eqv : R.Eqv (norm (s + -ofR (R.ofQ 1))) (R.ofQ (Q.abs (σ + -1) + Q.abs τ)) :=
  R.eqv_trans (R.add_respects
    (R.eqv_trans (R.abs_respects (R.eqv_trans (R.add_respects hre (R.eqv_refl _))
      (RE.eqv [] (e1 := .add (.const σ) (.neg (.const 1))) (e2 := .const (σ + -1)) fun v => by zq))) (R.abs_ofQ_eqv _))
    (R.eqv_trans (R.abs_respects (R.eqv_trans (R.add_respects him (R.eqv_refl _))
      (RE.eqv [] (e1 := .add (.const τ) (.neg (.const 0))) (e2 := .const τ) fun v => by zq))) (R.abs_ofQ_eqv _))) R.ofQ_add

/-- **The tail of `ζ_E` is at most `zdTail`.** -/
theorem tail_box {S N0 : Nat} (hσ : Q.Le 0 σ) (hS : Q.Le (Q.abs σ + Q.abs τ) (mq S)) (hN0 : S + 2 ≤ N0 + 2)
    (a : Apart0 (s + -ofR (R.ofQ 1))) {iv : CQ} (hiv : Eqv (inv (s + -ofR (R.ofQ 1)) a) (cqc iv))
    {K j : Nat} (hD : DBound (fun m => emterm s (N0 + 1 + m)) K j) {p2 : Q}
    (hp : R.Le (R.exp (-(R.ofQ σ * R.lnat (N0 + 1)))) (R.ofQ p2)) :
    R.Le (norm (dLim _ hD)) (R.ofQ (rup PRC (mq 2 * p2 *
      (sumTo (fun i => tm (mq 1) (i + 5) * (qcNrm (qcMul iv (emSQ (σ, τ) (i + 5))) * Q.qpw (invSucc N0) (i + 2))) zK' +
        qcNrm iv * (emCK S (zK' + 5) * Q.qpw (invSucc N0) (zK' + 3))) * invSucc N0))) := by
  have hS' : R.Le (norm s) (R.ofQ (mq S)) := R.le_of_eqv_of_le (norm_s_eqv hre him) (R.ofQ_le hS)
  have hσ' : R.Le (R.ofQ 0) s.re := R.le_of_le_of_eqv (R.ofQ_le hσ) (R.eqv_symm hre)
  have hT := emtail_tay hS' a hσ' hN0 hD zK'
  -- the modulus factor
  have hrp : R.Le (R.rpowNeg s.re (N0 + 1)) (R.ofQ p2) :=
    R.le_of_eqv_of_le (R.exp_respects (R.neg_respects (R.mul_respects hre (R.eqv_refl _)))) hp
  -- the coefficients
  have hd : ∀ k, R.Le (norm (dcoef s a k)) (R.ofQ (qcNrm (qcMul iv (emSQ (σ, τ) k)))) := fun k =>
    R.le_of_eqv_of_le (norm_respects (eqv_trans (mul_respects hiv (emS_cq (s_cq hre him) k)) (eqv_symm (qcMul_spec _ _))))
      (norm_cqc _)
  have hinv : R.Le (norm (inv (s + -ofR (R.ofQ 1)) a)) (R.ofQ (qcNrm iv)) :=
    R.le_of_eqv_of_le (norm_respects hiv) (norm_cqc _)
  have hh0 : R.Le (R.ofQ 0) (R.ofQ (invSucc N0)) := R.ofQ_le (invSucc_nonneg N0)
  -- the bracket
  have hBr : R.Le (R.sumR (fun i => R.ofQ (tm (mq 1) (i + 5)) * (norm (dcoef s a (i + 5)) * R.pw (R.ofQ (invSucc N0)) (i + 2))) zK' +
      norm (inv (s + -ofR (R.ofQ 1)) a) * (R.ofQ (emCK S (zK' + 5)) * R.pw (R.ofQ (invSucc N0)) (zK' + 3)))
      (R.ofQ (sumTo (fun i => tm (mq 1) (i + 5) * (qcNrm (qcMul iv (emSQ (σ, τ) (i + 5))) * Q.qpw (invSucc N0) (i + 2))) zK' +
        qcNrm iv * (emCK S (zK' + 5) * Q.qpw (invSucc N0) (zK' + 3)))) := by
    refine R.le_of_le_of_eqv (R.add_le_add ?_ ?_) R.ofQ_add
    · refine R.le_of_le_of_eqv (R.sumR_le (c := fun i => R.ofQ (tm (mq 1) (i + 5) * (qcNrm (qcMul iv (emSQ (σ, τ) (i + 5))) *
        Q.qpw (invSucc N0) (i + 2)))) fun i _ => ?_) (R.sumR_ofQ _ _)
      refine R.le_of_le_of_eqv (R.mul_le_mul_left' (R.ofQ_le (tm_nonneg 1 _)) ?_) (R.eqv_symm (ofQ_mul2 _ _))
      exact R.le_of_le_of_eqv (R.mul_le_mul_nonneg (hd _) (R.pw_nonneg hh0 _))
        (R.eqv_trans (R.mul_respects (R.eqv_refl _) (pw_ofQ _ _)) (R.eqv_symm (ofQ_mul2 _ _)))
    · refine R.le_of_le_of_eqv (R.mul_le_mul_nonneg hinv (R.mul_nonneg (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _)
        (Q.mul_nonneg (tm_nonneg 1 _) (Q.mul_nonneg (ofInt_nonneg _) (ofInt_nonneg _))))) (R.pw_nonneg hh0 _))) ?_
      exact R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.mul_respects (R.eqv_refl _) (pw_ofQ _ _))
        (R.eqv_symm (ofQ_mul2 _ _)))) (R.eqv_symm (ofQ_mul2 _ _))
  have h2rp : R.Le (R.ofQ 0) (R.ofQ (mq 2) * R.rpowNeg s.re (N0 + 1)) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _)
  have hBr0 : R.Le (R.ofQ 0) (R.ofQ (sumTo (fun i => tm (mq 1) (i + 5) * (qcNrm (qcMul iv (emSQ (σ, τ) (i + 5))) *
      Q.qpw (invSucc N0) (i + 2))) zK' + qcNrm iv * (emCK S (zK' + 5) * Q.qpw (invSucc N0) (zK' + 3)))) :=
    R.le_trans (R.le_trans (sumR_nonneg (fun i => R.mul_nonneg (R.ofQ_le (tm_nonneg 1 _))
      (R.mul_nonneg (norm_nonneg _) (R.pw_nonneg hh0 _))) zK') (le_add_nn (R.mul_nonneg (norm_nonneg _)
        (R.mul_nonneg (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg (tm_nonneg 1 _)
          (Q.mul_nonneg (ofInt_nonneg _) (ofInt_nonneg _))))) (R.pw_nonneg hh0 _))))) hBr
  refine R.le_trans hT (R.le_trans (R.mul_le_mul_nonneg (R.le_trans (R.mul_le_mul_left' h2rp hBr)
    (R.mul_le_mul_nonneg (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hrp) hBr0)) hh0) ?_)
  exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.mul (.mul (.const (mq 2)) (.const p2)) (.const _)) (.const (invSucc N0)))
    (e2 := .const (mq 2 * p2 * _ * invSucc N0)) fun v => by zq)) (R.ofQ_le (rup_ge _ _))

/-- **`ζ_E(s) ∈ zdBox`** for every certificate that checks. -/
theorem zetaE_box (D : ZD) (h : zdOK σ τ D = true) (hall : ZDTerms σ τ D) (a : Apart0 (s + -ofR (R.ofQ 1))) {K j : Nat}
    (hD : DBound (fun m => emterm s (D.N0 + 1 + m)) K j) : InZB (zetaE D.N0 s a hD) (zdBox σ τ D) := by
  simp only [zdOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hσ, hτ⟩, hS⟩, hN0⟩, _⟩, h1⟩, h2⟩ := h
  have hiv := inv_cqc (s_cq hre him) a h1 h2
  have hlast := hall (D.N0 + 1) (Nat.le_refl _)
  have hb : InZB (npow s (D.N0 + 1)) (zdB D) := tchk_spec hre him hσ hτ hlast
  have hp : R.Le (R.exp (-(R.ofQ σ * R.lnat (D.N0 + 1)))) (R.ofQ (zdD D).p2) := by
    simp only [tchk, tdOK, Bool.and_eq_true] at hlast
    exact (td_mod hσ hlast.1.1.1 hlast.1.1.2).2
  have hhead := zsum_boxB D.bs D.N0 fun n hn => tchk_spec hre him hσ hτ (hall n (Nat.le_succ_of_le hn))
  -- the three correction terms
  have hT1 : Eqv (npow (s + -ofR (R.ofQ 1)) (D.N0 + 1) * inv (s + -ofR (R.ofQ 1)) a)
      (cqc (qcMul (qcR (mq (D.N0 + 1 + 1))) D.iv) * npow s (D.N0 + 1)) :=
    eqv_trans (mul_respects (npow_sub_one s _) hiv) (eqv_trans (zc_t1_alg _ _ _)
      (mul_respects (eqv_symm (qcMul_spec _ _)) (eqv_refl _)))
  have hT3 : Eqv ((s * ofR (R.ofQ (invSucc 11))) * npow (s + ofR (R.ofQ 1)) (D.N0 + 1))
      (cqc (qcMul (qcMul (σ, τ) (qcR (invSucc 11))) (qcR (invSucc (D.N0 + 1)))) * npow s (D.N0 + 1)) :=
    eqv_trans (mul_respects (eqv_refl _) (npow_succ_s s _)) (eqv_trans (zc_t3_alg _ _ _ _)
      (mul_respects (eqv_symm (eqv_trans (qcMul_spec _ _) (mul_respects (eqv_trans (qcMul_spec _ _)
        (mul_respects (eqv_symm (s_cq hre him)) (eqv_refl _))) (eqv_refl _)))) (eqv_refl _)))
  have htail := inZB_of_norm (tail_box hre him hσ hS hN0 a hiv hD hp)
  exact inZB_add (inZB_add (inZB_add (inZB_add hhead (inZB_eqv (eqv_symm hT1) (inZB_mulC _ hb)))
    (inZB_mulC (qcR (invSucc 1)) hb)) (inZB_eqv (eqv_symm hT3) (inZB_mulC _ hb))) htail

end Cert

/-! ## On the critical line -/

/-- `s = 2w = 1/2 + it` componentwise. -/
theorem wl2_re (t : Q) : R.Eqv (wLine (R.ofQ t) + wLine (R.ofQ t)).re (R.ofQ (invSucc 1)) :=
  R.eqv_trans R.ofQ_add (R.ofQ_eqv (by decide))

theorem wl2_im (t : Q) : R.Eqv (wLine (R.ofQ t) + wLine (R.ofQ t)).im (R.ofQ t) :=
  RE.eqv [] (e1 := .add (.mul (.const (invSucc 1)) (.const t)) (.mul (.const (invSucc 1)) (.const t))) (e2 := .const t)
    fun v => by qrh2

/-- The tail is dominated: `1/(k+1) ≤ ‖s − 1‖`, `‖s‖ ≤ S`, `N₀ + 2 ≥ S + 2`. -/
theorem zd_dbound {s : Cx} {σ τ : Q} (hre : R.Eqv s.re (R.ofQ σ)) (him : R.Eqv s.im (R.ofQ τ)) (D : ZD)
    (h : zdOK σ τ D = true) : DBound (fun m => emterm s (D.N0 + 1 + m)) (emK D.S D.kA) 0 := by
  simp only [zdOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hσ, _⟩, hS⟩, hN0⟩, hk⟩, _⟩, _⟩ := h
  refine emtail_dbound (R.le_of_eqv_of_le (norm_s_eqv hre him) (R.ofQ_le hS))
    (R.le_of_le_of_eqv (R.ofQ_le hk) (R.eqv_symm (norm_sm1_eqv hre him))) hN0 ?_
  exact R.le_trans (R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le (Q.le_trans (by decide) (Q.add_le_add hσ (Q.le_refl _)))))
    (R.le_of_eqv_of_le (R.eqv_symm R.ofQ_add) (R.add_le_add (R.le_of_eqv (R.eqv_symm hre)) (R.le_refl _)))

/-- **`ζ(1/2 + it) ∈ zdBox`** for every rational `t` whose certificate checks. -/
theorem zline_box {t : Q} (D : ZD) (h : zdOK (invSucc 1) t D = true) (hall : ZDTerms (invSucc 1) t D) :
    InZB (zLine (R.ofQ t)) (zdBox (invSucc 1) t D) :=
  inZB_eqv (eqv_symm (zetaE_eqv_zetaC _ _ _ (zd_dbound (wl2_re t) (wl2_im t) D h)))
    (zetaE_box (wl2_re t) (wl2_im t) D h hall _ _)

/-- The bundled check: the certificate and the comparison of its box with explicit endpoints. -/
def zcert (t : Q) (D : ZD) (a b c d : Q) : Bool :=
  zdOK (invSucc 1) t D && decide (Q.Le a (zdBox (invSucc 1) t D).1.1) && decide (Q.Le (zdBox (invSucc 1) t D).1.2 b) &&
  decide (Q.Le c (zdBox (invSucc 1) t D).2.1) && decide (Q.Le (zdBox (invSucc 1) t D).2.2 d)

/-- **`a ≤ Re ζ(1/2 + it) ≤ b`, `c ≤ Im ζ(1/2 + it) ≤ d`** once `zcert` checks. -/
theorem zline_bounds {t : Q} {D : ZD} {a b c d : Q} (h : zcert t D a b c d = true) (hall : ZDTerms (invSucc 1) t D) :
    R.Le (R.ofQ a) (zLine (R.ofQ t)).re ∧ R.Le (zLine (R.ofQ t)).re (R.ofQ b) ∧
    R.Le (R.ofQ c) (zLine (R.ofQ t)).im ∧ R.Le (zLine (R.ofQ t)).im (R.ofQ d) := by
  simp only [zcert, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hD, ha⟩, hb⟩, hc⟩, hd⟩ := h
  have hz := zline_box D hD hall
  exact ⟨R.le_trans (R.ofQ_le ha) hz.1, R.le_trans hz.2.1 (R.ofQ_le hb), R.le_trans (R.ofQ_le hc) hz.2.2.1,
    R.le_trans hz.2.2.2 (R.ofQ_le hd)⟩

end Cx

end TDLean.Constructive
