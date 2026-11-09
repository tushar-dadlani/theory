/-
  TDLean.PureReal.CZetaCert308 -- **H223: a kernel certificate for `ζ(s)` at rational `s`, and for `ζ(1/2 + it)`, with no
  axioms at all** (the parts of `TDLean.Constructive.CxZetaCert` the height-308 chain uses).

  From the term boxes of `CZetaBox308` and the sharp Euler–Maclaurin tail with `e ≤ 3` (`C.emtail_tayE`): the datum
  `C.ZD` (head length `N₀`, `‖s‖ ≤ S`, `1/(s−1)` as a rational complex number, the term data and their boxes) is
  checked by `C.zdOK` together with one kernel call per term (`C.ZDTerms`), and under it `ζ_E(s)` lies in the box
  `C.zdBox` (`C.zetaE_box`). The three correction terms at `N₀ + 1` are rational multiples of the box of
  `(N₀+2)^{−s}` (`C.npow_sub_one`, `C.npow_succ_s`), `1/(s−1)` is identified with its rational value by uniqueness
  (`C.inv_cqc`), the Taylor coefficients `S_k(s)` are evaluated in rational complex arithmetic (`C.emS_cq`), and the tail
  becomes the rational `C.zdTail` (`C.tail_box`). On the critical line `ζ_E = ζ_C`, so **`ζ(1/2 + it) ∈ zdBox`**
  (`C.zline_box`, `C.zline_bounds`) for every rational `t ≥ 0` whose certificate checks.

  Guards: `TDLean/Audit/PureRealWave263.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CZetaBox308
import TDLean.PureReal.CEMTayE308
import TDLean.PureReal.CEMAgree308
import TDLean.PureReal.CHardyZ

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

set_option linter.unusedSimpArgs false

namespace C

/-! ## Rational complex evaluation of the Euler–Maclaurin coefficients -/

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

theorem term_cq {z w : C} {a b : CQ} (hz : Eqv z (cqc a)) (hw : Eqv w (cqc b)) (k : Nat) :
    Eqv (z * pow w k) (cqc (qcMul a (qcPow b k))) :=
  eqv_trans (mul_respects hz (eqv_trans (pow_respects hw k) (pow_cq b k))) (eqv_symm (qcMul_spec _ _))

section Coef
variable {s : C} {c : CQ} (hs : Eqv s (cqc c))
include hs

theorem sm1_cq : Eqv (s + -ofR (R.ofQ 1)) (cqc (qcAdd c (qcNeg qc1))) :=
  eqv_symm (eqv_trans (qcAdd_spec _ _) (add_respects (eqv_symm hs) (qcNeg_spec _)))

theorem emA_cq : Eqv (emAK s) (cqc (emAQ c)) :=
  eqv_symm (eqv_trans (qcMul_spec _ _) (mul_respects (eqv_symm (sm1_cq hs)) (eqv_refl _)))

theorem emB_cq : Eqv (emBK s) (cqc (emBQ c)) :=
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
theorem emS_cq (k : Nat) : Eqv (emSK s k) (cqc (emSQ c k)) := by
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
    (h2 : Q.Eqv (qcMul (qcAdd c (qcNeg qc1)) iv).2 0) : Eqv (invA (s + -ofR (R.ofQ 1)) a) (cqc iv) :=
  inv_unique (mul_invA _ a) (eqv_trans (mul_respects (sm1_cq hs) (eqv_refl _))
    (eqv_trans (eqv_symm (qcMul_spec _ _)) (cq_respects h1 h2)))

end Coef

/-! ## The correction terms -/

/-- `(n+1)^{−(s−1)} = (n+1) (n+1)^{−s}`. -/
theorem npow_sub_one (s : C) (n : Nat) :
    Eqv (npowN (s + -ofR (R.ofQ 1)) n) (npowN s n * cqc (qcR (qn (n + 1)))) :=
  eqv_symm (npowN_mul_succ s n)

def zc_t1L : CE := .mul (.mul (.var 0) (.var 1)) (.var 2)
def zc_t1R : CE := .mul (.mul (.var 1) (.var 2)) (.var 0)

theorem zc_t1_alg (P A B : C) : Eqv ((P * A) * B) ((A * B) * P) := by
  have e : Eqv (zc_t1L.toC [P, A, B]) (zc_t1R.toC [P, A, B]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def zc_t3L : CE := .mul (.mul (.var 0) (.var 1)) (.mul (.var 3) (.var 2))
def zc_t3R : CE := .mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.var 3)

theorem zc_t3_alg (A B Cc P : C) : Eqv ((A * B) * (P * Cc)) (((A * B) * Cc) * P) := by
  have e : Eqv (zc_t3L.toC [A, B, Cc, P]) (zc_t3R.toC [A, B, Cc, P]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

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

/-- The `n`-th term datum (`td0` beyond); core's `List.getD` depends on `propext`. -/
def getT : List TD → Nat → TD
  | [], _ => td0
  | d :: _, 0 => d
  | _ :: ds, n + 1 => getT ds n

/-- The datum and the box of the correction index `N₀ + 1`. -/
abbrev zdD (D : ZD) : TD := getT D.ds (D.N0 + 1)
abbrev zdB (D : ZD) : ZBox := getB D.bs (D.N0 + 1)

/-- The per-term checks, `n ≤ N₀ + 1`: proved one kernel call at a time. -/
abbrev ZDTerms (σ τ : Q) (D : ZD) : Prop := ∀ n, n ≤ D.N0 + 1 → tchk σ τ n (getT D.ds n) (getB D.bs n)

/-- The bracket of the tail bound, as a rational. -/
abbrev zdBr (σ τ : Q) (D : ZD) : Q :=
  sumTo (fun i => tm (qn 1) (i + 5) * (qcNrm (qcMul D.iv (emSQ (σ, τ) (i + 5))) * Q.qpw (invSucc D.N0) (i + 2))) zK' +
    qcNrm D.iv * (emCKE D.S (zK' + 5) 3 * Q.qpw (invSucc D.N0) (zK' + 3))

/-- The rational tail bound of `C.emtail_tayE` with `e ≤ 3`. -/
def zdTail (σ τ : Q) (D : ZD) : Q := rup PRC (qn 2 * (zdD D).p2 * zdBr σ τ D * invSucc D.N0)

/-- The global checks (the per-term ones are `ZDTerms`). -/
abbrev zdOK (σ τ : Q) (D : ZD) : Prop :=
  Q.Le 0 σ ∧ Q.Le 0 τ ∧ Q.Le (Q.abs σ + Q.abs τ) (qn D.S) ∧ D.S + 2 ≤ D.N0 + 2 ∧
  Q.Le (invSucc D.kA) (Q.abs (σ + -1) + Q.abs τ) ∧
  Q.Eqv (qcMul (qcAdd (σ, τ) (qcNeg qc1)) D.iv).1 1 ∧ Q.Eqv (qcMul (qcAdd (σ, τ) (qcNeg qc1)) D.iv).2 0

/-- The box of `ζ_E(s)`. -/
def zdBox (σ τ : Q) (D : ZD) : ZBox :=
  zbAdd (zbAdd (zbAdd (zbAdd (zbSumB D.bs D.N0)
    (zbMulC (qcMul (qcR (qn (D.N0 + 1 + 1))) D.iv) (zdB D)))
    (zbMulC (qcR (invSucc 1)) (zdB D)))
    (zbMulC (qcMul (qcMul (σ, τ) (qcR (invSucc 11))) (qcR (invSucc (D.N0 + 1)))) (zdB D)))
    ((-zdTail σ τ D, zdTail σ τ D), (-zdTail σ τ D, zdTail σ τ D))

/-- A termwise bound of real sums by rational sums. -/
theorem sumR_le_sumTo {g : Nat → R} {c : Nat → Q} (h : ∀ i, R.Le (g i) (R.ofQ (c i))) :
    ∀ n, R.Le (R.sumR g n) (R.ofQ (sumTo c n))
  | 0 => h 0
  | n + 1 => R.le_of_le_of_eqv (R.add_le_add (sumR_le_sumTo h n) (h (n + 1))) R.ofQ_add

theorem sumTo_nonneg {c : Nat → Q} (h : ∀ i, Q.Le 0 (c i)) : ∀ n, Q.Le 0 (sumTo c n)
  | 0 => h 0
  | n + 1 => Q.add_nonneg (sumTo_nonneg h n) (h (n + 1))

theorem qqpw_nonneg {q : Q} (hq : Q.Le 0 q) : ∀ m, Q.Le 0 (Q.qpw q m)
  | 0 => (by decide : Q.Le 0 1)
  | m + 1 => Q.mul_nonneg (qqpw_nonneg hq m) hq

theorem qcNrm_nonneg (a : CQ) : Q.Le 0 (qcNrm a) := Q.add_nonneg (Q.abs_nonneg _) (Q.abs_nonneg _)

/-- The modulus half of the term check: `e^{−σ log(n+1)} ≤ p₂`. -/
theorem tchk_mod {σ τ : Q} {n : Nat} {d : TD} {b : ZBox} (h : tchk σ τ n d b) :
    R.Le (R.exp (-(R.ofQ σ * R.lnat n))) (R.ofQ d.p2) := by
  obtain ⟨hσ1, _, _, ha1, _, _, ha4, hl1, _, _, hp2, _, hm2, _⟩ := h
  have hlo : R.Le (R.ofQ d.l1) (R.lnatP n) := by
    cases hl1 with
    | inl h0 => obtain ⟨hn, hl⟩ := h0; subst hn; exact R.le_trans (R.ofQ_le hl) (R.lnatP_nonneg 0)
    | inr h1 => exact R.log_lo (R.le_trans (TC.exp_le_up ha1) (R.ofQ_le h1))
  exact R.mod_hi hσ1 (R.le_refl _) hlo (TC.one_le_pmul hp2 (TC.dn_le_exp ha4) hm2)

section Cert
variable {s : C} {σ τ : Q} (hre : R.Eqv s.re (R.ofQ σ)) (him : R.Eqv s.im (R.ofQ τ))
include hre him

theorem s_cq : Eqv s (cqc (σ, τ)) := ⟨hre, him⟩

theorem norm_s_eqv : R.Eqv (n1 s) (R.ofQ (Q.abs σ + Q.abs τ)) :=
  R.eqv_trans (R.add_respects (R.eqv_trans (R.abs_respects hre) (R.abs_ofQ_eqv _))
    (R.eqv_trans (R.abs_respects him) (R.abs_ofQ_eqv _))) R.ofQ_add

theorem norm_sm1_eqv : R.Eqv (n1 (s + -ofR (R.ofQ 1))) (R.ofQ (Q.abs (σ + -1) + Q.abs τ)) :=
  R.eqv_trans (R.add_respects
    (R.eqv_trans (R.abs_respects (R.eqv_trans (R.add_respects hre (R.eqv_refl _))
      (RE.eqv [] (e1 := .add (.const σ) (.neg (.const 1))) (e2 := .const (σ + -1)) fun _ => Q.eqv_refl' _))) (R.abs_ofQ_eqv _))
    (R.eqv_trans (R.abs_respects (R.eqv_trans (R.add_respects him (R.eqv_refl _))
      (RE.eqv [] (e1 := .add (.const τ) (.neg (.const 0))) (e2 := .const τ) fun _ => by
        show Q.Eqv (τ + -0) τ; pring))) (R.abs_ofQ_eqv _))) R.ofQ_add

/-- **The tail of `ζ_E` is at most `zdTail`.** -/
theorem tail_box (D : ZD) (hσ : Q.Le 0 σ) (hS : Q.Le (Q.abs σ + Q.abs τ) (qn D.S)) (hN0 : D.S + 2 ≤ D.N0 + 2)
    (a : Apart0 (s + -ofR (R.ofQ 1))) (hiv : Eqv (invA (s + -ofR (R.ofQ 1)) a) (cqc D.iv))
    {K j : Nat} (hD : DBound (fun m => emtermK s (D.N0 + 1 + m)) K j)
    (hp : R.Le (R.exp (-(R.ofQ σ * R.lnat (D.N0 + 1)))) (R.ofQ (zdD D).p2)) :
    R.Le (n1 (dLim _ hD)) (R.ofQ (zdTail σ τ D)) := by
  have hn : R.Eqv (n1 s) (R.ofQ (Q.abs σ + Q.abs τ)) := norm_s_eqv hre him
  have hS' : R.Le (n1 s) (R.ofQ (qn D.S)) := R.le_trans (R.le_of_eqv hn) (R.ofQ_le hS)
  have hσ' : R.Le (R.ofQ 0) s.re := R.le_trans (R.ofQ_le hσ) (R.le_of_eqv (R.eqv_symm hre))
  have hT := emtail_tayE exp_one_le3 hS' a hσ' hN0 hD zK'
  have hrp : R.Le (R.rpowNeg s.re (D.N0 + 1)) (R.ofQ (zdD D).p2) :=
    R.le_of_eqv_of_le (R.exp_respects (R.neg_respects (R.mul_respects hre (R.eqv_refl _)))) hp
  have hd : ∀ k, R.Le (n1 (dcoef s a k)) (R.ofQ (qcNrm (qcMul D.iv (emSQ (σ, τ) k)))) := fun k =>
    R.le_of_eqv_of_le (n1_respects (eqv_trans (mul_respects hiv (emS_cq (s_cq hre him) k)) (eqv_symm (qcMul_spec _ _))))
      (norm_cqc _)
  have hinv : R.Le (n1 (invA (s + -ofR (R.ofQ 1)) a)) (R.ofQ (qcNrm D.iv)) :=
    R.le_of_eqv_of_le (n1_respects hiv) (norm_cqc _)
  have hh0 : Q.Le 0 (invSucc D.N0) := Q.invSucc_nonneg D.N0
  have hCK : Q.Le 0 (emCKE D.S (zK' + 5) 3) :=
    Q.mul_nonneg (Q.ofNat_nonneg _) (Q.mul_nonneg (tm_nonneg' (Q.ofNat_nonneg 1) _) (Q.mul_nonneg (Q.ofNat_nonneg _) (Q.ofNat_nonneg _)))
  have hBr : R.Le (R.sumR (fun i => R.ofQ (tm (qn 1) (i + 5)) * (n1 (dcoef s a (i + 5)) * R.pw (R.ofQ (invSucc D.N0)) (i + 2))) zK' +
      n1 (invA (s + -ofR (R.ofQ 1)) a) * (R.ofQ (emCKE D.S (zK' + 5) 3) * R.pw (R.ofQ (invSucc D.N0)) (zK' + 3)))
      (R.ofQ (zdBr σ τ D)) := by
    refine R.le_of_le_of_eqv (R.add_le_add (sumR_le_sumTo (fun i => ?_) zK') ?_) R.ofQ_add
    · refine R.le_of_le_of_eqv (R.mul_le_mul_left (R.ofQ_le (tm_nonneg' (Q.ofNat_nonneg 1) _)) ?_) (R.eqv_symm (ofQ_mul2 _ _))
      exact R.le_of_le_of_eqv (rmul_le2 (hd _) (R.le_of_eqv (pw_ofQ _ _)) (R.le_trans (n1_nonneg _) (hd _))
        (R.pw_nonneg (R.ofQ_le hh0) _)) (R.eqv_symm (ofQ_mul2 _ _))
    · refine R.le_of_le_of_eqv (rmul_le2 hinv (R.le_of_le_of_eqv (R.mul_le_mul_left (R.ofQ_le hCK) (R.le_of_eqv (pw_ofQ _ _)))
        (R.eqv_symm (ofQ_mul2 _ _))) (R.le_trans (n1_nonneg _) hinv)
        (R.mul_nonneg (R.ofQ_le hCK) (R.pw_nonneg (R.ofQ_le hh0) _))) (R.eqv_symm (ofQ_mul2 _ _))
  have hBr0 : Q.Le 0 (zdBr σ τ D) :=
    Q.add_nonneg (sumTo_nonneg (fun i => Q.mul_nonneg (tm_nonneg' (Q.ofNat_nonneg 1) _)
      (Q.mul_nonneg (qcNrm_nonneg _) (qqpw_nonneg hh0 _))) zK')
      (Q.mul_nonneg (qcNrm_nonneg _) (Q.mul_nonneg hCK (qqpw_nonneg hh0 _)))
  have h2p : R.Le (R.ofQ (qn 2) * R.rpowNeg s.re (D.N0 + 1)) (R.ofQ (qn 2) * R.ofQ (zdD D).p2) :=
    R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg 2)) hrp
  have hrp0 : R.Le (R.ofQ 0) (R.ofQ (qn 2) * R.rpowNeg s.re (D.N0 + 1)) :=
    R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg 2)) (R.exp_nonneg _)
  have hA0 : R.Le (R.ofQ 0) (R.sumR (fun i => R.ofQ (tm (qn 1) (i + 5)) * (n1 (dcoef s a (i + 5)) *
      R.pw (R.ofQ (invSucc D.N0)) (i + 2))) zK' + n1 (invA (s + -ofR (R.ofQ 1)) a) *
        (R.ofQ (emCKE D.S (zK' + 5) 3) * R.pw (R.ofQ (invSucc D.N0)) (zK' + 3))) :=
    tay_add_nn (sumR_nonneg (fun i => R.mul_nonneg (R.ofQ_le (tm_nonneg' (Q.ofNat_nonneg 1) _))
      (R.mul_nonneg (n1_nonneg _) (R.pw_nonneg (R.ofQ_le hh0) _))) zK')
      (R.mul_nonneg (n1_nonneg _) (R.mul_nonneg (R.ofQ_le hCK) (R.pw_nonneg (R.ofQ_le hh0) _)))
  have hp20 : R.Le (R.ofQ 0) (R.ofQ (qn 2) * R.ofQ (zdD D).p2) := R.le_trans hrp0 h2p
  refine R.le_trans hT (R.le_trans (R.mul_le_mul_right_r (rmul_le2 h2p hBr hp20 hA0) (R.ofQ_le hh0)) ?_)
  refine R.le_trans (R.le_of_eqv ?_) (R.ofQ_le (rup_ge _ _))
  exact RE.eqv [] (e1 := .mul (.mul (.mul (.const (qn 2)) (.const (zdD D).p2)) (.const (zdBr σ τ D))) (.const (invSucc D.N0)))
    (e2 := .const (qn 2 * (zdD D).p2 * zdBr σ τ D * invSucc D.N0)) fun _ => Q.eqv_refl' _

/-- **`ζ_E(s) ∈ zdBox`** for every certificate that checks. -/
theorem zetaE_box (D : ZD) (h : zdOK σ τ D) (hall : ZDTerms σ τ D) (a : Apart0 (s + -ofR (R.ofQ 1))) {K j : Nat}
    (hD : DBound (fun m => emtermK s (D.N0 + 1 + m)) K j) : InZB (zetaEK D.N0 s a hD) (zdBox σ τ D) := by
  obtain ⟨hσ, hτ, hS, hN0, _, h1, h2⟩ := h
  have hiv := inv_cqc (s_cq hre him) a h1 h2
  have hlast := hall (D.N0 + 1) (Nat.le_refl _)
  have hb : InZB (npowN s (D.N0 + 1)) (zdB D) := tchk_spec hre him hlast
  have hp : R.Le (R.exp (-(R.ofQ σ * R.lnat (D.N0 + 1)))) (R.ofQ (zdD D).p2) := tchk_mod hlast
  have hhead := zsum_boxB D.bs D.N0 fun n hn => tchk_spec hre him (hall n (Nat.le_succ_of_le hn))
  have hT1 : Eqv (npowN (s + -ofR (R.ofQ 1)) (D.N0 + 1) * invA (s + -ofR (R.ofQ 1)) a)
      (cqc (qcMul (qcR (qn (D.N0 + 1 + 1))) D.iv) * npowN s (D.N0 + 1)) :=
    eqv_trans (mul_respects (npow_sub_one s _) hiv) (eqv_trans (zc_t1_alg _ _ _)
      (mul_respects (eqv_symm (qcMul_spec _ _)) (eqv_refl _)))
  have hT3 : Eqv ((s * ofR (R.ofQ (invSucc 11))) * npowN (s + ofR (R.ofQ 1)) (D.N0 + 1))
      (cqc (qcMul (qcMul (σ, τ) (qcR (invSucc 11))) (qcR (invSucc (D.N0 + 1)))) * npowN s (D.N0 + 1)) :=
    eqv_trans (mul_respects (eqv_refl _) (npow_succ_s s _)) (eqv_trans (zc_t3_alg _ _ _ _)
      (mul_respects (eqv_symm (eqv_trans (qcMul_spec _ _) (mul_respects (eqv_trans (qcMul_spec _ _)
        (mul_respects (eqv_symm (s_cq hre him)) (eqv_refl _))) (eqv_refl _)))) (eqv_refl _)))
  have htail := inZB_of_norm (tail_box hre him D hσ hS hN0 a hiv hD hp)
  exact inZB_add (inZB_add (inZB_add (inZB_add hhead (inZB_eqv (eqv_symm hT1) (inZB_mulC _ hb)))
    (inZB_mulC (qcR (invSucc 1)) hb)) (inZB_eqv (eqv_symm hT3) (inZB_mulC _ hb))) htail

end Cert

end C

/-! ## On the critical line -/

namespace C

/-- `s = 2w = 1/2 + it` componentwise. -/
theorem wl2_re (t : Q) : R.Eqv (wLine (R.ofQ t) + wLine (R.ofQ t)).re (R.ofQ (invSucc 1)) :=
  R.eqv_trans R.ofQ_add (R.ofQ_eqv (by decide))

theorem wl2_im (t : Q) : R.Eqv (wLine (R.ofQ t) + wLine (R.ofQ t)).im (R.ofQ t) :=
  RE.eqv [] (e1 := .add (.mul (.const (invSucc 1)) (.const t)) (.mul (.const (invSucc 1)) (.const t))) (e2 := .const t)
    fun _ => by show Q.Eqv (invSucc 1 * t + invSucc 1 * t) t; pring

/-- The tail is dominated: `1/(k+1) ≤ ‖s − 1‖`, `‖s‖ ≤ S`, `N₀ + 2 ≥ S + 2`. -/
theorem zd_dbound {s : C} {σ τ : Q} (hre : R.Eqv s.re (R.ofQ σ)) (him : R.Eqv s.im (R.ofQ τ)) (D : ZD)
    (h : zdOK σ τ D) : DBound (fun m => emtermK s (D.N0 + 1 + m)) (emK D.S D.kA) 0 := by
  obtain ⟨hσ, _, hS, hN0, hk, _, _⟩ := h
  refine emtail_dbound (R.le_of_eqv_of_le (norm_s_eqv hre him) (R.ofQ_le hS))
    (R.le_of_le_of_eqv (R.ofQ_le hk) (R.eqv_symm (norm_sm1_eqv hre him))) hN0 ?_
  refine R.le_trans (R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le (Q.le_trans (by decide : Q.Le (1 + invSucc 0) (0 + qn 4))
    (Q.add_le_add hσ (Q.le_refl _))))) ?_
  exact R.le_of_eqv_of_le (R.eqv_symm R.ofQ_add) (R.add_le_add (R.le_of_eqv (R.eqv_symm hre)) (R.le_refl _))

end C

/-- **`ζ(1/2 + it) ∈ zdBox`** for every rational `t` whose certificate checks. -/
theorem C.zline_box {t : Q} (D : C.ZD) (h : C.zdOK (invSucc 1) t D) (hall : C.ZDTerms (invSucc 1) t D) :
    C.InZB (C.zLine (R.ofQ t)) (C.zdBox (invSucc 1) t D) :=
  C.inZB_eqv (C.eqv_symm (zetaE_eqv_zetaC _ _ _ (C.zd_dbound (C.wl2_re t) (C.wl2_im t) D h)))
    (C.zetaE_box (C.wl2_re t) (C.wl2_im t) D h hall _ _)

/-- **`a ≤ Re ζ(1/2 + it) ≤ b`, `c ≤ Im ζ(1/2 + it) ≤ d`** once the certificate and the comparisons check. -/
theorem C.zline_bounds {t : Q} {D : C.ZD} {a b c d : Q} (h : C.zdOK (invSucc 1) t D)
    (hall : C.ZDTerms (invSucc 1) t D)
    (hab : Q.Le a (C.zdBox (invSucc 1) t D).1.1 ∧ Q.Le (C.zdBox (invSucc 1) t D).1.2 b ∧
      Q.Le c (C.zdBox (invSucc 1) t D).2.1 ∧ Q.Le (C.zdBox (invSucc 1) t D).2.2 d) :
    R.Le (R.ofQ a) (C.zLine (R.ofQ t)).re ∧ R.Le (C.zLine (R.ofQ t)).re (R.ofQ b) ∧
    R.Le (R.ofQ c) (C.zLine (R.ofQ t)).im ∧ R.Le (C.zLine (R.ofQ t)).im (R.ofQ d) := by
  have hz := C.zline_box D h hall
  exact ⟨R.le_trans (R.ofQ_le hab.1) hz.1, R.le_trans hz.2.1 (R.ofQ_le hab.2.1), R.le_trans (R.ofQ_le hab.2.2.1) hz.2.2.1,
    R.le_trans hz.2.2.2 (R.ofQ_le hab.2.2.2)⟩

end TDLean.PureReal
