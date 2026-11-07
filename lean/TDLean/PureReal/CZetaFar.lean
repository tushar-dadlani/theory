/-
  TDLean.PureReal.CZetaFar -- **H162: `Re ζ(s) ≥ 1/2` for every `s` with `Re s ≥ 2367/1024`, at every height, with no
  axioms at all**: the Dirichlet series beats its tail. For `Re s ≥ 2 + δ`, `δ = 319/1024`, each term has
  `|Re (n+1)^{−s}| ≤ (n+1)^{−2} e^{−δ ℓₙ}` with a rational `ℓₙ ≤ log(n+1)` (`C.zt_re_far`); twenty such bounds,
  each a computed Boolean (`C.farOK`), and the telescoping tail `1/21` of E1 leave `Re ζ ≥ 1/2` (`C.re_zeta2_far`), for
  the Euler–Maclaurin `ζ` too (`C.re_zetaE_far`). This replaces the Euler–Maclaurin certificates of the σ-pieces
  1–9 at heights 308 and 344 (W739's `CxZetaSeg308f`, `CxZetaSeg344f`, σ up to 129/16) by one lemma: piece 0 covers
  `[33/16, 37/16]` and `37/16 > 2367/1024`.

  Guards: `TDLean/Audit/PureRealWave202.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.EMShift
import TDLean.PureReal.CXiEval

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-- **One far term**: `Re s ≥ 2 + δ`, `ℓ ≤ log(n+1)`, `1 ≤ p·e^{δℓ}` give `Re (n+1)^{−s} ≥ −p/(n+1)²`. -/
theorem zt_re_far {s : C} {δ l q p : Q} (hδ : Q.Le 0 δ) (hσ : R.Le (R.ofQ (2 + δ)) s.re) (n : Nat)
    (hl : R.Le (R.ofQ l) (R.lnatP n)) (hq : Q.Eqv q (δ * l))
    (hp : R.Le (R.ofQ 1) (R.ofQ p * R.exp (R.ofQ q))) :
    R.Le (R.ofQ (-(invSucc n * invSucc n * p))) (zt s n).re := by
  have hL0 := R.lnatP_nonneg n
  have m1 : R.Le (R.lnatP n * R.ofQ (2 + δ)) (R.lnatP n * s.re) := R.mul_le_mul_left hL0 hσ
  have m2 : R.Le (R.ofQ δ * R.ofQ l) (R.ofQ δ * R.lnatP n) := R.mul_le_mul_left (R.ofQ_le hδ) hl
  have a1 : R.Le (R.lnatP n + R.lnatP n + R.ofQ q) (R.lnatP n + R.lnatP n + R.ofQ δ * R.lnatP n) :=
    R.add_le_add (R.le_refl _) (R.le_of_eqv_of_le (RE.eqv [] (e1 := .const q) (e2 := .mul (.const δ) (.const l))
      fun _ => hq) m2)
  have T : R.Le (R.lnatP n + R.lnatP n + R.ofQ q) (s.re * R.lnatP n) :=
    R.le_trans a1 (R.le_of_eqv_of_le (RE.eqv [R.lnatP n]
      (e1 := .add (.add (.var 0) (.var 0)) (.mul (.const δ) (.var 0))) (e2 := .mul (.var 0) (.const (2 + δ)))
      fun v => show Q.Eqv (v 0 + v 0 + δ * v 0) (v 0 * (2 + δ)) by generalize v 0 = a; pring)
      (R.le_of_le_of_eqv m1 (R.mul_comm _ _)))
  have eS : R.Eqv (R.exp (-(R.lnatP n + R.lnatP n + R.ofQ q)))
      (R.exp (-R.lnatP n) * R.exp (-R.lnatP n) * R.exp (-R.ofQ q)) :=
    R.eqv_trans (R.exp_respects (RE.eqv [R.lnatP n] (e1 := .neg (.add (.add (.var 0) (.var 0)) (.const q)))
      (e2 := .add (.add (.neg (.var 0)) (.neg (.var 0))) (.neg (.const q)))
      fun v => show Q.Eqv (-(v 0 + v 0 + q)) (-v 0 + -v 0 + -q) by generalize v 0 = a; pring))
      (R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.exp_add _ _) (R.eqv_refl _)))
  have hA0 : R.Le (R.ofQ 0) (R.ofQ (invSucc n) * R.ofQ (invSucc n)) :=
    R.le_of_le_of_eqv (R.ofQ_le (Q.mul_nonneg (Q.invSucc_nonneg n) (Q.invSucc_nonneg n)))
      (RE.eqv [] (e1 := .const (invSucc n * invSucc n)) (e2 := .mul (.const (invSucc n)) (.const (invSucc n)))
        fun _ => Q.eqv_refl' _)
  have hE : R.Le (R.exp (-(s.re * R.lnatP n))) (R.ofQ (invSucc n * invSucc n * p)) := by
    refine R.le_trans (R.exp_le_exp (R.neg_le_neg T)) (R.le_trans (R.le_of_eqv eS) ?_)
    refine R.le_of_eqv_of_le (R.mul_respects (R.mul_respects (R.exp_neg_lnatP n) (R.exp_neg_lnatP n)) (R.eqv_refl _))
      (R.le_trans (R.mul_le_mul_left hA0 (R.exp_neg_le hp)) (R.le_of_eqv ?_))
    exact RE.eqv [] (e1 := .mul (.mul (.const (invSucc n)) (.const (invSucc n))) (.const p))
      (e2 := .const (invSucc n * invSucc n * p)) fun _ => Q.eqv_refl' _
  have hab : R.Le (R.abs (zt s n).re) (R.ofQ (invSucc n * invSucc n * p)) :=
    show R.Le (R.abs (R.exp (-(s.re * R.lnatP n)) * R.cos (-(s.im * R.lnatP n)) +
        -(R.ofQ 0 * R.sin (-(s.im * R.lnatP n))))) _ from
      R.abs_prod_re (R.exp_nonneg _) hE (R.abs_cos_le_one _)
  exact R.neg_le_of_abs_le hab

/-! ## Twenty terms at `δ = 319/1024` -/

/-- `δ = 319/1024`, so `2 + δ = 2367/1024`. -/
abbrev dF : Q := Q.frac (Z.ofNat 319) 1023

/-- Lower bounds `ℓₙ ≤ log(n+1)`, `n = 1 … 20`, on the grid `1/1024`. -/
def lTab : List Q := [
  Q.frac (Z.ofNat 708) 1023,
  Q.frac (Z.ofNat 1123) 1023,
  Q.frac (Z.ofNat 1418) 1023,
  Q.frac (Z.ofNat 1647) 1023,
  Q.frac (Z.ofNat 1833) 1023,
  Q.frac (Z.ofNat 1991) 1023,
  Q.frac (Z.ofNat 2128) 1023,
  Q.frac (Z.ofNat 2248) 1023,
  Q.frac (Z.ofNat 2356) 1023,
  Q.frac (Z.ofNat 2454) 1023,
  Q.frac (Z.ofNat 2543) 1023,
  Q.frac (Z.ofNat 2625) 1023,
  Q.frac (Z.ofNat 2701) 1023,
  Q.frac (Z.ofNat 2772) 1023,
  Q.frac (Z.ofNat 2838) 1023,
  Q.frac (Z.ofNat 2900) 1023,
  Q.frac (Z.ofNat 2958) 1023,
  Q.frac (Z.ofNat 3014) 1023,
  Q.frac (Z.ofNat 3066) 1023,
  Q.frac (Z.ofNat 3116) 1023]

/-- The `n`-th entry (`0` beyond); core's `List.getD` depends on `propext`. -/
def getQ : List Q → Nat → Q
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: l, n + 1 => getQ l n

def lF (n : Nat) : Q := getQ lTab (n - 1)
abbrev qF (n : Nat) : Q := dF * lF n
abbrev eF (n : Nat) : Q := expLo (qF n) (kE (qF n))
abbrev pF (n : Nat) : Q := qinvS (eF n)
/-- The bound of term `n`. -/
abbrev bF (n : Nat) : Q := invSucc n * invSucc n * pF n

/-- **The check of term `n`**: `e^{ℓₙ} ≤ n + 1`, and `pₙ e^{δℓₙ} ≥ 1` through the enclosure of `e^{δℓₙ}`. -/
def farOK (n : Nat) : Bool :=
  expOK (lF n) (kE (lF n)) && decide (Q.Le (expHi (lF n) (kE (lF n))) (qn (n + 1))) &&
    expOK (qF n) (kE (qF n)) && decide (Q.Le 0 (pF n)) && decide (Q.Le 1 (pF n * eF n))

theorem farOK_spec {n : Nat} (h : farOK n = true) {s : C} (hσ : R.Le (R.ofQ (2 + dF)) s.re) :
    R.Le (R.ofQ (-(bF n))) (zt s n).re := by
  have h1 := xe_band h
  have h2 := xe_band h1.1
  have h3 := xe_band h2.1
  have h4 := xe_band h3.1
  have hl : R.Le (R.ofQ (lF n)) (R.lnatP n) :=
    R.log_lo (R.le_trans (expEnc_spec h4.1).2 (R.ofQ_le (of_decide_eq_true h4.2)))
  have hp0 : Q.Le 0 (pF n) := of_decide_eq_true h2.2
  have hpe : Q.Le 1 (pF n * eF n) := of_decide_eq_true h1.2
  have hp : R.Le (R.ofQ 1) (R.ofQ (pF n) * R.exp (R.ofQ (qF n))) :=
    R.le_trans (R.ofQ_le hpe) (R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (pF n * eF n))
      (e2 := .mul (.const (pF n)) (.const (eF n))) fun _ => Q.eqv_refl' _)
      (R.mul_le_mul_left (R.ofQ_le hp0) (expEnc_spec h3.2).1))
  exact zt_re_far (by decide) hσ n hl (Q.eqv_refl' _) hp

theorem farAll : ∀ n, n < 20 → farOK (n + 1) = true := by decide +kernel

/-- The running lower bound `1 − Σ_{1 ≤ n ≤ N} bₙ`. -/
def sFar : Nat → Q
  | 0 => 1
  | N + 1 => sFar N + -(bF (N + 1))

theorem zt_zero_re (s : C) : R.Le (R.ofQ 1) (zt s 0).re :=
  R.le_of_eqv (R.eqv_symm (npow_one s).1)

theorem zp_far {s : C} (hσ : R.Le (R.ofQ (2 + dF)) s.re) :
    ∀ N, (∀ n, n < N → farOK (n + 1) = true) → R.Le (R.ofQ (sFar N)) (zp s (N + 1)).re
  | 0, _ => R.le_trans (zt_zero_re s) (R.le_of_eqv (RE.eqv [(zt s 0).re] (e1 := .var 0)
      (e2 := .add (.const 0) (.var 0)) fun v => show Q.Eqv (v 0) (0 + v 0) by generalize v 0 = a; pring))
  | N + 1, h => by
    have ih := zp_far hσ N fun n hn => h n (Nat.lt_succ_of_lt hn)
    have t := farOK_spec (h N (Nat.lt_succ_self N)) hσ
    exact R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (sFar N + -(bF (N + 1))))
      (e2 := .add (.const (sFar N)) (.const (-(bF (N + 1))))) fun _ => Q.eqv_refl' _) (R.add_le_add ih t)

theorem sF_ok : Q.Le (Q.frac (Z.ofNat 1) 1) (sFar 20 + -(invSucc 20)) := by decide +kernel

/-- **`Re ζ(s) ≥ 1/2` for `Re s ≥ 2367/1024`**, `ζ` the Dirichlet series of E1, at every height. -/
theorem re_zeta2_far {s : C} (hσ : R.Le (R.ofQ (2 + dF)) s.re) (h2 : R.Le (R.ofQ 2) s.re) :
    R.Le (R.ofQ (Q.frac (Z.ofNat 1) 1)) (zeta2 s h2).re := by
  have p := zp_far hσ 20 farAll
  have t := R.telSeq_lo (P := fun N => (zp s N).re) (u := fun N => (zt s N).re) (fun _ => R.eqv_refl _)
    (zt_re_abs h2) 20
  refine R.le_trans (R.ofQ_le sF_ok) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (sFar 20 + -(invSucc 20)))
    (e2 := .add (.const (sFar 20)) (.neg (.const (invSucc 20)))) fun _ => Q.eqv_refl' _)) ?_)
  exact R.le_trans (R.add_le_add p (R.le_refl _)) t

theorem two_le_far {s : C} (hσ : R.Le (R.ofQ (2 + dF)) s.re) : R.Le (R.ofQ 2) s.re :=
  R.le_trans (R.ofQ_le (by decide)) hσ

/-- **The same for the Euler–Maclaurin `ζ_E`** (F6), which is the Dirichlet series there (`C.zetaE_eq_zeta2`). -/
theorem re_zetaE_far (s : C) {σS : Q} (h0 : Q.Le 0 σS) (hS : R.Le (n1 s) (R.ofQ σS)) (hσ0 : R.Le (R.ofQ 0) s.re)
    (a : CApart (s + -one)) (N0 : Nat) (hN : Q.Le (σS + 2) (qn (N0 + 2))) (hσ : R.Le (R.ofQ (2 + dF)) s.re) :
    R.Le (R.ofQ (Q.frac (Z.ofNat 1) 1)) (zetaE s h0 hS hσ0 a N0 hN).re :=
  R.le_of_le_of_eqv (re_zeta2_far hσ (two_le_far hσ)) (R.eqv_symm (zetaE_eq_zeta2 s h0 hS hσ0 a N0 hN (two_le_far hσ)).1)

end C

end TDLean.PureReal
