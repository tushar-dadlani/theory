/-
  TDLean.Constructive.CxFixPt -- **W979: a fixed-point integer layer for the slope checker** (move 11).

  The slope checker (W965) works with unnormalised rationals `Q`: every operation builds a structure and two or three `Int`
  products, and an `Int` comparison inside `pyLin` costs more than a multiplication in the kernel. Here the same slope forms
  are carried by **integer mantissas at a fixed scale** `m / 2^e` (`Cx.fkq`):
  * sums are exact `Int` additions (`Cx.fkq_add`), products add scales (`Cx.fkq_mul`), rounding back is one floor division
    (`Cx.fkDn`, `Cx.fkUp`, **`Cx.fkq_dn`**, **`Cx.fkq_up`**), reciprocals `⌊2^{3e}/D⌋` with the upper end `+1` (**`Cx.fk_rc`**);
  * sign tests read the constructor of the integer (`Cx.fkNn`), no `Int` order decision;
  * products with a nonnegative factor need one sign test (`Cx.fkPL`, `Cx.fkPH`, **`Cx.fk_pl`**, **`Cx.fk_ph`**, also in
    `t`-scaled form);
  * slope forms `Cx.FkQ` with the meaning `Cx.fkP` (a `Cx.PsQ`), operations `Cx.fkAdd`, `Cx.fkNeg`, `Cx.fkCm` (a rational
    constant at scale `2^k`), `Cx.fkCmI` (a nonnegative real constant in an interval), `Cx.fkMul` (two nonnegative forms),
    `Cx.fkWh` (whole-interval enclosure), each with its soundness lemma (`Cx.fk_add`, …);
  * **`Cx.fk_w`**: the slope form of any `w` with `w·((u − p)² + p₂) = 1` on `[x₀, x₁]` (`Cx.fkW`), the kernel factor of
    every atom, pair and Weierstrass term.
  The rounding lemmas are proved once; the checker built on this layer is `Cx.CxPhiFk` (W980).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPhiSlope

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Fixed-point rationals -/

/-- The rational `m / 2^e`. -/
def fkq (e : Nat) (m : Int) : Q := ⟨m, 2 ^ e, Nat.pow_pos (by decide)⟩

macro "fkr" : tactic =>
  `(tactic| ((try simp only [RE.ev]); unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, fkq, cond,
    Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; (try push_cast); (try simp only [Nat.pow_add, Int.pow_add, Int.natCast_mul, Int.natCast_pow]); (try iring)))

theorem fk_pow_pos (e : Nat) : (0 : Int) < ((2 ^ e : Nat) : Int) := Int.ofNat_lt.2 (Nat.pow_pos (by decide))

theorem fkq_le {e : Nat} {a b : Int} (h : a ≤ b) : Q.Le (fkq e a) (fkq e b) :=
  Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (fk_pow_pos e))

theorem fkq_le' {e : Nat} {a b : Int} (h : Q.Le (fkq e a) (fkq e b)) : a ≤ b :=
  Int.le_of_mul_le_mul_right h (fk_pow_pos e)

theorem fkq_nn {e : Nat} {a : Int} (h : 0 ≤ a) : Q.Le 0 (fkq e a) := by
  show 0 * ((2 ^ e : Nat) : Int) ≤ a * 1
  rw [Int.zero_mul, Int.mul_one]; exact h

theorem fkq_add (e : Nat) (a b : Int) : Q.Eqv (fkq e (a + b)) (fkq e a + fkq e b) := by
  unfold Q.Eqv; simp only [add_num, add_den, fkq, Int.natCast_mul]; push_cast; iring

theorem fkq_mul (e f : Nat) (a b : Int) : Q.Eqv (fkq (e + f) (a * b)) (fkq e a * fkq f b) := by
  unfold Q.Eqv; simp only [mul_num, mul_den, fkq, Nat.pow_add, Int.natCast_mul, Int.natCast_pow]; (try iring)

theorem fkq_shl (e k : Nat) (a : Int) : Q.Eqv (fkq (k + e) (a * ((2 ^ k : Nat) : Int))) (fkq e a) := by
  unfold Q.Eqv; simp only [fkq, Nat.pow_add, Int.natCast_mul, Int.natCast_pow]; iring

theorem fkq_zero (e : Nat) : Q.Eqv (fkq e 0) 0 := by
  unfold Q.Eqv; simp only [fkq, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring

/-! ## Rounding -/

/-- Round down from scale `2^{k+e}` to `2^e`. -/
def fkDn (k : Nat) (m : Int) : Int := fdiv m (2 ^ k)
/-- Round up. -/
def fkUp (k : Nat) (m : Int) : Int := -(fdiv (-m) (2 ^ k))

theorem fkq_dn (e k : Nat) (m : Int) : Q.Le (fkq e (fkDn k m)) (fkq (k + e) m) := by
  show fdiv m (2 ^ k) * ((2 ^ (k + e) : Nat) : Int) ≤ m * ((2 ^ e : Nat) : Int)
  rw [fdiv_eq _ (Nat.pow_pos (by decide)), Nat.pow_add, Int.natCast_mul, ← Int.mul_assoc]
  exact Int.mul_le_mul_of_nonneg_right (Int.ediv_mul_le _ (Int.ne_of_gt (fk_pow_pos k))) (Int.le_of_lt (fk_pow_pos e))

theorem fkq_up (e k : Nat) (m : Int) : Q.Le (fkq (k + e) m) (fkq e (fkUp k m)) := by
  show m * ((2 ^ e : Nat) : Int) ≤ -(fdiv (-m) (2 ^ k)) * ((2 ^ (k + e) : Nat) : Int)
  rw [fdiv_eq _ (Nat.pow_pos (by decide)), Nat.pow_add, Int.natCast_mul, ← Int.mul_assoc]
  have h := Int.ediv_mul_le (-m) (Int.ne_of_gt (fk_pow_pos k))
  refine Int.mul_le_mul_of_nonneg_right ?_ (Int.le_of_lt (fk_pow_pos e))
  rw [Int.neg_mul]
  generalize (-m) / ((2 ^ k : Nat) : Int) * ((2 ^ k : Nat) : Int) = Y at h ⊢
  omega

theorem fkDn_nn (k : Nat) {m : Int} (h : 0 ≤ m) : 0 ≤ fkDn k m := by
  unfold fkDn; rw [fdiv_eq _ (Nat.pow_pos (by decide))]
  exact Int.ediv_nonneg h (Int.le_of_lt (fk_pow_pos k))

/-! ## Sign tests by the constructor -/

def fkNn (c : Int) : Bool := match c with
  | .ofNat _ => true
  | .negSucc _ => false

theorem fkNn_t {c : Int} (h : fkNn c = true) : 0 ≤ c := by
  cases c with
  | ofNat n => exact Int.natCast_nonneg n
  | negSucc n => exact absurd h (by simp only [fkNn]; decide)

theorem fkNn_f {c : Int} (h : fkNn c = false) : c < 0 := by
  cases c with
  | ofNat n => exact absurd h (by simp only [fkNn]; decide)
  | negSucc n => exact Int.negSucc_lt_zero n

/-- `max(0, z)`. -/
def fkM0 (z : Int) : Int := cond (fkNn z) z 0

theorem fkM0_nn (z : Int) : 0 ≤ fkM0 z := by
  unfold fkM0; cases h : fkNn z
  · exact Int.le_refl 0
  · exact fkNn_t h

theorem fk_m0 {P : Nat} {z : Int} {Y : R} (h : R.Le (R.ofQ (fkq P z)) Y) (h0 : R.Le (R.ofQ 0) Y) : R.Le (R.ofQ (fkq P (fkM0 z))) Y := by
  unfold fkM0; cases fkNn z
  · exact R.le_trans (R.ofQ_le (Q.le_of_eqv (fkq_zero P))) h0
  · exact h

/-! ## Reciprocals -/

/-- `⌊2^{3P}/D⌋`: a lower bound of `1/(D/2^{2P})` at scale `2^P`; `+1` gives an upper bound. -/
def fkRc (P : Nat) (D : Int) : Int := fdiv ((2 ^ (P + (P + P)) : Nat) : Int) D.toNat

theorem fk_rc (P : Nat) {D : Int} (hD : 0 < D) :
    Q.Le (fkq P (fkRc P D) * fkq (P + P) D) 1 ∧ Q.Le 1 (fkq P (fkRc P D + 1) * fkq (P + P) D) ∧ 0 ≤ fkRc P D := by
  cases D with
  | negSucc n => exact absurd hD (Int.not_lt.2 (Int.le_of_lt (Int.negSucc_lt_zero n)))
  | ofNat d =>
    have hd : 0 < d := Int.ofNat_lt.1 hD
    have e1 : fkRc P (Int.ofNat d) = ((2 ^ (P + (P + P)) / d : Nat) : Int) := rfl
    rw [e1]
    have hpw : 2 ^ (P + (P + P)) = 2 ^ P * 2 ^ (P + P) := Nat.pow_add _ _ _
    refine ⟨?_, ?_, Int.natCast_nonneg _⟩
    · show ((2 ^ (P + (P + P)) / d : Nat) : Int) * ((d : Nat) : Int) * 1 ≤ 1 * ((2 ^ P * 2 ^ (P + P) : Nat) : Int)
      rw [Int.mul_one, Int.one_mul, ← hpw, ← Int.natCast_mul]
      exact Int.ofNat_le.2 (Nat.div_mul_le_self _ _)
    · show 1 * ((2 ^ P * 2 ^ (P + P) : Nat) : Int) ≤ (((2 ^ (P + (P + P)) / d : Nat) : Int) + 1) * ((d : Nat) : Int) * 1
      rw [Int.mul_one, Int.one_mul, ← hpw, show ((2 ^ (P + (P + P)) / d : Nat) : Int) + 1 = ((2 ^ (P + (P + P)) / d + 1 : Nat) : Int) from rfl,
        ← Int.natCast_mul]
      refine Int.ofNat_le.2 ?_
      have hdm := Nat.div_add_mod (2 ^ (P + (P + P))) d
      have hml := Nat.mod_lt (2 ^ (P + (P + P))) hd
      rw [Nat.succ_mul, Nat.mul_comm (2 ^ (P + (P + P)) / d) d]
      exact Nat.le_trans (Nat.le_of_eq hdm.symm) (Nat.add_le_add_left (Nat.le_of_lt hml) _)

/-! ## Products with a nonnegative factor -/

/-- Lower bound of `E·X` for `E ∈ [eL, eH]`, `eL ≥ 0`, `X ≥ lo`. -/
def fkPL (eL eH lo : Int) : Int := cond (fkNn lo) (eL * lo) (eH * lo)
/-- Upper bound of `E·X` for `X ≤ hi`. -/
def fkPH (eL eH hi : Int) : Int := cond (fkNn hi) (eH * hi) (eL * hi)

theorem fk_cpos {E X L : R} {eL : Q} (he0 : Q.Le 0 eL) (he : R.Le (R.ofQ eL) E) (hL0 : R.Le (R.ofQ 0) L) (hx : R.Le L X) :
    R.Le (R.ofQ eL * L) (E * X) :=
  rmul_le2 he hx (R.le_trans (R.ofQ_le he0) he) hL0

theorem fk_cneg {E X L : R} {eH : Q} (hE0 : R.Le (R.ofQ 0) E) (he : R.Le E (R.ofQ eH)) (hL0 : R.Le L (R.ofQ 0)) (hx : R.Le L X) :
    R.Le (R.ofQ eH * L) (E * X) := by
  have nL : R.Le (R.ofQ 0) (-L) := R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun v => by simp only [RE.ev]; decide))
    (R.neg_le_neg hL0)
  have a := R.mul_le_mul_nonneg he nL
  refine R.le_trans (R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.neg_le_neg a) (R.le_of_eqv ?_))) (R.mul_le_mul_left' hE0 hx)
  · exact RE.eqv [L] (e1 := .mul (.const eH) (.var 0)) (e2 := .neg (.mul (.const eH) (.neg (.var 0)))) fun v => by qrc
  · exact RE.eqv [E, L] (e1 := .neg (.mul (.var 0) (.neg (.var 1)))) (e2 := .mul (.var 0) (.var 1)) fun v => by qrc

/-- **`E·X ≥ fkPL`** with a real lower bound `t·lo` (`t ≥ 0`; `t = 1` gives the value form). -/
theorem fk_plT {P : Nat} {E X t : R} {eL eH lo : Int} (he0 : 0 ≤ eL) (he1 : R.Le (R.ofQ (fkq P eL)) E)
    (he2 : R.Le E (R.ofQ (fkq P eH))) (ht : R.Le (R.ofQ 0) t) (hx : R.Le (t * R.ofQ (fkq P lo)) X) :
    R.Le (t * R.ofQ (fkq (P + P) (fkPL eL eH lo))) (E * X) := by
  have hE0 : R.Le (R.ofQ 0) E := R.le_trans (R.ofQ_le (fkq_nn he0)) he1
  unfold fkPL
  cases h : fkNn lo
  · have hl : lo < 0 := fkNn_f h
    have L0 : R.Le (t * R.ofQ (fkq P lo)) (R.ofQ 0) :=
      R.le_trans (R.mul_le_mul_left' ht (R.ofQ_le (Q.le_trans (fkq_le (Int.le_of_lt hl)) (Q.le_of_eqv (fkq_zero P)))))
        (R.le_of_eqv (RE.eqv [t] (e1 := .mul (.var 0) (.const 0)) (e2 := .const 0) fun v => by qrc))
    refine R.le_trans (R.le_of_eqv ?_) (fk_cneg hE0 he2 L0 hx)
    exact RE.eqv [t] (e1 := .mul (.var 0) (.const (fkq (P + P) (eH * lo)))) (e2 := .mul (.const (fkq P eH)) (.mul (.var 0) (.const (fkq P lo))))
      fun v => by fkr; (try (simp only [Nat.pow_add, Int.pow_add, Int.natCast_mul, Int.natCast_pow]; iring))
  · have hl : 0 ≤ lo := fkNn_t h
    have L0 : R.Le (R.ofQ 0) (t * R.ofQ (fkq P lo)) := R.mul_nonneg ht (R.ofQ_le (fkq_nn hl))
    refine R.le_trans (R.le_of_eqv ?_) (fk_cpos (fkq_nn he0) he1 L0 hx)
    exact RE.eqv [t] (e1 := .mul (.var 0) (.const (fkq (P + P) (eL * lo)))) (e2 := .mul (.const (fkq P eL)) (.mul (.var 0) (.const (fkq P lo))))
      fun v => by fkr; (try (simp only [Nat.pow_add, Int.pow_add, Int.natCast_mul, Int.natCast_pow]; iring))

/-- **`E·X ≤ fkPH`** with a real upper bound `t·hi`. -/
theorem fk_phT {P : Nat} {E X t : R} {eL eH hi : Int} (he0 : 0 ≤ eL) (he1 : R.Le (R.ofQ (fkq P eL)) E)
    (he2 : R.Le E (R.ofQ (fkq P eH))) (ht : R.Le (R.ofQ 0) t) (hx : R.Le X (t * R.ofQ (fkq P hi))) :
    R.Le (E * X) (t * R.ofQ (fkq (P + P) (fkPH eL eH hi))) := by
  have n : R.Le (t * R.ofQ (fkq P (-hi))) (-X) := R.le_trans (R.le_of_eqv (RE.eqv [t] (e1 := .mul (.var 0) (.const (fkq P (-hi))))
    (e2 := .neg (.mul (.var 0) (.const (fkq P hi)))) fun v => by fkr)) (R.neg_le_neg hx)
  have l := fk_plT he0 he1 he2 ht n
  refine R.le_trans (R.le_of_eqv (RE.eqv [E, X] (e1 := .mul (.var 0) (.var 1)) (e2 := .neg (.mul (.var 0) (.neg (.var 1)))) fun v => by qrc))
    (R.le_trans (R.neg_le_neg l) (R.le_of_eqv ?_))
  have e : Q.Eqv (-fkq (P + P) (fkPL eL eH (-hi))) (fkq (P + P) (fkPH eL eH hi)) := by
    unfold fkPL fkPH
    cases h : fkNn hi
    · cases h' : fkNn (-hi)
      · exact absurd (fkNn_f h') (by have := fkNn_f h; omega)
      · fkr
    · cases h' : fkNn (-hi)
      · fkr
      · have : hi = 0 := by have := fkNn_t h; have := fkNn_t h'; omega
        subst this; fkr
  exact RE.eqv [t] (e1 := .neg (.mul (.var 0) (.const (fkq (P + P) (fkPL eL eH (-hi)))))) (e2 := .mul (.var 0) (.const (fkq (P + P) (fkPH eL eH hi))))
    fun v => by
      simp only [RE.ev]
      refine Q.eqv_trans ?_ (Q.mul_respects (Q.eqv_refl (v 0)) e)
      unfold Q.Eqv; simp only [neg_num, neg_den, mul_num, mul_den, Int.natCast_mul]; iring

theorem fk_pl {P : Nat} {E X : R} {eL eH lo : Int} (he0 : 0 ≤ eL) (he1 : R.Le (R.ofQ (fkq P eL)) E)
    (he2 : R.Le E (R.ofQ (fkq P eH))) (hx : R.Le (R.ofQ (fkq P lo)) X) : R.Le (R.ofQ (fkq (P + P) (fkPL eL eH lo))) (E * X) := by
  have o : ∀ y : R, R.Eqv (R.ofQ 1 * y) y := fun y => RE.eqv [y] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qrc
  exact R.le_trans (R.le_of_eqv (R.eqv_symm (o _))) (fk_plT he0 he1 he2 (R.ofQ_le (by decide)) (R.le_trans (R.le_of_eqv (o _)) hx))

theorem fk_ph {P : Nat} {E X : R} {eL eH hi : Int} (he0 : 0 ≤ eL) (he1 : R.Le (R.ofQ (fkq P eL)) E)
    (he2 : R.Le E (R.ofQ (fkq P eH))) (hx : R.Le X (R.ofQ (fkq P hi))) : R.Le (E * X) (R.ofQ (fkq (P + P) (fkPH eL eH hi))) := by
  have o : ∀ y : R, R.Eqv (R.ofQ 1 * y) y := fun y => RE.eqv [y] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qrc
  exact R.le_trans (fk_phT he0 he1 he2 (R.ofQ_le (by decide)) (R.le_trans hx (R.le_of_eqv (R.eqv_symm (o _))))) (R.le_of_eqv (o _))

/-! ## Rounding of products, as reals -/

theorem fk_dnR (P k : Nat) (m : Int) : R.Le (R.ofQ (fkq P (fkDn k m))) (R.ofQ (fkq (k + P) m)) := R.ofQ_le (fkq_dn P k m)
theorem fk_upR (P k : Nat) (m : Int) : R.Le (R.ofQ (fkq (k + P) m)) (R.ofQ (fkq P (fkUp k m))) := R.ofQ_le (fkq_up P k m)

theorem fk_mulR (e f : Nat) (a b : Int) : R.Eqv (R.ofQ (fkq (e + f) (a * b))) (R.ofQ (fkq e a) * R.ofQ (fkq f b)) :=
  R.eqv_trans (RE.eqv [] (e1 := .const (fkq (e + f) (a * b))) (e2 := .const (fkq e a * fkq f b)) fun v => fkq_mul e f a b) (ofQ_mul2 _ _)

theorem fk_addR (e : Nat) (a b : Int) : R.Eqv (R.ofQ (fkq e (a + b))) (R.ofQ (fkq e a) + R.ofQ (fkq e b)) :=
  R.eqv_trans (RE.eqv [] (e1 := .const (fkq e (a + b))) (e2 := .const (fkq e a + fkq e b)) fun v => fkq_add e a b) R.ofQ_add

theorem fk_negR (e : Nat) (a : Int) : R.Eqv (R.ofQ (fkq e (-a))) (-R.ofQ (fkq e a)) :=
  RE.eqv [] (e1 := .const (fkq e (-a))) (e2 := .neg (.const (fkq e a))) fun v => by fkr

/-! ## Slope forms with integer mantissas -/

structure FkQ where
  vL : Int
  vH : Int
  sL : Int
  sH : Int

/-- The meaning of an integer slope form at scale `2^P`. -/
def fkP (P : Nat) (x : FkQ) : PsQ := ⟨fkq P x.vL, fkq P x.vH, fkq P x.sL, fkq P x.sH⟩

def fkZ : FkQ := ⟨0, 0, 0, 0⟩
def fkAdd (x y : FkQ) : FkQ := ⟨x.vL + y.vL, x.vH + y.vH, x.sL + y.sL, x.sH + y.sH⟩
def fkNeg (x : FkQ) : FkQ := ⟨-x.vH, -x.vL, -x.sH, -x.sL⟩

theorem fk_wk {t X0 Xu : R} (ht : R.Le (R.ofQ 0) t) {x y : PsQ} (h : PsAE t X0 Xu x) (h1 : R.Le (R.ofQ y.vL) (R.ofQ x.vL))
    (h2 : R.Le (R.ofQ x.vH) (R.ofQ y.vH)) (h3 : R.Le (R.ofQ y.sL) (R.ofQ x.sL)) (h4 : R.Le (R.ofQ x.sH) (R.ofQ y.sH)) :
    PsAE t X0 Xu y :=
  ⟨R.le_trans h1 h.v1, R.le_trans h.v2 h2, R.le_trans (R.mul_le_mul_left' ht h3) h.s1, R.le_trans h.s2 (R.mul_le_mul_left' ht h4)⟩

theorem fk_cg {t X0 Xu X0' Xu' : R} {x : PsQ} (e0 : R.Eqv X0 X0') (eu : R.Eqv Xu Xu') (h : PsAE t X0 Xu x) : PsAE t X0' Xu' x := by
  have e : R.Eqv (Xu + -X0) (Xu' + -X0') := R.add_respects eu (R.neg_respects e0)
  exact ⟨R.le_trans h.v1 (R.le_of_eqv e0), R.le_trans (R.le_of_eqv (R.eqv_symm e0)) h.v2, R.le_trans h.s1 (R.le_of_eqv e),
    R.le_trans (R.le_of_eqv (R.eqv_symm e)) h.s2⟩

theorem fk_zero (P : Nat) (t : R) (ht : R.Le (R.ofQ 0) t) : PsAE t (R.ofQ 0) (R.ofQ 0) (fkP P fkZ) :=
  fk_wk ht (ps_zero t) (R.ofQ_le (Q.le_of_eqv (fkq_zero P))) (R.ofQ_le (Q.le_of_eqv (Q.eqv_symm (fkq_zero P))))
    (R.ofQ_le (Q.le_of_eqv (fkq_zero P))) (R.ofQ_le (Q.le_of_eqv (Q.eqv_symm (fkq_zero P))))

theorem fk_add0 {t X0 Xu Y0 Yu : R} {x y : PsQ} (hx : PsAE t X0 Xu x) (hy : PsAE t Y0 Yu y) :
    PsAE t (X0 + Y0) (Xu + Yu) ⟨x.vL + y.vL, x.vH + y.vH, x.sL + y.sL, x.sH + y.sH⟩ := by
  have e : R.Eqv ((Xu + -X0) + (Yu + -Y0)) (Xu + Yu + -(X0 + Y0)) :=
    RE.eqv [X0, Xu, Y0, Yu] (e2 := .add (.add (.var 1) (.var 3)) (.neg (.add (.var 0) (.var 2))))
      (e1 := .add (.add (.var 1) (.neg (.var 0))) (.add (.var 3) (.neg (.var 2)))) fun v => by qrc
  refine ⟨py_addR hx.v1 hy.v1, py_addR' hx.v2 hy.v2, ?_, ?_⟩
  · exact R.le_trans (R.le_of_eqv (R.eqv_symm (ps_tmul t _ _))) (R.le_trans (R.add_le_add hx.s1 hy.s1) (R.le_of_eqv e))
  · exact R.le_trans (R.le_of_eqv (R.eqv_symm e)) (R.le_trans (R.add_le_add hx.s2 hy.s2) (R.le_of_eqv (ps_tmul t _ _)))

theorem fk_add {P : Nat} {t X0 Xu Y0 Yu : R} (ht : R.Le (R.ofQ 0) t) {x y : FkQ} (hx : PsAE t X0 Xu (fkP P x))
    (hy : PsAE t Y0 Yu (fkP P y)) : PsAE t (X0 + Y0) (Xu + Yu) (fkP P (fkAdd x y)) :=
  fk_wk ht (fk_add0 hx hy) (R.ofQ_le (Q.le_of_eqv (fkq_add P _ _))) (R.ofQ_le (Q.le_of_eqv (Q.eqv_symm (fkq_add P _ _))))
    (R.ofQ_le (Q.le_of_eqv (fkq_add P _ _))) (R.ofQ_le (Q.le_of_eqv (Q.eqv_symm (fkq_add P _ _))))

theorem fk_neg {P : Nat} {t X0 Xu : R} {x : FkQ} (hx : PsAE t X0 Xu (fkP P x)) : PsAE t (-X0) (-Xu) (fkP P (fkNeg x)) :=
  ps_neg hx

/-- `c·X` for `c ≥ 0` at scale `2^k`. -/
def fkCmP (k : Nat) (c : Int) (x : FkQ) : FkQ := ⟨fkDn k (c * x.vL), fkUp k (c * x.vH), fkDn k (c * x.sL), fkUp k (c * x.sH)⟩

theorem fk_cmP {P k : Nat} {c : Int} (hc : 0 ≤ c) {t X0 Xu : R} (ht : R.Le (R.ofQ 0) t) {x : FkQ} (hx : PsAE t X0 Xu (fkP P x)) :
    PsAE t (R.ofQ (fkq k c) * X0) (R.ofQ (fkq k c) * Xu) (fkP P (fkCmP k c x)) := by
  have c0 : R.Le (R.ofQ 0) (R.ofQ (fkq k c)) := R.ofQ_le (fkq_nn hc)
  have lo : ∀ m : Int, R.Le (R.ofQ (fkq P (fkDn k (c * m)))) (R.ofQ (fkq k c) * R.ofQ (fkq P m)) := fun m =>
    R.le_trans (fk_dnR P k _) (R.le_of_eqv (fk_mulR k P c m))
  have hi : ∀ m : Int, R.Le (R.ofQ (fkq k c) * R.ofQ (fkq P m)) (R.ofQ (fkq P (fkUp k (c * m)))) := fun m =>
    R.le_trans (R.le_of_eqv (R.eqv_symm (fk_mulR k P c m))) (fk_upR P k _)
  have e : R.Eqv (R.ofQ (fkq k c) * (Xu + -X0)) (R.ofQ (fkq k c) * Xu + -(R.ofQ (fkq k c) * X0)) :=
    RE.eqv [X0, Xu, R.ofQ (fkq k c)] (e1 := .mul (.var 2) (.add (.var 1) (.neg (.var 0))))
      (e2 := .add (.mul (.var 2) (.var 1)) (.neg (.mul (.var 2) (.var 0)))) fun v => by qrc
  have tc : ∀ m : Int, R.Eqv (t * (R.ofQ (fkq k c) * R.ofQ (fkq P m))) (R.ofQ (fkq k c) * (t * R.ofQ (fkq P m))) := fun m =>
    RE.eqv [t, R.ofQ (fkq k c), R.ofQ (fkq P m)] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.var 1) (.mul (.var 0) (.var 2)))
      fun v => by qrc
  refine ⟨R.le_trans (lo _) (R.mul_le_mul_left' c0 hx.v1), R.le_trans (R.mul_le_mul_left' c0 hx.v2) (hi _), ?_, ?_⟩
  · exact R.le_trans (R.mul_le_mul_left' ht (lo _)) (R.le_trans (R.le_of_eqv (tc _)) (R.le_trans (R.mul_le_mul_left' c0 hx.s1) (R.le_of_eqv e)))
  · exact R.le_trans (R.le_of_eqv (R.eqv_symm e)) (R.le_trans (R.mul_le_mul_left' c0 hx.s2) (R.le_trans (R.le_of_eqv (R.eqv_symm (tc _)))
      (R.mul_le_mul_left' ht (hi _))))

/-- `c·X` for a constant `c` at scale `2^k` (one sign test). -/
def fkCm (k : Nat) (c : Int) (x : FkQ) : FkQ := cond (fkNn c) (fkCmP k c x) (fkNeg (fkCmP k (-c) x))

theorem fk_cm {P k : Nat} (c : Int) {t X0 Xu : R} (ht : R.Le (R.ofQ 0) t) {x : FkQ} (hx : PsAE t X0 Xu (fkP P x)) :
    PsAE t (R.ofQ (fkq k c) * X0) (R.ofQ (fkq k c) * Xu) (fkP P (fkCm k c x)) := by
  unfold fkCm
  cases h : fkNn c
  · have hc : 0 ≤ -c := by have := fkNn_f h; omega
    have n := fk_neg (fk_cmP (k := k) hc ht hx)
    have ee : ∀ X : R, R.Eqv (-(R.ofQ (fkq k (-c)) * X)) (R.ofQ (fkq k c) * X) := fun X =>
      R.eqv_trans (R.neg_respects (R.mul_respects (fk_negR k c) (R.eqv_refl _)))
        (RE.eqv [X, R.ofQ (fkq k c)] (e1 := .neg (.mul (.neg (.var 1)) (.var 0))) (e2 := .mul (.var 1) (.var 0)) fun v => by qrc)
    exact fk_cg (ee _) (ee _) n
  · exact fk_cmP (fkNn_t h) ht hx

/-- `E·X` for a real `E ∈ [eL, eH]`, `eL ≥ 0`. -/
def fkCmI (P : Nat) (eL eH : Int) (x : FkQ) : FkQ :=
  ⟨fkDn P (fkPL eL eH x.vL), fkUp P (fkPH eL eH x.vH), fkDn P (fkPL eL eH x.sL), fkUp P (fkPH eL eH x.sH)⟩

theorem fk_cmI {P : Nat} {E : R} {eL eH : Int} (he0 : 0 ≤ eL) (he1 : R.Le (R.ofQ (fkq P eL)) E) (he2 : R.Le E (R.ofQ (fkq P eH)))
    {t X0 Xu : R} (ht : R.Le (R.ofQ 0) t) {x : FkQ} (hx : PsAE t X0 Xu (fkP P x)) : PsAE t (E * X0) (E * Xu) (fkP P (fkCmI P eL eH x)) := by
  have e : R.Eqv (E * (Xu + -X0)) (E * Xu + -(E * X0)) :=
    RE.eqv [X0, Xu, E] (e1 := .mul (.var 2) (.add (.var 1) (.neg (.var 0))))
      (e2 := .add (.mul (.var 2) (.var 1)) (.neg (.mul (.var 2) (.var 0)))) fun v => by qrc
  refine ⟨R.le_trans (fk_dnR P P _) (fk_pl he0 he1 he2 hx.v1), R.le_trans (fk_ph he0 he1 he2 hx.v2) (fk_upR P P _), ?_, ?_⟩
  · exact R.le_trans (R.mul_le_mul_left' ht (fk_dnR P P _)) (R.le_trans (fk_plT he0 he1 he2 ht hx.s1) (R.le_of_eqv e))
  · exact R.le_trans (R.le_of_eqv (R.eqv_symm e)) (R.le_trans (fk_phT he0 he1 he2 ht hx.s2) (R.mul_le_mul_left' ht (fk_upR P P _)))

/-- The whole-interval enclosure `X₀ + [0, h]·s` (`h ≥ 0` at scale `2^P`). -/
def fkWh (P : Nat) (x : FkQ) (h : Int) : Int × Int :=
  (x.vL + fkDn P (cond (fkNn x.sL) 0 (x.sL * h)), x.vH + fkUp P (cond (fkNn x.sH) (x.sH * h) 0))

theorem fk_wh {P : Nat} {t X0 Xu : R} {x : FkQ} (hx : PsAE t X0 Xu (fkP P x)) {h : Int} (ht : R.Le (R.ofQ 0) t)
    (hth : R.Le t (R.ofQ (fkq P h))) :
    R.Le (R.ofQ (fkq P (fkWh P x h).1)) Xu ∧ R.Le Xu (R.ofQ (fkq P (fkWh P x h).2)) := by
  have e : R.Eqv (X0 + (Xu + -X0)) Xu := RE.eqv [X0, Xu] (e1 := .add (.var 0) (.add (.var 1) (.neg (.var 0)))) (e2 := .var 1)
    fun v => by qrc
  have z : R.Eqv (R.ofQ (fkq (P + P) 0)) (R.ofQ 0) := RE.eqv [] (e1 := .const (fkq (P + P) 0)) (e2 := .const 0) fun v => by fkr
  have tz : ∀ q : Q, R.Eqv (t * R.ofQ q) (R.ofQ q * t) := fun q =>
    RE.eqv [t] (e1 := .mul (.var 0) (.const q)) (e2 := .mul (.const q) (.var 0)) fun v => by qrc
  constructor
  · refine R.le_trans (R.le_of_eqv (fk_addR P _ _)) (R.le_trans (R.add_le_add hx.v1 (R.le_trans (fk_dnR P P _) ?_)) (R.le_of_eqv e))
    cases hs : fkNn x.sL
    · have hn : R.Le (R.ofQ (fkq P x.sL)) (R.ofQ 0) := R.ofQ_le (Q.le_trans (fkq_le (Int.le_of_lt (fkNn_f hs))) (Q.le_of_eqv (fkq_zero P)))
      have a := R.mul_le_mul_nonneg hth (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun v => by
        simp only [RE.ev]; decide)) (R.neg_le_neg hn))
      refine R.le_trans (R.le_of_eqv (R.eqv_trans (fk_mulR P P x.sL h) ?_)) (R.le_trans (R.neg_le_neg a) (R.le_trans (R.le_of_eqv ?_) hx.s1))
      · exact RE.eqv [] (e1 := .mul (.const (fkq P x.sL)) (.const (fkq P h))) (e2 := .neg (.mul (.const (fkq P h)) (.neg (.const (fkq P x.sL)))))
          fun v => by qrc
      · exact RE.eqv [t] (e1 := .neg (.mul (.var 0) (.neg (.const (fkq P x.sL))))) (e2 := .mul (.var 0) (.const (fkq P x.sL))) fun v => by qrc
    · exact R.le_trans (R.le_of_eqv z) (R.le_trans (R.mul_nonneg ht (R.ofQ_le (fkq_nn (fkNn_t hs)))) hx.s1)
  · refine R.le_trans (R.le_of_eqv (R.eqv_symm e)) (R.le_trans (R.add_le_add hx.v2 (R.le_trans ?_ (fk_upR P P _))) (R.le_of_eqv (R.eqv_symm (fk_addR P _ _))))
    cases hs : fkNn x.sH
    · have hn : R.Le (R.ofQ (fkq P x.sH)) (R.ofQ 0) := R.ofQ_le (Q.le_trans (fkq_le (Int.le_of_lt (fkNn_f hs))) (Q.le_of_eqv (fkq_zero P)))
      have a := R.mul_le_mul_left' ht hn
      exact R.le_trans hx.s2 (R.le_trans a (R.le_of_eqv (R.eqv_trans (RE.eqv [t] (e1 := .mul (.var 0) (.const 0)) (e2 := .const 0)
        fun v => by qrc) (R.eqv_symm z))))
    · refine R.le_trans hx.s2 (R.le_trans (R.le_of_eqv (tz _)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (fkq_nn (fkNn_t hs))) hth)
        (R.le_of_eqv (R.eqv_symm (fk_mulR P P x.sH h)))))

/-- Product of two slope forms with `X ≥ 0`, `Y ≥ 0` (`x.vL, y.vL ≥ 0`) and a whole-interval enclosure `yw` of `Y` (`yw.1 ≥ 0`). -/
def fkMul (P : Nat) (x y : FkQ) (yw : Int × Int) : FkQ :=
  ⟨fkDn P (x.vL * y.vL), fkUp P (x.vH * y.vH),
   fkDn P (fkPL yw.1 yw.2 x.sL + fkPL x.vL x.vH y.sL), fkUp P (fkPH yw.1 yw.2 x.sH + fkPH x.vL x.vH y.sH)⟩

theorem fk_mul {P : Nat} {t X0 Xu Y0 Yu : R} (ht : R.Le (R.ofQ 0) t) {x y : FkQ} {yw : Int × Int} (hx : PsAE t X0 Xu (fkP P x))
    (hy : PsAE t Y0 Yu (fkP P y)) (hx0 : 0 ≤ x.vL) (hy0 : 0 ≤ y.vL) (hw0 : 0 ≤ yw.1) (hw1 : R.Le (R.ofQ (fkq P yw.1)) Yu)
    (hw2 : R.Le Yu (R.ofQ (fkq P yw.2))) : PsAE t (X0 * Y0) (Xu * Yu) (fkP P (fkMul P x y yw)) := by
  have X0n : R.Le (R.ofQ 0) X0 := R.le_trans (R.ofQ_le (fkq_nn hx0)) hx.v1
  have Y0n : R.Le (R.ofQ 0) Y0 := R.le_trans (R.ofQ_le (fkq_nn hy0)) hy.v1
  have e : R.Eqv (Yu * (Xu + -X0) + X0 * (Yu + -Y0)) (Xu * Yu + -(X0 * Y0)) :=
    RE.eqv [X0, Xu, Y0, Yu] (e1 := .add (.mul (.var 3) (.add (.var 1) (.neg (.var 0)))) (.mul (.var 0) (.add (.var 3) (.neg (.var 2)))))
      (e2 := .add (.mul (.var 1) (.var 3)) (.neg (.mul (.var 0) (.var 2)))) fun v => by qrc
  have ta : ∀ a b : Int, R.Eqv (t * R.ofQ (fkq (P + P) a) + t * R.ofQ (fkq (P + P) b)) (t * R.ofQ (fkq (P + P) (a + b))) := fun a b =>
    R.eqv_trans (ps_tmul t _ _) (R.mul_respects (R.eqv_refl _) (RE.eqv [] (e1 := .const (fkq (P + P) a + fkq (P + P) b))
      (e2 := .const (fkq (P + P) (a + b))) fun v => Q.eqv_symm (fkq_add _ _ _)))
  refine ⟨R.le_trans (fk_dnR P P _) (R.le_trans (R.le_of_eqv (fk_mulR P P _ _)) (rmul_le2 hx.v1 hy.v1 X0n (R.ofQ_le (fkq_nn hy0)))),
    R.le_trans (rmul_le2 hx.v2 hy.v2 (R.le_trans X0n hx.v2) Y0n) (R.le_trans (R.le_of_eqv (R.eqv_symm (fk_mulR P P _ _))) (fk_upR P P _)),
    ?_, ?_⟩
  · refine R.le_trans (R.mul_le_mul_left' ht (fk_dnR P P _)) (R.le_trans (R.le_of_eqv (R.eqv_symm (ta _ _))) (R.le_trans (R.add_le_add
      (fk_plT hw0 hw1 hw2 ht hx.s1) (fk_plT hx0 hx.v1 hx.v2 ht hy.s1)) (R.le_of_eqv e)))
  · refine R.le_trans (R.le_of_eqv (R.eqv_symm e)) (R.le_trans (R.add_le_add (fk_phT hw0 hw1 hw2 ht hx.s2) (fk_phT hx0 hx.v1 hx.v2 ht hy.s2))
      (R.le_trans (R.le_of_eqv (ta _ _)) (R.mul_le_mul_left' ht (fk_upR P P _))))

/-! ## The kernel factor `w = 1/((u − p)² + p₂)` -/

theorem fk_sqnn (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

/-- Lower bound of `(u − p)²` on `[x₀, x₁]` at scale `2^{2P}`. -/
def fkSqL (x0 x1 p : Int) : Int :=
  cond (fkNn (x0 + -p)) ((x0 + -p) * (x0 + -p)) (cond (fkNn (p + -x1)) ((x1 + -p) * (x1 + -p)) 0)
/-- `max(x₁ − p, p − x₀)`, so `(u − p)² ≤ fkMx²`. -/
def fkMx (x0 x1 p : Int) : Int := cond (fkNn ((x1 + -p) + (x0 + -p))) (x1 + -p) (p + -x0)

theorem fkSqL_nn (x0 x1 p : Int) : 0 ≤ fkSqL x0 x1 p := by
  unfold fkSqL
  cases fkNn (x0 + -p)
  · cases fkNn (p + -x1)
    · exact Int.le_refl 0
    · exact fk_sqnn _
  · exact fk_sqnn _

theorem fk_subR (P : Nat) (a b : Int) : R.Eqv (R.ofQ (fkq P (a + -b))) (R.ofQ (fkq P a) + -R.ofQ (fkq P b)) :=
  R.eqv_trans (fk_addR P _ _) (R.add_respects (R.eqv_refl _) (fk_negR P b))

theorem fk_sqL {P : Nat} {x0 x1 p : Int} {u : R} (h0 : R.Le (R.ofQ (fkq P x0)) u) (h1 : R.Le u (R.ofQ (fkq P x1))) :
    R.Le (R.ofQ (fkq (P + P) (fkSqL x0 x1 p))) ((u + -R.ofQ (fkq P p)) * (u + -R.ofQ (fkq P p))) := by
  unfold fkSqL
  cases ha : fkNn (x0 + -p)
  · cases hb : fkNn (p + -x1)
    · exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (fkq (P + P) 0)) (e2 := .const 0) fun v => by fkr)) (R.mul_self_nonneg _)
    · have d0 : R.Le (R.ofQ (fkq P (p + -x1))) (R.ofQ (fkq P p) + -u) :=
        R.le_trans (R.le_of_eqv (fk_subR P p x1)) (R.add_le_add (R.le_refl _) (R.neg_le_neg h1))
      have z0 : R.Le (R.ofQ 0) (R.ofQ (fkq P (p + -x1))) := R.ofQ_le (fkq_nn (fkNn_t hb))
      have e : (x1 + -p) * (x1 + -p) = (p + -x1) * (p + -x1) := by
        rw [show x1 + -p = -(p + -x1) by omega, Int.neg_mul_neg]
      show R.Le (R.ofQ (fkq (P + P) ((x1 + -p) * (x1 + -p)))) _
      rw [e]
      refine R.le_trans (R.le_of_eqv (fk_mulR P P _ _)) (R.le_trans (rmul_le2 d0 d0 (R.le_trans z0 d0) z0) (R.le_of_eqv ?_))
      exact RE.eqv [u, R.ofQ (fkq P p)] (e1 := .mul (.add (.var 1) (.neg (.var 0))) (.add (.var 1) (.neg (.var 0))))
        (e2 := .mul (.add (.var 0) (.neg (.var 1))) (.add (.var 0) (.neg (.var 1)))) fun v => by qrc
  · have d0 : R.Le (R.ofQ (fkq P (x0 + -p))) (u + -R.ofQ (fkq P p)) :=
      R.le_trans (R.le_of_eqv (fk_subR P x0 p)) (R.add_le_add h0 (R.le_refl _))
    have z0 : R.Le (R.ofQ 0) (R.ofQ (fkq P (x0 + -p))) := R.ofQ_le (fkq_nn (fkNn_t ha))
    exact R.le_trans (R.le_of_eqv (fk_mulR P P _ _)) (rmul_le2 d0 d0 (R.le_trans z0 d0) z0)

theorem fk_mx (x0 x1 p : Int) : x1 + -p ≤ fkMx x0 x1 p ∧ p + -x0 ≤ fkMx x0 x1 p := by
  unfold fkMx
  cases h : fkNn ((x1 + -p) + (x0 + -p))
  · have := fkNn_f h; exact ⟨by simp only [cond]; omega, by simp only [cond]; omega⟩
  · have := fkNn_t h; exact ⟨by simp only [cond]; omega, by simp only [cond]; omega⟩

theorem fk_sqH {P : Nat} {x0 x1 p : Int} {u : R} (h0 : R.Le (R.ofQ (fkq P x0)) u) (h1 : R.Le u (R.ofQ (fkq P x1))) :
    R.Le ((u + -R.ofQ (fkq P p)) * (u + -R.ofQ (fkq P p))) (R.ofQ (fkq (P + P) (fkMx x0 x1 p * fkMx x0 x1 p))) := by
  have m := fk_mx x0 x1 p
  have up : R.Le (u + -R.ofQ (fkq P p)) (R.ofQ (fkq P (fkMx x0 x1 p))) :=
    R.le_trans (R.add_le_add h1 (R.le_refl _)) (R.le_trans (R.le_of_eqv (R.eqv_symm (fk_subR P x1 p))) (R.ofQ_le (fkq_le m.1)))
  have dn : R.Le (-(u + -R.ofQ (fkq P p))) (R.ofQ (fkq P (fkMx x0 x1 p))) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [u, R.ofQ (fkq P p)] (e1 := .neg (.add (.var 0) (.neg (.var 1))))
      (e2 := .add (.var 1) (.neg (.var 0))) fun v => by qrc)) (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg h0)) ?_)
    exact R.le_trans (R.le_of_eqv (R.eqv_symm (fk_subR P p x0))) (R.ofQ_le (fkq_le m.2))
  have ha := R.abs_le_of_both up dn
  have hM : R.Le (R.ofQ 0) (R.ofQ (fkq P (fkMx x0 x1 p))) := R.le_trans (R.abs_nonneg _) ha
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.eqv_symm (R.abs_of_nonneg (R.mul_self_nonneg _))) (R.abs_mul_eqv _ _)))
    (R.le_trans (rmul_le2 ha ha hM (R.abs_nonneg _)) (R.le_of_eqv (R.eqv_symm (fk_mulR P P _ _))))

/-- **Reciprocal enclosure** of `w = 1/(s + p₂)` for `s ∈ [s_L, s_H]`. -/
theorem fk_wenc {P : Nat} {w s2 : R} {p2 sLo sHi : Int} (hp2 : 0 < p2)
    (hw : R.Eqv (w * (s2 + R.ofQ (fkq (P + P) p2))) (R.ofQ 1)) (hw0 : R.Le (R.ofQ 0) w) (hsL : 0 ≤ sLo) (hsH : 0 ≤ sHi)
    (h1 : R.Le (R.ofQ (fkq (P + P) sLo)) s2) (h2 : R.Le s2 (R.ofQ (fkq (P + P) sHi))) :
    R.Le (R.ofQ (fkq P (fkRc P (sHi + p2)))) w ∧ R.Le w (R.ofQ (fkq P (fkRc P (sLo + p2) + 1))) := by
  have rL := fk_rc P (D := sHi + p2) (by omega)
  have rH := fk_rc P (D := sLo + p2) (by omega)
  exact px_wb hw hw0 h1 h2 (Q.le_of_le_of_eqv rH.2.1 (Q.mul_respects (Q.eqv_refl _) (fkq_add _ _ _)))
    (Q.le_of_eqv_of_le (Q.mul_respects (Q.eqv_refl _) (fkq_add _ _ _)) rL.1) (fkq_nn rL.2.2) (fkq_nn (by have := rH.2.2; omega))

/-- `w(u) − w(x₀) = (u − x₀)·(−w(x₀)w(u)(u + c))` with `c = x₀ − 2p`. -/
theorem fk_wid {u x0 p p2 c w0 wu : R} (hc : R.Eqv c (x0 + -(p + p)))
    (h0 : R.Eqv (w0 * ((x0 + -p) * (x0 + -p) + p2)) (R.ofQ 1)) (hu : R.Eqv (wu * ((u + -p) * (u + -p) + p2)) (R.ofQ 1)) :
    R.Eqv (wu + -w0) ((u + -x0) * (-((w0 * wu) * (u + c)))) := by
  refine R.eqv_trans ?_ (R.mul_respects (R.eqv_refl _) (R.neg_respects (R.mul_respects (R.eqv_refl _)
    (R.add_respects (R.eqv_refl _) (R.eqv_symm hc)))))
  have z0 : R.Eqv (w0 * ((x0 + -p) * (x0 + -p) + p2) + -R.ofQ 1) (R.ofQ 0) := R.eqv_trans (R.add_respects h0 (R.eqv_refl _))
    (RE.eqv [] (e1 := .add (.const 1) (.neg (.const 1))) (e2 := .const 0) fun v => by simp only [RE.ev]; decide)
  have zu : R.Eqv (wu * ((u + -p) * (u + -p) + p2) + -R.ofQ 1) (R.ofQ 0) := R.eqv_trans (R.add_respects hu (R.eqv_refl _))
    (RE.eqv [] (e1 := .add (.const 1) (.neg (.const 1))) (e2 := .const 0) fun v => by simp only [RE.ev]; decide)
  have ex : R.Eqv (w0 * (wu * ((u + -p) * (u + -p) + p2) + -R.ofQ 1) + -(wu * (w0 * ((x0 + -p) * (x0 + -p) + p2) + -R.ofQ 1)))
      (R.ofQ 0) := by
    refine R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) zu) (R.neg_respects (R.mul_respects (R.eqv_refl _) z0))) ?_
    exact RE.eqv [w0, wu] (e1 := .add (.mul (.var 0) (.const 0)) (.neg (.mul (.var 1) (.const 0)))) (e2 := .const 0) fun v => by qrc
  refine R.eqv_trans ?_ (R.eqv_trans (R.add_respects (R.eqv_refl ((u + -x0) * (-((w0 * wu) * (u + (x0 + -(p + p))))))) ex) ?_)
  · exact RE.eqv [u, x0, p, p2, w0, wu]
      (e1 := .add (.var 5) (.neg (.var 4)))
      (e2 := .add (.mul (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.mul (.var 4) (.var 5)) (.add (.var 0) (.add (.var 1) (.neg (.add (.var 2) (.var 2))))))))
        (.add (.mul (.var 4) (.add (.mul (.var 5) (.add (.mul (.add (.var 0) (.neg (.var 2))) (.add (.var 0) (.neg (.var 2)))) (.var 3)))
            (.neg (.const 1))))
          (.neg (.mul (.var 5) (.add (.mul (.var 4) (.add (.mul (.add (.var 1) (.neg (.var 2))) (.add (.var 1) (.neg (.var 2)))) (.var 3)))
            (.neg (.const 1))))))) fun v => by qrc
  · exact RE.eqv [(u + -x0) * (-((w0 * wu) * (u + (x0 + -(p + p)))))] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) fun v => by qrc

/-- Lower end of `w(x₀)·w(u)`. -/
def fkWqL (P : Nat) (x0 x1 p p2 : Int) : Int :=
  fkDn P (fkRc P ((x0 + -p) * (x0 + -p) + p2) * fkRc P (fkMx x0 x1 p * fkMx x0 x1 p + p2))
/-- Upper end of `w(x₀)·w(u)`. -/
def fkWqH (P : Nat) (x0 x1 p p2 : Int) : Int :=
  fkUp P ((fkRc P ((x0 + -p) * (x0 + -p) + p2) + 1) * (fkRc P (fkSqL x0 x1 p + p2) + 1))

/-- **The slope form of `w`** on `[x₀, x₁]`: value `⌊2^{3P}/D₀⌋ + [0, 1]`, slope `−w(x₀)w(u)(u + x₀ − 2p)`. -/
def fkW (P : Nat) (x0 x1 p p2 : Int) : FkQ :=
  ⟨fkRc P ((x0 + -p) * (x0 + -p) + p2), fkRc P ((x0 + -p) * (x0 + -p) + p2) + 1,
   fkDn P (-(fkPH (fkWqL P x0 x1 p p2) (fkWqH P x0 x1 p p2) (x1 + (x0 + -(p + p))))),
   fkUp P (-(fkPL (fkWqL P x0 x1 p p2) (fkWqH P x0 x1 p p2) (x0 + (x0 + -(p + p)))))⟩

theorem fkRc_nn (P : Nat) (D : Int) : 0 ≤ fkRc P D := by
  show (0 : Int) ≤ ((2 ^ (P + (P + P)) / D.toNat : Nat) : Int)
  exact Int.natCast_nonneg _

theorem fkW_nn (P : Nat) (x0 x1 p p2 : Int) : 0 ≤ (fkW P x0 x1 p p2).vL := fkRc_nn P _

/-- **`Cx.fk_w`**: the slope form of any `w ≥ 0` with `w(u)·((u − p)² + p₂) = 1`. -/
theorem fk_w (P : Nat) {w : R → R} {p p2 : Int} (hp2 : 0 < p2)
    (hw : ∀ u : R, R.Eqv (w u * ((u + -R.ofQ (fkq P p)) * (u + -R.ofQ (fkq P p)) + R.ofQ (fkq (P + P) p2))) (R.ofQ 1))
    (hw0 : ∀ u, R.Le (R.ofQ 0) (w u)) {x0 x1 : Int} {u : R} (hu0 : R.Le (R.ofQ (fkq P x0)) u) (hu1 : R.Le u (R.ofQ (fkq P x1))) :
    PsAE (u + -R.ofQ (fkq P x0)) (w (R.ofQ (fkq P x0))) (w u) (fkP P (fkW P x0 x1 p p2)) := by
  have ht : R.Le (R.ofQ 0) (u + -R.ofQ (fkq P x0)) := py_dnn hu0
  have e0 := fk_subR P x0 p
  have s0 : R.Eqv (R.ofQ (fkq (P + P) ((x0 + -p) * (x0 + -p))))
      ((R.ofQ (fkq P x0) + -R.ofQ (fkq P p)) * (R.ofQ (fkq P x0) + -R.ofQ (fkq P p))) :=
    R.eqv_trans (fk_mulR P P _ _) (R.mul_respects e0 e0)
  have W0 := fk_wenc hp2 (hw _) (hw0 _) (fk_sqnn _) (fk_sqnn _) (R.le_of_eqv s0) (R.le_of_eqv (R.eqv_symm s0))
  have Wu := fk_wenc hp2 (hw u) (hw0 u) (fkSqL_nn x0 x1 p) (fk_sqnn _) (fk_sqL hu0 hu1) (fk_sqH hu0 hu1)
  have r0 : 0 ≤ fkRc P ((x0 + -p) * (x0 + -p) + p2) := (fk_rc P (D := (x0 + -p) * (x0 + -p) + p2) (by have := fk_sqnn (x0 + -p); omega)).2.2
  have rL : 0 ≤ fkRc P (fkMx x0 x1 p * fkMx x0 x1 p + p2) :=
    (fk_rc P (D := fkMx x0 x1 p * fkMx x0 x1 p + p2) (by have := fk_sqnn (fkMx x0 x1 p); omega)).2.2
  have hq0 : 0 ≤ fkWqL P x0 x1 p p2 := fkDn_nn P (Int.mul_nonneg r0 rL)
  have qL : R.Le (R.ofQ (fkq P (fkWqL P x0 x1 p p2))) (w (R.ofQ (fkq P x0)) * w u) :=
    R.le_trans (fk_dnR P P _) (R.le_trans (R.le_of_eqv (fk_mulR P P _ _)) (rmul_le2 W0.1 Wu.1 (hw0 _) (R.ofQ_le (fkq_nn rL))))
  have qH : R.Le (w (R.ofQ (fkq P x0)) * w u) (R.ofQ (fkq P (fkWqH P x0 x1 p p2))) :=
    R.le_trans (rmul_le2 W0.2 Wu.2 (R.le_trans (hw0 _) W0.2) (hw0 u)) (R.le_trans (R.le_of_eqv (R.eqv_symm (fk_mulR P P _ _))) (fk_upR P P _))
  have gL : R.Le (R.ofQ (fkq P (x0 + (x0 + -(p + p))))) (u + R.ofQ (fkq P (x0 + -(p + p)))) :=
    R.le_trans (R.le_of_eqv (fk_addR P _ _)) (R.add_le_add hu0 (R.le_refl _))
  have gH : R.Le (u + R.ofQ (fkq P (x0 + -(p + p)))) (R.ofQ (fkq P (x1 + (x0 + -(p + p))))) :=
    R.le_trans (R.add_le_add hu1 (R.le_refl _)) (R.le_of_eqv (R.eqv_symm (fk_addR P _ _)))
  have P1 := fk_ph hq0 qL qH gH
  have P2 := fk_pl hq0 qL qH gL
  have hc : R.Eqv (R.ofQ (fkq P (x0 + -(p + p)))) (R.ofQ (fkq P x0) + -(R.ofQ (fkq P p) + R.ofQ (fkq P p))) :=
    RE.eqv [] (e1 := .const (fkq P (x0 + -(p + p)))) (e2 := .add (.const (fkq P x0)) (.neg (.add (.const (fkq P p)) (.const (fkq P p)))))
      fun v => by fkr
  have id := fk_wid hc (hw _) (hw u)
  refine ⟨W0.1, W0.2, ?_, ?_⟩
  · refine R.le_trans (R.mul_le_mul_left' ht (R.le_trans (fk_dnR P P _) (R.le_trans (R.le_of_eqv (fk_negR _ _)) (R.neg_le_neg P1))))
      (R.le_of_eqv (R.eqv_symm id))
  · exact R.le_trans (R.le_of_eqv id) (R.mul_le_mul_left' ht (R.le_trans (R.neg_le_neg P2)
      (R.le_trans (R.le_of_eqv (R.eqv_symm (fk_negR _ _))) (fk_upR P P _))))

end Cx

end TDLean.Constructive
