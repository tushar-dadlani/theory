/-
  TDLean.Constructive.CxJgEVal -- **W1093: certified values of the kernel derivatives at rational points** (move 15, P4).

  For a rational `x ≥ 0` the kernel computes, from enclosures of `eˣ`, `π` and `e^{−y}` (the evaluators of `CxXiEval`
  and `CxLiBall`), real balls (centre, radius) for

  * `P̂_M^{(k)}(x) = Σ_{m≤M} e^{−X_m} p_k(X_m)` (`Cx.jeQh`), for every `M ≥ 3` at once: the terms `m ≤ 3` explicitly
    (`X_m = π(m+1)²eˣ`), the rest by the tail bound **`Cx.jk_tail`** (`|Σ_{4≤m≤M}| ≤ 2·W(p)·e^{−25}`, from
    `Xᵈe^{−X/2} ≤ 2ᵈ d!` and `λ_m ≥ 2(m+1)²` and `e^{−j} ≤ 2^{−j}`) — **`Cx.jk_QB`**;
  * quadratic forms `Σ c tˢ P̂^{(i)}P̂^{(j)}` (`Cx.jeGh`) — **`Cx.jk_GB`**;
  * and upper bounds of `|P̂^{(k)}(t)|`, `|jeGh(t)|` on a whole cell `t ∈ [x, x + h]` (**`Cx.jk_S`**, **`Cx.jk_GS`**).

  The Turán inequalities for the Taylor coefficients of `Ξ` are an unconditional family in the literature
  (Csordas–Norfolk–Varga 1986); they do not bear on RH, which is open. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxJgEDef
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Real balls -/

/-- **`|y − c| ≤ r`** for `u = (c, r)`. -/
def jkIn (y : R) (u : Q × Q) : Prop := R.Le (R.abs (y + -R.ofQ u.1)) (R.ofQ u.2)

abbrev jkAdd (u v : Q × Q) : Q × Q := (u.1 + v.1, u.2 + v.2)
abbrev jkMul (u v : Q × Q) : Q × Q := (u.1 * v.1, Q.abs u.1 * v.2 + Q.abs v.1 * u.2 + u.2 * v.2)
abbrev jkSc (q : Q) (u : Q × Q) : Q × Q := (q * u.1, Q.abs q * u.2)
abbrev jkI (L H : Q) : Q × Q := ((L + H) * invSucc 1, (H + -L) * invSucc 1)

theorem jk_resp {y y' : R} {u : Q × Q} (e : R.Eqv y y') (h : jkIn y u) : jkIn y' u :=
  R.le_of_eqv_of_le (R.abs_respects (R.add_respects (R.eqv_symm e) (R.eqv_refl _))) h

theorem jk_add_alg (x y a b : R) : R.Eqv (x + y + -(a + b)) ((x + -a) + (y + -b)) :=
  RE.eqv [x, y, a, b] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.add (.var 2) (.var 3))))
    (e2 := .add (.add (.var 0) (.neg (.var 2))) (.add (.var 1) (.neg (.var 3)))) fun v => by joqr

theorem jk_ofQ_add (p q : Q) : R.Eqv (R.ofQ (p + q)) (R.ofQ p + R.ofQ q) :=
  RE.eqv [] (e1 := .const (p + q)) (e2 := .add (.const p) (.const q)) fun _ => Q.eqv_refl _

theorem jk_ofQ_mul (p q : Q) : R.Eqv (R.ofQ (p * q)) (R.ofQ p * R.ofQ q) :=
  RE.eqv [] (e1 := .const (p * q)) (e2 := .mul (.const p) (.const q)) fun _ => Q.eqv_refl _

theorem jk_add {x y : R} {u v : Q × Q} (hx : jkIn x u) (hy : jkIn y v) : jkIn (x + y) (jkAdd u v) := by
  unfold jkIn at *
  show R.Le (R.abs (x + y + -R.ofQ (u.1 + v.1))) (R.ofQ (u.2 + v.2))
  have e1 : R.Eqv (x + y + -R.ofQ (u.1 + v.1)) ((x + -R.ofQ u.1) + (y + -R.ofQ v.1)) :=
    R.eqv_trans (R.add_respects (R.eqv_refl (x + y)) (R.neg_respects (jk_ofQ_add u.1 v.1)))
      (jk_add_alg x y (R.ofQ u.1) (R.ofQ v.1))
  have h2 : R.Le (R.abs ((x + -R.ofQ u.1) + (y + -R.ofQ v.1))) (R.ofQ u.2 + R.ofQ v.2) :=
    R.le_trans (R.abs_add_le _ _) (R.add_le_add hx hy)
  exact R.le_of_eqv_of_le (R.abs_respects e1) (R.le_of_le_of_eqv h2 (R.eqv_symm (jk_ofQ_add u.2 v.2)))

theorem jk_mul_alg (x y a b : R) :
    R.Eqv (x * y + -(a * b)) (a * (y + -b) + b * (x + -a) + (x + -a) * (y + -b)) :=
  RE.eqv [x, y, a, b] (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 2) (.var 3))))
    (e2 := .add (.add (.mul (.var 2) (.add (.var 1) (.neg (.var 3)))) (.mul (.var 3) (.add (.var 0) (.neg (.var 2)))))
      (.mul (.add (.var 0) (.neg (.var 2))) (.add (.var 1) (.neg (.var 3))))) fun v => by joqr

theorem jk_abs_mul_le {a b : R} {A B : Q} (ha : R.Le (R.abs a) (R.ofQ A)) (hb : R.Le (R.abs b) (R.ofQ B)) :
    R.Le (R.abs (a * b)) (R.ofQ (A * B)) := by
  refine R.le_of_eqv_of_le (R.abs_mul_eqv a b) ?_
  refine R.le_trans (R.mul_le_mul_nonneg ha (R.abs_nonneg b)) ?_
  refine R.le_trans (R.le_of_eqv (R.mul_comm _ _)) (R.le_trans (R.mul_le_mul_nonneg hb (R.le_trans (R.abs_nonneg a) ha)) ?_)
  exact R.le_of_eqv (R.eqv_trans (R.mul_comm _ _) (R.eqv_symm (jk_ofQ_mul _ _)))

theorem jk_mul {x y : R} {u v : Q × Q} (hx : jkIn x u) (hy : jkIn y v) : jkIn (x * y) (jkMul u v) := by
  unfold jkIn at *
  show R.Le (R.abs (x * y + -R.ofQ (u.1 * v.1))) (R.ofQ (Q.abs u.1 * v.2 + Q.abs v.1 * u.2 + u.2 * v.2))
  have e1 : R.Eqv (x * y + -R.ofQ (u.1 * v.1)) (R.ofQ u.1 * (y + -R.ofQ v.1) + R.ofQ v.1 * (x + -R.ofQ u.1) +
      (x + -R.ofQ u.1) * (y + -R.ofQ v.1)) :=
    R.eqv_trans (R.add_respects (R.eqv_refl (x * y)) (R.neg_respects (jk_ofQ_mul u.1 v.1)))
      (jk_mul_alg x y (R.ofQ u.1) (R.ofQ v.1))
  have h1 := jk_abs_mul_le (R.le_of_eqv (R.abs_ofQ_eqv u.1)) hy
  have h2 := jk_abs_mul_le (R.le_of_eqv (R.abs_ofQ_eqv v.1)) hx
  have h3 := jk_abs_mul_le hx hy
  have h4 : R.Le (R.abs (R.ofQ u.1 * (y + -R.ofQ v.1) + R.ofQ v.1 * (x + -R.ofQ u.1) +
      (x + -R.ofQ u.1) * (y + -R.ofQ v.1))) (R.ofQ (Q.abs u.1 * v.2) + R.ofQ (Q.abs v.1 * u.2) + R.ofQ (u.2 * v.2)) :=
    R.le_trans (R.abs_add_le _ _) (R.add_le_add (R.le_trans (R.abs_add_le _ _) (R.add_le_add h1 h2)) h3)
  have e2 : R.Eqv (R.ofQ (Q.abs u.1 * v.2) + R.ofQ (Q.abs v.1 * u.2) + R.ofQ (u.2 * v.2))
      (R.ofQ (Q.abs u.1 * v.2 + Q.abs v.1 * u.2 + u.2 * v.2)) :=
    R.eqv_symm (R.eqv_trans (jk_ofQ_add _ _) (R.add_respects (jk_ofQ_add _ _) (R.eqv_refl _)))
  exact R.le_of_eqv_of_le (R.abs_respects e1) (R.le_of_le_of_eqv h4 e2)

theorem jk_I {y : R} {L H : Q} (h1 : R.Le (R.ofQ L) y) (h2 : R.Le y (R.ofQ H)) : jkIn y (jkI L H) :=
  abs_mid_le h1 h2

theorem jk_q (q : Q) : jkIn (R.ofQ q) (q, 0) := by
  unfold jkIn
  have e : R.Eqv (R.ofQ q + -R.ofQ q) (R.ofQ 0) :=
    RE.eqv [] (e1 := .add (.const q) (.neg (.const q))) (e2 := .const 0) fun _ => by joqr
  exact R.le_of_eqv (R.eqv_trans (R.abs_respects e) (R.eqv_trans (R.abs_ofQ_eqv 0) (R.ofQ_eqv (show Q.Eqv (Q.abs 0) 0 by decide))))

theorem jk_sc (q : Q) {x : R} {u : Q × Q} (hx : jkIn x u) : jkIn (R.ofQ q * x) (jkSc q u) := by
  have h := jk_mul (jk_q q) hx
  unfold jkIn at *
  refine R.le_trans h (R.ofQ_le ?_)
  show Q.Le (Q.abs q * u.2 + Q.abs u.1 * 0 + 0 * u.2) (Q.abs q * u.2)
  refine Q.le_of_eqv ?_
  unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, Int.natCast_mul]; push_cast; iring

theorem jk_lo {y : R} {u : Q × Q} (h : jkIn y u) : R.Le (R.ofQ (u.1 + -u.2)) y := by
  have h1 := R.neg_le_of_abs_le h
  have e : R.Eqv (R.ofQ (-u.2) + R.ofQ u.1) (R.ofQ (u.1 + -u.2)) :=
    RE.eqv [] (e1 := .add (.const (-u.2)) (.const u.1)) (e2 := .const (u.1 + -u.2)) fun _ => by joqr
  refine R.le_of_eqv_of_le (R.eqv_symm e) (R.le_of_le_of_eqv (R.add_le_add h1 (R.le_refl (R.ofQ u.1))) ?_)
  exact RE.eqv [y] (e1 := .add (.add (.var 0) (.neg (.const u.1))) (.const u.1)) (e2 := .var 0) fun v => by joqr

theorem jk_hi {y : R} {u : Q × Q} (h : jkIn y u) : R.Le y (R.ofQ (u.1 + u.2)) := by
  have h1 := R.le_trans (R.le_abs_self' _) h
  refine R.le_of_eqv_of_le ?_ (R.le_of_le_of_eqv (R.add_le_add h1 (R.le_refl (R.ofQ u.1))) ?_)
  · exact RE.eqv [y] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.const u.1))) (.const u.1)) fun v => by joqr
  · exact RE.eqv [] (e1 := .add (.const u.2) (.const u.1)) (e2 := .const (u.1 + u.2)) fun _ => by joqr

theorem jk_of_abs {d : R} {T : Q} (h : R.Le (R.abs d) (R.ofQ T)) : jkIn d (0, T) := by
  unfold jkIn
  exact R.le_of_eqv_of_le (R.abs_respects (RE.eqv [d] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0)
    fun v => by joqr)) h

/-! ## Polynomial lists -/

/-- Horner ball of `p` at a ball `u`. -/
def jkPB : List Q → Q × Q → Q × Q
  | [], _ => (0, 0)
  | c :: p, u => jkAdd (c, 0) (jkMul u (jkPB p u))

theorem jk_PB : ∀ (p : List Q) {X : R} {u : Q × Q}, jkIn X u → jkIn (jePv p X) (jkPB p u)
  | [], _, _, _ => jk_q 0
  | c :: p, _, _, h => jk_add (jk_q c) (jk_mul h (jk_PB p h))

/-- Absolute coefficients. -/
def jkAb : List Q → List Q
  | [] => []
  | c :: p => Q.abs c :: jkAb p

/-- Rational Horner evaluation. -/
def jkPv : List Q → Q → Q
  | [], _ => 0
  | c :: p, x => c + x * jkPv p x

theorem jk_Pv_q : ∀ (p : List Q) (x : Q), R.Eqv (jePv p (R.ofQ x)) (R.ofQ (jkPv p x))
  | [], _ => R.eqv_refl _
  | c :: p, x => by
    show R.Eqv (R.ofQ c + R.ofQ x * jePv p (R.ofQ x)) (R.ofQ (c + x * jkPv p x))
    exact R.eqv_trans (R.add_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (jk_Pv_q p x)))
      (R.eqv_symm (R.eqv_trans (jk_ofQ_add _ _) (R.add_respects (R.eqv_refl _) (jk_ofQ_mul _ _))))

theorem jk_Ab_nonneg : ∀ (p : List Q) {X : R}, R.Le (R.ofQ 0) X → R.Le (R.ofQ 0) (jePv (jkAb p) X)
  | [], _, _ => R.le_refl _
  | c :: p, X, hX => by
    show R.Le (R.ofQ 0) (R.ofQ (Q.abs c) + X * jePv (jkAb p) X)
    refine R.le_of_eqv_of_le (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun _ => by joqr) ?_
    exact R.add_le_add (R.ofQ_le (abs_nonneg c)) (R.mul_nonneg hX (jk_Ab_nonneg p hX))

/-- **`|p(X)| ≤ |p|(X)`** for `X ≥ 0`. -/
theorem jk_Ab_le : ∀ (p : List Q) {X : R}, R.Le (R.ofQ 0) X → R.Le (R.abs (jePv p X)) (jePv (jkAb p) X)
  | [], _, _ => R.le_of_eqv (R.abs_of_nonneg (R.le_refl _))
  | c :: p, X, hX => by
    show R.Le (R.abs (R.ofQ c + X * jePv p X)) (R.ofQ (Q.abs c) + X * jePv (jkAb p) X)
    refine R.le_trans (R.abs_add_le _ _) (R.add_le_add (R.le_of_eqv (R.abs_ofQ_eqv c)) ?_)
    refine R.le_of_eqv_of_le (R.abs_mul_eqv _ _) ?_
    refine R.le_trans (R.mul_le_mul_nonneg (R.le_of_eqv (R.abs_of_nonneg hX)) (R.abs_nonneg _)) ?_
    refine R.le_trans (R.le_of_eqv (R.mul_comm _ _)) (R.le_trans (R.mul_le_mul_nonneg (jk_Ab_le p hX) hX)
      (R.le_of_eqv (R.mul_comm _ _)))

/-- **`|p|` is monotone on `X ≥ 0`.** -/
theorem jk_Ab_mono : ∀ (p : List Q) {X Y : R}, R.Le (R.ofQ 0) X → R.Le X Y →
    R.Le (jePv (jkAb p) X) (jePv (jkAb p) Y)
  | [], _, _, _, _ => R.le_refl _
  | c :: p, X, Y, hX, hXY => by
    show R.Le (R.ofQ (Q.abs c) + X * jePv (jkAb p) X) (R.ofQ (Q.abs c) + Y * jePv (jkAb p) Y)
    refine R.add_le_add (R.le_refl _) ?_
    have hY : R.Le (R.ofQ 0) Y := R.le_trans hX hXY
    refine R.le_trans (R.mul_le_mul_nonneg hXY (jk_Ab_nonneg p hX)) ?_
    refine R.le_trans (R.le_of_eqv (R.mul_comm _ _)) (R.le_trans (R.mul_le_mul_nonneg (jk_Ab_mono p hX hXY) hY)
      (R.le_of_eqv (R.mul_comm _ _)))

/-! ## The four explicit terms at a rational point -/

/-- **The side conditions at `x`.** -/
def jkOK (x : Q) : Bool :=
  decide (Q.Le 0 x) && expOK x 40 && decide (Q.Le 0 (zeL x)) &&
    liNegLoOK (zyU 0 x) && liNegHiOK (zyL 0 x) && liNegLoOK (zyU 1 x) && liNegHiOK (zyL 1 x) &&
    liNegLoOK (zyU 2 x) && liNegHiOK (zyL 2 x) && liNegLoOK (zyU 3 x) && liNegHiOK (zyL 3 x)

theorem jk_OK_parts {x : Q} (h : jkOK x = true) :
    Q.Le 0 x ∧ expOK x 40 = true ∧ Q.Le 0 (zeL x) ∧ ∀ c, c ≤ 3 → liNegLoOK (zyU c x) = true ∧ liNegHiOK (zyL c x) = true := by
  unfold jkOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, a0⟩, b0⟩, a1⟩, b1⟩, a2⟩, b2⟩, a3⟩, b3⟩ := h
  refine ⟨h1, h2, h3, fun c hc => ?_⟩
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 by omega) with rfl | rfl | rfl | rfl
  · exact ⟨a0, b0⟩
  · exact ⟨a1, b1⟩
  · exact ⟨a2, b2⟩
  · exact ⟨a3, b3⟩

/-- `X_c(x) = π(c+1)² eˣ ∈ [zyL, zyU]`. -/
theorem jk_X {x : Q} (h : jkOK x = true) (c : Nat) :
    R.Le (R.ofQ (zyL c x)) (jmA c * R.exp (R.ofQ x)) ∧ R.Le (jmA c * R.exp (R.ofQ x)) (R.ofQ (zyU c x)) := by
  obtain ⟨_, h3, h8, _⟩ := jk_OK_parts h
  obtain ⟨c1, c2⟩ := C_bounds c
  obtain ⟨e1, e2⟩ := expEnc_spec h3
  have hCL0 : Q.Le 0 (zCL c) := Q.mul_nonneg (ofInt_nonneg _) piL_nonneg
  exact ⟨R.le_trans (R.ofQ_le (rdn_le PRC _)) (prod_lo c1 e1 hCL0 h8),
    R.le_trans (prod_hi c2 e2 (R.le_trans (R.ofQ_le hCL0) c1) (R.exp_nonneg _)) (R.ofQ_le (rup_ge PRC _))⟩

/-- `e^{−X_c(x)} ∈ [liNegLo, liNegHi]`. -/
theorem jk_E {x : Q} (h : jkOK x = true) {c : Nat} (hc : c ≤ 3) :
    R.Le (R.ofQ (liNegLo (zyU c x))) (R.exp (-(jmA c * R.exp (R.ofQ x)))) ∧
      R.Le (R.exp (-(jmA c * R.exp (R.ofQ x)))) (R.ofQ (liNegHi (zyL c x))) := by
  obtain ⟨_, _, _, hn⟩ := jk_OK_parts h
  obtain ⟨hl, hh⟩ := hn c hc
  obtain ⟨y1, y2⟩ := jk_X h c
  exact ⟨R.le_trans (liNegLo_spec hl).1 (R.exp_mono (R.neg_le_neg y2)),
    R.le_trans (R.exp_mono (R.neg_le_neg y1)) (liNegHi_spec hh)⟩

/-- Ball of one term `e^{−X_c} p(X_c)`. -/
abbrev jkTB (p : List Q) (c : Nat) (x : Q) : Q × Q :=
  jkMul (jkI (liNegLo (zyU c x)) (liNegHi (zyL c x))) (jkPB p (jkI (zyL c x) (zyU c x)))

theorem jk_TB (p : List Q) {x : Q} (h : jkOK x = true) {c : Nat} (hc : c ≤ 3) :
    jkIn (jeH p c (R.ofQ x)) (jkTB p c x) :=
  jk_mul (jk_I (jk_E h hc).1 (jk_E h hc).2) (jk_PB p (jk_I (jk_X h c).1 (jk_X h c).2))

/-- Ball of the four explicit terms. -/
abbrev jkB3 (p : List Q) (x : Q) : Q × Q :=
  jkAdd (jkAdd (jkAdd (jkTB p 0 x) (jkTB p 1 x)) (jkTB p 2 x)) (jkTB p 3 x)

theorem jk_B3 (k : Nat) {x : Q} (h : jkOK x = true) : jkIn (jeQh k (R.ofQ x) 3) (jkB3 (jePk k) x) :=
  jk_add (jk_add (jk_add (jk_TB _ h (c := 0) (by decide)) (jk_TB _ h (c := 1) (by decide))) (jk_TB _ h (c := 2) (by decide)))
    (jk_TB _ h (c := 3) (by decide))

/-! ## The tail `m ≥ 4` -/

theorem jk_lmul {a b c : R} (h : R.Le a b) (hc : R.Le (R.ofQ 0) c) : R.Le (c * a) (c * b) :=
  R.le_trans (R.le_of_eqv (R.mul_comm _ _)) (R.le_trans (R.mul_le_mul_nonneg h hc) (R.le_of_eqv (R.mul_comm _ _)))

/-- `Σ |cᵢ| 2^{d+i} (d+i)!`. -/
def jkW : List Q → Nat → Q
  | [], _ => 0
  | c :: p, d => Q.abs c * mq (2 ^ d * fact d) + jkW p (d + 1)

/-- `Σ |cᵢ| X^{d+i}`. -/
def jkPA : List Q → Nat → R → R
  | [], _, _ => R.ofQ 0
  | c :: p, d, X => R.ofQ (Q.abs c) * R.pw X d + jkPA p (d + 1) X

theorem jk_pa_alg (P a X q : R) : R.Eqv (P * (a + X * q)) (a * P + (P * X) * q) :=
  RE.eqv [P, a, X, q] (e1 := .mul (.var 0) (.add (.var 1) (.mul (.var 2) (.var 3))))
    (e2 := .add (.mul (.var 1) (.var 0)) (.mul (.mul (.var 0) (.var 2)) (.var 3))) fun v => by joqr

theorem jk_PA_eq : ∀ (p : List Q) (d : Nat) (X : R), R.Eqv (R.pw X d * jePv (jkAb p) X) (jkPA p d X)
  | [], d, X => RE.eqv [R.pw X d] (e1 := .mul (.var 0) (.const 0)) (e2 := .const 0) fun v => by joqr
  | c :: p, d, X => R.eqv_trans (jk_pa_alg _ _ _ _) (R.add_respects (R.eqv_refl _) (jk_PA_eq p (d + 1) X))

theorem jk_pw2 (y : R) : ∀ d, R.Eqv (R.pw (R.ofQ 2 * y) d) (R.ofQ (mq (2 ^ d)) * R.pw y d)
  | 0 => RE.eqv [] (e1 := .const 1) (e2 := .mul (.const (mq (2 ^ 0))) (.const 1)) fun _ => by joqr
  | d + 1 => by
    show R.Eqv (R.pw (R.ofQ 2 * y) d * (R.ofQ 2 * y)) (R.ofQ (mq (2 ^ (d + 1))) * (R.pw y d * y))
    refine R.eqv_trans (R.mul_respects (jk_pw2 y d) (R.eqv_refl _)) ?_
    exact RE.eqv [R.pw y d, y] (e1 := .mul (.mul (.const (mq (2 ^ d))) (.var 0)) (.mul (.const 2) (.var 1)))
      (e2 := .mul (.const (mq (2 ^ (d + 1)))) (.mul (.var 0) (.var 1))) fun v => by
        simp only [RE.ev, Nat.pow_succ]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, Int.natCast_mul,
          show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; push_cast; iring

/-- **`Xᵈ ≤ 2ᵈ d! e^{X/2}`** for `X ≥ 0`. -/
theorem jk_pwX {X : R} (hX : R.Le (R.ofQ 0) X) (d : Nat) :
    R.Le (R.pw X d) (R.ofQ (mq (2 ^ d * fact d)) * R.exp (R.ofQ (invSucc 1) * X)) := by
  have eX : R.Eqv X (R.ofQ 2 * (R.ofQ (invSucc 1) * X)) :=
    RE.eqv [X] (e1 := .var 0) (e2 := .mul (.const 2) (.mul (.const (invSucc 1)) (.var 0))) fun v => by joqr
  have hy : R.Le (R.ofQ 0) (R.ofQ (invSucc 1) * X) := R.mul_nonneg (R.ofQ_le (invSucc_nonneg 1)) hX
  refine R.le_of_eqv_of_le (R.eqv_trans (jm_pw_resp d eX) (jk_pw2 _ d)) ?_
  refine R.le_trans (rmul_le2 (R.le_refl _) (pw_le_fact_exp hy d) (R.ofQ_le (ofInt_nonneg _))
    (R.pw_nonneg hy d)) (R.le_of_eqv ?_)
  exact RE.eqv [R.exp (R.ofQ (invSucc 1) * X)] (e1 := .mul (.const (mq (2 ^ d))) (.mul (.const (mq (fact d))) (.var 0)))
    (e2 := .mul (.const (mq (2 ^ d * fact d))) (.var 0)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, Int.natCast_mul]; push_cast; iring

theorem jk_PA_le : ∀ (p : List Q) (d : Nat) {X : R}, R.Le (R.ofQ 0) X →
    R.Le (jkPA p d X) (R.ofQ (jkW p d) * R.exp (R.ofQ (invSucc 1) * X))
  | [], _, X, _ => R.le_of_eqv (RE.eqv [R.exp (R.ofQ (invSucc 1) * X)] (e1 := .const 0)
      (e2 := .mul (.const 0) (.var 0)) fun v => by joqr)
  | c :: p, d, X, hX => by
    show R.Le (R.ofQ (Q.abs c) * R.pw X d + jkPA p (d + 1) X)
      (R.ofQ (Q.abs c * mq (2 ^ d * fact d) + jkW p (d + 1)) * R.exp (R.ofQ (invSucc 1) * X))
    refine R.le_trans (R.add_le_add (R.le_trans (R.le_of_eqv (R.mul_comm _ _)) (R.mul_le_mul_nonneg (jk_pwX hX d)
      (R.ofQ_le (abs_nonneg c)))) (jk_PA_le p (d + 1) hX)) (R.le_of_eqv ?_)
    exact RE.eqv [R.exp (R.ofQ (invSucc 1) * X)] (e1 := .add (.mul (.mul (.const (mq (2 ^ d * fact d))) (.var 0))
        (.const (Q.abs c))) (.mul (.const (jkW p (d + 1))) (.var 0)))
      (e2 := .mul (.const (Q.abs c * mq (2 ^ d * fact d) + jkW p (d + 1))) (.var 0)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul]; push_cast; iring

theorem jk_W_nonneg : ∀ (p : List Q) (d : Nat), Q.Le 0 (jkW p d)
  | [], _ => Q.le_refl _
  | c :: p, d => Q.add_nonneg (Q.mul_nonneg (abs_nonneg c) (ofInt_nonneg _)) (jk_W_nonneg p (d + 1))

theorem jk_eh_alg (X : R) : R.Eqv (R.exp (-X)) (R.exp (-(R.ofQ (invSucc 1) * X)) * R.exp (-(R.ofQ (invSucc 1) * X))) :=
  R.eqv_trans (R.exp_respects (RE.eqv [X] (e1 := .neg (.var 0))
    (e2 := .add (.neg (.mul (.const (invSucc 1)) (.var 0))) (.neg (.mul (.const (invSucc 1)) (.var 0)))) fun v => by joqr))
    (R.exp_add _ _)

theorem jk_eh_one (X : R) : R.Eqv (R.exp (-(R.ofQ (invSucc 1) * X)) * R.exp (R.ofQ (invSucc 1) * X)) (R.ofQ 1) :=
  R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects (RE.eqv [X]
    (e1 := .add (.neg (.mul (.const (invSucc 1)) (.var 0))) (.mul (.const (invSucc 1)) (.var 0))) (e2 := .const 0)
    fun v => by joqr)) R.exp_zero)

theorem jk_tb_alg (W E F : R) (hEF : R.Eqv (E * F) (R.ofQ 1)) : R.Eqv ((W * F) * (E * E)) (W * E) := by
  refine R.eqv_trans (RE.eqv [W, E, F] (e1 := .mul (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 1)))
    (e2 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 2))) fun v => by joqr) ?_
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) hEF) ?_
  exact RE.eqv [W, E] (e1 := .mul (.mul (.var 0) (.var 1)) (.const 1)) (e2 := .mul (.var 0) (.var 1)) fun v => by joqr

/-- **`|e^{−X} p(X)| ≤ W(p) e^{−X/2}`** for `X ≥ 0`. -/
theorem jk_term_bd (p : List Q) {X : R} (hX : R.Le (R.ofQ 0) X) :
    R.Le (R.abs (R.exp (-X) * jePv p X)) (R.ofQ (jkW p 0) * R.exp (-(R.ofQ (invSucc 1) * X))) := by
  have hA : R.Le (R.abs (jePv p X)) (R.ofQ (jkW p 0) * R.exp (R.ofQ (invSucc 1) * X)) := by
    refine R.le_trans (jk_Ab_le p hX) (R.le_trans (R.le_of_eqv ?_) (jk_PA_le p 0 hX))
    exact R.eqv_trans (RE.eqv [jePv (jkAb p) X] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0)) fun v => by joqr)
      (jk_PA_eq p 0 X)
  have hE0 : R.Le (R.ofQ 0) (R.exp (-(R.ofQ (invSucc 1) * X))) := R.exp_nonneg _
  have h1 : R.Eqv (R.abs (R.exp (-X) * jePv p X))
      ((R.exp (-(R.ofQ (invSucc 1) * X)) * R.exp (-(R.ofQ (invSucc 1) * X))) * R.abs (jePv p X)) :=
    R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.eqv_trans (R.abs_of_nonneg (R.exp_nonneg _)) (jk_eh_alg X))
      (R.eqv_refl _))
  have h2 : R.Le ((R.exp (-(R.ofQ (invSucc 1) * X)) * R.exp (-(R.ofQ (invSucc 1) * X))) * R.abs (jePv p X))
      ((R.ofQ (jkW p 0) * R.exp (R.ofQ (invSucc 1) * X)) *
        (R.exp (-(R.ofQ (invSucc 1) * X)) * R.exp (-(R.ofQ (invSucc 1) * X)))) :=
    R.le_trans (R.le_of_eqv (R.mul_comm _ _)) (R.mul_le_mul_nonneg hA (R.mul_nonneg hE0 hE0))
  exact R.le_of_eqv_of_le h1 (R.le_of_le_of_eqv h2 (jk_tb_alg _ _ _ (jk_eh_one X)))

/-- `e^{−1} ≤ 1/2`. -/
theorem jk_em1 : R.Le (R.exp (-R.ofQ 1)) (R.ofQ (invSucc 1)) :=
  R.le_trans (negHi_spec (y := 1) (by decide +kernel)) (R.ofQ_le (by decide +kernel))

/-- **`e^{−j} ≤ 2^{−j}`.** -/
theorem jk_emj : ∀ j : Nat, R.Le (R.exp (-R.ofQ (mq j))) (R.pw (R.ofQ (invSucc 1)) j)
  | 0 => R.le_of_eqv (R.eqv_trans (R.exp_respects (RE.eqv [] (e1 := .neg (.const (mq 0))) (e2 := .const 0)
      fun _ => by joqr)) R.exp_zero)
  | j + 1 => by
    show R.Le (R.exp (-R.ofQ (mq (j + 1)))) (R.pw (R.ofQ (invSucc 1)) j * R.ofQ (invSucc 1))
    have e : R.Eqv (R.exp (-R.ofQ (mq (j + 1)))) (R.exp (-R.ofQ (mq j)) * R.exp (-R.ofQ 1)) :=
      R.eqv_trans (R.exp_respects (RE.eqv [] (e1 := .neg (.const (mq (j + 1))))
        (e2 := .add (.neg (.const (mq j))) (.neg (.const 1))) fun _ => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mq, ofInt,
            show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring)) (R.exp_add _ _)
    exact R.le_of_eqv_of_le e (rmul_le2 (jk_emj j) jk_em1 (R.pw_nonneg (R.ofQ_le (invSucc_nonneg 1)) j) (R.exp_nonneg _))

/-- `e^{−25}` bound. -/
abbrev jkE25 : Q := negHi (mq 25)

set_option maxHeartbeats 1000000 in
theorem jk_e25 : R.Le (R.exp (-R.ofQ (mq 25))) (R.ofQ jkE25) := negHi_spec (by decide +kernel)

theorem jk_sq_ge (j : Nat) : 25 + j ≤ (j + 3 + 2) * (j + 3 + 2) := by
  have : (j + 3 + 2) * (j + 3 + 2) = 25 + (10 * j + j * j) := by iring
  rw [this]; exact Nat.add_le_add_left (Nat.le_trans (Nat.le_mul_of_pos_left j (by decide)) (Nat.le_add_right _ _)) 25

/-- **One tail term**: `|e^{−X} p(X)| ≤ W(p) e^{−25} 2^{−j}` at `m = 4 + j`, `t ≥ 0`. -/
theorem jk_tail_term (p : List Q) (j : Nat) {t : R} (ht : R.Le (R.ofQ 0) t) :
    R.Le (R.abs (jeH p (3 + j + 1) t)) (R.ofQ (jkW p 0) * (R.exp (-R.ofQ (mq 25)) * R.pw (R.ofQ (invSucc 1)) j)) := by
  have hl := lamN_ge (3 + j + 1)
  have he : R.Le (R.ofQ 1) (R.exp t) := R.le_trans (R.le_of_eqv (R.eqv_symm R.exp_zero)) (R.exp_mono ht)
  have hX : R.Le (lamN (3 + j + 1)) (jmA (3 + j + 1) * R.exp t) :=
    R.le_trans (R.le_of_eqv (RE.eqv [lamN (3 + j + 1)] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) fun v => by joqr))
      (R.le_trans (R.le_of_eqv (R.mul_comm _ _)) (R.le_trans (R.mul_le_mul_nonneg he (lamN_nonneg _))
        (R.le_of_eqv (R.mul_comm _ _))))
  have hX0 : R.Le (R.ofQ 0) (jmA (3 + j + 1) * R.exp t) := R.le_trans (lamN_nonneg _) hX
  refine R.le_trans (jk_term_bd p hX0) (jk_lmul ?_ (R.ofQ_le (jk_W_nonneg p 0)))
  -- e^{−X/2} ≤ e^{−(j+5)²} ≤ e^{−25} e^{−j}
  have h1 : R.Le (R.ofQ (mq ((j + 3 + 2) * (j + 3 + 2)))) (R.ofQ (invSucc 1) * (jmA (3 + j + 1) * R.exp t)) := by
    refine R.le_trans ?_ (jk_lmul (R.le_trans hl hX) (R.ofQ_le (invSucc_nonneg 1)))
    refine R.le_of_eqv (RE.eqv [] (e1 := .const (mq ((j + 3 + 2) * (j + 3 + 2))))
      (e2 := .mul (.const (invSucc 1)) (.const (mq (2 * ((3 + j + 1 + 1) * (3 + j + 1 + 1)))))) fun _ => ?_)
    simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul]; push_cast; iring
  have h2 : R.Le (R.ofQ (mq 25) + R.ofQ (mq j)) (R.ofQ (mq ((j + 3 + 2) * (j + 3 + 2)))) :=
    R.le_trans (R.le_of_eqv (R.eqv_symm (jk_ofQ_add _ _))) (R.ofQ_le (Q.le_trans (Q.le_of_eqv (by
      unfold Q.Eqv; simp only [add_num, add_den, mq, ofInt]; push_cast; iring)) (mq_le_mq_q (jk_sq_ge j))))
  have h3 : R.Le (R.exp (-(R.ofQ (invSucc 1) * (jmA (3 + j + 1) * R.exp t)))) (R.exp (-(R.ofQ (mq 25) + R.ofQ (mq j)))) :=
    R.exp_mono (R.neg_le_neg (R.le_trans h2 h1))
  refine R.le_trans h3 (R.le_of_eqv_of_le ?_ (rmul_le2 (R.le_refl _) (jk_emj j) (R.exp_nonneg _) (R.exp_nonneg _)))
  exact R.eqv_trans (R.exp_respects (RE.eqv [R.ofQ (mq 25), R.ofQ (mq j)] (e1 := .neg (.add (.var 0) (.var 1)))
    (e2 := .add (.neg (.var 0)) (.neg (.var 1))) fun v => by joqr)) (R.exp_add _ _)

/-- `2 − 2·2^{−j}` bookkeeping. -/
theorem jk_geo_alg (W E S : R) :
    R.Eqv (W * E * (R.ofQ 2 + -(R.ofQ 2 * S)) + W * (E * S)) (W * E * (R.ofQ 2 + -(R.ofQ 2 * (S * R.ofQ (invSucc 1))))) :=
  RE.eqv [W, E, S] (e1 := .add (.mul (.mul (.var 0) (.var 1)) (.add (.const 2) (.neg (.mul (.const 2) (.var 2)))))
      (.mul (.var 0) (.mul (.var 1) (.var 2))))
    (e2 := .mul (.mul (.var 0) (.var 1)) (.add (.const 2) (.neg (.mul (.const 2) (.mul (.var 2) (.const (invSucc 1)))))))
    fun v => by joqr

set_option maxHeartbeats 1000000 in
theorem jk_tail_aux (k : Nat) {t : R} (ht : R.Le (R.ofQ 0) t) : ∀ j,
    R.Le (R.abs (jeQh k t (3 + j) + -jeQh k t 3))
      (R.ofQ (jkW (jePk k) 0) * R.exp (-R.ofQ (mq 25)) * (R.ofQ 2 + -(R.ofQ 2 * R.pw (R.ofQ (invSucc 1)) j)))
  | 0 => by
    refine R.le_of_eqv_of_le (R.abs_respects (RE.eqv [jeQh k t 3] (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0)
      fun v => by joqr)) (R.le_of_eqv_of_le (R.eqv_trans (R.abs_ofQ_eqv 0) (R.ofQ_eqv (show Q.Eqv (Q.abs 0) 0 by decide)))
      (R.le_of_eqv_of_le (RE.eqv [R.ofQ (jkW (jePk k) 0) * R.exp (-R.ofQ (mq 25))] (e1 := .const 0)
        (e2 := .mul (.var 0) (.add (.const 2) (.neg (.mul (.const 2) (.const 1))))) fun v => by joqr) (R.le_refl _)))
  | j + 1 => by
    show R.Le (R.abs (jeQh k t (3 + j) + jeH (jePk k) (3 + j + 1) t + -jeQh k t 3)) _
    have ih := jk_tail_aux k ht j
    have hT := jk_tail_term (jePk k) j ht
    have e : R.Eqv (jeQh k t (3 + j) + jeH (jePk k) (3 + j + 1) t + -jeQh k t 3)
        ((jeQh k t (3 + j) + -jeQh k t 3) + jeH (jePk k) (3 + j + 1) t) :=
      RE.eqv [jeQh k t (3 + j), jeH (jePk k) (3 + j + 1) t, jeQh k t 3]
        (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 2))) (e2 := .add (.add (.var 0) (.neg (.var 2))) (.var 1))
        fun v => by joqr
    refine R.le_of_eqv_of_le (R.abs_respects e) (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add ih hT)
      (R.le_of_eqv (jk_geo_alg _ _ _))))

theorem jk_two_alg (a b : Q) : R.Eqv (R.ofQ a * R.ofQ b * R.ofQ 2) (R.ofQ (mq 2 * (a * b))) :=
  RE.eqv [] (e1 := .mul (.mul (.const a) (.const b)) (.const 2)) (e2 := .const (mq 2 * (a * b))) fun _ => by joqr

/-- `jkT p = 2·W(p)·e^{−25}` (rational). -/
abbrev jkT (p : List Q) : Q := mq 2 * (jkW p 0 * jkE25)

theorem jk_half_pw_nonneg (j : Nat) : R.Le (R.ofQ 0) (R.pw (R.ofQ (invSucc 1)) j) := R.pw_nonneg (R.ofQ_le (invSucc_nonneg 1)) j

/-- **The tail bound** `|P̂_M^{(k)} − P̂_3^{(k)}| ≤ 2 W(p_k) e^{−25}` for `M ≥ 3`, `t ≥ 0`. -/
theorem jk_tail (k M : Nat) (hM : 3 ≤ M) {t : R} (ht : R.Le (R.ofQ 0) t) :
    R.Le (R.abs (jeQh k t M + -jeQh k t 3)) (R.ofQ (jkT (jePk k))) := by
  obtain ⟨j, rfl⟩ : ∃ j, M = 3 + j := ⟨M - 3, by omega⟩
  refine R.le_trans (jk_tail_aux k ht j) ?_
  have hW := R.ofQ_le (jk_W_nonneg (jePk k) 0)
  have h2 : R.Le (R.ofQ 2 + -(R.ofQ 2 * R.pw (R.ofQ (invSucc 1)) j)) (R.ofQ 2) := by
    refine R.le_of_le_of_eqv (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.mul_nonneg (R.ofQ_le (by decide))
      (jk_half_pw_nonneg j)))) ?_
    exact RE.eqv [] (e1 := .add (.const 2) (.neg (.const 0))) (e2 := .const 2) fun _ => by joqr
  have hWE : R.Le (R.ofQ 0) (R.ofQ (jkW (jePk k) 0) * R.exp (-R.ofQ (mq 25))) := R.mul_nonneg hW (R.exp_nonneg _)
  refine R.le_trans (jk_lmul h2 hWE) ?_
  have h3 : R.Le (R.ofQ (jkW (jePk k) 0) * R.exp (-R.ofQ (mq 25))) (R.ofQ (jkW (jePk k) 0) * R.ofQ jkE25) :=
    jk_lmul jk_e25 hW
  exact R.le_trans (R.mul_le_mul_nonneg h3 (R.ofQ_le (by decide))) (R.le_of_eqv (jk_two_alg _ _))

/-! ## Balls of `P̂_M^{(k)}(x)` and of quadratic forms -/

/-- **The ball of `P̂_M^{(k)}(x)`, valid for every `M ≥ 3`.** -/
abbrev jkQB (k : Nat) (x : Q) : Q × Q := jkAdd (jkB3 (jePk k) x) (0, jkT (jePk k))

theorem jk_split_alg (A B : R) : R.Eqv (B + (A + -B)) A :=
  RE.eqv [A, B] (e1 := .add (.var 1) (.add (.var 0) (.neg (.var 1)))) (e2 := .var 0) fun v => by joqr

theorem jk_QB (k M : Nat) (hM : 3 ≤ M) {x : Q} (h : jkOK x = true) : jkIn (jeQh k (R.ofQ x) M) (jkQB k x) :=
  jk_resp (jk_split_alg _ _) (jk_add (jk_B3 k h) (jk_of_abs (jk_tail k M hM (R.ofQ_le (jk_OK_parts h).1))))

/-- Rational powers `xˢ` (as `R.pw`). -/
def jkQp (x : Q) : Nat → Q
  | 0 => 1
  | s + 1 => jkQp x s * x

theorem jk_Qp (x : Q) : ∀ s, R.Eqv (R.pw (R.ofQ x) s) (R.ofQ (jkQp x s))
  | 0 => R.eqv_refl _
  | s + 1 => R.eqv_trans (R.mul_respects (jk_Qp x s) (R.eqv_refl _)) (R.eqv_symm (jk_ofQ_mul _ _))

/-- **The ball of `jeGh M x L`.** -/
def jkGB (x : Q) : JeQ → Q × Q
  | [] => (0, 0)
  | (c, s, i, j) :: L => jkAdd (jkSc c (jkSc (jkQp x s) (jkMul (jkQB i x) (jkQB j x)))) (jkGB x L)

theorem jk_GB (M : Nat) (hM : 3 ≤ M) {x : Q} (h : jkOK x = true) : ∀ L : JeQ, jkIn (jeGh M (R.ofQ x) L) (jkGB x L)
  | [] => jk_q 0
  | (c, s, i, j) :: L => by
    show jkIn (R.ofQ c * (R.pw (R.ofQ x) s * (jeQh i (R.ofQ x) M * jeQh j (R.ofQ x) M)) + jeGh M (R.ofQ x) L) _
    refine jk_add (jk_sc c ?_) (jk_GB M hM h L)
    exact jk_resp (R.mul_respects (R.eqv_symm (jk_Qp x s)) (R.eqv_refl _))
      (jk_sc _ (jk_mul (jk_QB i M hM h) (jk_QB j M hM h)))

/-! ## Bounds on a cell `[x, x + h]` -/

/-- **Upper bound of `|P̂_M^{(k)}|` on `[x, x + h]`.** -/
abbrev jkS (k : Nat) (x h : Q) : Q :=
  liNegHi (zyL 0 x) * jkPv (jkAb (jePk k)) (zyU 0 x * expHi h 20) +
    liNegHi (zyL 1 x) * jkPv (jkAb (jePk k)) (zyU 1 x * expHi h 20) +
    liNegHi (zyL 2 x) * jkPv (jkAb (jePk k)) (zyU 2 x * expHi h 20) +
    liNegHi (zyL 3 x) * jkPv (jkAb (jePk k)) (zyU 3 x * expHi h 20) + jkT (jePk k)

theorem jk_cell_X {x h : Q} (hx : jkOK x = true) (hh : expOK h 20 = true) (c : Nat) {t : R}
    (ht1 : R.Le (R.ofQ x) t) (ht2 : R.Le t (R.ofQ x + R.ofQ h)) :
    R.Le (jmA c * R.exp (R.ofQ x)) (jmA c * R.exp t) ∧ R.Le (jmA c * R.exp t) (R.ofQ (zyU c x * expHi h 20)) := by
  have hA := lamN_nonneg c
  refine ⟨jk_lmul (R.exp_mono ht1) hA, ?_⟩
  have e1 : R.Le (R.exp t) (R.exp (R.ofQ x) * R.exp (R.ofQ h)) :=
    R.le_trans (R.exp_mono ht2) (R.le_of_eqv (R.exp_add _ _))
  have e2 : R.Le (jmA c * R.exp t) ((jmA c * R.exp (R.ofQ x)) * R.exp (R.ofQ h)) :=
    R.le_trans (jk_lmul e1 hA) (R.le_of_eqv (R.eqv_symm (R.mul_assoc _ _ _)))
  refine R.le_trans e2 (R.le_trans (rmul_le2 (jk_X hx c).2 (expEnc_spec hh).2
    (R.le_trans (R.mul_nonneg hA (R.exp_nonneg _)) (jk_X hx c).2) (R.exp_nonneg _)) (R.le_of_eqv (R.eqv_symm (jk_ofQ_mul _ _))))

theorem jk_cell_term (p : List Q) {x h : Q} (hx : jkOK x = true) (hh : expOK h 20 = true) {c : Nat} (hc : c ≤ 3)
    {t : R} (ht1 : R.Le (R.ofQ x) t) (ht2 : R.Le t (R.ofQ x + R.ofQ h)) :
    R.Le (R.abs (jeH p c t)) (R.ofQ (liNegHi (zyL c x) * jkPv (jkAb p) (zyU c x * expHi h 20))) := by
  obtain ⟨X1, X2⟩ := jk_cell_X hx hh c ht1 ht2
  have hX0 : R.Le (R.ofQ 0) (jmA c * R.exp t) := R.mul_nonneg (lamN_nonneg c) (R.exp_nonneg _)
  have hE : R.Le (R.exp (-(jmA c * R.exp t))) (R.ofQ (liNegHi (zyL c x))) :=
    R.le_trans (R.exp_mono (R.neg_le_neg X1)) (jk_E hx hc).2
  have hP : R.Le (R.abs (jePv p (jmA c * R.exp t))) (R.ofQ (jkPv (jkAb p) (zyU c x * expHi h 20))) :=
    R.le_trans (jk_Ab_le p hX0) (R.le_trans (jk_Ab_mono p hX0 X2) (R.le_of_eqv (jk_Pv_q _ _)))
  refine R.le_of_eqv_of_le (R.abs_mul_eqv _ _) ?_
  refine R.le_trans (rmul_le2 (R.le_of_le_of_eqv (R.le_refl _) (R.abs_of_nonneg (R.exp_nonneg _))) hP
    (R.exp_nonneg _) (R.abs_nonneg _)) ?_
  refine R.le_trans (R.mul_le_mul_nonneg hE (R.le_trans (R.abs_nonneg _) hP)) (R.le_of_eqv (R.eqv_symm (jk_ofQ_mul _ _)))

theorem jk_abs4_alg (a b c d T : R) : R.Eqv (a + b + c + d + (T + -(a + b + c + d))) T :=
  RE.eqv [a, b, c, d, T] (e1 := .add (.add (.add (.add (.var 0) (.var 1)) (.var 2)) (.var 3))
      (.add (.var 4) (.neg (.add (.add (.add (.var 0) (.var 1)) (.var 2)) (.var 3)))))
    (e2 := .var 4) fun v => by joqr

/-- **`|P̂_M^{(k)}(t)| ≤ jkS k x h`** on the cell. -/
theorem jk_S (k M : Nat) (hM : 3 ≤ M) {x h : Q} (hx : jkOK x = true) (hh : expOK h 20 = true)
    {t : R} (ht1 : R.Le (R.ofQ x) t) (ht2 : R.Le t (R.ofQ x + R.ofQ h)) :
    R.Le (R.abs (jeQh k t M)) (R.ofQ (jkS k x h)) := by
  have ht0 : R.Le (R.ofQ 0) t := R.le_trans (R.ofQ_le (jk_OK_parts hx).1) ht1
  have T := jk_tail k M hM ht0
  have t0 := jk_cell_term (jePk k) hx hh (c := 0) (by decide) ht1 ht2
  have t1 := jk_cell_term (jePk k) hx hh (c := 1) (by decide) ht1 ht2
  have t2 := jk_cell_term (jePk k) hx hh (c := 2) (by decide) ht1 ht2
  have t3 := jk_cell_term (jePk k) hx hh (c := 3) (by decide) ht1 ht2
  have e : R.Eqv (jeQh k t M) (jeH (jePk k) 0 t + jeH (jePk k) 1 t + jeH (jePk k) 2 t + jeH (jePk k) 3 t +
      (jeQh k t M + -jeQh k t 3)) := R.eqv_symm (jk_abs4_alg _ _ _ _ _)
  refine R.le_of_eqv_of_le (R.abs_respects e) (R.le_trans (R.abs_add_le _ _) ?_)
  refine R.le_trans (R.add_le_add (R.le_trans (R.abs_add_le _ _) (R.add_le_add (R.le_trans (R.abs_add_le _ _)
    (R.add_le_add (R.le_trans (R.abs_add_le _ _) (R.add_le_add t0 t1)) t2)) t3)) T) (R.le_of_eqv ?_)
  exact R.eqv_symm (R.eqv_trans (jk_ofQ_add _ _) (R.add_respects (R.eqv_trans (jk_ofQ_add _ _) (R.add_respects
    (R.eqv_trans (jk_ofQ_add _ _) (R.add_respects (jk_ofQ_add _ _) (R.eqv_refl _))) (R.eqv_refl _))) (R.eqv_refl _)))

/-- **Upper bound of `|jeGh M t L|` on the cell.** -/
def jkGS (x h : Q) : JeQ → Q
  | [] => 0
  | (c, s, i, j) :: L => Q.abs c * (jkQp (x + h) s * (jkS i x h * jkS j x h)) + jkGS x h L

theorem jk_pw_abs_le {t : R} {y : Q} (ht0 : R.Le (R.ofQ 0) t) (hty : R.Le t (R.ofQ y)) (s : Nat) :
    R.Le (R.abs (R.pw t s)) (R.ofQ (jkQp y s)) :=
  R.le_of_eqv_of_le (R.abs_of_nonneg (R.pw_nonneg ht0 s)) (R.le_trans (R.pw_mono ht0 hty s) (R.le_of_eqv (jk_Qp y s)))

theorem jk_GS (M : Nat) (hM : 3 ≤ M) {x h : Q} (hx : jkOK x = true) (hh : expOK h 20 = true)
    {t : R} (ht1 : R.Le (R.ofQ x) t) (ht2 : R.Le t (R.ofQ x + R.ofQ h)) :
    ∀ L : JeQ, R.Le (R.abs (jeGh M t L)) (R.ofQ (jkGS x h L))
  | [] => R.le_of_eqv (R.eqv_trans (R.abs_ofQ_eqv 0) (R.ofQ_eqv (show Q.Eqv (Q.abs 0) 0 by decide)))
  | (c, s, i, j) :: L => by
    show R.Le (R.abs (R.ofQ c * (R.pw t s * (jeQh i t M * jeQh j t M)) + jeGh M t L)) _
    have ht0 : R.Le (R.ofQ 0) t := R.le_trans (R.ofQ_le (jk_OK_parts hx).1) ht1
    have hpw := jk_pw_abs_le ht0 (R.le_of_le_of_eqv ht2 (R.eqv_symm (jk_ofQ_add x h))) s
    have h1 := jk_abs_mul_le (R.le_of_eqv (R.abs_ofQ_eqv c))
      (jk_abs_mul_le hpw (jk_abs_mul_le (jk_S i M hM hx hh ht1 ht2) (jk_S j M hM hx hh ht1 ht2)))
    exact R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add h1 (jk_GS M hM hx hh ht1 ht2 L))
      (R.le_of_eqv (R.eqv_symm (jk_ofQ_add _ _))))

end Cx

end TDLean.Constructive
