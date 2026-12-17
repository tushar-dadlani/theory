/-
  TDLean.Constructive.CxLchChar -- **W1334: Dirichlet characters as data; `L(s, χ)` on `Re s > 0` meets its Euler
  product** (Dirichlet L-function layer, rung L1e).

  UNCONDITIONAL STATEMENTS ABOUT DIRICHLET SERIES WITH CHARACTER DATA. RH and GRH are open; nothing here is about
  zeros in the strip `0 < Re s ≤ 1`.
  * **`Cx.LchChar q a`**: the properties of a non-principal Dirichlet character mod `q` that the layer uses —
    `q`-periodic, completely multiplicative (`LchCM`), `a 0 = 1` (i.e. `χ(1) = 1`), `‖a k‖ ≤ 1` on one period, and
    mean zero over a period. Only these properties are used; no group of characters is built.
  * **`Cx.lchChar_eq`**: on `Re s > 1` the strip continuation `lchL0` (W1331) equals the Dirichlet series `lchD`; so
    **`Cx.lchChar_euler`**: `‖Π_{p ≤ M+1}(1 − χ(p)p^{−s})·L(s, χ) − 1‖ ≤ 2(j+1)(M+1)^{−1/(j+1)}` and
    **`Cx.lchChar_lower`**: `‖L(s, χ)‖ ≥ 1/(zKe j + 1)` for the function defined on all of `Re s > 0`.
  * Integer-valued tables (`Cx.chZ q v`: `a n = v((n+1) mod q)`): **`Cx.chZ_char`** turns finitely many checkable
    facts about `v` on `0 ≤ r < q` (multiplicativity mod `q`, values in `{−1, 0, 1}`, `v 1 = 1`, zero sum) into
    `LchChar q (chZ q v)`. Instances, checked by `decide`: **`Cx.chi3_char`**, **`Cx.chi4_char`** (`χ₄`, `L(s, χ₄)`
    is the Dirichlet beta function), **`Cx.chi5_char`**, **`Cx.chi7_char`** (Legendre symbols mod 5 and 7) and
    **`Cx.chi8a_char`**, **`Cx.chi8b_char`** (the two real characters mod 8 besides `χ₄` lifted).
  Complex-valued characters (e.g. the quartic ones mod 5) are covered by `LchChar` but no table builder is given.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLchEuler
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

namespace Cx

/-- **A non-principal Dirichlet character mod `q`, as data** (the properties the layer uses). -/
structure LchChar (q : Nat) (a : Nat → Cx) : Prop where
  pos : 0 < q
  per : LchPer q a
  cm : LchCM a
  one : Eqv (a 0) (ofR (R.ofQ 1))
  bd : ∀ k, k < q → R.Le (norm (a k)) (R.ofQ (mq 1))
  mz : Eqv (esum a q) (ofR (R.ofQ 0))

theorem LchChar.bdAll {q : Nat} {a : Nat → Cx} (h : LchChar q a) (n : Nat) : R.Le (norm (a n)) (R.ofQ (mq 1)) :=
  lch_per_pt h.pos h.per h.bd n

/-- `L(s, χ)` on `Re s ≥ 1/(j+1)`, `‖s‖ ≤ S`. -/
def lchChar {q : Nat} {a : Nat → Cx} (h : LchChar q a) {S j : Nat} {s : Cx} (hS : R.Le (norm s) (R.ofQ (mq S)))
    (hs : ZStrip j s) : Cx :=
  lchL0 h.pos h.per h.mz h.bd hS hs

theorem lchChar_eqv {q : Nat} {a : Nat → Cx} (h : LchChar q a) {S S' j j' : Nat} {s s' : Cx}
    (hS : R.Le (norm s) (R.ofQ (mq S))) (hs : ZStrip j s) (hS' : R.Le (norm s') (R.ofQ (mq S')))
    (hs' : ZStrip j' s') (e : Eqv s s') : Eqv (lchChar h hS hs) (lchChar h hS' hs') :=
  lchL_eqv (lch_per_psb h.pos h.per h.mz h.bd) (lch_per_psb h.pos h.per h.mz h.bd) hS (lch_strip0 hs) hS' (lch_strip0 hs') e

/-- **On `Re s > 1` the strip continuation is the Dirichlet series.** -/
theorem lchChar_eq {q : Nat} {a : Nat → Cx} (h : LchChar q a) {S j j' : Nat} {s : Cx}
    (hS : R.Le (norm s) (R.ofQ (mq S))) (hs : ZStrip j s) (hs' : ZHalf j' s) :
    Eqv (lchChar h hS hs) (lchD h.bdAll hs') :=
  lchL_eq (lch_per_psb h.pos h.per h.mz h.bd) h.bdAll hS (lch_strip0 hs) hs'

/-- **The Euler product for `L(s, χ)`**, with the function defined on `Re s > 0`. -/
theorem lchChar_euler {q : Nat} {a : Nat → Cx} (h : LchChar q a) {S j j' : Nat} {s : Cx}
    (hS : R.Le (norm s) (R.ofQ (mq S))) (hs : ZStrip j s) (hs' : ZHalf j' s) (M : Nat) :
    R.Le (norm (eulerA a s (M + 1) * lchChar h hS hs + -ofR (R.ofQ 1)))
      (R.ofQ (mq (2 * (j' + 1))) * R.rpowNeg (R.ofQ (invSucc j')) M) :=
  R.le_of_eqv_of_le (norm_respects (add_respects (mul_respects (eqv_refl _) (lchChar_eq h hS hs hs'))
    (eqv_refl _))) (lch_euler h.bdAll h.cm h.one hs' M)

/-- **`L(s, χ)` is apart from `0` on `Re s ≥ 1 + 1/(j'+1)`.** -/
theorem lchChar_lower {q : Nat} {a : Nat → Cx} (h : LchChar q a) {S j j' : Nat} {s : Cx}
    (hS : R.Le (norm s) (R.ofQ (mq S))) (hs : ZStrip j s) (hs' : ZHalf j' s) :
    R.Le (R.ofQ (invSucc (zKe j'))) (norm (lchChar h hS hs)) :=
  R.le_of_le_of_eqv (lch_lower h.bdAll h.cm h.one hs') (norm_respects (eqv_symm (lchChar_eq h hS hs hs')))

/-! ## Integer-valued character tables -/

/-- An integer as a complex number. -/
def ofZ (z : Int) : Cx := ofR (R.ofQ (ofInt z))

theorem ofZ_mul (y z : Int) : Eqv (ofZ (y * z)) (ofZ y * ofZ z) :=
  ⟨RE.eqv [] (e1 := .const (ofInt (y * z)))
      (e2 := .add (.mul (.const (ofInt y)) (.const (ofInt z))) (.neg (.mul (.const 0) (.const 0))))
      fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, ofInt,
          show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring,
    RE.eqv [] (e1 := .const 0)
      (e2 := .add (.mul (.const (ofInt y)) (.const 0)) (.mul (.const 0) (.const (ofInt z))))
      fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, ofInt,
          show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring⟩

theorem ofZ_add (y z : Int) : Eqv (ofZ y + ofZ z) (ofZ (y + z)) :=
  ⟨RE.eqv [] (e1 := .add (.const (ofInt y)) (.const (ofInt z))) (e2 := .const (ofInt (y + z)))
      fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, ofInt]; push_cast; iring,
    RE.eqv [] (e1 := .add (.const 0) (.const 0)) (e2 := .const 0)
      fun v => by simp only [RE.ev]; unfold Q.Eqv; decide⟩

theorem ofZ_zero : Eqv (ofR (R.ofQ 0)) (ofZ 0) :=
  ⟨RE.eqv [] (e1 := .const 0) (e2 := .const (ofInt 0)) fun v => by simp only [RE.ev]; unfold Q.Eqv; decide,
    R.eqv_refl _⟩

theorem ofZ_one : Eqv (ofZ 1) (ofR (R.ofQ 1)) :=
  ⟨RE.eqv [] (e1 := .const (ofInt 1)) (e2 := .const 1) fun v => by simp only [RE.ev]; unfold Q.Eqv; decide,
    R.eqv_refl _⟩

theorem ofZ_le1 {z : Int} (h1 : -1 ≤ z) (h2 : z ≤ 1) : R.Le (norm (ofZ z)) (R.ofQ (mq 1)) := by
  refine norm_ofR_le (abs_ofQ_le ?_)
  obtain rfl | rfl | rfl : z = -1 ∨ z = 0 ∨ z = 1 := by omega
  all_goals (unfold Q.Le; decide)

/-- `Σ_{k < N} f k` in `Int`. -/
def chIsum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => chIsum f n + f n

theorem esum_ofZ (f : Nat → Int) : ∀ N, Eqv (esum (fun n => ofZ (f n)) N) (ofZ (chIsum f N))
  | 0 => ofZ_zero
  | N + 1 => eqv_trans (add_respects (esum_ofZ f N) (eqv_refl _)) (ofZ_add _ _)

/-- **The coefficient data of an integer table mod `q`**: `a n = v((n+1) mod q)`. -/
def chZ (q : Nat) (v : Nat → Int) (n : Nat) : Cx := ofZ (v ((n + 1) % q))

/-- **A character table gives character data.** All hypotheses are about `v` on `[0, q)` and decidable. -/
theorem chZ_char {q : Nat} {v : Nat → Int} (hq : 2 ≤ q)
    (hmul : ∀ r, r < q → ∀ t, t < q → v ((r * t) % q) = v r * v t)
    (hb : ∀ r, r < q → -1 ≤ v r ∧ v r ≤ 1) (h1 : v 1 = 1)
    (hz : chIsum (fun k => v ((k + 1) % q)) q = 0) : LchChar q (chZ q v) where
  pos := by omega
  per n := by
    unfold chZ
    rw [show q + n + 1 = (n + 1) + q by omega, Nat.add_mod_right]
    exact eqv_refl _
  cm m n := by
    unfold chZ
    have e : (m + n + m * n + 1) % q = (((m + 1) % q) * ((n + 1) % q)) % q := by
      rw [← Nat.mul_mod, show (m + 1) * (n + 1) = m + n + m * n + 1 by rw [Nat.succ_mul, Nat.mul_succ]; omega]
    rw [e, hmul _ (Nat.mod_lt _ (by omega)) _ (Nat.mod_lt _ (by omega))]
    exact ofZ_mul _ _
  one := by
    unfold chZ
    rw [Nat.mod_eq_of_lt (by omega), h1]
    exact ofZ_one
  bd k _ := by
    have := hb _ (Nat.mod_lt (k + 1) (by omega))
    exact ofZ_le1 this.1 this.2
  mz := by
    refine eqv_trans (esum_ofZ (fun k => v ((k + 1) % q)) q) ?_
    rw [hz]; exact eqv_symm ofZ_zero

/-! ## Instances -/

/-- The character mod 3. -/
def chi3v (r : Nat) : Int := if r = 1 then 1 else if r = 2 then -1 else 0

theorem chi3_char : LchChar 3 (chZ 3 chi3v) :=
  chZ_char (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `χ₄`, the non-principal character mod 4 (`L(s, χ₄)` is the Dirichlet beta function). -/
def chi4v (r : Nat) : Int := if r = 1 then 1 else if r = 3 then -1 else 0

theorem chi4_char : LchChar 4 (chZ 4 chi4v) :=
  chZ_char (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The Legendre symbol mod 5. -/
def chi5v (r : Nat) : Int := if r = 1 ∨ r = 4 then 1 else if r = 2 ∨ r = 3 then -1 else 0

theorem chi5_char : LchChar 5 (chZ 5 chi5v) :=
  chZ_char (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The Legendre symbol mod 7. -/
def chi7v (r : Nat) : Int := if r = 1 ∨ r = 2 ∨ r = 4 then 1 else if r = 3 ∨ r = 5 ∨ r = 6 then -1 else 0

theorem chi7_char : LchChar 7 (chZ 7 chi7v) :=
  chZ_char (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The character mod 8 with `χ(3) = χ(5) = −1`, `χ(7) = 1` (the Kronecker symbol `(2/·)`). -/
def chi8av (r : Nat) : Int := if r = 1 ∨ r = 7 then 1 else if r = 3 ∨ r = 5 then -1 else 0

theorem chi8a_char : LchChar 8 (chZ 8 chi8av) :=
  chZ_char (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The character mod 8 with `χ(5) = χ(7) = −1`, `χ(3) = 1` (the Kronecker symbol `(−2/·)`). -/
def chi8bv (r : Nat) : Int := if r = 1 ∨ r = 3 then 1 else if r = 5 ∨ r = 7 then -1 else 0

theorem chi8b_char : LchChar 8 (chZ 8 chi8bv) :=
  chZ_char (by decide) (by decide) (by decide) (by decide) (by decide)

end Cx

end TDLean.Constructive
