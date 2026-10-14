/-
  TDLean.Spectral.QPolyEmbed

  ORACLE: spectral-theory/QPolyEmbed.v

  WHAT IS PROVED. The coefficientwise embedding of integer coefficient lists into rational ones,
  `emb p = p.map Z2Qc` (`IntPoly.poly = List ℤ` into `QPoly.qpoly = List ℚ`), with
  `Z2Qc z = (z : ℚ)`. `Z2Qc` preserves `0, 1, +, ·, −` and is injective; `emb` intertwines
  `padd/qadd`, `pscale/qscale`, `pmul/qmul`, `pmonom/qmonom`, `Xn1/qXn1` and the shift by `X`
  (all as equalities of lists), and evaluation commutes at integer points
  (`qeval (emb p) a = eval p a`). All 15 Rocq results ported (`Q2Qc_mult` included).

  TRANSCRIPTION. Rocq `Qc` is Lean `ℚ`; `Z2Qc z = Q2Qc (inject_Z z)` is `Int.cast`. Rocq
  `Q2Qc` (reduce a fraction) is `Rat.divInt`, as in `QPolyDeriv.Q2Qc_plus`, so `Q2Qc_mult`
  (multiply-then-reduce = reduce-then-multiply) is `Rat.divInt_mul_divInt`.

  MATHLIB IDENTIFICATIONS.
  * `Z2Qc` is `Int.castRingHom ℚ` (`Z2Qc_eq_castRingHom`); `Z2Qc_inj` is `Int.cast_injective`.
  * `toPoly_emb : QPoly.toPoly (emb p) = (IntPoly.toPoly p).map (Int.castRingHom ℚ)` — on the
    polynomials the lists denote, `emb` IS `Polynomial.map`, i.e. the ring hom
    `Polynomial.mapRingHom (Int.castRingHom ℚ) : ℤ[X] →+* ℚ[X]`, injective
    (`map_injective_intCast`). So `emb_padd`, `emb_pmul`, … are the images of
    `Polynomial.map_add`, `map_mul`, `map_X`, `map_pow`, and `qeval_emb` is
    `Polynomial.eval_map` + `eval₂_hom` (`qeval_emb_via_mathlib`).
  * Under this map `X^n − 1 ∈ ℤ[X]` goes to `X^n − 1 ∈ ℚ[X]` and the integer cyclotomic
    polynomial to the rational one (`Polynomial.map_cyclotomic`), which is how the header's
    "transfer" is done in mathlib.

  FINDINGS. All true as stated; nothing vacuous. Rocq axiom-free; Lean
  `[propext, Classical.choice, Quot.sound]` for the `Polynomial` bridges.
-/
import TDLean.Spectral.IntPoly
import TDLean.Spectral.QPolyDeriv

namespace TDLean.Spectral.QPolyEmbed

open Polynomial
open TDLean.Spectral.IntPoly (poly padd pscale pmul pmonom pconst Xn1)
open TDLean.Spectral.QPoly (qpoly qeval qadd qscale qmul qmonom qconst qXn1)

/-- ORACLE: spectral-theory/QPolyEmbed.v : Z2Qc. The integer `z` as a rational. -/
def Z2Qc (z : ℤ) : ℚ := (z : ℚ)

/-- ORACLE: spectral-theory/QPolyEmbed.v : Q2Qc_mult.
Rocq `Q2Qc a * Q2Qc b = Q2Qc (a * b)`: reducing `n₁/d₁`, `n₂/d₂` and multiplying equals
reducing the unreduced product `(n₁n₂)/(d₁d₂)`. -/
theorem Q2Qc_mult (n₁ n₂ d₁ d₂ : ℤ) :
    Rat.divInt n₁ d₁ * Rat.divInt n₂ d₂ = Rat.divInt (n₁ * n₂) (d₁ * d₂) :=
  Rat.divInt_mul_divInt n₁ n₂

/-- ORACLE: spectral-theory/QPolyEmbed.v : Z2Qc_0. -/
theorem Z2Qc_0 : Z2Qc 0 = 0 := Int.cast_zero

/-- ORACLE: spectral-theory/QPolyEmbed.v : Z2Qc_1. -/
theorem Z2Qc_1 : Z2Qc 1 = 1 := Int.cast_one

/-- ORACLE: spectral-theory/QPolyEmbed.v : Z2Qc_add. -/
theorem Z2Qc_add (a b : ℤ) : Z2Qc (a + b) = Z2Qc a + Z2Qc b := Int.cast_add a b

/-- ORACLE: spectral-theory/QPolyEmbed.v : Z2Qc_mul. -/
theorem Z2Qc_mul (a b : ℤ) : Z2Qc (a * b) = Z2Qc a * Z2Qc b := Int.cast_mul a b

/-- ORACLE: spectral-theory/QPolyEmbed.v : Z2Qc_opp. -/
theorem Z2Qc_opp (a : ℤ) : Z2Qc (-a) = -Z2Qc a := Int.cast_neg a

/-- ORACLE: spectral-theory/QPolyEmbed.v : Z2Qc_inj. -/
theorem Z2Qc_inj (a b : ℤ) (h : Z2Qc a = Z2Qc b) : a = b := Int.cast_injective h

/-- `Z2Qc` is the ring hom `Int.castRingHom ℚ`. -/
theorem Z2Qc_eq_castRingHom : Z2Qc = Int.castRingHom ℚ := rfl

/-! ## The embedding of coefficient lists -/

/-- ORACLE: spectral-theory/QPolyEmbed.v : emb. -/
def emb (p : poly) : qpoly := p.map Z2Qc

/-- ORACLE: spectral-theory/QPolyEmbed.v : emb_padd. -/
theorem emb_padd (p q : poly) : emb (padd p q) = qadd (emb p) (emb q) := by
  induction p generalizing q with
  | nil => cases q <;> rfl
  | cons a p ih =>
    cases q with
    | nil => rfl
    | cons b q => simp only [padd, emb, List.map_cons, qadd, Z2Qc_add] at ih ⊢; rw [ih]

/-- ORACLE: spectral-theory/QPolyEmbed.v : emb_pscale. -/
theorem emb_pscale (c : ℤ) (p : poly) : emb (pscale c p) = qscale (Z2Qc c) (emb p) := by
  simp only [emb, pscale, qscale, List.map_map]
  exact List.map_congr_left fun a _ => Z2Qc_mul c a

/-- ORACLE: spectral-theory/QPolyEmbed.v : emb_cons0. -/
theorem emb_cons0 (p : poly) : emb (0 :: p) = 0 :: emb p := by
  simp [emb, Z2Qc]

/-- ORACLE: spectral-theory/QPolyEmbed.v : emb_pmul. -/
theorem emb_pmul (p q : poly) : emb (pmul p q) = qmul (emb p) (emb q) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [pmul, emb_padd, emb_pscale, emb_cons0, ih]
    rfl

/-- ORACLE: spectral-theory/QPolyEmbed.v : emb_pmonom. -/
theorem emb_pmonom (n : ℕ) : emb (pmonom n) = qmonom n := by
  induction n with
  | zero => simp [emb, pmonom, qmonom, Z2Qc]
  | succ n ih => rw [pmonom, emb_cons0, ih]; rfl

/-- ORACLE: spectral-theory/QPolyEmbed.v : emb_Xn1. -/
theorem emb_Xn1 (n : ℕ) : emb (Xn1 n) = qXn1 n := by
  rw [Xn1, qXn1, emb_padd, emb_pmonom]
  simp [emb, pconst, qconst, Z2Qc]

/-- ORACLE: spectral-theory/QPolyEmbed.v : qeval_emb.
Evaluation commutes at integer points. -/
theorem qeval_emb (p : poly) (a : ℤ) : qeval (emb p) (Z2Qc a) = Z2Qc (IntPoly.eval p a) := by
  induction p with
  | nil => simp [emb, qeval, IntPoly.eval, Z2Qc]
  | cons c p ih =>
    simp only [emb, List.map_cons, qeval, IntPoly.eval] at ih ⊢
    rw [ih, Z2Qc_add, Z2Qc_mul]

/-! ## mathlib: `emb` is `Polynomial.map (Int.castRingHom ℚ)` -/

/-- On the polynomials the lists denote, `emb` is `Polynomial.map (Int.castRingHom ℚ)`. -/
theorem toPoly_emb (p : poly) :
    QPoly.toPoly (emb p) = (IntPoly.toPoly p).map (Int.castRingHom ℚ) := by
  induction p with
  | nil => simp [emb, QPoly.toPoly, IntPoly.toPoly]
  | cons c p ih =>
    simp only [emb, List.map_cons] at ih ⊢
    simp [QPoly.toPoly, IntPoly.toPoly, ih, Z2Qc]

/-- The ring hom `ℤ[X] →+* ℚ[X]` behind `emb` is injective. -/
theorem map_injective_intCast :
    Function.Injective (Polynomial.mapRingHom (Int.castRingHom ℚ)) :=
  Polynomial.map_injective _ Int.cast_injective

/-- `emb` respects the semantics: two integer lists have the same embedding-denotation iff
they denote the same integer polynomial. -/
theorem toPoly_emb_eq_iff (p q : poly) :
    QPoly.toPoly (emb p) = QPoly.toPoly (emb q) ↔ IntPoly.toPoly p = IntPoly.toPoly q := by
  rw [toPoly_emb, toPoly_emb]
  exact (map_injective_intCast).eq_iff

/-- `emb_pmul` is the image of `Polynomial.map_mul`. -/
theorem emb_pmul_via_mathlib (p q : poly) :
    QPoly.toPoly (emb (pmul p q)) = QPoly.toPoly (emb p) * QPoly.toPoly (emb q) := by
  simp only [toPoly_emb, IntPoly.toPoly_pmul, Polynomial.map_mul]

/-- `emb_Xn1` on polynomials: `X^n − 1 ∈ ℤ[X]` maps to `X^n − 1 ∈ ℚ[X]`. -/
theorem emb_Xn1_via_mathlib (n : ℕ) :
    QPoly.toPoly (emb (Xn1 n)) = (X ^ n - 1 : ℚ[X]) := by
  simp [toPoly_emb, IntPoly.toPoly_Xn1]

/-- `qeval_emb` is `Polynomial.eval_map` evaluated at an integer. -/
theorem qeval_emb_via_mathlib (p : poly) (a : ℤ) :
    qeval (emb p) (a : ℚ) = (((IntPoly.toPoly p).eval a : ℤ) : ℚ) := by
  rw [QPoly.qeval_eq_eval, toPoly_emb, eval_map]
  exact Polynomial.eval₂_hom (Int.castRingHom ℚ) a

end TDLean.Spectral.QPolyEmbed
