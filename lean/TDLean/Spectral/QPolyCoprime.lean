/-
  TDLean.Spectral.QPolyCoprime

  ORACLE: spectral-theory/QPolyCoprime.v

  WHAT IS PROVED. The definition `qcopr f g` (every common divisor of `f`, `g`, in the
  evaluation sense `QPolyGcd.qdivides`, evaluates to a nonzero constant) and both Rocq
  results:
  * `coprime_bezout`: `qcopr f g → ∃ u v, u·f + v·g = 1` at every rational point;
  * `qcopr_product_divides`: `qcopr p q → p ∣ M → q ∣ M → p·q ∣ M`.

  MATHLIB IDENTIFICATIONS (with `QPoly.toPoly : List ℚ → ℚ[X]`).
  * `isUnit_toPoly_iff`: "evaluates to a nonzero constant" is `IsUnit` in `ℚ[X]`.
  * `qcopr_iff_isCoprime : qcopr f g ↔ IsCoprime (toPoly f) (toPoly g)` (through
    `IsRelPrime`, `isRelPrime_iff_isCoprime` in the Bézout ring `ℚ[X]`). So
    `coprime_bezout` is the definition of `IsCoprime` and `qcopr_product_divides` is
    mathlib's `IsCoprime.mul_dvd` (`qcopr_product_divides_poly`).
  * `coprime_bezout` is proved here as in Rocq, from `QPolyGcd.qeuclid_spec`: the `h` of the
    extended Euclid output is a common divisor, hence a nonzero constant `c`, and
    `(u/c)·f + (v/c)·g = 1`.

  FINDINGS. Both true as stated, not vacuous (`qcopr [] []` is false: `X` divides both;
  `qcopr_nil_nil`). Axioms: `[propext, Classical.choice, Quot.sound]` (Rocq: closed).
-/
import TDLean.Spectral.QPolyGcd
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.Polynomial.FieldDivision

namespace TDLean.Spectral.QPolyCoprime

open scoped Polynomial
open TDLean.Spectral.QPoly TDLean.Spectral.QPolyDiv TDLean.Spectral.QPolyDeg
  TDLean.Spectral.QPolyGcd

/-- ORACLE: spectral-theory/QPolyCoprime.v : qcopr.
    Every common divisor of `f` and `g` is a nonzero constant. -/
def qcopr (f g : qpoly) : Prop :=
  ∀ d, qdivides d f → qdivides d g → ∃ c : ℚ, c ≠ 0 ∧ ∀ x, qeval d x = c

/-- ORACLE: spectral-theory/QPolyCoprime.v : coprime_bezout.
    Coprimality gives a Bézout identity equal to `1` (Rocq's proof, via `qeuclid_spec`). -/
theorem coprime_bezout (f g : qpoly) (hco : qcopr f g) :
    ∃ u v : qpoly, ∀ x, qeval u x * qeval f x + qeval v x * qeval g x = 1 := by
  obtain ⟨hbez, hhf, hhg⟩ := qeuclid_spec (qdeg g + 1) f g (Nat.lt_succ_self _)
  obtain ⟨c, hc, hhc⟩ := hco _ hhf hhg
  refine ⟨qscale c⁻¹ (qeuclid (qdeg g + 1) f g).1.2,
    qscale c⁻¹ (qeuclid (qdeg g + 1) f g).2, fun x => ?_⟩
  rw [qeval_scale, qeval_scale]
  have h1 := hbez x
  have h2 := hhc x
  calc c⁻¹ * qeval (qeuclid (qdeg g + 1) f g).1.2 x * qeval f x
        + c⁻¹ * qeval (qeuclid (qdeg g + 1) f g).2 x * qeval g x
      = c⁻¹ * (qeval (qeuclid (qdeg g + 1) f g).1.2 x * qeval f x
        + qeval (qeuclid (qdeg g + 1) f g).2 x * qeval g x) := by ring
    _ = 1 := by rw [h1, h2, inv_mul_cancel₀ hc]

/-- ORACLE: spectral-theory/QPolyCoprime.v : qcopr_product_divides.
    Coprime factors each dividing `M`: their product divides `M`. -/
theorem qcopr_product_divides (p q M : qpoly) (hco : qcopr p q) (hp : qdivides p M)
    (hq : qdivides q M) : qdivides (qmul p q) M := by
  obtain ⟨m2, hm2⟩ := hp
  obtain ⟨m1, hm1⟩ := hq
  obtain ⟨u, v, huv⟩ := coprime_bezout p q hco
  refine ⟨qadd (qmul u m1) (qmul v m2), fun x => ?_⟩
  rw [qeval_mul, qeval_add, qeval_mul, qeval_mul]
  have e1 := hm1 x
  have e2 := hm2 x
  have e := huv x
  calc qeval M x = qeval M x * (qeval u x * qeval p x + qeval v x * qeval q x) := by
        rw [e, mul_one]
    _ = qeval u x * qeval p x * qeval M x + qeval v x * qeval q x * qeval M x := by ring
    _ = qeval u x * qeval p x * (qeval q x * qeval m1 x)
        + qeval v x * qeval q x * (qeval p x * qeval m2 x) := by
        rw [← e1, ← e2]
    _ = qeval p x * qeval q x * (qeval u x * qeval m1 x + qeval v x * qeval m2 x) := by ring

/-! ## The bridge to `IsCoprime` in `ℚ[X]` -/

/-- Evaluating to a nonzero constant is being a unit of `ℚ[X]`. -/
theorem isUnit_toPoly_iff (d : qpoly) :
    IsUnit (toPoly d) ↔ ∃ c : ℚ, c ≠ 0 ∧ ∀ x, qeval d x = c := by
  constructor
  · intro h
    obtain ⟨r, hr, hC⟩ := Polynomial.isUnit_iff.1 h
    exact ⟨r, hr.ne_zero, fun x => by rw [qeval_eq_eval, ← hC, Polynomial.eval_C]⟩
  · rintro ⟨c, hc, hd⟩
    have : toPoly d = Polynomial.C c :=
      Polynomial.funext fun x => by rw [← qeval_eq_eval, hd, Polynomial.eval_C]
    rw [this]
    exact Polynomial.isUnit_C.2 (Ne.isUnit hc)

/-- `qcopr` is `IsCoprime` in `ℚ[X]`. -/
theorem qcopr_iff_isCoprime (f g : qpoly) : qcopr f g ↔ IsCoprime (toPoly f) (toPoly g) := by
  rw [← isRelPrime_iff_isCoprime]
  constructor
  · intro h D hf hg
    obtain ⟨d, rfl⟩ := toPoly_surjective D
    exact (isUnit_toPoly_iff d).2
      (h d ((qdivides_iff_dvd _ _).2 hf) ((qdivides_iff_dvd _ _).2 hg))
  · intro h d hf hg
    exact (isUnit_toPoly_iff d).1 (h ((qdivides_iff_dvd _ _).1 hf) ((qdivides_iff_dvd _ _).1 hg))

/-- `qcopr_product_divides` in `ℚ[X]` is mathlib's `IsCoprime.mul_dvd`. -/
theorem qcopr_product_divides_poly (p q M : qpoly) (hco : qcopr p q) (hp : qdivides p M)
    (hq : qdivides q M) : toPoly p * toPoly q ∣ toPoly M :=
  ((qcopr_iff_isCoprime p q).1 hco).mul_dvd ((qdivides_iff_dvd _ _).1 hp)
    ((qdivides_iff_dvd _ _).1 hq)

/-- Not vacuous: `[]` and `[]` are not coprime (both are divisible by `X`). -/
theorem qcopr_nil_nil : ¬ qcopr [] [] := by
  rw [qcopr_iff_isCoprime, toPoly, isCoprime_zero_left]
  exact not_isUnit_zero

end TDLean.Spectral.QPolyCoprime
