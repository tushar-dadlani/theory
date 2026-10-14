/-
  TDLean.Spectral.FreeDivMeetIso

  ORACLE: spectral-theory/FreeDivMeetIso.v

  WHAT IS PROVED. For `code p q (a, b) = p ^ a * q ^ b ∈ ℤ` (from `FreeDivMeet`):
  `pow_dvd` (`a ≤ b → x^a ∣ x^b`, any `x`), `pow_dvd_le` (the converse for `2 ≤ x`),
  `code_mono` (`fle u v → code u ∣ code v`, any `p, q`), `code_faithful` (the converse for
  distinct positive primes, peeling one prime at a time with coprimality of prime powers) and
  `code_order_iso` (`code u ∣ code v ↔ fle u v`). All 5 results are ported.

  Rocq's `Znumtheory.prime p` on `ℤ` is rendered `Prime p ∧ 0 < p`, as in `FreeDivMeet`.
  Exponents are `ℕ` (Rocq: `Z.of_nat` of a `nat`).

  MATHLIB IDENTIFICATIONS.
  * `pow_dvd` is `pow_dvd_pow`; `pow_dvd_le` is the `→` half of `pow_dvd_pow_iff`
    (`x ≠ 0`, `x` not a unit); "Gauss" is `IsCoprime.dvd_of_dvd_mul_right`.
  * `code_order_iso` bundled as an order embedding into the divisibility order of `ℤ`
    modulo units: `codeEmb : ℕ × ℕ ↪o Associates ℤ` (`codeEmb_apply`), using
    `Associates.mk_le_mk_iff_dvd`.
  * It is the `ℤ`-version of `FreeDivMeet.codeN_dvd_iff` (`code_natAbs`:
    `(code p q u).natAbs = codeN p.natAbs q.natAbs u`).

  FINDINGS. All statements are true and correctly stated; nothing vacuous. The forward
  direction needs no hypothesis on `p, q`; the reverse needs exactly `p ≠ q` primes
  (for `p = q` it fails: `code p p (1,0) = code p p (0,1)`, see `code_faithful_needs_ne`).
  Axioms: Rocq closed; Lean `[propext, Classical.choice, Quot.sound]` (L1).
-/
import TDLean.Spectral.FreeDivMeet
import Mathlib.Algebra.GroupWithZero.Divisibility
import Mathlib.Algebra.GroupWithZero.Associated
import Mathlib.Order.Hom.Basic

namespace TDLean.Spectral.FreeDivMeetIso

open TDLean.Spectral.FreeDivMeet

/-- ORACLE: spectral-theory/FreeDivMeetIso.v : pow_dvd. -/
theorem pow_dvd (x : ℤ) (a b : ℕ) (hab : a ≤ b) : x ^ a ∣ x ^ b := pow_dvd_pow x hab

/-- ORACLE: spectral-theory/FreeDivMeetIso.v : pow_dvd_le. -/
theorem pow_dvd_le (x : ℤ) (a b : ℕ) (hx : 2 ≤ x) (h : x ^ a ∣ x ^ b) : a ≤ b := by
  have hx0 : x ≠ 0 := by omega
  have hu : ¬IsUnit x := by
    rw [Int.isUnit_iff]; omega
  exact (pow_dvd_pow_iff hx0 hu).mp h

/-- ORACLE: spectral-theory/FreeDivMeetIso.v : code_mono. No hypothesis on `p, q`. -/
theorem code_mono (p q : ℤ) (u v : F) (h : fle u v) : code p q u ∣ code p q v := by
  obtain ⟨h1, h2⟩ := h
  exact mul_dvd_mul (pow_dvd_pow p h1) (pow_dvd_pow q h2)

/-- ORACLE: spectral-theory/FreeDivMeetIso.v : code_faithful. -/
theorem code_faithful (p q : ℤ) (u v : F) (hp : Prime p) (hp0 : 0 < p) (hq : Prime q)
    (hq0 : 0 < q) (hpq : p ≠ q) (h : code p q u ∣ code p q v) : fle u v := by
  have hcop := pq_coprime p q hp hp0 hq hq0 hpq
  have hp2 : 2 ≤ p := by
    have := hp.ne_one; have := hp.ne_zero; omega
  have hq2 : 2 ≤ q := by
    have := hq.ne_one; have := hq.ne_zero; omega
  unfold code at h
  refine ⟨?_, ?_⟩
  · apply pow_dvd_le p _ _ hp2
    have h1 : p ^ u.1 ∣ p ^ v.1 * q ^ v.2 := (dvd_mul_right _ _).trans h
    exact (rp_pow_gen p q u.1 v.2 hcop).dvd_of_dvd_mul_right h1
  · apply pow_dvd_le q _ _ hq2
    have h1 : q ^ u.2 ∣ p ^ v.1 * q ^ v.2 := (dvd_mul_left _ _).trans h
    exact (rp_pow_gen q p u.2 v.1 hcop.symm).dvd_of_dvd_mul_left h1

/-- ORACLE: spectral-theory/FreeDivMeetIso.v : code_order_iso.
`code u ∣ code v ↔ fle u v` for distinct positive primes `p, q`. -/
theorem code_order_iso (p q : ℤ) (u v : F) (hp : Prime p) (hp0 : 0 < p) (hq : Prime q)
    (hq0 : 0 < q) (hpq : p ≠ q) : code p q u ∣ code p q v ↔ fle u v :=
  ⟨code_faithful p q u v hp hp0 hq hq0 hpq, code_mono p q u v⟩

/-- The hypothesis `p ≠ q` is needed: for `p = q = 2`, `code (1,0) ∣ code (0,1)` but
`(1,0) ≰ (0,1)`. -/
theorem code_faithful_needs_ne :
    code 2 2 (1, 0) ∣ code 2 2 (0, 1) ∧ ¬ fle (1, 0) (0, 1) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨h, -⟩; exact absurd h (by decide)

/-- `code_order_iso` bundled: `code` is an order embedding of `ℕ × ℕ` into `ℤ` ordered by
divisibility modulo units (`Associates ℤ`). -/
def codeEmb (p q : ℤ) (hp : Prime p) (hp0 : 0 < p) (hq : Prime q) (hq0 : 0 < q)
    (hpq : p ≠ q) : (ℕ × ℕ) ↪o Associates ℤ :=
  OrderEmbedding.ofMapLEIff (fun u => Associates.mk (code p q u)) fun u v => by
    rw [Associates.mk_le_mk_iff_dvd, code_order_iso p q u v hp hp0 hq hq0 hpq]; rfl

theorem codeEmb_apply (p q : ℤ) (hp : Prime p) (hp0 : 0 < p) (hq : Prime q) (hq0 : 0 < q)
    (hpq : p ≠ q) (u : ℕ × ℕ) :
    codeEmb p q hp hp0 hq hq0 hpq u = Associates.mk (code p q u) := rfl

/-- `code` over `ℤ` is `FreeDivMeet.codeN` over `ℕ` after `natAbs`. -/
theorem code_natAbs (p q : ℤ) (u : F) :
    (code p q u).natAbs = codeN p.natAbs q.natAbs u := by
  simp [code, codeN, Int.natAbs_mul, Int.natAbs_pow]

end TDLean.Spectral.FreeDivMeetIso
