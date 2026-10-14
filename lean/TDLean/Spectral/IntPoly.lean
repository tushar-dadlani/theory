/-
  TDLean.Spectral.IntPoly

  ORACLE: spectral-theory/IntPoly.v

  WHAT IS PROVED. Integer polynomials as coefficient lists `List ℤ` (low degree first, trailing
  zeros allowed), Horner evaluation `eval`, and list-level `padd`, `pscale`, `pmul`, `pconst`,
  `pmonom`, `Xn1 n = X^n - 1`, the geometric cofactor `geo m k`. All twelve Rocq results are
  transcribed: evaluation commutes with `+`, scaling, the shift by `X`, `*`, constants and
  monomials; semantic divisibility `pdivides` (an evaluation-level cofactor) is reflexive and
  transitive; `(X^m - 1) · geo m k = X^{mk} - 1`; `X^m - 1 ∣ X^n - 1` for `m ∣ n`, and the
  integer corollary `a^m - 1 ∣ a^n - 1`.

  MATHLIB IDENTIFICATION. `toPoly : List ℤ → ℤ[X]`, `toPoly (c :: p) = C c + X * toPoly p`.
  * `eval_eq_toPoly : eval p x = (toPoly p).eval x` (the requested evaluation agreement);
  * `toPoly_padd`, `toPoly_pscale`, `toPoly_pmul`, `toPoly_pmonom`, `toPoly_Xn1 = X^n - 1`,
    `toPoly_geo = ∑_{j<k} X^{mj}`;
  * `toPoly_eq_iff : toPoly p = toPoly q ↔ ∀ x, eval p x = eval q x` (via
    `Polynomial.funext`, ℤ infinite), `toPoly_surjective`, hence the bundled
    `quotEquiv : Quotient evalSetoid ≃ ℤ[X]` — Rocq's "semantic equality" is exactly
    equality in `Polynomial ℤ`;
  * `pdivides_iff_dvd : pdivides p q ↔ toPoly p ∣ toPoly q`, so `Xn1_dvd` is mathlib's
    `dvd_pow_sub_one_of_dvd` in `ℤ[X]` (`Xn1_dvd_poly`), and `Xn1_dvd_val` is the same
    lemma in `ℤ`.

  FINDINGS. All twelve results are true as stated; none is vacuous. `pdivides` quantifies over
  integer points only, which is no weaker than polynomial divisibility because ℤ is infinite
  (`pdivides_iff_dvd`). Edge case `m = 0`: `0 ∣ n` forces `n = 0`, where both sides are `0`.
  Axioms: Rocq closed; Lean `Xn1_dvd`, `Xn1_dvd_val` use only `[propext, Quot.sound]` (no
  `Classical.choice`); the `Polynomial` bridges report the standard three.
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Ring.GeomSum

namespace TDLean.Spectral.IntPoly

open Polynomial

/-- ORACLE: spectral-theory/IntPoly.v : poly. Coefficients, low degree first. -/
abbrev poly := List ℤ

/-- ORACLE: spectral-theory/IntPoly.v : eval. Horner evaluation. -/
def eval : poly → ℤ → ℤ
  | [], _ => 0
  | c :: p, x => c + x * eval p x

/-- ORACLE: spectral-theory/IntPoly.v : padd. -/
def padd : poly → poly → poly
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: padd p q

/-- ORACLE: spectral-theory/IntPoly.v : eval_add. -/
theorem eval_add (p q : poly) (x : ℤ) : eval (padd p q) x = eval p x + eval q x := by
  induction p generalizing q with
  | nil => simp [padd, eval]
  | cons a p ih =>
    cases q with
    | nil => simp [padd, eval]
    | cons b q => simp only [padd, eval, ih]; ring

/-- ORACLE: spectral-theory/IntPoly.v : pscale. -/
def pscale (c : ℤ) (p : poly) : poly := p.map (c * ·)

/-- ORACLE: spectral-theory/IntPoly.v : eval_scale. -/
theorem eval_scale (c : ℤ) (p : poly) (x : ℤ) : eval (pscale c p) x = c * eval p x := by
  induction p with
  | nil => simp [pscale, eval]
  | cons a p ih =>
    simp only [pscale, List.map_cons, eval] at ih ⊢; rw [ih]; ring

/-- ORACLE: spectral-theory/IntPoly.v : eval_shift. Multiplication by `X`. -/
theorem eval_shift (p : poly) (x : ℤ) : eval (0 :: p) x = x * eval p x := by
  simp [eval]

/-- ORACLE: spectral-theory/IntPoly.v : pmul. -/
def pmul : poly → poly → poly
  | [], _ => []
  | a :: p, q => padd (pscale a q) (0 :: pmul p q)

/-- ORACLE: spectral-theory/IntPoly.v : eval_mul. -/
theorem eval_mul (p q : poly) (x : ℤ) : eval (pmul p q) x = eval p x * eval q x := by
  induction p with
  | nil => simp [pmul, eval]
  | cons a p ih => rw [pmul, eval_add, eval_scale, eval_shift, ih, eval]; ring

/-- ORACLE: spectral-theory/IntPoly.v : pconst. -/
def pconst (c : ℤ) : poly := [c]

/-- ORACLE: spectral-theory/IntPoly.v : eval_const. -/
theorem eval_const (c x : ℤ) : eval (pconst c) x = c := by simp [pconst, eval]

/-- ORACLE: spectral-theory/IntPoly.v : pmonom. `n` zeros then `1`. -/
def pmonom : ℕ → poly
  | 0 => [1]
  | k + 1 => 0 :: pmonom k

/-- ORACLE: spectral-theory/IntPoly.v : eval_monom. -/
theorem eval_monom (n : ℕ) (x : ℤ) : eval (pmonom n) x = x ^ n := by
  induction n with
  | zero => simp [pmonom, eval]
  | succ n ih => rw [pmonom, eval_shift, ih]; ring

/-- ORACLE: spectral-theory/IntPoly.v : Xn1. `X^n - 1`. -/
def Xn1 (n : ℕ) : poly := padd (pmonom n) (pconst (-1))

/-- ORACLE: spectral-theory/IntPoly.v : eval_Xn1. -/
theorem eval_Xn1 (n : ℕ) (x : ℤ) : eval (Xn1 n) x = x ^ n - 1 := by
  rw [Xn1, eval_add, eval_monom, eval_const]; ring

/-- ORACLE: spectral-theory/IntPoly.v : pdivides. Semantic divisibility: an evaluation-level
cofactor at every integer point. -/
def pdivides (p q : poly) : Prop := ∃ r : poly, ∀ x, eval q x = eval p x * eval r x

/-- ORACLE: spectral-theory/IntPoly.v : pdivides_refl. -/
theorem pdivides_refl (p : poly) : pdivides p p :=
  ⟨pconst 1, fun x => by rw [eval_const, mul_one]⟩

/-- ORACLE: spectral-theory/IntPoly.v : pdivides_trans. -/
theorem pdivides_trans (p q r : poly) (hpq : pdivides p q) (hqr : pdivides q r) :
    pdivides p r := by
  obtain ⟨s, hs⟩ := hpq
  obtain ⟨t, ht⟩ := hqr
  exact ⟨pmul s t, fun x => by rw [ht, hs, eval_mul]; ring⟩

/-- ORACLE: spectral-theory/IntPoly.v : geo. `1 + X^m + … + X^{(k-1)m}`. -/
def geo (m : ℕ) : ℕ → poly
  | 0 => []
  | j + 1 => padd (pmonom (m * j)) (geo m j)

/-- ORACLE: spectral-theory/IntPoly.v : geo_telescope. -/
theorem geo_telescope (m k : ℕ) (x : ℤ) :
    (x ^ m - 1) * eval (geo m k) x = x ^ (m * k) - 1 := by
  induction k with
  | zero => simp [geo, eval]
  | succ k ih =>
    rw [geo, eval_add, eval_monom, mul_add, ih, Nat.mul_succ, pow_add]; ring

/-- ORACLE: spectral-theory/IntPoly.v : Xn1_dvd. `X^m - 1` divides `X^n - 1` for `m ∣ n`,
with the explicit cofactor `geo m k`. -/
theorem Xn1_dvd (m n : ℕ) (h : m ∣ n) : pdivides (Xn1 m) (Xn1 n) := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨geo m k, fun x => by rw [eval_Xn1, eval_Xn1, geo_telescope]⟩

/-- ORACLE: spectral-theory/IntPoly.v : Xn1_dvd_val. The integer divisibility
`a^m - 1 ∣ a^n - 1` for `m ∣ n` (mathlib: `dvd_pow_sub_one_of_dvd`). -/
theorem Xn1_dvd_val (m n : ℕ) (a : ℤ) (h : m ∣ n) : a ^ m - 1 ∣ a ^ n - 1 := by
  obtain ⟨r, hr⟩ := Xn1_dvd m n h
  exact ⟨eval r a, by simpa [eval_Xn1] using hr a⟩

/-! ## The bridge to `Polynomial ℤ` -/

/-- The polynomial a coefficient list denotes. -/
noncomputable def toPoly : poly → ℤ[X]
  | [] => 0
  | c :: p => C c + X * toPoly p

/-- Evaluation agreement: Rocq's Horner `eval` is `Polynomial.eval` of `toPoly`. -/
theorem eval_eq_toPoly (p : poly) (x : ℤ) : eval p x = (toPoly p).eval x := by
  induction p with
  | nil => simp [eval, toPoly]
  | cons c p ih => simp [eval, toPoly, ih]

theorem toPoly_padd (p q : poly) : toPoly (padd p q) = toPoly p + toPoly q := by
  induction p generalizing q with
  | nil => simp [padd, toPoly]
  | cons a p ih =>
    cases q with
    | nil => simp [padd, toPoly]
    | cons b q => simp only [padd, toPoly, ih, C_add]; ring

theorem toPoly_pscale (c : ℤ) (p : poly) : toPoly (pscale c p) = C c * toPoly p := by
  induction p with
  | nil => simp [pscale, toPoly]
  | cons a p ih =>
    simp only [pscale, List.map_cons, toPoly, C_mul] at ih ⊢; rw [ih]; ring

theorem toPoly_pmul (p q : poly) : toPoly (pmul p q) = toPoly p * toPoly q := by
  induction p with
  | nil => simp [pmul, toPoly]
  | cons a p ih => rw [pmul, toPoly_padd, toPoly_pscale, toPoly, toPoly, ih]; simp; ring

theorem toPoly_pconst (c : ℤ) : toPoly (pconst c) = C c := by simp [pconst, toPoly]

theorem toPoly_pmonom (n : ℕ) : toPoly (pmonom n) = X ^ n := by
  induction n with
  | zero => simp [pmonom, toPoly]
  | succ n ih => rw [pmonom, toPoly, ih]; simp; ring

theorem toPoly_Xn1 (n : ℕ) : toPoly (Xn1 n) = X ^ n - 1 := by
  rw [Xn1, toPoly_padd, toPoly_pmonom, toPoly_pconst]; simp [sub_eq_add_neg]

theorem toPoly_geo (m k : ℕ) : toPoly (geo m k) = ∑ j ∈ Finset.range k, X ^ (m * j) := by
  induction k with
  | zero => simp [geo, toPoly]
  | succ k ih => rw [geo, toPoly_padd, toPoly_pmonom, ih, Finset.sum_range_succ]; ring

/-- Rocq's semantic equality (agreement of `eval` at every integer) is equality in `ℤ[X]`. -/
theorem toPoly_eq_iff (p q : poly) : toPoly p = toPoly q ↔ ∀ x, eval p x = eval q x := by
  constructor
  · intro h x; rw [eval_eq_toPoly, eval_eq_toPoly, h]
  · intro h; apply Polynomial.funext; intro x; rw [← eval_eq_toPoly, ← eval_eq_toPoly, h]

/-- Every integer polynomial is denoted by some coefficient list. -/
theorem toPoly_surjective : Function.Surjective toPoly := by
  intro f
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨p, rfl⟩ := hf
    obtain ⟨q, rfl⟩ := hg
    exact ⟨padd p q, toPoly_padd p q⟩
  | monomial n a =>
    exact ⟨pscale a (pmonom n), by rw [toPoly_pscale, toPoly_pmonom, C_mul_X_pow_eq_monomial]⟩

/-- Rocq's semantic equality on coefficient lists. -/
def evalSetoid : Setoid poly where
  r p q := ∀ x, eval p x = eval q x
  iseqv := ⟨fun _ _ => rfl, fun h x => (h x).symm, fun h g x => (h x).trans (g x)⟩

/-- Coefficient lists modulo Rocq's semantic equality are exactly `ℤ[X]`. -/
noncomputable def quotEquiv : Quotient evalSetoid ≃ ℤ[X] :=
  Equiv.ofBijective (Quotient.lift toPoly fun p q h => (toPoly_eq_iff p q).2 h)
    ⟨by
      rintro ⟨p⟩ ⟨q⟩ h
      exact Quotient.sound ((toPoly_eq_iff p q).1 h),
     fun f => by
      obtain ⟨p, rfl⟩ := toPoly_surjective f
      exact ⟨⟦p⟧, rfl⟩⟩

/-- Rocq's semantic divisibility is divisibility in `ℤ[X]`. -/
theorem pdivides_iff_dvd (p q : poly) : pdivides p q ↔ toPoly p ∣ toPoly q := by
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨toPoly r, ?_⟩
    rw [← toPoly_pmul, toPoly_eq_iff]
    intro x; rw [hr, eval_mul]
  · rintro ⟨g, hg⟩
    obtain ⟨r, rfl⟩ := toPoly_surjective g
    refine ⟨r, fun x => ?_⟩
    rw [← eval_mul]
    exact (toPoly_eq_iff q (pmul p r)).1 (by rw [toPoly_pmul, hg]) x

/-- `Xn1_dvd` read in `ℤ[X]`: mathlib's `dvd_pow_sub_one_of_dvd`. -/
theorem Xn1_dvd_poly (m n : ℕ) (h : m ∣ n) : (X ^ m - 1 : ℤ[X]) ∣ X ^ n - 1 := by
  have := (pdivides_iff_dvd _ _).1 (Xn1_dvd m n h)
  rwa [toPoly_Xn1, toPoly_Xn1] at this

/-- The Rocq cofactor is the geometric sum `∑_{j<k} X^{mj}`, as in mathlib's
`Commute.mul_geom_sum₂`. -/
theorem Xn1_mul_geo (m k : ℕ) :
    (X ^ m - 1 : ℤ[X]) * ∑ j ∈ Finset.range k, X ^ (m * j) = X ^ (m * k) - 1 := by
  rw [← toPoly_geo, ← toPoly_Xn1, ← toPoly_Xn1, ← toPoly_pmul, toPoly_eq_iff]
  intro x; rw [eval_mul, eval_Xn1, eval_Xn1, geo_telescope]

end TDLean.Spectral.IntPoly
