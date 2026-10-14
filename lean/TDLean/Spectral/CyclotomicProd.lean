/-
  TDLean.Spectral.CyclotomicProd

  ORACLE: spectral-theory/CyclotomicProd.v

  WHAT IS PROVED. The cyclotomic product identity `∏_{d ∣ n} Φ_d = Xⁿ − 1` (`n ≥ 1`), over
  rational coefficient lists in the evaluation sense (`cyclotomic_prod`), its integer form
  `Xⁿ − 1 = Φₙ · Dprod n` at every `a : ℤ` (`cyclotomic_prod_Z`, with
  `Dprod n = ∏_{d ∣ n, d < n} Φ_d`), and the consequence `Φₙ(a) ∣ aⁿ − 1` (`Phi_dvd_Xn1`,
  `Phi_dvd_pow`). Along the way: evaluation-congruence lemmas for `qdivides`/`qsqfree`
  (`qdivides_ext_r/_l`, `qsqfree_ext`), symmetry of `qcopr`, monic facts (`qmonic_qnorm_nz`,
  `qmonic_qdeg`, `emb_monic`, `Dprod_monic`), divisor-list membership (`in_divisors_iff`,
  `in_properdivs_iff`, `divisors_incl_properdivs`, `properdivs_nodup`), the transfer of
  `Dprod` through `emb` (`qcoeff_emb`, `emb_degle`, `emb_Dprod`), the defining division of
  `Φ_{m+2}` (`Phi_eq`), and `Φ_d ∣ X^d − 1` given the identity at `d` (`Phi_dvd_own`).
  All 21 Rocq results and the definition `Dprod` are ported.

  MATHLIB IDENTIFICATIONS (`Cyclotomic.toPoly_Phi : toPoly (Phi n) = cyclotomic n ℤ`,
  `QProd.toPoly_qprod`, `QPolyGcd.qdivides_iff_dvd`).
  * `toPoly_Dprod`: `Dprod n` denotes `∏_{d ∈ n.properDivisors} cyclotomic d ℤ`.
  * `cyclotomic_prod` is mathlib's `Polynomial.prod_cyclotomic_eq_X_pow_sub_one` over `ℚ`
    (`cyclotomic_prod_poly`); the Rocq strong induction (squarefreeness of `Xⁿ − 1`, pairwise
    coprimality, monic division with zero remainder) is replaced by that theorem.
  * `cyclotomic_prod_Z` evaluates `cyclotomic_prod_Z_poly`:
    `Xⁿ − 1 = cyclotomic n ℤ · ∏_{d ∈ n.properDivisors} cyclotomic d ℤ` in `ℤ[X]` (mathlib's
    product identity split by `Nat.cons_self_properDivisors`).
  * `Phi_dvd_pow` is `Polynomial.eval_dvd` applied to mathlib's
    `Polynomial.cyclotomic.dvd_X_pow_sub_one`.
  * `in_properdivs_iff` restates `Nat.mem_properDivisors` for the list `properdivs`
    (`Cyclotomic.properdivs_toFinset`).

  FINDINGS. All true as stated; nothing vacuous. The hypothesis `1 ≤ n` is necessary for
  `cyclotomic_prod` and `cyclotomic_prod_Z` (at `n = 0` the left side is `X⁰ − 1 = 0`, the
  right side `1`: `cyclotomic_prod_zero_false`) but not for `Phi_dvd_Xn1`/`Phi_dvd_pow`
  (`Phi_dvd_pow'`, all `n`, since `Φ₀ = 1`). `Phi_dvd_own`'s hypothesis is the identity at `d`,
  now a theorem, so it holds unconditionally for `d ≥ 1` (`Phi_dvd_own'`). Rocq
  "axiom-free"; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.QPolyProdDvd
import TDLean.Spectral.QPolyTransfer
import TDLean.Spectral.QPolySqfree
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

namespace TDLean.Spectral.CyclotomicProd

open Polynomial TDLean.Spectral.QPoly TDLean.Spectral.QPolyDeg TDLean.Spectral.QPolyGcd
  TDLean.Spectral.QPolyCoprime TDLean.Spectral.QPolyEmbed TDLean.Spectral.QProd
  TDLean.Spectral.QPolySqfree TDLean.Spectral.Totient
open TDLean.Spectral.IntPoly (poly eval pmul Xn1 eval_mul eval_Xn1)
open TDLean.Spectral.PolyDiv (coeff degle monic)
open TDLean.Spectral.PolyDivComp (pdivmod)
open TDLean.Spectral.Cyclotomic (Phi properdivs)

/-- ORACLE (definition): spectral-theory/CyclotomicProd.v : Dprod.
`Dprod n = ∏_{d ∣ n, d < n} Φ_d` as an integer coefficient list. -/
def Dprod (n : ℕ) : poly :=
  (properdivs n).foldr (fun d acc => pmul (Phi d) acc) [1]

/-- `Dprod n` denotes `∏_{d ∈ n.properDivisors} cyclotomic d ℤ`. -/
theorem toPoly_Dprod (n : ℕ) :
    IntPoly.toPoly (Dprod n) = ∏ d ∈ n.properDivisors, cyclotomic d ℤ := by
  rw [Dprod, Cyclotomic.toPoly_fold, ← Cyclotomic.properdivs_toFinset,
    List.prod_toFinset _ (Cyclotomic.properdivs_nodup n)]
  congr 1
  exact List.map_congr_left fun d _ => Cyclotomic.toPoly_Phi d

/-! ## Evaluation congruence and monic helpers -/

/-- ORACLE: spectral-theory/CyclotomicProd.v : qdivides_ext_r. -/
theorem qdivides_ext_r (p q1 q2 : qpoly) (H : ∀ x, qeval q1 x = qeval q2 x)
    (h : qdivides p q1) : qdivides p q2 := by
  obtain ⟨r, hr⟩ := h; exact ⟨r, fun x => by rw [← H]; exact hr x⟩

/-- ORACLE: spectral-theory/CyclotomicProd.v : qdivides_ext_l. -/
theorem qdivides_ext_l (p1 p2 q : qpoly) (H : ∀ x, qeval p1 x = qeval p2 x)
    (h : qdivides p1 q) : qdivides p2 q := by
  obtain ⟨r, hr⟩ := h; exact ⟨r, fun x => by rw [hr, H]⟩

/-- ORACLE: spectral-theory/CyclotomicProd.v : qsqfree_ext. -/
theorem qsqfree_ext (M1 M2 : qpoly) (H : ∀ x, qeval M1 x = qeval M2 x) (hM : qsqfree M1) :
    qsqfree M2 := fun h hd => hM h (qdivides_ext_r _ _ _ (fun x => (H x).symm) hd)

/-- ORACLE: spectral-theory/CyclotomicProd.v : qcopr_sym. -/
theorem qcopr_sym (A B : qpoly) (h : qcopr A B) : qcopr B A := fun d hb ha => h d ha hb

/-- ORACLE: spectral-theory/CyclotomicProd.v : qmonic_qnorm_nz. -/
theorem qmonic_qnorm_nz (g : qpoly) (d : ℕ) (h : qmonic g d) : qnorm g ≠ [] := by
  intro hz
  have := qnorm_all_zero g hz d
  rw [h.1] at this; exact one_ne_zero this

/-- ORACLE: spectral-theory/CyclotomicProd.v : qmonic_qdeg. -/
theorem qmonic_qdeg (g : qpoly) (d : ℕ) (h : qmonic g d) : qdeg g = d := by
  have h1 : qdeg g ≤ d := qdegle_qdeg g d h.2
  have h2 : d ≤ qdeg g := by
    by_contra hlt
    have := qdegle_above g d (by omega)
    rw [h.1] at this; exact one_ne_zero this
  omega

/-! ## Divisor lists -/

/-- ORACLE: spectral-theory/CyclotomicProd.v : in_divisors_iff. -/
theorem in_divisors_iff (m d : ℕ) : d ∈ divisors m ↔ d ∣ m ∧ 1 ≤ d ∧ d ≤ m := by
  rw [mem_divisors]
  constructor
  · rintro ⟨h, hm⟩
    exact ⟨h, Nat.pos_of_dvd_of_pos h (by omega), Nat.le_of_dvd (by omega) h⟩
  · rintro ⟨h, h1, h2⟩; exact ⟨h, by omega⟩

/-- ORACLE: spectral-theory/CyclotomicProd.v : in_properdivs_iff. -/
theorem in_properdivs_iff (m d : ℕ) : d ∈ properdivs m ↔ d ∣ m ∧ 1 ≤ d ∧ d < m := by
  rw [Cyclotomic.mem_properdivs]
  constructor
  · rintro ⟨h, hm, hlt⟩; exact ⟨h, Nat.pos_of_dvd_of_pos h (by omega), hlt⟩
  · rintro ⟨h, h1, h2⟩; exact ⟨h, by omega, h2⟩

/-- ORACLE: spectral-theory/CyclotomicProd.v : divisors_incl_properdivs. -/
theorem divisors_incl_properdivs (g i : ℕ) (hgi : g ∣ i) (hlt : g < i) :
    divisors g ⊆ properdivs i := by
  intro d hd
  obtain ⟨hdg, h1, h2⟩ := (in_divisors_iff g d).1 hd
  exact (in_properdivs_iff i d).2 ⟨hdg.trans hgi, h1, by omega⟩

/-- ORACLE: spectral-theory/CyclotomicProd.v : properdivs_nodup. -/
theorem properdivs_nodup (n : ℕ) : (properdivs n).Nodup := Cyclotomic.properdivs_nodup n

/-! ## `emb` transfers for `Dprod` -/

/-- ORACLE: spectral-theory/CyclotomicProd.v : qcoeff_emb. -/
theorem qcoeff_emb (p : poly) (i : ℕ) : qcoeff (emb p) i = Z2Qc (coeff p i) := by
  unfold qcoeff PolyDiv.coeff emb
  rw [← Z2Qc_0, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases p[i]? <;> rfl

/-- ORACLE: spectral-theory/CyclotomicProd.v : emb_degle. -/
theorem emb_degle (p : poly) (k : ℕ) (h : degle p k) : qdegle (emb p) k := fun i hi => by
  rw [qcoeff_emb, h i hi, Z2Qc_0]

/-- ORACLE: spectral-theory/CyclotomicProd.v : emb_monic. -/
theorem emb_monic (p : poly) (d : ℕ) (h : monic p d) : qmonic (emb p) d :=
  ⟨by rw [qcoeff_emb, h.1, Z2Qc_1], emb_degle p d h.2⟩

/-- ORACLE: spectral-theory/CyclotomicProd.v : emb_Dprod. -/
theorem emb_Dprod (n : ℕ) (x : ℚ) : qeval (emb (Dprod n)) x = qeval (qprod (properdivs n)) x := by
  unfold Dprod
  induction properdivs n with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldr_cons, emb_pmul, qeval_mul, ih, qeval_qprod_cons]

/-- ORACLE: spectral-theory/CyclotomicProd.v : Dprod_monic. -/
theorem Dprod_monic (n : ℕ) (hn : 1 ≤ n) : monic (Dprod n) (n - phi n) := by
  rw [← Cyclotomic.sum_properdivs_phi n hn, ← Cyclotomic.fold_phi_sum]
  exact Cyclotomic.monic_fold_pmul _ fun d hd =>
    Cyclotomic.cyclotomic_monic d (Cyclotomic.properdivs_ge1 n d hd)

/-- ORACLE: spectral-theory/CyclotomicProd.v : Phi_eq.
`Φ_{m+2}` is the quotient of `X^{m+2} − 1` by `Dprod (m+2)`. -/
theorem Phi_eq (m : ℕ) :
    Phi (m + 2) = (pdivmod (m + 2) (Xn1 (m + 2)) (Dprod (m + 2)) (m + 2 - phi (m + 2))).1 :=
  Cyclotomic.Phi_SS m

/-- ORACLE: spectral-theory/CyclotomicProd.v : Phi_dvd_own.
`Φ_d ∣ X^d − 1`, given the product identity at `d`. -/
theorem Phi_dvd_own (d : ℕ) (hd : 1 ≤ d)
    (Hid : ∀ x, qeval (qXn1 d) x = qeval (qprod (divisors d)) x) :
    qdivides (emb (Phi d)) (qXn1 d) :=
  qdivides_ext_r _ _ _ (fun y => (Hid y).symm)
    (qdivides_qprod_in d _ ((in_divisors_iff d d).2 ⟨dvd_rfl, hd, le_rfl⟩))

/-! ## The product identity -/

/-- **`∏_{d ∣ n} Φ_d = Xⁿ − 1` in `ℚ[X]`**, as the denotation of the Rocq lists
(mathlib `prod_cyclotomic_eq_X_pow_sub_one`). -/
theorem cyclotomic_prod_poly (n : ℕ) (hn : 1 ≤ n) :
    QPoly.toPoly (qprod (divisors n)) = QPoly.toPoly (qXn1 n) := by
  rw [toPoly_qprod_finset _ (divisors_nodup n), divisors_toFinset, toPoly_qXn1,
    prod_cyclotomic_eq_X_pow_sub_one (by omega)]

/-- ORACLE: spectral-theory/CyclotomicProd.v : cyclotomic_prod.
`∏_{d ∣ n} Φ_d = Xⁿ − 1` over `ℚ` (evaluation form), `n ≥ 1`. -/
theorem cyclotomic_prod (n : ℕ) (hn : 1 ≤ n) (x : ℚ) :
    qeval (qXn1 n) x = qeval (qprod (divisors n)) x := by
  rw [qeval_eq_eval, qeval_eq_eval, cyclotomic_prod_poly n hn]

/-- `1 ≤ n` is needed in `cyclotomic_prod`: at `n = 0`, `X⁰ − 1 = 0` but the empty product
is `1`. -/
theorem cyclotomic_prod_zero_false :
    ¬ ∀ x, qeval (qXn1 0) x = qeval (qprod (divisors 0)) x := by
  intro h
  have := h 0
  rw [qeval_Xn1] at this
  simp [divisors, qeval_qprod_nil] at this

/-- Beyond Rocq: `Phi_dvd_own` without its hypothesis (it is `cyclotomic_prod`). -/
theorem Phi_dvd_own' (d : ℕ) (hd : 1 ≤ d) : qdivides (emb (Phi d)) (qXn1 d) :=
  Phi_dvd_own d hd (cyclotomic_prod d hd)

/-! ## Consequences over `ℤ` -/

/-- `Xⁿ − 1 = Φₙ · ∏_{d ∣ n, d < n} Φ_d` in `ℤ[X]` (`n ≥ 1`). -/
theorem cyclotomic_prod_Z_poly (n : ℕ) (hn : 1 ≤ n) :
    IntPoly.toPoly (Xn1 n) = IntPoly.toPoly (Phi n) * IntPoly.toPoly (Dprod n) := by
  rw [IntPoly.toPoly_Xn1, Cyclotomic.toPoly_Phi, toPoly_Dprod,
    ← prod_cyclotomic_eq_X_pow_sub_one (by omega : 0 < n), ← Nat.cons_self_properDivisors
      (by omega), Finset.prod_cons]

/-- ORACLE: spectral-theory/CyclotomicProd.v : cyclotomic_prod_Z.
`aⁿ − 1 = Φₙ(a) · Dprod n (a)` for every integer `a`, `n ≥ 1`. -/
theorem cyclotomic_prod_Z (n : ℕ) (hn : 1 ≤ n) (a : ℤ) :
    eval (Xn1 n) a = eval (Phi n) a * eval (Dprod n) a := by
  rw [IntPoly.eval_eq_toPoly, IntPoly.eval_eq_toPoly, IntPoly.eval_eq_toPoly,
    cyclotomic_prod_Z_poly n hn, Polynomial.eval_mul]

/-- ORACLE: spectral-theory/CyclotomicProd.v : Phi_dvd_Xn1. -/
theorem Phi_dvd_Xn1 (n : ℕ) (hn : 1 ≤ n) (a : ℤ) : eval (Phi n) a ∣ eval (Xn1 n) a :=
  ⟨eval (Dprod n) a, cyclotomic_prod_Z n hn a⟩

/-- ORACLE: spectral-theory/CyclotomicProd.v : Phi_dvd_pow. `Φₙ(a) ∣ aⁿ − 1`. -/
theorem Phi_dvd_pow (n : ℕ) (hn : 1 ≤ n) (a : ℤ) : eval (Phi n) a ∣ a ^ n - 1 := by
  rw [← eval_Xn1]; exact Phi_dvd_Xn1 n hn a

/-- `Phi_dvd_pow` for every `n` (`Φ₀ = 1`), as mathlib's `cyclotomic.dvd_X_pow_sub_one`
evaluated at `a` (`Polynomial.eval_dvd`). -/
theorem Phi_dvd_pow' (n : ℕ) (a : ℤ) : eval (Phi n) a ∣ a ^ n - 1 := by
  have h := Polynomial.eval_dvd (x := a) (cyclotomic.dvd_X_pow_sub_one n ℤ)
  rw [IntPoly.eval_eq_toPoly, Cyclotomic.toPoly_Phi]
  simpa using h

end TDLean.Spectral.CyclotomicProd
