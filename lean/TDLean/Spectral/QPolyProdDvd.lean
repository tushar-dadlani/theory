/-
  TDLean.Spectral.QPolyProdDvd

  ORACLE: spectral-theory/QPolyProdDvd.v

  WHAT IS PROVED. The toolkit the Rocq file assembles for the cyclotomic product identity, over
  rational coefficient lists (`QPoly.qpoly`, divisibility in the evaluation sense
  `QPolyGcd.qdivides`, coprimality `QPolyCoprime.qcopr`):
  * `qdiv_deg_zero`: `g ∣ r`, `deg g ≥ 1`, `deg r ≤ deg g − 1` force `r = 0` (`qnorm r = []`);
  * `divides_const_copr`: a divisor of a nonzero constant evaluates to a nonzero constant;
  * `qcopr_restrict`, `qcopr_euclid`, `qcopr_mul`: coprimality passes to divisors, gives
    Euclid's lemma, and is preserved by products;
  * `qcopr_qprod`: coprime to every `Φ_d` (`d ∈ l`) ⟹ coprime to `qprod l = ∏_{d∈l} Φ_d`;
  * `qprod_dvd`: for duplicate-free `l` with pairwise coprime `Φ_i`, each dividing `M`,
    `qprod l ∣ M`.
  All 7 Rocq results are ported.

  MATHLIB IDENTIFICATIONS (`QPoly.toPoly : List ℚ → ℚ[X]`, `qdivides ↔ ∣`
  (`QPolyGcd.qdivides_iff_dvd`), `qcopr ↔ IsCoprime` (`QPolyCoprime.qcopr_iff_isCoprime`),
  `qprod l ↦ ∏ cyclotomic d ℚ` (`QProd.toPoly_qprod`)):
  * `qdiv_deg_zero` is `Polynomial.eq_zero_of_dvd_of_natDegree_lt`;
  * `divides_const_copr` is `isUnit_of_dvd_unit` (a nonzero constant is a unit);
  * `qcopr_restrict` is `IsCoprime.of_isCoprime_of_dvd_left`, `qcopr_euclid` is
    `IsCoprime.dvd_of_dvd_mul_left`, `qcopr_mul` is `IsCoprime.mul_right`, `qcopr_qprod` is
    `IsCoprime.prod_right`;
  * `qprod_dvd` is `Finset.prod_dvd_of_coprime` (`qprod_dvd_poly`).

  FINDINGS. All true as stated; nothing vacuous. The pairwise-coprimality hypothesis of
  `qprod_dvd` is always satisfied: distinct cyclotomic polynomials over `ℚ` are coprime
  (mathlib `cyclotomic.isCoprime_rat`; `qcopr_Phi_Phi`). So `qprod_dvd` holds with only
  `NoDup l` and the divisibilities (`qprod_dvd'`). `NoDup l` is necessary
  (`qprod_dvd_needs_nodup`: `Φ₁ ∣ Φ₁` but `Φ₁² ∤ Φ₁`). Specialised to `M = Xⁿ − 1` this is
  wave 9's `QProd.qprod_dvd_X_pow_sub_one` (`qprod_dvd_qXn1`). Rocq "axiom-free"; Lean
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.QProd
import TDLean.Spectral.QPolyCoprime
import TDLean.Spectral.QPolySqfree
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

namespace TDLean.Spectral.QPolyProdDvd

open Polynomial TDLean.Spectral.QPoly TDLean.Spectral.QPolyDeg TDLean.Spectral.QPolyGcd
  TDLean.Spectral.QPolyCoprime TDLean.Spectral.QPolyEmbed TDLean.Spectral.QProd
open TDLean.Spectral.Cyclotomic (Phi)

/-! ## Divisibility and degree -/

/-- ORACLE: spectral-theory/QPolyProdDvd.v : qdiv_deg_zero.
`g ∣ r` with `deg g ≥ 1` and `deg r ≤ deg g − 1` forces `r = 0` (`qnorm r = []`). -/
theorem qdiv_deg_zero (g r : qpoly) (hg1 : 1 ≤ qdeg g) (hdvd : qdivides g r)
    (hdeg : qdegle r (Nat.pred (qdeg g))) : qnorm r = [] := by
  rw [qnorm_eq_nil_iff]
  rw [qdivides_iff_dvd] at hdvd
  rw [qdegle_iff] at hdeg
  rw [qdeg_eq_natDegree, Nat.pred_eq_sub_one] at hdeg
  rw [qdeg_eq_natDegree] at hg1
  exact eq_zero_of_dvd_of_natDegree_lt hdvd (by omega)

/-- ORACLE: spectral-theory/QPolyProdDvd.v : divides_const_copr.
A divisor of a nonzero constant evaluates to a nonzero constant. -/
theorem divides_const_copr (h : qpoly) (c : ℚ) (hc : c ≠ 0) (hdvd : qdivides h (qconst c)) :
    ∃ c0 : ℚ, c0 ≠ 0 ∧ ∀ x, qeval h x = c0 := by
  rw [qdivides_iff_dvd, QPolySqfree.toPoly_qconst] at hdvd
  exact (isUnit_toPoly_iff h).1 (isUnit_of_dvd_unit hdvd (isUnit_C.2 (Ne.isUnit hc)))

/-! ## Coprimality is preserved by products -/

/-- ORACLE: spectral-theory/QPolyProdDvd.v : qcopr_restrict.
Coprimality passes to divisors of the left factor. -/
theorem qcopr_restrict (g A h : qpoly) (hcop : qcopr g A) (hhg : qdivides h g) : qcopr h A :=
  fun d hdh hda => hcop d (qdivides_trans d h g hdh hhg) hda
where
  qdivides_trans (a b c : qpoly) (hab : qdivides a b) (hbc : qdivides b c) : qdivides a c := by
    rw [qdivides_iff_dvd] at *; exact hab.trans hbc

/-- ORACLE: spectral-theory/QPolyProdDvd.v : qcopr_euclid. Euclid's lemma. -/
theorem qcopr_euclid (h A B : qpoly) (hcop : qcopr h A) (hdvd : qdivides h (qmul A B)) :
    qdivides h B := by
  rw [qcopr_iff_isCoprime] at hcop
  rw [qdivides_iff_dvd, toPoly_qmul] at hdvd
  rw [qdivides_iff_dvd]
  exact hcop.dvd_of_dvd_mul_left hdvd

/-- ORACLE: spectral-theory/QPolyProdDvd.v : qcopr_mul. -/
theorem qcopr_mul (g A B : qpoly) (hA : qcopr g A) (hB : qcopr g B) : qcopr g (qmul A B) := by
  rw [qcopr_iff_isCoprime] at *
  rw [toPoly_qmul]
  exact hA.mul_right hB

/-- ORACLE: spectral-theory/QPolyProdDvd.v : qcopr_qprod.
Coprime to every `Φ_d` with `d ∈ l` implies coprime to `∏_{d ∈ l} Φ_d`. -/
theorem qcopr_qprod (g : qpoly) (l : List ℕ) (h : ∀ d ∈ l, qcopr g (emb (Phi d))) :
    qcopr g (qprod l) := by
  induction l with
  | nil =>
    rw [qcopr_iff_isCoprime, toPoly_qprod]
    exact isCoprime_one_right
  | cons a l ih =>
    have hq : qprod (a :: l) = qmul (emb (Phi a)) (qprod l) := rfl
    rw [hq]
    exact qcopr_mul _ _ _ (h a List.mem_cons_self)
      (ih fun d hd => h d (List.mem_cons_of_mem a hd))

/-! ## The product divides -/

/-- ORACLE: spectral-theory/QPolyProdDvd.v : qprod_dvd.
Duplicate-free, pairwise coprime cyclotomic factors each dividing `M`: their product divides
`M`. -/
theorem qprod_dvd (l : List ℕ) (M : qpoly) (hnd : l.Nodup)
    (hdvd : ∀ d ∈ l, qdivides (emb (Phi d)) M)
    (hcop : ∀ i j, i ∈ l → j ∈ l → i ≠ j → qcopr (emb (Phi i)) (emb (Phi j))) :
    qdivides (qprod l) M := by
  induction l with
  | nil => rw [qdivides_iff_dvd, toPoly_qprod]; exact one_dvd _
  | cons a l ih =>
    have hna := (List.nodup_cons.1 hnd).1
    have hpl : qdivides (qprod l) M :=
      ih (List.nodup_cons.1 hnd).2 (fun d hd => hdvd d (List.mem_cons_of_mem a hd))
        fun i j hi hj => hcop i j (List.mem_cons_of_mem a hi) (List.mem_cons_of_mem a hj)
    have hcopr : qcopr (emb (Phi a)) (qprod l) :=
      qcopr_qprod _ l fun d hd => hcop a d List.mem_cons_self (List.mem_cons_of_mem a hd)
        (fun h => hna (h ▸ hd))
    exact qcopr_product_divides _ _ M hcopr (hdvd a List.mem_cons_self) hpl

/-! ## Mathlib form, and the coprimality hypothesis is automatic -/

/-- Distinct cyclotomic polynomials over `ℚ` are coprime (mathlib `cyclotomic.isCoprime_rat`):
the hypothesis `hcop` of `qprod_dvd` always holds. -/
theorem qcopr_Phi_Phi {i j : ℕ} (hij : i ≠ j) : qcopr (emb (Phi i)) (emb (Phi j)) := by
  rw [qcopr_iff_isCoprime, toPoly_emb_Phi, toPoly_emb_Phi]
  exact cyclotomic.isCoprime_rat hij

/-- `qprod_dvd` without the coprimality hypothesis. -/
theorem qprod_dvd' (l : List ℕ) (M : qpoly) (hnd : l.Nodup)
    (hdvd : ∀ d ∈ l, qdivides (emb (Phi d)) M) : qdivides (qprod l) M :=
  qprod_dvd l M hnd hdvd fun _ _ _ _ hij => qcopr_Phi_Phi hij

/-- `qprod_dvd` in `ℚ[X]`: mathlib's `Finset.prod_dvd_of_coprime` for the pairwise coprime
family `d ↦ cyclotomic d ℚ`. -/
theorem qprod_dvd_poly (l : List ℕ) (M : ℚ[X]) (hnd : l.Nodup)
    (hdvd : ∀ d ∈ l, cyclotomic d ℚ ∣ M) : toPoly (qprod l) ∣ M := by
  rw [toPoly_qprod_finset l hnd]
  refine Finset.prod_dvd_of_coprime (fun i _ j _ hij => cyclotomic.isCoprime_rat hij)
    fun d hd => hdvd d (List.mem_toFinset.1 hd)

/-- `NoDup l` is necessary in `qprod_dvd`: `Φ₁ ∣ Φ₁`, the coprimality hypothesis is empty for
`l = [1, 1]`, yet `Φ₁² ∤ Φ₁`. -/
theorem qprod_dvd_needs_nodup :
    (∀ d ∈ [1, 1], qdivides (emb (Phi d)) (qprod [1])) ∧
      (∀ i j, i ∈ [1, 1] → j ∈ [1, 1] → i ≠ j → qcopr (emb (Phi i)) (emb (Phi j))) ∧
      ¬ qdivides (qprod [1, 1]) (qprod [1]) := by
  refine ⟨fun d hd => ?_, fun i j hi hj hij => ?_, qdivides_qprod_incl_needs_nodup⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hd
    subst hd; exact qdivides_qprod_in 1 [1] List.mem_cons_self
  · simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hi hj
    exact absurd (hi.trans hj.symm) hij

/-- The cyclotomic application: for `n ≥ 1` and a duplicate-free list of divisors of `n`,
`qprod l ∣ Xⁿ − 1` (as Rocq lists, `QPoly.qXn1 n`): wave 9's
`QProd.qprod_dvd_X_pow_sub_one` (mathlib `prod_cyclotomic_eq_X_pow_sub_one`). -/
theorem qprod_dvd_qXn1 (n : ℕ) (hn : 0 < n) (l : List ℕ) (hl : l.Nodup)
    (hdiv : ∀ d ∈ l, d ∣ n) : qdivides (qprod l) (qXn1 n) := by
  rw [qdivides_iff_dvd, toPoly_qXn1]
  exact qprod_dvd_X_pow_sub_one n hn l hl hdiv

end TDLean.Spectral.QPolyProdDvd
