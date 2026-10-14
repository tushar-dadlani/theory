/-
  TDLean.Spectral.QPolyQuot

  ORACLE: spectral-theory/QPolyQuot.v

  WHAT IS PROVED. In the cyclotomic quotient `ℚ[x]/(Φ_N)` (`N ≥ 1`), presented as the setoid
  `req a b := Φ_N ∣ a − b` on coefficient lists, the class `ζ` of `x` (`zeta`) satisfies
  `ζ^N = 1` (`zeta_pow_N`), `ζ^m − 1` is a unit for `0 < m < N` (`zeta_pow_sub_unit`),
  `ζ^m ≠ 1` for `0 < m < N` (`zeta_primitive`), `ζ^{N−1}·ζ = 1` (`wc_w_1`), and `1 ≠ 0`
  (`one_neq_zero_R`). Ingredients: `Φ_N ∣ X^N − 1` (`PhiN_dvd_XN`), `X^N − 1 = Φ_N·D_N`
  (`XN_factor`, `D_N = ∏_{d ∣ N, d < N} Φ_d`), `Φ_N` and `D_N` coprime because `X^N − 1` is
  squarefree (`copr_Phi_D`), `X^{gcd(m,N)} − 1 ∣ D_N` (`Xgcd_dvd_D`), so `Φ_N` and `X^m − 1`
  are coprime (`copr_Phi_Xm`); plus helpers. All 20 Rocq results (and the definitions
  `PhiN`, `DN`, `req`, `zeta`, `rpow`, `wc`) are ported. As in Rocq, nothing here uses the
  irreducibility of `Φ_N`.

  MATHLIB IDENTIFICATIONS.
  * `toPoly_PhiN : toPoly (PhiN N) = cyclotomic N ℚ`, `toPoly_DN : toPoly (DN N) =
    ∏_{d ∈ N.properDivisors} cyclotomic d ℚ`, `toPoly_zeta = X`, `toPoly_rpow`.
  * `req_iff_mk_eq`: `req N a b ↔ AdjoinRoot.mk (cyclotomic N ℚ) a = AdjoinRoot.mk _ b`, i.e.
    the Rocq setoid is mathlib's `AdjoinRoot (cyclotomic N ℚ)`; `zeta` is
    `AdjoinRoot.root (cyclotomic N ℚ)` (`mk_zeta`).
  * Headline: `isPrimitiveRoot_root : IsPrimitiveRoot (AdjoinRoot.root (cyclotomic N ℚ)) N`,
    assembled from the Rocq results `zeta_pow_N`, `zeta_primitive` through the bridge (again
    without irreducibility); `isUnit_root_pow_sub_one` for `zeta_pow_sub_unit`;
    `nontrivial_adjoinRoot` for `one_neq_zero_R`.

  FINDINGS. All true as stated; nothing vacuous. The section hypothesis `1 ≤ N` is used
  (at `N = 0`, `Φ_0 = 1` and the quotient is trivial). `gcd_proper`'s conclusion is plain
  ℕ arithmetic. Rocq "axiom-free"; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CyclotomicProd
import TDLean.Spectral.QPolyCoprime
import TDLean.Spectral.QPolyRoot
import TDLean.Spectral.QPolyMul
import TDLean.Spectral.QProd
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

namespace TDLean.Spectral.QPolyQuot

open Polynomial
open TDLean.Spectral.QPoly (qpoly qeval qsub qmul qneg qmonom qXn1 qeval_mul qeval_sub
  qeval_neg qeval_monom qeval_Xn1 toPoly qeval_eq_eval toPoly_qsub toPoly_qmul toPoly_qmonom
  toPoly_qXn1 qdegle)
open TDLean.Spectral.QPolyDeg (qnorm qdeg)
open TDLean.Spectral.QPolyGcd (qdivides qdivides_iff_dvd)
open TDLean.Spectral.QPolyCoprime (qcopr coprime_bezout)
open TDLean.Spectral.QPolyEmbed (emb)
open TDLean.Spectral.QPolySqfree (qsqfree_mul_copr qsqfree_Xn1 qdivides_trans
  divides_const_deg0)
open TDLean.Spectral.QPolyRoot (qc_one_neq_zero)
open TDLean.Spectral.QPolyTransfer (qeval_ext_Z qdiv_gcd)
open TDLean.Spectral.QProd (qprod qdivides_qprod_incl toPoly_emb_Phi)
open TDLean.Spectral.Cyclotomic (Phi cyclotomic_monic phi_ge_1)
open TDLean.Spectral.Totient (phi divisors divisors_nodup)
open TDLean.Spectral.CyclotomicProd (Dprod Dprod_monic emb_monic qmonic_qnorm_nz qmonic_qdeg
  Phi_dvd_own cyclotomic_prod cyclotomic_prod_Z qdivides_ext_l qdivides_ext_r qsqfree_ext
  divisors_incl_properdivs properdivs_nodup emb_Dprod)

section CycloRoot

variable (N : ℕ)

/-- ORACLE (definition): spectral-theory/QPolyQuot.v : PhiN. `Φ_N` over `ℚ`. -/
def PhiN : qpoly := emb (Phi N)

/-- ORACLE (definition): spectral-theory/QPolyQuot.v : DN. `D_N = ∏_{d ∣ N, d < N} Φ_d`. -/
def DN : qpoly := emb (Dprod N)

/-- ORACLE (definition): spectral-theory/QPolyQuot.v : req. The quotient equality
`Φ_N ∣ a − b`. -/
def req (a b : qpoly) : Prop := qdivides (PhiN N) (qsub a b)

/-- ORACLE (definition): spectral-theory/QPolyQuot.v : zeta. The class of `x`. -/
def zeta : qpoly := qmonom 1

/-- ORACLE (definition): spectral-theory/QPolyQuot.v : rpow. Powers by repeated `qmul`. -/
def rpow (a : qpoly) : ℕ → qpoly
  | 0 => [1]
  | k + 1 => qmul a (rpow a k)

/-- ORACLE: spectral-theory/QPolyQuot.v : qeval_rpow_zeta. -/
theorem qeval_rpow_zeta (m : ℕ) (x : ℚ) : qeval (rpow zeta m) x = x ^ m := by
  induction m with
  | zero => simp [rpow, qeval]
  | succ m ih => rw [rpow, qeval_mul, ih, zeta, qeval_monom]; ring

/-- ORACLE: spectral-theory/QPolyQuot.v : qeval_one. -/
theorem qeval_one (x : ℚ) : qeval [1] x = 1 := by simp [qeval]

/-- ORACLE: spectral-theory/QPolyQuot.v : qeval_zsub1. -/
theorem qeval_zsub1 (m : ℕ) (x : ℚ) : qeval (qsub (rpow zeta m) [1]) x = x ^ m - 1 := by
  rw [qeval_sub, qeval_rpow_zeta, qeval_one]

/-- ORACLE: spectral-theory/QPolyQuot.v : dvd_mul_l. -/
theorem dvd_mul_l (a s : qpoly) (h : qdivides (PhiN N) s) : qdivides (PhiN N) (qmul a s) := by
  obtain ⟨r, hr⟩ := h
  exact ⟨qmul a r, fun x => by rw [qeval_mul, qeval_mul, hr]; ring⟩

/-- ORACLE: spectral-theory/QPolyQuot.v : dvd_sub. -/
theorem dvd_sub (a b : qpoly) (ha : qdivides (PhiN N) a) (hb : qdivides (PhiN N) b) :
    qdivides (PhiN N) (qsub a b) := by
  obtain ⟨ra, hra⟩ := ha
  obtain ⟨rb, hrb⟩ := hb
  exact ⟨qsub ra rb, fun x => by rw [qeval_sub, qeval_sub, hra, hrb]; ring⟩

variable {N}
variable (HN1 : 1 ≤ N)
include HN1

/-! ## Monic / nonzero facts -/

/-- ORACLE: spectral-theory/QPolyQuot.v : PhiN_monic. -/
theorem PhiN_monic : QPoly.qmonic (PhiN N) (phi N) := emb_monic _ _ (cyclotomic_monic N HN1)

/-- ORACLE: spectral-theory/QPolyQuot.v : DN_monic. -/
theorem DN_monic : QPoly.qmonic (DN N) (N - phi N) := emb_monic _ _ (Dprod_monic N HN1)

/-- ORACLE: spectral-theory/QPolyQuot.v : PhiN_nz. -/
theorem PhiN_nz : qnorm (PhiN N) ≠ [] := qmonic_qnorm_nz _ _ (PhiN_monic HN1)

/-- ORACLE: spectral-theory/QPolyQuot.v : DN_nz. -/
theorem DN_nz : qnorm (DN N) ≠ [] := qmonic_qnorm_nz _ _ (DN_monic HN1)

/-! ## The five facts -/

/-- ORACLE: spectral-theory/QPolyQuot.v : PhiN_dvd_XN. `Φ_N ∣ X^N − 1`. -/
theorem PhiN_dvd_XN : qdivides (PhiN N) (qXn1 N) := Phi_dvd_own N HN1 (cyclotomic_prod N HN1)

/-- ORACLE: spectral-theory/QPolyQuot.v : XN_factor. `X^N − 1 = Φ_N · D_N` (as functions). -/
theorem XN_factor (x : ℚ) : qeval (qXn1 N) x = qeval (qmul (PhiN N) (DN N)) x := by
  rw [qeval_eq_eval, qeval_eq_eval, toPoly_qmul, PhiN, DN, toPoly_qXn1, toPoly_emb_Phi,
    QPolyEmbed.toPoly_emb, CyclotomicProd.toPoly_Dprod, Polynomial.map_prod]
  simp only [map_cyclotomic_int]
  rw [← prod_cyclotomic_eq_X_pow_sub_one (by omega : 0 < N), ← Nat.cons_self_properDivisors
    (by omega), Finset.prod_cons]

/-- ORACLE: spectral-theory/QPolyQuot.v : copr_Phi_D. `Φ_N`, `D_N` coprime. -/
theorem copr_Phi_D : qcopr (PhiN N) (DN N) :=
  qsqfree_mul_copr _ _ (qsqfree_ext _ _ (XN_factor HN1) (qsqfree_Xn1 N HN1)) (PhiN_nz HN1)
    (DN_nz HN1)

omit HN1 in
/-- ORACLE: spectral-theory/QPolyQuot.v : gcd_proper. -/
theorem gcd_proper (m : ℕ) (hm : 0 < m ∧ m < N) :
    1 ≤ Nat.gcd m N ∧ Nat.gcd m N ∣ N ∧ Nat.gcd m N < N := by
  have hg : 0 < Nat.gcd m N := Nat.gcd_pos_of_pos_left _ hm.1
  exact ⟨hg, Nat.gcd_dvd_right _ _, lt_of_le_of_lt (Nat.le_of_dvd hm.1 (Nat.gcd_dvd_left _ _))
    hm.2⟩

omit HN1 in
/-- ORACLE: spectral-theory/QPolyQuot.v : Xgcd_dvd_D. `X^{gcd(m,N)} − 1 ∣ D_N`. -/
theorem Xgcd_dvd_D (m : ℕ) (hm : 0 < m ∧ m < N) : qdivides (qXn1 (Nat.gcd m N)) (DN N) := by
  obtain ⟨hg1, hgN, hglt⟩ := gcd_proper m hm
  refine qdivides_ext_l (qprod (divisors (Nat.gcd m N))) _ _
    (fun x => (cyclotomic_prod _ hg1 x).symm) ?_
  refine qdivides_ext_r _ (qprod (Cyclotomic.properdivs N)) _ (fun x => (emb_Dprod N x).symm) ?_
  exact qdivides_qprod_incl _ _ (divisors_incl_properdivs _ _ hgN hglt) (divisors_nodup _)
    (properdivs_nodup N)

/-- ORACLE: spectral-theory/QPolyQuot.v : copr_Phi_Xm. `Φ_N`, `X^m − 1` coprime, `0 < m < N`. -/
theorem copr_Phi_Xm (m : ℕ) (hm : 0 < m ∧ m < N) : qcopr (PhiN N) (qXn1 m) := by
  intro d hdPhi hdXm
  have hdXN : qdivides d (qXn1 N) := qdivides_trans _ _ _ hdPhi (PhiN_dvd_XN HN1)
  have hdG : qdivides d (qXn1 (Nat.gcd m N)) := qdiv_gcd d m N hdXm hdXN
  exact copr_Phi_D HN1 d hdPhi (qdivides_trans _ _ _ hdG (Xgcd_dvd_D m hm))

/-! ## The deliverables -/

/-- ORACLE: spectral-theory/QPolyQuot.v : zeta_pow_N. `ζ^N = 1`. -/
theorem zeta_pow_N : req N (rpow zeta N) [1] :=
  qdivides_ext_r _ _ _ (fun x => by rw [qeval_Xn1, qeval_zsub1]) (PhiN_dvd_XN HN1)

/-- ORACLE: spectral-theory/QPolyQuot.v : zeta_pow_sub_unit. `ζ^m − 1` is a unit, `0 < m < N`. -/
theorem zeta_pow_sub_unit (m : ℕ) (hm : 0 < m ∧ m < N) :
    ∃ u, req N (qmul u (qsub (rpow zeta m) [1])) [1] := by
  obtain ⟨u, v, huv⟩ := coprime_bezout _ _ (copr_Phi_Xm HN1 m hm)
  refine ⟨v, qneg u, fun x => ?_⟩
  have h := huv x
  rw [qeval_Xn1] at h
  rw [qeval_sub, qeval_mul, qeval_zsub1, qeval_one, qeval_neg]
  linear_combination h

/-- ORACLE: spectral-theory/QPolyQuot.v : one_neq_zero_R. `1 ≠ 0` in the quotient. -/
theorem one_neq_zero_R : ¬ qdivides (PhiN N) [1] := by
  intro h
  have hdeg0 : qdegle (PhiN N) 0 := divides_const_deg0 _ 1 qc_one_neq_zero h
  have hle := QPolyDeg.qdegle_qdeg _ 0 hdeg0
  rw [qmonic_qdeg _ _ (PhiN_monic HN1)] at hle
  have := phi_ge_1 N HN1
  omega

/-- ORACLE: spectral-theory/QPolyQuot.v : zeta_primitive. `ζ^m ≠ 1` for `0 < m < N`. -/
theorem zeta_primitive (m : ℕ) (hm : 0 < m ∧ m < N) : ¬ req N (rpow zeta m) [1] := by
  intro hdvd
  obtain ⟨u, hu⟩ := zeta_pow_sub_unit HN1 m hm
  apply one_neq_zero_R HN1
  refine qdivides_ext_r _ (qsub (qmul u (qsub (rpow zeta m) [1]))
    (qsub (qmul u (qsub (rpow zeta m) [1])) [1])) _ (fun x => ?_) ?_
  · rw [qeval_sub, qeval_sub, qeval_one]; ring
  · exact dvd_sub N _ _ (dvd_mul_l N _ _ hdvd) hu

omit HN1 in
/-- ORACLE (definition): spectral-theory/QPolyQuot.v : wc. The inverse root `ζ^{N−1}`. -/
def wc (N : ℕ) : qpoly := rpow zeta (N - 1)

/-- ORACLE: spectral-theory/QPolyQuot.v : wc_w_1. `ζ^{N−1} · ζ = 1`. -/
theorem wc_w_1 : req N (qmul (wc N) zeta) [1] := by
  refine qdivides_ext_r _ (qXn1 N) _ (fun x => ?_) (PhiN_dvd_XN HN1)
  rw [qeval_Xn1, qeval_sub, qeval_mul, wc, qeval_rpow_zeta, qeval_one, zeta, qeval_monom,
    pow_one, ← pow_succ, Nat.sub_add_cancel HN1]

end CycloRoot

/-! ## Mathlib identifications: the quotient is `AdjoinRoot (cyclotomic N ℚ)` -/

theorem toPoly_PhiN (N : ℕ) : toPoly (PhiN N) = cyclotomic N ℚ := toPoly_emb_Phi N

theorem toPoly_DN (N : ℕ) : toPoly (DN N) = ∏ d ∈ N.properDivisors, cyclotomic d ℚ := by
  rw [DN, QPolyEmbed.toPoly_emb, CyclotomicProd.toPoly_Dprod, Polynomial.map_prod]
  simp only [map_cyclotomic_int]

theorem toPoly_zeta : toPoly zeta = X := by rw [zeta, toPoly_qmonom, pow_one]

theorem toPoly_rpow (a : qpoly) (n : ℕ) : toPoly (rpow a n) = toPoly a ^ n := by
  induction n with
  | zero => simp [rpow, toPoly]
  | succ n ih => rw [rpow, toPoly_qmul, ih, pow_succ, mul_comm]

/-- **Bridge**: the Rocq setoid `req N` is equality in `AdjoinRoot (cyclotomic N ℚ)`. -/
theorem req_iff_mk_eq (N : ℕ) (a b : qpoly) :
    req N a b ↔ AdjoinRoot.mk (cyclotomic N ℚ) (toPoly a) =
      AdjoinRoot.mk (cyclotomic N ℚ) (toPoly b) := by
  rw [req, qdivides_iff_dvd, AdjoinRoot.mk_eq_mk, toPoly_PhiN, toPoly_qsub]

/-- `zeta` is `AdjoinRoot.root (cyclotomic N ℚ)`; `rpow zeta m` is its `m`-th power. -/
theorem mk_rpow_zeta (N m : ℕ) :
    AdjoinRoot.mk (cyclotomic N ℚ) (toPoly (rpow zeta m)) =
      AdjoinRoot.root (cyclotomic N ℚ) ^ m := by
  rw [toPoly_rpow, toPoly_zeta, map_pow, AdjoinRoot.mk_X]

theorem mk_one (N : ℕ) : AdjoinRoot.mk (cyclotomic N ℚ) (toPoly [1]) = 1 := by
  simp [toPoly]

/-- **`ζ` is a primitive `N`-th root of unity in `ℚ[x]/(Φ_N)`** (mathlib `IsPrimitiveRoot`),
from `zeta_pow_N` and `zeta_primitive` — without the irreducibility of `Φ_N`. -/
theorem isPrimitiveRoot_root (N : ℕ) (HN1 : 1 ≤ N) :
    IsPrimitiveRoot (AdjoinRoot.root (cyclotomic N ℚ)) N := by
  refine IsPrimitiveRoot.mk_of_lt _ (by omega) ?_ fun l hl hlN => ?_
  · have h := (req_iff_mk_eq N _ _).1 (zeta_pow_N HN1)
    rwa [mk_rpow_zeta, mk_one] at h
  · intro h
    apply zeta_primitive HN1 l ⟨hl, hlN⟩
    rw [req_iff_mk_eq, mk_rpow_zeta, mk_one, h]

/-- `zeta_pow_sub_unit` in `AdjoinRoot`: `root^m − 1` is a unit for `0 < m < N`. -/
theorem isUnit_root_pow_sub_one (N m : ℕ) (HN1 : 1 ≤ N) (hm : 0 < m ∧ m < N) :
    IsUnit (AdjoinRoot.root (cyclotomic N ℚ) ^ m - 1) := by
  obtain ⟨u, hu⟩ := zeta_pow_sub_unit HN1 m hm
  rw [req_iff_mk_eq, toPoly_qmul, toPoly_qsub, map_mul, map_sub, mk_rpow_zeta, mk_one] at hu
  exact IsUnit.of_mul_eq_one_right _ hu

/-- `one_neq_zero_R`: the quotient is a nontrivial ring. -/
theorem nontrivial_adjoinRoot (N : ℕ) (HN1 : 1 ≤ N) :
    Nontrivial (AdjoinRoot (cyclotomic N ℚ)) := by
  refine ⟨⟨1, 0, fun h => one_neq_zero_R HN1 ?_⟩⟩
  have : req N [1] [] := by
    rw [req_iff_mk_eq, mk_one]; simpa [toPoly] using h
  refine qdivides_ext_r _ _ _ (fun x => ?_) this
  simp [QPoly.qeval_sub, qeval]

end TDLean.Spectral.QPolyQuot
