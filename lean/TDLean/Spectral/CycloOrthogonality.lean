/-
  TDLean.Spectral.CycloOrthogonality

  ORACLE: spectral-theory/CycloOrthogonality.v

  What the Rocq file proves. In the cyclotomic quotient `R = ℚ[x]/(Φ_N)` (`N ≥ 1`) of
  `QPolyQuot`, presented by the setoid `req N`, with `ζ` the class of `x`: roots-of-unity
  orthogonality
  `Σ_{k<N} ζ^{k·d} ≡ (d = 0 ? N : 0)` for `d < N` (`r_orthogonality`), from
  `Σ_{k<N} ζ^{km} ≡ 0` for `0 < m < N` (`cyclo_orth_vanish`: `(ζ^m − 1)·Σ = ζ^{mN} − 1 ≡ 0`
  and `ζ^m − 1` is an explicit unit, `QPolyQuot.zeta_pow_sub_unit`; `vanish_helper`) and
  `Σ_{k<N} 1 ≡ N` (`orth_diag`). Supporting: power laws over `ℚ` (`Qcpow_add`, `Qcpow_mul`,
  `Qcpow_1_l`), `qeval_nil`, `qnat_is_Z2Qc`, `qnat_succ`, the setoid toolkit (`req_of_qeval`,
  `req_refl`, `req_sym`, `req_trans`, `req_qmul_l`, `req_qmul_r`, `req_qmul`, `req_qadd`,
  `req_rpow`, `req_rsum`, `req_sub_nil`), and evaluations (`qeval_rpow`, `qgeom_zeta`,
  `rsum_ones`). As in Rocq, nothing uses the irreducibility of `Φ_N`.

  mathlib identifications. Rocq's `Qc` is `ℚ`. Through `QPolyQuot.req_iff_mk_eq` the setoid is
  equality in `AdjoinRoot (cyclotomic N ℚ)` and `ζ` is `AdjoinRoot.root` (a primitive `N`-th
  root, `QPolyQuot.isPrimitiveRoot_root`); `rsum f n` maps to `∑ k ∈ range n` (`mk_rsum`), so
  `r_orthogonality` is `r_orthogonality_adjoinRoot`:
  `∑_{k<N} root^{k·d} = if d = 0 then N else 0` in `AdjoinRoot (cyclotomic N ℚ)` — proved from
  the Rocq theorem, i.e. without knowing the quotient is a field. Since `Φ_N` is in fact
  irreducible over `ℚ` (`cyclotomic.irreducible_rat`), the quotient is a field and the
  `d = 1` case is also mathlib's `IsPrimitiveRoot.geom_sum_eq_zero`
  (`geom_sum_root_eq_zero_mathlib`). The same law over `ℂ` at `w N = exp(2πi/N)` is wave 3's
  `RootsOfUnity.dft_orthogonality_delta`, and over an abstract field wave 4's
  `AlgebraicOrthogonality.algebraic_orthogonality` (which needs a domain; the Rocq route here
  replaces it by the explicit unit `ζ^m − 1`).

  Findings. All true as stated, not vacuous. Only `cyclo_orth_vanish` and `r_orthogonality`
  use `1 ≤ N`; the setoid toolkit and `orth_diag` hold for every `N`.

  AXIOMS: `[propext, Classical.choice, Quot.sound]` (Rocq: closed).
-/
import TDLean.Spectral.QPolyQuot
import TDLean.Spectral.QPolyCoeffPIT
import TDLean.Spectral.QPolyEmbed
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

namespace TDLean.Spectral.CycloOrthogonality

open Polynomial Finset
open TDLean.Spectral.QPoly (qpoly qeval qadd qsub qmul qconst qeval_mul qeval_sub qeval_add
  qeval_const toPoly qeval_eq_eval toPoly_qadd toPoly_qsub toPoly_qmul)
open TDLean.Spectral.QPolyQuot (req zeta rpow qeval_rpow_zeta qeval_one qeval_zsub1 zeta_pow_N
  zeta_pow_sub_unit req_iff_mk_eq mk_rpow_zeta mk_one isPrimitiveRoot_root)
open TDLean.Spectral.QPolyCoeffPIT (qnat qnat_0)
open TDLean.Spectral.QPolyEmbed (Z2Qc Z2Qc_add Z2Qc_1)

/-! ## small power facts over `ℚ` (Rocq `Qc`) -/

/-- ORACLE: spectral-theory/CycloOrthogonality.v : Qcpow_add. (`pow_add`.) -/
theorem Qcpow_add (t : ℚ) (a b : ℕ) : t ^ (a + b) = t ^ a * t ^ b := pow_add t a b

/-- ORACLE: spectral-theory/CycloOrthogonality.v : Qcpow_mul. (`pow_mul`.) -/
theorem Qcpow_mul (t : ℚ) (i j : ℕ) : t ^ (i * j) = (t ^ i) ^ j := pow_mul t i j

/-- ORACLE: spectral-theory/CycloOrthogonality.v : Qcpow_1_l. (`one_pow`.) -/
theorem Qcpow_1_l (m : ℕ) : (1 : ℚ) ^ m = 1 := one_pow m

/-- ORACLE: spectral-theory/CycloOrthogonality.v : qeval_nil. -/
theorem qeval_nil (x : ℚ) : qeval [] x = 0 := rfl

/-- ORACLE: spectral-theory/CycloOrthogonality.v : qnat_is_Z2Qc. -/
theorem qnat_is_Z2Qc (n : ℕ) : qnat n = Z2Qc n := by simp [qnat, Z2Qc]

/-- ORACLE: spectral-theory/CycloOrthogonality.v : qnat_succ. -/
theorem qnat_succ (n : ℕ) : qnat (n + 1) = qnat n + 1 := by simp [qnat]

/-! ## the sum and the constant `N` -/

/-- ORACLE (definition): spectral-theory/CycloOrthogonality.v : rsum. `Σ_{k<n} f k`. -/
def rsum (f : ℕ → qpoly) : ℕ → qpoly
  | 0 => []
  | k + 1 => qadd (rsum f k) (f k)

/-- ORACLE (definition): spectral-theory/CycloOrthogonality.v : ofnatR. The constant `N`. -/
def ofnatR (N : ℕ) : qpoly := qconst (qnat N)

theorem toPoly_rsum (f : ℕ → qpoly) (n : ℕ) :
    toPoly (rsum f n) = ∑ k ∈ range n, toPoly (f k) := by
  induction n with
  | zero => simp [rsum, toPoly]
  | succ n ih => rw [rsum, toPoly_qadd, ih, sum_range_succ]

/-- Bridge: `rsum` maps to the Finset sum in `AdjoinRoot (cyclotomic N ℚ)`. -/
theorem mk_rsum (N : ℕ) (f : ℕ → qpoly) (n : ℕ) :
    AdjoinRoot.mk (cyclotomic N ℚ) (toPoly (rsum f n)) =
      ∑ k ∈ range n, AdjoinRoot.mk (cyclotomic N ℚ) (toPoly (f k)) := by
  rw [toPoly_rsum, map_sum]

/-- Bridge: `ofnatR N` is `(N : AdjoinRoot (cyclotomic N ℚ))`. -/
theorem mk_ofnatR (N : ℕ) :
    AdjoinRoot.mk (cyclotomic N ℚ) (toPoly (ofnatR N)) = (N : AdjoinRoot (cyclotomic N ℚ)) := by
  simp [ofnatR, qconst, toPoly, qnat]

theorem qeval_rsum (f : ℕ → qpoly) (n : ℕ) (x : ℚ) :
    qeval (rsum f n) x = ∑ k ∈ range n, qeval (f k) x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rsum, qeval_add, ih, sum_range_succ]

/-! ## the `req` toolkit -/

section Toolkit

variable {N : ℕ}

/-- ORACLE: spectral-theory/CycloOrthogonality.v : req_of_qeval. -/
theorem req_of_qeval (a b : qpoly) (H : ∀ x, qeval a x = qeval b x) : req N a b := by
  rw [req_iff_mk_eq]
  congr 1
  exact Polynomial.funext fun x => by rw [← qeval_eq_eval, ← qeval_eq_eval, H]

/-- ORACLE: spectral-theory/CycloOrthogonality.v : req_refl. -/
theorem req_refl (a : qpoly) : req N a a := req_of_qeval a a fun _ => rfl

/-- ORACLE: spectral-theory/CycloOrthogonality.v : req_sym. -/
theorem req_sym (a b : qpoly) (H : req N a b) : req N b a := by
  rw [req_iff_mk_eq] at H ⊢; exact H.symm

/-- ORACLE: spectral-theory/CycloOrthogonality.v : req_trans. -/
theorem req_trans (a b c : qpoly) (H1 : req N a b) (H2 : req N b c) : req N a c := by
  rw [req_iff_mk_eq] at H1 H2 ⊢; exact H1.trans H2

/-- ORACLE: spectral-theory/CycloOrthogonality.v : req_qmul_l. -/
theorem req_qmul_l (a b c : qpoly) (H : req N a b) : req N (qmul c a) (qmul c b) := by
  rw [req_iff_mk_eq] at H ⊢; rw [toPoly_qmul, toPoly_qmul, map_mul, map_mul, H]

/-- ORACLE: spectral-theory/CycloOrthogonality.v : req_qmul_r. -/
theorem req_qmul_r (a b c : qpoly) (H : req N a b) : req N (qmul a c) (qmul b c) := by
  rw [req_iff_mk_eq] at H ⊢; rw [toPoly_qmul, toPoly_qmul, map_mul, map_mul, H]

/-- ORACLE: spectral-theory/CycloOrthogonality.v : req_qmul. -/
theorem req_qmul (a b c d : qpoly) (Hab : req N a b) (Hcd : req N c d) :
    req N (qmul a c) (qmul b d) :=
  req_trans _ _ _ (req_qmul_r a b c Hab) (req_qmul_l c d b Hcd)

/-- ORACLE: spectral-theory/CycloOrthogonality.v : req_qadd. -/
theorem req_qadd (a a' b b' : qpoly) (H1 : req N a a') (H2 : req N b b') :
    req N (qadd a b) (qadd a' b') := by
  rw [req_iff_mk_eq] at H1 H2 ⊢; rw [toPoly_qadd, toPoly_qadd, map_add, map_add, H1, H2]

/-- ORACLE: spectral-theory/CycloOrthogonality.v : req_rpow. -/
theorem req_rpow (a b : qpoly) (k : ℕ) (H : req N a b) : req N (rpow a k) (rpow b k) := by
  induction k with
  | zero => exact req_refl _
  | succ k ih => exact req_qmul _ _ _ _ H ih

/-- ORACLE: spectral-theory/CycloOrthogonality.v : req_rsum. -/
theorem req_rsum (f g : ℕ → qpoly) (n : ℕ) (H : ∀ k, req N (f k) (g k)) :
    req N (rsum f n) (rsum g n) := by
  induction n with
  | zero => exact req_refl _
  | succ n ih => exact req_qadd _ _ _ _ ih (H n)

/-- ORACLE: spectral-theory/CycloOrthogonality.v : req_sub_nil. -/
theorem req_sub_nil (a b : qpoly) (H : req N a b) : req N (qsub a b) [] := by
  rw [req_iff_mk_eq] at H ⊢; rw [toPoly_qsub, map_sub, H, sub_self]; simp [toPoly]

end Toolkit

/-! ## exact evaluation facts -/

/-- ORACLE: spectral-theory/CycloOrthogonality.v : qeval_rpow. -/
theorem qeval_rpow (a : qpoly) (n : ℕ) (x : ℚ) : qeval (rpow a n) x = qeval a x ^ n := by
  induction n with
  | zero => simp [rpow, qeval]
  | succ n ih => rw [rpow, qeval_mul, ih, pow_succ, mul_comm]

/-- ORACLE: spectral-theory/CycloOrthogonality.v : qgeom_zeta.
`(x^m − 1)·Σ_{k<n} x^{km} = (x^m)^n − 1`. (`mul_geom_sum`.) -/
theorem qgeom_zeta (m n : ℕ) (x : ℚ) :
    qeval (qmul (qsub (rpow zeta m) [1]) (rsum (fun k => rpow zeta (k * m)) n)) x =
      (x ^ m) ^ n - 1 := by
  rw [qeval_mul, qeval_zsub1, qeval_rsum]
  simp_rw [qeval_rpow_zeta, mul_comm _ m, pow_mul]
  exact mul_geom_sum _ n

/-- ORACLE: spectral-theory/CycloOrthogonality.v : rsum_ones. -/
theorem rsum_ones (n : ℕ) (x : ℚ) : qeval (rsum (fun _ => [1]) n) x = qnat n := by
  rw [qeval_rsum]; simp [qeval_one, qnat]

/-! ## the orthogonality -/

section Orth

variable {N : ℕ}

/-- ORACLE: spectral-theory/CycloOrthogonality.v : vanish_helper.
If `s·S ≡ 0` and `s` is a unit, then `S ≡ 0`. -/
theorem vanish_helper (s S : qpoly) (H1 : req N (qmul s S) []) (H2 : ∃ U, req N (qmul U s) [1]) :
    req N S [] := by
  obtain ⟨U, HU⟩ := H2
  rw [req_iff_mk_eq] at H1 HU ⊢
  rw [toPoly_qmul, map_mul] at H1 HU
  rw [mk_one] at HU
  have : AdjoinRoot.mk (cyclotomic N ℚ) (toPoly S) =
      AdjoinRoot.mk (cyclotomic N ℚ) (toPoly U) *
        (AdjoinRoot.mk (cyclotomic N ℚ) (toPoly s) *
          AdjoinRoot.mk (cyclotomic N ℚ) (toPoly S)) := by
    rw [← mul_assoc, HU, one_mul]
  rw [this, H1]; simp [toPoly]

variable (HN1 : 1 ≤ N)
include HN1

/-- ORACLE: spectral-theory/CycloOrthogonality.v : cyclo_orth_vanish.
`Σ_{k<N} ζ^{km} ≡ 0` for `0 < m < N`. -/
theorem cyclo_orth_vanish (m : ℕ) (hm : 0 < m ∧ m < N) :
    req N (rsum (fun k => rpow zeta (k * m)) N) [] := by
  apply vanish_helper (qsub (rpow zeta m) [1])
  · refine req_trans _ (qsub (rpow zeta (m * N)) [1]) _ (req_of_qeval _ _ fun x => ?_) ?_
    · rw [qgeom_zeta, qeval_zsub1, pow_mul]
    · apply req_sub_nil
      refine req_trans _ (rpow (rpow zeta N) m) _ (req_of_qeval _ _ fun x => ?_) ?_
      · rw [qeval_rpow (rpow zeta N) m, qeval_rpow_zeta, qeval_rpow_zeta, ← pow_mul, mul_comm N m]
      · exact req_trans _ (rpow [1] m) _ (req_rpow _ _ m (zeta_pow_N HN1))
          (req_of_qeval _ _ fun x => by rw [qeval_rpow, qeval_one, one_pow])
  · exact zeta_pow_sub_unit HN1 m hm

omit HN1 in
/-- ORACLE: spectral-theory/CycloOrthogonality.v : orth_diag. `Σ_{k<N} 1 ≡ N`. -/
theorem orth_diag : req N (rsum (fun _ => [1]) N) (ofnatR N) :=
  req_of_qeval _ _ fun x => by rw [rsum_ones, ofnatR, qeval_const]

/-- ORACLE: spectral-theory/CycloOrthogonality.v : r_orthogonality.
`Σ_{k<N} ζ^{kd} ≡ (d = 0 ? N : 0)` for `d < N`. -/
theorem r_orthogonality (d : ℕ) (hd : d < N) :
    req N (rsum (fun k => rpow zeta (k * d)) N) (if d = 0 then ofnatR N else []) := by
  split_ifs with h0
  · subst h0
    refine req_trans _ (rsum (fun _ => [1]) N) _ (req_rsum _ _ N fun k => ?_) orth_diag
    exact req_of_qeval _ _ fun x => by rw [qeval_rpow_zeta, Nat.mul_zero, pow_zero, qeval_one]
  · exact cyclo_orth_vanish HN1 d ⟨Nat.pos_of_ne_zero h0, hd⟩

/-- mathlib form of `r_orthogonality`, in `AdjoinRoot (cyclotomic N ℚ)`, proved from the Rocq
theorem (no irreducibility of `Φ_N` used). -/
theorem r_orthogonality_adjoinRoot (d : ℕ) (hd : d < N) :
    ∑ k ∈ range N, AdjoinRoot.root (cyclotomic N ℚ) ^ (k * d) =
      if d = 0 then (N : AdjoinRoot (cyclotomic N ℚ)) else 0 := by
  have h := (req_iff_mk_eq N _ _).1 (r_orthogonality HN1 d hd)
  rw [mk_rsum] at h
  simp_rw [mk_rpow_zeta] at h
  rw [h]; split_ifs
  · exact mk_ofnatR N
  · simp [toPoly]

/-- The `d = 1` case is mathlib's `IsPrimitiveRoot.geom_sum_eq_zero`, available because
`Φ_N` is irreducible over `ℚ` (so the quotient is a field). -/
theorem geom_sum_root_eq_zero_mathlib (hN : 1 < N) :
    ∑ k ∈ range N, AdjoinRoot.root (cyclotomic N ℚ) ^ k = 0 := by
  haveI := Fact.mk (cyclotomic.irreducible_rat (by omega : 0 < N))
  exact (isPrimitiveRoot_root N HN1).geom_sum_eq_zero hN

/-- Agreement of the two routes at `d = 1`. -/
theorem r_orthogonality_one (hN : 1 < N) :
    ∑ k ∈ range N, AdjoinRoot.root (cyclotomic N ℚ) ^ (k * 1) = 0 := by
  rw [r_orthogonality_adjoinRoot HN1 1 hN, if_neg one_ne_zero]

end Orth

end TDLean.Spectral.CycloOrthogonality
