/-
  TDLean.Spectral.BaselVieta

  ORACLE: spectral-theory/BaselVieta.v

  What is proved. A list-coefficient polynomial layer over `ℝ` (`Peval`, `Padd`, `Pscale`,
  `Xsub`, synthetic quotient `quo`, `PFR rs = ∏ (X - r)`), the factor theorem
  (`quo_eval`), "a polynomial with fewer coefficients than distinct roots vanishes"
  (`too_many_roots`), "a polynomial function that is identically zero has zero
  coefficients" (`poly_fun_zero_coeffs`), and Vieta's sum of roots
  `Σ r_k = - a_{n-1} / a_n` (`vieta_sum`). Applied to `Plist m` (the coefficient list of
  BaselCotPoly's `Pcot m`), whose roots are the `m` distinct numbers `cot²(kπ/(2m+1))`,
  `1 ≤ k ≤ m`, it gives
    `Σ_{k=1}^m cot²(kπ/(2m+1)) = m(2m-1)/3`   (`cot_sq_sum`).

  mathlib identification.
  * `toPoly : List ℝ → ℝ[X]` (`c :: p ↦ C c + X * toPoly p`) with
    `Peval p x = (toPoly p).eval x` (`Peval_eq_eval`), `(toPoly p).coeff i = p.getD i 0`
    (`coeff_toPoly`), `toPoly (Padd p q) = toPoly p + toPoly q`, `toPoly (Pscale s p) =
    C s * toPoly p`, `toPoly (Xsub r p) = (X - C r) * toPoly p`, and
    `toPoly (PFR rs) = (rs.map (X - C ·)).prod` (`toPoly_PFR`).
  * `too_many_roots` is proved from mathlib's
    `Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero`, `poly_fun_zero_coeffs` from
    `Polynomial.funext`; `PFR_second` agrees with mathlib's
    `Multiset.prod_X_sub_C_coeff_card_pred` (`PFR_second_via_mathlib`).
  * The factorisation behind Vieta is stated as a polynomial identity:
    `toPoly p = C a_n * ∏ (X - C r)` (`factor_of_roots`), and for the Basel polynomial
    `toPoly (Plist m) = C (2m+1) * ∏_{k=1}^m (X - C (cot² θ_k))` (`toPoly_Plist_factor`).
  * Coq's `nth i l 0` is `l.getD i 0`, `last l 0` is `l.getLastD 0`, `removelast` is
    `List.dropLast`, `seq s n` is `List.range' s n`, `fold_right Rplus 0` is `List.sum`,
    `INR` is the cast `ℕ → ℝ`, `continuity_pt f x` is `ContinuousAt f x`
    (`CoqReals.continuity_pt_iff`), `Rcot` is `Real.cot` (`BaselCotPoly.Rcot_eq_cot`), and
    `sum_f_R0 f n = ∑ i ∈ range (n+1), f i` (`CoqReals.sum_f_R0_eq`).
  * Coq's real `Binomial.C n k` is `BaselCotPoly.binC`; it equals `Nat.choose` for `k ≤ n`,
    which holds at every use in `Plist` (stated with `Nat.choose`); `C_n_1` and `C_ratio` are
    stated with `binC` itself.

  Findings.
  * All results are true as stated. `C_n_1` needs `1 ≤ n` (`binC 0 1 = 1`).
  * `cot_sq_sum`'s hypothesis `1 ≤ m` is not needed: at `m = 0` the left side is
    `cot(π)² = 0` (division by `sin π = 0` is `0`) and the right side is `0`
    (`cot_sq_sum_zero`); the honest all-`m` form is `cot_sq_sum_range`.
  * The file is the finite trigonometric identity behind the Basel problem; nothing about
    `ζ(2)` or `π²/6` is proved here.
  No `Admitted` in the Rocq file.
-/
import TDLean.Spectral.BaselCotPoly
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Data.List.GetD

namespace TDLean.Spectral.BaselVieta

open Finset Polynomial
open TDLean.Spectral.BaselCotPoly (Pcot binC binC_eq_choose sin_eq_sinpow_Pcot)

/-! ## List polynomials -/

/-- Transcription of `Peval` (Horner evaluation of a coefficient list). -/
def Peval : List ℝ → ℝ → ℝ
  | [], _ => 0
  | c :: p, x => c + x * Peval p x

/-- Transcription of `Padd`. -/
def Padd : List ℝ → List ℝ → List ℝ
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: Padd p q

/-- Transcription of `Pscale`. -/
def Pscale (s : ℝ) (p : List ℝ) : List ℝ := p.map (s * ·)

/-- Transcription of `Xsub r p` (multiplication by `X - r`). -/
def Xsub (r : ℝ) (p : List ℝ) : List ℝ := Padd (0 :: p) (Pscale (-r) p)

/-- ORACLE: spectral-theory/BaselVieta.v : Peval_app. -/
theorem Peval_app (p q : List ℝ) (x : ℝ) :
    Peval (p ++ q) x = Peval p x + x ^ p.length * Peval q x := by
  induction p with
  | nil => simp [Peval]
  | cons c p ih => simp only [List.cons_append, Peval, ih, List.length_cons, pow_succ]; ring

/-- ORACLE: spectral-theory/BaselVieta.v : Peval_add. -/
theorem Peval_add (p q : List ℝ) (x : ℝ) : Peval (Padd p q) x = Peval p x + Peval q x := by
  induction p generalizing q with
  | nil => simp [Padd, Peval]
  | cons a p ih => cases q with
    | nil => simp [Padd, Peval]
    | cons b q => simp only [Padd, Peval, ih]; ring

/-- ORACLE: spectral-theory/BaselVieta.v : Peval_scale. -/
theorem Peval_scale (s : ℝ) (p : List ℝ) (x : ℝ) : Peval (Pscale s p) x = s * Peval p x := by
  induction p with
  | nil => simp [Pscale, Peval]
  | cons c p ih =>
    simp only [Pscale, List.map_cons, Peval] at ih ⊢; rw [ih]; ring

/-- ORACLE: spectral-theory/BaselVieta.v : Peval_Xsub. -/
theorem Peval_Xsub (r : ℝ) (p : List ℝ) (x : ℝ) : Peval (Xsub r p) x = (x - r) * Peval p x := by
  rw [Xsub, Peval_add, Peval_scale]; simp only [Peval]; ring

/-- ORACLE: spectral-theory/BaselVieta.v : nth_Padd. -/
theorem nth_Padd (p q : List ℝ) (i : ℕ) : (Padd p q).getD i 0 = p.getD i 0 + q.getD i 0 := by
  induction p generalizing q i with
  | nil => simp [Padd]
  | cons a p ih => cases q with
    | nil => simp [Padd]
    | cons b q => cases i with
      | zero => simp [Padd]
      | succ i => simpa [Padd] using ih q i

/-- ORACLE: spectral-theory/BaselVieta.v : nth_Pscale. -/
theorem nth_Pscale (s : ℝ) (p : List ℝ) (i : ℕ) : (Pscale s p).getD i 0 = s * p.getD i 0 := by
  induction p generalizing i with
  | nil => simp [Pscale]
  | cons c p ih => cases i with
    | zero => simp [Pscale]
    | succ i => simpa [Pscale] using ih i

/-- ORACLE: spectral-theory/BaselVieta.v : length_Pscale. -/
theorem length_Pscale (s : ℝ) (p : List ℝ) : (Pscale s p).length = p.length := by
  simp [Pscale]

/-- ORACLE: spectral-theory/BaselVieta.v : length_Padd. -/
theorem length_Padd (p q : List ℝ) : (Padd p q).length = max p.length q.length := by
  induction p generalizing q with
  | nil => simp [Padd]
  | cons a p ih => cases q with
    | nil => simp [Padd]
    | cons b q => simp [Padd, ih, Nat.succ_max_succ]

/-- ORACLE: spectral-theory/BaselVieta.v : nth_app_zero. -/
theorem nth_app_zero (l : List ℝ) (i : ℕ) : (l ++ [0]).getD i 0 = l.getD i 0 := by
  induction l generalizing i with
  | nil => cases i <;> simp
  | cons c l ih => cases i with
    | zero => simp
    | succ i => simpa using ih i

/-- ORACLE: spectral-theory/BaselVieta.v : last_nth. -/
theorem last_nth (l : List ℝ) (h : l ≠ []) : l.getLastD 0 = l.getD (l.length - 1) 0 := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast h, Option.getD_some,
    List.getLast_eq_getElem, List.getD_eq_getElem _ _ (by
    have := List.length_pos_iff.2 h; omega)]

/-- ORACLE: spectral-theory/BaselVieta.v : nth_removelast0. -/
theorem nth_removelast0 (l : List ℝ) (hl : l.getLastD 0 = 0) (i : ℕ) :
    l.dropLast.getD i 0 = l.getD i 0 := by
  rcases eq_or_ne l [] with rfl | h
  · rfl
  · conv_rhs => rw [← List.dropLast_append_getLast h]
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast h, Option.getD_some] at hl
    rw [hl, nth_app_zero]

/-- ORACLE: spectral-theory/BaselVieta.v : Peval_removelast0. -/
theorem Peval_removelast0 (l : List ℝ) (x : ℝ) (hl : l.getLastD 0 = 0) :
    Peval l.dropLast x = Peval l x := by
  rcases eq_or_ne l [] with rfl | h
  · rfl
  · conv_rhs => rw [← List.dropLast_append_getLast h]
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast h, Option.getD_some] at hl
    rw [hl, Peval_app]; simp [Peval]

/-- ORACLE: spectral-theory/BaselVieta.v : length_removelast_cons (the hypothesis `l ≠ []`
is not needed with natural subtraction). -/
theorem length_removelast_cons (l : List ℝ) (_h : l ≠ []) : l.dropLast.length = l.length - 1 :=
  List.length_dropLast

/-! ## Synthetic division -/

/-- Transcription of `quo r p` (synthetic quotient by `X - r`, padded). -/
def quo (r : ℝ) : List ℝ → List ℝ
  | [] => []
  | _ :: p => Peval p r :: quo r p

/-- ORACLE: spectral-theory/BaselVieta.v : length_quo. -/
theorem length_quo (r : ℝ) (p : List ℝ) : (quo r p).length = p.length := by
  induction p with
  | nil => rfl
  | cons c p ih => simp [quo, ih]

/-- ORACLE: spectral-theory/BaselVieta.v : quo_eval (the factor theorem). -/
theorem quo_eval (r : ℝ) (p : List ℝ) (x : ℝ) :
    Peval p x = Peval p r + (x - r) * Peval (quo r p) x := by
  induction p with
  | nil => simp [quo, Peval]
  | cons c p ih => simp only [quo, Peval]; rw [ih]; ring

/-- ORACLE: spectral-theory/BaselVieta.v : last_quo. -/
theorem last_quo (r : ℝ) (p : List ℝ) : (quo r p).getLastD 0 = 0 := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    cases p with
    | nil => rfl
    | cons d p => simpa [quo, List.getLastD_cons] using ih

/-! ## The bridge to `Polynomial ℝ` -/

/-- A coefficient list as a mathlib polynomial (`c₀ + c₁ X + …`). -/
noncomputable def toPoly : List ℝ → ℝ[X]
  | [] => 0
  | c :: p => C c + X * toPoly p

/-- Bridge: `Peval` is mathlib's evaluation. -/
theorem Peval_eq_eval (p : List ℝ) (x : ℝ) : Peval p x = (toPoly p).eval x := by
  induction p with
  | nil => simp [Peval, toPoly]
  | cons c p ih => simp [Peval, toPoly, ih]

/-- Bridge: the `i`-th coefficient of `toPoly p` is `nth i p 0`. -/
theorem coeff_toPoly (p : List ℝ) (i : ℕ) : (toPoly p).coeff i = p.getD i 0 := by
  induction p generalizing i with
  | nil => simp [toPoly]
  | cons c p ih => cases i with
    | zero => simp [toPoly, coeff_C]
    | succ i => simp [toPoly, coeff_X_mul, ih]

theorem toPoly_Padd (p q : List ℝ) : toPoly (Padd p q) = toPoly p + toPoly q := by
  ext i; rw [coeff_add, coeff_toPoly, coeff_toPoly, coeff_toPoly, nth_Padd]

theorem toPoly_Pscale (s : ℝ) (p : List ℝ) : toPoly (Pscale s p) = C s * toPoly p := by
  ext i; rw [coeff_C_mul, coeff_toPoly, coeff_toPoly, nth_Pscale]

theorem toPoly_Xsub (r : ℝ) (p : List ℝ) : toPoly (Xsub r p) = (X - C r) * toPoly p := by
  rw [Xsub, toPoly_Padd, toPoly_Pscale, toPoly]; simp; ring

theorem degree_toPoly_lt (p : List ℝ) : (toPoly p).degree < p.length := by
  rw [degree_lt_iff_coeff_zero]
  intro m hm
  rw [coeff_toPoly, List.getD_eq_default _ _ hm]

/-! ## Roots -/

/-- ORACLE: spectral-theory/BaselVieta.v : too_many_roots.
Proved from mathlib's `Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero`. -/
theorem too_many_roots (n : ℕ) (p rs : List ℝ) (hlen : p.length ≤ n) (hrs : rs.length = n)
    (hnd : rs.Nodup) (hroots : ∀ r ∈ rs, Peval p r = 0) (x : ℝ) : Peval p x = 0 := by
  have hz : toPoly p = 0 := by
    refine eq_zero_of_degree_lt_of_eval_finset_eq_zero rs.toFinset ?_ ?_
    · rw [List.toFinset_card_of_nodup hnd, hrs]
      exact lt_of_lt_of_le (degree_toPoly_lt p) (by exact_mod_cast hlen)
    · intro x hx; rw [← Peval_eq_eval]; exact hroots x (List.mem_toFinset.1 hx)
  rw [Peval_eq_eval, hz, eval_zero]

/-- ORACLE: spectral-theory/BaselVieta.v : Peval_continuity. -/
theorem Peval_continuity (p : List ℝ) (x0 : ℝ) : ContinuousAt (Peval p) x0 := by
  have : Peval p = fun x => (toPoly p).eval x := funext (Peval_eq_eval p)
  rw [this]; exact (toPoly p).continuousAt

/-- ORACLE: spectral-theory/BaselVieta.v : f0_of_mult. -/
theorem f0_of_mult (f : ℝ → ℝ) (hc : ContinuousAt f 0) (hz : ∀ x, x ≠ 0 → f x = 0) :
    f 0 = 0 := by
  have h1 : Filter.Tendsto f (nhdsWithin 0 {0}ᶜ) (nhds (f 0)) := hc.tendsto.mono_left
    nhdsWithin_le_nhds
  have h2 : Filter.Tendsto f (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x hx => (hz x hx).symm)
  exact tendsto_nhds_unique h1 h2

/-- ORACLE: spectral-theory/BaselVieta.v : poly_fun_zero_coeffs. -/
theorem poly_fun_zero_coeffs (p : List ℝ) (h : ∀ x, Peval p x = 0) (i : ℕ) : p.getD i 0 = 0 := by
  have hz : toPoly p = 0 := Polynomial.funext fun x => by simp [← Peval_eq_eval, h]
  rw [← coeff_toPoly, hz, coeff_zero]

/-! ## The polynomial with given roots -/

/-- ORACLE: spectral-theory/BaselVieta.v : length_Xsub. -/
theorem length_Xsub (r : ℝ) (p : List ℝ) : (Xsub r p).length = p.length + 1 := by
  simp [Xsub, length_Padd, length_Pscale]

/-- Transcription of `PFR rs = ∏ (X - r)`. -/
def PFR : List ℝ → List ℝ
  | [] => [1]
  | r :: rs => Xsub r (PFR rs)

/-- Bridge: `PFR rs` is mathlib's `∏ (X - C r)`. -/
theorem toPoly_PFR (rs : List ℝ) : toPoly (PFR rs) = (rs.map fun r => X - C r).prod := by
  induction rs with
  | nil => simp [PFR, toPoly]
  | cons r rs ih => simp [PFR, toPoly_Xsub, ih]

/-- ORACLE: spectral-theory/BaselVieta.v : PFR_length. -/
theorem PFR_length (rs : List ℝ) : (PFR rs).length = rs.length + 1 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [PFR, length_Xsub, ih]

/-- ORACLE: spectral-theory/BaselVieta.v : PFR_root. -/
theorem PFR_root (rs : List ℝ) (r : ℝ) (hr : r ∈ rs) : Peval (PFR rs) r = 0 := by
  induction rs with
  | nil => simp at hr
  | cons r0 rs ih =>
    rw [PFR, Peval_Xsub]
    rcases List.mem_cons.1 hr with rfl | hr
    · ring
    · rw [ih hr]; ring

/-- ORACLE: spectral-theory/BaselVieta.v : PFR_leading. -/
theorem PFR_leading (rs : List ℝ) : (PFR rs).getD rs.length 0 = 1 := by
  induction rs with
  | nil => rfl
  | cons r0 rs ih =>
    rw [PFR, Xsub, nth_Padd, nth_Pscale, List.length_cons, List.getD_cons_succ, ih,
      List.getD_eq_default _ _ (by simp [PFR_length])]
    ring

/-- ORACLE: spectral-theory/BaselVieta.v : PFR_second. -/
theorem PFR_second (rs : List ℝ) (hne : rs ≠ []) :
    (PFR rs).getD (rs.length - 1) 0 = -rs.sum := by
  induction rs with
  | nil => exact absurd rfl hne
  | cons r0 rs ih =>
    rcases eq_or_ne rs [] with rfl | h
    · simp [PFR, Xsub, Padd, Pscale]
    · obtain ⟨k, hk⟩ : ∃ k, rs.length = k + 1 :=
        ⟨rs.length - 1, by have := List.length_pos_iff.2 h; omega⟩
      rw [PFR, Xsub, nth_Padd, nth_Pscale, List.length_cons, Nat.add_sub_cancel, PFR_leading,
        hk, List.getD_cons_succ, show k = rs.length - 1 by omega, ih h, List.sum_cons]
      ring

/-- `PFR_second` is mathlib's `Multiset.prod_X_sub_C_coeff_card_pred`. -/
theorem PFR_second_via_mathlib (rs : List ℝ) (hne : rs ≠ []) :
    (PFR rs).getD (rs.length - 1) 0 = -rs.sum := by
  rw [← coeff_toPoly, toPoly_PFR]
  have := multiset_prod_X_sub_C_coeff_card_pred (rs : Multiset ℝ)
    (by simpa using List.length_pos_iff.2 hne)
  simpa using this

/-! ## Vieta -/

/-- The factorisation behind Vieta: a polynomial with `n + 1` coefficients and `n` distinct
roots `rs` is `a_n ∏ (X - C r)`. -/
theorem factor_of_roots (p rs : List ℝ) (hlen : p.length = rs.length + 1) (hnd : rs.Nodup)
    (hroots : ∀ r ∈ rs, Peval p r = 0) :
    toPoly p = C (p.getD rs.length 0) * (rs.map fun r => X - C r).prod := by
  set am := p.getD rs.length 0
  rw [← toPoly_PFR, ← sub_eq_zero]
  refine eq_zero_of_degree_lt_of_eval_finset_eq_zero rs.toFinset ?_ ?_
  · rw [List.toFinset_card_of_nodup hnd, degree_lt_iff_coeff_zero]
    intro m hm
    rw [coeff_sub, coeff_C_mul, coeff_toPoly, coeff_toPoly]
    rcases eq_or_lt_of_le hm with rfl | hm
    · rw [PFR_leading]; ring
    · rw [List.getD_eq_default _ _ (by omega),
        List.getD_eq_default _ _ (by rw [PFR_length]; omega)]; ring
  · intro x hx
    rw [eval_sub, eval_mul, eval_C, ← Peval_eq_eval, ← Peval_eq_eval,
      PFR_root rs x (List.mem_toFinset.1 hx), hroots x (List.mem_toFinset.1 hx)]; ring

/-- ORACLE: spectral-theory/BaselVieta.v : vieta_sum. -/
theorem vieta_sum (p rs : List ℝ) (hlen : p.length = rs.length + 1) (hne : rs ≠ [])
    (hnd : rs.Nodup) (hroots : ∀ r ∈ rs, Peval p r = 0) (hlead : p.getD rs.length 0 ≠ 0) :
    rs.sum = -(p.getD (rs.length - 1) 0) / p.getD rs.length 0 := by
  have h := congrArg (fun q : ℝ[X] => q.coeff (rs.length - 1)) (factor_of_roots p rs hlen hnd
    hroots)
  simp only [coeff_toPoly, coeff_C_mul, ← toPoly_PFR, PFR_second rs hne] at h
  rw [h]; field_simp

/-! ## `Pcot` as a coefficient list -/

/-- ORACLE: spectral-theory/BaselVieta.v : Peval_coeffs. -/
theorem Peval_coeffs (f : ℕ → ℝ) (m : ℕ) (x : ℝ) :
    Peval ((List.range (m + 1)).map f) x = ∑ i ∈ range (m + 1), f i * x ^ i := by
  induction m with
  | zero => simp [Peval]
  | succ m ih =>
    rw [List.range_succ, List.map_append, Peval_app, ih, Finset.sum_range_succ (n := m + 1)]
    simp [Peval]; ring

/-- ORACLE: spectral-theory/BaselVieta.v : sum_f_R0_reverse. -/
theorem sum_f_R0_reverse (f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range (n + 1), f i = ∑ i ∈ range (n + 1), f (n - i) := by
  rw [← Finset.sum_range_reflect]; simp

/-- Transcription of `Plist m` (Coq's `Binomial.C` agrees with `Nat.choose` here, since
`2(m-i)+1 ≤ 2m+1`). -/
noncomputable def Plist (m : ℕ) : List ℝ :=
  (List.range (m + 1)).map fun i => (-1) ^ (m - i) * ((2 * m + 1).choose (2 * (m - i) + 1) : ℝ)

/-- ORACLE: spectral-theory/BaselVieta.v : Plist_length. -/
theorem Plist_length (m : ℕ) : (Plist m).length = m + 1 := by simp [Plist]

/-- ORACLE: spectral-theory/BaselVieta.v : Peval_Plist. -/
theorem Peval_Plist (m : ℕ) (x : ℝ) : Peval (Plist m) x = Pcot m x := by
  rw [Plist, Peval_coeffs, Pcot, sum_f_R0_reverse]
  refine Finset.sum_congr rfl fun i hi => ?_
  have : m - (m - i) = i := by have := mem_range.1 hi; omega
  rw [this]

/-- ORACLE: spectral-theory/BaselVieta.v : Plist_leading. -/
theorem Plist_leading (m : ℕ) : (Plist m).getD m 0 = ((2 * m + 1).choose 1 : ℝ) := by
  simp [Plist]

/-- ORACLE: spectral-theory/BaselVieta.v : Plist_second. -/
theorem Plist_second (m : ℕ) (hm : 1 ≤ m) :
    (Plist m).getD (m - 1) 0 = -((2 * m + 1).choose 3 : ℝ) := by
  simp only [Plist, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (show m - 1 < m + 1 by omega), Option.map_some, Option.getD_some]
  rw [show m - (m - 1) = 1 by omega]; norm_num

/-! ## Binomial arithmetic -/

/-- ORACLE: spectral-theory/BaselVieta.v : fact_plus2. -/
theorem fact_plus2 (k : ℕ) : (k + 2).factorial = (k + 2) * ((k + 1) * k.factorial) := by
  simp [Nat.factorial_succ]

/-- ORACLE: spectral-theory/BaselVieta.v : C_n_1 (Coq's real `Binomial.C`, needs `1 ≤ n`). -/
theorem C_n_1 (n : ℕ) (hn : 1 ≤ n) : binC n 1 = n := by
  rw [binC_eq_choose hn]; simp

/-- ORACLE: spectral-theory/BaselVieta.v : C_ratio. -/
theorem C_ratio (m : ℕ) (hm : 1 ≤ m) :
    binC (2 * m + 1) 3 / binC (2 * m + 1) 1 = m * (2 * m - 1) / 3 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  unfold binC
  rw [show 2 * (k + 1) + 1 - 3 = 2 * k by omega, show 2 * (k + 1) + 1 - 1 = 2 * k + 2 by omega,
    fact_plus2]
  have h1 : ((2 * (k + 1) + 1).factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((2 * k).factorial : ℝ) ≠ 0 := by positivity
  push_cast
  simp only [Nat.factorial, Nat.succ_eq_add_one]
  field_simp
  push_cast
  ring

/-! ## The roots `cot²(kπ/(2m+1))` -/

/-- Transcription of `theta m k = k π / (2m+1)`. -/
noncomputable def theta (m k : ℕ) : ℝ := k * Real.pi / ((2 * m + 1 : ℕ) : ℝ)

/-- ORACLE: spectral-theory/BaselVieta.v : den_pos. -/
theorem den_pos (m : ℕ) : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by positivity

/-- ORACLE: spectral-theory/BaselVieta.v : theta_pos. -/
theorem theta_pos (m k : ℕ) (hk : 1 ≤ k) : 0 < theta m k := by
  unfold theta
  have : (0 : ℝ) < k := by exact_mod_cast hk
  have := Real.pi_pos
  positivity

/-- ORACLE: spectral-theory/BaselVieta.v : theta_lt. -/
theorem theta_lt (m k : ℕ) (hk : k ≤ m) : theta m k < Real.pi / 2 := by
  unfold theta
  rw [div_lt_div_iff₀ (den_pos m) two_pos]
  have : (k : ℝ) ≤ m := by exact_mod_cast hk
  have := Real.pi_pos
  push_cast; nlinarith

/-- ORACLE: spectral-theory/BaselVieta.v : sin_theta_pos. -/
theorem sin_theta_pos (m k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m) : 0 < Real.sin (theta m k) :=
  Real.sin_pos_of_pos_of_lt_pi (theta_pos m k hk1)
    (lt_trans (theta_lt m k hkm) (by linarith [Real.pi_pos]))

/-- ORACLE: spectral-theory/BaselVieta.v : root_of (`Rcot = Real.cot`). -/
theorem root_of (m k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    Pcot m (Real.cot (theta m k) ^ 2) = 0 := by
  have hs := (sin_theta_pos m k hk1 hkm).ne'
  have hE := sin_eq_sinpow_Pcot m (theta m k) hs
  have hz : Real.sin (((2 * m + 1 : ℕ) : ℝ) * theta m k) = 0 := by
    rw [theta, mul_div_cancel₀ _ (den_pos m).ne']
    exact Real.sin_nat_mul_pi k
  rw [hz] at hE
  exact (mul_eq_zero.1 hE.symm).resolve_left (pow_ne_zero _ hs)

/-- ORACLE: spectral-theory/BaselVieta.v : Rcot_pos. -/
theorem Rcot_pos (x : ℝ) (h1 : 0 < x) (h2 : x < Real.pi / 2) : 0 < Real.cot x := by
  rw [Real.cot_eq_cos_div_sin]
  exact div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, h2⟩)
    (Real.sin_pos_of_pos_of_lt_pi h1 (by linarith))

/-- ORACLE: spectral-theory/BaselVieta.v : Rcot_decr. -/
theorem Rcot_decr (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b < Real.pi / 2) :
    Real.cot b < Real.cot a := by
  have hpi := Real.pi_pos
  have hsa : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha (by linarith)
  have hsb : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hd : 0 < Real.sin (b - a) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [Real.sin_sub] at hd
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, div_lt_div_iff₀ hsb hsa]
  linarith

/-- ORACLE: spectral-theory/BaselVieta.v : theta_mono. -/
theorem theta_mono (m a b : ℕ) (hab : a < b) : theta m a < theta m b := by
  unfold theta
  have : (a : ℝ) < b := by exact_mod_cast hab
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right this Real.pi_pos) (den_pos m)

/-- ORACLE: spectral-theory/BaselVieta.v : rsq_inj. -/
theorem rsq_inj (m a b : ℕ) (ha1 : 1 ≤ a) (ham : a ≤ m) (hb1 : 1 ≤ b) (hbm : b ≤ m)
    (heq : Real.cot (theta m a) ^ 2 = Real.cot (theta m b) ^ 2) : a = b := by
  have pa := Rcot_pos _ (theta_pos m a ha1) (theta_lt m a ham)
  have pb := Rcot_pos _ (theta_pos m b hb1) (theta_lt m b hbm)
  have he : Real.cot (theta m a) = Real.cot (theta m b) :=
    (pow_left_inj₀ pa.le pb.le two_ne_zero).1 heq
  rcases Nat.lt_trichotomy a b with h | h | h
  · have := Rcot_decr _ _ (theta_pos m a ha1) (theta_mono m a b h) (theta_lt m b hbm)
    linarith
  · exact h
  · have := Rcot_decr _ _ (theta_pos m b hb1) (theta_mono m b a h) (theta_lt m a ham)
    linarith

/-- ORACLE: spectral-theory/BaselVieta.v : NoDup_map_inj (mathlib: `List.Nodup.map_on`). -/
theorem NoDup_map_inj (f : ℕ → ℝ) (l : List ℕ)
    (hinj : ∀ a b, a ∈ l → b ∈ l → f a = f b → a = b) (hnd : l.Nodup) : (l.map f).Nodup :=
  hnd.map_on fun a ha b hb => hinj a b ha hb

/-! ## The main theorem -/

/-- ORACLE: spectral-theory/BaselVieta.v : fold_right_app_single. -/
theorem fold_right_app_single (l : List ℝ) (x : ℝ) : (l ++ [x]).sum = l.sum + x := by simp

theorem sum_map_range (g : ℕ → ℝ) (m : ℕ) :
    ((List.range m).map g).sum = ∑ k ∈ range m, g k := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

/-- ORACLE: spectral-theory/BaselVieta.v : fold_right_map_seq. -/
theorem fold_right_map_seq (g : ℕ → ℝ) (m : ℕ) (hm : 1 ≤ m) :
    ((List.range' 1 m).map g).sum = ∑ k ∈ range (m - 1 + 1), g (k + 1) := by
  rw [Nat.sub_add_cancel hm, List.range'_eq_map_range, List.map_map, sum_map_range]
  exact sum_congr rfl fun k _ => by simp [add_comm]

/-- The cot² roots of the Basel polynomial, as a list. -/
noncomputable def cotRoots (m : ℕ) : List ℝ :=
  (List.range' 1 m).map fun k => Real.cot (theta m k) ^ 2

theorem cotRoots_length (m : ℕ) : (cotRoots m).length = m := by simp [cotRoots]

theorem cotRoots_nodup (m : ℕ) : (cotRoots m).Nodup := by
  refine NoDup_map_inj _ _ (fun a b ha hb h => ?_) List.nodup_range'
  rw [List.mem_range'_1] at ha hb
  exact rsq_inj m a b (by omega) (by omega) (by omega) (by omega) h

theorem cotRoots_roots (m : ℕ) : ∀ r ∈ cotRoots m, Peval (Plist m) r = 0 := by
  intro r hr
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hr
  rw [List.mem_range'_1] at hk
  rw [Peval_Plist]; exact root_of m k (by omega) (by omega)

/-- mathlib form of what the file proves: the Basel polynomial factors as
`(2m+1) ∏_{k=1}^m (X - cot²(kπ/(2m+1)))`. -/
theorem toPoly_Plist_factor (m : ℕ) :
    toPoly (Plist m) =
      C ((2 * m + 1 : ℕ) : ℝ) * ((cotRoots m).map fun r => X - C r).prod := by
  have h := factor_of_roots (Plist m) (cotRoots m) (by rw [Plist_length, cotRoots_length])
    (cotRoots_nodup m) (cotRoots_roots m)
  rw [h, cotRoots_length, Plist_leading]; simp

/-- ORACLE: spectral-theory/BaselVieta.v : cot_sq_sum.
`Σ_{k=1}^m cot²(kπ/(2m+1)) = m(2m-1)/3` (Coq's `sum_f_R0 _ (m-1)` and `Rcot`). -/
theorem cot_sq_sum (m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ range (m - 1 + 1),
        Real.cot (((k + 1 : ℕ) : ℝ) * Real.pi / ((2 * m + 1 : ℕ) : ℝ)) ^ 2 =
      m * (2 * m - 1) / 3 := by
  have hne : cotRoots m ≠ [] := by
    intro h; have := cotRoots_length m; rw [h] at this; simp at this; omega
  have hV := vieta_sum (Plist m) (cotRoots m) (by rw [Plist_length, cotRoots_length]) hne
    (cotRoots_nodup m) (cotRoots_roots m)
    (by rw [cotRoots_length, Plist_leading, Nat.choose_one_right]; positivity)
  rw [cotRoots_length, Plist_second m hm, Plist_leading] at hV
  rw [cotRoots, fold_right_map_seq _ m hm] at hV
  simp only [theta] at hV
  rw [hV, ← C_ratio m hm, binC_eq_choose (by omega), binC_eq_choose (by omega), neg_neg]

/-- The honest all-`m` form (`range m`, no hypothesis). -/
theorem cot_sq_sum_range (m : ℕ) :
    ∑ k ∈ range m, Real.cot (((k + 1 : ℕ) : ℝ) * Real.pi / ((2 * m + 1 : ℕ) : ℝ)) ^ 2 =
      m * (2 * m - 1) / 3 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have := cot_sq_sum m hm; rwa [Nat.sub_add_cancel hm] at this

/-- Finding: `cot_sq_sum`'s statement also holds at `m = 0` (`cot π = 0` in both systems). -/
theorem cot_sq_sum_zero :
    ∑ k ∈ range (0 - 1 + 1),
        Real.cot (((k + 1 : ℕ) : ℝ) * Real.pi / ((2 * 0 + 1 : ℕ) : ℝ)) ^ 2 =
      (0 : ℕ) * (2 * (0 : ℕ) - 1) / 3 := by
  simp [Real.cot_eq_cos_div_sin]

end TDLean.Spectral.BaselVieta
