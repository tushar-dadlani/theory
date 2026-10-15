/-
  TDLean.Spectral.CEulerProductFull

  ORACLE: spectral-theory/CEulerProductFull.v

  WHAT IS PROVED. The full complex Euler product
  `EF s N = ∏_{p ≤ N+1} (1 − p^{−s})^{−1}` converges to `zetaC s` for `Re s > 1` (`EF_cv`).
  Route as in Rocq: compare with the truncated product `cEF s N = ∏_{p ≤ N+1} Σ_{k ≤ N} p^{−ks}`
  of `CEulerProductConv` (`cEF_eq`), which already tends to `zetaC s`. Each true factor differs
  from its truncation by the geometric tail `x^{N+1}/(1 − x)` (`geom_tail_id`), all factors
  are bounded by `M = (1 − 2^{−σ})^{−1}` (`efac_mod_le`, `cfac_mod_le`), so the telescoping
  bound (`Cwprod_diff_bound`) gives `‖EF − cEF‖ ≤ len · M^len · q0^{N+1} M` (`EF_cEF_diff`)
  `≤ M² (N+2) q^{N+1}` (`EF_cEF_maj`) with `q = M · 2^{−σ} < 1` (`q_lt1`), and
  `n qⁿ → 0` (`nqn_cv0`, `maj_cv0`). All 31 Rocq results and the 4 definitions are ported; the
  section `Let`s `q0`, `M`, `q` are definitions here (`q0 s`, `M s`, `q s`).

  TRANSCRIPTION (`DICTIONARY.md`). `Un_cv`/`CUn_cv` are `Tendsto … atTop (𝓝 ·)`; `Cmod` is
  `‖·‖`; `INR n` is `(n : ℝ)`; `sum_f_R0 f N` is `Σ_{range (N+1)}`; `Csum f n` and `Cpow x k`
  are `Σ_{range n}` and `x ^ k` (`RootsOfUnity.Csum_eq`, `Cpow_eq`); `Rpower` is
  `CoqReals.Rpower`, `Cpw` is `CexpFull.Cpw`, `Cwprod` is `DirichletLEuler.Cwprod`,
  `primes_upto` is `EulerProductZeta.primes_upto`; Rocq's `S N` is `N + 1`. The section
  hypothesis `Hgt : 1 < Re s` is an explicit argument of the lemmas that use it.

  MATHLIB / REPOSITORY IDENTIFICATIONS (beyond Rocq). `nqn_cv0` is mathlib's
  `tendsto_self_mul_const_pow_of_lt_one`; `Rpower_base_le` is `Real.rpow_le_rpow_of_nonpos`;
  `EF s N = ∏_{p ≤ N+1 prime} (1 − (p : ℂ)^{−s})⁻¹` with mathlib's `cpow` (`EF_eq_prod`), and
  this tends to the repository's `TDLean.Zeta.zetaSeries s = Σ' 1/n^s` for `Re s > 1`
  (`EF_tendsto_zetaSeries`: the Euler product of ζ, without `H0`, `H1`).

  FINDINGS. All true as stated, nothing vacuous. In `EF_cv` the hypotheses `0 < Re s`,
  `1 − s ≠ 0` only name `zetaC s` (both follow from `1 < Re s`). The Rocq header's "Mertens"
  for `2^{−σ} < 1/2` is a misnomer (it is monotonicity of `2^x`). `exp_le` and `Un_cv_S`
  are generic. AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CEulerProductConv
import TDLean.Spectral.RootsOfUnity
import Mathlib.Analysis.SpecificLimits.Normed

namespace TDLean.Spectral.CEulerProductFull

open Complex Finset Filter Topology
open TDLean.Spectral.CexpFull (Cpw Cpw_eq_cpow Cpw_mod)
open TDLean.Spectral.DirichletLEuler (Cwprod Cwprod_eq_prod)
open TDLean.Spectral.EulerProductZeta (primes_upto primes_upto_prime)
open TDLean.Spectral.CEulerProductConv (cEF CUn_cv_bound)
open TDLean.Spectral.CZeta (zetaC)
open TDLean.Spectral.CoqReals (Rpower Rpower_eq_rpow)
open TDLean.Spectral.RootsOfUnity (Csum Csum_eq)

/-! ## 0. `n qⁿ → 0` -/

/-- ORACLE: spectral-theory/CEulerProductFull.v : nqn_cv0.
(mathlib's `tendsto_self_mul_const_pow_of_lt_one`.) -/
theorem nqn_cv0 (q : ℝ) (hq : 0 ≤ q ∧ q < 1) :
    Tendsto (fun n : ℕ => (n : ℝ) * q ^ n) atTop (𝓝 0) :=
  tendsto_self_mul_const_pow_of_lt_one hq.1 hq.2

/-! ## 1. complex finite-product/sum modulus bounds -/

/-- ORACLE: spectral-theory/CEulerProductFull.v : Cmod_Csum_le. -/
theorem Cmod_Csum_le (f : ℕ → ℂ) (N : ℕ) :
    ‖Csum f (N + 1)‖ ≤ ∑ k ∈ range (N + 1), ‖f k‖ := by
  rw [Csum_eq]; exact norm_sum_le _ _

/-- ORACLE: spectral-theory/CEulerProductFull.v : Cwprod_nil. -/
theorem Cwprod_nil : Cwprod [] = 1 := rfl

/-- ORACLE: spectral-theory/CEulerProductFull.v : Cwprod_cons. -/
theorem Cwprod_cons (a : ℂ) (l : List ℂ) : Cwprod (a :: l) = a * Cwprod l := rfl

/-- ORACLE: spectral-theory/CEulerProductFull.v : Cmod_Cwprod_le. -/
theorem Cmod_Cwprod_le (l : List ℂ) (M : ℝ) (HM : 0 ≤ M) (H : ∀ x ∈ l, ‖x‖ ≤ M) :
    ‖Cwprod l‖ ≤ M ^ l.length := by
  induction l with
  | nil => simp [Cwprod_nil]
  | cons a l ih =>
    rw [Cwprod_cons, norm_mul, List.length_cons, pow_succ']
    exact mul_le_mul (H a (by simp)) (ih fun x hx => H x (by simp [hx])) (norm_nonneg _) HM

/-- ORACLE: spectral-theory/CEulerProductFull.v : Cwprod_diff_bound.
The telescoping product-difference bound. -/
theorem Cwprod_diff_bound (fa fb : ℤ → ℂ) (ps : List ℤ) (M d : ℝ) (HM : 1 ≤ M) (Hd : 0 ≤ d)
    (Ha : ∀ p ∈ ps, ‖fa p‖ ≤ M) (Hb : ∀ p ∈ ps, ‖fb p‖ ≤ M)
    (Hab : ∀ p ∈ ps, ‖fa p - fb p‖ ≤ d) :
    ‖Cwprod (ps.map fa) - Cwprod (ps.map fb)‖ ≤ (ps.length : ℝ) * M ^ ps.length * d := by
  induction ps with
  | nil => simp [Cwprod_nil]
  | cons p ps ih =>
    simp only [List.map_cons, Cwprod_cons, List.length_cons]
    have HAB := ih (fun q hq => Ha q (by simp [hq])) (fun q hq => Hb q (by simp [hq]))
      (fun q hq => Hab q (by simp [hq]))
    have HBb : ‖Cwprod (ps.map fb)‖ ≤ M ^ ps.length := by
      rw [← List.length_map (f := fb)]
      refine Cmod_Cwprod_le _ M (by linarith) fun x hx => ?_
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
      exact Hb q (by simp [hq])
    have Hfa : ‖fa p‖ ≤ M := Ha p (by simp)
    have Hfab : ‖fa p - fb p‖ ≤ d := Hab p (by simp)
    have HMpos : 0 ≤ M ^ ps.length := pow_nonneg (by linarith) _
    have e : fa p * Cwprod (ps.map fa) - fb p * Cwprod (ps.map fb)
        = fa p * (Cwprod (ps.map fa) - Cwprod (ps.map fb))
          + (fa p - fb p) * Cwprod (ps.map fb) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h1 := mul_le_mul Hfa HAB (norm_nonneg _) (by linarith)
    have h2 := mul_le_mul Hfab HBb (norm_nonneg _) Hd
    have hlen : (0 : ℝ) ≤ ps.length := Nat.cast_nonneg _
    have haux : 0 ≤ d * M ^ ps.length * (M - 1) :=
      mul_nonneg (mul_nonneg Hd HMpos) (by linarith)
    push_cast
    rw [pow_succ]
    nlinarith

/-- ORACLE: spectral-theory/CEulerProductFull.v : filter_len_le. -/
theorem filter_len_le {A : Type*} (f : A → Bool) (l : List A) :
    (l.filter f).length ≤ l.length := List.length_filter_le f l

/-- ORACLE: spectral-theory/CEulerProductFull.v : primes_upto_len. -/
theorem primes_upto_len (B : ℕ) : (primes_upto B).length ≤ B + 1 := by
  rw [primes_upto, List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

/-! ## 2. real-analysis helpers -/

/-- ORACLE: spectral-theory/CEulerProductFull.v : exp_le. -/
theorem exp_le (x y : ℝ) (H : x ≤ y) : Real.exp x ≤ Real.exp y := Real.exp_le_exp.2 H

/-- ORACLE: spectral-theory/CEulerProductFull.v : Rpower_base_le.
(mathlib's `Real.rpow_le_rpow_of_nonpos`.) -/
theorem Rpower_base_le (a b e : ℝ) (Ha : 0 < a) (Hab : a ≤ b) (He : e ≤ 0) :
    Rpower b e ≤ Rpower a e := by
  rw [Rpower_eq_rpow Ha, Rpower_eq_rpow (Ha.trans_le Hab)]
  exact Real.rpow_le_rpow_of_nonpos Ha Hab He

/-- ORACLE: spectral-theory/CEulerProductFull.v : Un_cv_S. -/
theorem Un_cv_S (f : ℕ → ℝ) (l : ℝ) (H : Tendsto f atTop (𝓝 l)) :
    Tendsto (fun n => f (n + 1)) atTop (𝓝 l) :=
  H.comp (tendsto_add_atTop_nat 1)

/-- ORACLE: spectral-theory/CEulerProductFull.v : CUn_cv_mod0. -/
theorem CUn_cv_mod0 (u : ℕ → ℂ) (l : ℂ) (H : Tendsto u atTop (𝓝 l)) :
    Tendsto (fun n => ‖u n - l‖) atTop (𝓝 0) :=
  tendsto_iff_norm_sub_tendsto_zero.1 H

/-- ORACLE: spectral-theory/CEulerProductFull.v : geom_tail_id.
`(1 − x)⁻¹ − Σ_{k ≤ N} xᵏ = x^{N+1} (1 − x)⁻¹`. -/
theorem geom_tail_id (x : ℂ) (N : ℕ) (Hne : 1 - x ≠ 0) :
    (1 - x)⁻¹ - ∑ k ∈ range (N + 1), x ^ k = x ^ (N + 1) * (1 - x)⁻¹ := by
  have h := geom_sum_mul_neg x (N + 1)
  have hS : ∑ k ∈ range (N + 1), x ^ k = (1 - x ^ (N + 1)) * (1 - x)⁻¹ := by
    rw [← h, mul_assoc, mul_inv_cancel₀ Hne, mul_one]
  rw [hS]; ring

/-! ## 3. the `s`-dependent argument -/

section Full

variable (s : ℂ)

/-- ORACLE (definition): spectral-theory/CEulerProductFull.v : xp. `p^{−s}`. -/
noncomputable def xp (p : ℤ) : ℂ := Cpw (p : ℝ) (-s)

/-- ORACLE (definition): spectral-theory/CEulerProductFull.v : efac.
The Euler factor `(1 − p^{−s})⁻¹`. -/
noncomputable def efac (p : ℤ) : ℂ := (1 - xp s p)⁻¹

/-- ORACLE (definition): spectral-theory/CEulerProductFull.v : cfac.
The truncated factor `Σ_{k ≤ N} p^{−ks}`. -/
noncomputable def cfac (N : ℕ) (p : ℤ) : ℂ := ∑ k ∈ range (N + 1), xp s p ^ k

/-- ORACLE (definition): spectral-theory/CEulerProductFull.v : EF.
`∏_{p ≤ N+1} (1 − p^{−s})⁻¹`. -/
noncomputable def EF (N : ℕ) : ℂ := Cwprod ((primes_upto (N + 1)).map (efac s))

/-- Rocq's section `Let q0 := Rpower 2 (− Re s)`. -/
noncomputable def q0 : ℝ := Rpower 2 (-s.re)

/-- Rocq's section `Let M := /(1 − q0)`. -/
noncomputable def M : ℝ := (1 - q0 s)⁻¹

/-- Rocq's section `Let q := M · q0`. -/
noncomputable def q : ℝ := M s * q0 s

/-- ORACLE: spectral-theory/CEulerProductFull.v : q0_pos. -/
theorem q0_pos : 0 < q0 s := Real.exp_pos _

variable {s} (Hgt : 1 < s.re)
include Hgt

/-- ORACLE: spectral-theory/CEulerProductFull.v : q0_half. -/
theorem q0_half : q0 s < 2⁻¹ := by
  rw [q0, Rpower_eq_rpow two_pos]
  calc (2 : ℝ) ^ (-s.re) < 2 ^ (-1 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
    _ = 2⁻¹ := Real.rpow_neg_one 2

/-- ORACLE: spectral-theory/CEulerProductFull.v : Mpos. -/
theorem Mpos : 0 < M s := by
  have := q0_half Hgt; rw [M]; apply inv_pos.2; linarith

/-- ORACLE: spectral-theory/CEulerProductFull.v : M_def. -/
theorem M_def : M s * (1 - q0 s) = 1 := by
  have := q0_half Hgt; rw [M]; exact inv_mul_cancel₀ (by linarith)

/-- ORACLE: spectral-theory/CEulerProductFull.v : M_ge1. -/
theorem M_ge1 : 1 ≤ M s := by
  have h1 := M_def Hgt; have h2 := Mpos Hgt; have h3 := q0_pos s; nlinarith

/-- ORACLE: spectral-theory/CEulerProductFull.v : q_pos. -/
theorem q_pos : 0 < q s := mul_pos (Mpos Hgt) (q0_pos s)

/-- ORACLE: spectral-theory/CEulerProductFull.v : q_lt1. -/
theorem q_lt1 : q s < 1 := by
  have h1 := M_def Hgt; have h2 := q0_half Hgt; have h3 := Mpos Hgt
  rw [q]; nlinarith

/-- ORACLE: spectral-theory/CEulerProductFull.v : xp_mod_le. -/
theorem xp_mod_le (p : ℤ) (Hp : 2 ≤ (p : ℝ)) : ‖xp s p‖ ≤ q0 s := by
  rw [xp, Cpw_mod, neg_re, q0]
  exact Rpower_base_le 2 p _ two_pos Hp (by linarith)

/-- ORACLE: spectral-theory/CEulerProductFull.v : den_low. -/
theorem den_low (p : ℤ) (Hp : 2 ≤ (p : ℝ)) : 1 - q0 s ≤ ‖1 - xp s p‖ := by
  have HD := norm_sub_norm_le (1 : ℂ) (xp s p)
  rw [norm_one] at HD
  linarith [xp_mod_le Hgt p Hp]

/-- ORACLE: spectral-theory/CEulerProductFull.v : den_ne0. -/
theorem den_ne0 (p : ℤ) (Hp : 2 ≤ (p : ℝ)) : 1 - xp s p ≠ 0 := by
  intro He
  have Hl := den_low Hgt p Hp
  rw [He, norm_zero] at Hl
  linarith [q0_half Hgt]

/-- ORACLE: spectral-theory/CEulerProductFull.v : efac_mod_le. -/
theorem efac_mod_le (p : ℤ) (Hp : 2 ≤ (p : ℝ)) : ‖efac s p‖ ≤ M s := by
  rw [efac, norm_inv, M]
  exact inv_anti₀ (by linarith [q0_half Hgt]) (den_low Hgt p Hp)

/-- ORACLE: spectral-theory/CEulerProductFull.v : cfac_mod_le. -/
theorem cfac_mod_le (N : ℕ) (p : ℤ) (Hp : 2 ≤ (p : ℝ)) : ‖cfac s N p‖ ≤ M s := by
  set t := ‖xp s p‖ with ht
  have Ht0 : 0 ≤ t := norm_nonneg _
  have Htq : t ≤ q0 s := xp_mod_le Hgt p Hp
  have Hh := q0_half Hgt
  have h1 : ‖cfac s N p‖ ≤ ∑ k ∈ range (N + 1), t ^ k := by
    rw [cfac]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp only [norm_pow, ht]
  have h2 : (∑ k ∈ range (N + 1), t ^ k) * (1 - t) = 1 - t ^ (N + 1) := geom_sum_mul_neg t _
  have h3 : ∑ k ∈ range (N + 1), t ^ k ≤ (1 - t)⁻¹ := by
    have hne : (1 - t) ≠ 0 := by linarith
    calc ∑ k ∈ range (N + 1), t ^ k
        = ((∑ k ∈ range (N + 1), t ^ k) * (1 - t)) * (1 - t)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hne, mul_one]
      _ ≤ 1 * (1 - t)⁻¹ := by
          refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 (by linarith))
          rw [h2]; linarith [pow_nonneg Ht0 (N + 1)]
      _ = (1 - t)⁻¹ := one_mul _
  exact h1.trans (h3.trans (inv_anti₀ (by linarith) (by linarith)))

/-- ORACLE: spectral-theory/CEulerProductFull.v : factor_diff_le.
`‖(1 − x)⁻¹ − Σ_{k ≤ N} xᵏ‖ ≤ q0^{N+1} M`. -/
theorem factor_diff_le (N : ℕ) (p : ℤ) (Hp : 2 ≤ (p : ℝ)) :
    ‖efac s p - cfac s N p‖ ≤ q0 s ^ (N + 1) * M s := by
  rw [efac, cfac, geom_tail_id _ _ (den_ne0 Hgt p Hp), norm_mul, norm_pow, norm_inv]
  refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (xp_mod_le Hgt p Hp) _) ?_
    (inv_nonneg.2 (norm_nonneg _)) (pow_nonneg (q0_pos s).le _)
  rw [M]
  exact inv_anti₀ (by linarith [q0_half Hgt]) (den_low Hgt p Hp)

omit Hgt in
/-- ORACLE: spectral-theory/CEulerProductFull.v : cEF_eq. -/
theorem cEF_eq (N : ℕ) : cEF s N = Cwprod ((primes_upto (N + 1)).map (cfac s N)) := rfl

omit Hgt in
theorem two_le_of_mem (B : ℕ) (p : ℤ) (Hin : p ∈ primes_upto B) : 2 ≤ (p : ℝ) := by
  have h1 : (1 : ℤ) < p := (primes_upto_prime B p Hin).one_lt
  have h2 : (2 : ℤ) ≤ p := by omega
  exact_mod_cast h2

/-- ORACLE: spectral-theory/CEulerProductFull.v : EF_cEF_diff. -/
theorem EF_cEF_diff (N : ℕ) :
    ‖EF s N - cEF s N‖ ≤ ((primes_upto (N + 1)).length : ℝ)
      * M s ^ (primes_upto (N + 1)).length * (q0 s ^ (N + 1) * M s) := by
  rw [EF, cEF_eq]
  exact Cwprod_diff_bound _ _ _ _ _ (M_ge1 Hgt)
    (mul_nonneg (pow_nonneg (q0_pos s).le _) (Mpos Hgt).le)
    (fun p hp => efac_mod_le Hgt p (two_le_of_mem _ p hp))
    (fun p hp => cfac_mod_le Hgt N p (two_le_of_mem _ p hp))
    (fun p hp => factor_diff_le Hgt N p (two_le_of_mem _ p hp))

/-- ORACLE: spectral-theory/CEulerProductFull.v : maj_cv0. -/
theorem maj_cv0 :
    Tendsto (fun N : ℕ => M s ^ 2 * (((N + 2 : ℕ) : ℝ) * q s ^ (N + 1))) atTop (𝓝 0) := by
  have hq0 := (q_pos Hgt).le
  have hq1 := q_lt1 Hgt
  have h1 := Un_cv_S _ _ (nqn_cv0 (q s) ⟨hq0, hq1⟩)
  have h2 := Un_cv_S _ _ (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1)
  have h := (h1.add h2).const_mul (M s ^ 2)
  rw [add_zero, mul_zero] at h
  refine h.congr fun N => ?_
  push_cast; ring

/-- ORACLE: spectral-theory/CEulerProductFull.v : EF_cEF_maj. -/
theorem EF_cEF_maj (N : ℕ) :
    ‖EF s N - cEF s N‖ ≤ M s ^ 2 * (((N + 2 : ℕ) : ℝ) * q s ^ (N + 1)) := by
  refine (EF_cEF_diff Hgt N).trans ?_
  set len := (primes_upto (N + 1)).length
  have Hlen : len ≤ N + 2 := primes_upto_len (N + 1)
  have HM1 := M_ge1 Hgt
  have Hq00 := (q0_pos s).le
  have HM0 := (Mpos Hgt).le
  have HpowB : M s ^ len ≤ M s ^ (N + 1) * M s := by
    rw [← pow_succ]; exact pow_le_pow_right₀ HM1 Hlen
  have HlenN : (len : ℝ) ≤ ((N + 2 : ℕ) : ℝ) := by exact_mod_cast Hlen
  have HqB : q s ^ (N + 1) = M s ^ (N + 1) * q0 s ^ (N + 1) := by rw [q, mul_pow]
  calc (len : ℝ) * M s ^ len * (q0 s ^ (N + 1) * M s)
      ≤ ((N + 2 : ℕ) : ℝ) * (M s ^ (N + 1) * M s) * (q0 s ^ (N + 1) * M s) :=
        mul_le_mul_of_nonneg_right (mul_le_mul HlenN HpowB (pow_nonneg HM0 _) (by positivity))
          (mul_nonneg (pow_nonneg Hq00 _) HM0)
    _ = M s ^ 2 * (((N + 2 : ℕ) : ℝ) * q s ^ (N + 1)) := by rw [HqB]; ring

/-- ORACLE: spectral-theory/CEulerProductFull.v : EF_cv.
**The full complex Euler product converges to `zetaC s`** for `Re s > 1`. -/
theorem EF_cv (H0 : 0 < s.re) (H1 : 1 - s ≠ 0) :
    Tendsto (EF s) atTop (𝓝 (zetaC s H0 H1)) := by
  refine CUn_cv_bound _ _ (fun N => M s ^ 2 * (((N + 2 : ℕ) : ℝ) * q s ^ (N + 1))
    + ‖cEF s N - zetaC s H0 H1‖) (fun N => ?_) ?_
  · calc ‖EF s N - zetaC s H0 H1‖
        = ‖(EF s N - cEF s N) + (cEF s N - zetaC s H0 H1)‖ := by congr 1; ring
      _ ≤ _ := (norm_add_le _ _).trans (by have := EF_cEF_maj Hgt N; simp only; linarith)
  · simpa using (maj_cv0 Hgt).add
      (CUn_cv_mod0 _ _ (CEulerProductConv.cEF_cv s Hgt H0 H1))

/-! ## Beyond Rocq: mathlib `cpow` and the repository's `ζ` -/

omit Hgt in
/-- `EF s N = ∏_{p ≤ N+1 prime} (1 − (p : ℂ)^{−s})⁻¹` with mathlib's `cpow`. -/
theorem EF_eq_prod (N : ℕ) :
    EF s N = ∏ p ∈ (range (N + 2)).filter Nat.Prime, (1 - (p : ℂ) ^ (-s))⁻¹ := by
  rw [EF, Cwprod_eq_prod, primes_upto, List.map_map,
    ← List.prod_toFinset _ ((List.nodup_range).filter _), List.toFinset_filter,
    List.toFinset_range]
  refine prod_congr (by
    ext a
    simp only [decide_eq_true_eq, mem_filter, mem_range, Order.lt_add_one_iff,
      and_congr_left_iff]
    intro _; omega) fun p hp => ?_
  have hp' : p.Prime := (mem_filter.1 hp).2
  have hp0 : (0 : ℝ) < ((p : ℤ) : ℝ) := by exact_mod_cast hp'.pos
  simp only [Function.comp, efac, xp, Cpw_eq_cpow hp0]
  push_cast; rfl

/-- **The Euler product of ζ**: `∏_{p ≤ N+1} (1 − p^{−s})⁻¹ → Σ' 1/n^s`
(`TDLean.Zeta.zetaSeries`) for `Re s > 1`. -/
theorem EF_tendsto_zetaSeries :
    Tendsto (fun N => ∏ p ∈ (range (N + 2)).filter Nat.Prime, (1 - (p : ℂ) ^ (-s))⁻¹)
      atTop (𝓝 (TDLean.Zeta.zetaSeries s)) := by
  have H0 : 0 < s.re := by linarith
  have H1 : 1 - s ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  rw [← CZeta.zetaC_eq_zetaSeries s H0 H1 Hgt]
  exact (EF_cv Hgt H0 H1).congr fun N => EF_eq_prod N

end Full

end TDLean.Spectral.CEulerProductFull
