/-
  TDLean.Spectral.FinitePoisson

  ORACLE: spectral-theory/FinitePoisson.v

  WHAT IS PROVED. All twenty-five Rocq results: the FINITE Poisson summation formula on
  `ℤ/N`, `N = d·m`, twice. For `f : ℕ → ·` read on `{0, …, N−1}`,
  `Σ_{r<m} (DFT_N f)(r·d) = m · Σ_{a<d} f(a·m)` — summing the DFT over the subgroup `{r·d}`
  gives `m` times the sum of `f` over its annihilator `{a·m}`.
  * Over `ℂ` (`DFTInversion.DFT`, kernel `wc_N = e^{−2πi/N}`): `finite_poisson`, via the
    `Csum` toolkit (`Csum_add`, `Csum_mul_l`, `Csum_zero`, `Csum_decomp`, `Csum_ext_lt`,
    `Csum_swap`, `Csum_split` — Finset facts here), `Cpow_Cmul`, the primitivity of `wc`
    (`wc_primitive`, from `w_primitive` and `wc·w = 1`), `wc_pow_period`, the inner geometric
    sum `Σ_{r<m} wc^{rdk} = m·[m ∣ k]` (`orth_val`), `Csum_delta` and the reindexing
    `sum_multiples`.
  * Over the cyclotomic quotient `ℚ[x]/(Φ_N)` (setoid `req N`, inverse root `wcz = ζ^{N−1}`,
    `DFTInversion.DFT_R`): `finite_poisson_R`, via `req_sub_l`, `rsum_split`, the geometric
    identity `geom_qeval`/`geom_len`, `geom_vanish`, `geom_triv`, `zeta_sub_unit_gen`
    (`ζ^E − 1` is a unit when `N ∤ E`), `rsum_delta0`, `sum_multiples_R`, `orth_val_R`.
  Both are instances of one ring lemma (`poisson_gen`): in a commutative ring, for `ζ` with
  `ζ^{dm} = 1` and `ζ^j − 1` a unit for `0 < j < dm`,
  `Σ_{r<m} Σ_{k<dm} f k ζ^{rdk} = m Σ_{a<d} f(am)`.

  MATHLIB IDENTIFICATIONS. `Csum`, `Cpow`, `Cmul`, `RtoC (INR m)` are `∑ k ∈ range`, `^`, `*`,
  `(m : ℂ)`; Rocq's `(k mod m =? 0)` is `k % m = 0`. `finite_poisson_zmod`: for
  `Φ : ZMod (d·m) → ℂ`, `Σ_{r<m} 𝓕 Φ (r·d) = m · Σ_{a<d} Φ (a·m)` with mathlib's `ZMod.dft`
  (= Rocq `DFT`, wave 14 `DFTInversion.DFT_eq_dft`); mathlib has no finite Poisson formula
  (its `Gaussian.PoissonSummation` is the continuous one, and banned here). `req N` is
  equality in `AdjoinRoot (cyclotomic N ℚ)` (`QPolyQuot.req_iff_mk_eq`);
  `finite_poisson_adjoinRoot` is `finite_poisson_R` there. Wave 3's
  `WalshSampling.poisson_summation` is the analogous identity on `(ℤ/2)³`, not on `ℤ/N`.

  FINDINGS. All true as stated, none vacuous. As the Rocq header says, this is the finite
  formula only: nothing about `Σ_n f(n) = Σ_k f̂(k)` on `ℝ` or the functional equation. The
  Rocq section hypothesis `1 ≤ Nn` is needed only by `zeta_sub_unit_gen`; `req_sub_l`,
  `rsum_split`, `geom_len`, `geom_vanish`, `geom_triv`, `rsum_delta0`, `sum_multiples_R` hold
  for every `Nn` (dropped there). Rocq's "closed under the global context" for
  `finite_poisson_R` has no Lean counterpart (LEDGER §2).
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.DFTConvolution

namespace TDLean.Spectral.FinitePoisson

open Complex Finset Polynomial
open TDLean.Spectral.RootsOfUnity (w w_primitive)
open TDLean.Spectral.DFTInversion (wc wc_w_1 wc_pow_N DFT)

/-! ## The common ring lemmas -/

section General

variable {K : Type*} [CommRing K]

/-- The block reindexing: `Σ_{k<dm} g k · c[m ∣ k] = c Σ_{a<d} g(am)` (for `0 < m`). -/
theorem sum_multiples_gen (g : ℕ → K) (c : K) (d m : ℕ) (hm : 0 < m) :
    ∑ k ∈ range (d * m), g k * (if k % m = 0 then c else 0) = c * ∑ a ∈ range d, g (a * m) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show (d + 1) * m = d * m + m by ring, sum_range_add, ih, sum_range_succ, mul_add]
    congr 1
    rw [sum_eq_single 0]
    · simp [mul_comm]
    · intro i hi hi0
      rw [show (d * m + i) % m = i by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (mem_range.1 hi)],
        if_neg hi0, mul_zero]
    · intro h; exact absurd (mem_range.2 hm) h

variable {ζ : K}

/-- The inner geometric sum: `Σ_{r<m} ζ^{rdk} = m·[m ∣ k]`. -/
theorem orth_gen (d m k : ℕ) (hd : 0 < d) (hm : 0 < m) (hz : ζ ^ (d * m) = 1)
    (hu : ∀ j, 0 < j → j < d * m → IsUnit (ζ ^ j - 1)) :
    ∑ r ∈ range m, ζ ^ (r * d * k) = if k % m = 0 then (m : K) else 0 := by
  have hterm : ∀ r, ζ ^ (r * d * k) = (ζ ^ (d * k)) ^ r := fun r => by
    rw [← pow_mul]; congr 1; ring
  simp_rw [hterm]
  split_ifs with hk
  · have hρ : ζ ^ (d * k) = 1 := by
      obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hk
      rw [hq, ← mul_assoc, pow_mul, hz, one_pow]
    simp [hρ]
  · have hρm : (ζ ^ (d * k)) ^ m = 1 := by
      rw [← pow_mul, show d * k * m = d * m * k by ring, pow_mul, hz, one_pow]
    have hρ : ζ ^ (d * k) = ζ ^ (d * (k % m)) := by
      rw [DFTConvolution.pow_mod_of_pow_eq_one hz (d * k), Nat.mul_mod_mul_left]
    have hunit : IsUnit (ζ ^ (d * k) - 1) := by
      rw [hρ]
      refine hu _ (Nat.mul_pos hd (Nat.pos_of_ne_zero hk)) ?_
      exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt k hm) hd
    have h := mul_geom_sum (ζ ^ (d * k)) m
    rw [hρm, sub_self] at h
    exact (hunit.mul_right_eq_zero).1 h

/-- **Finite Poisson summation in a commutative ring.** -/
theorem poisson_gen (d m : ℕ) (hd : 0 < d) (hm : 0 < m) (hz : ζ ^ (d * m) = 1)
    (hu : ∀ j, 0 < j → j < d * m → IsUnit (ζ ^ j - 1)) (f : ℕ → K) :
    ∑ r ∈ range m, ∑ k ∈ range (d * m), f k * ζ ^ (r * d * k)
      = (m : K) * ∑ a ∈ range d, f (a * m) := by
  rw [sum_comm, ← sum_multiples_gen f (m : K) d m hm]
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_sum, orth_gen d m k hd hm hz hu]

end General

/-! ## Over `ℂ` -/

/-- ORACLE: spectral-theory/FinitePoisson.v : Csum_add. -/
theorem Csum_add (f g : ℕ → ℂ) (N : ℕ) :
    ∑ k ∈ range N, (f k + g k) = ∑ k ∈ range N, f k + ∑ k ∈ range N, g k := sum_add_distrib

/-- ORACLE: spectral-theory/FinitePoisson.v : Csum_mul_l. -/
theorem Csum_mul_l (c : ℂ) (f : ℕ → ℂ) (N : ℕ) :
    ∑ k ∈ range N, c * f k = c * ∑ k ∈ range N, f k := (mul_sum _ _ _).symm

/-- ORACLE: spectral-theory/FinitePoisson.v : Csum_zero. -/
theorem Csum_zero (N : ℕ) : ∑ _k ∈ range N, (0 : ℂ) = 0 := sum_const_zero

/-- ORACLE: spectral-theory/FinitePoisson.v : Csum_decomp. -/
theorem Csum_decomp (f : ℕ → ℂ) (N : ℕ) :
    ∑ k ∈ range (N + 1), f k = f 0 + ∑ i ∈ range N, f (i + 1) := by
  rw [sum_range_succ', add_comm]

/-- ORACLE: spectral-theory/FinitePoisson.v : Csum_ext_lt. -/
theorem Csum_ext_lt (f g : ℕ → ℂ) (N : ℕ) (h : ∀ k, k < N → f k = g k) :
    ∑ k ∈ range N, f k = ∑ k ∈ range N, g k :=
  sum_congr rfl fun k hk => h k (mem_range.1 hk)

/-- ORACLE: spectral-theory/FinitePoisson.v : Csum_swap. -/
theorem Csum_swap (g : ℕ → ℕ → ℂ) (M P : ℕ) :
    ∑ a ∈ range M, ∑ j ∈ range P, g a j = ∑ j ∈ range P, ∑ a ∈ range M, g a j := sum_comm

/-- ORACLE: spectral-theory/FinitePoisson.v : Csum_split. -/
theorem Csum_split (f : ℕ → ℂ) (a b : ℕ) :
    ∑ k ∈ range (a + b), f k = ∑ k ∈ range a, f k + ∑ i ∈ range b, f (a + i) :=
  sum_range_add f a b

/-- ORACLE: spectral-theory/FinitePoisson.v : Cpow_Cmul. -/
theorem Cpow_Cmul (a b : ℂ) (n : ℕ) : (a * b) ^ n = a ^ n * b ^ n := mul_pow a b n

/-- ORACLE: spectral-theory/FinitePoisson.v : wc_primitive. `wc_N^j ≠ 1` for `0 < j < N`. -/
theorem wc_primitive (N j : ℕ) (hj : 0 < j ∧ j < N) : wc N ^ j ≠ 1 := by
  intro h
  have h1 : wc N ^ j * w N ^ j = 1 := by rw [← mul_pow, wc_w_1, one_pow]
  rw [h, one_mul] at h1
  exact w_primitive N j hj h1

/-- ORACLE: spectral-theory/FinitePoisson.v : wc_pow_period. -/
theorem wc_pow_period (N j : ℕ) (hN : 0 < N) : wc N ^ j = wc N ^ (j % N) :=
  DFTConvolution.Cpow_wc_mod N j hN

/-- `wc_N^j − 1` is a unit of `ℂ` for `0 < j < N`. -/
theorem isUnit_wc_pow_sub_one (N j : ℕ) (h0 : 0 < j) (hj : j < N) : IsUnit (wc N ^ j - 1) :=
  isUnit_iff_ne_zero.2 (sub_ne_zero.2 (wc_primitive N j ⟨h0, hj⟩))

/-- ORACLE: spectral-theory/FinitePoisson.v : orth_val.
`Σ_{r<m} wc_{dm}^{rdk} = m·[m ∣ k]`. -/
theorem orth_val (d m k : ℕ) (hd : 0 < d) (hm : 0 < m) :
    ∑ r ∈ range m, wc (d * m) ^ (r * d * k) = if k % m = 0 then (m : ℂ) else 0 :=
  orth_gen d m k hd hm (wc_pow_N _ (Nat.mul_pos hd hm)) (isUnit_wc_pow_sub_one _)

/-- ORACLE: spectral-theory/FinitePoisson.v : Csum_delta.
`Σ_{i<m} h i · c[i = 0] = h 0 · c` for `0 < m`. -/
theorem Csum_delta (h : ℕ → ℂ) (c : ℂ) (m : ℕ) (hm : 0 < m) :
    ∑ i ∈ range m, h i * (if i = 0 then c else 0) = h 0 * c := by
  rw [sum_eq_single 0 (fun i _ hi => by rw [if_neg hi, mul_zero])
    (fun h0 => absurd (mem_range.2 hm) h0), if_pos rfl]

/-- ORACLE: spectral-theory/FinitePoisson.v : sum_multiples. -/
theorem sum_multiples (g : ℕ → ℂ) (d m : ℕ) (hm : 0 < m) :
    ∑ k ∈ range (d * m), g k * (if k % m = 0 then (m : ℂ) else 0)
      = (m : ℂ) * ∑ a ∈ range d, g (a * m) :=
  sum_multiples_gen g _ d m hm

/-- ORACLE: spectral-theory/FinitePoisson.v : finite_poisson.
**Finite Poisson summation on `ℤ/dm`**: `Σ_{r<m} (DFT_{dm} f)(rd) = m · Σ_{a<d} f(am)`. -/
theorem finite_poisson (d m : ℕ) (f : ℕ → ℂ) (hd : 0 < d) (hm : 0 < m) :
    ∑ r ∈ range m, DFT (d * m) f (r * d) = (m : ℂ) * ∑ a ∈ range d, f (a * m) :=
  poisson_gen d m hd hm (wc_pow_N _ (Nat.mul_pos hd hm)) (isUnit_wc_pow_sub_one _) f

/-- `finite_poisson` for mathlib's `ZMod.dft`: for `Φ : ZMod (d·m) → ℂ`,
`Σ_{r<m} 𝓕 Φ (r·d) = m · Σ_{a<d} Φ (a·m)`. -/
theorem finite_poisson_zmod (d m : ℕ) (hd : 0 < d) (hm : 0 < m) (Φ : ZMod (d * m) → ℂ) :
    haveI : NeZero (d * m) := ⟨(Nat.mul_pos hd hm).ne'⟩
    ∑ r ∈ range m, ZMod.dft Φ ((r * d : ℕ) : ZMod (d * m))
      = (m : ℂ) * ∑ a ∈ range d, Φ ((a * m : ℕ) : ZMod (d * m)) := by
  haveI : NeZero (d * m) := ⟨(Nat.mul_pos hd hm).ne'⟩
  have h := finite_poisson d m (fun k => Φ (k : ZMod (d * m))) hd hm
  simp only [DFTInversion.DFT_eq_dft, ZMod.natCast_zmod_val] at h
  exact h

/-! ## Over `ℚ[x]/(Φ_N)` -/

section RGeneric

open TDLean.Spectral.QPoly (qpoly qadd qmul qsub qconst qeval qeval_add qeval_mul qeval_sub
  toPoly toPoly_qsub)
open TDLean.Spectral.QPolyQuot (req zeta rpow req_iff_mk_eq mk_rpow_zeta mk_one
  isPrimitiveRoot_root isUnit_root_pow_sub_one qeval_one zeta_pow_sub_unit)
open TDLean.Spectral.CycloOrthogonality (rsum mk_rsum req_of_qeval qeval_rsum qeval_rpow)
open TDLean.Spectral.QPolyCoeffPIT (qnat)
open TDLean.Spectral.DFTInversion (mk_qadd mk_qmul mk_rpow mk_nil mk_zeta mk_qconst mk_ite wcz
  DFT_R)

variable (Nn : ℕ)

local notation "μ" => AdjoinRoot.mk (cyclotomic Nn ℚ)

theorem mk_qsub (a b : qpoly) : μ (toPoly (qsub a b)) = μ (toPoly a) - μ (toPoly b) := by
  rw [toPoly_qsub, map_sub]

theorem mk_qnat (n : ℕ) : μ (toPoly (qconst (qnat n))) = (n : AdjoinRoot (cyclotomic Nn ℚ)) := by
  rw [mk_qconst, qnat, map_natCast]

/-- ORACLE: spectral-theory/FinitePoisson.v : req_sub_l. -/
theorem req_sub_l (a a' c : qpoly) (H : req Nn a a') : req Nn (qsub a c) (qsub a' c) := by
  rw [req_iff_mk_eq] at H ⊢
  rw [mk_qsub, mk_qsub, H]

/-- ORACLE: spectral-theory/FinitePoisson.v : rsum_split. -/
theorem rsum_split (f : ℕ → qpoly) (a b : ℕ) :
    req Nn (rsum f (a + b)) (qadd (rsum f a) (rsum (fun i => f (a + i)) b)) := by
  rw [req_iff_mk_eq, mk_qadd, mk_rsum, mk_rsum, mk_rsum, sum_range_add]

/-- ORACLE: spectral-theory/FinitePoisson.v : geom_qeval.
`(ρ − 1)·Σ_{r<len} ρ^r = ρ^len − 1`, evaluated at every rational `x`. -/
theorem geom_qeval (rho : qpoly) (len : ℕ) (x : ℚ) :
    qeval (qmul (qsub rho [1]) (rsum (fun r => rpow rho r) len)) x = qeval rho x ^ len - 1 := by
  rw [qeval_mul, qeval_sub, qeval_one, qeval_rsum]
  simp_rw [qeval_rpow]
  exact mul_geom_sum _ _

/-- ORACLE: spectral-theory/FinitePoisson.v : geom_len. -/
theorem geom_len (rho : qpoly) (len : ℕ) :
    req Nn (qmul (qsub rho [1]) (rsum (fun r => rpow rho r) len)) (qsub (rpow rho len) [1]) :=
  req_of_qeval _ _ fun x => by rw [geom_qeval, qeval_sub, qeval_rpow, qeval_one]

/-- ORACLE: spectral-theory/FinitePoisson.v : geom_vanish. -/
theorem geom_vanish (rho : qpoly) (len : ℕ) (Hpow : req Nn (rpow rho len) [1])
    (Hunit : ∃ u, req Nn (qmul u (qsub rho [1])) [1]) :
    req Nn (rsum (fun r => rpow rho r) len) [] := by
  obtain ⟨u, hu⟩ := Hunit
  have hg := (req_iff_mk_eq _ _ _).1 (geom_len Nn rho len)
  rw [req_iff_mk_eq] at Hpow hu ⊢
  rw [mk_qmul, mk_qsub, mk_one] at hu
  rw [mk_qmul, mk_qsub, mk_qsub, Hpow, mk_one, sub_self] at hg
  rw [mk_nil, ← one_mul (μ _), ← hu, mul_assoc, hg, mul_zero]

/-- ORACLE: spectral-theory/FinitePoisson.v : geom_triv. -/
theorem geom_triv (rho : qpoly) (len : ℕ) (Hr : req Nn rho [1]) :
    req Nn (rsum (fun r => rpow rho r) len) (qconst (qnat len)) := by
  rw [req_iff_mk_eq] at Hr ⊢
  rw [mk_rsum, mk_qnat]
  simp only [mk_rpow, Hr, mk_one, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]

/-- ORACLE: spectral-theory/FinitePoisson.v : zeta_sub_unit_gen.
`ζ^E − 1` is a unit whenever `N ∤ E`. -/
theorem zeta_sub_unit_gen (HNg : 1 ≤ Nn) (E : ℕ) (HE : E % Nn ≠ 0) :
    ∃ u, req Nn (qmul u (qsub (rpow zeta E) [1])) [1] := by
  obtain ⟨u, hu⟩ := zeta_pow_sub_unit HNg (E % Nn)
    ⟨Nat.pos_of_ne_zero HE, Nat.mod_lt _ (by omega)⟩
  refine ⟨u, ?_⟩
  rw [req_iff_mk_eq] at hu ⊢
  rw [mk_qmul, mk_qsub, mk_rpow_zeta] at hu ⊢
  rwa [DFTConvolution.pow_mod_of_pow_eq_one (isPrimitiveRoot_root Nn HNg).pow_eq_one E]

/-- ORACLE: spectral-theory/FinitePoisson.v : rsum_delta0.
`Σ_{i<len} h i · c[i = 0] ≡ h 0 · c` for `0 < len`. -/
theorem rsum_delta0 (h : ℕ → qpoly) (c : qpoly) (len : ℕ) (Hlen : 0 < len) :
    req Nn (rsum (fun i => qmul (h i) (if i = 0 then c else [])) len) (qmul (h 0) c) := by
  rw [req_iff_mk_eq, mk_rsum, mk_qmul]
  simp only [mk_qmul, mk_ite, mk_nil]
  rw [sum_eq_single 0 (fun i _ hi => by rw [if_neg hi, mul_zero])
    (fun h0 => absurd (mem_range.2 Hlen) h0), if_pos rfl]

/-- ORACLE: spectral-theory/FinitePoisson.v : sum_multiples_R. -/
theorem sum_multiples_R (g : ℕ → qpoly) (D mm : ℕ) (Hmm : 0 < mm) :
    req Nn (rsum (fun k => qmul (g k) (if k % mm = 0 then qconst (qnat mm) else [])) (D * mm))
      (qmul (qconst (qnat mm)) (rsum (fun a => g (a * mm)) D)) := by
  rw [req_iff_mk_eq, mk_rsum, mk_qmul, mk_rsum]
  simp only [mk_qmul, mk_ite, mk_nil]
  exact sum_multiples_gen _ _ D mm Hmm

/-- `wcz_N^j − 1` is a unit of `ℚ[x]/(Φ_N)` for `0 < j < N`. -/
theorem isUnit_wcz_pow_sub_one (HN : 1 ≤ Nn) (j : ℕ) (h0 : 0 < j) (hj : j < Nn) :
    IsUnit ((AdjoinRoot.root (cyclotomic Nn ℚ) ^ (Nn - 1)) ^ j - 1) := by
  set ρ := AdjoinRoot.root (cyclotomic Nn ℚ)
  have hN : ρ ^ Nn = 1 := (isPrimitiveRoot_root Nn HN).pow_eq_one
  have hinv : (ρ ^ (Nn - 1)) ^ j * ρ ^ j = 1 := by
    rw [← mul_pow, ← pow_succ, Nat.sub_add_cancel HN, hN, one_pow]
  have hu1 : IsUnit ((ρ ^ (Nn - 1)) ^ j) := IsUnit.of_mul_eq_one _ hinv
  have hu2 := isUnit_root_pow_sub_one Nn j HN ⟨h0, hj⟩
  have e : (ρ ^ (Nn - 1)) ^ j - 1 = -((ρ ^ (Nn - 1)) ^ j * (ρ ^ j - 1)) := by
    linear_combination hinv
  rw [e]
  exact (hu1.mul hu2).neg

/-- ORACLE: spectral-theory/FinitePoisson.v : orth_val_R.
`Σ_{r<m} wcz_{dm}^{rdk} ≡ m·[m ∣ k]` in `ℚ[x]/(Φ_{dm})`. -/
theorem orth_val_R (d m : ℕ) (hd : 0 < d) (hm : 0 < m) (k : ℕ) :
    req (d * m) (rsum (fun r => rpow (wcz (d * m)) (r * d * k)) m)
      (if k % m = 0 then qconst (qnat m) else []) := by
  rw [req_iff_mk_eq, mk_rsum, mk_ite, mk_qnat, mk_nil]
  simp only [mk_rpow, DFTConvolution.mk_wcz]
  exact orth_gen d m k hd hm (DFTConvolution.mk_wcz_pow_N _)
    (isUnit_wcz_pow_sub_one _ (Nat.mul_pos hd hm))

/-- ORACLE: spectral-theory/FinitePoisson.v : finite_poisson_R.
Finite Poisson summation over `ℚ[x]/(Φ_{dm})`. -/
theorem finite_poisson_R (d m : ℕ) (f : ℕ → qpoly) (hd : 0 < d) (hm : 0 < m) :
    req (d * m) (rsum (fun r => DFT_R (d * m) f (r * d)) m)
      (qmul (qconst (qnat m)) (rsum (fun a => f (a * m)) d)) := by
  rw [req_iff_mk_eq, mk_rsum, mk_qmul, mk_qnat, mk_rsum]
  simp only [DFT_R, mk_rsum, mk_qmul, mk_rpow, DFTConvolution.mk_wcz]
  exact poisson_gen d m hd hm (DFTConvolution.mk_wcz_pow_N _)
    (isUnit_wcz_pow_sub_one _ (Nat.mul_pos hd hm)) _

/-- `finite_poisson_R` in `AdjoinRoot (cyclotomic (dm) ℚ)`, with `ζ̄ = root^{dm−1}`. -/
theorem finite_poisson_adjoinRoot (d m : ℕ) (hd : 0 < d) (hm : 0 < m)
    (f : ℕ → AdjoinRoot (cyclotomic (d * m) ℚ)) :
    ∑ r ∈ range m, ∑ k ∈ range (d * m),
        f k * (AdjoinRoot.root (cyclotomic (d * m) ℚ) ^ (d * m - 1)) ^ (r * d * k)
      = (m : AdjoinRoot (cyclotomic (d * m) ℚ)) * ∑ a ∈ range d, f (a * m) :=
  poisson_gen d m hd hm (DFTConvolution.mk_wcz_pow_N _)
    (isUnit_wcz_pow_sub_one _ (Nat.mul_pos hd hm)) f

end RGeneric

end TDLean.Spectral.FinitePoisson
