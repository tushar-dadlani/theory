/-
  TDLean.Spectral.DirichletLEuler

  ORACLE: spectral-theory/DirichletLEuler.v

  WHAT IS PROVED. All eighteen Rocq results and the six definitions, for the characters
  `DirichletModP.dchar p g a` mod a prime `p` with primitive root `g` (`ord p g = p − 1`).
  * Discrete log: `firstsat_lt`, `dlog_lt` (`dlog < p − 1`), `pw_mod` (`g^k ≡ g^{k mod (p−1)}`),
    `dlog_mul` (`dlog (uv mod p) = (dlog u + dlog v) mod (p − 1)` for units `u, v`).
  * Complete multiplicativity: `dchar_mul` (`χ(mn) = χ(m)χ(n)`, every `m, n`), `dchar_pow`.
  * Local Euler factor `Llocal p g a q x K = Σ_{k<K} χ(q^k) x^k`: `Llocal_geom`
    (`= Σ_{k<K} (χ(q)x)^k`), `local_euler_factor` (`(1 − χ(q)x)·L_q(x) = 1 − (χ(q)x)^K`).
  * Finite Euler product over lists: `Cwsum`, `Cwprod`, `Cweight`, `statesC` (all exponent
    vectors in `{0..K−1}^{|xs|}`), the list lemmas `Cwsum_app`, `Cwsum_map_scale_l/_r`,
    `Cwsum_map_ext`, `Cwsum_map_flat_map`, `inner_factor_C`, `single_mode`, and
    `euler_product_C` (state sum of `∏ xᵢ^{kᵢ}` = `∏ᵢ Σ_{k<K} xᵢ^k`); with the twist
    `x_q ↦ χ(q) x_q`, `dirichlet_L_euler_product`; `dirichlet_L_function` bundles them with the
    existence of a primitive root.

  TRANSCRIPTION. Rocq `Csum f K`, `Cpow`, `seq 0 K`, `flat_map`, `fold_right` are
  `∑ k ∈ range K`, `^`, `List.range K`, `List.flatMap`, `List.foldr`; `Cwsum = List.sum`,
  `Cwprod = List.prod` (`Cwsum_eq_sum`, `Cwprod_eq_prod`). Rocq's `prime (Z.of_nat p)` is
  `p.Prime`.

  BEYOND ROCQ. The Rocq header leaves the passage to `L(s, χ)` as prose ("assembling the
  infinite product ... stays prose"). Proved here:
  * `local_euler_hasSum`: for `‖x‖ < 1`, `Σ_k χ(q^k) x^k = (1 − χ(q)x)⁻¹` (`K → ∞`), using
    `‖χ‖ ≤ 1` (`CharModulus.Cmod_dchar_le`).
  * `Lhom`: `n ↦ χ(n) n^{−s}` as a `ℕ →*₀ ℂ`, and the **Dirichlet L Euler product** over all
    primes, `∏_q (1 − χ(q) q^{−s})⁻¹ = Σ_n χ(n) n^{−s}` for `Re s > 1`
    (`dirichlet_L_euler_hasProd`, from mathlib's
    `EulerProduct.eulerProduct_completely_multiplicative_hasProd`; mathlib's `LSeries` is not
    used). By `DirichletModP.exists_dchar_eq` this covers every Dirichlet character mod `p`.

  FINDINGS. All true as stated, none vacuous. `dchar_mul` here reuses
  `DirichletModP.dchar_mul` (through mathlib's `DirichletCharacter`), not Rocq's discrete-log
  computation, which is ported separately as `dlog_mul`. Nothing here concerns zeros of `L` or
  primes in progressions. Axioms: the standard three.
-/
import TDLean.Spectral.CharModulus
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed

namespace TDLean.Spectral.DirichletLEuler

open Complex Finset
open TDLean.Spectral.ZmodOrder (pw pw_add pw_pow_ord_mul ord_period firstsat ord pow_inj_below)
open TDLean.Spectral.DirichletModP (dlog dlog_inv dchar dchar_1 dchar_zero)

/-! ## 1. The discrete-log homomorphism -/

/-- ORACLE: spectral-theory/DirichletLEuler.v : firstsat_lt. -/
theorem firstsat_lt (f : ℕ → Bool) (l : List ℕ) (n : ℕ) (hn : 0 < n)
    (hb : ∀ x ∈ l, x < n) : firstsat f l < n := by
  induction l with
  | nil => exact hn
  | cons x l ih =>
    rw [firstsat]
    split_ifs
    · exact hb x (List.mem_cons_self ..)
    · exact ih fun y hy => hb y (List.mem_cons_of_mem _ hy)

/-- ORACLE: spectral-theory/DirichletLEuler.v : dlog_lt. -/
theorem dlog_lt (p g m : ℕ) (hp : 2 ≤ p) : dlog p g m < p - 1 :=
  firstsat_lt _ _ _ (by omega) fun x hx => List.mem_range.1 hx

/-- ORACLE: spectral-theory/DirichletLEuler.v : pw_mod. -/
theorem pw_mod (p g k : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1) (hord : ord p g = p - 1) :
    pw p g k = pw p g (k % (p - 1)) := by
  have hp2 := hp.two_le
  have hpg : pw p g (p - 1) = 1 := by rw [← hord]; exact ord_period p g hp hg
  conv_lhs => rw [← Nat.div_add_mod k (p - 1)]
  rw [pw_add, pw_pow_ord_mul p g (p - 1) _ hp2 hpg, one_mul, pw, Nat.mod_mod]

/-- ORACLE: spectral-theory/DirichletLEuler.v : dlog_mul. -/
theorem dlog_mul (p g u v : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ord p g = p - 1) (hu : 1 ≤ u ∧ u ≤ p - 1) (hv : 1 ≤ v ∧ v ≤ p - 1) :
    dlog p g ((u * v) % p) = (dlog p g u + dlog p g v) % (p - 1) := by
  have hp2 := hp.two_le
  have hnu := ZmodPStar.unit_not_div p u hu.1 hu.2
  have hnv := ZmodPStar.unit_not_div p v hv.1 hv.2
  have huv : 1 ≤ (u * v) % p ∧ (u * v) % p ≤ p - 1 := by
    have hlt := Nat.mod_lt (u * v) (show 0 < p by omega)
    refine ⟨Nat.pos_of_ne_zero fun h => ?_, by omega⟩
    rcases ZmodPStar.prime_mult_nat p u v hp (Nat.dvd_of_mod_eq_zero h) with h' | h'
    · exact hnu h'
    · exact hnv h'
  apply pow_inj_below p g _ _ hp hg (by rw [hord]; exact dlog_lt p g _ hp2)
    (by rw [hord]; exact Nat.mod_lt _ (by omega))
  rw [dlog_inv p g _ hp hg hord huv, ← pw_mod p g _ hp hg hord, pw_add,
    dlog_inv p g u hp hg hord hu, dlog_inv p g v hp hg hord hv]

/-! ## 2. Complete multiplicativity -/

/-- ORACLE: spectral-theory/DirichletLEuler.v : dchar_mul. -/
theorem dchar_mul (p g a m n : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ord p g = p - 1) : dchar p g a (m * n) = dchar p g a m * dchar p g a n :=
  DirichletModP.dchar_mul p g hp hg hord a m n

/-- ORACLE: spectral-theory/DirichletLEuler.v : dchar_pow. `χ(q^k) = χ(q)^k`. -/
theorem dchar_pow (p g a q k : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ord p g = p - 1) : dchar p g a (q ^ k) = dchar p g a q ^ k := by
  induction k with
  | zero => exact dchar_1 p g a hp hg hord
  | succ k ih => rw [pow_succ, dchar_mul p g a _ _ hp hg hord, ih, pow_succ]

/-! ## 3. The local Euler factor -/

/-- ORACLE: spectral-theory/DirichletLEuler.v : Llocal. `Σ_{k<K} χ(q^k) x^k`. -/
noncomputable def Llocal (p g a q : ℕ) (x : ℂ) (K : ℕ) : ℂ :=
  ∑ k ∈ range K, dchar p g a (q ^ k) * x ^ k

/-- ORACLE: spectral-theory/DirichletLEuler.v : Llocal_geom. -/
theorem Llocal_geom (p g a q : ℕ) (x : ℂ) (K : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ord p g = p - 1) :
    Llocal p g a q x K = ∑ k ∈ range K, (dchar p g a q * x) ^ k :=
  sum_congr rfl fun k _ => by rw [dchar_pow p g a q k hp hg hord, mul_pow]

/-- ORACLE: spectral-theory/DirichletLEuler.v : local_euler_factor.
`(1 − χ(q)x)·L_q(x) = 1 − (χ(q)x)^K`. -/
theorem local_euler_factor (p g a q : ℕ) (x : ℂ) (K : ℕ) (hp : p.Prime)
    (hg : 1 ≤ g ∧ g ≤ p - 1) (hord : ord p g = p - 1) :
    (1 - dchar p g a q * x) * Llocal p g a q x K = 1 - (dchar p g a q * x) ^ K := by
  rw [Llocal_geom p g a q x K hp hg hord, mul_neg_geom_sum]

/-- Beyond Rocq: `K → ∞`. For `‖x‖ < 1`, `Σ_k χ(q^k) x^k = (1 − χ(q)x)⁻¹`. -/
theorem local_euler_hasSum (p g a q : ℕ) (x : ℂ) (hx : ‖x‖ < 1) (hp : p.Prime)
    (hg : 1 ≤ g ∧ g ≤ p - 1) (hord : ord p g = p - 1) :
    HasSum (fun k => dchar p g a (q ^ k) * x ^ k) (1 - dchar p g a q * x)⁻¹ := by
  have hn : ‖dchar p g a q * x‖ < 1 := by
    rw [norm_mul]
    calc ‖dchar p g a q‖ * ‖x‖ ≤ 1 * ‖x‖ :=
          mul_le_mul_of_nonneg_right (CharModulus.Cmod_dchar_le p g a q) (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hx
  have h := hasSum_geometric_of_norm_lt_one hn
  convert h using 1
  funext k; rw [dchar_pow p g a q k hp hg hord, mul_pow]

/-! ## 4. The finite Euler product over lists -/

/-- ORACLE: spectral-theory/DirichletLEuler.v : Cwsum. -/
def Cwsum (l : List ℂ) : ℂ := l.foldr (· + ·) 0

/-- ORACLE: spectral-theory/DirichletLEuler.v : Cwprod. -/
def Cwprod (l : List ℂ) : ℂ := l.foldr (· * ·) 1

/-- `Cwsum` is `List.sum`. -/
theorem Cwsum_eq_sum (l : List ℂ) : Cwsum l = l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [Cwsum, List.foldr_cons, ← Cwsum, ih, List.sum_cons]

/-- `Cwprod` is `List.prod`. -/
theorem Cwprod_eq_prod (l : List ℂ) : Cwprod l = l.prod := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [Cwprod, List.foldr_cons, ← Cwprod, ih, List.prod_cons]

/-- ORACLE: spectral-theory/DirichletLEuler.v : Cweight. `∏ xᵢ^{kᵢ}` (zip, truncated). -/
def Cweight : List ℂ → List ℕ → ℂ
  | x :: xs, k :: ks => x ^ k * Cweight xs ks
  | _, _ => 1

/-- ORACLE: spectral-theory/DirichletLEuler.v : statesC.
All exponent vectors with entries `< K`, one entry per element of `xs`. -/
def statesC : List ℂ → ℕ → List (List ℕ)
  | [], _ => [[]]
  | _ :: xs, K => (List.range K).flatMap fun k => (statesC xs K).map (List.cons k)

/-- ORACLE: spectral-theory/DirichletLEuler.v : Cwsum_app. -/
theorem Cwsum_app (l1 l2 : List ℂ) : Cwsum (l1 ++ l2) = Cwsum l1 + Cwsum l2 := by
  simp [Cwsum_eq_sum]

/-- ORACLE: spectral-theory/DirichletLEuler.v : Cwsum_map_scale_l. -/
theorem Cwsum_map_scale_l {A : Type*} (c : ℂ) (f : A → ℂ) (l : List A) :
    Cwsum (l.map fun a => c * f a) = c * Cwsum (l.map f) := by
  induction l with
  | nil => simp [Cwsum]
  | cons a l ih => simp only [List.map_cons, Cwsum, List.foldr_cons] at ih ⊢; rw [ih]; ring

/-- ORACLE: spectral-theory/DirichletLEuler.v : Cwsum_map_scale_r. -/
theorem Cwsum_map_scale_r {A : Type*} (c : ℂ) (f : A → ℂ) (l : List A) :
    Cwsum (l.map fun a => f a * c) = Cwsum (l.map f) * c := by
  induction l with
  | nil => simp [Cwsum]
  | cons a l ih => simp only [List.map_cons, Cwsum, List.foldr_cons] at ih ⊢; rw [ih]; ring

/-- ORACLE: spectral-theory/DirichletLEuler.v : Cwsum_map_ext. -/
theorem Cwsum_map_ext {A : Type*} (f h : A → ℂ) (l : List A) (hfh : ∀ a, f a = h a) :
    Cwsum (l.map f) = Cwsum (l.map h) := by
  rw [show f = h from funext hfh]

/-- ORACLE: spectral-theory/DirichletLEuler.v : Cwsum_map_flat_map. -/
theorem Cwsum_map_flat_map {A B : Type*} (g : B → ℂ) (h : A → List B) (L : List A) :
    Cwsum ((L.flatMap h).map g) = Cwsum (L.map fun a => Cwsum ((h a).map g)) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.flatMap_cons, List.map_append, Cwsum_app, ih, List.map_cons]
    rfl

/-- ORACLE: spectral-theory/DirichletLEuler.v : inner_factor_C. -/
theorem inner_factor_C (x : ℂ) (xs : List ℂ) (K k : ℕ) :
    Cwsum (((statesC xs K).map (List.cons k)).map (Cweight (x :: xs)))
      = x ^ k * Cwsum ((statesC xs K).map (Cweight xs)) := by
  rw [List.map_map, ← Cwsum_map_scale_l]
  rfl

/-- ORACLE: spectral-theory/DirichletLEuler.v : single_mode.
The single-mode partition function is the truncated geometric series. -/
theorem single_mode (x : ℂ) (K : ℕ) :
    ∑ k ∈ range K, x ^ k = Cwsum ((List.range K).map fun k => x ^ k) := by
  rw [Cwsum_eq_sum, ← List.sum_toFinset _ (List.nodup_range), List.toFinset_range]

/-- ORACLE: spectral-theory/DirichletLEuler.v : euler_product_C.
State sum of the weights `∏ xᵢ^{kᵢ}` = product of the truncated geometric series. -/
theorem euler_product_C (xs : List ℂ) (K : ℕ) :
    Cwsum ((statesC xs K).map (Cweight xs))
      = Cwprod (xs.map fun x => ∑ k ∈ range K, x ^ k) := by
  induction xs with
  | nil => simp [statesC, Cweight, Cwsum, Cwprod]
  | cons x xs ih =>
    rw [statesC, Cwsum_map_flat_map]
    rw [Cwsum_map_ext _ (fun k => x ^ k * Cwsum ((statesC xs K).map (Cweight xs))) _
      fun k => inner_factor_C x xs K k]
    rw [Cwsum_map_scale_r, ← single_mode, ih, List.map_cons]
    rfl

/-! ## 5. The Dirichlet L Euler product -/

/-- ORACLE: spectral-theory/DirichletLEuler.v : twist. `(q, x) ↦ χ(q)·x`. -/
noncomputable def twist (p g a : ℕ) (qx : ℕ × ℂ) : ℂ := dchar p g a qx.1 * qx.2

/-- ORACLE: spectral-theory/DirichletLEuler.v : dirichlet_L_euler_product. -/
theorem dirichlet_L_euler_product (p g a : ℕ) (qxs : List (ℕ × ℂ)) (K : ℕ) (hp : p.Prime)
    (hg : 1 ≤ g ∧ g ≤ p - 1) (hord : ord p g = p - 1) :
    Cwsum ((statesC (qxs.map (twist p g a)) K).map (Cweight (qxs.map (twist p g a))))
      = Cwprod (qxs.map fun qx => Llocal p g a qx.1 qx.2 K) := by
  rw [euler_product_C, List.map_map]
  congr 1
  refine List.map_congr_left fun qx _ => ?_
  simp only [Function.comp, twist]
  rw [Llocal_geom p g a qx.1 qx.2 K hp hg hord]

/-- ORACLE: spectral-theory/DirichletLEuler.v : dirichlet_L_function. -/
theorem dirichlet_L_function (p : ℕ) (hp : p.Prime) :
    ∃ g, (1 ≤ g ∧ g ≤ p - 1) ∧ ord p g = p - 1 ∧
      (∀ a m n, dchar p g a (m * n) = dchar p g a m * dchar p g a n) ∧
      (∀ a q k, dchar p g a (q ^ k) = dchar p g a q ^ k) ∧
      (∀ a q x K, (1 - dchar p g a q * x) * Llocal p g a q x K
        = 1 - (dchar p g a q * x) ^ K) ∧
      (∀ a (qxs : List (ℕ × ℂ)) K,
        Cwsum ((statesC (qxs.map (twist p g a)) K).map (Cweight (qxs.map (twist p g a))))
          = Cwprod (qxs.map fun qx => Llocal p g a qx.1 qx.2 K)) := by
  obtain ⟨g, hg, hord⟩ := PrimitiveRoot.units_cyclic p hp
  exact ⟨g, hg, hord, fun a m n => dchar_mul p g a m n hp hg hord,
    fun a q k => dchar_pow p g a q k hp hg hord,
    fun a q x K => local_euler_factor p g a q x K hp hg hord,
    fun a qxs K => dirichlet_L_euler_product p g a qxs K hp hg hord⟩

/-! ## Beyond Rocq: the infinite Euler product of `L(s, χ)` -/

/-- `n ↦ χ(n) n^{−s}` as a completely multiplicative `ℕ →*₀ ℂ`. -/
noncomputable def Lhom (p g a : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ord p g = p - 1) (s : ℂ) : ℕ →*₀ ℂ where
  toFun n := dchar p g a n * (n : ℂ) ^ (-s)
  map_zero' := by rw [dchar_zero p g a 0 (dvd_zero p), zero_mul]
  map_one' := by rw [dchar_1 p g a hp hg hord, Nat.cast_one, one_cpow, one_mul]
  map_mul' m n := by
    rw [dchar_mul p g a m n hp hg hord, Nat.cast_mul, natCast_mul_natCast_cpow]
    ring

theorem Lhom_apply (p g a : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ord p g = p - 1) (s : ℂ) (n : ℕ) :
    Lhom p g a hp hg hord s n = dchar p g a n * (n : ℂ) ^ (-s) := rfl

theorem summable_norm_Lhom (p g a : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ord p g = p - 1) (s : ℂ) (hs : 1 < s.re) :
    Summable (‖Lhom p g a hp hg hord s ·‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    (Real.summable_nat_rpow.2 (show -s.re < -1 by linarith))
  rw [Lhom_apply, norm_mul]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [dchar_zero p g a 0 (dvd_zero p), norm_zero, zero_mul]
    exact Real.rpow_nonneg (Nat.cast_nonneg 0) _
  · rw [norm_natCast_cpow_of_pos hn, neg_re]
    calc ‖dchar p g a n‖ * (n : ℝ) ^ (-s.re) ≤ 1 * (n : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right (CharModulus.Cmod_dchar_le p g a n) (by positivity)
      _ = _ := one_mul _

/-- **The Dirichlet L Euler product** (`Re s > 1`):
`∏_{q prime} (1 − χ(q) q^{−s})⁻¹ = Σ_n χ(n) n^{−s}`, as a `HasProd` over `Nat.Primes`. -/
theorem dirichlet_L_euler_hasProd (p g a : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ord p g = p - 1) (s : ℂ) (hs : 1 < s.re) :
    HasProd (fun q : Nat.Primes => (1 - dchar p g a q * (q : ℂ) ^ (-s))⁻¹)
      (∑' n : ℕ, dchar p g a n * (n : ℂ) ^ (-s)) := by
  have h := EulerProduct.eulerProduct_completely_multiplicative_hasProd
    (summable_norm_Lhom p g a hp hg hord s hs)
  simp only [Lhom_apply] at h
  exact h

/-- The local factor of `dirichlet_L_euler_hasProd` at `q` is the `K → ∞` limit of Rocq's
`Llocal p g a q (q^{−s}) K` (`q ≥ 2`, `Re s > 0`). -/
theorem Llocal_tendsto (p g a q : ℕ) (hq : 2 ≤ q) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ord p g = p - 1) (s : ℂ) (hs : 0 < s.re) :
    Filter.Tendsto (fun K => Llocal p g a q ((q : ℂ) ^ (-s)) K) Filter.atTop
      (nhds (1 - dchar p g a q * (q : ℂ) ^ (-s))⁻¹) := by
  have hx : ‖(q : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_natCast_cpow_of_pos (by omega), neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hq) (by linarith)
  exact (local_euler_hasSum p g a q _ hx hp hg hord).tendsto_sum_nat

end TDLean.Spectral.DirichletLEuler
