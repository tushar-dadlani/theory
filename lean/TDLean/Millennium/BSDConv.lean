import TDLean.Millennium.BSDHasse
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Absolute convergence of `L(E, s)` on `Re s > 3/2`

**`L_summable`**: for every integral Weierstrass model `W` with `Δ(W) ≠ 0`, the Dirichlet series
`BSD.L W s = Σ aₙ n^{−s}` converges absolutely for `Re s > 3/2`. `L_summable_of_model`: this
covers every model of an elliptic curve over `ℚ`, so `BSD.L` in `BirchSwinnertonDyer` is an honest
convergent series, not a junk value of mathlib's `LSeries`, on that half-plane.

1. `ap_abs_le`: `|a_p| ≤ p` at every prime: a quadratic in `y` has at most two roots mod `p`
   (`card_quad_le_two`), so `#Ẽ(𝔽_p) ≤ 2p + 1`.
2. `apk_good_le`: `|a_{pᵏ}| ≤ (k+1) p^{k/2}` at good `p`. No complex roots: the good recursion
   keeps `a_{p^{k+1}}² − a_p a_{p^{k+1}} a_{pᵏ} + p a_{pᵏ}² = p^{k+1}` (`apk_inv`), and with
   Hasse's `a_p² ≤ 4p` (`ap_sq_le`, BSD-1) this gives `|2a_{p^{k+1}} − a_p a_{pᵏ}| ≤ 2p^{(k+1)/2}`,
   hence the bound by induction.
3. `apk_bad_le`: `|a_{pᵏ}| = |a_p|ᵏ ≤ pᵏ` at bad `p`.
4. `an_mul`, `an_prime_pow`: `aₙ` is multiplicative, so `|aₙ| n^{−σ}` is too (`absTerm`), with
   `|a_{pᵏ}| p^{−kσ} ≤ (k+1) t_pᵏ`, `t_p = p^{1/2−σ}` (good) or `p^{1−σ}` (bad) (`ratio`).
5. `summable_absTerm`: by mathlib's smooth-number Euler product, `Σ_{n<N} |aₙ| n^{−σ}` is at
   most `Π_{p<N} (1 − t_p)^{−2} ≤ exp(2 Σ_p t_p / (1 − 2^{1−σ}))`, and `Σ_p t_p` is bounded by
   `Σₙ n^{1/2−σ}` (finite as `σ > 3/2`) plus a finite sum over the primes dividing `Δ`.

Bad primes are handled with the crude `|a_p| ≤ p` (the true values are `0, ±1`), which is enough
because there are finitely many of them. Classical tier.
-/

namespace TDLean.Millennium.BSD

open WeierstrassCurve Finset

/-! ## 1. `|a_p| ≤ p` at every prime -/

section Trivial

variable {p : ℕ} [hp : Fact p.Prime]
include hp

/-- In a field, `y² + b y = c` has at most two solutions. -/
theorem card_quad_le_two (b c : ZMod p) :
    (univ.filter (fun y : ZMod p => y ^ 2 + b * y = c)).card ≤ 2 := by
  by_cases h : ∃ y₀, y₀ ^ 2 + b * y₀ = c
  · obtain ⟨y₀, hy₀⟩ := h
    have hsub : univ.filter (fun y : ZMod p => y ^ 2 + b * y = c) ⊆ {y₀, -b - y₀} := by
      intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy
      have : (y - y₀) * (y - (-b - y₀)) = 0 := by linear_combination hy - hy₀
      rcases mul_eq_zero.mp this with h | h
      · simp [sub_eq_zero.mp h]
      · simp [sub_eq_zero.mp h]
    exact (card_le_card hsub).trans (card_insert_le _ _)
  · push_neg at h
    have : univ.filter (fun y : ZMod p => y ^ 2 + b * y = c) = ∅ := by
      ext y; simp [h y]
    simp [this]

theorem affine_card_le (W : WeierstrassCurve ℤ) :
    (univ.filter (EqnModP W p)).card ≤ 2 * p := by
  rw [card_filter, Fintype.sum_prod_type]
  calc ∑ x : ZMod p, ∑ y : ZMod p, (if EqnModP W p (x, y) then 1 else 0)
      ≤ ∑ _x : ZMod p, 2 := by
        refine sum_le_sum fun x _ => ?_
        rw [← card_filter]
        have : univ.filter (fun y => EqnModP W p (x, y)) =
            univ.filter (fun y : ZMod p => y ^ 2 + ((W.a₁ : ZMod p) * x + W.a₃) * y =
              x ^ 3 + (W.a₂ : ZMod p) * x ^ 2 + (W.a₄ : ZMod p) * x + (W.a₆ : ZMod p)) := by
          ext y; simp only [mem_filter, mem_univ, true_and, EqnModP]; constructor <;>
            intro h <;> linear_combination h
        rw [this]; exact card_quad_le_two _ _
    _ = 2 * p := by simp [ZMod.card, mul_comm]

/-- **The trivial bound** `|a_p| ≤ p`, good and bad primes alike (at most two `y` per `x`). -/
theorem ap_abs_le (W : WeierstrassCurve ℤ) : |ap W p| ≤ p := by
  have h := affine_card_le (p := p) W
  rw [abs_le]; unfold ap pointCount; constructor <;> push_cast <;> omega

end Trivial

/-! ## 2. Prime powers -/

theorem apk_zero (W : WeierstrassCurve ℤ) (p : ℕ) : apk W p 0 = 1 := by rw [apk]

theorem apk_add_two (W : WeierstrassCurve ℤ) (p k : ℕ) :
    apk W p (k + 2) = apk W p 1 * apk W p (k + 1) - goodIndicator W p * p * apk W p k :=
  apk.eq_3 W p k

theorem apk_one (W : WeierstrassCurve ℤ) (p : ℕ) [NeZero p] : apk W p 1 = ap W p := by
  simp [apk, NeZero.ne p]

theorem apk_bad (W : WeierstrassCurve ℤ) (p : ℕ) (hbad : (p : ℤ) ∣ W.Δ) (k : ℕ) :
    apk W p k = apk W p 1 ^ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => simp [apk]
    | 1, _ => rw [pow_one]
    | k + 2, ih =>
      rw [apk_add_two, ih (k + 1) (by omega)]
      unfold goodIndicator; rw [if_pos hbad]; ring

/-- The determinant invariant of the good recursion:
`a_{p^{k+1}}² − a_p a_{p^{k+1}} a_{p^k} + p a_{p^k}² = p^{k+1}`. -/
theorem apk_inv (W : WeierstrassCurve ℤ) (p : ℕ) (hgood : ¬ (p : ℤ) ∣ W.Δ) (k : ℕ) :
    apk W p (k + 1) ^ 2 - apk W p 1 * apk W p (k + 1) * apk W p k + p * apk W p k ^ 2 =
      (p : ℤ) ^ (k + 1) := by
  induction k with
  | zero => rw [apk_zero]; ring
  | succ k ih =>
    have hrec : apk W p (k + 2) = apk W p 1 * apk W p (k + 1) - p * apk W p k := by
      rw [apk_add_two]
      unfold goodIndicator; rw [if_neg hgood, one_mul]
    rw [hrec, pow_succ]; linear_combination (p : ℤ) * ih

/-- **`|a_{pᵏ}| ≤ (k+1) p^{k/2}`** at a good prime, from `a_p² ≤ 4p` and the invariant. -/
theorem apk_good_le (W : WeierstrassCurve ℤ) (p : ℕ) (hp : p.Prime) (hgood : ¬ (p : ℤ) ∣ W.Δ)
    (k : ℕ) : |(apk W p k : ℝ)| ≤ (k + 1) * Real.sqrt p ^ k := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  set s := Real.sqrt p with hs
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  have ss : s ^ 2 = p := Real.sq_sqrt (Nat.cast_nonneg _)
  have ha2 : (apk W p 1 : ℝ) ^ 2 ≤ 4 * p := by
    have := ap_sq_le W p hp hgood
    rw [apk_one]; exact_mod_cast this
  have habs : |(apk W p 1 : ℝ)| ≤ 2 * s := abs_le_of_sq_le_sq (by nlinarith) (by positivity)
  induction k with
  | zero => simp [apk_zero]
  | succ k ih =>
    have hI := congrArg (fun z : ℤ => (z : ℝ)) (apk_inv W p hgood k)
    push_cast at hI
    set a := (apk W p 1 : ℝ)
    set c := (apk W p k : ℝ)
    set d := (apk W p (k + 1) : ℝ)
    have hsq : (2 * d - a * c) ^ 2 ≤ (2 * s ^ (k + 1)) ^ 2 := by
      have : (2 * s ^ (k + 1)) ^ 2 = 4 * (p : ℝ) ^ (k + 1) := by
        rw [mul_pow, ← pow_mul, mul_comm (k + 1) 2, pow_mul, ss]; norm_num
      rw [this]; nlinarith [sq_nonneg c]
    have h1 : |2 * d - a * c| ≤ 2 * s ^ (k + 1) := abs_le_of_sq_le_sq hsq (by positivity)
    have h2 : |a * c| ≤ 2 * s * ((k + 1) * s ^ k) := by
      rw [abs_mul]; exact mul_le_mul habs ih (abs_nonneg _) (by positivity)
    have h3 : |2 * d| ≤ |2 * d - a * c| + |a * c| := by
      calc |2 * d| = |(2 * d - a * c) + a * c| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    rw [abs_mul, abs_two] at h3
    push_cast
    have : 2 * s * ((k + 1) * s ^ k) = 2 * (k + 1) * s ^ (k + 1) := by ring
    nlinarith

theorem apk_bad_le (W : WeierstrassCurve ℤ) (p : ℕ) (hp : p.Prime) (hbad : (p : ℤ) ∣ W.Δ)
    (k : ℕ) : |(apk W p k : ℝ)| ≤ (p : ℝ) ^ k := by
  haveI : Fact p.Prime := ⟨hp⟩
  rw [apk_bad W p hbad, apk_one]
  push_cast
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (by exact_mod_cast ap_abs_le W) k

/-! ## 3. Multiplicativity of `aₙ` -/

theorem an_one (W : WeierstrassCurve ℤ) : an W 1 = 1 := by simp [an]

theorem an_mul (W : WeierstrassCurve ℤ) {m n : ℕ} (h : Nat.Coprime m n) :
    an W (m * n) = an W m * an W n := by
  unfold an
  rw [Nat.factorization_mul_of_coprime h, Finsupp.prod_add_index_of_disjoint]
  exact h.disjoint_primeFactors

theorem an_prime_pow (W : WeierstrassCurve ℤ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    an W (p ^ k) = apk W p k := by
  unfold an
  rw [hp.factorization_pow, Finsupp.prod_single_index (apk_zero W p)]

/-! ## 4. Summation -/

section Sum

variable (W : WeierstrassCurve ℤ) (σ : ℝ)

/-- `|aₙ| n^{−σ}`, multiplicative in `n`. -/
noncomputable def absTerm (n : ℕ) : ℝ := |(an W n : ℝ)| * (n : ℝ) ^ (-σ)

/-- The ratio governing the local factor at `p`: `p^{1−σ}` at bad primes, `p^{1/2−σ}` at good. -/
noncomputable def ratio (p : ℕ) : ℝ :=
  if (p : ℤ) ∣ W.Δ then (p : ℝ) ^ (1 - σ) else (p : ℝ) ^ (1 / 2 - σ)

theorem absTerm_nonneg (n : ℕ) : 0 ≤ absTerm W σ n := by unfold absTerm; positivity

theorem absTerm_one : absTerm W σ 1 = 1 := by simp [absTerm, an_one]

theorem absTerm_mul {m n : ℕ} (h : Nat.Coprime m n) :
    absTerm W σ (m * n) = absTerm W σ m * absTerm W σ n := by
  unfold absTerm
  rw [an_mul W h]; push_cast
  rw [abs_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]; ring

theorem rpow_pow_comm' (x : ℝ) (hx : 0 ≤ x) (k : ℕ) (y : ℝ) : ((x ^ k) ^ y) = (x ^ y) ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hx, ← Real.rpow_mul hx, mul_comm]

theorem ratio_nonneg (p : ℕ) : 0 ≤ ratio W σ p := by
  unfold ratio; split_ifs <;> positivity

theorem ratio_le (hσ : 1 < σ) {p : ℕ} (hp : p.Prime) : ratio W σ p ≤ 2 ^ (1 - σ) := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h1 : (p : ℝ) ^ (1 - σ) ≤ 2 ^ (1 - σ) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) h2 (by linarith)
  unfold ratio; split_ifs
  · exact h1
  · exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans h1

theorem absTerm_prime_pow_le {p : ℕ} (hp : p.Prime) (k : ℕ) :
    absTerm W σ (p ^ k) ≤ (k + 1) * ratio W σ p ^ k := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  unfold absTerm ratio
  rw [an_prime_pow W hp, Nat.cast_pow, rpow_pow_comm' _ hp0.le]
  split_ifs with hbad
  · calc |(apk W p k : ℝ)| * ((p : ℝ) ^ (-σ)) ^ k ≤ (p : ℝ) ^ k * ((p : ℝ) ^ (-σ)) ^ k :=
          mul_le_mul_of_nonneg_right (apk_bad_le W p hp hbad k) (by positivity)
      _ = 1 * ((p : ℝ) ^ (1 - σ)) ^ k := by
          rw [← mul_pow, sub_eq_add_neg, Real.rpow_add hp0, Real.rpow_one, one_mul]
      _ ≤ (k + 1) * ((p : ℝ) ^ (1 - σ)) ^ k := by
          gcongr; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  · calc |(apk W p k : ℝ)| * ((p : ℝ) ^ (-σ)) ^ k
          ≤ ((k + 1) * Real.sqrt p ^ k) * ((p : ℝ) ^ (-σ)) ^ k :=
          mul_le_mul_of_nonneg_right (apk_good_le W p hp hbad k) (by positivity)
      _ = (k + 1) * ((p : ℝ) ^ (1 / 2 - σ)) ^ k := by
          rw [mul_assoc, ← mul_pow, Real.sqrt_eq_rpow, sub_eq_add_neg, Real.rpow_add hp0]

/-- `Σₖ (k+1) tᵏ = (1 − t)^{−2}`. -/
theorem hasSum_succ_mul_geometric {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    HasSum (fun k : ℕ => ((k : ℝ) + 1) * t ^ k) (((1 - t)⁻¹) ^ 2) := by
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one (r := t)
    (by rwa [Real.norm_eq_abs, abs_of_nonneg h0])).add (hasSum_geometric_of_lt_one h0 h1)
  convert h using 1
  · funext k; ring
  · have : (1 - t) ≠ 0 := by linarith
    field_simp; ring

/-- The local factor `Σₖ |a_{pᵏ}| p^{−kσ}` is at most `exp(2 t_p / (1 − 2^{1−σ}))`. -/
theorem local_le (hσ : 1 < σ) {p : ℕ} (hp : p.Prime) :
    Summable (fun k => absTerm W σ (p ^ k)) ∧
    ∑' k, absTerm W σ (p ^ k) ≤ Real.exp (2 * ratio W σ p / (1 - 2 ^ (1 - σ))) := by
  set t := ratio W σ p
  set τ : ℝ := 2 ^ (1 - σ)
  have ht0 : 0 ≤ t := ratio_nonneg W σ p
  have htτ : t ≤ τ := ratio_le W σ hσ hp
  have hτ : τ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hG := hasSum_succ_mul_geometric ht0 (htτ.trans_lt hτ)
  have hS : Summable (fun k => absTerm W σ (p ^ k)) :=
    hG.summable.of_nonneg_of_le (fun k => absTerm_nonneg W σ _) (absTerm_prime_pow_le W σ hp)
  refine ⟨hS, (hasSum_le (absTerm_prime_pow_le W σ hp) hS.hasSum hG).trans ?_⟩
  have h1t : 0 < 1 - t := by linarith
  have h1τ : 0 < 1 - τ := by linarith
  have hinv : (1 - t)⁻¹ ≤ Real.exp (t / (1 - τ)) := by
    calc (1 - t)⁻¹ = t / (1 - t) + 1 := by field_simp; ring
      _ ≤ Real.exp (t / (1 - t)) := Real.add_one_le_exp _
      _ ≤ Real.exp (t / (1 - τ)) := Real.exp_le_exp.mpr
          (div_le_div_of_nonneg_left ht0 h1τ (by linarith))
  calc ((1 - t)⁻¹) ^ 2 ≤ Real.exp (t / (1 - τ)) ^ 2 :=
        pow_le_pow_left₀ (inv_nonneg.mpr h1t.le) hinv 2
    _ = Real.exp (2 * t / (1 - τ)) := by rw [sq, ← Real.exp_add]; ring_nf

/-- The ratios sum to a bounded amount: `Σ_{p<N} t_p ≤ Σₙ n^{1/2−σ} + Σ_{p ∣ Δ} p^{1−σ}`. -/
theorem sum_ratio_le (hΔ : W.Δ ≠ 0) (hσ : 3 / 2 < σ) (N : ℕ) :
    ∑ p ∈ N.primesBelow, ratio W σ p ≤
      (∑' n : ℕ, (n : ℝ) ^ (1 / 2 - σ)) + ∑ p ∈ W.Δ.natAbs.primeFactors, (p : ℝ) ^ (1 - σ) := by
  set PF := W.Δ.natAbs.primeFactors
  have hpt : ∀ p ∈ N.primesBelow, ratio W σ p ≤
      (p : ℝ) ^ (1 / 2 - σ) + if p ∈ PF then (p : ℝ) ^ (1 - σ) else 0 := by
    intro p hp
    have hpp := (Nat.mem_primesBelow.mp hp).2
    unfold ratio
    split_ifs with hbad hmem hmem
    · linarith [Real.rpow_nonneg (Nat.cast_nonneg p) (1 / 2 - σ)]
    · exact absurd (Nat.mem_primeFactors.mpr ⟨hpp, Int.natCast_dvd.mp hbad,
        Int.natAbs_ne_zero.mpr hΔ⟩) hmem
    · linarith [Real.rpow_nonneg (Nat.cast_nonneg p) (1 - σ)]
    · simp
  have hsum : Summable (fun n : ℕ => (n : ℝ) ^ (1 / 2 - σ)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  calc ∑ p ∈ N.primesBelow, ratio W σ p
      ≤ ∑ p ∈ N.primesBelow, ((p : ℝ) ^ (1 / 2 - σ) + if p ∈ PF then (p : ℝ) ^ (1 - σ) else 0) :=
        sum_le_sum hpt
    _ = ∑ p ∈ N.primesBelow, (p : ℝ) ^ (1 / 2 - σ) +
          ∑ p ∈ N.primesBelow ∩ PF, (p : ℝ) ^ (1 - σ) := by
        rw [sum_add_distrib, sum_ite_mem]
    _ ≤ _ := by
        refine add_le_add
          (hsum.sum_le_tsum _ (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) _))
          (sum_le_sum_of_subset_of_nonneg inter_subset_right
            (fun i _ _ => Real.rpow_nonneg (Nat.cast_nonneg i) _))

/-- **`Σ |aₙ| n^{−σ}` converges for `σ > 3/2`.** -/
theorem summable_absTerm (hΔ : W.Δ ≠ 0) (hσ : 3 / 2 < σ) : Summable (absTerm W σ) := by
  have hσ1 : 1 < σ := by linarith
  set τ : ℝ := 2 ^ (1 - σ)
  have h1τ : 0 < 1 - τ := by
    have : τ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    linarith
  set B := (∑' n : ℕ, (n : ℝ) ^ (1 / 2 - σ)) + ∑ p ∈ W.Δ.natAbs.primeFactors, (p : ℝ) ^ (1 - σ)
  refine summable_of_sum_range_le (c := Real.exp (2 * B / (1 - τ)))
    (absTerm_nonneg W σ) fun N => ?_
  obtain ⟨-, hH⟩ := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    (f := absTerm W σ) (absTerm_one W σ) (absTerm_mul W σ)
    (fun hp => by simpa [Real.norm_eq_abs, abs_of_nonneg (absTerm_nonneg W σ _)]
      using (local_le W σ hσ1 hp).1) N
  replace hH := (hasSum_subtype_iff_indicator (f := absTerm W σ)).mp hH
  have hle : ∀ i ∈ range N, absTerm W σ i ≤ (N.smoothNumbers).indicator (absTerm W σ) i := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · have : absTerm W σ 0 = 0 := by
        simp [absTerm, Real.zero_rpow (by linarith : -σ ≠ 0)]
      rw [this]; exact Set.indicator_nonneg (fun n _ => absTerm_nonneg W σ n) 0
    · rw [Set.indicator_of_mem (Nat.mem_smoothNumbers_of_lt hi0 (mem_range.mp hi))]
  calc ∑ i ∈ range N, absTerm W σ i
      ≤ ∑ i ∈ range N, (N.smoothNumbers).indicator (absTerm W σ) i := sum_le_sum hle
    _ ≤ ∏ p ∈ N.primesBelow, ∑' k, absTerm W σ (p ^ k) :=
        sum_le_hasSum _ (fun n _ => Set.indicator_nonneg (fun n _ => absTerm_nonneg W σ n) n) hH
    _ ≤ ∏ p ∈ N.primesBelow, Real.exp (2 * ratio W σ p / (1 - τ)) :=
        prod_le_prod (fun p _ => tsum_nonneg fun k => absTerm_nonneg W σ _)
          (fun p hp => (local_le W σ hσ1 (Nat.mem_primesBelow.mp hp).2).2)
    _ = Real.exp (2 * (∑ p ∈ N.primesBelow, ratio W σ p) / (1 - τ)) := by
        rw [← Real.exp_sum, mul_sum, div_eq_mul_inv, sum_mul]; simp only [div_eq_mul_inv]
    _ ≤ Real.exp (2 * B / (1 - τ)) := by
        gcongr; exact sum_ratio_le W σ hΔ hσ N

end Sum

/-! ## 5. Absolute convergence of `L(E, s)` -/

/-- **`L(E, s)` converges absolutely on `Re s > 3/2`.** -/
theorem L_summable (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) {s : ℂ} (hs : 3 / 2 < s.re) :
    LSeriesSummable (fun n => (an W n : ℂ)) s := by
  refine Summable.of_norm_bounded (summable_absTerm W s.re hΔ hs) fun n => ?_
  rw [LSeries.norm_term_eq]
  split_ifs with hn
  · exact absTerm_nonneg W _ n
  · rw [absTerm, Complex.norm_intCast, Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]

theorem L_hasSum (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) {s : ℂ} (hs : 3 / 2 < s.re) :
    LSeriesHasSum (fun n => (an W n : ℂ)) s (L W s) :=
  (L_summable W hΔ hs).LSeriesHasSum

/-- An integral model of an elliptic curve over `ℚ` has `Δ ≠ 0`. -/
theorem IsModelOf.disc_ne_zero {W : WeierstrassCurve ℤ} {E : WeierstrassCurve ℚ}
    (h : IsModelOf W E) (hE : E.IsElliptic) : W.Δ ≠ 0 := by
  obtain ⟨C, hC⟩ := h
  intro h0
  have h1 : (W.baseChange ℚ).Δ = 0 := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, h0, map_zero]
  rw [← hC, WeierstrassCurve.variableChange_Δ] at h1
  have := hE.isUnit.ne_zero
  simp_all

/-- In particular the `L` of `BirchSwinnertonDyer`, at any model of an elliptic curve, converges
absolutely on `Re s > 3/2`. -/
theorem L_summable_of_model {W : WeierstrassCurve ℤ} {E : WeierstrassCurve ℚ}
    (h : IsModelOf W E) (hE : E.IsElliptic) {s : ℂ} (hs : 3 / 2 < s.re) :
    LSeriesSummable (fun n => (an W n : ℂ)) s :=
  L_summable W (h.disc_ne_zero hE) hs

end TDLean.Millennium.BSD
