/-
  TDLean.Spectral.CIntegral

  ORACLE: spectral-theory/CIntegral.v

  What is proved. For `f : ℚ → ℚ` that is `L`-Lipschitz (`L : ℕ`), the left dyadic Riemann
  sums `R k = 2^{-k} Σ_{j < 2^k} f (j 2^{-k})` satisfy the doubling estimate
  `|R k - R (k+1)| ≤ B k - B (k+1)` with `B k = 2^{-k} L / 2`, which telescopes to
  `|R i - R (i+d)| ≤ B i - B (i+d)`; with the explicit modulus `N = L p` they are Cauchy at
  rate `1/p`, so they converge (`cintegral_cv`) to a real `cintegral f`, and
  `|cintegral f| ≤ Bd` whenever `|f| ≤ Bd` on `[0,1) ∩ ℚ`. Plus the list / rational helper
  lemmas of the Rocq file (`qsum_pair`, `qsum_map_const_len`, `mesh_S`, `sample_odd`, …).

  mathlib identifications.
  * `cvQ` is `Tendsto` of the cast sequence (`CRealCv.cvQ_iff_tendsto`); `qsum` over
    `seq 0 n = List.range n` is `∑ j ∈ range n` (`qsum_range`).
  * **`cintegral f` is the Lebesgue/Riemann integral.** If `F : ℝ → ℝ` is Lipschitz and
    agrees with `f` on ℚ, the dyadic sums converge to `∫ x in 0..1, F x` with error
    `≤ K 2^{-k}` (`R_tendsto_integral`), so `cintegral f = ∫ x in 0..1, F x`
    (`cintegral_eq_integral`). Such an `F` always exists, `L`-Lipschitz
    (`exists_lipschitz_extension`, via mathlib's McShane extension
    `LipschitzOnWith.extend_real`); headline `cintegral_eq_integral_of_lipschitz`.

  Transcription. Rocq's `CReal` limit is `ℝ` and `cintegral` is `limUnder` of the sums; the
  Rocq definition is `projT1` of `cvQ_of_regular`, and both are the (unique) limit.
  **Axiom asymmetry (LEDGER §2):** the Rocq file is closed under the global context and
  computes the integral as constructive data; the Lean statements are classical (tier L1).

  Findings.
  * All 36 statements are correct.
  * `f_proper`, `qeq_le`, `inject_Z_1`, `inject_Z_2` are setoid bookkeeping for Rocq's `Q`
    (where `==` is not `=`); over Lean's normalised `ℚ` they are `congrArg` / `le_of_eq` /
    casts.
  * `Rsum_abs_le` needs no Lipschitz hypothesis (proved without it). `cintegral_abs_le`
    needs it only to have a limit.
  * The header's "the Gaussian integral / Γ wait on this" is context only; this file is
    the integral on `[0,1]` of a Lipschitz function, nothing more.
  No `Admitted` in the Rocq file. All 36 Rocq results have counterparts below.
-/
import TDLean.Spectral.PrimonGas
import TDLean.Spectral.CRealCv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Rat.Cast.Order

namespace TDLean.Spectral.CIntegral

open TDLean.Spectral.PrimonGas TDLean.Spectral.CRealCv Filter Topology Finset

/-- ORACLE: spectral-theory/CIntegral.v : cvQ_opp. -/
theorem cvQ_opp (a : ℕ → ℚ) (x : ℝ) (h : cvQ a x) : cvQ (fun n => -a n) (-x) := by
  rw [cvQ_iff_tendsto] at *
  simpa using h.neg

/-- ORACLE: spectral-theory/CIntegral.v : qinv_anti. -/
theorem qinv_anti {a b : ℚ} (ha : 0 < a) (hab : a ≤ b) : b⁻¹ ≤ a⁻¹ := inv_anti₀ ha hab

/-- ORACLE: spectral-theory/CIntegral.v : qabs_qsum. -/
theorem qabs_qsum (l : List ℚ) : |qsum l| ≤ qsum (l.map abs) := by
  induction l with
  | nil => simp [qsum]
  | cons a l ih =>
    simp only [qsum, List.map_cons]
    exact (abs_add_le _ _).trans (by linarith)

/-- ORACLE: spectral-theory/CIntegral.v : qsum_map_le. -/
theorem qsum_map_le (a b : ℕ → ℚ) (l : List ℕ) (H : ∀ j ∈ l, a j ≤ b j) :
    qsum (l.map a) ≤ qsum (l.map b) := by
  induction l with
  | nil => simp [qsum]
  | cons x l ih =>
    simp only [qsum, List.map_cons]
    exact add_le_add (H x (by simp)) (ih fun j hj => H j (by simp [hj]))

/-- ORACLE: spectral-theory/CIntegral.v : qsum_map_ext. -/
theorem qsum_map_ext (a b : ℕ → ℚ) (l : List ℕ) (H : ∀ j ∈ l, a j = b j) :
    qsum (l.map a) = qsum (l.map b) := by
  rw [List.map_congr_left H]

/-- ORACLE: spectral-theory/CIntegral.v : qsum_map_sub. -/
theorem qsum_map_sub (a b : ℕ → ℚ) (l : List ℕ) :
    qsum (l.map fun j => a j - b j) = qsum (l.map a) - qsum (l.map b) := by
  induction l with
  | nil => simp [qsum]
  | cons x l ih => simp only [qsum, List.map_cons, ih]; ring

/-- ORACLE: spectral-theory/CIntegral.v : qsum_map_scale. -/
theorem qsum_map_scale (c : ℚ) (a : ℕ → ℚ) (l : List ℕ) :
    qsum (l.map fun j => c * a j) = c * qsum (l.map a) := qsum_map_scale_l c a l

/-- ORACLE: spectral-theory/CIntegral.v : inject_Z_S. -/
theorem inject_Z_S (n : ℕ) : (((n + 1 : ℕ) : ℤ) : ℚ) = ((n : ℤ) : ℚ) + 1 := by push_cast; ring

/-- ORACLE: spectral-theory/CIntegral.v : qsum_map_const_len. -/
theorem qsum_map_const_len (c : ℚ) (l : List ℕ) :
    qsum (l.map fun _ => c) = (l.length : ℚ) * c := by
  induction l with
  | nil => simp [qsum]
  | cons x l ih => simp only [qsum, List.map_cons, ih, List.length_cons]; push_cast; ring

/-- `qsum` over `seq 0 n` (= `List.range n`) is a `Finset.range` sum. -/
theorem qsum_range (G : ℕ → ℚ) (n : ℕ) :
    qsum ((List.range n).map G) = ∑ i ∈ range n, G i := by
  induction n with
  | zero => simp [qsum]
  | succ n ih => rw [List.range_succ, List.map_append, qsum_app, ih, sum_range_succ]; simp [qsum]

theorem sum_pair (G : ℕ → ℚ) (n : ℕ) :
    ∑ i ∈ range (2 * n), G i = ∑ j ∈ range n, (G (2 * j) + G (2 * j + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]
    ring

/-- ORACLE: spectral-theory/CIntegral.v : qsum_pair. -/
theorem qsum_pair (G : ℕ → ℚ) (n : ℕ) :
    qsum ((List.range (2 * n)).map G)
      = qsum ((List.range n).map fun j => G (2 * j) + G (2 * j + 1)) := by
  rw [qsum_range, qsum_range, sum_pair]

/-- ORACLE: spectral-theory/CIntegral.v : pow2_ge. -/
theorem pow2_ge (n : ℕ) : n + 1 ≤ 2 ^ n := by
  have := @Nat.lt_two_pow_self n; omega

/-- ORACLE: spectral-theory/CIntegral.v : inject_Z_2. -/
theorem inject_Z_2 : ((2 : ℤ) : ℚ) = 2 := by norm_num

/-- ORACLE: spectral-theory/CIntegral.v : inject_Z_1. -/
theorem inject_Z_1 : ((1 : ℤ) : ℚ) = 1 := by norm_num

/-- ORACLE: spectral-theory/CIntegral.v : qeq_le. (Setoid bookkeeping in Rocq.) -/
theorem qeq_le (a b : ℚ) (h : a = b) : a ≤ b := h.le

section Integral

variable (f : ℚ → ℚ) (L : ℕ)

/-- The Lipschitz hypothesis of the Rocq section. -/
def Lip : Prop := ∀ x y, |f x - f y| ≤ (L : ℚ) * |x - y|

/-- ORACLE: spectral-theory/CIntegral.v : Ln_nonneg. -/
theorem Ln_nonneg : (0 : ℚ) ≤ L := Nat.cast_nonneg L

/-- ORACLE: spectral-theory/CIntegral.v : f_proper. Trivial over Lean's `ℚ` (no setoid). -/
theorem f_proper (x y : ℚ) (h : x = y) : f x = f y := congrArg f h

/-- `2^k` as a rational. -/
def pow2 (k : ℕ) : ℚ := ((2 ^ k : ℕ) : ℚ)
/-- The dyadic mesh `2^{-k}`. -/
def mesh (k : ℕ) : ℚ := (pow2 k)⁻¹
/-- The sample point `j 2^{-k}`. -/
def sample (k j : ℕ) : ℚ := (j : ℚ) * mesh k

theorem pow2_eq (k : ℕ) : pow2 k = 2 ^ k := by simp [pow2]

/-- ORACLE: spectral-theory/CIntegral.v : pow2_pos. -/
theorem pow2_pos (k : ℕ) : 0 < pow2 k := by rw [pow2_eq]; positivity

/-- ORACLE: spectral-theory/CIntegral.v : pow2_neq. -/
theorem pow2_neq (k : ℕ) : pow2 k ≠ 0 := (pow2_pos k).ne'

/-- ORACLE: spectral-theory/CIntegral.v : mesh_pos. -/
theorem mesh_pos (k : ℕ) : 0 < mesh k := inv_pos.2 (pow2_pos k)

/-- ORACLE: spectral-theory/CIntegral.v : pow2_mesh. -/
theorem pow2_mesh (k : ℕ) : pow2 k * mesh k = 1 := mul_inv_cancel₀ (pow2_neq k)

/-- ORACLE: spectral-theory/CIntegral.v : pow2_S. -/
theorem pow2_S (k : ℕ) : pow2 (k + 1) = 2 * pow2 k := by rw [pow2_eq, pow2_eq, pow_succ]; ring

/-- ORACLE: spectral-theory/CIntegral.v : mesh_S. -/
theorem mesh_S (k : ℕ) : mesh (k + 1) = 1 / 2 * mesh k := by
  rw [mesh, mesh, pow2_S, mul_inv]; ring

theorem mesh_eq_two_mul (k : ℕ) : mesh k = 2 * mesh (k + 1) := by rw [mesh_S]; ring

/-- ORACLE: spectral-theory/CIntegral.v : mesh_le. -/
theorem mesh_le {i j : ℕ} (h : i ≤ j) : mesh j ≤ mesh i :=
  inv_anti₀ (pow2_pos i) (by rw [pow2_eq, pow2_eq]; exact pow_le_pow_right₀ (by norm_num) h)

/-- ORACLE: spectral-theory/CIntegral.v : sample_even. -/
theorem sample_even (k j : ℕ) : sample (k + 1) (2 * j) = sample k j := by
  rw [sample, sample, mesh_S]; push_cast; ring

/-- ORACLE: spectral-theory/CIntegral.v : sample_odd. -/
theorem sample_odd (k j : ℕ) : sample (k + 1) (2 * j + 1) = sample k j + mesh (k + 1) := by
  rw [sample, sample, mesh_S]; push_cast; ring

/-- The left dyadic Riemann sum. -/
def R (k : ℕ) : ℚ := mesh k * qsum ((List.range (2 ^ k)).map fun j => f (sample k j))

theorem R_eq_sum (k : ℕ) : R f k = mesh k * ∑ j ∈ range (2 ^ k), f (sample k j) := by
  rw [R, qsum_range]

/-- ORACLE: spectral-theory/CIntegral.v : R_diff. -/
theorem R_diff (k : ℕ) :
    R f k - R f (k + 1) = mesh (k + 1) *
      qsum ((List.range (2 ^ k)).map fun j => f (sample k j) - f (sample k j + mesh (k + 1))) := by
  rw [R_eq_sum, R_eq_sum, qsum_range, pow_succ, mul_comm (2 ^ k) 2, sum_pair]
  simp only [sample_even, sample_odd]
  rw [mesh_eq_two_mul k, sum_add_distrib, sum_sub_distrib]
  ring

/-- The telescoping bound `2^{-k} L / 2`. -/
def B (k : ℕ) : ℚ := mesh k * (1 / 2 * L)

/-- ORACLE: spectral-theory/CIntegral.v : B_nonneg. -/
theorem B_nonneg (k : ℕ) : 0 ≤ B L k := mul_nonneg (mesh_pos k).le (by positivity)

/-- ORACLE: spectral-theory/CIntegral.v : B_le. -/
theorem B_le {i j : ℕ} (h : i ≤ j) : B L j ≤ B L i :=
  mul_le_mul_of_nonneg_right (mesh_le h) (by positivity)

variable {f L}

/-- ORACLE: spectral-theory/CIntegral.v : doubling. -/
theorem doubling (Hlip : Lip f L) (k : ℕ) : |R f k - R f (k + 1)| ≤ B L k - B L (k + 1) := by
  rw [R_diff, qsum_range, abs_mul, abs_of_pos (mesh_pos _)]
  have hsum : |∑ j ∈ range (2 ^ k), (f (sample k j) - f (sample k j + mesh (k + 1)))|
      ≤ ∑ _j ∈ range (2 ^ k), (L : ℚ) * mesh (k + 1) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    have := Hlip (sample k j) (sample k j + mesh (k + 1))
    rwa [show sample k j - (sample k j + mesh (k + 1)) = -mesh (k + 1) by ring, abs_neg,
      abs_of_pos (mesh_pos _)] at this
  rw [sum_const, card_range, nsmul_eq_mul] at hsum
  have h1 : ((2 ^ k : ℕ) : ℚ) * mesh (k + 1) = 1 / 2 := by
    rw [mesh, pow2_eq]; push_cast; rw [pow_succ]; field_simp
  calc mesh (k + 1) * |∑ j ∈ range (2 ^ k), (f (sample k j) - f (sample k j + mesh (k + 1)))|
      ≤ mesh (k + 1) * (((2 ^ k : ℕ) : ℚ) * (L * mesh (k + 1))) :=
        mul_le_mul_of_nonneg_left hsum (mesh_pos _).le
    _ = L * mesh (k + 1) * (((2 ^ k : ℕ) : ℚ) * mesh (k + 1)) := by ring
    _ = B L k - B L (k + 1) := by rw [h1, B, B, mesh_eq_two_mul k]; ring

/-- ORACLE: spectral-theory/CIntegral.v : tele. -/
theorem tele (Hlip : Lip f L) (d i : ℕ) : |R f i - R f (i + d)| ≤ B L i - B L (i + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    calc |R f i - R f (i + (d + 1))|
        ≤ |R f i - R f (i + d)| + |R f (i + d) - R f (i + d + 1)| := abs_sub_le _ _ _
      _ ≤ (B L i - B L (i + d)) + (B L (i + d) - B L (i + d + 1)) :=
          add_le_add ih (doubling Hlip _)
      _ = B L i - B L (i + (d + 1)) := by rw [← add_assoc]; ring

variable (L) in
/-- ORACLE: spectral-theory/CIntegral.v : B_modulus. -/
theorem B_modulus (p : ℕ+) : B L (L * p) ≤ 1 / (p : ℚ) := by
  have hk : ((L * p : ℕ) : ℚ) ≤ 2 * 2 ^ (L * (p : ℕ)) := by
    have := pow2_ge (L * p)
    exact_mod_cast (show L * (p : ℕ) ≤ 2 * 2 ^ (L * (p : ℕ)) by omega)
  have hp : (0 : ℚ) < p := by exact_mod_cast p.pos
  rw [B, mesh, pow2_eq, inv_mul_le_iff₀ (by positivity), mul_one_div, le_div_iff₀ hp]
  push_cast at hk
  nlinarith

/-- ORACLE: spectral-theory/CIntegral.v : R_regular. With the explicit modulus `N = L p`. -/
theorem R_regular (Hlip : Lip f L) (p : ℕ+) :
    ∀ i j, L * p ≤ i → L * p ≤ j → |R f i - R f j| ≤ 1 / (p : ℚ) := by
  have key : ∀ a b, L * p ≤ a → a ≤ b → |R f a - R f b| ≤ 1 / (p : ℚ) := by
    intro a b ha hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    calc |R f a - R f (a + d)| ≤ B L a - B L (a + d) := tele Hlip d a
      _ ≤ B L a := by linarith [B_nonneg L (a + d)]
      _ ≤ B L (L * p) := B_le L ha
      _ ≤ 1 / (p : ℚ) := B_modulus L p
  intro i j hi hj
  rcases le_total i j with h | h
  · exact key i j hi h
  · rw [abs_sub_comm]; exact key j i hj h

variable (f) in
/-- The integral: the limit of the dyadic sums (Rocq: `projT1 (cvQ_of_regular R _)`). -/
noncomputable def cintegral : ℝ := limUnder atTop fun k => ((R f k : ℚ) : ℝ)

/-- ORACLE: spectral-theory/CIntegral.v : cintegral_cv. -/
theorem cintegral_cv (Hlip : Lip f L) : cvQ (R f) (cintegral f) := by
  obtain ⟨x, hx⟩ := cvQ_of_regular (R f) fun p => ⟨_, R_regular Hlip p⟩
  rw [cintegral, ((cvQ_iff_tendsto _ _).1 hx).limUnder_eq]
  exact hx

/-- ORACLE: spectral-theory/CIntegral.v : sample_in. -/
theorem sample_in (k j : ℕ) (h : j < 2 ^ k) : 0 ≤ sample k j ∧ sample k j < 1 := by
  refine ⟨mul_nonneg (Nat.cast_nonneg _) (mesh_pos k).le, ?_⟩
  rw [sample, mesh, ← div_eq_mul_inv, div_lt_one (pow2_pos k), pow2]
  exact_mod_cast h

variable (f) in
/-- ORACLE: spectral-theory/CIntegral.v : Rsum_abs_le. (No Lipschitz hypothesis needed.) -/
theorem Rsum_abs_le (Bd : ℚ) (Hb : ∀ t, 0 ≤ t → t < 1 → |f t| ≤ Bd) (k : ℕ) :
    |R f k| ≤ Bd := by
  rw [R_eq_sum, abs_mul, abs_of_pos (mesh_pos k)]
  have hs : |∑ j ∈ range (2 ^ k), f (sample k j)| ≤ ∑ _j ∈ range (2 ^ k), Bd :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => by
      obtain ⟨h0, h1⟩ := sample_in k j (mem_range.1 hj)
      exact Hb _ h0 h1)
  rw [sum_const, card_range, nsmul_eq_mul] at hs
  calc mesh k * |∑ j ∈ range (2 ^ k), f (sample k j)| ≤ mesh k * (((2 ^ k : ℕ) : ℚ) * Bd) :=
        mul_le_mul_of_nonneg_left hs (mesh_pos k).le
    _ = (pow2 k * mesh k) * Bd := by rw [pow2]; ring
    _ = Bd := by rw [pow2_mesh, one_mul]

/-- ORACLE: spectral-theory/CIntegral.v : cintegral_abs_le. -/
theorem cintegral_abs_le (Hlip : Lip f L) (Bd : ℚ) (Hb : ∀ t, 0 ≤ t → t < 1 → |f t| ≤ Bd) :
    |cintegral f| ≤ (Bd : ℝ) := by
  have h := ((cvQ_iff_tendsto _ _).1 (cintegral_cv Hlip)).abs
  refine le_of_tendsto' h fun k => ?_
  rw [← Rat.cast_abs]
  exact_mod_cast Rsum_abs_le f Bd Hb k

/-! ### Identification with mathlib's integral -/

variable (f) in
/-- The dyadic left sums of `f` converge to `∫ x in 0..1, F x` for any Lipschitz `F : ℝ → ℝ`
extending `f`, with error `≤ K 2^{-k}`. -/
theorem R_tendsto_integral (F : ℝ → ℝ) (K : NNReal) (hF : LipschitzWith K F)
    (hfF : ∀ q : ℚ, ((f q : ℚ) : ℝ) = F q) :
    Tendsto (fun k => ((R f k : ℚ) : ℝ)) atTop (𝓝 (∫ x in (0 : ℝ)..1, F x)) := by
  have hFc := hF.continuous
  have herr : ∀ k : ℕ, ‖((R f k : ℚ) : ℝ) - ∫ x in (0 : ℝ)..1, F x‖ ≤ K * ((2 : ℝ) ^ k)⁻¹ := by
    intro k
    set m : ℝ := ((2 : ℝ) ^ k)⁻¹ with hm
    have hm0 : 0 < m := by positivity
    set a : ℕ → ℝ := fun i => (i : ℝ) * m with ha
    have ha0 : a 0 = 0 := by simp [ha]
    have haN : a (2 ^ k) = 1 := by simp [ha, hm]
    have hsucc : ∀ j, a (j + 1) - a j = m := fun j => by simp [ha]; ring
    have hR : ((R f k : ℚ) : ℝ) = ∑ j ∈ range (2 ^ k), ∫ _x in a j..a (j + 1), F (a j) := by
      rw [R_eq_sum]
      push_cast
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_const, hsucc, smul_eq_mul, hfF, sample, mesh, pow2_eq]
      push_cast
      simp [ha, hm]
    have hI : ∫ x in (0 : ℝ)..1, F x = ∑ j ∈ range (2 ^ k), ∫ x in a j..a (j + 1), F x := by
      rw [intervalIntegral.sum_integral_adjacent_intervals fun j _ => hFc.intervalIntegrable _ _,
        ha0, haN]
    rw [hR, hI, ← sum_sub_distrib]
    calc ‖∑ j ∈ range (2 ^ k), ((∫ _x in a j..a (j + 1), F (a j)) - ∫ x in a j..a (j + 1), F x)‖
        ≤ ∑ j ∈ range (2 ^ k),
            ‖(∫ _x in a j..a (j + 1), F (a j)) - ∫ x in a j..a (j + 1), F x‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ range (2 ^ k), (K : ℝ) * m * m := by
          refine sum_le_sum fun j _ => ?_
          rw [← intervalIntegral.integral_sub intervalIntegrable_const
            (hFc.intervalIntegrable _ _)]
          have hle : a j ≤ a (j + 1) := by linarith [hsucc j]
          refine (intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_).trans
            (by rw [hsucc, abs_of_pos hm0])
          rw [Set.uIoc_of_le hle] at hx
          have hd := hF.dist_le_mul (a j) x
          rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (a j) x,
            abs_of_pos (a := x - a j) (by linarith [hx.1])]
            at hd
          rw [Real.norm_eq_abs]
          calc |F (a j) - F x| ≤ K * (x - a j) := hd
            _ ≤ K * m := mul_le_mul_of_nonneg_left (by linarith [hx.2, hsucc j]) K.2
      _ = K * m := by
          rw [sum_const, card_range, nsmul_eq_mul, hm]; push_cast
          field_simp
  have hlim : Tendsto (fun k : ℕ => (K : ℝ) * ((2 : ℝ) ^ k)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).const_mul (K : ℝ)
  exact tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm herr hlim)

/-- `cintegral f` is mathlib's interval integral of any Lipschitz extension of `f`. -/
theorem cintegral_eq_integral (F : ℝ → ℝ) (K : NNReal) (hF : LipschitzWith K F)
    (hfF : ∀ q : ℚ, ((f q : ℚ) : ℝ) = F q) : cintegral f = ∫ x in (0 : ℝ)..1, F x := by
  rw [cintegral, (R_tendsto_integral f F K hF hfF).limUnder_eq]

/-- An `L`-Lipschitz `f : ℚ → ℚ` extends to an `L`-Lipschitz `F : ℝ → ℝ` (McShane). -/
theorem exists_lipschitz_extension (Hlip : Lip f L) :
    ∃ F : ℝ → ℝ, LipschitzWith (L : NNReal) F ∧ ∀ q : ℚ, ((f q : ℚ) : ℝ) = F q := by
  classical
  let g : ℝ → ℝ := fun x => if h : ∃ q : ℚ, (q : ℝ) = x then ((f h.choose : ℚ) : ℝ) else 0
  have hg : ∀ q : ℚ, g q = f q := by
    intro q
    have h : ∃ r : ℚ, (r : ℝ) = q := ⟨q, rfl⟩
    simp only [g, dif_pos h]
    rw [Rat.cast_injective h.choose_spec]
  have hL : LipschitzOnWith (L : NNReal) g (Set.range ((↑) : ℚ → ℝ)) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    obtain ⟨q, rfl⟩ := hx
    obtain ⟨r, rfl⟩ := hy
    rw [hg, hg, Real.dist_eq, Real.dist_eq, NNReal.coe_natCast, ← Rat.cast_sub, ← Rat.cast_sub,
      ← Rat.cast_abs, ← Rat.cast_abs]
    exact_mod_cast Hlip q r
  obtain ⟨F, hF, heq⟩ := hL.extend_real
  exact ⟨F, hF, fun q => (hg q).symm.trans (heq ⟨q, rfl⟩)⟩

/-- **Headline.** For `L`-Lipschitz `f : ℚ → ℚ`, the Rocq constructive integral is the
interval integral `∫ x in 0..1, F x` of its (any) Lipschitz extension `F`. -/
theorem cintegral_eq_integral_of_lipschitz (Hlip : Lip f L) :
    ∃ F : ℝ → ℝ, LipschitzWith (L : NNReal) F ∧ (∀ q : ℚ, ((f q : ℚ) : ℝ) = F q) ∧
      cvQ (R f) (∫ x in (0 : ℝ)..1, F x) ∧ cintegral f = ∫ x in (0 : ℝ)..1, F x := by
  obtain ⟨F, hF, hfF⟩ := exists_lipschitz_extension Hlip
  refine ⟨F, hF, hfF, ?_, cintegral_eq_integral F _ hF hfF⟩
  rw [cvQ_iff_tendsto]
  exact R_tendsto_integral f F _ hF hfF

end Integral

end TDLean.Spectral.CIntegral
