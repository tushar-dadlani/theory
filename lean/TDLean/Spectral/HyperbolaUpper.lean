/-
  TDLean.Spectral.HyperbolaUpper

  ORACLE: spectral-theory/HyperbolaUpper.v

  WHAT IS PROVED. All 11 Rocq results and the definition `Kup`. For a real nonprincipal
  character `χ = dchar p g A` mod a prime `p` (`chz` its `ℤ`-valued avatar), `f = χ ∗ 1`,
  `ach d = χ(d)/√d`, `bh e = 1/√e`, `w1s d = χ(d)/d`:
  * generic: `bh_nonneg`, `abs_split3`, `Hdiv_ge` (`N ≤ N²/e` for `e ≤ N`), `sqrt_INR_mono`,
    `sqrt_floor_le` (`|√⌊N²/d⌋ − N/√d| ≤ 1/√⌊N²/d⌋`), `ach_abs` (`|χ(d)/√d| ≤ 1/√d`);
  * `P1_pointwise`, `P1_err`: the `d ≤ N` region of the hyperbola is
    `2N·Σ_{d≤N} χ(d)/d + Csq·Σ_{d≤N} χ(d)/√d` up to `(4/√N)·Σ_{e≤N} 1/√e`;
  * `P23_bound`: the far region minus the corner is at most `(4p/√(N+1))·Σ_{e≤N} 1/√e`;
  * `hyper_upper`: if `L(1, χ) = 0` then `Σ_{n≤N²} f(n)/√n ≤ Kup` for all `N ≥ 1`;
  * **`Lchi1_ne0`: `L(1, χ) ≠ 0`**, against `HyperbolaLower.B_diverges`
    (`log(N+1) ≤ Σ_{n≤N²} f(n)/√n`).

  TRANSCRIPTION. `RS F X = Σ_{n=1}^{X} F n` (`HyperbolaSplit.RS`); `prime (Z.of_nat p)` is
  `p.Prime`; `Cconj` is `starRingEnd ℂ`; `INR (S N)` is `(N : ℝ) + 1`; `Lchi1`, `Lchih` are
  `CharTailBound`'s (limits defined with `limUnder`, no proof arguments), so `Kup p g A` needs
  no hypotheses. The section hypotheses are explicit arguments, each only where used
  (`ach_abs`, `P1_pointwise`, `P1_err` need none).

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `Lchi1_limit_ne_zero`: with mathlib's character `dcharMC : DirichletCharacter ℂ p`,
    `Σ_{n=1}^{N} χ(n)/n` converges to a NONZERO limit (`CharTailBound.Lchi1_tendsto_Icc`).
  * `legendre_L1_ne_zero`: for an odd prime `p` and a primitive root `g`, the Legendre symbol:
    `Σ_{n=1}^{N} (n/p)/n → L ≠ 0` (`QuadraticGaussSum.dchar_quadratic_eq_legendreSym`; the
    hypotheses `HA`, `Hreal` are discharged, so the Rocq theorem is not vacuous).
  (mathlib's own `L(1, χ) ≠ 0` lives in the banned `Mathlib.NumberTheory.LSeries` and is not
  used.)

  FINDINGS. True; nothing vacuous, and this is a genuine proof of `L(1, χ) ≠ 0` for real
  characters mod a prime (the hyperbola method). The header's "three error terms, each O(1)"
  matches `Kup`. `HA` (`χ` nonprincipal) enters only through `ach_tail`, `w1s_tail`,
  `ach_bounded` (`HyperbolaBridges`). No `Admitted`. Axioms: the standard three.
-/
import TDLean.Spectral.CRealChar
import TDLean.Spectral.CRealCharPos
import TDLean.Spectral.SqrtSumAsym
import TDLean.Spectral.RAbelSum
import TDLean.Spectral.CharTailBound
import TDLean.Spectral.HyperbolaSplit
import TDLean.Spectral.HyperbolaLower
import TDLean.Spectral.HyperbolaDouble
import TDLean.Spectral.HyperbolaBridges
import TDLean.Spectral.QuadraticGaussSum

namespace TDLean.Spectral.HyperbolaUpper

open Finset Filter Topology
open TDLean.Spectral.HyperbolaSplit (RS RS_eq_sum RS_ext hyper_split)
open TDLean.Spectral.HyperbolaDouble (ach bh sqrtn_pos Bt_double)
open TDLean.Spectral.HyperbolaBridges (RS_abs_le INR_ge1 sqrt_INR_ge1 bh_asym bh_bounded w1s
  ach_tail w1s_tail ach_bounded)
open TDLean.Spectral.HyperbolaLower (Bt B_diverges)
open TDLean.Spectral.SqrtSumAsym (Csq)
open TDLean.Spectral.CharTailBound (Lchih Lchi1)
open TDLean.Spectral.CRealChar (chz chz_abs_le1)
open TDLean.Spectral.DirichletModP (dchar dcharMC)
open TDLean.Spectral.ZmodOrder (ord)

/-- ORACLE: spectral-theory/HyperbolaUpper.v : bh_nonneg. -/
theorem bh_nonneg (e : ℕ) : 0 ≤ bh e := inv_nonneg.2 (Real.sqrt_nonneg _)

/-- ORACLE: spectral-theory/HyperbolaUpper.v : abs_split3. -/
theorem abs_split3 (x a b : ℝ) : |x| ≤ |x - a - b| + |a| + |b| := by
  have h := abs_add_three (x - a - b) a b
  rwa [show x - a - b + a + b = x by ring] at h

/-- ORACLE: spectral-theory/HyperbolaUpper.v : Hdiv_ge. -/
theorem Hdiv_ge (N e : ℕ) (he : 1 ≤ e ∧ e ≤ N) : N ≤ N * N / e :=
  (Nat.le_div_iff_mul_le (by omega)).2 (Nat.mul_le_mul_left N he.2)

/-- ORACLE: spectral-theory/HyperbolaUpper.v : sqrt_INR_mono. -/
theorem sqrt_INR_mono (a b : ℕ) (h : a ≤ b) : Real.sqrt a ≤ Real.sqrt b :=
  Real.sqrt_le_sqrt (by exact_mod_cast h)

/-- ORACLE: spectral-theory/HyperbolaUpper.v : sqrt_floor_le.
The floor error: `|√⌊N²/d⌋ − N/√d| ≤ 1/√⌊N²/d⌋` for `1 ≤ d ≤ N`. -/
theorem sqrt_floor_le (N d : ℕ) (hN : 1 ≤ N) (hd : 1 ≤ d ∧ d ≤ N) :
    |Real.sqrt ((N * N / d : ℕ) : ℝ) - N / Real.sqrt d|
      ≤ (Real.sqrt ((N * N / d : ℕ) : ℝ))⁻¹ := by
  have hu : N ≤ N * N / d := Hdiv_ge N d hd
  set u := N * N / d with hudef
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hsd : 0 < Real.sqrt d := sqrtn_pos d hd.1
  have hsu : 0 < Real.sqrt u := sqrtn_pos u (by omega)
  have hsq : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt hd0.le
  have hsu2 : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt (Nat.cast_nonneg _)
  set sd := Real.sqrt d
  set su := Real.sqrt u
  set sv := (N : ℝ) / sd with hsv
  have hsv0 : 0 ≤ sv := by positivity
  have hsv2 : sv * sv * d = N * N := by rw [← hsq, hsv]; field_simp
  -- `d u ≤ N² < d (u + 1)`
  have hlo : ((d * u : ℕ) : ℝ) ≤ ((N * N : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_div_le (N * N) d
  have hhi : ((N * N : ℕ) : ℝ) < ((d * (u + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.lt_mul_div_succ (N * N) (by omega : 0 < d)
  push_cast at hlo hhi
  have h1 : su * su ≤ sv * sv :=
    le_of_mul_le_mul_right (by rw [hsu2, hsv2]; linarith) hd0
  have h2 : sv * sv < su * su + 1 :=
    lt_of_mul_lt_mul_right (by rw [add_mul, hsu2, hsv2]; linarith) hd0.le
  have hle : su ≤ sv := (mul_self_le_mul_self_iff hsu.le hsv0).2 h1
  have key : (sv - su) * su ≤ 1 := by nlinarith
  rw [abs_of_nonpos (by linarith), neg_sub, ← one_div]
  exact (le_div_iff₀ hsu).2 key

/-- ORACLE: spectral-theory/HyperbolaUpper.v : ach_abs. `|χ(d)/√d| ≤ 1/√d`. -/
theorem ach_abs (p g A d : ℕ) (hd : 1 ≤ d) : |ach p g A d| ≤ bh d := by
  have hs := sqrtn_pos d hd
  have h1 : |((chz p g A d : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast chz_abs_le1 p g A d
  rw [ach, bh, abs_div, abs_of_pos hs, div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.2 hs.le) h1

/-! ## The `d ≤ N` region -/

/-- ORACLE: spectral-theory/HyperbolaUpper.v : P1_pointwise. -/
theorem P1_pointwise (p g A N d : ℕ) (hN : 1 ≤ N) (hd : 1 ≤ d ∧ d ≤ N) :
    |ach p g A d * RS bh (N * N / d) - 2 * N * w1s p g A d - Csq * ach p g A d|
      ≤ bh d * (4 / Real.sqrt N) := by
  have hu : N ≤ N * N / d := Hdiv_ge N d hd
  have hfl := sqrt_floor_le N d hN hd
  set u := N * N / d with hudef
  have hsd : 0 < Real.sqrt d := sqrtn_pos d hd.1
  have hsu : 0 < Real.sqrt u := sqrtn_pos u (by omega)
  have hsN : 0 < Real.sqrt N := sqrtn_pos N hN
  have hsq : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hid : 2 * (N : ℝ) * w1s p g A d = 2 * ach p g A d * (N / Real.sqrt d) := by
    have h' : ((chz p g A d : ℤ) : ℝ) / Real.sqrt d * (N / Real.sqrt d)
        = (chz p g A d : ℝ) * N / d := by rw [div_mul_div_comm, hsq]
    rw [w1s, ach, mul_assoc (2 : ℝ) (((chz p g A d : ℤ) : ℝ) / Real.sqrt d), h']; ring
  have hdec : ach p g A d * RS bh u - 2 * N * w1s p g A d - Csq * ach p g A d
      = ach p g A d * (RS bh u - 2 * Real.sqrt u - Csq)
        + 2 * ach p g A d * (Real.sqrt u - N / Real.sqrt d) := by
    rw [hid]; ring
  have hab := ach_abs p g A d hd.1
  have hbh0 := bh_nonneg d
  have hr1 : |RS bh u - 2 * Real.sqrt u - Csq| ≤ 2 / Real.sqrt u := bh_asym u (by omega)
  have hmon : 4 / Real.sqrt u ≤ 4 / Real.sqrt N :=
    div_le_div_of_nonneg_left (by norm_num) hsN (sqrt_INR_mono N u hu)
  rw [hdec]
  calc |ach p g A d * (RS bh u - 2 * Real.sqrt u - Csq)
          + 2 * ach p g A d * (Real.sqrt u - N / Real.sqrt d)|
      ≤ |ach p g A d| * |RS bh u - 2 * Real.sqrt u - Csq|
          + 2 * (|ach p g A d| * |Real.sqrt u - N / Real.sqrt d|) := by
        refine (abs_add_le _ _).trans (le_of_eq ?_)
        rw [abs_mul, mul_assoc, abs_mul, abs_mul, abs_two]
    _ ≤ bh d * (2 / Real.sqrt u) + 2 * (bh d * (Real.sqrt u)⁻¹) := by
        have e1 := mul_le_mul hab hr1 (abs_nonneg _) hbh0
        have e2 := mul_le_mul hab hfl (abs_nonneg _) hbh0
        linarith
    _ = bh d * (4 / Real.sqrt u) := by ring
    _ ≤ bh d * (4 / Real.sqrt N) := mul_le_mul_of_nonneg_left hmon hbh0

/-- ORACLE: spectral-theory/HyperbolaUpper.v : P1_err. -/
theorem P1_err (p g A N : ℕ) (hN : 1 ≤ N) :
    |RS (fun d => ach p g A d * RS bh (N * N / d)) N
        - 2 * N * RS (w1s p g A) N - Csq * RS (ach p g A) N|
      ≤ (4 / Real.sqrt N) * RS bh N := by
  have hrw : RS (fun d => ach p g A d * RS bh (N * N / d)) N
        - 2 * N * RS (w1s p g A) N - Csq * RS (ach p g A) N
      = RS (fun d => ach p g A d * RS bh (N * N / d)
          - 2 * N * w1s p g A d - Csq * ach p g A d) N := by
    rw [RS_eq_sum (fun d => ach p g A d * RS bh (N * N / d) - 2 * N * w1s p g A d
        - Csq * ach p g A d), sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
      ← RS_eq_sum, ← RS_eq_sum, ← RS_eq_sum]
  rw [hrw]
  refine (RS_abs_le _ (fun d => bh d * (4 / Real.sqrt N)) N
    fun d hd => P1_pointwise p g A N d hN hd).trans (le_of_eq ?_)
  rw [RS_eq_sum, RS_eq_sum, mul_sum]
  exact sum_congr rfl fun _ _ => mul_comm _ _

/-! ## The far region: pieces 2 and 3 fuse -/

section Far

variable {p g A : ℕ} (Hp : p.Prime) (Hg : 1 ≤ g ∧ g ≤ p - 1) (Hord : ord p g = p - 1)
  (HA : 0 < A ∧ A < p - 1) (Hreal : ∀ n, starRingEnd ℂ (dchar p g A n) = dchar p g A n)

include Hp Hg Hord HA Hreal

/-- ORACLE: spectral-theory/HyperbolaUpper.v : P23_bound. -/
theorem P23_bound (N : ℕ) (hN : 1 ≤ N) :
    |RS (fun e => bh e * RS (ach p g A) (N * N / e)) N - RS (ach p g A) N * RS bh N|
      ≤ (4 * p / Real.sqrt ((N : ℝ) + 1)) * RS bh N := by
  have hsN : 0 < Real.sqrt ((N : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hrw : RS (fun e => bh e * RS (ach p g A) (N * N / e)) N - RS (ach p g A) N * RS bh N
      = RS (fun e => bh e * (RS (ach p g A) (N * N / e) - RS (ach p g A) N)) N := by
    rw [RS_eq_sum (fun e => bh e * (RS (ach p g A) (N * N / e) - RS (ach p g A) N)),
      RS_eq_sum (fun e => bh e * RS (ach p g A) (N * N / e)), RS_eq_sum bh,
      mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [hrw]
  refine (RS_abs_le _ (fun e => bh e * (4 * p / Real.sqrt ((N : ℝ) + 1))) N
    fun e he => ?_).trans (le_of_eq ?_)
  · have hue : N ≤ N * N / e := Hdiv_ge N e he
    have H1 : |RS (ach p g A) (N * N / e) - Lchih p g A| ≤ 2 * p / Real.sqrt ((N : ℝ) + 1) := by
      refine (ach_tail Hp Hg Hord HA Hreal _ (by omega)).trans ?_
      refine div_le_div_of_nonneg_left (by positivity) hsN (Real.sqrt_le_sqrt ?_)
      have : (N : ℝ) ≤ ((N * N / e : ℕ) : ℝ) := by exact_mod_cast hue
      linarith
    have H2 := ach_tail Hp Hg Hord HA Hreal N hN
    rw [abs_mul, abs_of_nonneg (bh_nonneg e)]
    refine mul_le_mul_of_nonneg_left ?_ (bh_nonneg e)
    have := abs_sub_le (RS (ach p g A) (N * N / e)) (Lchih p g A) (RS (ach p g A) N)
    rw [abs_sub_comm (Lchih p g A)] at this
    have h4 : 4 * (p : ℝ) / Real.sqrt ((N : ℝ) + 1)
        = 2 * p / Real.sqrt ((N : ℝ) + 1) + 2 * p / Real.sqrt ((N : ℝ) + 1) := by ring
    linarith
  · rw [RS_eq_sum, RS_eq_sum, mul_sum]
    exact sum_congr rfl fun _ _ => mul_comm _ _

/-! ## Assembly -/

omit Hp Hg Hord HA Hreal in
/-- ORACLE (definition): spectral-theory/HyperbolaUpper.v : Kup. The explicit bound. -/
noncomputable def Kup (p g A : ℕ) : ℝ :=
  (8 + 4 * (|Csq| + 2)) + 4 * p + |Csq| * (|Lchih p g A| + 2 * p)
    + (8 * p + 4 * p * (|Csq| + 2))

/-- ORACLE: spectral-theory/HyperbolaUpper.v : hyper_upper.
If `L(1, χ) = 0` then `Σ_{n ≤ N²} f(n)/√n ≤ Kup` for every `N ≥ 1`. -/
theorem hyper_upper (Hz : Lchi1 p g A = 0) (N : ℕ) (hN : 1 ≤ N) :
    RS (Bt p g A) (N * N) ≤ Kup p g A := by
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hN1 : (1 : ℝ) ≤ N := INR_ge1 N hN
  have hsN1 : 1 ≤ Real.sqrt N := sqrt_INR_ge1 N hN
  have hsSN : Real.sqrt N ≤ Real.sqrt ((N : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
  have hbb : RS bh N ≤ 2 * Real.sqrt N + |Csq| + 2 := bh_bounded N hN
  have hC0 : 0 ≤ |Csq| := abs_nonneg _
  rw [Bt_double, hyper_split]
  have E1 := P1_err p g A N hN
  have E2 := P23_bound Hp Hg Hord HA Hreal N hN
  -- the main term vanishes
  have Hw : |2 * N * RS (w1s p g A) N| ≤ 4 * p := by
    have hwt := w1s_tail Hp Hg Hord HA Hreal N hN
    rw [Hz, sub_zero] at hwt
    have hpos : (0 : ℝ) < N + 1 := by linarith
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * N)]
    calc 2 * (N : ℝ) * |RS (w1s p g A) N| ≤ 2 * N * (2 * p / (N + 1)) :=
          mul_le_mul_of_nonneg_left hwt (by positivity)
      _ ≤ 4 * p := by
          rw [mul_div_assoc', div_le_iff₀ hpos]; nlinarith
  have Hac : |Csq * RS (ach p g A) N| ≤ |Csq| * (|Lchih p g A| + 2 * p) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (ach_bounded Hp Hg Hord HA Hreal N hN) hC0
  -- piece 1
  have Herr : (4 / Real.sqrt N) * RS bh N ≤ 8 + 4 * (|Csq| + 2) := by
    have hsN : 0 < Real.sqrt N := by linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hsN]
    nlinarith
  have HP1 : |RS (fun d => ach p g A d * RS bh (N * N / d)) N|
      ≤ (8 + 4 * (|Csq| + 2)) + 4 * p + |Csq| * (|Lchih p g A| + 2 * p) := by
    have := abs_split3 (RS (fun d => ach p g A d * RS bh (N * N / d)) N)
      (2 * N * RS (w1s p g A) N) (Csq * RS (ach p g A) N)
    linarith
  -- pieces 2 + 3
  have HP23 : |RS (fun e => bh e * RS (ach p g A) (N * N / e)) N - RS (ach p g A) N * RS bh N|
      ≤ 8 * p + 4 * p * (|Csq| + 2) := by
    refine E2.trans ?_
    have hsS : 0 < Real.sqrt ((N : ℝ) + 1) := by linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hsS]
    have hRb : 0 ≤ RS bh N := by
      rw [RS_eq_sum]; exact sum_nonneg fun e _ => bh_nonneg e
    nlinarith [mul_le_mul_of_nonneg_left hbb hp0, mul_nonneg hp0 (sub_nonneg.2 hsSN),
      mul_nonneg (mul_nonneg hp0 (by linarith : (0 : ℝ) ≤ |Csq| + 2))
        (sub_nonneg.2 (hsN1.trans hsSN))]
  have A1 := le_abs_self (RS (fun d => ach p g A d * RS bh (N * N / d)) N)
  have A2 := le_abs_self
    (RS (fun e => bh e * RS (ach p g A) (N * N / e)) N - RS (ach p g A) N * RS bh N)
  unfold Kup
  linarith

/-- ORACLE: spectral-theory/HyperbolaUpper.v : Lchi1_ne0.
**`L(1, χ) ≠ 0`** for a real nonprincipal character mod a prime. -/
theorem Lchi1_ne0 : Lchi1 p g A ≠ 0 := by
  intro Hz
  set K := Kup p g A
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp K)
  have hN1 : 1 ≤ N + 1 := by omega
  have hlow := B_diverges p g A Hp Hg Hord Hreal (N + 1) hN1
  have hup := hyper_upper Hp Hg Hord HA Hreal Hz (N + 1) hN1
  have hlt : K < Real.log (((N + 1 + 1 : ℕ) : ℝ)) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    push_cast; linarith
  linarith

/-! ## Beyond Rocq: mathlib's character, and the Legendre symbol -/

/-- With mathlib's `dcharMC : DirichletCharacter ℂ p`: `Σ_{n=1}^{N+1} χ(n)/n` converges to a
nonzero limit. -/
theorem Lchi1_limit_ne_zero :
    ∃ L : ℂ, L ≠ 0 ∧ Tendsto (fun N => ∑ n ∈ Icc (1 : ℕ) (N + 1),
      dcharMC p g Hp Hg Hord A (n : ZMod p) / (n : ℂ)) atTop (𝓝 L) :=
  ⟨_, Complex.ofReal_ne_zero.2 (Lchi1_ne0 Hp Hg Hord HA Hreal),
    CharTailBound.Lchi1_tendsto_Icc Hp Hg Hord HA Hreal⟩

end Far

/-- **`L(1, (·/p)) ≠ 0`**: for an odd prime `p` with a primitive root `g`,
`Σ_{n=1}^{N} (n/p)/n` converges to a nonzero limit. -/
theorem legendre_L1_ne_zero (p g : ℕ) [hpF : Fact p.Prime] (hp3 : 3 ≤ p)
    (Hg : 1 ≤ g ∧ g ≤ p - 1) (Hord : ord p g = p - 1) :
    ∃ L : ℝ, L ≠ 0 ∧
      Tendsto (fun N : ℕ => ∑ n ∈ Icc 1 N, (legendreSym p n : ℝ) / n) atTop (𝓝 L) := by
  have hodd : Odd p := hpF.out.odd_of_ne_two (by omega)
  have hhalf : 2 * ((p - 1) / 2) = p - 1 := by obtain ⟨k, hk⟩ := hodd; omega
  have HA : 0 < (p - 1) / 2 ∧ (p - 1) / 2 < p - 1 := by omega
  have Hreal := CRealChar.Hreal_half p g hp3 hodd
  refine ⟨Lchi1 p g ((p - 1) / 2), Lchi1_ne0 hpF.out Hg Hord HA Hreal, ?_⟩
  have hterm : ∀ n : ℕ, (legendreSym p n : ℝ) = ((chz p g ((p - 1) / 2) n : ℤ) : ℝ) := by
    intro n
    have h1 := CRealChar.chz_spec p g ((p - 1) / 2) Hreal n
    rw [QuadraticGaussSum.dchar_quadratic_eq_legendreSym p g _ Hg Hord hhalf HA.1] at h1
    exact_mod_cast h1.symm
  have hlim : Tendsto (RS (w1s p g ((p - 1) / 2))) atTop (𝓝 (Lchi1 p g ((p - 1) / 2))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (2 * p / ε)
    refine ⟨M + 1, fun Y hY => ?_⟩
    rw [Real.dist_eq]
    refine lt_of_le_of_lt (w1s_tail hpF.out Hg Hord HA Hreal Y (by omega)) ?_
    have hY1 : (M : ℝ) + 1 ≤ Y := by exact_mod_cast hY
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε] at hM
    nlinarith
  refine Tendsto.congr (fun N => ?_) hlim
  rw [RS_eq_sum]
  exact sum_congr rfl fun n _ => by rw [w1s, hterm]

end TDLean.Spectral.HyperbolaUpper
