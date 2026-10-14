/-
  TDLean.Spectral.CharTailBound

  ORACLE: spectral-theory/CharTailBound.v

  WHAT IS PROVED. All Rocq results and definitions.
  * Part A (generic, `section TailToLimit`): if `w` is nonincreasing, `≥ 0` from index 1,
    `w → 0`, and the partial sums `S_n = sum_f_R0 c n` satisfy the uniform tail bound
    `|S_{M+1+j} − S_M| ≤ K w_{M+1}`, then `S` is Cauchy (`tail_cauchy`), converges
    (`tail_lim`, `Lc_cv`) to `Lc c`, and `|Lc c − S_M| ≤ K w_{M+1}` (`Lc_tail`).
  * Part B: the weights `w1 k = 1/(k+1)` and `wh k = 1/√(k+1)` are admissible
    (`w1_dec`, `wh_dec`, `w1_cv0`, `wh_cv0`).
  * Part C: for a real nonprincipal character `χ = dchar p g A` mod a prime `p`, with real
    avatar `ca k = chz (k+1)` (CRealChar), the partial sums are real (`PS_real`) and bounded
    by `p` (`ca_bound`, from `CCharSumBound.PS_bound`); `RAbelSum.abel_tail` gives the two
    tails (`char_tail_1`, `char_tail_h`), hence `L(1,χ) = Lchi1` and `Lchih = Σ χ(n)/√n`
    exist with `|L − Σ_{n ≤ M+1}| ≤ 2p/(M+2)` resp. `2p/√(M+2)`
    (`Lchi1_tail`, `Lchih_tail`).

  TRANSCRIPTION. `sum_f_R0` is `RAbelSum.sum_f_R0` (`= ∑ i ∈ range (n+1)`), `Un_cv u l` is
  `Tendsto u atTop (𝓝 l)` (`CoqReals.Un_cv_iff`), `Cauchy_crit` is mathlib's `CauchySeq`,
  `R_complete`'s limit is `limUnder atTop`. Rocq's `Lc` takes the hypotheses as arguments;
  here `Lc c` is defined unconditionally and the hypotheses enter the theorems.
  `prime (Z.of_nat p)` is `p.Prime`; `INR (S k)` is `(k + 1 : ℝ)`.

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `Lchi1_tendsto_Icc`, `Lchih_tendsto_Icc`: the limits are those of the honest
    Dirichlet-series partial sums `Σ_{n ∈ Icc 1 N} χ(n)/n`, `Σ χ(n)/√n` of mathlib's
    `DirichletCharacter ℂ p` `dcharMC p g A` (cast to `ℂ`).

  FINDINGS. All true as stated, none vacuous: `Hreal` holds for the Legendre character
  (`CRealChar.Hreal_half`). Part A is stronger than needed: `tail_cauchy` (hence `Lc_cv`,
  `Lc_tail`) uses neither `K > 0` nor the monotonicity of `w`, only `w → 0` and the tail
  bound (kept as unused arguments `_HK`, `_Hw` to match Rocq). The identification of
  `Lchi1` with `L(1, χ)` is by definition (the conditionally convergent series); no value of
  `L(1, χ)` and no nonvanishing is proved here.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.RAbelSum
import TDLean.Spectral.CRealChar
import TDLean.Spectral.CCharSumBound
import TDLean.Spectral.BaselZeta
import TDLean.Spectral.SqrtSumAsym

namespace TDLean.Spectral.CharTailBound

open Finset Filter Topology
open TDLean.Spectral.RAbelSum (sum_f_R0 sum_f_R0_eq abel_tail)
open TDLean.Spectral.GaussSum (Sf Sf_cons)
open TDLean.Spectral.CCharSumBound (PS PS_bound Sf_app PS_eq_sum_dcharMC)
open TDLean.Spectral.CRealChar (chz chz_spec)
open TDLean.Spectral.DirichletModP (dchar dcharMC dchar_eq_dcharMC)
open TDLean.Spectral.ZmodOrder (ord)

/-! ## Part A — a uniform tail bound gives the limit, with the rate -/

section TailToLimit

variable (c w : ℕ → ℝ) (K : ℝ)

/-- ORACLE: spectral-theory/CharTailBound.v : w_nonneg. -/
theorem w_nonneg (Hw : ∀ n, 0 ≤ w (n + 1) ∧ w (n + 1) ≤ w n) (n : ℕ) : 0 ≤ w n := by
  cases n with
  | zero => exact (Hw 0).1.trans (Hw 0).2
  | succ n => exact (Hw n).1

/-- ORACLE: spectral-theory/CharTailBound.v : w_anti. -/
theorem w_anti (Hw : ∀ n, 0 ≤ w (n + 1) ∧ w (n + 1) ≤ w n) (a b : ℕ) (hab : a ≤ b) :
    w b ≤ w a :=
  antitone_nat_of_succ_le (fun n => (Hw n).2) hab

/-- ORACLE: spectral-theory/CharTailBound.v : tail_cauchy.
Rocq's `Cauchy_crit` is mathlib's `CauchySeq`. -/
theorem tail_cauchy (_HK : 0 < K) (_Hw : ∀ n, 0 ≤ w (n + 1) ∧ w (n + 1) ≤ w n)
    (Hw0 : Tendsto w atTop (𝓝 0))
    (Htail : ∀ M j, |sum_f_R0 c (M + (j + 1)) - sum_f_R0 c M| ≤ K * w (M + 1)) :
    CauchySeq (fun n => sum_f_R0 c n) := by
  rw [Metric.cauchySeq_iff']
  intro ε hε
  have hlim : Tendsto (fun n => K * w (n + 1)) atTop (𝓝 0) := by
    simpa using ((Hw0.comp (tendsto_add_atTop_nat 1)).const_mul K)
  obtain ⟨N, hN⟩ := (hlim.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]
  rcases Nat.eq_or_lt_of_le hn with rfl | hlt
  · simpa using hε
  · obtain ⟨j, rfl⟩ : ∃ j, n = N + (j + 1) := ⟨n - N - 1, by omega⟩
    exact (Htail N j).trans_lt (hN N le_rfl)

/-- ORACLE: spectral-theory/CharTailBound.v : tail_lim. The partial sums converge. -/
theorem tail_lim (HK : 0 < K) (Hw : ∀ n, 0 ≤ w (n + 1) ∧ w (n + 1) ≤ w n)
    (Hw0 : Tendsto w atTop (𝓝 0))
    (Htail : ∀ M j, |sum_f_R0 c (M + (j + 1)) - sum_f_R0 c M| ≤ K * w (M + 1)) :
    ∃ L, Tendsto (fun n => sum_f_R0 c n) atTop (𝓝 L) :=
  cauchySeq_tendsto_of_complete (tail_cauchy c w K HK Hw Hw0 Htail)

/-- ORACLE: spectral-theory/CharTailBound.v : Lc. The limit of the partial sums
(`limUnder`; meaningful under the hypotheses of `Lc_cv`). -/
noncomputable def Lc : ℝ := limUnder atTop (fun n => sum_f_R0 c n)

/-- ORACLE: spectral-theory/CharTailBound.v : Lc_cv. -/
theorem Lc_cv (HK : 0 < K) (Hw : ∀ n, 0 ≤ w (n + 1) ∧ w (n + 1) ≤ w n)
    (Hw0 : Tendsto w atTop (𝓝 0))
    (Htail : ∀ M j, |sum_f_R0 c (M + (j + 1)) - sum_f_R0 c M| ≤ K * w (M + 1)) :
    Tendsto (fun n => sum_f_R0 c n) atTop (𝓝 (Lc c)) :=
  (tail_cauchy c w K HK Hw Hw0 Htail).tendsto_limUnder

/-- ORACLE: spectral-theory/CharTailBound.v : Lc_tail.
The limit inherits the tail bound: `|Lc − S_M| ≤ K w_{M+1}`. -/
theorem Lc_tail (HK : 0 < K) (Hw : ∀ n, 0 ≤ w (n + 1) ∧ w (n + 1) ≤ w n)
    (Hw0 : Tendsto w atTop (𝓝 0))
    (Htail : ∀ M j, |sum_f_R0 c (M + (j + 1)) - sum_f_R0 c M| ≤ K * w (M + 1)) (M : ℕ) :
    |Lc c - sum_f_R0 c M| ≤ K * w (M + 1) := by
  have hcv := Lc_cv c w K HK Hw Hw0 Htail
  have h1 : Tendsto (fun j => |sum_f_R0 c (M + (j + 1)) - sum_f_R0 c M|) atTop
      (𝓝 (|Lc c - sum_f_R0 c M|)) := by
    have hshift : Tendsto (fun j : ℕ => M + (j + 1)) atTop atTop :=
      tendsto_atTop_atTop.2 fun b => ⟨b, fun a ha => by omega⟩
    exact ((hcv.comp hshift).sub_const _).abs
  exact le_of_tendsto' h1 fun j => Htail M j

end TailToLimit

/-! ## Part B — the two weights -/

/-- ORACLE: spectral-theory/CharTailBound.v : w1. `w1 k = 1/(k+1)`. -/
noncomputable def w1 (k : ℕ) : ℝ := ((k : ℝ) + 1)⁻¹

/-- ORACLE: spectral-theory/CharTailBound.v : wh. `wh k = 1/√(k+1)`. -/
noncomputable def wh (k : ℕ) : ℝ := (Real.sqrt ((k : ℝ) + 1))⁻¹

/-- ORACLE: spectral-theory/CharTailBound.v : SkR_pos. -/
theorem SkR_pos (k : ℕ) : 0 < (k : ℝ) + 1 := by positivity

/-- ORACLE: spectral-theory/CharTailBound.v : w1_dec. -/
theorem w1_dec (n : ℕ) : 0 ≤ w1 (n + 1) ∧ w1 (n + 1) ≤ w1 n := by
  unfold w1
  refine ⟨by positivity, inv_anti₀ (SkR_pos n) ?_⟩
  push_cast; linarith

/-- ORACLE: spectral-theory/CharTailBound.v : wh_dec. -/
theorem wh_dec (n : ℕ) : 0 ≤ wh (n + 1) ∧ wh (n + 1) ≤ wh n := by
  unfold wh
  refine ⟨by positivity, inv_anti₀ (Real.sqrt_pos.2 (SkR_pos n)) ?_⟩
  exact Real.sqrt_le_sqrt (by push_cast; linarith)

/-- ORACLE: spectral-theory/CharTailBound.v : w1_cv0. -/
theorem w1_cv0 : Tendsto w1 atTop (𝓝 0) := by
  exact tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

/-- ORACLE: spectral-theory/CharTailBound.v : wh_cv0. -/
theorem wh_cv0 : Tendsto wh atTop (𝓝 0) := by
  have h : Tendsto (fun k : ℕ => Real.sqrt ((k : ℝ) + 1)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  exact h.inv_tendsto_atTop

/-! ## Part C — the character -/

/-- ORACLE: spectral-theory/CharTailBound.v : Cadd_C0_r. -/
theorem Cadd_C0_r (z : ℂ) : z + 0 = z := add_zero z

/-- ORACLE: spectral-theory/CharTailBound.v : Sf_single. -/
theorem Sf_single (f : ℕ → ℂ) (x : ℕ) : Sf f [x] = f x := by simp [Sf]

section CharTail

variable (p g A : ℕ)

/-- ORACLE: spectral-theory/CharTailBound.v : cr. The real avatar `χ(n) ∈ {0, ±1}`. -/
noncomputable def cr (n : ℕ) : ℝ := (chz p g A n : ℝ)

/-- ORACLE: spectral-theory/CharTailBound.v : ca. `ca k = χ(k+1)`. -/
noncomputable def ca (k : ℕ) : ℝ := cr p g A (k + 1)

/-- ORACLE: spectral-theory/CharTailBound.v : PS_rec. -/
theorem PS_rec (M : ℕ) : PS p g A (M + 1) = PS p g A M + dchar p g A (M + 1) := by
  rw [PS, PS, List.range'_concat, Sf_app, Sf_single, show 1 + 1 * M = M + 1 by ring]

/-- ORACLE: spectral-theory/CharTailBound.v : PS_real. -/
theorem PS_real (Hreal : ∀ n, starRingEnd ℂ (dchar p g A n) = dchar p g A n) (N : ℕ) :
    PS p g A (N + 1) = ((sum_f_R0 (ca p g A) N : ℝ) : ℂ) := by
  induction N with
  | zero =>
    rw [PS, show List.range' 1 (0 + 1) = [1] from rfl, Sf_single, sum_f_R0, ca, cr,
      chz_spec p g A Hreal]
  | succ N ih =>
    rw [PS_rec, ih, sum_f_R0, Complex.ofReal_add, ca, cr, chz_spec p g A Hreal]

variable {p g A}

/-- ORACLE: spectral-theory/CharTailBound.v : ca_bound. -/
theorem ca_bound (Hp : p.Prime) (Hg : 1 ≤ g ∧ g ≤ p - 1) (Hord : ord p g = p - 1)
    (HA : 0 < A ∧ A < p - 1) (Hreal : ∀ n, starRingEnd ℂ (dchar p g A n) = dchar p g A n)
    (N : ℕ) : |sum_f_R0 (ca p g A) N| ≤ p := by
  have h := PS_bound Hp Hg Hord HA (N + 1)
  rwa [PS_real p g A Hreal, Complex.norm_real, Real.norm_eq_abs] at h

/-- ORACLE: spectral-theory/CharTailBound.v : twoP_pos. -/
theorem twoP_pos (Hp : p.Prime) : 0 < 2 * (p : ℝ) := by
  have := Hp.pos; positivity

/-- ORACLE: spectral-theory/CharTailBound.v : char_tail_1. -/
theorem char_tail_1 (Hp : p.Prime) (Hg : 1 ≤ g ∧ g ≤ p - 1) (Hord : ord p g = p - 1)
    (HA : 0 < A ∧ A < p - 1) (Hreal : ∀ n, starRingEnd ℂ (dchar p g A n) = dchar p g A n)
    (M j : ℕ) :
    |sum_f_R0 (fun k => ca p g A k * w1 k) (M + (j + 1))
      - sum_f_R0 (fun k => ca p g A k * w1 k) M| ≤ 2 * p * w1 (M + 1) :=
  abel_tail _ _ _ M j (ca_bound Hp Hg Hord HA Hreal) w1_dec

/-- ORACLE: spectral-theory/CharTailBound.v : char_tail_h. -/
theorem char_tail_h (Hp : p.Prime) (Hg : 1 ≤ g ∧ g ≤ p - 1) (Hord : ord p g = p - 1)
    (HA : 0 < A ∧ A < p - 1) (Hreal : ∀ n, starRingEnd ℂ (dchar p g A n) = dchar p g A n)
    (M j : ℕ) :
    |sum_f_R0 (fun k => ca p g A k * wh k) (M + (j + 1))
      - sum_f_R0 (fun k => ca p g A k * wh k) M| ≤ 2 * p * wh (M + 1) :=
  abel_tail _ _ _ M j (ca_bound Hp Hg Hord HA Hreal) wh_dec

variable (p g A)

/-- ORACLE: spectral-theory/CharTailBound.v : Lchi1. `L(1, χ) = Σ_{n≥1} χ(n)/n`. -/
noncomputable def Lchi1 : ℝ := Lc (fun k => ca p g A k * w1 k)

/-- ORACLE: spectral-theory/CharTailBound.v : Lchih. `Σ_{n≥1} χ(n)/√n`. -/
noncomputable def Lchih : ℝ := Lc (fun k => ca p g A k * wh k)

variable {p g A}

/-- ORACLE: spectral-theory/CharTailBound.v : Lchi1_cv. -/
theorem Lchi1_cv (Hp : p.Prime) (Hg : 1 ≤ g ∧ g ≤ p - 1) (Hord : ord p g = p - 1)
    (HA : 0 < A ∧ A < p - 1) (Hreal : ∀ n, starRingEnd ℂ (dchar p g A n) = dchar p g A n) :
    Tendsto (fun n => sum_f_R0 (fun k => ca p g A k * w1 k) n) atTop (𝓝 (Lchi1 p g A)) :=
  Lc_cv _ _ _ (twoP_pos Hp) w1_dec w1_cv0 (char_tail_1 Hp Hg Hord HA Hreal)

/-- ORACLE: spectral-theory/CharTailBound.v : Lchih_cv. -/
theorem Lchih_cv (Hp : p.Prime) (Hg : 1 ≤ g ∧ g ≤ p - 1) (Hord : ord p g = p - 1)
    (HA : 0 < A ∧ A < p - 1) (Hreal : ∀ n, starRingEnd ℂ (dchar p g A n) = dchar p g A n) :
    Tendsto (fun n => sum_f_R0 (fun k => ca p g A k * wh k) n) atTop (𝓝 (Lchih p g A)) :=
  Lc_cv _ _ _ (twoP_pos Hp) wh_dec wh_cv0 (char_tail_h Hp Hg Hord HA Hreal)

/-- ORACLE: spectral-theory/CharTailBound.v : Lchi1_tail.
`|L(1,χ) − Σ_{n ≤ M+1} χ(n)/n| ≤ 2p/(M+2)`. -/
theorem Lchi1_tail (Hp : p.Prime) (Hg : 1 ≤ g ∧ g ≤ p - 1) (Hord : ord p g = p - 1)
    (HA : 0 < A ∧ A < p - 1) (Hreal : ∀ n, starRingEnd ℂ (dchar p g A n) = dchar p g A n)
    (M : ℕ) :
    |Lchi1 p g A - sum_f_R0 (fun k => ca p g A k * w1 k) M| ≤ 2 * p * w1 (M + 1) :=
  Lc_tail _ _ _ (twoP_pos Hp) w1_dec w1_cv0 (char_tail_1 Hp Hg Hord HA Hreal) M

/-- ORACLE: spectral-theory/CharTailBound.v : Lchih_tail.
`|Lchih − Σ_{n ≤ M+1} χ(n)/√n| ≤ 2p/√(M+2)`. -/
theorem Lchih_tail (Hp : p.Prime) (Hg : 1 ≤ g ∧ g ≤ p - 1) (Hord : ord p g = p - 1)
    (HA : 0 < A ∧ A < p - 1) (Hreal : ∀ n, starRingEnd ℂ (dchar p g A n) = dchar p g A n)
    (M : ℕ) :
    |Lchih p g A - sum_f_R0 (fun k => ca p g A k * wh k) M| ≤ 2 * p * wh (M + 1) :=
  Lc_tail _ _ _ (twoP_pos Hp) wh_dec wh_cv0 (char_tail_h Hp Hg Hord HA Hreal) M

/-! ## Beyond Rocq: the limits as Dirichlet-series partial sums of a mathlib character -/

/-- `sum_f_R0 (ca · v) N` written as `Σ_{n ∈ Icc 1 (N+1)} χ(n) · v(n−1)` with mathlib's
character `dcharMC` (cast to `ℂ`). -/
theorem sum_ca_eq_Icc (Hp : p.Prime) (Hg : 1 ≤ g ∧ g ≤ p - 1) (Hord : ord p g = p - 1)
    (Hreal : ∀ n, starRingEnd ℂ (dchar p g A n) = dchar p g A n) (v : ℕ → ℝ) (N : ℕ) :
    ((sum_f_R0 (fun k => ca p g A k * v k) N : ℝ) : ℂ)
      = ∑ n ∈ Icc 1 (N + 1), dcharMC p g Hp Hg Hord A (n : ZMod p) * (v (n - 1) : ℂ) := by
  have hterm : ∀ k, ((ca p g A k * v k : ℝ) : ℂ)
      = dcharMC p g Hp Hg Hord A ((k + 1 : ℕ) : ZMod p) * (v (k + 1 - 1) : ℂ) := by
    intro k
    rw [← dchar_eq_dcharMC, Nat.add_sub_cancel, Complex.ofReal_mul, ca, cr,
      chz_spec p g A Hreal]
  induction N with
  | zero => simp only [sum_f_R0, zero_add, Icc_self, sum_singleton]; exact hterm 0
  | succ N ih =>
    rw [sum_f_R0, Complex.ofReal_add, ih, hterm]
    conv_rhs => rw [sum_Icc_succ_top (show 1 ≤ N + 1 + 1 by omega)]

/-- **`L(1, χ) = lim_N Σ_{n=1}^{N} χ(n)/n`** for the mathlib character `dcharMC`. -/
theorem Lchi1_tendsto_Icc (Hp : p.Prime) (Hg : 1 ≤ g ∧ g ≤ p - 1) (Hord : ord p g = p - 1)
    (HA : 0 < A ∧ A < p - 1) (Hreal : ∀ n, starRingEnd ℂ (dchar p g A n) = dchar p g A n) :
    Tendsto (fun N => ∑ n ∈ Icc (1 : ℕ) (N + 1),
        dcharMC p g Hp Hg Hord A (n : ZMod p) / (n : ℂ))
      atTop (𝓝 (Lchi1 p g A : ℂ)) := by
  have h := (Complex.continuous_ofReal.tendsto _).comp (Lchi1_cv Hp Hg Hord HA Hreal)
  refine h.congr fun N => ?_
  simp only [Function.comp_apply]
  rw [sum_ca_eq_Icc Hp Hg Hord Hreal]
  refine sum_congr rfl fun n hn => ?_
  have h1 : 1 ≤ n := (mem_Icc.1 hn).1
  rw [w1, div_eq_mul_inv, Complex.ofReal_inv]
  congr 2
  push_cast [Nat.cast_sub h1]
  rw [sub_add_cancel]

/-- **`Lchih = lim_N Σ_{n=1}^{N} χ(n)/√n`** for the mathlib character `dcharMC`. -/
theorem Lchih_tendsto_Icc (Hp : p.Prime) (Hg : 1 ≤ g ∧ g ≤ p - 1) (Hord : ord p g = p - 1)
    (HA : 0 < A ∧ A < p - 1) (Hreal : ∀ n, starRingEnd ℂ (dchar p g A n) = dchar p g A n) :
    Tendsto (fun N => ∑ n ∈ Icc (1 : ℕ) (N + 1),
        dcharMC p g Hp Hg Hord A (n : ZMod p) / (Real.sqrt (n : ℝ) : ℂ))
      atTop (𝓝 (Lchih p g A : ℂ)) := by
  have h := (Complex.continuous_ofReal.tendsto _).comp (Lchih_cv Hp Hg Hord HA Hreal)
  refine h.congr fun N => ?_
  simp only [Function.comp_apply]
  rw [sum_ca_eq_Icc Hp Hg Hord Hreal]
  refine sum_congr rfl fun n hn => ?_
  have h1 : 1 ≤ n := (mem_Icc.1 hn).1
  rw [wh, div_eq_mul_inv, Complex.ofReal_inv]
  congr 3
  push_cast [Nat.cast_sub h1]
  rw [sub_add_cancel]

end CharTail

end TDLean.Spectral.CharTailBound
