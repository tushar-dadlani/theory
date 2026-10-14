/-
  TDLean.Spectral.ConstructiveSqrtPi

  ORACLE: spectral-theory/ConstructiveSqrtPi.v

  WHAT THE ROCQ FILE PROVES (over `Q`, limit in the constructive `CReal`). With
  `half n = (1/2)^n` and the rational bisection `bis fuel lo hi a` for `√a` on `[lo, hi]`:
  `bis` stays in `[lo, hi]` (`bis_range`) and, for `0 ≤ lo ≤ hi ≤ 2`, `lo² ≤ a ≤ hi²`,
  `|bis² - a| ≤ 4 (hi - lo) (1/2)^fuel` (`bis_prec`). Applied to the Wallis approximants
  `cpi n` (`2 ≤ cpi n ≤ 4`, `cpi_ge2`), `sq n = bis n 1 2 (cpi n)` lies in `[1, 2]`
  (`sq_range`), `|sq n² - cpi n| ≤ 4 (1/2)^n` (`sq_prec`), `2|sq i - sq j| ≤ |sq i² - sq j²|`
  (`sq_lip`), and has the Cauchy modulus `6p` at precision `1/p` (`sq_regular`). Its limit
  `constructive_sqrt_pi` (`constructive_sqrt_pi_cv`) satisfies
  `constructive_sqrt_pi² = constructive_pi` (`gamma_half_sq_eq_pi`) and
  `1 ≤ constructive_sqrt_pi` (`gamma_half_pos`). Helpers: `qeq_le`, `half_pos`,
  `half_le_over_n`, `cvQ_opp`, `qeq_le_creal`, `cvQ_close` (a sequence eventually within
  `1/p` of a convergent one has the same limit), `cvQ_le`, `cvQ_unique`, `sq_sq_cv_sqrt`,
  `sq_sq_cv_pi`; the finite check `1.77 ≤ sq 15 ≤ 1.79` (`sq_is_numerically_sqrt_pi`).
  All 21 results ported (plus the definition `constructive_sqrt_pi`).

  MATHLIB IDENTIFICATIONS.
  * `constructive_sqrt_pi = √π` (`constructive_sqrt_pi_eq_sqrt_pi`), from
    `ConstructivePi.constructive_pi_eq_pi` (wave 3) and positivity; hence `sq n → √π`
    (`sq_tendsto_sqrt_pi`).
  * It is mathlib's `Real.Gamma (1/2)` (`constructive_sqrt_pi_eq_Gamma_half`, via
    `Real.Gamma_one_half_eq`) and the Gaussian integral `∫ x, exp (-x²)`
    (`constructive_sqrt_pi_eq_integral_gaussian`, via `integral_gaussian`). The Rocq header
    says this last identification "stays classical, unformalized"; it is proved here.
  * `cvQ` is `Tendsto` of the cast sequence (`CRealCv.cvQ_iff_tendsto`); `cvQ_le`,
    `cvQ_unique` are `le_of_tendsto_of_tendsto'`/`tendsto_nhds_unique`; `half n = (1/2)^n`.

  FINDINGS.
  * All 21 statements are true as stated; none is vacuous. `gamma_half_sq_eq_pi` and
    `gamma_half_pos` are named after `Γ(1/2)`, but the Rocq file proves them for the
    bisection limit only; that the limit is `Γ(1/2)` is the identification above.
  * The header says `cpi n ∈ [π, 4]`; the file uses only `2 ≤ cpi n ≤ 4`.
  * `sq_is_numerically_sqrt_pi` is a finite check (`n = 15`), checked here by
    `decide +kernel`; the general statement is `sq_tendsto_sqrt_pi`.
  * `qeq_le`, `qeq_le_creal` are setoid bookkeeping (`le_of_eq` over `ℚ`/`ℝ`).

  AXIOMS (LEDGER §2). The Rocq file is closed under the global context: its
  `constructive_sqrt_pi` is an axiom-free `CReal` computed from an informative modulus.
  The Lean `constructive_sqrt_pi` is a classical choice and every statement about it is tier
  L1 (`propext, Classical.choice, Quot.sound`). **The Rocq constructive version is strictly
  stronger on axioms**; the Lean port is its classical shadow, which in exchange identifies
  the limit with `√π = Γ(1/2) = ∫ exp(-x²)`.
-/
import TDLean.Spectral.ConstructivePi
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

namespace TDLean.Spectral.ConstructiveSqrtPi

open Filter Topology TDLean.Spectral.CRealCv TDLean.Spectral.PoissonLHS
  TDLean.Spectral.ConstructivePi

/-- ORACLE: spectral-theory/ConstructiveSqrtPi.v : qeq_le. -/
theorem qeq_le (a b : ℚ) (h : a = b) : a ≤ b := h.le

/-- Rocq `half n = (1/2)^n`. -/
def half : ℕ → ℚ
  | 0 => 1
  | k + 1 => (1 / 2) * half k

theorem half_eq (n : ℕ) : half n = (1 / 2) ^ n := by
  induction n with
  | zero => simp [half]
  | succ k ih => rw [half, ih, pow_succ, mul_comm]

/-- ORACLE: spectral-theory/ConstructiveSqrtPi.v : half_pos. -/
theorem half_pos (n : ℕ) : 0 < half n := by rw [half_eq]; positivity

/-- Rocq `bis`: rational bisection for `√a` on `[lo, hi]`. -/
def bis : ℕ → ℚ → ℚ → ℚ → ℚ
  | 0, lo, hi, _ => (lo + hi) * (1 / 2)
  | k + 1, lo, hi, a =>
    if ((lo + hi) * (1 / 2)) * ((lo + hi) * (1 / 2)) ≤ a then bis k ((lo + hi) * (1 / 2)) hi a
    else bis k lo ((lo + hi) * (1 / 2)) a

/-- ORACLE: spectral-theory/ConstructiveSqrtPi.v : bis_range. -/
theorem bis_range (fuel : ℕ) (lo hi a : ℚ) (hle : lo ≤ hi) :
    lo ≤ bis fuel lo hi a ∧ bis fuel lo hi a ≤ hi := by
  induction fuel generalizing lo hi with
  | zero => simp only [bis]; constructor <;> linarith
  | succ k ih =>
    simp only [bis]
    split_ifs
    · have := ih ((lo + hi) * (1 / 2)) hi (by linarith); constructor <;> linarith
    · have := ih lo ((lo + hi) * (1 / 2)) (by linarith); constructor <;> linarith

/-- ORACLE: spectral-theory/ConstructiveSqrtPi.v : bis_prec. -/
theorem bis_prec (fuel : ℕ) (lo hi a : ℚ) (hlo : 0 ≤ lo) (hle : lo ≤ hi) (hhi : hi ≤ 2)
    (hla : lo * lo ≤ a) (hah : a ≤ hi * hi) :
    |bis fuel lo hi a * bis fuel lo hi a - a| ≤ 4 * (hi - lo) * half fuel := by
  induction fuel generalizing lo hi with
  | zero =>
    simp only [bis, half]
    rw [abs_le]; constructor <;> nlinarith
  | succ k ih =>
    simp only [bis, half]
    split_ifs with h
    · refine (ih _ hi (by linarith) (by linarith) hhi h hah).trans (le_of_eq ?_); ring
    · refine (ih lo _ hlo (by linarith) (by linarith) hla (by push_neg at h; exact h.le)).trans
        (le_of_eq ?_)
      ring

/-- ORACLE: spectral-theory/ConstructiveSqrtPi.v : cpi_ge2. -/
theorem cpi_ge2 (n : ℕ) : 2 ≤ cpi n := by
  have h := cpi_tele n 0
  simp only [zero_add, mul_zero] at h
  have h0 : cpi 0 = 4 := rfl
  have hz : (Zn 1)⁻¹ = 1 := by simp [Zn]
  have hnn : 0 ≤ (Zn (2 * n + 1))⁻¹ := inv_nonneg.2 (Zn_le 0 _ (Nat.zero_le _))
  rw [h0, hz] at h
  linarith

/-- ORACLE: spectral-theory/ConstructiveSqrtPi.v : half_le_over_n. -/
theorem half_le_over_n (n : ℕ) : half n ≤ ((n + 1 : ℕ) : ℚ)⁻¹ := by
  induction n with
  | zero => simp [half]
  | succ n ih =>
    rw [half]
    have hx : (0 : ℚ) < ((n + 1 : ℕ) : ℚ) := by positivity
    calc 1 / 2 * half n ≤ 1 / 2 * ((n + 1 : ℕ) : ℚ)⁻¹ := by linarith
      _ = (2 * ((n + 1 : ℕ) : ℚ))⁻¹ := by field_simp
      _ ≤ ((n + 1 + 1 : ℕ) : ℚ)⁻¹ := inv_anti₀ (by positivity) (by push_cast; linarith)

/-- Rocq `sq n`: bisect `√(cpi n)` on `[1, 2]` with `n` steps. -/
def sq (n : ℕ) : ℚ := bis n 1 2 (cpi n)

/-- ORACLE: spectral-theory/ConstructiveSqrtPi.v : sq_range. -/
theorem sq_range (n : ℕ) : 1 ≤ sq n ∧ sq n ≤ 2 := bis_range n 1 2 _ (by norm_num)

/-- ORACLE: spectral-theory/ConstructiveSqrtPi.v : sq_prec. -/
theorem sq_prec (n : ℕ) : |sq n * sq n - cpi n| ≤ 4 * half n := by
  have := bis_prec n 1 2 (cpi n) (by norm_num) (by norm_num) le_rfl
    (by linarith [cpi_ge2 n]) (by linarith [cpi_le4 n])
  rw [show (4 : ℚ) * (2 - 1) = 4 by norm_num] at this
  exact this

/-- ORACLE: spectral-theory/ConstructiveSqrtPi.v : sq_lip. -/
theorem sq_lip (i j : ℕ) : 2 * |sq i - sq j| ≤ |sq i * sq i - sq j * sq j| := by
  obtain ⟨hi1, hi2⟩ := sq_range i
  obtain ⟨hj1, hj2⟩ := sq_range j
  rw [show sq i * sq i - sq j * sq j = (sq i - sq j) * (sq i + sq j) by ring, abs_mul,
    abs_of_pos (by linarith : 0 < sq i + sq j), mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)

theorem four_half_le (p : ℕ+) (n : ℕ) (hn : 6 * (p : ℕ) ≤ n) :
    4 * half n ≤ 2 / (3 * (p : ℚ)) := by
  have hp : (0 : ℚ) < p := by exact_mod_cast p.pos
  have h1 := half_le_over_n n
  have hn' : (6 * (p : ℚ)) ≤ ((n + 1 : ℕ) : ℚ) := by
    have h6 : 6 * (p : ℕ) ≤ n + 1 := by omega
    have : (6 * (p : ℚ)) ≤ (n : ℚ) + 1 := by exact_mod_cast h6
    push_cast; linarith
  have h2 : ((n + 1 : ℕ) : ℚ)⁻¹ ≤ (6 * (p : ℚ))⁻¹ := inv_anti₀ (by positivity) hn'
  have : 4 * (6 * (p : ℚ))⁻¹ = 2 / (3 * (p : ℚ)) := by field_simp; ring
  linarith

/-- ORACLE: spectral-theory/ConstructiveSqrtPi.v : sq_regular. Rocq returns the modulus
`N = max (6p) N_cpi(2p)` as data; with `cpi_regular`'s modulus `N = p` this is `6p`. -/
theorem sq_regular (p : ℕ+) (i j : ℕ) (hi : 6 * (p : ℕ) ≤ i) (hj : 6 * (p : ℕ) ≤ j) :
    |sq i - sq j| ≤ 1 / (p : ℚ) := by
  have hp : (0 : ℚ) < p := by exact_mod_cast p.pos
  have hc : |cpi i - cpi j| ≤ 1 / ((2 * p : ℕ+) : ℚ) :=
    cpi_regular (2 * p) i j (by simp; omega) (by simp; omega)
  simp only [PNat.mul_coe, PNat.val_ofNat, Nat.cast_mul, Nat.cast_ofNat] at hc
  have htri : |sq i * sq i - sq j * sq j| ≤
      |sq i * sq i - cpi i| + (|cpi i - cpi j| + |sq j * sq j - cpi j|) := by
    calc |sq i * sq i - sq j * sq j|
        = |(sq i * sq i - cpi i) + ((cpi i - cpi j) - (sq j * sq j - cpi j))| := by ring_nf
      _ ≤ |sq i * sq i - cpi i| + |(cpi i - cpi j) - (sq j * sq j - cpi j)| := abs_add_le _ _
      _ ≤ _ := by gcongr; exact abs_sub _ _
  have hbi := four_half_le p i hi
  have hbj := four_half_le p j hj
  have hpi := sq_prec i
  have hpj := sq_prec j
  have hlip := sq_lip i j
  have e : 2 / (3 * (p : ℚ)) + (1 / (2 * (p : ℚ)) + 2 / (3 * (p : ℚ))) ≤ 2 * (1 / (p : ℚ)) := by
    rw [div_add_div _ _ (by positivity) (by positivity), div_add_div _ _ (by positivity)
      (by positivity), div_le_iff₀ (by positivity)]
    field_simp
    nlinarith
  linarith

theorem sq_regular_exists :
    ∀ p : ℕ+, ∃ N : ℕ, ∀ i j, N ≤ i → N ≤ j → |sq i - sq j| ≤ 1 / (p : ℚ) :=
  fun p => ⟨6 * p, sq_regular p⟩

/-- ORACLE: spectral-theory/ConstructiveSqrtPi.v : constructive_sqrt_pi. The limit of `sq`
(Rocq: an axiom-free `CReal`; here a classical choice — see the header on axioms). -/
noncomputable def constructive_sqrt_pi : ℝ :=
  Classical.choose (cvQ_of_regular sq sq_regular_exists)

/-- ORACLE: spectral-theory/ConstructiveSqrtPi.v : constructive_sqrt_pi_cv. -/
theorem constructive_sqrt_pi_cv : cvQ sq constructive_sqrt_pi :=
  Classical.choose_spec (cvQ_of_regular sq sq_regular_exists)

/-- ORACLE: spectral-theory/ConstructiveSqrtPi.v : cvQ_opp. -/
theorem cvQ_opp (a : ℕ → ℚ) (x : ℝ) (h : cvQ a x) : cvQ (fun n => -a n) (-x) := by
  rw [cvQ_iff_tendsto] at *
  simpa using h.neg

/-- ORACLE: spectral-theory/ConstructiveSqrtPi.v : qeq_le_creal. -/
theorem qeq_le_creal (a b : ℝ) (h : a = b) : a ≤ b := h.le

/-- ORACLE: spectral-theory/ConstructiveSqrtPi.v : cvQ_close. -/
theorem cvQ_close (a b : ℕ → ℚ) (x : ℝ) (ha : cvQ a x)
    (hcl : ∀ p : ℕ+, ∃ N, ∀ n, N ≤ n → |b n - a n| ≤ 1 / (p : ℚ)) : cvQ b x := by
  intro p
  obtain ⟨N1, h1⟩ := ha (2 * p)
  obtain ⟨N2, h2⟩ := hcl (2 * p)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have e1 := h1 n (le_of_max_le_left hn)
  have e2 : |((b n - a n : ℚ) : ℝ)| ≤ ((1 / ((2 * p : ℕ+) : ℚ) : ℚ) : ℝ) :=
    inj_abs_le _ _ (h2 n (le_of_max_le_right hn))
  simp only [PNat.mul_coe, PNat.val_ofNat, Nat.cast_mul, Nat.cast_ofNat] at e1 e2
  push_cast at e2
  calc |((b n : ℚ) : ℝ) - x| = |((b n : ℝ) - a n) + ((a n : ℝ) - x)| := by ring_nf
    _ ≤ |(b n : ℝ) - a n| + |(a n : ℝ) - x| := abs_add_le _ _
    _ ≤ 1 / (2 * (p : ℝ)) + 1 / (2 * (p : ℝ)) := add_le_add e2 e1
    _ = 1 / (p : ℝ) := by field_simp; ring

/-- ORACLE: spectral-theory/ConstructiveSqrtPi.v : cvQ_le. -/
theorem cvQ_le (a : ℕ → ℚ) (x y : ℝ) (hx : cvQ a x) (hy : cvQ a y) : x ≤ y :=
  (tendsto_nhds_unique ((cvQ_iff_tendsto _ _).1 hx) ((cvQ_iff_tendsto _ _).1 hy)).le

/-- ORACLE: spectral-theory/ConstructiveSqrtPi.v : cvQ_unique. -/
theorem cvQ_unique (a : ℕ → ℚ) (x y : ℝ) (hx : cvQ a x) (hy : cvQ a y) : x = y :=
  le_antisymm (cvQ_le a x y hx hy) (cvQ_le a y x hy hx)

/-- ORACLE: spectral-theory/ConstructiveSqrtPi.v : sq_sq_cv_sqrt. -/
theorem sq_sq_cv_sqrt :
    cvQ (fun n => sq n * sq n) (constructive_sqrt_pi * constructive_sqrt_pi) :=
  cvQ_sq _ _ constructive_sqrt_pi_cv fun n => by
    obtain ⟨h1, h2⟩ := sq_range n; rw [abs_of_pos (by linarith)]; exact h2

/-- ORACLE: spectral-theory/ConstructiveSqrtPi.v : sq_sq_cv_pi. -/
theorem sq_sq_cv_pi : cvQ (fun n => sq n * sq n) constructive_pi := by
  refine cvQ_close cpi _ _ constructive_pi_cv fun p => ⟨6 * p, fun n hn => ?_⟩
  have hp : (0 : ℚ) < p := by exact_mod_cast p.pos
  have h1 := sq_prec n
  have h2 := four_half_le p n hn
  have : 2 / (3 * (p : ℚ)) ≤ 1 / p := by
    rw [div_le_div_iff₀ (by positivity) hp]; linarith
  linarith

/-- ORACLE: spectral-theory/ConstructiveSqrtPi.v : gamma_half_sq_eq_pi.
`constructive_sqrt_pi² = constructive_pi` (both bisection/Wallis limits). -/
theorem gamma_half_sq_eq_pi :
    constructive_sqrt_pi * constructive_sqrt_pi = constructive_pi :=
  cvQ_unique _ _ _ sq_sq_cv_sqrt sq_sq_cv_pi

/-- ORACLE: spectral-theory/ConstructiveSqrtPi.v : gamma_half_pos. -/
theorem gamma_half_pos : ((1 : ℚ) : ℝ) ≤ constructive_sqrt_pi := by
  have h := cvQ_le_const _ _ (-1) (cvQ_opp _ _ constructive_sqrt_pi_cv) fun n => by
    have := (sq_range n).1
    push_cast
    exact_mod_cast (by linarith : -sq n ≤ -1)
  push_cast
  linarith

/-- ORACLE: spectral-theory/ConstructiveSqrtPi.v : sq_is_numerically_sqrt_pi. A finite
check (`n = 15`), by kernel evaluation; the general statement is `sq_tendsto_sqrt_pi`. -/
theorem sq_is_numerically_sqrt_pi : (177 / 100 : ℚ) ≤ sq 15 ∧ sq 15 ≤ 179 / 100 := by
  decide +kernel

/-! ## Identification: `√π`, `Γ(1/2)`, the Gaussian integral -/

/-- **Headline.** The Rocq `constructive_sqrt_pi` is `√π`. -/
theorem constructive_sqrt_pi_eq_sqrt_pi : constructive_sqrt_pi = Real.sqrt Real.pi := by
  have h := gamma_half_sq_eq_pi
  rw [constructive_pi_eq_pi] at h
  have hpos : 0 ≤ constructive_sqrt_pi := by have := gamma_half_pos; push_cast at this; linarith
  rw [← h, Real.sqrt_mul_self hpos]

/-- The bisection sequence converges to `√π`. -/
theorem sq_tendsto_sqrt_pi :
    Tendsto (fun n => ((sq n : ℚ) : ℝ)) atTop (𝓝 (Real.sqrt Real.pi)) :=
  constructive_sqrt_pi_eq_sqrt_pi ▸ (cvQ_iff_tendsto _ _).1 constructive_sqrt_pi_cv

/-- The limit is mathlib's `Γ(1/2)` (the value `FEResidue` needs). -/
theorem constructive_sqrt_pi_eq_Gamma_half : constructive_sqrt_pi = Real.Gamma (1 / 2) := by
  rw [Real.Gamma_one_half_eq, constructive_sqrt_pi_eq_sqrt_pi]

/-- The limit is the Gaussian integral `∫ exp(-x²)` (Rocq: "classical, unformalized"). -/
theorem constructive_sqrt_pi_eq_integral_gaussian :
    constructive_sqrt_pi = ∫ x : ℝ, Real.exp (-1 * x ^ 2) := by
  rw [integral_gaussian, div_one, constructive_sqrt_pi_eq_sqrt_pi]

end TDLean.Spectral.ConstructiveSqrtPi
