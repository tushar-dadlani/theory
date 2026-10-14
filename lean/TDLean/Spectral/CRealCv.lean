/-
  TDLean.Spectral.CRealCv

  ORACLE: spectral-theory/CRealCv.v

  What the Rocq file proves. Over Rocq's constructive reals `CReal` it defines
  `cvQ a x := ∀ p : positive, ∃ N, ∀ n ≥ N, |inject_Q (a n) - x| ≤ 1/p` for a rational
  sequence `a` and proves a small convergence calculus: `inj_abs_le`, `inject_Q_diff`
  (casting), `cvQ_of_regular` (a rational sequence with a Cauchy modulus has a limit, via
  `CRealComplete`), `cvQ_eventually_eq`, `cvQ_reindex`, `abs_le_neg`, `cvQ_squeeze`,
  `cvQ_sq` (squares, under `|a n| ≤ 2`), `Qle_1_Qden`, `cvQ_term_le` (monotone terms lie
  below the limit), `cvQ_squeeze_const_upper`, `cvQ_le_const` — 12 results.

  Transcription. `CReal` ↦ `ℝ`, `inject_Q` ↦ the cast `ℚ → ℝ`, `1 # p` ↦ `1 / (p : ℕ+)`.
  **Axiom asymmetry (LEDGER.md §2):** the Rocq file is closed under the global context —
  constructive and axiom-free, with `cvQ_of_regular` returning the limit as data (`sigT`)
  from an *informative* modulus (`sig`). Every Lean counterpart here is tier L1
  (`propext, Classical.choice, Quot.sound`), and `cvQ_of_regular` is stated with `∃`. The
  Rocq version is strictly stronger on axioms; the Lean version is the classical shadow.

  mathlib identification. `cvQ a x ↔ Tendsto (fun n => (a n : ℝ)) atTop (𝓝 x)`
  (`cvQ_iff_tendsto`). Under it: `cvQ_of_regular` is completeness of ℝ
  (`cauchySeq_tendsto_of_complete` via `Metric.cauchySeq_iff`); `cvQ_eventually_eq` is
  `Tendsto.congr'`; `cvQ_reindex` is `Tendsto.comp` (its hypothesis is exactly
  `Tendsto phi atTop atTop`, `cvQ_reindex_tendsto`); `cvQ_squeeze` is
  `tendsto_of_tendsto_of_tendsto_of_le_of_le`; `cvQ_sq` is `Tendsto.mul`; `cvQ_term_le` is
  `Monotone.ge_of_tendsto`; `cvQ_le_const` is `le_of_tendsto'`.

  Findings.
  * All 12 statements are correct.
  * `cvQ_sq`'s hypothesis `|a n| ≤ 2` is unnecessary (every convergent sequence is bounded);
    `cvQ_sq_general` drops it. It is an artifact of the explicit ε-bookkeeping.
  * `cvQ_squeeze_const_upper` is the squeeze with `hi` constant `L`; it needs no new idea.
  No `Admitted` in the Rocq file.
-/
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Data.Real.Archimedean
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.Algebra.Order.Archimedean

namespace TDLean.Spectral.CRealCv

open Filter Topology

/-- Convergence of a rational sequence to a real, at rate `1/p`. -/
def cvQ (a : ℕ → ℚ) (x : ℝ) : Prop :=
  ∀ p : ℕ+, ∃ N : ℕ, ∀ n, N ≤ n → |((a n : ℚ) : ℝ) - x| ≤ 1 / (p : ℝ)

/-- **Identification with mathlib.** `cvQ` is ordinary convergence of the cast sequence. -/
theorem cvQ_iff_tendsto (a : ℕ → ℚ) (x : ℝ) :
    cvQ a x ↔ Tendsto (fun n => ((a n : ℚ) : ℝ)) atTop (𝓝 x) := by
  rw [Metric.tendsto_atTop]
  constructor
  · intro h ε hε
    obtain ⟨p, hp⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := h ⟨p + 1, p.succ_pos⟩
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq]
    have := hN n hn
    simp only [PNat.mk_coe, Nat.cast_add, Nat.cast_one] at this
    linarith
  · intro h p
    obtain ⟨N, hN⟩ := h (1 / (p : ℝ)) (by positivity)
    exact ⟨N, fun n hn => by have := hN n hn; rw [Real.dist_eq] at this; exact this.le⟩

/-- ORACLE: spectral-theory/CRealCv.v : inj_abs_le. -/
theorem inj_abs_le (q r : ℚ) (h : |q| ≤ r) : |(q : ℝ)| ≤ (r : ℝ) := by
  rw [← Rat.cast_abs]; exact_mod_cast h

/-- ORACLE: spectral-theory/CRealCv.v : inject_Q_diff. -/
theorem inject_Q_diff (a b : ℚ) : ((a - b : ℚ) : ℝ) = (a : ℝ) + -(b : ℝ) := by
  push_cast; ring

/-- ORACLE: spectral-theory/CRealCv.v : cvQ_of_regular. Classical shadow: `∃`, where Rocq
    returns the limit as constructive data from an informative modulus. -/
theorem cvQ_of_regular (a : ℕ → ℚ)
    (hmod : ∀ p : ℕ+, ∃ N : ℕ, ∀ i j, N ≤ i → N ≤ j → |a i - a j| ≤ 1 / (p : ℚ)) :
    ∃ x : ℝ, cvQ a x := by
  have hc : CauchySeq (fun n => ((a n : ℚ) : ℝ)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨p, hp⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := hmod ⟨p + 1, p.succ_pos⟩
    refine ⟨N, fun i hi j hj => ?_⟩
    rw [Real.dist_eq]
    have h1 := hN i j hi hj
    have h2 : ((|a i - a j| : ℚ) : ℝ) ≤ ((1 / ((p : ℚ) + 1) : ℚ) : ℝ) := by
      exact_mod_cast (by simpa using h1)
    push_cast at h2
    linarith
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨x, (cvQ_iff_tendsto a x).2 hx⟩

/-- ORACLE: spectral-theory/CRealCv.v : cvQ_eventually_eq. -/
theorem cvQ_eventually_eq (a b : ℕ → ℚ) (x : ℝ) (K : ℕ) (heq : ∀ n, K ≤ n → a n = b n)
    (hb : cvQ b x) : cvQ a x := by
  rw [cvQ_iff_tendsto] at *
  refine hb.congr' ?_
  filter_upwards [eventually_ge_atTop K] with n hn
  rw [heq n hn]

/-- ORACLE: spectral-theory/CRealCv.v : cvQ_reindex. -/
theorem cvQ_reindex (a : ℕ → ℚ) (x : ℝ) (phi : ℕ → ℕ) (ha : cvQ a x)
    (hdiv : ∀ m, ∃ K, ∀ n, K ≤ n → m ≤ phi n) : cvQ (fun n => a (phi n)) x := by
  intro p
  obtain ⟨N, hN⟩ := ha p
  obtain ⟨K, hK⟩ := hdiv N
  exact ⟨K, fun n hn => hN _ (hK n hn)⟩

/-- The divergence hypothesis of `cvQ_reindex` is `Tendsto phi atTop atTop`. -/
theorem cvQ_reindex_tendsto (a : ℕ → ℚ) (x : ℝ) (phi : ℕ → ℕ) (ha : cvQ a x)
    (hphi : Tendsto phi atTop atTop) : cvQ (fun n => a (phi n)) x :=
  cvQ_reindex a x phi ha fun m => eventually_atTop.1 (hphi.eventually_ge_atTop m)

/-- ORACLE: spectral-theory/CRealCv.v : abs_le_neg. -/
theorem abs_le_neg (z b : ℝ) (h : |z| ≤ b) : -b ≤ z := (abs_le.1 h).1

/-- ORACLE: spectral-theory/CRealCv.v : cvQ_squeeze. -/
theorem cvQ_squeeze (lo u hi : ℕ → ℚ) (L : ℝ) (hlo : cvQ lo L) (hhi : cvQ hi L)
    (hlu : ∀ n, lo n ≤ u n) (huh : ∀ n, u n ≤ hi n) : cvQ u L := by
  rw [cvQ_iff_tendsto] at *
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi (fun n => Rat.cast_le.2 (hlu n))
    (fun n => Rat.cast_le.2 (huh n))

/-- Squares of a convergent sequence converge to the square; no bound needed. -/
theorem cvQ_sq_general (a : ℕ → ℚ) (x : ℝ) (ha : cvQ a x) :
    cvQ (fun n => a n * a n) (x * x) := by
  rw [cvQ_iff_tendsto] at *
  simpa using ha.mul ha

/-- ORACLE: spectral-theory/CRealCv.v : cvQ_sq. The bound `|a n| ≤ 2` is unused; see
    `cvQ_sq_general`. -/
theorem cvQ_sq (a : ℕ → ℚ) (x : ℝ) (ha : cvQ a x) (_hb : ∀ n, |a n| ≤ 2) :
    cvQ (fun n => a n * a n) (x * x) :=
  cvQ_sq_general a x ha

/-- ORACLE: spectral-theory/CRealCv.v : Qle_1_Qden. -/
theorem Qle_1_Qden (d : ℚ) (hd : 0 < d) : 1 / (d.den : ℚ) ≤ d := by
  have hnum : (1 : ℤ) ≤ d.num := Rat.num_pos.2 hd
  have hden : (0 : ℚ) < d.den := by exact_mod_cast d.den_pos
  conv_rhs => rw [← Rat.num_div_den d]
  apply div_le_div_of_nonneg_right _ hden.le
  exact_mod_cast hnum

/-- ORACLE: spectral-theory/CRealCv.v : cvQ_term_le. -/
theorem cvQ_term_le (a : ℕ → ℚ) (x : ℝ) (ha : cvQ a x) (hmono : ∀ m n, m ≤ n → a m ≤ a n)
    (n0 : ℕ) : ((a n0 : ℚ) : ℝ) ≤ x := by
  rw [cvQ_iff_tendsto] at ha
  have hm : Monotone (fun n => ((a n : ℚ) : ℝ)) := fun m n h => Rat.cast_le.2 (hmono m n h)
  exact hm.ge_of_tendsto ha n0

/-- ORACLE: spectral-theory/CRealCv.v : cvQ_squeeze_const_upper. -/
theorem cvQ_squeeze_const_upper (lo u : ℕ → ℚ) (L : ℝ) (hlo : cvQ lo L)
    (hle : ∀ n, lo n ≤ u n) (hhi : ∀ n, ((u n : ℚ) : ℝ) ≤ L) : cvQ u L := by
  rw [cvQ_iff_tendsto] at *
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
    (fun n => Rat.cast_le.2 (hle n)) hhi

/-- ORACLE: spectral-theory/CRealCv.v : cvQ_le_const. -/
theorem cvQ_le_const (a : ℕ → ℚ) (x c : ℝ) (ha : cvQ a x) (hc : ∀ n, ((a n : ℚ) : ℝ) ≤ c) :
    x ≤ c := by
  rw [cvQ_iff_tendsto] at ha
  exact le_of_tendsto' ha hc

end TDLean.Spectral.CRealCv
