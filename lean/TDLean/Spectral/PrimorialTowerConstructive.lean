/-
  TDLean.Spectral.PrimorialTowerConstructive

  ORACLE: spectral-theory/PrimorialTowerConstructive.v

  WHAT IS PROVED. The "tower principle" over ℚ (`cvQ_tower`): a monotone rational sequence
  `E` with every term `≤ zeta2c` and eventually dominating each partial sum `zpartQ N` of
  `Σ 1/(k+1)²` converges (`cvQ`) to `zeta2c`. Its instance: the Euler products
  `∏_{p ≤ n+1 prime} (1 − p^{−2})⁻¹` (`ZfactorQ (primes_upto (n+1))`) converge to `zeta2c`
  (`primorial_tower_zeta2`). Supporting lemmas: `qprod_app`, `qprod_ge1`, `efacQ_ge1`
  (`(1 − p^{−2})⁻¹ ≥ 1`), `ZfactorQ_app`, `ZfactorQ_ge1`, `primes_upto_prefix` (the prime list
  up to `b` extends the one up to `a ≤ b` by primes), `ZfactorQ_primes_mono` (monotonicity).
  All 9 Rocq results ported.

  AXIOM ASYMMETRY (LEDGER.md §2, recorded honestly). In Rocq `zeta2c` is a constructive real
  (`CReal`) and `Print Assumptions primorial_tower_zeta2` is "Closed under the global
  context". **The Rocq results are strictly stronger on axioms.** Here `CReal ↦ ℝ`, `cvQ` is
  `CRealCv.cvQ` (`= Tendsto` of the casts, `CRealCv.cvQ_iff_tendsto`) and every result reports
  `[propext, Classical.choice, Quot.sound]`; the port adds identifications, not axiom
  strength.

  TRANSCRIPTION. `Q` ↦ `ℚ` (`==` ↦ `=`), `inject_Q` ↦ the cast `ℚ → ℝ`, `CReal ↦ ℝ`; Rocq
  `prime` on `Z` is `PrimeFactorizationN.ZPrime`, `Forall P l` is `∀ x ∈ l, P x`, `S n` is
  `n + 1`. `qprod` is `PrimonGas`'s, `efacQ`/`ZfactorQ` are `EulerProductConstructive`'s,
  `primes_upto` is `EulerProductZeta`'s, `zpartQ`/`zeta2c` are `ZetaConstructive`'s.

  IDENTIFICATIONS. `primorial_tower_zeta2` is word for word the statement of wave 13's
  `EulerProductConstructive.euler_product_constructive` (same sequence, same limit); this file
  re-proves it through the tower principle (monotone + bounded + dominating) instead of the
  squeeze there (`primorial_tower_zeta2_wave13`). The limit `zeta2c` is `π²/6`
  (`ZetaMasterConstructive.zeta2c_eq_pi_sq_div_six`), and the rungs are mathlib's Euler
  products `∏_{p ∈ Nat.primesBelow (n+2)} (1 − p^{−2})⁻¹` (`primorial_tower_pi`), which
  increase (`primorial_tower_monotone`). `cvQ_tower` is the ℚ-valued form of the classical
  `PrimorialZeta.tower_is_zeta` (same three hypotheses).

  FINDINGS. All true and correctly stated; nothing vacuous. The name "primorial tower" is the
  Euler product over the primes `≤ n+1` (no primorial numbers appear). Nothing about ζ's zeros.
-/
import TDLean.Spectral.PrimonGas
import TDLean.Spectral.EulerReindex
import TDLean.Spectral.EulerProductZeta
import TDLean.Spectral.CRealCv
import TDLean.Spectral.ZetaConstructive
import TDLean.Spectral.ZetaSquareConstructive
import TDLean.Spectral.ZetaMasterConstructive
import TDLean.Spectral.EulerProductConstructive

namespace TDLean.Spectral.PrimorialTowerConstructive

open Filter Topology TDLean.Spectral.PrimonGas TDLean.Spectral.PrimeFactorizationN
  TDLean.Spectral.EulerReindex TDLean.Spectral.EulerProductZeta TDLean.Spectral.CRealCv
  TDLean.Spectral.ZetaConstructive TDLean.Spectral.EulerProductConstructive

/-! ## the constructive tower principle -/

/-- ORACLE: spectral-theory/PrimorialTowerConstructive.v : cvQ_tower. A monotone rational
sequence, bounded by `ζ(2)` and eventually above every partial sum, converges to `ζ(2)`. -/
theorem cvQ_tower (E : ℕ → ℚ) (hmono : ∀ m n, m ≤ n → E m ≤ E n)
    (hub : ∀ n, ((E n : ℚ) : ℝ) ≤ zeta2c) (hdom : ∀ N, ∃ n, zpartQ N ≤ E n) :
    cvQ E zeta2c := by
  intro p
  obtain ⟨M, hM⟩ := zeta2c_cv p
  obtain ⟨n0, hn0⟩ := hdom M
  refine ⟨n0, fun n hn => ?_⟩
  have h1 := abs_le_neg _ _ (hM M le_rfl)
  have h2 : ((zpartQ M : ℚ) : ℝ) ≤ ((E n : ℚ) : ℝ) := by
    exact_mod_cast hn0.trans (hmono n0 n hn)
  have h3 := hub n
  have hp : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
  rw [abs_le]; constructor <;> linarith

/-! ## ℚ product helpers, monotonicity of the Euler factor product -/

/-- ORACLE: spectral-theory/PrimorialTowerConstructive.v : qprod_app. -/
theorem qprod_app (l1 l2 : List ℚ) : qprod (l1 ++ l2) = qprod l1 * qprod l2 := by
  simp only [qprod_eq_prod, List.prod_append]

/-- ORACLE: spectral-theory/PrimorialTowerConstructive.v : qprod_ge1. -/
theorem qprod_ge1 (l : List ℚ) (h : ∀ x ∈ l, 1 ≤ x) : 1 ≤ qprod l := by
  induction l with
  | nil => simp [qprod]
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih fun x hx => h x (by simp [hx])
    simp only [qprod]; nlinarith

/-- ORACLE: spectral-theory/PrimorialTowerConstructive.v : efacQ_ge1. `(1 − p^{−2})⁻¹ ≥ 1`. -/
theorem efacQ_ge1 (p : ℤ) (hp : ZPrime p) : 1 ≤ efacQ p := by
  unfold efacQ
  have h0 := fug_pos p hp
  have h1 := fug_lt1 p hp
  exact one_le_inv₀ (by linarith) |>.2 (by linarith)

/-- ORACLE: spectral-theory/PrimorialTowerConstructive.v : ZfactorQ_app. -/
theorem ZfactorQ_app (a b : List ℤ) : ZfactorQ (a ++ b) = ZfactorQ a * ZfactorQ b := by
  unfold ZfactorQ; rw [List.map_append, qprod_app]

/-- ORACLE: spectral-theory/PrimorialTowerConstructive.v : ZfactorQ_ge1. -/
theorem ZfactorQ_ge1 (ps : List ℤ) (hps : ∀ p ∈ ps, ZPrime p) : 1 ≤ ZfactorQ ps := by
  unfold ZfactorQ
  refine qprod_ge1 _ fun x hx => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  exact efacQ_ge1 p (hps p hp)

/-- ORACLE: spectral-theory/PrimorialTowerConstructive.v : primes_upto_prefix. -/
theorem primes_upto_prefix (a b : ℕ) (hab : a ≤ b) :
    ∃ r, primes_upto b = primes_upto a ++ r ∧ ∀ p ∈ r, ZPrime p := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  refine ⟨(((List.range k).map ((a + 1) + ·)).filter fun n => decide n.Prime).map
    fun n : ℕ => (n : ℤ), ?_, ?_⟩
  · rw [primes_upto, primes_upto, show a + k + 1 = (a + 1) + k by omega, List.range_add,
      List.filter_append, List.map_append]
  · intro p hp
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hp
    obtain ⟨n, ⟨_, hn⟩, rfl⟩ := hp
    exact (EuclidPrimes.zprime_natCast_iff n).2 hn

/-- ORACLE: spectral-theory/PrimorialTowerConstructive.v : ZfactorQ_primes_mono. -/
theorem ZfactorQ_primes_mono (a b : ℕ) (hab : a ≤ b) :
    ZfactorQ (primes_upto (a + 1)) ≤ ZfactorQ (primes_upto (b + 1)) := by
  obtain ⟨r, hr, hpr⟩ := primes_upto_prefix (a + 1) (b + 1) (by omega)
  rw [hr, ZfactorQ_app]
  have h1 := ZfactorQ_ge1 r hpr
  have h0 := ZfactorQ_nonneg (primes_upto (a + 1)) (primes_upto_Forall _)
  nlinarith

/-! ## the concrete tower -/

/-- ORACLE: spectral-theory/PrimorialTowerConstructive.v : primorial_tower_zeta2.
`∏_{p ≤ n+1 prime} (1 − p^{−2})⁻¹ → ζ(2)` (over ℝ here; over `CReal` in Rocq). -/
theorem primorial_tower_zeta2 :
    cvQ (fun n => ZfactorQ (primes_upto (n + 1))) zeta2c :=
  cvQ_tower _ (fun m n h => ZfactorQ_primes_mono m n h)
    (fun _ => ZfactorQ_le_zeta2c _ (primes_upto_Forall _) (primes_upto_nodup _))
    (fun N => ⟨N, zpartQ_le_ZfactorQ_primes N⟩)

/-! ## identifications -/

/-- The same statement, from wave 13's squeeze proof
(`EulerProductConstructive.euler_product_constructive`): the two sequences are identical. -/
theorem primorial_tower_zeta2_wave13 :
    cvQ (fun n => ZfactorQ (primes_upto (n + 1))) zeta2c :=
  euler_product_constructive

/-- The rungs increase. -/
theorem primorial_tower_monotone :
    Monotone (fun n => ((ZfactorQ (primes_upto (n + 1)) : ℚ) : ℝ)) :=
  fun m n h => by
    change ((ZfactorQ (primes_upto (m + 1)) : ℚ) : ℝ) ≤ ((ZfactorQ (primes_upto (n + 1)) : ℚ) : ℝ)
    exact_mod_cast ZfactorQ_primes_mono m n h

/-- Over ℝ with mathlib's Euler product: `∏_{p ∈ primesBelow (n+2)} (1 − p^{−2})⁻¹ → π²/6`. -/
theorem primorial_tower_pi :
    Tendsto (fun n => ∏ p ∈ Nat.primesBelow (n + 2), (1 - PrimorialZeta.invSq p)⁻¹) atTop
      (𝓝 (Real.pi ^ 2 / 6)) := by
  rw [← ZetaMasterConstructive.zeta2c_eq_pi_sq_div_six]
  have h := (cvQ_iff_tendsto _ _).1 primorial_tower_zeta2
  refine h.congr fun n => ?_
  rw [ZfactorQ_primes_upto_eq]

end TDLean.Spectral.PrimorialTowerConstructive
