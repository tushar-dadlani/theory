/-
  TDLean.Millennium.CoqHyps -- the `Axiom`s of `millennium-problems/` that name real theorems or
  conjectures, stated faithfully (not asserted), and the ones that are vacuous.

  ORACLE: millennium-problems/BSD.v (Kolyvagin, BSD_FunctionalEquation, BSD_from_GHS),
          millennium-problems/NavierStokes.v (Kolmogorov_scaling), millennium-problems/EulerZeta.v
          (nth_prime, nth_prime_gt_1, primes_increasing, prime_factorization)

  * `BSD.v:198 Axiom Kolyvagin : (Rank E = 0 ∨ Rank E = 1) → Rank E = VanishingOrder E` has the
    **wrong direction**. Gross–Zagier and Kolyvagin (with modularity) prove: *analytic* rank `≤ 1`
    implies rank = analytic rank (`GrossZagierKolyvaginHyp`, a theorem not formalized here). The
    Rocq axiom assumes *algebraic* rank `≤ 1`; that converse is known only under extra hypotheses
    (Skinner–Urban, W. Zhang, …) and is open in general (`RankLeOneConverse`). Both are stated
    against the faithful `BSD.BSDAt`; the Rocq `Rank`, `VanishingOrder` are uninterpreted
    `Parameter`s on curves over ℝ, unrelated to its `LFunction`, so `BSD_from_GHS` (whose second
    hypothesis is its conclusion) is **circular**.
  * `BSD.v:86 Axiom BSD_FunctionalEquation : L(E, re, im) = L(E, 2 − re, im)` is **false** for the
    real `L`: the functional equation is for `Λ(s) = N^{s/2}(2π)^{−s}Γ(s)L(s)`, `Λ(s) = ±Λ(2 − s)`.
    For 11a1, `L(E, 3) ≈ 0.7527 ≠ 0` (absolutely convergent Euler product) while `L(E, −1) = 0`
    (pole of `Γ`); not formalized here (needs the continuation).
  * `NavierStokes.v:93 Axiom Kolmogorov_scaling : ∀ t ∈ (0, 1], ∃ C > 0, E t = C t^{−5/3}` is
    **vacuous**: the constant may depend on `t`, so it says only `E > 0` (`kolmogorov_vacuous`).
  * `EulerZeta.v`: `prime_factorization : m > 1 → ∃ k e, e > 0 ∧ True` is provable (not the
    fundamental theorem of arithmetic, as its comment says); `nth_prime_gt_1`,
    `primes_increasing` are true of the real prime sequence (`nth_prime_facts`). The file proves
    nothing about `ζ` (no `ζ` occurs).
-/
import TDLean.Millennium.BSD
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace TDLean.Millennium.CoqHyps

open TDLean.Millennium.BSD

/-- **Gross–Zagier–Kolyvagin** (a theorem, with modularity; not formalized here): if `L(E, s)` has
  an entire continuation vanishing to order `≤ 1` at `s = 1`, then BSD (rank part) holds for `E`.
  Stated against `BSD.BSDAt`; not asserted. -/
def GrossZagierKolyvaginHyp : Prop :=
  ∀ (E : WeierstrassCurve ℚ) (W : WeierstrassCurve ℤ), E.IsElliptic → IsMinimalModel W E →
    (∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ s : ℂ, 3 / 2 < s.re → F s = L W s) ∧
      analyticOrderAt F 1 ≤ 1) → BSDAt W E

/-- ORACLE (pending): BSD.v : Kolyvagin -- the direction the Rocq axiom actually asserts:
  *algebraic* rank `≤ 1` implies BSD. Open in general; stated, not asserted. -/
def RankLeOneConverse : Prop :=
  ∀ (E : WeierstrassCurve ℚ) (W : WeierstrassCurve ℤ), E.IsElliptic → IsMinimalModel W E →
    Module.rank ℤ E.toAffine.Point ≤ 1 → BSDAt W E

/-- ORACLE: NavierStokes.v : Kolmogorov_scaling -- **vacuous**: with `C` allowed to depend on `t`
  it is equivalent to positivity of the cascade on `(0, 1]`. -/
theorem kolmogorov_vacuous (E : ℝ → ℝ) :
    (∀ t ∈ Set.Ioc (0 : ℝ) 1, ∃ C > 0, E t = C * t ^ (-(5 / 3 : ℝ))) ↔
      ∀ t ∈ Set.Ioc (0 : ℝ) 1, 0 < E t := by
  constructor
  · intro h t ht
    obtain ⟨C, hC, hE⟩ := h t ht
    rw [hE]; exact mul_pos hC (Real.rpow_pos_of_pos ht.1 _)
  · intro h t ht
    have hp : 0 < t ^ (-(5 / 3 : ℝ)) := Real.rpow_pos_of_pos ht.1 _
    exact ⟨E t / t ^ (-(5 / 3 : ℝ)), div_pos (h t ht) hp, by field_simp⟩

/-- ORACLE: EulerZeta.v : nth_prime_gt_1, primes_increasing -- true of the real `n`-th prime
  (the Rocq `Parameter nth_prime` is also satisfied by `n ↦ n + 2`, so it is not pinned down). -/
theorem nth_prime_facts :
    (∀ n, (Nat.nth Nat.Prime n).Prime) ∧ (∀ n, 1 < Nat.nth Nat.Prime n) ∧
      StrictMono (Nat.nth Nat.Prime) :=
  ⟨fun n => Nat.nth_mem_of_infinite Nat.infinite_setOf_prime n,
    fun n => (Nat.nth_mem_of_infinite Nat.infinite_setOf_prime n).one_lt,
    Nat.nth_strictMono Nat.infinite_setOf_prime⟩

/-- ORACLE: EulerZeta.v : prime_factorization -- an `Axiom` there, and **provable** (`k = 0`,
  `e = 1`): its body `∃ k e, e > 0 ∧ True` is not the fundamental theorem of arithmetic. -/
theorem prime_factorization (m : ℕ) (_ : m > 1) : ∃ _k e : ℕ, e > 0 ∧ True :=
  ⟨0, 1, one_pos, trivial⟩

end TDLean.Millennium.CoqHyps
