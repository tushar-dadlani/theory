/-
  TDLean.Spectral.MuLog

  ORACLE: spectral-theory/MuLog.v

  WHAT IS PROVED. All 18 Rocq results. The divisor double-sum swap
  `Σ_{d∣n} Σ_{e∣n/d} F d e = Σ_{e∣n} Σ_{d∣n/e} F d e` (`div_swap`), through the list
  infrastructure Rocq uses (pair enumerations `flatpair`, `flatpair2`, their membership,
  duplicate-freeness and sums; the symmetric pair set `{(d,e) : d·e ∣ n}`, `pair_div`,
  `pair_swap_iff`), and Möbius inversion of `Σ_{d∣n} Λ(d) = log n`:
  `Λ(n) = Σ_{d∣n} μ(d) log(n/d)` (`Lam_eq_mulog`), with the sifting lemmas
  `Rls_sift0`, `Rls_sift`.

  MATHLIB IDENTIFICATIONS.
  * `Lam_eq_mulog` is the value at `n` of mathlib's `(μ : ArithmeticFunction ℝ) * log = Λ`
    (`ArithmeticFunction.moebius_mul_log_eq_vonMangoldt`), via `Nat.sum_divisorsAntidiagonal`
    (`vonMangoldt_eq_sum_moebius_log`); Rocq's `Lam`, `mu`, `divisors`, `Rls` are bridged by
    `VonMangoldtGlobal.Lam_eq_vonMangoldt`, `DirichletConv.mu_eq_moebius`,
    `RealMobius.Rls_divisors`. The proof below is mathlib's identity, not a transcription.
  * `div_swap` is `Finset.sum_comm'` over `Nat.divisors` (`div_swap_finset`), the membership
    condition being `pair_swap_iff`.
  * `flatpair g l` is `l.flatMap (fun d => (g d).map (d, ·))` (definition).

  FINDINGS. All true as stated, nothing vacuous. The hypothesis `1 ≤ n` of `div_swap`,
  `pair_swap_iff` and `Lam_eq_mulog` is unnecessary (at `n = 0` the divisor list is empty and
  `Λ 0 = 0`): `div_swap'`, `Lam_eq_mulog'`. `pair_div` does need `n ≥ 1` (at `n = 0` the right
  side holds for `d = e = 1`, the left side never). Rocq's `Nat.eqb x m` is rendered `x = m`.
  Axioms: Rocq closed; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.RealMobius
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

namespace TDLean.Spectral.MuLog

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open TDLean.Spectral.RealMobius (Rls Rls_cons Rls_ext Rls_perm Rls_scal Rls_app Rls_flat_map
  Rls_divisors Rls_eq_finset_sum)
open TDLean.Spectral.VonMangoldtGlobal (divisors in_divisors divisors_nodup Lam)
open TDLean.Spectral.DirichletConv (mu mu_eq_moebius)

/-! ## A. List infrastructure -/

/-- ORACLE: spectral-theory/MuLog.v : Rls_map. -/
theorem Rls_map {A B : Type*} (g : A → B) (f : B → ℝ) (l : List A) :
    Rls (l.map g) f = Rls l (fun x => f (g x)) := by
  simp [Rls, Function.comp_def]

/-- ORACLE: spectral-theory/MuLog.v : NoDup_map_inj. -/
theorem NoDup_map_inj {A B : Type*} (f : A → B) (l : List A)
    (hinj : ∀ x y, x ∈ l → y ∈ l → f x = f y → x = y) (hnd : l.Nodup) : (l.map f).Nodup :=
  List.Nodup.map_on (fun x hx y hy h => hinj x y hx hy h) hnd

/-- ORACLE: spectral-theory/MuLog.v : NoDup_app. -/
theorem NoDup_app {A : Type*} (l1 l2 : List A) (h1 : l1.Nodup) (h2 : l2.Nodup)
    (hd : ∀ x, x ∈ l1 → x ∉ l2) : (l1 ++ l2).Nodup :=
  List.nodup_append.2 ⟨h1, h2, fun a ha _ hb hab => hd a ha (hab ▸ hb)⟩

/-- ORACLE: spectral-theory/MuLog.v : flatpair. Pair enumeration of a nested sum. -/
def flatpair (g : ℕ → List ℕ) (l : List ℕ) : List (ℕ × ℕ) :=
  l.flatMap fun d => (g d).map fun e => (d, e)

/-- ORACLE: spectral-theory/MuLog.v : in_flatpair. -/
theorem in_flatpair (g : ℕ → List ℕ) (l : List ℕ) (d e : ℕ) :
    (d, e) ∈ flatpair g l ↔ d ∈ l ∧ e ∈ g d := by
  simp [flatpair]

/-- ORACLE: spectral-theory/MuLog.v : NoDup_flatpair. -/
theorem NoDup_flatpair (g : ℕ → List ℕ) (l : List ℕ) (hl : l.Nodup)
    (hg : ∀ d, (g d).Nodup) : (flatpair g l).Nodup := by
  induction l with
  | nil => simp [flatpair]
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    change ((g a).map (fun e => (a, e)) ++ flatpair g l).Nodup
    refine NoDup_app _ _ ((hg a).map fun _ _ h => (Prod.mk.inj h).2) (ih hl.2) ?_
    rintro ⟨xd, xe⟩ h1 h2
    simp only [List.mem_map, Prod.mk.injEq] at h1
    obtain ⟨_, _, rfl, rfl⟩ := h1
    exact hl.1 ((in_flatpair g l _ _).1 h2).1

/-- ORACLE: spectral-theory/MuLog.v : Rls_flatpair. -/
theorem Rls_flatpair (F : ℕ → ℕ → ℝ) (g : ℕ → List ℕ) (l : List ℕ) :
    Rls (flatpair g l) (fun de => F de.1 de.2) = Rls l (fun d => Rls (g d) (fun e => F d e)) := by
  unfold flatpair; rw [Rls_flat_map]
  exact Rls_ext _ _ _ fun d _ => by rw [Rls_map]

/-! ## B. The pair set `{(d, e) : d·e ∣ n}` is symmetric -/

theorem mem_divisors_iff (n d : ℕ) : d ∈ divisors n ↔ d ∈ Nat.divisors n := by
  rw [← VonMangoldtGlobal.divisors_toFinset, List.mem_toFinset]

/-- ORACLE: spectral-theory/MuLog.v : pair_div. -/
theorem pair_div (n d e : ℕ) (hn : 1 ≤ n) :
    (d ∈ divisors n ∧ e ∈ divisors (n / d)) ↔ (d * e ∣ n ∧ 1 ≤ d ∧ 1 ≤ e) := by
  simp only [mem_divisors_iff, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd, -⟩, he, hnd⟩
    refine ⟨(Nat.dvd_div_iff_mul_dvd hd).1 he, Nat.pos_of_dvd_of_pos hd (by omega),
      Nat.pos_of_dvd_of_pos he (Nat.pos_of_ne_zero hnd)⟩
  · rintro ⟨h, hd, he⟩
    have hdn : d ∣ n := (Nat.dvd_mul_right d e).trans h
    refine ⟨⟨hdn, by omega⟩, (Nat.dvd_div_iff_mul_dvd hdn).2 h, ?_⟩
    exact (Nat.div_pos (Nat.le_of_dvd (by omega) hdn) hd).ne'

/-- ORACLE: spectral-theory/MuLog.v : pair_swap_iff. -/
theorem pair_swap_iff (n d e : ℕ) (hn : 1 ≤ n) :
    (d ∈ divisors n ∧ e ∈ divisors (n / d)) ↔ (e ∈ divisors n ∧ d ∈ divisors (n / e)) := by
  rw [pair_div n d e hn, pair_div n e d hn, mul_comm]; tauto

/-- ORACLE: spectral-theory/MuLog.v : flatpair2. Pair enumeration grouped by the second index. -/
def flatpair2 (g : ℕ → List ℕ) (l : List ℕ) : List (ℕ × ℕ) :=
  l.flatMap fun e => (g e).map fun d => (d, e)

/-- ORACLE: spectral-theory/MuLog.v : in_flatpair2. -/
theorem in_flatpair2 (g : ℕ → List ℕ) (l : List ℕ) (d e : ℕ) :
    (d, e) ∈ flatpair2 g l ↔ e ∈ l ∧ d ∈ g e := by
  simp [flatpair2]

/-- ORACLE: spectral-theory/MuLog.v : NoDup_flatpair2. -/
theorem NoDup_flatpair2 (g : ℕ → List ℕ) (l : List ℕ) (hl : l.Nodup)
    (hg : ∀ e, (g e).Nodup) : (flatpair2 g l).Nodup := by
  induction l with
  | nil => simp [flatpair2]
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    change ((g a).map (fun d => (d, a)) ++ flatpair2 g l).Nodup
    refine NoDup_app _ _ ((hg a).map fun _ _ h => (Prod.mk.inj h).1) (ih hl.2) ?_
    rintro ⟨xd, xe⟩ h1 h2
    simp only [List.mem_map, Prod.mk.injEq] at h1
    obtain ⟨_, _, rfl, rfl⟩ := h1
    exact hl.1 ((in_flatpair2 g l _ _).1 h2).1

/-- ORACLE: spectral-theory/MuLog.v : Rls_flatpair2. -/
theorem Rls_flatpair2 (F : ℕ → ℕ → ℝ) (g : ℕ → List ℕ) (l : List ℕ) :
    Rls (flatpair2 g l) (fun de => F de.1 de.2)
      = Rls l (fun e => Rls (g e) (fun d => F d e)) := by
  unfold flatpair2; rw [Rls_flat_map]
  exact Rls_ext _ _ _ fun e _ => by rw [Rls_map]

/-! ## C. The divisor double-sum swap -/

/-- ORACLE: spectral-theory/MuLog.v : div_swap. Rocq's proof: the two pair enumerations are
  duplicate-free with the same members (`pair_swap_iff`), hence permutations. -/
theorem div_swap (F : ℕ → ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n) :
    Rls (divisors n) (fun d => Rls (divisors (n / d)) (fun e => F d e))
      = Rls (divisors n) (fun e => Rls (divisors (n / e)) (fun d => F d e)) := by
  rw [← Rls_flatpair F (fun d => divisors (n / d)) (divisors n),
    ← Rls_flatpair2 F (fun e => divisors (n / e)) (divisors n)]
  refine Rls_perm _ _ _ ((List.perm_ext_iff_of_nodup
    (NoDup_flatpair _ _ (divisors_nodup n) fun _ => divisors_nodup _)
    (NoDup_flatpair2 _ _ (divisors_nodup n) fun _ => divisors_nodup _)).2 ?_)
  rintro ⟨d, e⟩
  rw [in_flatpair, in_flatpair2]
  exact pair_swap_iff n d e hn

/-- mathlib form of `div_swap`: `Finset.sum_comm'` over `Nat.divisors`, for every `n`. -/
theorem div_swap_finset (F : ℕ → ℕ → ℝ) (n : ℕ) :
    ∑ d ∈ n.divisors, ∑ e ∈ (n / d).divisors, F d e
      = ∑ e ∈ n.divisors, ∑ d ∈ (n / e).divisors, F d e := by
  refine Finset.sum_comm' fun d e => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have := pair_swap_iff n d e hn
  simp only [mem_divisors_iff] at this
  exact this.trans and_comm

/-- `div_swap` without `1 ≤ n`. -/
theorem div_swap' (F : ℕ → ℕ → ℝ) (n : ℕ) :
    Rls (divisors n) (fun d => Rls (divisors (n / d)) (fun e => F d e))
      = Rls (divisors n) (fun e => Rls (divisors (n / e)) (fun d => F d e)) := by
  simp only [Rls_divisors]
  exact div_swap_finset F n

/-! ## D. `Λ = μ * log` -/

/-- ORACLE: spectral-theory/MuLog.v : Rls_zero. -/
theorem Rls_zero {A : Type*} (l : List A) : Rls l (fun _ => (0 : ℝ)) = 0 := by simp [Rls]

/-- ORACLE: spectral-theory/MuLog.v : Rls_sift0. -/
theorem Rls_sift0 (l : List ℕ) (c : ℝ) (m : ℕ) (hl : l.Nodup) (hm : m ∈ l) :
    Rls l (fun x => if x = m then c else 0) = c := by
  rw [Rls_eq_finset_sum _ _ hl, Finset.sum_ite_eq']
  simp [hm]

/-- ORACLE: spectral-theory/MuLog.v : Rls_sift. -/
theorem Rls_sift (l : List ℕ) (h : ℕ → ℝ) (m : ℕ) (hl : l.Nodup) (hm : m ∈ l) :
    Rls l (fun x => if x = m then h x else 0) = h m := by
  rw [Rls_eq_finset_sum _ _ hl, Finset.sum_ite_eq']
  simp [hm]

/-- mathlib form: `Λ n = Σ_{d ∣ n} μ(d) log(n/d)`, the value at `n` of
  `ArithmeticFunction.moebius_mul_log_eq_vonMangoldt`. Every `n`. -/
theorem vonMangoldt_eq_sum_moebius_log (n : ℕ) :
    Λ n = ∑ d ∈ n.divisors, (μ d : ℝ) * Real.log ((n / d : ℕ) : ℝ) := by
  have h := congrArg (fun F : ArithmeticFunction ℝ => F n) moebius_mul_log_eq_vonMangoldt
  simp only [mul_apply, intCoe_apply, log_apply] at h
  rw [← h, Nat.sum_divisorsAntidiagonal (fun a b => (μ a : ℝ) * Real.log (b : ℝ))]

/-- `Lam_eq_mulog` without `1 ≤ n`. -/
theorem Lam_eq_mulog' (n : ℕ) :
    Lam n = Rls (divisors n) (fun d => (mu d : ℝ) * Real.log ((n / d : ℕ) : ℝ)) := by
  rw [Rls_divisors, VonMangoldtGlobal.Lam_eq_vonMangoldt, vonMangoldt_eq_sum_moebius_log]
  simp only [mu_eq_moebius]

/-- ORACLE: spectral-theory/MuLog.v : Lam_eq_mulog. `Λ(n) = Σ_{d∣n} μ(d) log(n/d)`. -/
theorem Lam_eq_mulog (n : ℕ) (_hn : 1 ≤ n) :
    Lam n = Rls (divisors n) (fun d => (mu d : ℝ) * Real.log ((n / d : ℕ) : ℝ)) :=
  Lam_eq_mulog' n

end TDLean.Spectral.MuLog
