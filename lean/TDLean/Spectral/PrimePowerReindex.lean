/-
  TDLean.Spectral.PrimePowerReindex

  ORACLE: spectral-theory/PrimePowerReindex.v

  WHAT IS PROVED. All 29 Rocq results and the 12 definitions. The headline is
  `psi_le_picount_lnN : ψ(N) ≤ π(N) · log N` for `N ≥ 2` (`ψ = Chebyshev.psi`, `π` counted
  from scratch). Rocq's route: regroup `ψ(N) = Σ_{n≤N} Λ(n)` over prime powers `n = p^k`
  (computable `p`-adic exponent `expo`, `vp`), dominate the injective image by all pairs
  `(p, k)` (`incl_lsum_le`), Fubini, and `Σ_{k : p^k ≤ N} log p ≤ log N` (`inner_le`,
  from `p^{#k} ≤ N`, `pow_count_le`). The supporting results are ported one by one: primality
  `nprime ↔ ZPrime` (`nprime_iff_Zprime`), the Boolean test `primeb`, prime counting
  (`pi_count`, `pin`, `pi_count_pin`), the exponent (`vp_le`, `vp_correct`, `expo_le`,
  `expo_correct`, `expo_ge1`, `spf_le`), list sums (`Rlsum_*`, `NoDup_map_inj`,
  `NoDup_remove_A`, `sum_remove_A`, `incl_lsum_le`), and the prime-power bookkeeping
  (`Lam_zero_off`, `la_props`, `Lam_eq_g`, `list_max_in`). `psi_le_picount_lnN` itself is
  proved here over `Finset`s (the same inequality chain: `Λ(n) ≤ Σ_{p, k} [p^k = n] log p`,
  swap, `inner_le`), not by replaying the list reindexing.

  TRANSCRIPTION. Rocq's `prime (Z.of_nat n)` is `ZPrime (n : ℤ)`, i.e. `Nat.Prime n`
  (`EuclidPrimes.zprime_natCast_iff`); `primeb n` decides it (`decide (Nat.Prime n)`).
  `seq a n` is `List.range' a n`, `list_prod` is `×ˢ`, `remove eqd r l` is `remove r l`
  (`List.filter (· ≠ r)`,
  `DecidableEq` for `eqd`; `incl_lsum_le` uses `classical`), stdlib `list_max l` is `l.foldr max 0`.
  `Rsum` is `ChebyshevBound.Rsum`, `psi` is `Chebyshev.psi`, `Lam` is `VonMangoldtGlobal.Lam`.

  MATHLIB / REPOSITORY IDENTIFICATIONS.
  * `pi_count_eq_card`: `pi_count N = #{p ∈ [1, N] : p prime}`; `pi_count_eq_piCount`:
    `pi_count N = TDLean.PNT.piCount N` (the repository's from-scratch `π`; mathlib's
    `Nat.primeCounting` is banned).
  * `is_pp'_iff : is_pp' n = true ↔ IsPrimePow n`; so `la N` is the prime powers in `[1, N]`.
  * `expo_eq_factorization`: for a prime power `n`, `expo n = n.factorization n.minFac`.
  * `PNT_psi_le_piCount_mul_log`: `ψ(x) ≤ π(x) log x` for real `x ≥ 2`, over the repository's
    `TDLean.PNT.psi` / `piCount`. This is the `ψ` form of the brick
    `TDLean.PNT.theta_le_piCount_mul_log` (`θ(x) ≤ π(x) log x`), which cites this Rocq file
    as the analogue; the two are now both proved.

  FINDINGS. All true as stated, none vacuous. `incl_lsum_le` does not need `l2` duplicate-free
  (Rocq does not assume it either). `pow_count_le`'s `1 ≤ N` is needed (`p⁰ = 1 > 0`).
  Rocq: classical Reals only; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.Ell2Primes
import TDLean.Spectral.ChebyshevBound
import TDLean.Spectral.EuclidPrimes
import TDLean.Spectral.DirichletAP
import TDLean.Spectral.SelbergSum
import TDLean.PNT.PiCount

namespace TDLean.Spectral.PrimePowerReindex

open Finset ArithmeticFunction
open TDLean.Spectral.VonMangoldtGlobal (spf spf_ge2 spf_divides spf_nprime spf_eq_minFac nprime
  nprime_iff_prime is_pow is_pow_true_pow is_pow_pow_true spf_prime_pow Lam Lam_1
  Lam_eq_vonMangoldt)
open TDLean.Spectral.ChebyshevBound (Rsum Rsum_one_eq)
open TDLean.Spectral.Chebyshev (psi)
open TDLean.Spectral.PrimeFactorizationN (ZPrime)

/-! ## 0. Primality -/

/-- ORACLE: spectral-theory/PrimePowerReindex.v : nprime_iff_Zprime. -/
theorem nprime_iff_Zprime (p : ℕ) : nprime p ↔ ZPrime (p : ℤ) := by
  rw [nprime_iff_prime, EuclidPrimes.zprime_natCast_iff]

/-- ORACLE (definition): spectral-theory/PrimePowerReindex.v : primeb.
Rocq decides `prime (Z.of_nat n)`, which is `Nat.Prime n` (`nprime_iff_Zprime`). -/
def primeb (n : ℕ) : Bool := decide (Nat.Prime n)

/-- ORACLE: spectral-theory/PrimePowerReindex.v : primeb_true_iff. -/
theorem primeb_true_iff (n : ℕ) : primeb n = true ↔ nprime n := by
  rw [primeb, decide_eq_true_iff, nprime_iff_prime]

/-- ORACLE: spectral-theory/PrimePowerReindex.v : primeb_nprime. -/
theorem primeb_nprime (n : ℕ) (h : primeb n = true) : nprime n := (primeb_true_iff n).1 h

/-! ## 1. Prime counting -/

/-- ORACLE (definition): spectral-theory/PrimePowerReindex.v : pi_count. -/
noncomputable def pi_count (N : ℕ) : ℝ := Rsum (fun n => if primeb n then 1 else 0) 1 N

/-- ORACLE (definition): spectral-theory/PrimePowerReindex.v : pin. -/
def pin (N : ℕ) : ℕ := ((List.range' 1 N).filter primeb).length

/-! ## 2. List-sum helpers -/

/-- ORACLE (definition): spectral-theory/PrimePowerReindex.v : Rlsum. -/
noncomputable def Rlsum (l : List ℝ) : ℝ := l.foldr (· + ·) 0

theorem Rlsum_eq_sum (l : List ℝ) : Rlsum l = l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [Rlsum, List.foldr_cons, List.sum_cons] at ih ⊢; rw [ih]

/-- ORACLE: spectral-theory/PrimePowerReindex.v : Rsum_one. -/
theorem Rsum_one (a n : ℕ) : Rsum (fun _ => 1) a n = n := by simp [Rsum]

theorem Rsum_eq_list (f : ℕ → ℝ) (a n : ℕ) : Rsum f a n = ((List.range' a n).map f).sum := by
  induction n generalizing a with
  | zero => simp [Rsum]
  | succ n ih =>
    rw [Rsum, sum_range_succ', List.range'_succ, List.map_cons, List.sum_cons, ← ih (a + 1),
      Rsum, add_zero, add_comm]
    congr 1; exact sum_congr rfl fun i _ => by rw [Nat.add_assoc, Nat.add_comm 1 i]

theorem sum_map_ite_one (b : ℕ → Bool) (l : List ℕ) :
    (l.map fun i => if b i then (1 : ℝ) else 0).sum = (l.filter b).length := by
  induction l with
  | nil => simp
  | cons a l ih => cases h : b a <;> simp [h, ih]; ring

/-- ORACLE: spectral-theory/PrimePowerReindex.v : Rsum_count. -/
theorem Rsum_count (b : ℕ → Bool) (a n : ℕ) :
    Rsum (fun i => if b i then 1 else 0) a n = ((List.range' a n).filter b).length := by
  rw [Rsum_eq_list, sum_map_ite_one]

/-- ORACLE: spectral-theory/PrimePowerReindex.v : pi_count_pin. -/
theorem pi_count_pin (N : ℕ) : pi_count N = pin N := Rsum_count _ 1 N

/-- `pi_count N = #{p ∈ [1, N] : p prime}`. -/
theorem pi_count_eq_card (N : ℕ) : pi_count N = ((Icc 1 N).filter Nat.Prime).card := by
  rw [pi_count, Rsum_one_eq, ← sum_boole]
  simp [primeb]

/-- `pi_count` is the repository's prime-counting function `TDLean.PNT.piCount`. -/
theorem pi_count_eq_piCount (N : ℕ) : pi_count N = TDLean.PNT.piCount N := by
  rw [pi_count_eq_card, TDLean.PNT.piCount, Nat.floor_natCast]
  congr 2; ext p
  simp only [mem_filter, mem_Icc, mem_range]
  constructor
  · rintro ⟨⟨-, h⟩, hp⟩; exact ⟨by omega, hp⟩
  · rintro ⟨h, hp⟩; exact ⟨⟨hp.one_lt.le, by omega⟩, hp⟩

/-! ## 3. A computable `p`-adic exponent -/

/-- ORACLE (definition): spectral-theory/PrimePowerReindex.v : vp. -/
def vp : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | f + 1, p, n => if n = 1 then 0 else if n % p = 0 then vp f p (n / p) + 1 else 0

/-- ORACLE (definition): spectral-theory/PrimePowerReindex.v : expo. -/
def expo (n : ℕ) : ℕ := vp n (spf n) n

/-- ORACLE: spectral-theory/PrimePowerReindex.v : vp_le. -/
theorem vp_le (fuel p n : ℕ) : vp fuel p n ≤ fuel := by
  induction fuel generalizing n with
  | zero => simp [vp]
  | succ f ih =>
    simp only [vp]; split_ifs
    · omega
    · have := ih (n / p); omega
    · omega

/-- ORACLE: spectral-theory/PrimePowerReindex.v : expo_le. -/
theorem expo_le (n : ℕ) : expo n ≤ n := vp_le _ _ _

/-- ORACLE: spectral-theory/PrimePowerReindex.v : vp_correct. -/
theorem vp_correct (fuel p n : ℕ) (_hp : 2 ≤ p) (hpow : is_pow fuel p n = true) :
    n = p ^ vp fuel p n := by
  induction fuel generalizing n with
  | zero => simp [is_pow] at hpow
  | succ f ih =>
    simp only [is_pow] at hpow
    simp only [vp]
    split_ifs at hpow ⊢ with h1 h2
    · simp [h1]
    · rw [pow_succ, ← ih (n / p) hpow, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h2)]

/-- ORACLE: spectral-theory/PrimePowerReindex.v : expo_correct. -/
theorem expo_correct (n : ℕ) (hn : 2 ≤ n) (hpow : is_pow n (spf n) n = true) :
    spf n ^ expo n = n :=
  (vp_correct n (spf n) n (spf_ge2 n hn) hpow).symm

/-- ORACLE: spectral-theory/PrimePowerReindex.v : expo_ge1. -/
theorem expo_ge1 (n : ℕ) (hn : 2 ≤ n) : 1 ≤ expo n := by
  have hmod : n % spf n = 0 := Nat.mod_eq_zero_of_dvd (spf_divides n hn)
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [expo, vp, if_neg (show k + 1 ≠ 1 by omega), hmod, if_true]
  omega

/-- ORACLE: spectral-theory/PrimePowerReindex.v : spf_le. -/
theorem spf_le (n : ℕ) (hn : 2 ≤ n) : spf n ≤ n := Nat.le_of_dvd (by omega) (spf_divides n hn)

/-! ## 4. Generic list-sum machinery -/

/-- ORACLE: spectral-theory/PrimePowerReindex.v : Rlsum_cons. -/
theorem Rlsum_cons (x : ℝ) (l : List ℝ) : Rlsum (x :: l) = x + Rlsum l := rfl

/-- ORACLE: spectral-theory/PrimePowerReindex.v : Rlsum_map_le. -/
theorem Rlsum_map_le {A : Type*} (f g : A → ℝ) (l : List A) (h : ∀ x ∈ l, f x ≤ g x) :
    Rlsum (l.map f) ≤ Rlsum (l.map g) := by
  rw [Rlsum_eq_sum, Rlsum_eq_sum]; exact List.sum_le_sum h

/-- ORACLE: spectral-theory/PrimePowerReindex.v : Rlsum_map_nonneg. -/
theorem Rlsum_map_nonneg {A : Type*} (f : A → ℝ) (l : List A) (h : ∀ x ∈ l, 0 ≤ f x) :
    0 ≤ Rlsum (l.map f) := by
  rw [Rlsum_eq_sum]; exact List.sum_nonneg (by simpa using h)

/-- ORACLE: spectral-theory/PrimePowerReindex.v : NoDup_map_inj. -/
theorem NoDup_map_inj {A B : Type*} (f : A → B) (l : List A)
    (hinj : ∀ x y, x ∈ l → y ∈ l → f x = f y → x = y) (hnd : l.Nodup) : (l.map f).Nodup :=
  VonMangoldtGlobal.NoDup_map_inj f l hinj hnd

/-- Rocq stdlib `remove eqd r l`: delete every occurrence of `r`. -/
def remove {A : Type*} [DecidableEq A] (r : A) (l : List A) : List A :=
  l.filter fun x => !decide (x = r)

/-- ORACLE: spectral-theory/PrimePowerReindex.v : NoDup_remove_A. -/
theorem NoDup_remove_A {A : Type*} [DecidableEq A] (r : A) (l : List A) (h : l.Nodup) :
    (remove r l).Nodup := h.filter _

/-- ORACLE: spectral-theory/PrimePowerReindex.v : sum_remove_A. -/
theorem sum_remove_A {A : Type*} [DecidableEq A] (h : A → ℝ) (r : A) (l : List A)
    (hin : r ∈ l) (hnd : l.Nodup) :
    Rlsum (l.map h) = h r + Rlsum ((remove r l).map h) := by
  induction l with
  | nil => simp at hin
  | cons a l ih =>
    rw [List.nodup_cons] at hnd
    simp only [remove, List.filter_cons, List.map_cons, Rlsum_cons] at ih ⊢
    by_cases har : a = r
    · subst har
      have hfil : l.filter (fun x => !decide (x = a)) = l :=
        List.filter_eq_self.2 fun x hx => by
          simp only [Bool.not_eq_true', decide_eq_false_iff_not]
          rintro rfl; exact hnd.1 hx
      simp [hfil]
    · have hr : r ∈ l := by
        rcases List.mem_cons.1 hin with h' | h'
        · exact absurd h'.symm har
        · exact h'
      simp only [har, decide_false, Bool.not_false, if_true, List.map_cons, Rlsum_cons]
      rw [ih hr hnd.2]; ring

/-- ORACLE: spectral-theory/PrimePowerReindex.v : incl_lsum_le.
A duplicate-free `l1 ⊆ l2` has the smaller sum of a function nonnegative on `l2`. -/
theorem incl_lsum_le {A : Type*} (h : A → ℝ) (l2 l1 : List A)
    (hnd : l1.Nodup) (hincl : l1 ⊆ l2) (hpos : ∀ y ∈ l2, 0 ≤ h y) :
    Rlsum (l1.map h) ≤ Rlsum (l2.map h) := by
  classical
  induction l2 generalizing l1 with
  | nil =>
    rw [List.subset_nil.1 hincl]
  | cons r l2 ih =>
    rw [List.map_cons, Rlsum_cons]
    have hpos' : ∀ y ∈ l2, 0 ≤ h y := fun y hy => hpos y (List.mem_cons_of_mem r hy)
    by_cases hin : r ∈ l1
    · rw [sum_remove_A h r l1 hin hnd]
      refine add_le_add le_rfl (ih _ (NoDup_remove_A r l1 hnd) (fun x hx => ?_) hpos')
      simp only [remove, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hx
      rcases List.mem_cons.1 (hincl hx.1) with h' | h'
      · exact absurd h' hx.2
      · exact h'
    · have hsub : l1 ⊆ l2 := fun x hx => by
        rcases List.mem_cons.1 (hincl hx) with h' | h'
        · subst h'; exact absurd hx hin
        · exact h'
      have := ih l1 hnd hsub hpos'
      have := hpos r List.mem_cons_self
      linarith

/-- ORACLE: spectral-theory/PrimePowerReindex.v : Rlsum_map_const. -/
theorem Rlsum_map_const {A : Type*} (c : ℝ) (l : List A) :
    Rlsum (l.map fun _ => c) = c * l.length := by
  rw [Rlsum_eq_sum]; simp [mul_comm]

/-- ORACLE: spectral-theory/PrimePowerReindex.v : Rlsum_map_filter_zero. -/
theorem Rlsum_map_filter_zero {A : Type*} (f : A → ℝ) (b : A → Bool) (l : List A)
    (h : ∀ x ∈ l, b x = false → f x = 0) :
    Rlsum (l.map f) = Rlsum ((l.filter b).map f) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ih' := ih fun x hx => h x (List.mem_cons_of_mem a hx)
    rw [List.filter_cons]
    cases hb : b a
    · simp only [Bool.false_eq_true, if_false, List.map_cons, Rlsum_cons, ← ih',
        h a List.mem_cons_self hb, zero_add]
    · simp only [if_true, List.map_cons, Rlsum_cons, ih']

/-! ## 5. Prime-counting building blocks -/

/-- ORACLE (definition): spectral-theory/PrimePowerReindex.v : primes. -/
def primes (N : ℕ) : List ℕ := (List.range' 1 N).filter primeb

/-- ORACLE (definition): spectral-theory/PrimePowerReindex.v : is_pp'. -/
def is_pp' (n : ℕ) : Bool := decide (2 ≤ n) && is_pow n (spf n) n

/-- ORACLE (definition): spectral-theory/PrimePowerReindex.v : la. -/
def la (N : ℕ) : List ℕ := (List.range' 1 N).filter is_pp'

/-- ORACLE (definition): spectral-theory/PrimePowerReindex.v : gN. -/
noncomputable def gN (N p k : ℕ) : ℝ := if p ^ k ≤ N then Real.log p else 0

/-- ORACLE (definition): spectral-theory/PrimePowerReindex.v : inner.
`Σ_{k=1}^{N+1} [p^k ≤ N] log p`. -/
noncomputable def inner (N p : ℕ) : ℝ := Rlsum ((List.range' 1 (N + 1)).map (gN N p))

/-- `is_pp'` is mathlib's `IsPrimePow`. -/
theorem is_pp'_iff (n : ℕ) : is_pp' n = true ↔ IsPrimePow n := by
  rw [is_pp', Bool.and_eq_true, decide_eq_true_iff, isPrimePow_nat_iff]
  constructor
  · rintro ⟨hn, hpow⟩
    obtain ⟨k, hk⟩ := is_pow_true_pow _ _ _ (spf_ge2 n hn) hpow
    refine ⟨spf n, k, (nprime_iff_prime _).1 (spf_nprime n hn), Nat.pos_of_ne_zero ?_, hk.symm⟩
    rintro rfl; simp at hk; omega
  · rintro ⟨p, k, hp, hk, rfl⟩
    have hp' := (nprime_iff_prime p).2 hp
    have h2 : 2 ≤ p ^ k := hp.two_le.trans (Nat.le_self_pow hk.ne' p)
    refine ⟨h2, ?_⟩
    rw [spf_prime_pow p k hp' hk]
    exact is_pow_pow_true _ p k hp.two_le (Nat.lt_pow_self hp.one_lt)

/-- ORACLE: spectral-theory/PrimePowerReindex.v : ln_INR_nonneg. -/
theorem ln_INR_nonneg (p : ℕ) (hp : 1 ≤ p) : 0 ≤ Real.log p :=
  Real.log_nonneg (by exact_mod_cast hp)

/-- ORACLE: spectral-theory/PrimePowerReindex.v : Lam_zero_off. -/
theorem Lam_zero_off (n : ℕ) (hn : 1 ≤ n) (hf : is_pp' n = false) : Lam n = 0 := by
  rw [is_pp', Bool.and_eq_false_iff] at hf
  rcases hf with h | h
  · obtain rfl : n = 1 := by simp at h; omega
    exact Lam_1
  · simp [Lam, h]

/-- ORACLE: spectral-theory/PrimePowerReindex.v : la_props. -/
theorem la_props (N n : ℕ) (hn : n ∈ la N) :
    2 ≤ n ∧ n ≤ N ∧ is_pow n (spf n) n = true := by
  simp only [la, List.mem_filter, List.mem_range'_1, is_pp', Bool.and_eq_true,
    decide_eq_true_iff] at hn
  exact ⟨hn.2.1, by omega, hn.2.2⟩

/-- For a prime power `n`, `expo n = n.factorization n.minFac`. -/
theorem expo_eq_factorization (n : ℕ) (hn : 2 ≤ n) (hpow : is_pow n (spf n) n = true) :
    expo n = n.factorization n.minFac := by
  have hp := (nprime_iff_prime _).1 (spf_nprime n hn)
  calc expo n = (spf n ^ expo n).factorization (spf n) := by
        rw [hp.factorization_pow, Finsupp.single_eq_same]
    _ = n.factorization n.minFac := by rw [expo_correct n hn hpow, spf_eq_minFac n hn]

/-- ORACLE: spectral-theory/PrimePowerReindex.v : Lam_eq_g. -/
theorem Lam_eq_g (N n : ℕ) (hn : n ∈ la N) : Lam n = gN N (spf n) (expo n) := by
  obtain ⟨hn2, hnN, hpow⟩ := la_props N n hn
  rw [gN, expo_correct n hn2 hpow, if_pos hnN]
  simp [Lam, hpow]

/-- ORACLE: spectral-theory/PrimePowerReindex.v : list_max_in.
(Rocq stdlib `list_max l = fold_right max 0 l`.) -/
theorem list_max_in (l : List ℕ) (hl : l ≠ []) : l.foldr max 0 ∈ l := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a l ih =>
    rw [List.foldr_cons]
    rcases l with _ | ⟨b, l'⟩
    · simp
    · rcases max_choice a ((b :: l').foldr max 0) with h | h <;> rw [h]
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem a (ih (List.cons_ne_nil b l'))

/-- ORACLE: spectral-theory/PrimePowerReindex.v : pow_count_le.
`p^{#{k ∈ [1, N+1] : p^k ≤ N}} ≤ N`. -/
theorem pow_count_le (p N : ℕ) (hp : 2 ≤ p) (hN : 1 ≤ N) :
    p ^ ((List.range' 1 (N + 1)).filter (fun k => decide (p ^ k ≤ N))).length ≤ N := by
  set L := (List.range' 1 (N + 1)).filter (fun k => decide (p ^ k ≤ N))
  have hsub : L ⊆ List.range' 1 (Nat.log p N) := fun k hk => by
    simp only [L, List.mem_filter, List.mem_range'_1, decide_eq_true_iff] at hk
    rw [List.mem_range'_1]
    refine ⟨hk.1.1, ?_⟩
    have := Nat.le_log_of_pow_le (by omega) hk.2
    omega
  have hlen : L.length ≤ Nat.log p N := by
    have := (List.Nodup.filter _ List.nodup_range').subperm hsub
    simpa using this.length_le
  calc p ^ L.length ≤ p ^ Nat.log p N := Nat.pow_le_pow_right (by omega) hlen
    _ ≤ N := Nat.pow_log_le_self p (by omega)

theorem sum_map_ite_const (c : ℝ) (b : ℕ → Bool) (l : List ℕ) :
    (l.map fun i => if b i then c else 0).sum = c * (l.filter b).length := by
  induction l with
  | nil => simp
  | cons a l ih => cases h : b a <;> simp [h, ih]; ring

/-- ORACLE: spectral-theory/PrimePowerReindex.v : inner_le.
`Σ_{k=1}^{N+1} [p^k ≤ N] log p ≤ log N`. -/
theorem inner_le (N p : ℕ) (hp : 2 ≤ p) (hN : 2 ≤ N) : inner N p ≤ Real.log N := by
  set K := ((List.range' 1 (N + 1)).filter (fun k => decide (p ^ k ≤ N))).length
  have heq : inner N p = Real.log p * K := by
    rw [inner, Rlsum_eq_sum, ← sum_map_ite_const]
    congr 1; refine List.map_congr_left fun k _ => ?_
    simp [gN]
  have hpK := pow_count_le p N hp (by omega)
  rw [heq, mul_comm, ← Real.log_pow]
  exact Real.log_le_log (by positivity) (by exact_mod_cast hpK)

/-! ## 6. The reindexing theorem -/

/-- ORACLE (definition): spectral-theory/PrimePowerReindex.v : pnat_eq_dec. -/
def pnat_eq_dec : DecidableEq (ℕ × ℕ) := inferInstance

/-- `inner N p` as a `Finset` sum. -/
theorem inner_eq_sum (N p : ℕ) : inner N p = ∑ k ∈ Icc 1 (N + 1), gN N p k := by
  rw [inner, Rlsum_eq_sum, ← SelbergSum.Rls_seq]; rfl

/-- ORACLE: spectral-theory/PrimePowerReindex.v : psi_le_picount_lnN.
**`ψ(N) ≤ π(N) · log N`** for `N ≥ 2`. -/
theorem psi_le_picount_lnN (N : ℕ) (hN : 2 ≤ N) : psi N ≤ pi_count N * Real.log N := by
  set P := (Icc 1 N).filter Nat.Prime with hP
  set F : ℕ → ℕ → ℕ → ℝ := fun n p k => if p ^ k = n then Real.log p else 0 with hF
  have hFnn : ∀ n, ∀ p ∈ P, ∀ k, 0 ≤ F n p k := fun n p hp k => by
    simp only [hF]; split_ifs
    · exact ln_INR_nonneg p (mem_Icc.1 (mem_filter.1 hp).1).1
    · exact le_rfl
  -- pointwise: `Λ n ≤ Σ_{p ∈ P} Σ_{k ∈ [1, N+1]} [p^k = n] log p`
  have hpt : ∀ n ∈ Icc 1 N, Λ n ≤ ∑ p ∈ P, ∑ k ∈ Icc 1 (N + 1), F n p k := by
    intro n hn
    have hnN := (mem_Icc.1 hn).2
    by_cases hpp : IsPrimePow n
    · obtain ⟨q, j, hq, hj, rfl⟩ := (isPrimePow_nat_iff _).1 hpp
      have hqP : q ∈ P := mem_filter.2 ⟨mem_Icc.2 ⟨hq.one_lt.le,
        (Nat.le_self_pow hj.ne' q).trans hnN⟩, hq⟩
      have hjK : j ∈ Icc 1 (N + 1) :=
        mem_Icc.2 ⟨hj, by have := Nat.lt_pow_self (n := j) hq.one_lt; omega⟩
      rw [vonMangoldt_apply_pow hj.ne', vonMangoldt_apply_prime hq]
      calc Real.log q = F (q ^ j) q j := by simp [hF]
        _ ≤ ∑ k ∈ Icc 1 (N + 1), F (q ^ j) q k :=
          single_le_sum (f := fun k => F (q ^ j) q k) (fun k _ => hFnn _ q hqP k) hjK
        _ ≤ ∑ p ∈ P, ∑ k ∈ Icc 1 (N + 1), F (q ^ j) p k :=
          single_le_sum (f := fun p => ∑ k ∈ Icc 1 (N + 1), F (q ^ j) p k)
            (fun p hp => sum_nonneg fun k _ => hFnn _ p hp k) hqP
    · rw [vonMangoldt_apply, if_neg hpp]
      exact sum_nonneg fun p hp => sum_nonneg fun k _ => hFnn n p hp k
  -- swap and evaluate
  have hswap : ∑ n ∈ Icc 1 N, ∑ p ∈ P, ∑ k ∈ Icc 1 (N + 1), F n p k
      = ∑ p ∈ P, inner N p := by
    rw [sum_comm]
    refine sum_congr rfl fun p hp => ?_
    rw [sum_comm, inner_eq_sum]
    refine sum_congr rfl fun k _ => ?_
    simp only [hF, gN]
    rw [sum_ite_eq]
    have hp1 : 1 ≤ p ^ k := Nat.one_le_pow _ _ (mem_Icc.1 (mem_filter.1 hp).1).1
    by_cases hk : p ^ k ≤ N
    · rw [if_pos (mem_Icc.2 ⟨hp1, hk⟩), if_pos hk]
    · rw [if_neg (fun h => hk (mem_Icc.1 h).2), if_neg hk]
  calc psi N = ∑ n ∈ Icc 1 N, Λ n := rfl
    _ ≤ ∑ n ∈ Icc 1 N, ∑ p ∈ P, ∑ k ∈ Icc 1 (N + 1), F n p k := sum_le_sum hpt
    _ = ∑ p ∈ P, inner N p := hswap
    _ ≤ ∑ _p ∈ P, Real.log N := sum_le_sum fun p hp =>
        inner_le N p (mem_filter.1 hp).2.two_le hN
    _ = pi_count N * Real.log N := by rw [sum_const, nsmul_eq_mul, pi_count_eq_card]

/-- **`ψ(x) ≤ π(x) log x`** for real `x ≥ 2`, over the repository's `TDLean.PNT.psi` and
`TDLean.PNT.piCount` (the `ψ` form of `TDLean.PNT.theta_le_piCount_mul_log`). -/
theorem PNT_psi_le_piCount_mul_log (x : ℝ) (hx : 2 ≤ x) :
    TDLean.PNT.psi x ≤ TDLean.PNT.piCount x * Real.log x := by
  have hN : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hpi : TDLean.PNT.piCount x = pi_count ⌊x⌋₊ := by
    rw [pi_count_eq_piCount, TDLean.PNT.piCount, TDLean.PNT.piCount, Nat.floor_natCast]
  rw [ChebyshevBound.PNT_psi_floor, hpi]
  refine (psi_le_picount_lnN _ hN).trans (mul_le_mul_of_nonneg_left ?_ ?_)
  · exact Real.log_le_log (by exact_mod_cast (by omega : 0 < ⌊x⌋₊)) (Nat.floor_le (by linarith))
  · rw [pi_count_eq_card]; exact Nat.cast_nonneg _

end TDLean.Spectral.PrimePowerReindex
