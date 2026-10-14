/-
  TDLean.Spectral.LiouvilleSign

  ORACLE: spectral-theory/LiouvilleSign.v

  WHAT IS PROVED. For an arbitrary `g : ℕ → ℤ` that is completely multiplicative on `ℕ_{≥1}`,
  `±1`-valued on `ℕ_{≥1}`, with `g(1) = 1` and `g(2) = −1` (the Rocq section hypotheses):
  * `g` factors through the sign group `{I, N} ⊂ {I, N, F}` (INFMonoid): `tosym` is a
    homomorphism (`tosym_hom`) and `val ∘ tosym = g` (`val_tosym`); the units of `{I, N, F}`
    are `I`, `N` (`sign_units`);
  * the dyadic split `L(x) = L_odd(x) − L(⌊x/2⌋)` of the summatory function
    `L(x) = Σ_{n ≤ x} g(n)` (`L_split`), from `g(2m) = −g(m)` (`L_even`).
  Helpers: `Rls` linearity, filter and map (`Rls_add`, `Rls_opp`, `Rls_filter_ind`,
  `Rls_map`), parity of `2k`, `2k+1`, and the even numbers in `[1, x]` are `2·[1, ⌊x/2⌋]`
  (`even_filter_double`, `even_filter`). All 13 Rocq results are ported; `tosym`, `L`, `Lodd`
  and the Prop `liouville_pnt` are ported as definitions.

  NOT PROVED (in Rocq or here). `liouville_pnt g : Prop := L(x)/x → 0` is only DEFINED (the
  Rocq file says so: "STATED (not proved)"). No theorem relates it to the prime number theorem
  — neither Rocq nor this module proves `λ`'s mean tends to `0` (the repository's PNT,
  `TDLean.PNT`, is not connected to it here). Nothing in the file is about the Liouville
  function specifically: the hypotheses are satisfied by `λ`, but also e.g. by
  `(−1)^{v₂(n)}`.

  TRANSCRIPTION. Rocq's `Section` hypotheses `g1 gmult gsign g2` become explicit hypotheses
  (each theorem takes only those it uses); `Nat.even n` is `decide (Even n)`; `seq 1 x` is
  `List.range' 1 x`; `IZR` is the cast `ℤ → ℝ`; `Un_cv` is `CoqReals.Un_cv` (`= Tendsto`).

  MATHLIB IDENTIFICATIONS.
  * `liouville n = (−1)^{Ω(n)}` with mathlib's `ArithmeticFunction.cardFactors` (`Ω`) satisfies
    all four hypotheses (`liouville_one`, `liouville_mul`, `liouville_sign`, `liouville_two`),
    so every result applies to Liouville's `λ` (`liouville_L_split`, `val_tosym_liouville`);
    `liouvilleAF` is it as a completely multiplicative `ArithmeticFunction ℤ`.
  * `λ ∗ 1 = 1_{squares}`: `Σ_{d ∣ n} λ(d) = [n is a square]` for `n ≠ 0`
    (`sum_divisors_liouville`), via `IsMultiplicative.eq_iff_eq_on_prime_powers`; the square
    indicator is multiplicative (`isSquare_mul_iff_of_coprime`, from mathlib's
    `exists_eq_pow_of_mul_eq_pow`).
  * The sign group is `SignType`'s units (INFMonoid's `is_unit_iff_ne_F`); `Rls` is a list sum
    (`RealMobius`).

  FINDINGS. All 13 results true as stated. In `tosym_hom`, `val_tosym` the hypotheses `g1`,
  `g2` are not needed; `L_even`, `L_split` use only `gmult` and `g2`. The header's "PNT is
  exactly the mean of this sign going to 0" is a classical theorem (Landau) that is NOT proved
  here or in Rocq. Rocq closed; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.INFMonoid
import TDLean.Spectral.RealMobius
import TDLean.Spectral.MobiusOverD
import TDLean.Spectral.CoqReals
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.GCDMonoid.Nat

namespace TDLean.Spectral.LiouvilleSign

open TDLean.NumberTheory
open TDLean.Spectral.INFMonoid (Sym op is_unit I_unit N_unit F_not_unit val is_unit_iff_ne_F)
open Sym3 (I N F)
open TDLean.Spectral.RealMobius (Rls Rls_cons Rls_ext Rls_app)
open TDLean.Spectral.MobiusOverD (Rls_nil2)

/-! ## Generic `Rls` helpers -/

/-- ORACLE: spectral-theory/LiouvilleSign.v : Rls_add. -/
theorem Rls_add (l : List ℕ) (f h : ℕ → ℝ) :
    Rls l (fun n => f n + h n) = Rls l f + Rls l h := by
  simp [Rls, List.sum_map_add]

/-- ORACLE: spectral-theory/LiouvilleSign.v : Rls_opp. -/
theorem Rls_opp (l : List ℕ) (f : ℕ → ℝ) : Rls l (fun n => -f n) = -Rls l f := by
  induction l with
  | nil => simp [Rls]
  | cons a l ih => rw [Rls_cons, Rls_cons, ih]; ring

/-- ORACLE: spectral-theory/LiouvilleSign.v : Rls_filter_ind. -/
theorem Rls_filter_ind (p : ℕ → Bool) (h : ℕ → ℝ) (l : List ℕ) :
    Rls l (fun n => if p n then h n else 0) = Rls (l.filter p) h := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [Rls_cons, List.filter_cons, ih]
    cases p a <;> simp [Rls_cons]

/-- ORACLE: spectral-theory/LiouvilleSign.v : Rls_map. -/
theorem Rls_map (f : ℕ → ℕ) (h : ℕ → ℝ) (l : List ℕ) :
    Rls (l.map f) h = Rls l (fun n => h (f n)) := by
  simp [Rls, Function.comp_def]

/-! ## Parity and the even numbers in `[1, x]` -/

/-- ORACLE: spectral-theory/LiouvilleSign.v : even_2k. -/
theorem even_2k (k : ℕ) : decide (Even (2 * k)) = true := by simp

/-- ORACLE: spectral-theory/LiouvilleSign.v : odd_2k1. -/
theorem odd_2k1 (k : ℕ) : decide (Even (2 * k + 1)) = false := by
  simp

/-- ORACLE: spectral-theory/LiouvilleSign.v : even_filter_double.
The even numbers in `[1, 2k]` are `2·[1, k]`. -/
theorem even_filter_double (k : ℕ) :
    (List.range' 1 (2 * k)).filter (fun n => decide (Even n))
      = (List.range' 1 k).map (fun m => 2 * m) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by ring,
      ← List.range'_append_1 (s := 1) (m := 2 * k) (n := 2), List.filter_append, ih,
      ← List.range'_append_1 (s := 1) (m := k) (n := 1), List.map_append]
    congr 1
    have h1 : ¬ Even (1 + 2 * k) := by rw [Nat.not_even_iff_odd]; exact ⟨k, by ring⟩
    have h2 : Even (1 + 2 * k + 1) := ⟨k + 1, by ring⟩
    simp [List.range'_succ, h1, h2]
    ring

/-- ORACLE: spectral-theory/LiouvilleSign.v : even_filter.
The even numbers in `[1, x]` are `2·[1, ⌊x/2⌋]`. -/
theorem even_filter (x : ℕ) :
    (List.range' 1 x).filter (fun n => decide (Even n))
      = (List.range' 1 (x / 2)).map (fun m => 2 * m) := by
  rcases Nat.even_or_odd' x with ⟨k, rfl | rfl⟩
  · rw [even_filter_double, Nat.mul_div_cancel_left k (by norm_num)]
  · rw [← List.range'_append_1 (s := 1) (m := 2 * k) (n := 1), List.filter_append,
      even_filter_double, show (2 * k + 1) / 2 = k by omega]
    have h1 : ¬ Even (1 + 2 * k) := by rw [Nat.not_even_iff_odd]; exact ⟨k, by ring⟩
    simp [h1]

/-! ## The sign group -/

/-- ORACLE: spectral-theory/LiouvilleSign.v : sign_units.
The units of `{I, N, F}` are `I` and `N`. -/
theorem sign_units (a : Sym) : is_unit a ↔ a = I ∨ a = N := by
  rw [is_unit_iff_ne_F]; cases a <;> simp

/-! ## A sign character factors through the sign group -/

section Sign

variable (g : ℕ → ℤ)

/-- ORACLE (definition): spectral-theory/LiouvilleSign.v : tosym. -/
def tosym (n : ℕ) : Sym := if g n = 1 then I else N

/-- ORACLE: spectral-theory/LiouvilleSign.v : tosym_hom.
(Only `gmult` and `gsign` are used.) -/
theorem tosym_hom (gmult : ∀ m n, 1 ≤ m → 1 ≤ n → g (m * n) = g m * g n)
    (gsign : ∀ n, 1 ≤ n → g n = 1 ∨ g n = -1) (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    tosym g (m * n) = op (tosym g m) (tosym g n) := by
  unfold tosym
  rw [gmult m n hm hn]
  rcases gsign m hm with h1 | h1 <;> rcases gsign n hn with h2 | h2 <;> rw [h1, h2] <;> rfl

/-- ORACLE: spectral-theory/LiouvilleSign.v : val_tosym. (Only `gsign` is used.) -/
theorem val_tosym (gsign : ∀ n, 1 ≤ n → g n = 1 ∨ g n = -1) (n : ℕ) (hn : 1 ≤ n) :
    val (tosym g n) = g n := by
  unfold tosym
  rcases gsign n hn with h | h <;> rw [h] <;> rfl

/-! ## The dyadic filter `L(x) = L_odd(x) − L(x/2)` -/

/-- ORACLE (definition): spectral-theory/LiouvilleSign.v : L. `Σ_{1 ≤ n ≤ x} g(n)`. -/
noncomputable def L (x : ℕ) : ℝ := Rls (List.range' 1 x) (fun n => (g n : ℝ))

/-- ORACLE (definition): spectral-theory/LiouvilleSign.v : Lodd. The odd part of `L`. -/
noncomputable def Lodd (x : ℕ) : ℝ :=
  Rls (List.range' 1 x) (fun n => if !decide (Even n) then (g n : ℝ) else 0)

/-- ORACLE: spectral-theory/LiouvilleSign.v : L_even.
The even part of `L(x)` is `−L(⌊x/2⌋)`. -/
theorem L_even (gmult : ∀ m n, 1 ≤ m → 1 ≤ n → g (m * n) = g m * g n) (g2 : g 2 = -1)
    (x : ℕ) :
    Rls (List.range' 1 x) (fun n => if decide (Even n) then (g n : ℝ) else 0) = -L g (x / 2) := by
  rw [Rls_filter_ind, even_filter, Rls_map, L, ← Rls_opp]
  refine Rls_ext _ _ _ fun m hm => ?_
  rw [List.mem_range'_1] at hm
  rw [gmult 2 m (by norm_num) hm.1, g2]; push_cast; ring

/-- ORACLE: spectral-theory/LiouvilleSign.v : L_split. `L(x) = L_odd(x) − L(⌊x/2⌋)`. -/
theorem L_split (gmult : ∀ m n, 1 ≤ m → 1 ≤ n → g (m * n) = g m * g n) (g2 : g 2 = -1)
    (x : ℕ) : L g x = Lodd g x - L g (x / 2) := by
  have hsplit : L g x = Rls (List.range' 1 x)
      (fun n => (if !decide (Even n) then (g n : ℝ) else 0)
        + (if decide (Even n) then (g n : ℝ) else 0)) := by
    refine Rls_ext _ _ _ fun n _ => ?_
    cases decide (Even n) <;> simp
  rw [hsplit, Rls_add, L_even g gmult g2]
  rfl

/-- ORACLE (definition): spectral-theory/LiouvilleSign.v : liouville_pnt.
The Prop "the mean of `g` tends to `0`". Only defined (Rocq: "STATED (not proved)"). -/
def liouville_pnt : Prop := CoqReals.Un_cv (fun x => L g x / x) 0

theorem liouville_pnt_iff :
    liouville_pnt g ↔ Filter.Tendsto (fun x : ℕ => L g x / x) Filter.atTop (nhds 0) :=
  CoqReals.Un_cv_iff _ _

end Sign

/-! ## Liouville's `λ = (−1)^Ω` -/

open ArithmeticFunction
open scoped ArithmeticFunction.Omega

/-- Liouville's function `λ(n) = (−1)^{Ω(n)}` (`Ω` = mathlib `cardFactors`). -/
def liouville (n : ℕ) : ℤ := (-1) ^ Ω n

theorem liouville_one : liouville 1 = 1 := by simp [liouville]

theorem liouville_two : liouville 2 = -1 := by
  simp [liouville, cardFactors_apply_prime Nat.prime_two]

/-- `λ` is completely multiplicative on `ℕ_{≥1}`. -/
theorem liouville_mul (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    liouville (m * n) = liouville m * liouville n := by
  rw [liouville, cardFactors_mul (by omega) (by omega), pow_add]; rfl

theorem liouville_sign (n : ℕ) (_hn : 1 ≤ n) : liouville n = 1 ∨ liouville n = -1 := by
  rcases neg_one_pow_eq_or ℤ (Ω n) with h | h
  · exact Or.inl h
  · exact Or.inr h

/-- `λ` factors through the sign group. -/
theorem val_tosym_liouville (n : ℕ) (hn : 1 ≤ n) : val (tosym liouville n) = liouville n :=
  val_tosym liouville liouville_sign n hn

theorem tosym_liouville_hom (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    tosym liouville (m * n) = op (tosym liouville m) (tosym liouville n) :=
  tosym_hom liouville liouville_mul liouville_sign m n hm hn

/-- The dyadic split for Liouville's summatory function. -/
theorem liouville_L_split (x : ℕ) :
    L liouville x = Lodd liouville x - L liouville (x / 2) :=
  L_split liouville liouville_mul liouville_two x

/-- `λ` as a mathlib arithmetic function (value `0` at `0`). -/
def liouvilleAF : ArithmeticFunction ℤ :=
  ⟨fun n => if n = 0 then 0 else liouville n, if_pos rfl⟩

theorem liouvilleAF_apply {n : ℕ} (hn : n ≠ 0) : liouvilleAF n = liouville n := if_neg hn

theorem liouvilleAF_isMultiplicative : liouvilleAF.IsMultiplicative := by
  refine ⟨by simp [liouvilleAF_apply, liouville_one], fun {m n} _ => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [liouvilleAF]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [liouvilleAF]
  rw [liouvilleAF_apply (Nat.mul_pos hm hn).ne', liouvilleAF_apply hm.ne',
    liouvilleAF_apply hn.ne', liouville_mul m n hm hn]

/-! ### `λ ∗ 1` is the indicator of the squares -/

/-- For coprime `m, n`: `m n` is a square iff both are. -/
theorem isSquare_mul_iff_of_coprime {m n : ℕ} (h : Nat.Coprime m n) :
    IsSquare (m * n) ↔ IsSquare m ∧ IsSquare n := by
  constructor
  · rintro ⟨r, hr⟩
    have hu : IsUnit (gcd m n) := by
      rw [Nat.isUnit_iff]; exact h
    have hu' : IsUnit (gcd n m) := by
      rw [Nat.isUnit_iff]; exact h.symm
    obtain ⟨a, ha⟩ := exists_eq_pow_of_mul_eq_pow hu (k := 2) (by rw [hr, sq])
    obtain ⟨b, hb⟩ := exists_eq_pow_of_mul_eq_pow hu' (k := 2) (by rw [mul_comm, hr, sq])
    exact ⟨⟨a, by rw [ha, sq]⟩, ⟨b, by rw [hb, sq]⟩⟩
  · rintro ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
    exact ⟨a * b, by ring⟩

/-- `p^i` is a square iff `i` is even (`p` prime). -/
theorem isSquare_prime_pow_iff {p i : ℕ} (hp : p.Prime) : IsSquare (p ^ i) ↔ Even i := by
  constructor
  · rintro ⟨r, hr⟩
    have hr0 : r ≠ 0 := by
      rintro rfl
      exact absurd hr (by rw [mul_zero]; exact pow_ne_zero _ hp.ne_zero)
    have := congrArg (fun k => k.factorization p) hr
    simp only [hp.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_mul hr0 hr0, Finsupp.add_apply] at this
    exact ⟨_, this⟩
  · rintro ⟨j, rfl⟩
    exact ⟨p ^ j, pow_add p j j⟩

/-- The square indicator as an arithmetic function. -/
noncomputable def squareAF : ArithmeticFunction ℤ :=
  ⟨fun n => if n ≠ 0 ∧ IsSquare n then 1 else 0, by simp⟩

theorem squareAF_isMultiplicative : squareAF.IsMultiplicative := by
  refine ⟨by simp [squareAF], fun {m n} hmn => ?_⟩
  simp only [squareAF, ArithmeticFunction.coe_mk, mul_ne_zero_iff,
    isSquare_mul_iff_of_coprime hmn]
  split_ifs <;> tauto

theorem sum_range_neg_one_pow (i : ℕ) :
    ∑ j ∈ Finset.range (i + 1), ((-1 : ℤ) ^ j) = if Even i then 1 else 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd i with h | h
    · rw [if_pos h, if_neg (Nat.not_even_iff_odd.2 h.add_one), pow_succ, h.neg_one_pow]; ring
    · rw [if_neg (Nat.not_even_iff_odd.2 h), if_pos h.add_one, pow_succ, h.neg_one_pow]; ring

/-- **`λ ∗ 1 = 1_{squares}`**: `Σ_{d ∣ n} λ(d) = 1` if `n` is a square, `0` otherwise
(`n ≠ 0`). -/
theorem sum_divisors_liouville (n : ℕ) (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, liouville d = if IsSquare n then 1 else 0 := by
  have key : liouvilleAF * ((zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℤ)
      = squareAF := by
    refine (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _
      (liouvilleAF_isMultiplicative.mul isMultiplicative_zeta.natCast) _
      squareAF_isMultiplicative).2 fun p i hp => ?_
    rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
    have : ∀ j ∈ Finset.range (i + 1), liouvilleAF (p ^ j) = (-1) ^ j := fun j _ => by
      rw [liouvilleAF_apply (pow_ne_zero _ hp.ne_zero), liouville,
        cardFactors_apply_prime_pow hp]
    rw [Finset.sum_congr rfl this, sum_range_neg_one_pow]
    simp [squareAF, hp.ne_zero, isSquare_prime_pow_iff hp]
  have h := congrArg (fun F : ArithmeticFunction ℤ => F n) key
  simp only [coe_mul_zeta_apply] at h
  have hsq : squareAF n = if IsSquare n then 1 else 0 := by simp [squareAF, hn]
  rw [← hsq, ← h]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [liouvilleAF_apply (Nat.pos_of_mem_divisors hd).ne']

end TDLean.Spectral.LiouvilleSign
