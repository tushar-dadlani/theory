/-
  TDLean.Spectral.R2Count

  ORACLE: spectral-theory/R2Count.v

  WHAT IS PROVED. Rocq defines `r2 n` (`n : ℤ`) as the length of the list `reps n` of pairs
  `(a, b)` in the box `[−⌊√n⌋, ⌊√n⌋]²` with `a² + b² = n`, and proves exactly two facts about
  it (`two_squares_count`):
  1. `0 < r2 n ↔ sum2 n` (`r2_pos_iff`), hence for `n > 0`, `0 < r2 n ↔ q3even n` — every
     prime `q ≡ 3 (mod 4)` divides `n` to an even power (`r2_pos_char`, via wave 8's
     `TwoSquaresFull.two_squares_iff`);
  2. `4 ∣ r2 n` for `n > 0` (`r2_div4`): the rotation `(a, b) ↦ (−b, a)` is a fixed-point-free
     action of order 4 on the solutions (`rot4`, `rot_closed`, `rot_nofix`, `rot2_nofix`), and a
     duplicate-free list carrying such an action has length divisible by 4
     (`div4_of_free_order4`).
  Helpers: `NoDup_map_inj`, `NoDup_list_prod`, `zbox_spec`, `zbox_NoDup`, `reps_NoDup`,
  `reps_In`. All 15 Rocq results and the definitions are ported.

  JACOBI'S FORMULA. `r₂(n) = 4(d₁(n) − d₃(n))` is not proved in this file (nor in Rocq; the
  Rocq header says "not attempted"); it is proved downstream, for every `n ≥ 1`, in
  `JacobiRHS.jacobi_two_squares` (and `JacobiRHS.r2_eq_jacobiCount`). What this file proves is
  the factor 4 and the exact criterion for `r₂(n) > 0`, plus a kernel check of the formula for
  `1 ≤ n ≤ 100` (`jacobi_formula_check`).

  TRANSCRIPTION. Rocq `seq 0 m` is `List.range m`; `list_prod` is `×ˢ` (`List.product`, same
  order); `Z.sqrt` is `Int.sqrt` (both `0` on negatives), `Z.to_nat` is `Int.toNat`;
  `Nat.divide` is `∣`; `NoDup` is `List.Nodup`; the section variable `eqd` (decidable
  equality) is `classical` in the proof; `zzeq_dec` is the derived `DecidableEq (ℤ × ℤ)`.

  MATHLIB IDENTIFICATIONS.
  * `r2_eq_card`: `r2 n = Nat.card {(a, b) : ℤ × ℤ // a² + b² = n}` — the box is no
    restriction (`mem_reps_iff`), so `r2` is the genuine representation count for every `n`.
  * `r2_eq_card_gaussianInt`: `r2 n = Nat.card {z : GaussianInt // z.norm = n}` (`ℤ[i]` is
    `ℤ√−1`, `Zsqrtd.norm_def`), and the rotation is multiplication by `i`
    (`rot_eq_mul_I`); so `r2_div4` says the unit group `{±1, ±i}` acts freely on the elements of
    norm `n > 0`.
  * `r2_pos_iff` is wave 5's `SumTwoSquares.sum2_iff_gaussianInt_norm` / mathlib
    `Nat.eq_sq_add_sq_iff` through `r2_pos_char` and `TwoSquaresFull.q3even_iff_padicValInt`.
  * `NoDup_map_inj` is `List.Nodup.map_on`, `NoDup_list_prod` is `List.Nodup.product`;
    `div4_of_free_order4` is the list form of `div4_finset` (a `Finset` closed under `f`).

  FINDINGS. All true as stated; nothing vacuous. `r2 0 = 1` (only `(0, 0)`), so `0 < n` in
  `r2_div4` is necessary (`r2_zero`); `r2 n = 0` for `n < 0`. In `div4_of_free_order4` the
  hypothesis "`f ∘ f` has no fixed point" is not implied by the others (an involution would
  satisfy them otherwise). Rocq "AXIOM-FREE"; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.SumTwoSquares
import TDLean.Spectral.TwoSquaresFull
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.NumberTheory.Divisors

namespace TDLean.Spectral.R2Count

open TDLean.Spectral.SumTwoSquares (sum2)
open TDLean.Spectral.TwoSquaresFull (q3even two_squares_iff)

/-! ## §0 Two `NoDup` helpers -/

/-- ORACLE: spectral-theory/R2Count.v : NoDup_map_inj. -/
theorem NoDup_map_inj {X Y : Type*} (f : X → Y) (l : List X)
    (hinj : ∀ a b, a ∈ l → b ∈ l → f a = f b → a = b) (hnd : l.Nodup) : (l.map f).Nodup :=
  hnd.map_on fun a ha b hb h => hinj a b ha hb h

/-- ORACLE: spectral-theory/R2Count.v : NoDup_list_prod. -/
theorem NoDup_list_prod {X Y : Type*} (l1 : List X) (l2 : List Y) (h1 : l1.Nodup)
    (h2 : l2.Nodup) : (l1 ×ˢ l2).Nodup :=
  h1.product h2

/-! ## §1 A free action of order 4 forces divisibility by 4 -/

section Orbit4

variable {A : Type*} (f : A → A)

/-- The `Finset` form: a finite set closed under `f`, on which `f⁴ = id` and neither `f` nor
`f²` has a fixed point, has cardinality divisible by 4. -/
theorem div4_finset (s : Finset A) (hclo : ∀ x ∈ s, f x ∈ s)
    (hid : ∀ x ∈ s, f (f (f (f x))) = x) (hnf : ∀ x ∈ s, f x ≠ x)
    (hnff : ∀ x ∈ s, f (f x) ≠ x) : 4 ∣ s.card := by
  classical
  induction hc : s.card using Nat.strong_induction_on generalizing s with
  | _ c IH =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · rw [← hc]; simp
    have finj : ∀ u ∈ s, ∀ v ∈ s, f u = f v → u = v := fun u hu v hv h => by
      rw [← hid u hu, ← hid v hv, h]
    have h1 := hclo x hx
    have h2 := hclo _ h1
    have h3 := hclo _ h2
    have d01 : x ≠ f x := fun e => hnf x hx e.symm
    have d02 : x ≠ f (f x) := fun e => hnff x hx e.symm
    have d12 : f x ≠ f (f x) := fun e => d01 (finj _ hx _ h1 e)
    have d13 : f x ≠ f (f (f x)) := fun e => d02 (finj _ hx _ h2 e)
    have d23 : f (f x) ≠ f (f (f x)) := fun e => d12 (finj _ h1 _ h2 e)
    have d03 : x ≠ f (f (f x)) := fun e => by
      have := congrArg f e; rw [hid x hx] at this; exact d01 this.symm
    set O : Finset A := {x, f x, f (f x), f (f (f x))} with hO
    have hOs : O ⊆ s := by
      intro y hy; simp only [hO, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> assumption
    have hOc : O.card = 4 := by
      rw [hO, Finset.card_insert_of_notMem (by simp [d01, d02, d03]),
        Finset.card_insert_of_notMem (by simp [d12, d13]),
        Finset.card_insert_of_notMem (by simp [d23]), Finset.card_singleton]
    set t := s \ O
    have hle := Finset.card_le_card hOs
    have htc : t.card + 4 = c := by
      rw [Finset.card_sdiff_of_subset hOs, hOc, ← hc]; rw [hOc] at hle; omega
    have hts : ∀ y ∈ t, y ∈ s := fun y hy => (Finset.mem_sdiff.1 hy).1
    have htclo : ∀ y ∈ t, f y ∈ t := by
      intro y hy
      obtain ⟨hys, hyO⟩ := Finset.mem_sdiff.1 hy
      refine Finset.mem_sdiff.2 ⟨hclo y hys, fun hfy => hyO ?_⟩
      simp only [hO, Finset.mem_insert, Finset.mem_singleton] at hfy ⊢
      rcases hfy with e | e | e | e
      · right; right; right
        exact finj _ hys _ h3 (by rw [e, hid x hx])
      · left; exact finj _ hys _ hx e
      · right; left; exact finj _ hys _ h1 e
      · right; right; left; exact finj _ hys _ h2 e
    have := IH t.card (by omega) t htclo (fun y hy => hid y (hts y hy))
      (fun y hy => hnf y (hts y hy)) (fun y hy => hnff y (hts y hy)) rfl
    rw [← htc]; exact Nat.dvd_add this (dvd_refl 4)

/-- ORACLE: spectral-theory/R2Count.v : div4_of_free_order4.
A duplicate-free list closed under `f`, with `f⁴ = id` and `f`, `f²` fixed-point-free on it,
has length divisible by 4. -/
theorem div4_of_free_order4 (L : List A) (hnd : L.Nodup) (hclo : ∀ x ∈ L, f x ∈ L)
    (hid : ∀ x ∈ L, f (f (f (f x))) = x) (hnf : ∀ x ∈ L, f x ≠ x)
    (hnff : ∀ x ∈ L, f (f x) ≠ x) : 4 ∣ L.length := by
  classical
  rw [← List.toFinset_card_of_nodup hnd]
  exact div4_finset f L.toFinset (fun x hx => List.mem_toFinset.2 (hclo x (List.mem_toFinset.1 hx)))
    (fun x hx => hid x (List.mem_toFinset.1 hx)) (fun x hx => hnf x (List.mem_toFinset.1 hx))
    (fun x hx => hnff x (List.mem_toFinset.1 hx))

end Orbit4

/-! ## §2 The counting function -/

/-- ORACLE: spectral-theory/R2Count.v : rot. The Gaussian-unit rotation `(a, b) ↦ (−b, a)`. -/
def rot (ab : ℤ × ℤ) : ℤ × ℤ := (-ab.2, ab.1)

/-- ORACLE: spectral-theory/R2Count.v : zbox. The symmetric box `[−s, s]` as a list. -/
def zbox (s : ℕ) : List ℤ := (List.range (2 * s + 1)).map fun k : ℕ => (k : ℤ) - s

/-- ORACLE: spectral-theory/R2Count.v : boxpairs. -/
def boxpairs (s : ℕ) : List (ℤ × ℤ) := zbox s ×ˢ zbox s

/-- ORACLE: spectral-theory/R2Count.v : reps. -/
def reps (n : ℤ) : List (ℤ × ℤ) :=
  (boxpairs (Int.sqrt n).toNat).filter fun ab => decide (ab.1 * ab.1 + ab.2 * ab.2 = n)

/-- ORACLE: spectral-theory/R2Count.v : r2. The number of `(a, b) ∈ ℤ²` with `a² + b² = n`. -/
def r2 (n : ℤ) : ℕ := (reps n).length

/-- ORACLE: spectral-theory/R2Count.v : zbox_spec. -/
theorem zbox_spec (s : ℕ) (z : ℤ) : z ∈ zbox s ↔ -(s : ℤ) ≤ z ∧ z ≤ s := by
  simp only [zbox, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩; omega
  · intro h; exact ⟨(z + s).toNat, by omega, by omega⟩

/-- ORACLE: spectral-theory/R2Count.v : zbox_NoDup. -/
theorem zbox_NoDup (s : ℕ) : (zbox s).Nodup :=
  NoDup_map_inj _ _ (fun a b _ _ h => by simpa using h) List.nodup_range

/-- ORACLE: spectral-theory/R2Count.v : reps_NoDup. -/
theorem reps_NoDup (n : ℤ) : (reps n).Nodup :=
  (NoDup_list_prod _ _ (zbox_NoDup _) (zbox_NoDup _)).filter _

/-- ORACLE: spectral-theory/R2Count.v : reps_In. -/
theorem reps_In (n : ℤ) (ab : ℤ × ℤ) :
    ab ∈ reps n ↔ ab ∈ boxpairs (Int.sqrt n).toNat ∧ ab.1 * ab.1 + ab.2 * ab.2 = n := by
  simp [reps]

/-- A square below `n` lies in the box `[−⌊√n⌋, ⌊√n⌋]`. -/
theorem mem_zbox_of_sq_le (a n : ℤ) (h : a * a ≤ n) : a ∈ zbox (Int.sqrt n).toNat := by
  have hn : 0 ≤ n := le_trans (mul_self_nonneg a) h
  have h1 : a.natAbs * a.natAbs ≤ n.toNat := by
    have : ((a.natAbs * a.natAbs : ℕ) : ℤ) ≤ (n.toNat : ℤ) := by
      rw [Nat.cast_mul, Int.natAbs_mul_self', Int.toNat_of_nonneg hn]; exact h
    exact_mod_cast this
  have h2 := Nat.le_sqrt.2 h1
  have e : (Int.sqrt n).toNat = Nat.sqrt n.toNat := by simp [Int.sqrt]
  rw [zbox_spec, e]
  omega

/-- The box is no restriction: `(a, b) ∈ reps n ↔ a² + b² = n`. -/
theorem mem_reps_iff (n : ℤ) (ab : ℤ × ℤ) : ab ∈ reps n ↔ ab.1 * ab.1 + ab.2 * ab.2 = n := by
  rw [reps_In]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  rw [boxpairs, List.mem_product]
  exact ⟨mem_zbox_of_sq_le _ _ (by nlinarith [mul_self_nonneg ab.2]),
    mem_zbox_of_sq_le _ _ (by nlinarith [mul_self_nonneg ab.1])⟩

/-! ## §3 Positivity of the count -/

/-- ORACLE: spectral-theory/R2Count.v : r2_pos_iff. -/
theorem r2_pos_iff (n : ℤ) : 0 < r2 n ↔ sum2 n := by
  unfold r2
  constructor
  · intro h
    obtain ⟨ab, hab⟩ := List.exists_mem_of_length_pos h
    exact ⟨ab.1, ab.2, ((mem_reps_iff n ab).1 hab).symm⟩
  · rintro ⟨a, b, hab⟩
    exact List.length_pos_of_mem ((mem_reps_iff n (a, b)).2 hab.symm)

/-- ORACLE: spectral-theory/R2Count.v : r2_pos_char.
For `n > 0`: `r₂(n) > 0` iff every prime `≡ 3 (mod 4)` divides `n` to an even power. -/
theorem r2_pos_char (n : ℤ) (hn : 0 < n) : 0 < r2 n ↔ q3even n :=
  (r2_pos_iff n).trans (two_squares_iff n hn)

/-! ## §4 The rotation action -/

/-- ORACLE: spectral-theory/R2Count.v : rot4. -/
theorem rot4 (ab : ℤ × ℤ) : rot (rot (rot (rot ab))) = ab := by
  obtain ⟨a, b⟩ := ab; simp [rot]

/-- ORACLE: spectral-theory/R2Count.v : rot_closed. -/
theorem rot_closed (n : ℤ) (ab : ℤ × ℤ) (h : ab ∈ reps n) : rot ab ∈ reps n := by
  rw [mem_reps_iff] at h ⊢; simp only [rot]; rw [← h]; ring

/-- ORACLE: spectral-theory/R2Count.v : rot_nofix. -/
theorem rot_nofix (n : ℤ) (ab : ℤ × ℤ) (hn : 0 < n) (h : ab ∈ reps n) : rot ab ≠ ab := by
  obtain ⟨a, b⟩ := ab
  rw [mem_reps_iff] at h
  intro e; simp only [rot, Prod.mk.injEq] at e h
  obtain ⟨e1, e2⟩ := e
  have ha : a = 0 := by omega
  have hb : b = 0 := by omega
  subst ha hb; omega

/-- ORACLE: spectral-theory/R2Count.v : rot2_nofix. -/
theorem rot2_nofix (n : ℤ) (ab : ℤ × ℤ) (hn : 0 < n) (h : ab ∈ reps n) :
    rot (rot ab) ≠ ab := by
  obtain ⟨a, b⟩ := ab
  rw [mem_reps_iff] at h
  intro e; simp only [rot, Prod.mk.injEq] at e h
  obtain ⟨e1, e2⟩ := e
  have ha : a = 0 := by omega
  have hb : b = 0 := by omega
  subst ha hb; omega

/-- ORACLE: spectral-theory/R2Count.v : r2_div4. `4 ∣ r₂(n)` for `n > 0`. -/
theorem r2_div4 (n : ℤ) (hn : 0 < n) : 4 ∣ r2 n :=
  div4_of_free_order4 rot (reps n) (reps_NoDup n) (fun z hz => rot_closed n z hz)
    (fun z _ => rot4 z) (fun z hz => rot_nofix n z hn hz) (fun z hz => rot2_nofix n z hn hz)

/-! ## §5 Master -/

/-- ORACLE: spectral-theory/R2Count.v : two_squares_count. -/
theorem two_squares_count :
    (∀ n, 0 < r2 n ↔ sum2 n) ∧ (∀ n, 0 < n → (0 < r2 n ↔ q3even n)) ∧
      (∀ n, 0 < n → 4 ∣ r2 n) :=
  ⟨r2_pos_iff, r2_pos_char, r2_div4⟩

/-! ## mathlib: `r2` is the representation count, on `ℤ²` and on `ℤ[i]` -/

/-- **`r2 n` counts all `(a, b) ∈ ℤ²` with `a² + b² = n`.** -/
theorem r2_eq_card (n : ℤ) :
    r2 n = Nat.card {ab : ℤ × ℤ // ab.1 * ab.1 + ab.2 * ab.2 = n} := by
  rw [r2, ← List.toFinset_card_of_nodup (reps_NoDup n), ← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun ab => by
    rw [List.mem_toFinset, mem_reps_iff])

/-- `ℤ[i] ≃ ℤ²`, `z ↦ (re z, im z)`. -/
def gaussEquiv : GaussianInt ≃ ℤ × ℤ where
  toFun z := (z.re, z.im)
  invFun ab := ⟨ab.1, ab.2⟩
  left_inv z := by cases z; rfl
  right_inv ab := rfl

/-- **`r2 n` is the number of Gaussian integers of norm `n`.** -/
theorem r2_eq_card_gaussianInt (n : ℤ) : r2 n = Nat.card {z : GaussianInt // z.norm = n} := by
  rw [r2_eq_card]
  refine (Nat.card_congr (gaussEquiv.subtypeEquiv fun z => ?_)).symm
  simp only [gaussEquiv, Equiv.coe_fn_mk, Zsqrtd.norm_def]
  constructor <;> intro h <;> rw [← h] <;> ring

/-- The rotation is multiplication by `i` in `ℤ[i]`. -/
theorem rot_eq_mul_I (z : GaussianInt) :
    gaussEquiv (z * ⟨0, 1⟩) = rot (gaussEquiv z) := by
  simp [gaussEquiv, rot]

/-- `r2 0 = 1`: only `(0, 0)`. So `0 < n` in `r2_div4` is necessary. -/
theorem r2_zero : r2 0 = 1 := by decide +kernel

/-- No representations of negative numbers. -/
theorem r2_neg (n : ℤ) (hn : n < 0) : r2 n = 0 := by
  rw [r2, List.length_eq_zero_iff]
  refine List.eq_nil_iff_forall_not_mem.2 fun ab hab => ?_
  rw [mem_reps_iff] at hab
  nlinarith [mul_self_nonneg ab.1, mul_self_nonneg ab.2]

/-- Jacobi's `4(d₁(n) − d₃(n))`. -/
def jacobiCount (n : ℕ) : ℤ :=
  4 * (((n.divisors.filter (· % 4 = 1)).card : ℤ) - ((n.divisors.filter (· % 4 = 3)).card : ℤ))

/-- A finite check (not a proof) of Jacobi's formula `r₂(n) = 4(d₁(n) − d₃(n))` for
`1 ≤ n ≤ 100`. The general formula is `JacobiRHS.jacobi_two_squares` (not in Rocq). -/
theorem jacobi_formula_check :
    ∀ n ∈ Finset.Icc (1 : ℕ) 100, (r2 (n : ℤ) : ℤ) = jacobiCount n := by
  decide +kernel

end TDLean.Spectral.R2Count
