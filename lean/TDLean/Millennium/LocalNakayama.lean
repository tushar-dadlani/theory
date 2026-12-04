import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Local Nakayama by elimination over `ℤ_(2)[i]` (piece V4)

Piece **V4** of `docs/v_scoping.md` §3 (and the "single best next step" of §5): the local
Nakayama lemma over the scalars `Z₂ := ℤ_(2)[i] = {(a + b i)/d : a, b ∈ ℤ, d odd}`, proved by
**Gaussian elimination**, with no determinant/adjugate.

## Statement

Let `A` be a commutative ring with `i_A ∈ A`, `i_A² = −1`, and chosen inverses of all odd integers
(`GaussInvData A`). Scalars `Z₂` are represented by `G2` (triples `(re, im, den)`, `den` odd),
evaluated in `A` by `GaussInvData.ev : (re + im·i)/den`.

* **Unit lemma** (`ev_unit`, `one_sub_unit`): if the numerator `re + im·i` of `x` has
  `re + im` odd (odd norm), then `G2.unitInv x` (`= den·conj(num)/N(num)`) is an inverse of `x`
  in `A`. In particular `1 − t·a` is a unit for `t ∈ (1+i)Z₂` (`G2.InT t`: `re + im` even) and
  `a ∈ Z₂` — the only "local ring" fact used.
* **Main theorem** (`local_nakayama`): let `b : ℕ → A` (generators `b_0, …, b_{n−1}`) with `1` in
  their span, `t ∈ (1+i)Z₂`, and `b_j = t · Σ_{k<n} a_{jk} b_k` for all `j < n`, `a_{jk} ∈ Z₂`.
  Then `(1 : A) = 0`.
* **Corollary** (`local_nakayama_of_action`): if `r ∈ A` acts on the span by `Z₂`-matrices
  (`r·b_j = Σ_k a_{jk} b_k`), `1 ∈ span`, and `t·r = 1` with `t ∈ (1+i)Z₂`, then `(1 : A) = 0`.
  This is the shape used downstream (`r = N·S_p/(1+i)⁷`, `t = 1/r`).

The span hypothesis allows arbitrary coefficients in `A` (more general than `Z₂`-coefficients).
The elimination itself is proved abstractly (`elim_zero`, `nakayama_abstract`) for any subset
`S ⊆ A` closed under `+`, `·`, containing `t`, with `1 − t·a` invertible in `S` for `a ∈ S`.

**Proof** (induction on `n`): the last row gives `(1 − t a_nn) b_n = t Σ_{k<n} a_nk b_k`; multiply
by the `Z₂`-inverse `u` of `1 − t a_nn` to get `b_n = t Σ_{k<n} (u a_nk) b_k`; substituting into the
rows `j < n` gives the same shape with `a′_jk = a_jk + a_jn · t · u · a_nk ∈ Z₂`. At the end all
`b_j = 0`, so `1 = Σ c_k b_k = 0`.

**Role.** Replaces the determinant trick in the `16 ∣ S_p` argument (`docs/hecke_scoping.md` §3 V):
`Matrix.det`/`adjugate` are not available choice-free. **Not done here:** V1 (`CxQ` as a ring and
reflection of `0`), V2 (`Φ_k`, integrality), V3 (the finite monomial span), V5 (assembly).

Sums are hand-rolled (`fsum` over `[0, n)`): mathlib's `Finset.sum` leaks `Classical.choice`; the
scalar layer is concrete integer triples (no `ℚ`, no `Field`).

Choice-free (`[propext, Quot.sound]` or less; guards at the end).
-/

namespace TDLean.Millennium.LocalNakayama

section sums

variable {A : Type*} [CommRing A]

/-! ## 1. Hand-rolled sums over `[0, n)` -/

/-- `Σ_{k<n} g k`. -/
def fsum (g : ℕ → A) : ℕ → A
  | 0 => 0
  | n + 1 => fsum g n + g n

theorem fsum_succ (g : ℕ → A) (n : ℕ) : fsum g (n + 1) = fsum g n + g n := rfl

theorem fsum_congr {g h : ℕ → A} : ∀ n, (∀ k, k < n → g k = h k) → fsum g n = fsum h n
  | 0, _ => rfl
  | n + 1, H => by
    rw [fsum_succ, fsum_succ, fsum_congr n (fun k hk => H k (Nat.lt_succ_of_lt hk)),
      H n (Nat.lt_succ_self n)]

theorem fsum_add (g h : ℕ → A) : ∀ n, fsum (fun k => g k + h k) n = fsum g n + fsum h n
  | 0 => by simp only [fsum, add_zero]
  | n + 1 => by rw [fsum_succ, fsum_succ, fsum_succ, fsum_add g h n]; ring

theorem fsum_mul_left (c : A) (g : ℕ → A) : ∀ n, fsum (fun k => c * g k) n = c * fsum g n
  | 0 => by simp only [fsum, mul_zero]
  | n + 1 => by rw [fsum_succ, fsum_succ, fsum_mul_left c g n]; ring

theorem fsum_zero : ∀ n : ℕ, fsum (fun _ => (0 : A)) n = 0
  | 0 => rfl
  | n + 1 => by rw [fsum_succ, fsum_zero n, add_zero]

/-- A combination of vanishing generators vanishes. -/
theorem fsum_eq_zero {c b : ℕ → A} (n : ℕ) (hb : ∀ k, k < n → b k = 0) :
    fsum (fun k => c k * b k) n = 0 := by
  rw [fsum_congr n (h := fun _ => 0) (fun k hk => by rw [hb k hk, mul_zero]), fsum_zero]

/-! ## 2. The elimination, abstractly -/

/-- **Elimination.** `S ⊆ A` closed under `+`, `·`, with `t ∈ S` and `1 − t·a` invertible in `S`
for every `a ∈ S`. If `b_j = t · Σ_{k<n} a_{jk} b_k` for all `j < n` with `a_{jk} ∈ S`, then all
`b_j = 0`. -/
theorem elim_zero {S : A → Prop} (hadd : ∀ x y, S x → S y → S (x + y))
    (hmul : ∀ x y, S x → S y → S (x * y)) {t : A} (hSt : S t)
    (hunit : ∀ a, S a → ∃ u, S u ∧ u * (1 - t * a) = 1) :
    ∀ (n : ℕ) (a : ℕ → ℕ → A) (b : ℕ → A), (∀ j k, j < n → k < n → S (a j k)) →
      (∀ j, j < n → b j = t * fsum (fun k => a j k * b k) n) → ∀ j, j < n → b j = 0
  | 0, _, _, _, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | n + 1, a, b, hS, hrow, j, hj => by
    obtain ⟨u, hSu, hu⟩ := hunit (a n n) (hS n n (Nat.lt_succ_self n) (Nat.lt_succ_self n))
    -- solve the last row
    have hn := hrow n (Nat.lt_succ_self n)
    rw [fsum_succ] at hn
    have hbn : b n = t * fsum (fun k => (u * a n k) * b k) n := by
      rw [fsum_congr n (h := fun k => u * (a n k * b k)) (fun k _ => by beta_reduce; ring),
        fsum_mul_left]
      linear_combination (-(b n)) * hu + u * hn
    -- substitute into the other rows
    have hrest : ∀ j, j < n → b j = 0 := by
      refine elim_zero hadd hmul hSt hunit n (fun j k => a j k + a j n * t * u * a n k) b
        (fun j k hj hk => hadd _ _ (hS j k (Nat.lt_succ_of_lt hj) (Nat.lt_succ_of_lt hk))
          (hmul _ _ (hmul _ _ (hmul _ _ (hS j n (Nat.lt_succ_of_lt hj) (Nat.lt_succ_self n))
            hSt) hSu) (hS n k (Nat.lt_succ_self n) (Nat.lt_succ_of_lt hk)))) ?_
      intro j hj
      have hjrow := hrow j (Nat.lt_succ_of_lt hj)
      rw [fsum_succ] at hjrow
      rw [fsum_congr n (h := fun k => a j k * b k + a j n * t * (u * a n k * b k))
          (fun k _ => by beta_reduce; ring), fsum_add, fsum_mul_left]
      linear_combination hjrow + t * a j n * hbn
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | h
    · exact hrest j h
    · rw [h, hbn, fsum_eq_zero n hrest, mul_zero]

/-- **Abstract local Nakayama.** Under the hypotheses of `elim_zero`, if moreover `1` is an
`A`-combination of the `b_k`, then `(1 : A) = 0`. -/
theorem nakayama_abstract {S : A → Prop} (hadd : ∀ x y, S x → S y → S (x + y))
    (hmul : ∀ x y, S x → S y → S (x * y)) {t : A} (hSt : S t)
    (hunit : ∀ a, S a → ∃ u, S u ∧ u * (1 - t * a) = 1)
    {n : ℕ} (a : ℕ → ℕ → A) (b : ℕ → A) (hS : ∀ j k, j < n → k < n → S (a j k))
    (hspan : ∃ c : ℕ → A, (1 : A) = fsum (fun k => c k * b k) n)
    (hrow : ∀ j, j < n → b j = t * fsum (fun k => a j k * b k) n) : (1 : A) = 0 := by
  obtain ⟨c, hc⟩ := hspan
  rw [hc]
  exact fsum_eq_zero n (elim_zero hadd hmul hSt hunit n a b hS hrow)

end sums

/-! ## 3. The scalars `Z₂ = ℤ_(2)[i]` -/

/-- An element `(re + im·i)/den` of `ℤ_(2)[i]`, `den` odd. -/
structure G2 where
  re : ℤ
  im : ℤ
  den : ℤ
  odd : den % 2 = 1

namespace G2

theorem odd_mul {x y : ℤ} (hx : x % 2 = 1) (hy : y % 2 = 1) : (x * y) % 2 = 1 := by
  rw [Int.mul_emod, hx, hy]; decide

/-- Odd norm from odd trace: `re + im` odd ⇒ `re² + im²` odd. -/
theorem odd_norm {x y : ℤ} (h : (x + y) % 2 = 1) : (x * x + y * y) % 2 = 1 := by
  have e : x * x + y * y = (x + y) * (x + y) - 2 * (x * y) := by ring
  have hs := odd_mul h h
  rw [e]
  generalize (x + y) * (x + y) = s at hs
  generalize x * y = m
  omega

def ofInt (z : ℤ) : G2 := ⟨z, 0, 1, rfl⟩
def one : G2 := ofInt 1
def I : G2 := ⟨0, 1, 1, rfl⟩
def add (x y : G2) : G2 :=
  ⟨x.re * y.den + y.re * x.den, x.im * y.den + y.im * x.den, x.den * y.den, odd_mul x.odd y.odd⟩
def neg (x : G2) : G2 := ⟨-x.re, -x.im, x.den, x.odd⟩
def sub (x y : G2) : G2 := add x (neg y)
def mul (x y : G2) : G2 :=
  ⟨x.re * y.re - x.im * y.im, x.re * y.im + y.re * x.im, x.den * y.den, odd_mul x.odd y.odd⟩

/-- The ideal `(1+i)Z₂`: numerator `re + im·i ≡ 0 mod (1+i)`, i.e. `re + im` even. -/
def InT (x : G2) : Prop := (x.re + x.im) % 2 = 0

/-- Numerator of odd norm (equivalently `re + im` odd): these are the units of `Z₂`. -/
def OddNum (x : G2) : Prop := (x.re + x.im) % 2 = 1

/-- The inverse `den · conj(num) / N(num)` of an element with odd-norm numerator. -/
def unitInv (x : G2) (h : x.OddNum) : G2 :=
  ⟨x.den * x.re, -(x.den * x.im), x.re * x.re + x.im * x.im, odd_norm h⟩

/-- `(1+i)Z₂` is an ideal (closed under multiplication by `Z₂`). -/
theorem InT.mul_right {t : G2} (ht : t.InT) (a : G2) : (G2.mul t a).InT := by
  unfold InT G2.mul at *
  have e : t.re * a.re - t.im * a.im + (t.re * a.im + a.re * t.im)
      = (t.re + t.im) * (a.re + a.im) - 2 * (t.im * a.im) := by ring
  have hs : (t.re + t.im) * (a.re + a.im) % 2 = 0 := by
    rw [Int.mul_emod, ht, zero_mul, Int.zero_emod]
  simp only
  rw [e]
  generalize (t.re + t.im) * (a.re + a.im) = s at hs
  generalize t.im * a.im = m
  omega

/-- `1 − t` has odd-norm numerator for `t ∈ (1+i)Z₂`. -/
theorem InT.oddNum_one_sub {t : G2} (ht : t.InT) : (sub one t).OddNum := by
  unfold OddNum sub add neg one ofInt
  unfold InT at ht
  have hd := t.odd
  simp only
  have e : 1 * t.den + -t.re * 1 + (0 * t.den + -t.im * 1) = t.den - (t.re + t.im) := by ring
  rw [e]
  generalize t.re + t.im = s at ht
  omega

/-- **Unit lemma (representation level).** For `t ∈ (1+i)Z₂`, `a ∈ Z₂`, `1 − t·a` has odd-norm
numerator, hence is a unit of `Z₂` (`ev_unit`). -/
theorem oddNum_one_sub_mul {t : G2} (ht : t.InT) (a : G2) : (sub one (mul t a)).OddNum :=
  (ht.mul_right a).oddNum_one_sub

end G2

/-! ## 4. Evaluation in `A` -/

/-- A commutative ring with `i² = −1` and chosen inverses of the odd integers: the data of a
ring map `ℤ_(2)[i] → A`. -/
structure GaussInvData (A : Type*) [CommRing A] where
  i : A
  i_sq : i * i = -1
  inv : ℤ → A
  inv_spec : ∀ d : ℤ, d % 2 = 1 → (d : A) * inv d = 1

namespace GaussInvData

variable {A : Type*} [CommRing A] (D : GaussInvData A)

/-- `(re + im·i) / den` in `A`. -/
def ev (x : G2) : A := ((x.re : A) + (x.im : A) * D.i) * D.inv x.den

theorem den_mul_ev (x : G2) : (x.den : A) * D.ev x = x.re + x.im * D.i := by
  unfold ev
  linear_combination ((x.re : A) + (x.im : A) * D.i) * D.inv_spec x.den x.odd

theorem ev_eq {x : G2} {y : A} (h : (x.den : A) * y = x.re + x.im * D.i) : D.ev x = y := by
  unfold ev
  rw [← h]
  linear_combination y * D.inv_spec x.den x.odd

theorem ev_ofInt (z : ℤ) : D.ev (G2.ofInt z) = z :=
  D.ev_eq (by simp only [G2.ofInt, Int.cast_one, Int.cast_zero]; ring)

theorem ev_one : D.ev G2.one = 1 := by
  rw [G2.one, ev_ofInt, Int.cast_one]

theorem ev_I : D.ev G2.I = D.i :=
  D.ev_eq (by simp only [G2.I, Int.cast_one, Int.cast_zero]; ring)

theorem ev_add (x y : G2) : D.ev (G2.add x y) = D.ev x + D.ev y := by
  apply D.ev_eq
  simp only [G2.add, Int.cast_mul, Int.cast_add]
  linear_combination (y.den : A) * D.den_mul_ev x + (x.den : A) * D.den_mul_ev y

theorem ev_neg (x : G2) : D.ev (G2.neg x) = -D.ev x := by
  apply D.ev_eq
  simp only [G2.neg, Int.cast_neg]
  linear_combination -(D.den_mul_ev x)

theorem ev_sub (x y : G2) : D.ev (G2.sub x y) = D.ev x - D.ev y := by
  rw [G2.sub, ev_add, ev_neg, sub_eq_add_neg]

theorem ev_mul (x y : G2) : D.ev (G2.mul x y) = D.ev x * D.ev y := by
  apply D.ev_eq
  simp only [G2.mul, Int.cast_mul, Int.cast_add, Int.cast_sub]
  linear_combination ((y.den : A) * D.ev y) * D.den_mul_ev x
    + ((x.re : A) + x.im * D.i) * D.den_mul_ev y + (x.im : A) * y.im * D.i_sq

/-- **Unit lemma.** An element of `Z₂` with odd-norm numerator is invertible, with inverse
`G2.unitInv x = den·conj(num)/N(num)`. -/
theorem ev_unit (x : G2) (h : x.OddNum) : D.ev (G2.unitInv x h) * D.ev x = 1 := by
  have hA := D.den_mul_ev (G2.unitInv x h)
  have hB := D.den_mul_ev x
  have hd := D.inv_spec x.den x.odd
  have hN := D.inv_spec _ (G2.unitInv x h).odd
  set y := D.ev (G2.unitInv x h)
  set z := D.ev x
  simp only [G2.unitInv, Int.cast_add, Int.cast_mul, Int.cast_neg] at hA hN
  set d : A := (x.den : A)
  set r : A := (x.re : A)
  set m : A := (x.im : A)
  set id := D.inv x.den
  set iN := D.inv (x.re * x.re + x.im * x.im)
  linear_combination (-(y * z - 1)) * hd + (-(y * z - 1) * d * id) * hN
    + id * iN * (d * z) * hA + id * iN * d * (r - m * D.i) * hB - id * iN * d * m * m * D.i_sq

/-- `1 − t·a` is a unit for `t ∈ (1+i)Z₂`, `a ∈ Z₂`, with inverse in `Z₂`. -/
theorem one_sub_unit {t : G2} (ht : t.InT) (a : G2) :
    ∃ u : G2, D.ev u * (1 - D.ev t * D.ev a) = 1 :=
  ⟨G2.unitInv _ (G2.oddNum_one_sub_mul ht a), by
    have h := D.ev_unit _ (G2.oddNum_one_sub_mul ht a)
    rw [D.ev_sub, D.ev_mul, D.ev_one] at h
    exact h⟩

/-- The image of `Z₂` in `A`. -/
def InZ2 (x : A) : Prop := ∃ g : G2, D.ev g = x

end GaussInvData

/-! ## 5. Local Nakayama over `Z₂` -/

section main

variable {A : Type*} [CommRing A] (D : GaussInvData A)

/-- **Local Nakayama by elimination (V4).** If `1` lies in the span of `b_0, …, b_{n−1}`,
`t ∈ (1+i)Z₂`, and `b_j = t · Σ_{k<n} a_{jk} b_k` with `a_{jk} ∈ Z₂` for all `j < n`, then
`(1 : A) = 0`. -/
theorem local_nakayama {n : ℕ} (b : ℕ → A) (a : ℕ → ℕ → G2) {τ : G2} (hτ : τ.InT)
    (hspan : ∃ c : ℕ → A, (1 : A) = fsum (fun k => c k * b k) n)
    (hrow : ∀ j, j < n → b j = D.ev τ * fsum (fun k => D.ev (a j k) * b k) n) :
    (1 : A) = 0 :=
  nakayama_abstract (S := D.InZ2)
    (fun _ _ ⟨g, hg⟩ ⟨h, hh⟩ => ⟨G2.add g h, by rw [D.ev_add, hg, hh]⟩)
    (fun _ _ ⟨g, hg⟩ ⟨h, hh⟩ => ⟨G2.mul g h, by rw [D.ev_mul, hg, hh]⟩)
    ⟨τ, rfl⟩
    (fun _ ⟨g, hg⟩ => by
      obtain ⟨u, hu⟩ := D.one_sub_unit hτ g
      exact ⟨D.ev u, ⟨u, rfl⟩, hg ▸ hu⟩)
    (fun j k => D.ev (a j k)) b (fun j k _ _ => ⟨a j k, rfl⟩) hspan hrow

/-- **Corollary (the downstream shape).** If `r ∈ A` acts on the span of the `b_j` by
`Z₂`-matrices (`r·b_j = Σ_k a_{jk} b_k`), `1` lies in the span, and `t·r = 1` with
`t ∈ (1+i)Z₂` (i.e. `r = 1/t` is "2-adically large"), then `(1 : A) = 0`. -/
theorem local_nakayama_of_action {n : ℕ} (b : ℕ → A) (a : ℕ → ℕ → G2) {τ : G2} (hτ : τ.InT)
    {r : A} (hr : D.ev τ * r = 1)
    (hspan : ∃ c : ℕ → A, (1 : A) = fsum (fun k => c k * b k) n)
    (hact : ∀ j, j < n → r * b j = fsum (fun k => D.ev (a j k) * b k) n) :
    (1 : A) = 0 :=
  local_nakayama D b a hτ hspan (fun j hj => by
    rw [← hact j hj]; linear_combination (-(b j)) * hr)

end main

end TDLean.Millennium.LocalNakayama

/-- info: 'TDLean.Millennium.LocalNakayama.elim_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.LocalNakayama.elim_zero
/-- info: 'TDLean.Millennium.LocalNakayama.GaussInvData.ev_unit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.LocalNakayama.GaussInvData.ev_unit
/-- info: 'TDLean.Millennium.LocalNakayama.GaussInvData.one_sub_unit' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.LocalNakayama.GaussInvData.one_sub_unit
/-- info: 'TDLean.Millennium.LocalNakayama.local_nakayama' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.LocalNakayama.local_nakayama
/-- info: 'TDLean.Millennium.LocalNakayama.local_nakayama_of_action' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.LocalNakayama.local_nakayama_of_action
/-- info: 'TDLean.Millennium.LocalNakayama.nakayama_abstract' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.LocalNakayama.nakayama_abstract
/-- info: 'TDLean.Millennium.LocalNakayama.GaussInvData.ev_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.LocalNakayama.GaussInvData.ev_add
/-- info: 'TDLean.Millennium.LocalNakayama.GaussInvData.ev_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.LocalNakayama.GaussInvData.ev_mul
/-- info: 'TDLean.Millennium.LocalNakayama.G2.oddNum_one_sub_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.LocalNakayama.G2.oddNum_one_sub_mul
