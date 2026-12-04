import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TDLean.Millennium.LocalNakayama
import TDLean.Millennium.LemniscateIntegral

/-!
# The `Z₂`-span of monomials in a tower of integral generators (piece V3)

Piece **V3** of `docs/v_scoping.md` §3: over `Z₂ := ℤ_(2)[i]` (`LocalNakayama.G2`, evaluated in a
commutative ring `A` by `D : GaussInvData A`), the span of the monomials in a tower of integral
generators is a subring.

## Setting

Generators `g : ℕ → A` with degrees `d : ℕ → ℕ`. The monomials of level `l` are indexed by
`k < size d l = d 0 · d 1 ⋯ d (l−1)` via a mixed-radix encoding:

    mono 0 k = 1,     mono (l+1) k = mono l (k % size l) · g_l ^ (k / size l),

so `mono l` runs over the products `∏_{l'<l} g_{l'}^{e_{l'}}` with `e_{l'} < d_{l'}`.
`InB D g d l z` (`z ∈ B_l`) says `z = Σ_{k < size l} ev(c_k) · mono l k` for some `c : ℕ → G2`.

The **tower hypothesis** `Tower D g d m`: for each `l < m`,
`g_l^{d_l} = Σ_{e<d_l} a_e g_l^e` with every `a_e ∈ B_l` (a polynomial over `Z₂` in the earlier
generators). No positivity of `d_l` is assumed (`d_l = 0` forces `1 = 0`).

## Results (all for `l ≤ m` under `Tower D g d m`)

* `InB_zero`, `InB_add`, `InB_smul`, `InB_fsum`: `B_l` is a `Z₂`-submodule; `InB_mono`: it
  contains its monomials; `InB_one`: `1 ∈ B_l`; `InB_lift_le`: `B_l ⊆ B_{l'}` for `l ≤ l' ≤ m`;
  `InB_gen`: `g_l ∈ B_m` for `l < m`; `InB_ev`: `Z₂ ⊆ B_l`.
* Level structure (`InB_succ_elim`, `InB_succ_intro`): `B_{l+1} = Σ_{e<d_l} B_l · g_l^e`.
* `InB_mul_gen`: `g_l · B_{l+1} ⊆ B_{l+1}` (reduction by the monic relation, via
  `LemniscateIntegral.span_mul_gen`).
* **Main theorem** `InB_mul`: `B_l · B_l ⊆ B_l` (induction on `l`).
* **Packaged corollary** `exists_action_family`: for `z ∈ B_m` there are `n`, `b : ℕ → A`
  (the monomials), `a : ℕ → ℕ → G2` with `z · b_j = Σ_{k<n} ev(a_{jk}) b_k` for `j < n`, and
  `1 = Σ_k c_k b_k` — exactly the hypotheses of `LocalNakayama.local_nakayama_of_action`.
  `nakayama_of_tower` composes the two: if `z ∈ B_m` and `ev(τ) · z = 1` with `τ ∈ (1+i)Z₂`,
  then `(1 : A) = 0`.

The passage from "each row has coefficients" to one coefficient matrix is a *finite* choice
(`finite_choice`, induction with `if j = n` on `ℕ`), so no `Classical.choice`.

## Role

V3 feeds V4 (`LocalNakayama.local_nakayama_of_action`) through `exists_action_family` /
`nakayama_of_tower`; V5 will instantiate `g` with the generators of `docs/v_scoping.md` §1
(`x_w`, `1/x_w`, … with relations from V2 `LemniscateIntegral.int_x`, `int_xinv`) and `z` with
`N·S_p/(1+i)⁷`. **Not done here:** V1, V5, and checking that C5 delivers the tower shape.

Sums are `LocalNakayama.fsum` (mathlib's `Finset.sum` leaks `Classical.choice`).
Choice-free (`[propext, Quot.sound]` or less; guards at the end).
-/

namespace TDLean.Millennium.MonomialSpan

open TDLean.Millennium.LocalNakayama

/-! ## 1. Sums and finite choice -/

section sums

variable {A : Type*} [CommRing A]

theorem fsum_append (f : ℕ → A) (a : ℕ) :
    ∀ b, fsum f (a + b) = fsum f a + fsum (fun j => f (a + j)) b
  | 0 => by simp only [fsum, add_zero]
  | b + 1 => by rw [← Nat.add_assoc, fsum_succ, fsum_append f a b, fsum_succ]; ring

/-- Block decomposition: `Σ_{k < n·d} f k = Σ_{e<d} Σ_{j<n} f (e·n + j)`. -/
theorem fsum_block (f : ℕ → A) (n : ℕ) :
    ∀ d, fsum f (n * d) = fsum (fun e => fsum (fun j => f (e * n + j)) n) d
  | 0 => by simp only [fsum]
  | d + 1 => by
    rw [Nat.mul_succ, fsum_append, fsum_block f n d, fsum_succ, Nat.mul_comm n d]

theorem fsum_mul_right (c : A) (g : ℕ → A) (n : ℕ) :
    fsum (fun k => g k * c) n = fsum g n * c := by
  rw [fsum_congr n (h := fun k => c * g k) (fun k _ => mul_comm _ _), fsum_mul_left, mul_comm]

/-- A sum with a single possibly-nonzero term. -/
theorem fsum_single (h : ℕ → A) {j : ℕ} :
    ∀ n, j < n → (∀ k, k < n → k ≠ j → h k = 0) → fsum h n = h j
  | 0, hj, _ => absurd hj (Nat.not_lt_zero j)
  | n + 1, hj, H => by
    rw [fsum_succ]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | heq
    · rw [fsum_single h n hlt (fun k hk hkj => H k (Nat.lt_succ_of_lt hk) hkj),
        H n (Nat.lt_succ_self n) (Nat.ne_of_gt hlt), add_zero]
    · subst heq
      rw [fsum_congr j (h := fun _ => 0)
          (fun k hk => H k (Nat.lt_succ_of_lt hk) (Nat.ne_of_lt hk)), fsum_zero, zero_add]

end sums

/-- **Finite choice** (no `Classical.choice`): a coefficient vector for each row `j < n` gives one
coefficient matrix. -/
theorem finite_choice {P : ℕ → (ℕ → G2) → Prop} :
    ∀ n, (∀ j, j < n → ∃ c, P j c) → ∃ a : ℕ → ℕ → G2, ∀ j, j < n → P j (a j)
  | 0, _ => ⟨fun _ _ => G2.ofInt 0, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | n + 1, H => by
    obtain ⟨a, ha⟩ := finite_choice n (fun j hj => H j (Nat.lt_succ_of_lt hj))
    obtain ⟨c, hc⟩ := H n (Nat.lt_succ_self n)
    refine ⟨fun j => if j = n then c else a j, fun j hj => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | heq
    · change P j (if j = n then c else a j)
      rw [if_neg (Nat.ne_of_lt hlt)]
      exact ha j hlt
    · change P j (if j = n then c else a j)
      rw [if_pos heq, heq]
      exact hc

theorem div_block {n e j : ℕ} (hj : j < n) : (e * n + j) / n = e := by
  rw [Nat.add_comm, Nat.add_mul_div_right j e (Nat.lt_of_le_of_lt (Nat.zero_le j) hj),
    Nat.div_eq_of_lt hj, Nat.zero_add]

theorem mod_block {n e j : ℕ} (hj : j < n) : (e * n + j) % n = j := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

/-! ## 2. `Z₂`-spans of a finite family -/

section span

variable {A : Type*} [CommRing A] (D : GaussInvData A)

/-- `z` is a `Z₂`-combination of `b_0, …, b_{n−1}`. -/
def InSpan (n : ℕ) (b : ℕ → A) (z : A) : Prop :=
  ∃ c : ℕ → G2, z = fsum (fun k => D.ev (c k) * b k) n

variable {D}

theorem ev_zero : D.ev (G2.ofInt 0) = 0 := by rw [D.ev_ofInt, Int.cast_zero]

theorem InSpan_zero (n : ℕ) (b : ℕ → A) : InSpan D n b 0 :=
  ⟨fun _ => G2.ofInt 0, by
    rw [fsum_congr n (h := fun _ => 0) (fun k _ => by rw [ev_zero, zero_mul]), fsum_zero]⟩

theorem InSpan_add {n : ℕ} {b : ℕ → A} {x y : A} :
    InSpan D n b x → InSpan D n b y → InSpan D n b (x + y)
  | ⟨c, hc⟩, ⟨c', hc'⟩ => ⟨fun k => G2.add (c k) (c' k), by
    rw [hc, hc', ← fsum_add]
    exact fsum_congr n (fun k _ => by rw [D.ev_add]; ring)⟩

theorem InSpan_smul {n : ℕ} {b : ℕ → A} (s : G2) {x : A} :
    InSpan D n b x → InSpan D n b (D.ev s * x)
  | ⟨c, hc⟩ => ⟨fun k => G2.mul s (c k), by
    rw [hc, ← fsum_mul_left]
    exact fsum_congr n (fun k _ => by rw [D.ev_mul]; ring)⟩

theorem InSpan_fsum {n : ℕ} {b : ℕ → A} (y : ℕ → A) :
    ∀ d, (∀ e, e < d → InSpan D n b (y e)) → InSpan D n b (fsum y d)
  | 0, _ => InSpan_zero n b
  | d + 1, H => InSpan_add (InSpan_fsum y d (fun e he => H e (Nat.lt_succ_of_lt he)))
      (H d (Nat.lt_succ_self d))

theorem InSpan_basis {n : ℕ} (b : ℕ → A) {j : ℕ} (hj : j < n) : InSpan D n b (b j) :=
  ⟨fun k => if k = j then G2.one else G2.ofInt 0, by
    rw [fsum_single _ n hj (fun k _ hkj => by
      change D.ev (if k = j then G2.one else G2.ofInt 0) * b k = 0
      rw [if_neg hkj, ev_zero, zero_mul])]
    change b j = D.ev (if j = j then G2.one else G2.ofInt 0) * b j
    rw [if_pos rfl, D.ev_one, one_mul]⟩

theorem InSpan_of_one_eq_zero {n : ℕ} {b : ℕ → A} (h : (1 : A) = 0) (z : A) : InSpan D n b z := by
  have hz : ∀ w : A, w = 0 := fun w => by rw [← mul_one w, h, mul_zero]
  obtain ⟨c, hc⟩ := InSpan_zero (D := D) n b
  exact ⟨c, by rw [hz z, hc]⟩

end span

/-! ## 3. Monomials of a tower and their span `B_l` -/

section tower

variable {A : Type*} [CommRing A] (D : GaussInvData A) (g : ℕ → A) (d : ℕ → ℕ)

/-- Number of monomials of level `l`: `d 0 · d 1 ⋯ d (l−1)`. -/
def size : ℕ → ℕ
  | 0 => 1
  | l + 1 => size l * d l

/-- The monomials of level `l` in mixed radix: `mono (l+1) (e·size l + j) = mono l j · g_l^e`. -/
def mono : ℕ → ℕ → A
  | 0, _ => 1
  | l + 1, k => mono l (k % size d l) * g l ^ (k / size d l)

/-- `B_l`: the `Z₂`-span of the level-`l` monomials. -/
def InB (l : ℕ) (z : A) : Prop := InSpan D (size d l) (mono g d l) z

/-- The tower hypothesis: each `g_l` (`l < m`) satisfies a monic relation of degree `d_l` with
coefficients in `B_l`. -/
def Tower (m : ℕ) : Prop :=
  ∀ l, l < m → ∃ a : ℕ → A, (∀ e, e < d l → InB D g d l (a e)) ∧
    g l ^ d l = fsum (fun e => a e * g l ^ e) (d l)

variable {D g d}

theorem InB_zero (l : ℕ) : InB D g d l 0 := InSpan_zero _ _

theorem InB_add {l : ℕ} {x y : A} (hx : InB D g d l x) (hy : InB D g d l y) :
    InB D g d l (x + y) := InSpan_add hx hy

theorem InB_smul {l : ℕ} (s : G2) {x : A} (hx : InB D g d l x) : InB D g d l (D.ev s * x) :=
  InSpan_smul s hx

theorem InB_fsum {l : ℕ} (y : ℕ → A) (n : ℕ) (H : ∀ e, e < n → InB D g d l (y e)) :
    InB D g d l (fsum y n) := InSpan_fsum y n H

theorem InB_mono {l j : ℕ} (hj : j < size d l) : InB D g d l (mono g d l j) :=
  InSpan_basis _ hj

/-- `B_{l+1} ⊆ Σ_{e<d_l} B_l · g_l^e` (explicit coefficients). -/
theorem InB_succ_elim {l : ℕ} {z : A} (hz : InB D g d (l + 1) z) :
    ∃ y : ℕ → A, (∀ e, e < d l → InB D g d l (y e)) ∧
      z = fsum (fun e => y e * g l ^ e) (d l) := by
  obtain ⟨c, hc⟩ := hz
  refine ⟨fun e => fsum (fun j => D.ev (c (e * size d l + j)) * mono g d l j) (size d l),
    fun e _ => ⟨fun j => c (e * size d l + j), rfl⟩, ?_⟩
  rw [hc]
  change fsum (fun k => D.ev (c k) * mono g d (l + 1) k) (size d l * d l) = _
  rw [fsum_block]
  refine fsum_congr (d l) (fun e _ => ?_)
  rw [← fsum_mul_right]
  refine fsum_congr (size d l) (fun j hj => ?_)
  change D.ev (c (e * size d l + j)) * (mono g d l ((e * size d l + j) % size d l) *
    g l ^ ((e * size d l + j) / size d l)) = _
  rw [div_block hj, mod_block hj]
  ring

/-- A single term `y · g_l^e` (`y ∈ B_l`, `e < d_l`) lies in `B_{l+1}`. -/
theorem InB_succ_single {l e : ℕ} {y : A} (hy : InB D g d l y) (he : e < d l) :
    InB D g d (l + 1) (y * g l ^ e) := by
  obtain ⟨c, hc⟩ := hy
  refine ⟨fun k => if k / size d l = e then c (k % size d l) else G2.ofInt 0, ?_⟩
  change _ = fsum (fun k => D.ev (if k / size d l = e then c (k % size d l) else G2.ofInt 0) *
    mono g d (l + 1) k) (size d l * d l)
  rw [fsum_block]
  have inner : ∀ e', e' < d l →
      fsum (fun j => D.ev (if (e' * size d l + j) / size d l = e then
        c ((e' * size d l + j) % size d l) else G2.ofInt 0) *
        mono g d (l + 1) (e' * size d l + j)) (size d l) =
      fsum (fun j => D.ev (if e' = e then c j else G2.ofInt 0) * mono g d l j) (size d l) *
        g l ^ e' := by
    intro e' _
    rw [← fsum_mul_right]
    refine fsum_congr (size d l) (fun j hj => ?_)
    change D.ev (if (e' * size d l + j) / size d l = e then
        c ((e' * size d l + j) % size d l) else G2.ofInt 0) *
      (mono g d l ((e' * size d l + j) % size d l) * g l ^ ((e' * size d l + j) / size d l)) = _
    rw [div_block hj, mod_block hj]
    ring
  rw [fsum_congr (d l) inner, fsum_single _ (d l) he (fun e' _ hne => by
    rw [fsum_congr (size d l) (h := fun _ => 0) (fun j _ => by
      beta_reduce; rw [if_neg hne, ev_zero, zero_mul]), fsum_zero, zero_mul])]
  rw [hc]
  rw [fsum_congr (size d l) (g := fun j => D.ev (if e = e then c j else G2.ofInt 0) * mono g d l j)
    (h := fun j => D.ev (c j) * mono g d l j) (fun j _ => by beta_reduce; rw [if_pos rfl])]

/-- `Σ_{e<d_l} B_l · g_l^e ⊆ B_{l+1}`. -/
theorem InB_succ_intro {l : ℕ} (y : ℕ → A) (hy : ∀ e, e < d l → InB D g d l (y e)) :
    InB D g d (l + 1) (fsum (fun e => y e * g l ^ e) (d l)) :=
  InB_fsum _ _ (fun e he => InB_succ_single (hy e he) he)

theorem InB_of_one_eq_zero {l : ℕ} (h : (1 : A) = 0) (z : A) : InB D g d l z :=
  InSpan_of_one_eq_zero h z

/-- `B_l ⊆ B_{l+1}` (given the relation for `g_l`, used only when `d_l = 0`). -/
theorem InB_lift {l : ℕ} {a : ℕ → A} (hrel : g l ^ d l = fsum (fun e => a e * g l ^ e) (d l))
    {z : A} (hz : InB D g d l z) : InB D g d (l + 1) z := by
  cases h : d l with
  | zero =>
    rw [h, pow_zero] at hrel
    exact InB_of_one_eq_zero hrel z
  | succ n =>
    have := InB_succ_single (e := 0) hz (by rw [h]; exact Nat.succ_pos n)
    rwa [pow_zero, mul_one] at this

theorem InB_lift_le {m : ℕ} (hT : Tower D g d m) {l : ℕ} {z : A} (hz : InB D g d l z) :
    ∀ k, l + k ≤ m → InB D g d (l + k) z
  | 0, _ => hz
  | k + 1, hk => by
    obtain ⟨a, _, hrel⟩ := hT (l + k) (Nat.lt_of_succ_le hk)
    exact InB_lift hrel (InB_lift_le hT hz k (Nat.le_of_succ_le hk))

theorem InB_one_zero : InB D g d 0 (1 : A) :=
  InB_mono (j := 0) (Nat.lt_succ_self 0)

/-- `1 ∈ B_l`. -/
theorem InB_one {m : ℕ} (hT : Tower D g d m) {l : ℕ} (hl : l ≤ m) : InB D g d l (1 : A) := by
  have := InB_lift_le hT InB_one_zero l (by rw [Nat.zero_add]; exact hl)
  rwa [Nat.zero_add] at this

/-- `Z₂ ⊆ B_l`. -/
theorem InB_ev {m : ℕ} (hT : Tower D g d m) {l : ℕ} (hl : l ≤ m) (s : G2) :
    InB D g d l (D.ev s) := by
  have := InB_smul s (InB_one hT hl)
  rwa [mul_one] at this

/-! ## 4. Closure under multiplication -/

/-- `B_l · B_{l+1} ⊆ B_{l+1}`, given `B_l · B_l ⊆ B_l`. -/
theorem InB_succ_mul_low {l : ℕ}
    (IH : ∀ x z, InB D g d l x → InB D g d l z → InB D g d l (x * z))
    {x z : A} (hx : InB D g d l x) (hz : InB D g d (l + 1) z) :
    InB D g d (l + 1) (x * z) := by
  obtain ⟨y, hy, rfl⟩ := InB_succ_elim hz
  rw [← fsum_mul_left]
  rw [fsum_congr (d l) (h := fun e => (x * y e) * g l ^ e) (fun e _ => by ring)]
  exact InB_succ_intro _ (fun e he => IH _ _ hx (hy e he))

/-- **Multiplication by the new generator**: `g_l · B_{l+1} ⊆ B_{l+1}`, by reducing `g_l^{d_l}`
with its monic relation. -/
theorem InB_mul_gen {l : ℕ} {a : ℕ → A} (ha : ∀ e, e < d l → InB D g d l (a e))
    (hrel : g l ^ d l = fsum (fun e => a e * g l ^ e) (d l))
    (IH : ∀ x z, InB D g d l x → InB D g d l z → InB D g d l (x * z))
    {z : A} (hz : InB D g d (l + 1) z) : InB D g d (l + 1) (g l * z) := by
  obtain ⟨y, hy, rfl⟩ := InB_succ_elim hz
  rw [LemniscateIntegral.span_mul_gen a y hrel]
  refine InB_succ_intro _ (fun e he => InB_add ?_ (IH _ _ (hy _ ?_) (ha e he)))
  · cases e with
    | zero => exact InB_zero l
    | succ e => exact hy e (Nat.lt_of_succ_lt he)
  · exact Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le e) he) Nat.one_pos

/-- **Main theorem (V3).** Under the tower hypothesis, `B_l` is closed under multiplication for
every `l ≤ m`. -/
theorem InB_mul {m : ℕ} (hT : Tower D g d m) :
    ∀ l, l ≤ m → ∀ x z, InB D g d l x → InB D g d l z → InB D g d l (x * z)
  | 0, _, x, z, ⟨cx, hx⟩, ⟨cz, hz⟩ => ⟨fun _ => G2.mul (cx 0) (cz 0), by
    rw [hx, hz]
    change (0 + D.ev (cx 0) * 1) * (0 + D.ev (cz 0) * 1) = 0 + D.ev (G2.mul (cx 0) (cz 0)) * 1
    rw [D.ev_mul]; ring⟩
  | l + 1, hl, x, z, hx, hz => by
    have IH := InB_mul hT l (Nat.le_of_succ_le hl)
    obtain ⟨a, ha, hrel⟩ := hT l (Nat.lt_of_succ_le hl)
    have hpow : ∀ e w, InB D g d (l + 1) w → InB D g d (l + 1) (g l ^ e * w) := by
      intro e
      induction e with
      | zero => intro w hw; rwa [pow_zero, one_mul]
      | succ e ihe =>
        intro w hw
        rw [pow_succ, mul_comm (g l ^ e) (g l), mul_assoc]
        exact InB_mul_gen ha hrel IH (ihe w hw)
    obtain ⟨y, hy, rfl⟩ := InB_succ_elim hx
    rw [← fsum_mul_right]
    rw [fsum_congr (d l) (h := fun e => y e * (g l ^ e * z)) (fun e _ => by ring)]
    exact InB_fsum _ _ (fun e he => InB_succ_mul_low IH (hy e he) (hpow e z hz))

/-- Each generator lies in the top span: `g_l ∈ B_{l+1}` for `l < m`. -/
theorem InB_gen_succ {m : ℕ} (hT : Tower D g d m) {l : ℕ} (hl : l < m) :
    InB D g d (l + 1) (g l) := by
  obtain ⟨a, ha, hrel⟩ := hT l hl
  have := InB_mul_gen ha hrel (InB_mul hT l (Nat.le_of_lt hl)) (InB_one hT hl)
  rwa [mul_one] at this

/-- `g_l ∈ B_m` for `l < m`. -/
theorem InB_gen {m : ℕ} (hT : Tower D g d m) {l : ℕ} (hl : l < m) : InB D g d m (g l) := by
  have := InB_lift_le hT (InB_gen_succ hT hl) (m - (l + 1)) (by
    rw [Nat.add_sub_cancel' hl])
  rwa [Nat.add_sub_cancel' hl] at this

/-! ## 5. The shape consumed by local Nakayama (V4) -/

/-- **Packaged corollary.** For `z ∈ B_m`, the monomials `b = mono g d m` (`n = size d m` of them)
carry `1` in their span and `z` acts on them by a `Z₂`-matrix: the hypotheses of
`LocalNakayama.local_nakayama_of_action`. -/
theorem exists_action_family {m : ℕ} (hT : Tower D g d m) {z : A} (hz : InB D g d m z) :
    ∃ (n : ℕ) (b : ℕ → A) (a : ℕ → ℕ → G2),
      (∃ c : ℕ → A, (1 : A) = fsum (fun k => c k * b k) n) ∧
      ∀ j, j < n → z * b j = fsum (fun k => D.ev (a j k) * b k) n := by
  obtain ⟨a, ha⟩ := finite_choice (P := fun j c =>
      z * mono g d m j = fsum (fun k => D.ev (c k) * mono g d m k) (size d m)) (size d m)
    (fun j hj => InB_mul hT m (Nat.le_refl m) _ _ hz (InB_mono hj))
  obtain ⟨c, hc⟩ := InB_one hT (Nat.le_refl m)
  exact ⟨size d m, mono g d m, a, ⟨fun k => D.ev (c k), hc⟩, ha⟩

/-- **V3 + V4.** If `z ∈ B_m` and `ev(τ) · z = 1` with `τ ∈ (1+i)Z₂`, then `(1 : A) = 0`. -/
theorem nakayama_of_tower {m : ℕ} (hT : Tower D g d m) {z : A} (hz : InB D g d m z)
    {τ : G2} (hτ : τ.InT) (hzτ : D.ev τ * z = 1) : (1 : A) = 0 := by
  obtain ⟨n, b, a, hspan, hact⟩ := exists_action_family hT hz
  exact local_nakayama_of_action D b a hτ hzτ hspan hact

end tower

end TDLean.Millennium.MonomialSpan

/-- info: 'TDLean.Millennium.MonomialSpan.finite_choice' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.MonomialSpan.finite_choice
/-- info: 'TDLean.Millennium.MonomialSpan.InB_succ_elim' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.MonomialSpan.InB_succ_elim
/-- info: 'TDLean.Millennium.MonomialSpan.InB_succ_intro' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.MonomialSpan.InB_succ_intro
/-- info: 'TDLean.Millennium.MonomialSpan.InB_one' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.MonomialSpan.InB_one
/-- info: 'TDLean.Millennium.MonomialSpan.InB_mul_gen' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.MonomialSpan.InB_mul_gen
/-- info: 'TDLean.Millennium.MonomialSpan.InB_mul' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.MonomialSpan.InB_mul
/-- info: 'TDLean.Millennium.MonomialSpan.InB_gen' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.MonomialSpan.InB_gen
/-- info: 'TDLean.Millennium.MonomialSpan.InB_ev' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.MonomialSpan.InB_ev
/-- info: 'TDLean.Millennium.MonomialSpan.exists_action_family' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.MonomialSpan.exists_action_family
/-- info: 'TDLean.Millennium.MonomialSpan.nakayama_of_tower' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.MonomialSpan.nakayama_of_tower
