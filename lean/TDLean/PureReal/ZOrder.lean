/-
  TDLean.PureReal.ZOrder -- **the order of `Z` with no axioms**: the toolkit that replaces `omega`
  and `Int.mul_le_mul_…` in the port of the rationals (R3).

  * **linear reasoning by sums** (`le_of_sum`, `lt_of_sum`): `X ≤ Y` from a known `A ≤ B` and the
    identity `Y + A ≈ X + B`, which `pring` checks; several hypotheses are first added up;
  * `≤`/`<` against `b − a`; strict and non-strict monotonicity of `+`; positivity of products;
  * multiplication by a nonnegative (`mul_le_mul_nonneg_right`) or positive factor, and
    **cancelling** a positive factor (`le_of_mul_le_mul_right`, `eqv_of_mul_eqv_mul_right`);
  * decidable comparisons as data: `lt_of_not_le`, `le_of_not_lt`, `not_lt_of_le`;
  * `absZ a = |a|` in `Z`: `|a| ≈ a` or `|a| ≈ −a` (decided), `a ≤ |a|`, `−a ≤ |a|`, `abs_le`,
    **the triangle inequality**, `|ab| ≈ |a||b|`, `|−a| = |a|`, `|a|` respects equality.

  Guards: `TDLean/Audit/PureRealWave3.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.PRing

namespace TDLean.PureReal

namespace Z

/-! ### Cancellation and sums -/

theorem nat_le_cancel : ∀ {a b : Nat} (k : Nat), a + k ≤ b + k → a ≤ b
  | _, _, 0, h => h
  | _, _, k + 1, h => nat_le_cancel k (Nat.le_of_succ_le_succ h)

theorem nat_lt_cancel {a b : Nat} (k : Nat) (h : a + k < b + k) : a < b :=
  nat_le_cancel k (by rw [Nat.succ_add]; exact h)

theorem le_cancel_add {x y c : Z} (h : Le (x + c) (y + c)) : Le x y := by
  have h' : x.p + c.p + (y.n + c.n) ≤ y.p + c.p + (x.n + c.n) := h
  rw [show x.p + c.p + (y.n + c.n) = x.p + y.n + (c.p + c.n) by nring,
    show y.p + c.p + (x.n + c.n) = y.p + x.n + (c.p + c.n) by nring] at h'
  exact nat_le_cancel _ h'

theorem lt_cancel_add {x y c : Z} (h : Lt (x + c) (y + c)) : Lt x y := by
  have h' : x.p + c.p + (y.n + c.n) < y.p + c.p + (x.n + c.n) := h
  rw [show x.p + c.p + (y.n + c.n) = x.p + y.n + (c.p + c.n) by nring,
    show y.p + c.p + (x.n + c.n) = y.p + x.n + (c.p + c.n) by nring] at h'
  exact nat_lt_cancel _ h'

theorem lt_respects {a a' b b' : Z} (ha : Eqv a a') (hb : Eqv b b') (h : Lt a b) : Lt a' b' := by
  have h' : a.p + b.n < b.p + a.n := h
  have ha' : a.p + a'.n = a'.p + a.n := ha
  have hb' : b.p + b'.n = b'.p + b.n := hb
  have s : a'.p + b'.n + (a.n + b.p) < b'.p + a'.n + (a.n + b.p) :=
    calc a'.p + b'.n + (a.n + b.p) = (a'.p + a.n) + (b.p + b'.n) := by nring
      _ = (a.p + a'.n) + (b'.p + b.n) := by rw [ha', hb']
      _ = (a.p + b.n) + (a'.n + b'.p) := by nring
      _ < (b.p + a.n) + (a'.n + b'.p) := Nat.add_lt_add_right h' _
      _ = b'.p + a'.n + (a.n + b.p) := by nring
  exact nat_lt_cancel _ s

/-- **Linear reasoning by sums**: `X ≤ Y` from `A ≤ B` and `Y + A ≈ X + B`. -/
theorem le_of_sum {X Y A B : Z} (h : Le A B) (e : Eqv (Y + A) (X + B)) : Le X Y :=
  le_cancel_add (c := A) (le_trans (add_le_add (le_refl X) h) (le_of_eqv (eqv_symm e)))

theorem add_lt_add_of_lt_of_le {a b c d : Z} (h1 : Lt a b) (h2 : Le c d) : Lt (a + c) (b + d) := by
  show a.p + c.p + (b.n + d.n) < b.p + d.p + (a.n + c.n)
  have h1' : a.p + b.n < b.p + a.n := h1
  have h2' : c.p + d.n ≤ d.p + c.n := h2
  calc a.p + c.p + (b.n + d.n) = (a.p + b.n) + (c.p + d.n) := by nring
    _ < (b.p + a.n) + (d.p + c.n) := Nat.lt_of_lt_of_le (Nat.add_lt_add_right h1' _) (Nat.add_le_add_left h2' _)
    _ = b.p + d.p + (a.n + c.n) := by nring

/-- `X < Y` from `A < B` and `Y + A ≈ X + B`. -/
theorem lt_of_sum {X Y A B : Z} (h : Lt A B) (e : Eqv (Y + A) (X + B)) : Lt X Y :=
  lt_cancel_add (c := A) (lt_respects (eqv_refl _) (eqv_symm e)
    (show Lt (X + A) (X + B) from by
      have := add_lt_add_of_lt_of_le h (le_refl X)
      exact lt_respects (by pring) (by pring) this))

/-! ### Against differences -/

theorem nonneg_sub {a b : Z} (h : Le a b) : Le 0 (b - a) := by
  show 0 + (b.n + a.p) ≤ b.p + a.n + 0
  have h' : a.p + b.n ≤ b.p + a.n := h
  rw [Nat.zero_add, Nat.add_zero, Nat.add_comm]
  exact h'

theorem le_of_nonneg_sub {a b : Z} (h : Le 0 (b - a)) : Le a b := by
  have h' : 0 + (b.n + a.p) ≤ b.p + a.n + 0 := h
  rw [Nat.zero_add, Nat.add_zero, Nat.add_comm] at h'
  exact h'

theorem pos_sub {a b : Z} (h : Lt a b) : Lt 0 (b - a) := by
  show 0 + (b.n + a.p) < b.p + a.n + 0
  have h' : a.p + b.n < b.p + a.n := h
  rw [Nat.zero_add, Nat.add_zero, Nat.add_comm]
  exact h'

theorem lt_of_pos_sub {a b : Z} (h : Lt 0 (b - a)) : Lt a b := by
  have h' : 0 + (b.n + a.p) < b.p + a.n + 0 := h
  rw [Nat.zero_add, Nat.add_zero, Nat.add_comm] at h'
  exact h'

/-! ### Comparisons, decided -/

theorem lt_of_not_le {a b : Z} (h : ¬ Le a b) : Lt b a := by
  cases Nat.lt_or_ge (b.p + a.n) (a.p + b.n) with
  | inl hl => exact hl
  | inr hg => exact absurd hg h

theorem le_of_not_lt {a b : Z} (h : ¬ Lt a b) : Le b a := by
  cases Nat.lt_or_ge (a.p + b.n) (b.p + a.n) with
  | inl hl => exact absurd hl h
  | inr hg => exact hg

theorem not_lt_of_le {a b : Z} (h : Le a b) : ¬ Lt b a := fun h' =>
  Nat.lt_irrefl _ (Nat.lt_of_le_of_lt h h')

theorem lt_of_lt_of_le {a b c : Z} (h1 : Lt a b) (h2 : Le b c) : Lt a c := by
  have h1' := pos_sub h1
  have h2' := nonneg_sub h2
  exact lt_of_sum (A := 0 + 0) (B := (b - a) + (c - b))
    (add_lt_add_of_lt_of_le h1' h2') (by pring)

theorem lt_of_le_of_lt {a b c : Z} (h1 : Le a b) (h2 : Lt b c) : Lt a c := by
  have h1' := nonneg_sub h1
  have h2' := pos_sub h2
  exact lt_of_sum (A := 0 + 0) (B := (c - b) + (b - a))
    (add_lt_add_of_lt_of_le h2' h1') (by pring)

theorem le_of_lt' {a b : Z} (h : Lt a b) : Le a b := Nat.le_of_lt h

/-! ### Products -/

/-- Positives are closed under `×`. -/
theorem mul_pos {a b : Z} (ha : Lt 0 a) (hb : Lt 0 b) : Lt 0 (a * b) := by
  have ha' : a.n < a.p := by have h : 0 + a.n < a.p + 0 := ha; rw [Nat.zero_add, Nat.add_zero] at h; exact h
  have hb' : b.n < b.p := by have h : 0 + b.n < b.p + 0 := hb; rw [Nat.zero_add, Nat.add_zero] at h; exact h
  have wa : a.p = a.n + (a.p - a.n) := (TDLean.Factor.Pure.add_sub_of_le' (Nat.le_of_lt ha')).symm
  have wb : b.p = b.n + (b.p - b.n) := (TDLean.Factor.Pure.add_sub_of_le' (Nat.le_of_lt hb')).symm
  have px : 0 < a.p - a.n := by
    cases h : a.p - a.n with
    | zero => rw [h, Nat.add_zero] at wa; rw [wa] at ha'; exact absurd ha' (Nat.lt_irrefl _)
    | succ k => exact Nat.zero_lt_succ k
  have py : 0 < b.p - b.n := by
    cases h : b.p - b.n with
    | zero => rw [h, Nat.add_zero] at wb; rw [wb] at hb'; exact absurd hb' (Nat.lt_irrefl _)
    | succ k => exact Nat.zero_lt_succ k
  generalize a.p - a.n = x at wa px
  generalize b.p - b.n = y at wb py
  show 0 + (a.p * b.n + b.p * a.n) < a.p * b.p + a.n * b.n + 0
  rw [wa, wb]
  calc 0 + ((a.n + x) * b.n + (b.n + y) * a.n) = a.n * b.n + a.n * b.n + x * b.n + a.n * y := by nring
    _ < a.n * b.n + a.n * b.n + x * b.n + a.n * y + x * y := Nat.lt_add_of_pos_right (Nat.mul_le_mul px py)
    _ = (a.n + x) * (b.n + y) + a.n * b.n + 0 := by nring

theorem mul_le_mul_nonneg_right {a b c : Z} (h : Le a b) (hc : Le 0 c) : Le (a * c) (b * c) :=
  le_of_sum (A := 0) (B := (b - a) * c) (mul_nonneg (nonneg_sub h) hc) (by pring)

theorem mul_le_mul_nonneg_left {a b c : Z} (h : Le a b) (hc : Le 0 c) : Le (c * a) (c * b) :=
  le_of_sum (A := 0) (B := c * (b - a)) (le_respects (eqv_refl _) (mul_comm _ _)
    (mul_nonneg (nonneg_sub h) hc)) (by pring)

theorem mul_lt_mul_pos_right {a b c : Z} (h : Lt a b) (hc : Lt 0 c) : Lt (a * c) (b * c) :=
  lt_of_sum (A := 0) (B := (b - a) * c) (mul_pos (pos_sub h) hc) (by pring)

/-- **Cancelling a positive factor.** -/
theorem le_of_mul_le_mul_right {a b c : Z} (h : Le (a * c) (b * c)) (hc : Lt 0 c) : Le a b :=
  match decLe a b with
  | isTrue h' => h'
  | isFalse h' => absurd (mul_lt_mul_pos_right (lt_of_not_le h') hc) (not_lt_of_le h)

theorem lt_of_mul_lt_mul_right {a b c : Z} (h : Lt (a * c) (b * c)) (hc : Le 0 c) : Lt a b :=
  match decLt a b with
  | isTrue h' => h'
  | isFalse h' => absurd h (not_lt_of_le (mul_le_mul_nonneg_right (le_of_not_lt h') hc))

theorem eqv_of_mul_eqv_mul_right {a b c : Z} (h : Eqv (a * c) (b * c)) (hc : Lt 0 c) : Eqv a b :=
  le_antisymm (le_of_mul_le_mul_right (le_of_eqv h) hc) (le_of_mul_le_mul_right (le_of_eqv (eqv_symm h)) hc)

theorem ofNat_nonneg (k : Nat) : Le 0 (ofNat k) := by
  show 0 + 0 ≤ k + 0
  exact Nat.zero_le _

theorem ofNat_succ_pos (k : Nat) : Lt 0 (ofNat (k + 1)) := by
  show 0 + 0 < k + 1 + 0
  exact Nat.zero_lt_succ k

theorem one_pos : Lt 0 (1 : Z) := ofNat_succ_pos 0

/-! ### Absolute value -/

/-- `|a|` in `Z`. -/
def absZ (a : Z) : Z := ofNat (natAbs a)

theorem absZ_nonneg (a : Z) : Le 0 (absZ a) := ofNat_nonneg _

/-- **`|a| ≈ a` or `|a| ≈ −a`**, decided by comparing the parts. -/
theorem absZ_cases (a : Z) : (Le 0 a ∧ Eqv (absZ a) a) ∨ (Le a 0 ∧ Eqv (absZ a) (-a)) := by
  cases Nat.lt_or_ge a.p a.n with
  | inl h =>
    have e := natAbs_of_ge (Nat.le_of_lt h)
    refine .inr ⟨?_, ?_⟩
    · show a.p + 0 ≤ 0 + a.n
      rw [Nat.add_zero, Nat.zero_add]; exact Nat.le_of_lt h
    · show natAbs a + a.p = a.n + 0
      rw [Nat.add_zero, e, Nat.add_comm]
  | inr h =>
    have e := natAbs_of_le h
    refine .inl ⟨?_, ?_⟩
    · show 0 + a.n ≤ a.p + 0
      rw [Nat.add_zero, Nat.zero_add]; exact h
    · show natAbs a + a.n = a.p + 0
      rw [Nat.add_zero, e, Nat.add_comm]

theorem le_absZ (a : Z) : Le a (absZ a) := by
  cases absZ_cases a with
  | inl h => exact le_of_eqv (eqv_symm h.2)
  | inr h =>
    exact le_trans h.1 (le_respects (eqv_refl _) (eqv_symm h.2)
      (le_of_sum (A := a) (B := 0) h.1 (by pring)))

theorem neg_le_absZ (a : Z) : Le (-a) (absZ a) := by
  cases absZ_cases a with
  | inl h =>
    refine le_respects (eqv_refl _) (eqv_symm h.2) (le_trans ?_ h.1)
    exact le_of_sum (A := 0) (B := a) h.1 (by pring)
  | inr h => exact le_of_eqv (eqv_symm h.2)

theorem absZ_le {a c : Z} (h1 : Le a c) (h2 : Le (-a) c) : Le (absZ a) c := by
  cases absZ_cases a with
  | inl h => exact le_respects (eqv_symm h.2) (eqv_refl _) h1
  | inr h => exact le_respects (eqv_symm h.2) (eqv_refl _) h2

/-- **The triangle inequality.** -/
theorem absZ_add_le (a b : Z) : Le (absZ (a + b)) (absZ a + absZ b) :=
  absZ_le (add_le_add (le_absZ a) (le_absZ b))
    (le_respects (by pring) (eqv_refl _) (add_le_add (neg_le_absZ a) (neg_le_absZ b)))

theorem absZ_respects {a b : Z} (h : Eqv a b) : Eqv (absZ a) (absZ b) := by
  unfold absZ
  rw [natAbs_respects h]
  exact eqv_refl _

theorem absZ_neg (a : Z) : Eqv (absZ (-a)) (absZ a) := by
  unfold absZ
  rw [natAbs_neg]
  exact eqv_refl _

theorem eqv_zero_of_both {w : Z} (h1 : Le 0 w) (h2 : Le w 0) : Eqv w 0 := le_antisymm h2 h1

/-- A nonnegative `u` with `u ≈ ±w` is `|w|`. -/
theorem absZ_unique {u w : Z} (hu : Le 0 u) (h : Eqv u w ∨ Eqv u (-w)) : Eqv u (absZ w) := by
  cases absZ_cases w with
  | inl hw =>
    cases h with
    | inl e => exact eqv_trans e (eqv_symm hw.2)
    | inr e =>
      -- `0 ≤ u ≈ −w ≤ 0`: everything is `0`.
      have hu0 : Le u 0 := le_respects (eqv_symm e) (eqv_refl _)
        (le_of_sum (X := -w) (Y := 0) (A := 0) (B := w) hw.1 (by pring))
      have u0 := eqv_zero_of_both hu hu0
      have w0 : Eqv w 0 := eqv_zero_of_both hw.1
        (le_of_sum (X := w) (Y := 0) (A := 0) (B := -w) (le_respects (eqv_refl _) e hu) (by pring))
      exact eqv_trans u0 (eqv_symm (eqv_trans hw.2 w0))
  | inr hw =>
    cases h with
    | inr e => exact eqv_trans e (eqv_symm hw.2)
    | inl e =>
      have w0 : Eqv w 0 := le_antisymm hw.1 (le_respects (eqv_refl _) e hu)
      have u0 := eqv_trans e w0
      exact eqv_trans u0 (eqv_symm (eqv_trans hw.2 (eqv_trans (neg_respects w0) (by pring))))

/-- **`|ab| ≈ |a||b|`.** -/
theorem absZ_mul (a b : Z) : Eqv (absZ (a * b)) (absZ a * absZ b) := by
  refine eqv_symm (absZ_unique (mul_nonneg (absZ_nonneg a) (absZ_nonneg b)) ?_)
  cases absZ_cases a with
  | inl ha =>
    cases absZ_cases b with
    | inl hb => exact .inl (eqv_trans (mul_respects ha.2 hb.2) (eqv_refl _))
    | inr hb => exact .inr (eqv_trans (mul_respects ha.2 hb.2) (by pring))
  | inr ha =>
    cases absZ_cases b with
    | inl hb => exact .inr (eqv_trans (mul_respects ha.2 hb.2) (by pring))
    | inr hb => exact .inl (eqv_trans (mul_respects ha.2 hb.2) (by pring))

theorem absZ_of_nonneg {a : Z} (h : Le 0 a) : Eqv (absZ a) a :=
  eqv_symm (absZ_unique h (.inl (eqv_refl a)))

end Z

end TDLean.PureReal
