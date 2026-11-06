/-
  TDLean.PureReal.Clamp -- **H5: maxima, minima and clamps of reals, with no axioms at all** (the parts of
  `TDLean.Constructive.LogDeriv`, `FTCPos`, `CxClamp` and `CxLogBC` that the rectangle integrals use).

  * `Q.max a b` and `Q.min a b` by a match on the decidable order of the rationals (no `if`, no `split`), with the
    bounds `Q.le_max_left` … and the Lipschitz bounds `|max a c − max b c| ≤ |a − b|` (`Q.abs_max_sub_le`,
    `Q.abs_min_sub_le`), by the four cases;
  * pointwise `R.clampLo q y = max(y, q)` and `R.clampHi q y = min(y, q)`: still reals (regular sequences), they
    change nothing on `y ≥ q` (`R.clamp_eqv`), resp. `y ≤ q` (`R.clampHi_eqv`), and respect equality;
  * **`R.clampQ a b = max(min(·, b), a)`**: in `[a, b]` (`R.clampQ_lo`, `R.clampQ_hi`), equal to the input there
    (`R.clampQ_eqv`), `1`-Lipschitz (`R.clampQ_lip`).

  Guards: `TDLean/Audit/PureRealWave43.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CIntegral

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

/-! ### Maxima and minima of rationals -/

/-- `max a b`. -/
def Q.max (a b : Q) : Q :=
  match Q.decLe b a with
  | isTrue _ => a
  | isFalse _ => b

/-- `min a b`. -/
def Q.min (a b : Q) : Q :=
  match Q.decLe a b with
  | isTrue _ => a
  | isFalse _ => b

theorem Q.le_total (a b : Q) : Q.Le a b ∨ Q.Le b a := Z.le_total _ _

theorem Q.le_of_not_le {a b : Q} (h : ¬ Q.Le a b) : Q.Le b a :=
  match Q.le_total a b with
  | .inl h' => absurd h' h
  | .inr h' => h'

theorem Q.le_max_left (a b : Q) : Q.Le a (Q.max a b) := by
  unfold Q.max
  cases Q.decLe b a with
  | isTrue _ => exact Q.le_refl a
  | isFalse h => exact Q.le_of_not_le h

theorem Q.le_max_right (a b : Q) : Q.Le b (Q.max a b) := by
  unfold Q.max
  cases Q.decLe b a with
  | isTrue h => exact h
  | isFalse _ => exact Q.le_refl b

theorem Q.min_le_left (a b : Q) : Q.Le (Q.min a b) a := by
  unfold Q.min
  cases Q.decLe a b with
  | isTrue _ => exact Q.le_refl a
  | isFalse h => exact Q.le_of_not_le h

theorem Q.min_le_right (a b : Q) : Q.Le (Q.min a b) b := by
  unfold Q.min
  cases Q.decLe a b with
  | isTrue h => exact h
  | isFalse _ => exact Q.le_refl b

theorem Q.max_le {a b c : Q} (ha : Q.Le a c) (hb : Q.Le b c) : Q.Le (Q.max a b) c := by
  unfold Q.max
  cases Q.decLe b a with
  | isTrue _ => exact ha
  | isFalse _ => exact hb

theorem Q.le_min {a b c : Q} (ha : Q.Le c a) (hb : Q.Le c b) : Q.Le c (Q.min a b) := by
  unfold Q.min
  cases Q.decLe a b with
  | isTrue _ => exact ha
  | isFalse _ => exact hb

/-- `a ≤ b + |a − b|` and `b ≤ a + |a − b|`. -/
theorem Q.le_add_abs_sub (a b : Q) : Q.Le a (b + Q.abs (a - b)) ∧ Q.Le b (a + Q.abs (a - b)) :=
  ⟨Q.le_add_of_abs_sub_le (Q.le_refl _),
    Q.le_add_of_abs_sub_le (Q.le_of_eqv (Q.abs_sub_comm' b a))⟩

/-- **`|max a c − max b c| ≤ |a − b|`.** -/
theorem Q.abs_max_sub_le (a b c : Q) : Q.Le (Q.abs (Q.max a c - Q.max b c)) (Q.abs (a - b)) := by
  have hE := Q.abs_nonneg (a - b)
  obtain ⟨hab, hba⟩ := Q.le_add_abs_sub a b
  unfold Q.max
  cases Q.decLe c a with
  | isTrue hca =>
    cases Q.decLe c b with
    | isTrue _ => exact Q.le_refl _
    | isFalse hcb =>
      have hbc := Q.le_of_not_le hcb
      exact Q.abs_sub_le_of (Q.le_trans hab (Q.add_le_add hbc (Q.le_refl _)))
        (Q.le_trans hca (Q.le_add_of_nonneg_right hE))
  | isFalse hca =>
    have hac := Q.le_of_not_le hca
    cases Q.decLe c b with
    | isTrue hcb =>
      exact Q.abs_sub_le_of (Q.le_trans hcb (Q.le_add_of_nonneg_right hE))
        (Q.le_trans hba (Q.add_le_add hac (Q.le_refl _)))
    | isFalse _ => exact Q.abs_sub_self_le hE

/-- **`|min a c − min b c| ≤ |a − b|`.** -/
theorem Q.abs_min_sub_le (a b c : Q) : Q.Le (Q.abs (Q.min a c - Q.min b c)) (Q.abs (a - b)) := by
  have hE := Q.abs_nonneg (a - b)
  obtain ⟨hab, hba⟩ := Q.le_add_abs_sub a b
  unfold Q.min
  cases Q.decLe a c with
  | isTrue hac =>
    cases Q.decLe b c with
    | isTrue _ => exact Q.le_refl _
    | isFalse hbc =>
      have hcb := Q.le_of_not_le hbc
      exact Q.abs_sub_le_of (Q.le_trans hac (Q.le_add_of_nonneg_right hE)) (Q.le_trans hcb hba)
  | isFalse hac =>
    have hca := Q.le_of_not_le hac
    cases Q.decLe b c with
    | isTrue hbc =>
      exact Q.abs_sub_le_of (Q.le_trans hca hab) (Q.le_trans hbc (Q.le_add_of_nonneg_right hE))
    | isFalse _ => exact Q.abs_sub_self_le hE

/-! ### Clamps of reals -/

theorem Q.two_inv_nonneg (n : Nat) : Q.Le 0 (invSucc n + invSucc n) := Q.add_nonneg (Q.invSucc_nonneg n) (Q.invSucc_nonneg n)

/-- `max(y, q)`, pointwise: still a real. -/
def R.clampLo (q : Q) (y : R) : R :=
  ⟨fun n => Q.max (y.seq n) q, fun m n => Q.le_trans (Q.abs_max_sub_le _ _ _) (y.reg m n)⟩

/-- `min(y, q)`, pointwise: still a real. -/
def R.clampHi (q : Q) (y : R) : R :=
  ⟨fun n => Q.min (y.seq n) q, fun m n => Q.le_trans (Q.abs_min_sub_le _ _ _) (y.reg m n)⟩

/-- On `y ≥ q` the lower clamp changes nothing. -/
theorem R.clamp_eqv {q : Q} {y : R} (h : R.Le (R.ofQ q) y) : R.Eqv (R.clampLo q y) y := fun n => by
  show Q.Le (Q.abs (Q.max (y.seq n) q - y.seq n)) (invSucc n + invSucc n)
  have hn : Q.Le q (y.seq n + (invSucc n + invSucc n)) := h n
  refine Q.abs_sub_le_of ?_ (Q.le_trans (Q.le_max_left _ _) (Q.le_add_of_nonneg_right (Q.two_inv_nonneg n)))
  unfold Q.max
  cases Q.decLe q (y.seq n) with
  | isTrue _ => exact Q.le_add_of_nonneg_right (Q.two_inv_nonneg n)
  | isFalse _ => exact hn

/-- On `y ≤ q` the upper clamp changes nothing. -/
theorem R.clampHi_eqv {q : Q} {y : R} (h : R.Le y (R.ofQ q)) : R.Eqv (R.clampHi q y) y := fun n => by
  show Q.Le (Q.abs (Q.min (y.seq n) q - y.seq n)) (invSucc n + invSucc n)
  have hn : Q.Le (y.seq n) (q + (invSucc n + invSucc n)) := h n
  refine Q.abs_sub_le_of (Q.le_trans (Q.min_le_left _ _) (Q.le_add_of_nonneg_right (Q.two_inv_nonneg n))) ?_
  unfold Q.min
  cases Q.decLe (y.seq n) q with
  | isTrue _ => exact Q.le_add_of_nonneg_right (Q.two_inv_nonneg n)
  | isFalse _ => exact hn

theorem R.clampLo_respects (q : Q) {x y : R} (h : R.Eqv x y) : R.Eqv (R.clampLo q x) (R.clampLo q y) :=
  fun n => Q.le_trans (Q.abs_max_sub_le _ _ _) (h n)

theorem R.clampHi_respects (q : Q) {x y : R} (h : R.Eqv x y) : R.Eqv (R.clampHi q x) (R.clampHi q y) :=
  fun n => Q.le_trans (Q.abs_min_sub_le _ _ _) (h n)

theorem R.clampLo_lip (q : Q) (x y : R) : R.Le (R.abs (R.clampLo q x + -R.clampLo q y)) (R.abs (x + -y)) := fun n =>
  Q.le_trans (Q.abs_max_sub_le _ _ _) (Q.le_add_of_nonneg_right (Q.two_inv_nonneg n))

theorem R.clampHi_lip (q : Q) (x y : R) : R.Le (R.abs (R.clampHi q x + -R.clampHi q y)) (R.abs (x + -y)) := fun n =>
  Q.le_trans (Q.abs_min_sub_le _ _ _) (Q.le_add_of_nonneg_right (Q.two_inv_nonneg n))

/-- **`max(min(x, b), a)`**. -/
def R.clampQ (a b : Q) (x : R) : R := R.clampLo a (R.clampHi b x)

theorem R.clampQ_lo (a b : Q) (x : R) : R.Le (R.ofQ a) (R.clampQ a b x) := fun n =>
  Q.le_trans (Q.le_max_right _ _) (Q.le_add_of_nonneg_right (Q.two_inv_nonneg n))

theorem R.clampQ_hi {a b : Q} (hab : Q.Le a b) (x : R) : R.Le (R.clampQ a b x) (R.ofQ b) := fun n =>
  Q.le_trans (Q.max_le (Q.min_le_right _ _) hab) (Q.le_add_of_nonneg_right (Q.two_inv_nonneg n))

theorem R.clampQ_eqv {a b : Q} {x : R} (h1 : R.Le (R.ofQ a) x) (h2 : R.Le x (R.ofQ b)) : R.Eqv (R.clampQ a b x) x :=
  R.eqv_trans (R.clampLo_respects a (R.clampHi_eqv h2)) (R.clamp_eqv h1)

theorem R.clampQ_respects (a b : Q) {x y : R} (h : R.Eqv x y) : R.Eqv (R.clampQ a b x) (R.clampQ a b y) :=
  R.clampLo_respects a (R.clampHi_respects b h)

/-- **The clamp is `1`-Lipschitz.** -/
theorem R.clampQ_lip (a b : Q) (x y : R) : R.Le (R.abs (R.clampQ a b x + -R.clampQ a b y)) (R.abs (x + -y)) :=
  R.le_trans (R.clampLo_lip a _ _) (R.clampHi_lip b _ _)

end TDLean.PureReal
