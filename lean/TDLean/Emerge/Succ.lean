/-
  TDLean.Emerge.Succ -- **S1: order from preserved succession** (and the order half of S3).

  A *succession* is a start `o` and a step `s`; nothing numerical is assumed. Order is reachability by steps,
  an inductive relation (`Reach`), not a comparison of numbers.
  The three conditions (Dedekind–Peano, stated without arithmetic):
    `Inj`   — succession is preserved: different things have different successors;
    `NoRet` — succession never returns to the start;
    `Gen`   — everything is reached from the start.
  * **S1** (`le_refl`, `le_trans`, `le_antisymm`, `le_total`, `lt_succ`, `covering`): under the three conditions,
    reachability is a **linear order** in which `s x` is the immediate successor of `x` (nothing lies strictly
    between). `nat_reach_iff`: on `Nat` it is the usual `≤`.
  * **S3 (order)**: each condition is needed.
    - `cycle_*` (no `NoRet`: `Bool`, `s = not`): antisymmetry fails — `false ≤ true ≤ false`.
    - `split_*` (no `Gen`: `Nat ⊕ Bool`): totality fails — the start and a stray cycle are incomparable.
    - `sat_*` (no `Inj`: `Fin 3`, `2 ↦ 2`): strictness fails — `s 2 ≤ 2`, a step that does not advance.
-/

namespace TDLean.Emerge

/-- **Reachability** by steps of `s`. -/
inductive Reach {X : Type} (s : X → X) : X → X → Prop
  | refl (x : X) : Reach s x x
  | step {x y : X} : Reach s x y → Reach s x (s y)

variable {X : Type} {s : X → X}

theorem reach_trans {x y w : X} (h1 : Reach s x y) (h2 : Reach s y w) : Reach s x w := by
  induction h2 with
  | refl => exact h1
  | step _ ih => exact .step ih

theorem reach_succ (x : X) : Reach s x (s x) := .step (.refl x)

theorem reach_of_succ {x y : X} (h : Reach s (s x) y) : Reach s x y := reach_trans (reach_succ x) h

theorem reach_mono {x y : X} (h : Reach s x y) : Reach s (s x) (s y) := by
  induction h with
  | refl => exact .refl _
  | step _ ih => exact .step ih

/-- **Covering**: from `x`, either stay at `x` or pass through `s x`. -/
theorem covering {x y : X} (h : Reach s x y) : y = x ∨ Reach s (s x) y := by
  induction h with
  | refl => exact .inl rfl
  | step h' ih =>
    cases ih with
    | inl e => subst e; exact .inr (.refl _)
    | inr r => exact .inr (.step r)

/-- Succession is preserved: `s` is injective. -/
def Inj (s : X → X) : Prop := ∀ x y, s x = s y → x = y
/-- Succession never returns to the start. -/
def NoRet (o : X) (s : X → X) : Prop := ∀ x, s x ≠ o
/-- Everything is reached from the start. -/
def Gen (o : X) (s : X → X) : Prop := ∀ x, Reach s o x

/-- Only the start reaches the start. -/
theorem reach_o {o : X} (hr : NoRet o s) {a : X} (h : Reach s a o) : a = o := by
  generalize e : o = t at h
  cases h with
  | refl => rfl
  | step _ => exact absurd e.symm (hr _)

/-- The last step back: reaching `s b` means being `s b` or reaching `b`. -/
theorem back (hi : Inj s) {a b : X} (h : Reach s a (s b)) : a = s b ∨ Reach s a b := by
  generalize e : s b = t at h
  cases h with
  | refl => exact .inl rfl
  | step h' => rename_i y; have := hi _ _ e.symm; subst this; exact .inr h'

/-- Induction along the succession. -/
theorem gen_ind {o : X} (hg : Gen o s) (P : X → Prop) (h0 : P o) (hs : ∀ x, P x → P (s x)) : ∀ x, P x := by
  intro x
  have := hg x
  induction this with
  | refl => exact h0
  | step _ ih => exact hs _ ih

/-- **A step always advances**: `s x` never reaches back to `x`. -/
theorem not_back {o : X} (hi : Inj s) (hr : NoRet o s) (hg : Gen o s) : ∀ x, ¬ Reach s (s x) x :=
  gen_ind hg _ (fun h => hr o (reach_o hr h)) fun x ih h => by
    cases back hi h with
    | inl e => exact ih (by rw [hi _ _ e]; exact .refl _)
    | inr r => exact ih (reach_of_succ r)

/-! ### S1: a linear order -/

theorem le_refl (x : X) : Reach s x x := .refl x
theorem le_trans {x y w : X} : Reach s x y → Reach s y w → Reach s x w := reach_trans

theorem le_antisymm {o : X} (hi : Inj s) (hr : NoRet o s) (hg : Gen o s) :
    ∀ x y, Reach s x y → Reach s y x → x = y :=
  gen_ind hg _ (fun y _ h2 => (reach_o hr h2).symm) fun x ih y h1 h2 => by
    cases back hi h2 with
    | inl e => exact e.symm
    | inr r =>
      have e := ih y (reach_of_succ h1) r
      subst e
      exact (not_back hi hr hg _ h1).elim

theorem le_total {o : X} (hg : Gen o s) : ∀ x y, Reach s x y ∨ Reach s y x := by
  intro x y
  revert x
  refine gen_ind hg (fun y => ∀ x, Reach s x y ∨ Reach s y x) (fun x => .inr (hg x)) ?_ y
  intro y ih x
  cases ih x with
  | inl h => exact .inl (.step h)
  | inr h =>
    cases covering h with
    | inl e => subst e; exact .inl (reach_succ _)
    | inr r => exact .inr r

/-- `x < s x`: reached, and not equal. -/
theorem lt_succ {o : X} (hi : Inj s) (hr : NoRet o s) (hg : Gen o s) (x : X) :
    Reach s x (s x) ∧ s x ≠ x := ⟨reach_succ x, fun e => not_back hi hr hg x (by rw [e]; exact .refl _)⟩

/-- On `Nat`, reachability by `succ` is `≤`. -/
theorem nat_reach_iff (a b : Nat) : Reach Nat.succ a b ↔ a ≤ b := by
  constructor
  · intro h; induction h with
    | refl => exact Nat.le_refl _
    | step _ ih => exact Nat.le_succ_of_le ih
  · intro h; induction h with
    | refl => exact .refl _
    | step _ ih => exact .step ih

/-! ### S3 (order): each condition is needed -/

/-- **No `NoRet`**: `Bool` with `s = not` is injective and generated, but returns to the start. -/
theorem cycle_inj : Inj (X := Bool) not := fun x y h => by
  cases x <;> cases y <;> first | rfl | exact absurd h (by decide)
theorem cycle_gen : Gen false not := fun x => by cases x; exact .refl _; exact reach_succ false
theorem cycle_ret : ¬ NoRet false not := fun h => h true rfl
theorem cycle_not_antisymm : Reach not false true ∧ Reach not true false ∧ false ≠ true :=
  ⟨reach_succ false, reach_succ true, Bool.false_ne_true⟩

/-- **No `Gen`**: a counting line beside a stray cycle. -/
def splitS : Nat ⊕ Bool → Nat ⊕ Bool
  | .inl n => .inl (n + 1)
  | .inr b => .inr (!b)

theorem split_inj : Inj splitS := fun x y h => by
  cases x <;> cases y <;> simp_all [splitS]

theorem split_noret : NoRet (.inl 0) splitS := fun x h => by
  cases x <;> simp [splitS] at h

theorem split_stays_left {x y : Nat ⊕ Bool} (h : Reach splitS x y) : ∀ n, x = .inl n → ∃ m, y = .inl m := by
  induction h with
  | refl => intro n e; exact ⟨n, e⟩
  | step _ ih => intro n e; obtain ⟨m, hm⟩ := ih n e; exact ⟨m + 1, by rw [hm]; rfl⟩

theorem split_stays_right {x y : Nat ⊕ Bool} (h : Reach splitS x y) : ∀ b, x = .inr b → ∃ c, y = .inr c := by
  induction h with
  | refl => intro b e; exact ⟨b, e⟩
  | step _ ih => intro b e; obtain ⟨c, hc⟩ := ih b e; exact ⟨!c, by rw [hc]; rfl⟩

/-- Totality fails: the start and the stray cycle are incomparable. -/
theorem split_not_total : ¬ Reach splitS (.inl 0) (.inr true) ∧ ¬ Reach splitS (.inr true) (.inl 0) := by
  constructor
  · intro h; obtain ⟨m, hm⟩ := split_stays_left h 0 rfl; cases hm
  · intro h; obtain ⟨c, hc⟩ := split_stays_right h true rfl; cases hc

/-- **No `Inj`**: `0 ↦ 1 ↦ 2 ↦ 2` never returns to `0` and is generated, but a step can fail to advance. -/
def satS : Fin 3 → Fin 3
  | 0 => 1
  | 1 => 2
  | 2 => 2

theorem sat_noret : NoRet (0 : Fin 3) satS := fun x => by
  match x with
  | 0 => exact (by decide : satS 0 ≠ 0)
  | 1 => exact (by decide : satS 1 ≠ 0)
  | 2 => exact (by decide : satS 2 ≠ 0)
theorem sat_gen : Gen (0 : Fin 3) satS := fun x => by
  match x with
  | 0 => exact .refl _
  | 1 => exact reach_succ (s := satS) 0
  | 2 => exact .step (reach_succ (s := satS) 0)
theorem sat_not_inj : ¬ Inj satS := fun h => absurd (h 1 2 rfl) (by decide)
theorem sat_stalls : satS 2 = 2 := rfl

end TDLean.Emerge
