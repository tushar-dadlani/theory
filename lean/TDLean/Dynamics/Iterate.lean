/-
  TDLean.Dynamics.Iterate -- a small kit for discrete dynamical systems.

  A discrete dynamical system is a state space `α` with a step. Two shapes of step are used:

  * a total map `f : α → α`, iterated as `iter f k x` (`f^[k] x`), with its orbit
    `orbit f k x = [x, f x, …, f^[k-1] x]`;
  * a partial step `step : α → Option α`, where `step x = none` marks a terminal state
    (the process has stopped). `run step fuel x` applies the step at most `fuel` times and
    stops early at a terminal state.

  What is proved, for every system:

  * invariants: a property preserved by one step holds along the whole orbit / run
    (`iter_invariant`, `orbit_invariant`, `run_invariant`);
  * termination by a measure: if a `Nat`-valued measure strictly decreases on every step taken
    from a state satisfying an invariant, then `run` with any fuel `≥` the measure ends in a
    terminal state (`run_terminal`), extra fuel changes nothing (`run_fuel_stable`), and the
    number of steps actually taken is at most the measure (`steps_le`);
  * `run` is the iterate of the total map "step, or stay put" (`run_eq_iter`).

  Everything is Mathlib-free and constructive; the guards in `TDLean/Audit/DynamicsMatching.lean`
  record the axioms used.
-/

namespace TDLean.Dynamics

universe u

variable {α : Type u}

/-! ## Total maps: iterates and orbits -/

/-- `iter f k x = f^[k] x`, the `k`-th iterate of `f` at `x`. -/
def iter (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => iter f k (f x)

@[simp] theorem iter_zero (f : α → α) (x : α) : iter f 0 x = x := rfl

theorem iter_succ (f : α → α) (k : Nat) (x : α) : iter f (k + 1) x = iter f k (f x) := rfl

theorem iter_succ' (f : α → α) : ∀ (k : Nat) (x : α), iter f (k + 1) x = f (iter f k x)
  | 0, _ => rfl
  | k + 1, x => iter_succ' f k (f x)

theorem iter_add (f : α → α) : ∀ (a b : Nat) (x : α), iter f (a + b) x = iter f b (iter f a x)
  | 0, b, x => by rw [Nat.zero_add]; rfl
  | a + 1, b, x => by
    rw [Nat.succ_add]
    exact iter_add f a b (f x)

/-- The orbit of `x`: the list of its first `k` iterates, `[x, f x, …, f^[k-1] x]`. -/
def orbit (f : α → α) : Nat → α → List α
  | 0, _ => []
  | k + 1, x => x :: orbit f k (f x)

theorem orbit_length (f : α → α) : ∀ (k : Nat) (x : α), (orbit f k x).length = k
  | 0, _ => rfl
  | k + 1, x => by simp only [orbit, List.length_cons, orbit_length f k (f x)]

/-- An invariant of `f` holds at every iterate. -/
theorem iter_invariant (f : α → α) (P : α → Prop) (hP : ∀ x, P x → P (f x)) :
    ∀ (k : Nat) (x : α), P x → P (iter f k x)
  | 0, _, h => h
  | k + 1, x, h => iter_invariant f P hP k (f x) (hP x h)

/-- An invariant of `f` holds at every point of the orbit. -/
theorem orbit_invariant (f : α → α) (P : α → Prop) (hP : ∀ x, P x → P (f x)) :
    ∀ (k : Nat) (x : α), P x → ∀ y, y ∈ orbit f k x → P y
  | 0, _, _, _, hy => nomatch hy
  | k + 1, x, h, y, hy => by
    cases hy with
    | head => exact h
    | tail _ hy => exact orbit_invariant f P hP k (f x) (hP x h) y hy

/-- A fixed point stays put under iteration. -/
theorem iter_fixed (f : α → α) (x : α) (hx : f x = x) : ∀ k, iter f k x = x
  | 0 => rfl
  | k + 1 => by rw [iter_succ, hx]; exact iter_fixed f x hx k

/-! ## Partial steps: run until stop -/

/-- A state is terminal when the step is undefined there. -/
def Terminal (step : α → Option α) (x : α) : Prop := step x = none

/-- `run step fuel x`: take at most `fuel` steps from `x`, stopping early at a terminal state. -/
def run (step : α → Option α) : Nat → α → α
  | 0, x => x
  | k + 1, x =>
    match step x with
    | none => x
    | some y => run step k y

/-- The number of steps `run step fuel x` actually takes. -/
def steps (step : α → Option α) : Nat → α → Nat
  | 0, _ => 0
  | k + 1, x =>
    match step x with
    | none => 0
    | some y => steps step k y + 1

theorem run_zero (step : α → Option α) (x : α) : run step 0 x = x := rfl

theorem run_of_terminal (step : α → Option α) (x : α) (hx : step x = none) :
    ∀ k, run step k x = x
  | 0 => rfl
  | k + 1 => by simp only [run, hx]

theorem run_of_step (step : α → Option α) (x y : α) (hxy : step x = some y) (k : Nat) :
    run step (k + 1) x = run step k y := by
  simp only [run, hxy]

theorem steps_of_terminal (step : α → Option α) (x : α) (hx : step x = none) :
    ∀ k, steps step k x = 0
  | 0 => rfl
  | k + 1 => by simp only [steps, hx]

theorem steps_of_step (step : α → Option α) (x y : α) (hxy : step x = some y) (k : Nat) :
    steps step (k + 1) x = steps step k y + 1 := by
  simp only [steps, hxy]

/-- An invariant preserved by every step holds at the end of every run. -/
theorem run_invariant (step : α → Option α) (P : α → Prop)
    (hP : ∀ x y, P x → step x = some y → P y) :
    ∀ (k : Nat) (x : α), P x → P (run step k x)
  | 0, _, h => h
  | k + 1, x, h => by
    cases hs : step x with
    | none => rw [run_of_terminal step x hs]; exact h
    | some y => rw [run_of_step step x y hs]; exact run_invariant step P hP k y (hP x y h hs)

/-- Termination by a measure: if, on states satisfying an invariant `P`, every step strictly
decreases a `Nat`-valued measure `μ`, then fuel `μ x` is enough to reach a terminal state. -/
theorem run_terminal (step : α → Option α) (P : α → Prop) (μ : α → Nat)
    (hP : ∀ x y, P x → step x = some y → P y)
    (hμ : ∀ x y, P x → step x = some y → μ y < μ x) :
    ∀ (k : Nat) (x : α), P x → μ x ≤ k → step (run step k x) = none
  | 0, x, h, hk => by
    cases hs : step x with
    | none => exact hs
    | some y => exact absurd (hμ x y h hs) (by rw [Nat.le_zero.1 hk]; exact Nat.not_lt_zero _)
  | k + 1, x, h, hk => by
    cases hs : step x with
    | none => rw [run_of_terminal step x hs]; exact hs
    | some y =>
      rw [run_of_step step x y hs]
      exact run_terminal step P μ hP hμ k y (hP x y h hs)
        (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (hμ x y h hs) hk))

/-- The number of steps taken is at most the measure. -/
theorem steps_le (step : α → Option α) (P : α → Prop) (μ : α → Nat)
    (hP : ∀ x y, P x → step x = some y → P y)
    (hμ : ∀ x y, P x → step x = some y → μ y < μ x) :
    ∀ (k : Nat) (x : α), P x → steps step k x ≤ μ x
  | 0, _, _ => Nat.zero_le _
  | k + 1, x, h => by
    cases hs : step x with
    | none => rw [steps_of_terminal step x hs]; exact Nat.zero_le _
    | some y =>
      rw [steps_of_step step x y hs]
      exact Nat.succ_le_of_lt
        (Nat.lt_of_le_of_lt (steps_le step P μ hP hμ k y (hP x y h hs)) (hμ x y h hs))

/-- Once the fuel is at least the measure, more fuel gives the same final state. -/
theorem run_fuel_stable (step : α → Option α) (P : α → Prop) (μ : α → Nat)
    (hP : ∀ x y, P x → step x = some y → P y)
    (hμ : ∀ x y, P x → step x = some y → μ y < μ x) :
    ∀ (k j : Nat) (x : α), P x → μ x ≤ k → run step (k + j) x = run step k x
  | 0, j, x, h, hk => by
    cases hs : step x with
    | none => rw [Nat.zero_add, run_of_terminal step x hs, run_of_terminal step x hs]
    | some y => exact absurd (hμ x y h hs) (by rw [Nat.le_zero.1 hk]; exact Nat.not_lt_zero _)
  | k + 1, j, x, h, hk => by
    cases hs : step x with
    | none => rw [run_of_terminal step x hs, run_of_terminal step x hs]
    | some y =>
      rw [Nat.succ_add, run_of_step step x y hs, run_of_step step x y hs]
      exact run_fuel_stable step P μ hP hμ k j y (hP x y h hs)
        (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (hμ x y h hs) hk))

/-- The total map underlying a partial step: step if possible, otherwise stay put. -/
def stepOrStay (step : α → Option α) (x : α) : α :=
  match step x with
  | none => x
  | some y => y

/-- `run` is the iterate of `stepOrStay`: a run is an orbit that halts at terminal states. -/
theorem run_eq_iter (step : α → Option α) : ∀ (k : Nat) (x : α),
    run step k x = iter (stepOrStay step) k x
  | 0, _ => rfl
  | k + 1, x => by
    cases hs : step x with
    | none =>
      have hfix : stepOrStay step x = x := by simp only [stepOrStay, hs]
      rw [run_of_terminal step x hs, iter_fixed _ x hfix]
    | some y =>
      have hy : stepOrStay step x = y := by simp only [stepOrStay, hs]
      rw [run_of_step step x y hs, iter_succ, hy]
      exact run_eq_iter step k y

/-- One more unit of fuel: one more `stepOrStay` at the end. -/
theorem run_succ' (step : α → Option α) (k : Nat) (x : α) :
    run step (k + 1) x = stepOrStay step (run step k x) := by
  rw [run_eq_iter, run_eq_iter, iter_succ']

/-- An injective map has injective iterates. -/
theorem iter_inj (f : α → α) (hf : ∀ a b, f a = f b → a = b) :
    ∀ (k : Nat) (a b : α), iter f k a = iter f k b → a = b
  | 0, _, _, h => h
  | k + 1, a, b, h => hf a b (iter_inj f hf k (f a) (f b) h)

end TDLean.Dynamics
