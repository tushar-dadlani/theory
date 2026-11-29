import Mathlib.Tactic.Ring

/-!
# Finite sums over ℤ/2 configurations, choice-free, and abstract reflection positivity

The configuration sums of `YMLattice.lean` are sums over all `2ⁿ` assignments of `n` Boolean
variables. mathlib's `Fintype` instance on function spaces uses `Classical.choice` (a plain
`∑ f : Fin 3 → Bool, …` already depends on it), so the sums here are explicit recursions.

* `bsum n F`: the sum of `F u` over all `u : ℕ → Bool` with `u k = false` for `k ≥ n`
  (`2ⁿ` terms), by recursion on the first variable.
* `bsum_app` (Fubini): `bsum (a + b) F` splits into a sum over the first `a` variables and a sum
  over the next `b`.
* `bsum_split3`: three consecutive blocks `[0, P)`, `[P, P + H)`, `[P + H, P + 2H)` ("plane",
  "positive half", "negative half"); `sw P H` swaps the two halves.
* **`rp_abstract`**: if `A ≥ 0` depends only on the plane block, and `B`, `F` depend only on the
  plane and the positive block, then
  `0 ≤ Σ_u A(u) B(u) B(sw u) F(u) F(sw u)`.
  Proof: for a fixed plane configuration the sum is `A · (Σ_x B F)²`.

This is the algebraic core of reflection positivity for a reflection through a hyperplane of
sites; `YMLattice.lean` shows the ℤ/2 lattice gauge weight has this form.
No `Classical.choice`: everything is `ℤ`/`ℕ`/`Bool` arithmetic and core lemmas.
-/

namespace TDLean.Millennium.YangMills.Lattice

/-- Assignments of Boolean (ℤ/2) values to variables indexed by `ℕ`; `true` stands for `-1`. -/
abbrev Bits := ℕ → Bool

/-- Prepend a value: `cons b u = (b, u 0, u 1, …)`. -/
def cons (b : Bool) (u : Bits) : Bits := fun k =>
  match k with
  | 0 => b
  | k + 1 => u k

/-- `bsum n F = Σ F u` over the `2ⁿ` assignments `u` of the variables `0, …, n-1`
(all other variables `false`). -/
def bsum : ℕ → (Bits → ℤ) → ℤ
  | 0, F => F (fun _ => false)
  | n + 1, F => bsum n (fun u => F (cons false u)) + bsum n (fun u => F (cons true u))

theorem bsum_succ (n : ℕ) (F : Bits → ℤ) :
    bsum (n + 1) F = bsum n (fun u => F (cons false u)) + bsum n (fun u => F (cons true u)) :=
  rfl

theorem bsum_congr {n : ℕ} {F G : Bits → ℤ} (h : ∀ u, F u = G u) : bsum n F = bsum n G := by
  have : F = G := funext h
  rw [this]

theorem bsum_add (n : ℕ) (F G : Bits → ℤ) :
    bsum n (fun u => F u + G u) = bsum n F + bsum n G := by
  induction n generalizing F G with
  | zero => rfl
  | succ n ih =>
    rw [bsum_succ, bsum_succ, bsum_succ, ih, ih]
    omega

theorem bsum_mul_left (n : ℕ) (c : ℤ) (F : Bits → ℤ) :
    bsum n (fun u => c * F u) = c * bsum n F := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    rw [bsum_succ, bsum_succ, ih, ih, Int.mul_add]

theorem bsum_mul_right (n : ℕ) (c : ℤ) (F : Bits → ℤ) :
    bsum n (fun u => F u * c) = bsum n F * c := by
  rw [Int.mul_comm, ← bsum_mul_left]
  exact bsum_congr fun u => Int.mul_comm _ _

theorem bsum_nonneg {n : ℕ} {F : Bits → ℤ} (h : ∀ u, 0 ≤ F u) : 0 ≤ bsum n F := by
  induction n generalizing F with
  | zero => exact h _
  | succ n ih =>
    rw [bsum_succ]
    exact Int.add_nonneg (ih fun u => h _) (ih fun u => h _)

theorem bsum_pos {n : ℕ} {F : Bits → ℤ} (h : ∀ u, 0 ≤ F u) (h0 : 0 < F (fun _ => false)) :
    0 < bsum n F := by
  induction n generalizing F with
  | zero => exact h0
  | succ n ih =>
    rw [bsum_succ]
    have h1 : 0 < bsum n (fun u => F (cons false u)) := by
      apply ih (fun u => h _)
      have : cons false (fun _ => false) = (fun _ => false) := by
        funext k; cases k <;> rfl
      rw [this]; exact h0
    have h2 : 0 ≤ bsum n (fun u => F (cons true u)) := bsum_nonneg fun u => h _
    omega

/-! ## Truncation and Fubini -/

/-- Keep the first `n` variables, set the others to `false`. -/
def trunc (n : ℕ) (u : Bits) : Bits := fun k => if k < n then u k else false

theorem trunc_cons (n : ℕ) (b : Bool) (u : Bits) :
    trunc (n + 1) (cons b u) = cons b (trunc n u) := by
  funext k
  cases k with
  | zero => exact if_pos (Nat.succ_pos n)
  | succ k =>
    change (if k + 1 < n + 1 then u k else false) = (if k < n then u k else false)
    by_cases h : k < n
    · rw [if_pos h, if_pos (Nat.succ_lt_succ h)]
    · rw [if_neg h, if_neg (fun h' => h (Nat.lt_of_succ_lt_succ h'))]

/-- `bsum n` only evaluates `F` at assignments that vanish beyond `n`. -/
theorem bsum_trunc (n : ℕ) (F : Bits → ℤ) : bsum n F = bsum n (fun u => F (trunc n u)) := by
  induction n generalizing F with
  | zero =>
    change F _ = F _
    congr 1
  | succ n ih =>
    rw [bsum_succ, bsum_succ, ih (fun u => F (cons false u)), ih (fun u => F (cons true u))]
    simp only [trunc_cons]

/-- Concatenation: the first `a` variables from `u`, the rest from `v`. -/
def app (a : ℕ) (u v : Bits) : Bits := fun k => if k < a then u k else v (k - a)

theorem app_zero (u v : Bits) : app 0 u v = v := by
  funext k
  exact if_neg (Nat.not_lt_zero k)

theorem app_cons (a : ℕ) (c : Bool) (u v : Bits) :
    app (a + 1) (cons c u) v = cons c (app a u v) := by
  funext k
  cases k with
  | zero => exact if_pos (Nat.succ_pos a)
  | succ k =>
    change (if k + 1 < a + 1 then u k else v (k + 1 - (a + 1)))
      = (if k < a then u k else v (k - a))
    by_cases h : k < a
    · rw [if_pos h, if_pos (Nat.succ_lt_succ h)]
    · rw [if_neg h, if_neg (fun h' => h (Nat.lt_of_succ_lt_succ h')), Nat.add_sub_add_right]

/-- **Fubini** for configuration sums. -/
theorem bsum_app (a b : ℕ) (F : Bits → ℤ) :
    bsum (a + b) F = bsum a (fun u => bsum b (fun v => F (app a u v))) := by
  induction a generalizing F with
  | zero =>
    rw [Nat.zero_add]
    change bsum b F = bsum b (fun v => F (app 0 _ v))
    exact bsum_congr fun v => by rw [app_zero]
  | succ a ih =>
    rw [Nat.succ_add, bsum_succ, ih, ih, bsum_succ]
    congr 1
    · exact bsum_congr fun u => bsum_congr fun v => by rw [app_cons]
    · exact bsum_congr fun u => bsum_congr fun v => by rw [app_cons]

/-! ## Three blocks and the reflection -/

/-- Three blocks: plane `z` on `[0, P)`, positive half `x` on `[P, P + H)`, negative half `y` on
`[P + H, P + 2H)`. -/
def glue3 (P H : ℕ) (z x y : Bits) : Bits := fun k =>
  if k < P then z k
  else if k < P + H then x (k - P)
  else if k < P + H + H then y (k - P - H)
  else false

/-- The block reflection: swap the positive and the negative half, keep the plane. -/
def sw (P H : ℕ) (u : Bits) : Bits := fun k =>
  if k < P then u k
  else if k < P + H then u (k + H)
  else if k < P + H + H then u (k - H)
  else false

theorem bsum_split3 (P H : ℕ) (F : Bits → ℤ) :
    bsum (P + H + H) F
      = bsum P (fun z => bsum H (fun x => bsum H (fun y => F (glue3 P H z x y)))) := by
  rw [bsum_app, bsum_app]
  refine bsum_congr fun z => bsum_congr fun x => ?_
  rw [bsum_trunc]
  refine bsum_congr fun y => ?_
  congr 1
  funext k
  simp only [app, glue3, trunc]
  by_cases h1 : k < P
  · rw [if_pos (Nat.lt_of_lt_of_le h1 (Nat.le_add_right P H)), if_pos h1, if_pos h1]
  · rw [if_neg h1]
    by_cases h2 : k < P + H
    · rw [if_pos h2, if_neg h1, if_pos h2]
    · rw [if_neg h2, if_neg h2]
      by_cases h3 : k < P + H + H
      · rw [if_pos h3, if_pos (by omega), Nat.sub_sub, if_neg h1]
      · rw [if_neg h3, if_neg (by omega), if_neg h1]

theorem sw_glue3 (P H : ℕ) (z x y : Bits) : sw P H (glue3 P H z x y) = glue3 P H z y x := by
  funext k
  simp only [sw, glue3]
  by_cases h1 : k < P
  · rw [if_pos h1, if_pos h1, if_pos h1]
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : k < P + H
    · rw [if_pos h2, if_pos h2, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      congr 1
      omega
    · rw [if_neg h2, if_neg h2]
      by_cases h3 : k < P + H + H
      · rw [if_pos h3, if_pos h3, if_neg (by omega), if_pos (by omega)]
        congr 1
        omega
      · rw [if_neg h3, if_neg h3]

theorem int_mul_self_nonneg (a : ℤ) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

/-- `f` depends only on the variables `0, …, k-1`. -/
def Dep (k : ℕ) (f : Bits → ℤ) : Prop :=
  ∀ u v : Bits, (∀ i, i < k → u i = v i) → f u = f v

theorem dep_glue_plane {P H : ℕ} {f : Bits → ℤ} (hf : Dep P f) (z x y : Bits) :
    f (glue3 P H z x y) = f (glue3 P H z (fun _ => false) (fun _ => false)) :=
  hf _ _ fun i hi => by simp only [glue3, if_pos hi]

theorem dep_glue_pos {P H : ℕ} {f : Bits → ℤ} (hf : Dep (P + H) f) (z x y : Bits) :
    f (glue3 P H z x y) = f (glue3 P H z x (fun _ => false)) :=
  hf _ _ fun i hi => by
    simp only [glue3]
    by_cases h1 : i < P
    · rw [if_pos h1, if_pos h1]
    · rw [if_neg h1, if_neg h1, if_pos hi, if_pos hi]

/-- **Abstract reflection positivity.** For `A ≥ 0` depending only on the plane block and `B`,
`F` depending only on the plane and the positive half,
`Σ_u A(u) · B(u) · B(sw u) · (F(u) · F(sw u)) ≥ 0`. -/
theorem rp_abstract (P H : ℕ) (A B F : Bits → ℤ) (hA : ∀ u, 0 ≤ A u) (hAd : Dep P A)
    (hBd : Dep (P + H) B) (hFd : Dep (P + H) F) :
    0 ≤ bsum (P + H + H) (fun u => A u * B u * B (sw P H u) * (F u * F (sw P H u))) := by
  rw [bsum_split3]
  apply bsum_nonneg
  intro z
  -- the plane weight and the half-space amplitude
  let α : ℤ := A (glue3 P H z (fun _ => false) (fun _ => false))
  let g : Bits → ℤ := fun x =>
    B (glue3 P H z x (fun _ => false)) * F (glue3 P H z x (fun _ => false))
  have key : ∀ x y : Bits,
      A (glue3 P H z x y) * B (glue3 P H z x y) * B (sw P H (glue3 P H z x y))
        * (F (glue3 P H z x y) * F (sw P H (glue3 P H z x y))) = α * g x * g y := by
    intro x y
    rw [sw_glue3, dep_glue_plane hAd, dep_glue_pos hBd z x y, dep_glue_pos hBd z y x,
      dep_glue_pos hFd z x y, dep_glue_pos hFd z y x]
    simp only [α, g]
    generalize A (glue3 P H z (fun _ => false) (fun _ => false)) = a
    generalize B (glue3 P H z x (fun _ => false)) = b1
    generalize B (glue3 P H z y (fun _ => false)) = b2
    generalize F (glue3 P H z x (fun _ => false)) = f1
    generalize F (glue3 P H z y (fun _ => false)) = f2
    rw [Int.mul_assoc a b1 b2, Int.mul_assoc a (b1 * b2), Int.mul_assoc a (b1 * f1),
      Int.mul_assoc b1 b2, Int.mul_assoc b1 f1, ← Int.mul_assoc b2 f1, Int.mul_comm b2 f1,
      Int.mul_assoc f1 b2 f2]
  have hsum : bsum H (fun x => bsum H (fun y =>
      A (glue3 P H z x y) * B (glue3 P H z x y) * B (sw P H (glue3 P H z x y))
        * (F (glue3 P H z x y) * F (sw P H (glue3 P H z x y)))))
      = α * (bsum H g * bsum H g) := by
    rw [← bsum_mul_right, ← bsum_mul_left]
    refine bsum_congr fun x => ?_
    rw [← bsum_mul_left, ← bsum_mul_left]
    refine bsum_congr fun y => ?_
    rw [key, Int.mul_assoc]
  rw [hsum]
  exact Int.mul_nonneg (hA _) (int_mul_self_nonneg _)

end TDLean.Millennium.YangMills.Lattice
