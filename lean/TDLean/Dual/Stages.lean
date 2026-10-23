/-
  TDLean.Dual.Stages -- **Direction 2: `ℤ̄` as the inverse limit of finite clamped stages**.

  Stage `n` is the interval `[−(n+1), n+1]` of `ℤ`; the bonding map clamps (`cl`). Its two extreme values mean
  "at or beyond this end" — the finite stages already carry both boundaries, potentially.
  * `Thread`: a compatible family `t n ∈ [−(n+1), n+1]`, `cl n (t (n+1)) = t n` — the inverse limit;
    `lim_lift`, `lim_lift_unique`: its universal property (a compatible cone factors uniquely).
  * Points: `thFin m` (clamps of `m`), `thZ` (always the bottom), `thW` (always the top); `thD` (negate), the
    extension of `k ↦ −k`.
  * **`toZ`, `toTh`: the inverse limit is `ℤ̄`** (`toZ_toTh`, `toTh_toZ`): a thread is the same thing as a
    down-closed `ℤ → Bool` (`Dual.ZBar`), and the identification sends `thFin m ↦ fin m`, `thZ ↦ zb`, `thW ↦ om`,
    and `thD ↦ D`.
  So "potential infinity" (finite stages with boundary values) becomes the two boundary points by a universal
  construction (the inverse limit), and by `ZBar.classify_iff_LPO` deciding which threads are ends costs LPO.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Dual.ZBar

namespace TDLean.Dual

/-- Clamp to stage `n`: `[−(n+1), n+1]`. -/
def cl (n : Nat) (x : Int) : Int := max (-((n : Int) + 1)) (min ((n : Int) + 1) x)

theorem cl_lo (n : Nat) (x : Int) : -((n : Int) + 1) ≤ cl n x := by unfold cl; omega
theorem cl_hi (n : Nat) (x : Int) : cl n x ≤ (n : Int) + 1 := by unfold cl; omega
theorem cl_id {n : Nat} {x : Int} (h1 : -((n : Int) + 1) ≤ x) (h2 : x ≤ (n : Int) + 1) : cl n x = x := by
  unfold cl; omega
theorem cl_cl (n : Nat) (x : Int) : cl n (cl (n + 1) x) = cl n x := by unfold cl; push_cast; omega
/-- Inside the stage (but not at its top), comparison with a clamp is comparison with the value. -/
theorem lt_cl_iff {n : Nat} {k x : Int} (h1 : -((n : Int) + 1) ≤ k) (h2 : k ≤ n) : k < cl n x ↔ k < x := by
  unfold cl; exact ⟨fun h => by omega, fun h => by omega⟩
theorem cl_neg (n : Nat) (x : Int) : cl n (-x) = -cl n x := by unfold cl; omega

/-- **The inverse limit** of the stages. -/
structure Thread where
  t : Nat → Int
  lo : ∀ n : Nat, -((n : Int) + 1) ≤ t n
  hi : ∀ n : Nat, t n ≤ (n : Int) + 1
  compat : ∀ n : Nat, cl n (t (n + 1)) = t n

namespace Thread

theorem ext {a b : Thread} (h : ∀ n, a.t n = b.t n) : a = b := by
  cases a; cases b; congr; exact funext h

/-- Every compatible cone `f n : X → ℤ` (into the stages) factors through the threads ... -/
def lim_lift {X : Type} (f : Nat → X → Int) (hlo : ∀ (n : Nat) x, -((n : Int) + 1) ≤ f n x) (hhi : ∀ (n : Nat) x, f n x ≤ (n : Int) + 1)
    (hc : ∀ (n : Nat) x, cl n (f (n + 1) x) = f n x) (x : X) : Thread :=
  ⟨fun n => f n x, fun n => hlo n x, fun n => hhi n x, fun n => hc n x⟩

/-- ... uniquely. -/
theorem lim_lift_unique {X : Type} (f : Nat → X → Int) (hlo hhi hc) (g : X → Thread) (hg : ∀ (n : Nat) x, (g x).t n = f n x)
    (x : X) : g x = lim_lift f hlo hhi hc x := ext fun n => hg n x

/-- Projection to a lower stage is iterated clamping. -/
theorem proj (a : Thread) : ∀ (d n : Nat), cl n (a.t (n + d)) = a.t n
  | 0, n => cl_id (a.lo n) (a.hi n)
  | d + 1, n => by
    have h1 := proj a d (n + 1)
    rw [show n + 1 + d = n + (d + 1) by omega] at h1
    rw [← a.compat n, ← h1, cl_cl]

/-- Comparison with `k` is the same at every stage that sees `k`. -/
theorem lt_iff (a : Thread) {k : Int} {j n : Nat} (h1 : -((j : Int) + 1) ≤ k) (h2 : k ≤ j) (hjn : j ≤ n) :
    k < a.t n ↔ k < a.t j := by
  have := proj a (n - j) j
  rw [show j + (n - j) = n by omega] at this
  rw [← this, lt_cl_iff h1 h2]

/-! ### Points -/

def thFin (m : Int) : Thread := ⟨fun n => cl n m, fun n => cl_lo n m, fun n => cl_hi n m, fun n => cl_cl n m⟩
def thZ : Thread := ⟨fun n => -((n : Int) + 1), fun _ => Int.le_refl _, fun n => show -((n : Int) + 1) ≤ (n : Int) + 1 by omega,
  fun n => by unfold cl; push_cast; omega⟩
def thW : Thread := ⟨fun n => (n : Int) + 1, fun n => show -((n : Int) + 1) ≤ (n : Int) + 1 by omega, fun _ => Int.le_refl _,
  fun n => by unfold cl; push_cast; omega⟩
def thD (a : Thread) : Thread := ⟨fun n => -a.t n, fun n => show -((n : Int) + 1) ≤ -a.t n by have := a.hi n; omega,
  fun n => show -a.t n ≤ (n : Int) + 1 by have := a.lo n; omega,
  fun n => by rw [cl_neg, a.compat]⟩

/-! ### The inverse limit is `ℤ̄` -/

/-- A thread as a down-closed predicate: `k` is below the point iff `k < t |k|`. -/
def toZ (a : Thread) : ZBar where
  c := fun k => decide (k < a.t k.natAbs)
  down := fun k h => by
    have h' : k + 1 < a.t (k + 1).natAbs := of_decide_eq_true h
    have e1 := a.lt_iff (k := k + 1) (j := (k + 1).natAbs) (n := k.natAbs + 1) (by omega) (by omega) (by omega)
    have e2 := a.lt_iff (k := k) (j := k.natAbs) (n := k.natAbs + 1) (by omega) (by omega) (by omega)
    exact decide_eq_true (e2.mp (by have := e1.mpr h'; omega))

/-- The first `false` of `c` in `a, a+1, …, a+len−1`, or `a + len`. -/
def ff (c : Int → Bool) : Int → Nat → Int
  | a, 0 => a
  | a, len + 1 => if c a then ff c (a + 1) len else a

theorem ff_spec (x : ZBar) : ∀ (len : Nat) (a : Int),
    a ≤ ff x.c a len ∧ ff x.c a len ≤ a + len ∧ ∀ k, a ≤ k → k < a + len → (k < ff x.c a len ↔ x.c k = true)
  | 0, a => ⟨Int.le_refl _, by simp [ff], fun k h1 h2 => by omega⟩
  | len + 1, a => by
    cases hc : x.c a with
    | false =>
      have e : ff x.c a (len + 1) = a := by simp only [ff, hc]; rfl
      rw [e]
      refine ⟨Int.le_refl _, by omega, fun k h1 h2 => ⟨fun h => by omega, fun h => ?_⟩⟩
      have := x.down_le h a h1; rw [hc] at this; exact absurd this (by decide)
    | true =>
      have e : ff x.c a (len + 1) = ff x.c (a + 1) len := by simp only [ff, hc]; rfl
      rw [e]
      obtain ⟨i1, i2, i3⟩ := ff_spec x len (a + 1)
      refine ⟨by omega, by omega, fun k h1 h2 => ?_⟩
      cases Int.lt_or_le k (a + 1) with
      | inl hk => have : k = a := by omega
                  subst this; exact ⟨fun _ => hc, fun _ => by omega⟩
      | inr hk => exact i3 k hk (by omega)

/-- The stage-`n` value of a point of `ℤ̄`: its first `false` in `[−(n+1), n]`. -/
def lev (x : ZBar) (n : Nat) : Int := ff x.c (-((n : Int) + 1)) (2 * n + 2)

theorem lev_spec (x : ZBar) (n : Nat) :
    -((n : Int) + 1) ≤ lev x n ∧ lev x n ≤ (n : Int) + 1 ∧
      ∀ k, -((n : Int) + 1) ≤ k → k ≤ n → (k < lev x n ↔ x.c k = true) := by
  obtain ⟨i1, i2, i3⟩ := ff_spec x (2 * n + 2) (-((n : Int) + 1))
  exact ⟨i1, by unfold lev; push_cast at i2 ⊢; omega, fun k h1 h2 => i3 k h1 (by push_cast; omega)⟩

/-- A value in `[lo, hi]` is fixed by which `k ∈ [lo, hi)` lie below it. -/
theorem det {lo hi v w : Int} (hv1 : lo ≤ v) (hv2 : v ≤ hi) (hw1 : lo ≤ w) (hw2 : w ≤ hi)
    (h : ∀ k, lo ≤ k → k < hi → (k < v ↔ k < w)) : v = w := by
  cases Int.lt_or_le v w with
  | inl hl => exact absurd ((h v hv1 (by omega)).mpr hl) (Int.lt_irrefl v)
  | inr hr =>
    cases Int.lt_or_le w v with
    | inl hl => exact absurd ((h w hw1 (by omega)).mp hl) (Int.lt_irrefl w)
    | inr hr' => exact Int.le_antisymm hr' hr

/-- A point of `ℤ̄` as a thread. -/
def toTh (x : ZBar) : Thread where
  t := lev x
  lo := fun n => (lev_spec x n).1
  hi := fun n => (lev_spec x n).2.1
  compat := fun n => by
    obtain ⟨a1, a2, a3⟩ := lev_spec x n
    obtain ⟨b1, b2, b3⟩ := lev_spec x (n + 1)
    refine det (lo := -((n : Int) + 1)) (hi := (n : Int) + 1) (cl_lo _ _) (cl_hi _ _) a1 a2 fun k h1 h2 => ?_
    rw [lt_cl_iff h1 (by omega), b3 k (by push_cast; omega) (by push_cast; omega), a3 k h1 (by omega)]

theorem toZ_toTh (x : ZBar) : toZ (toTh x) = x := ZBar.ext fun k => by
  show decide (k < lev x k.natAbs) = x.c k
  obtain ⟨_, _, a3⟩ := lev_spec x k.natAbs
  apply ZBar.bool_ext
  rw [decide_eq_true_iff, a3 k (by omega) (by omega)]

theorem toTh_toZ (a : Thread) : toTh (toZ a) = a := ext fun n => by
  show lev (toZ a) n = a.t n
  obtain ⟨a1, a2, a3⟩ := lev_spec (toZ a) n
  refine det (lo := -((n : Int) + 1)) (hi := (n : Int) + 1) a1 a2 (a.lo n) (a.hi n) fun k h1 h2 => ?_
  rw [a3 k h1 (by omega)]
  show decide (k < a.t k.natAbs) = true ↔ _
  rw [decide_eq_true_iff]
  cases Nat.lt_or_ge n k.natAbs with
  | inl hn => exact a.lt_iff (j := n) (n := k.natAbs) h1 (by omega) (by omega)
  | inr hn => exact (a.lt_iff (j := k.natAbs) (n := n) (by omega) (by omega) hn).symm

/-! ### The identification respects the points and the reflection -/

theorem toZ_fin (m : Int) : toZ (thFin m) = ZBar.fin m := ZBar.ext fun k => by
  show decide (k < cl k.natAbs m) = decide (k < m)
  apply ZBar.bool_ext; rw [decide_eq_true_iff, decide_eq_true_iff, lt_cl_iff (by omega) (by omega)]

theorem toZ_Z : toZ thZ = ZBar.zb := ZBar.ext fun k => by
  show decide (k < thZ.t k.natAbs) = false
  exact decide_eq_false (show ¬ (k < -((k.natAbs : Int) + 1)) by omega)

theorem toZ_W : toZ thW = ZBar.om := ZBar.ext fun k => by
  show decide (k < thW.t k.natAbs) = true
  exact decide_eq_true (show k < (k.natAbs : Int) + 1 by omega)

theorem toZ_D (a : Thread) : toZ (thD a) = ZBar.D (toZ a) := ZBar.ext fun k => by
  show decide (k < -a.t k.natAbs) = !decide (-k - 1 < a.t (-k - 1).natAbs)
  have A := a.lt_iff (k := -k - 1) (j := k.natAbs) (n := k.natAbs + 1) (by omega) (by omega) (by omega)
  have B := a.lt_iff (k := -k - 1) (j := (-k - 1).natAbs) (n := k.natAbs + 1) (by omega) (by omega) (by omega)
  cases hd : decide (-k - 1 < a.t (-k - 1).natAbs) with
  | true =>
    have hP : -k - 1 < a.t k.natAbs := A.mp (B.mpr (of_decide_eq_true hd))
    exact decide_eq_false (show ¬ (k < -a.t k.natAbs) by omega)
  | false =>
    have hP : ¬ (-k - 1 < a.t k.natAbs) := fun h => by
      have := B.mp (A.mpr h); rw [decide_eq_true this] at hd; exact absurd hd (by decide)
    exact decide_eq_true (show k < -a.t k.natAbs by omega)

end Thread

end TDLean.Dual
