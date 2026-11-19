/-
  TDLean.PureReal.PHasseInst -- **H480: Hasse's bound for elliptic curves over small prime fields, kernel-checked
  instances, with no axioms at all** (move 12, sanity layer).

  For a prime `p` and `a, b < p` let `N` be the number of pairs `(x, y)` with `0 ≤ x, y < p` and
  `y² ≡ x³ + a·x + b (mod p)`, counted literally (`Hasse.affN`), and `#E = N + 1` (the point at infinity,
  `Hasse.ptN`). Hasse's theorem (the Riemann hypothesis for the curve) says `|#E − p − 1| ≤ 2√p`; here, with no
  square roots, `(#E − (p+1))² ≤ 4p` (`Hasse.HasseAt`, distance taken in `Nat`).

  * `Hasse.allBelow`, `Hasse.allBelow_sound`: a Boolean `∀ k < n` with soundness;
  * **`Hasse.hasseAll_sound`**: if the checker `hasseAll p` passes, the bound holds for every `a, b < p`
    (singular curves included: for them the bound holds too);
  * **instances `Hasse.hasse_p2` … `Hasse.hasse_p23`**: the bound for every Weierstrass equation
    `y² = x³ + ax + b` over `F_p` for the nine primes `p ≤ 23`, one kernel call per prime
    (the literal pair count costs about `p⁴` steps).

  These are INSTANCES: they say nothing about other primes. The general theorem is the target of move 12
  (Manin's proof; see `/home/dev/pureport/port308/move12_plan.md`). The Riemann hypothesis for ζ is open.

  Guards: `TDLean/Audit/PureRealWave580.lean` (every headline: "does not depend on any axioms").
-/

set_option autoImplicit false

namespace TDLean.PureReal

namespace Hasse

/-- `y² ≡ x³ + a·x + b (mod p)`. -/
def onCurve (p a b x y : Nat) : Bool := Nat.beq (y * y % p) ((x * x * x + a * x + b) % p)

/-- The number of `y < m` with `(x, y)` on the curve. -/
def countY (p a b x : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => countY p a b x m + cond (onCurve p a b x m) 1 0

/-- The number of pairs `(x, y)` with `x < m`, `y < p` on the curve. -/
def countXY (p a b : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => countXY p a b m + countY p a b m p

/-- **The affine point count** `N = #{(x, y) ∈ F_p² : y² = x³ + ax + b}`. -/
def affN (p a b : Nat) : Nat := countXY p a b p

/-- **The point count** `#E(F_p) = N + 1` (with the point at infinity). -/
def ptN (p a b : Nat) : Nat := affN p a b + 1

/-- `|m − n|` in `Nat`. -/
def dist (m n : Nat) : Nat := (m - n) + (n - m)

/-- **Hasse's bound at `(p, a, b)`**: `(#E − p − 1)² ≤ 4p`, i.e. `|a_p| ≤ 2√p` for `a_p = p + 1 − #E`. -/
def HasseAt (p a b : Nat) : Prop := dist (ptN p a b) (p + 1) * dist (ptN p a b) (p + 1) ≤ 4 * p

def hasseB (p a b : Nat) : Bool := Nat.ble (dist (ptN p a b) (p + 1) * dist (ptN p a b) (p + 1)) (4 * p)

theorem hasseB_sound {p a b : Nat} (h : hasseB p a b = true) : HasseAt p a b := Nat.le_of_ble_eq_true h

/-- A Boolean `∀ k < n, f k`. -/
def allBelow (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => allBelow f n && f n

theorem and_true_split {x y : Bool} (h : (x && y) = true) : x = true ∧ y = true :=
  match x, y, h with
  | true, true, _ => ⟨rfl, rfl⟩

theorem allBelow_sound (f : Nat → Bool) : ∀ (n : Nat), allBelow f n = true → ∀ k, k < n → f k = true
  | 0, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | n + 1, h, k, hk => by
    have h2 := and_true_split h
    cases Nat.lt_or_ge k n with
    | inl hl => exact allBelow_sound f n h2.1 k hl
    | inr hg =>
      have he : k = n := Nat.le_antisymm (Nat.le_of_lt_succ hk) hg
      rw [he]; exact h2.2

/-- **The checker**: Hasse's bound for every `a, b < p`. -/
def hasseAll (p : Nat) : Bool := allBelow (fun a => allBelow (fun b => hasseB p a b) p) p

/-- **Soundness**: a passing checker gives Hasse's bound for every Weierstrass equation over `F_p`. -/
theorem hasseAll_sound {p : Nat} (h : hasseAll p = true) : ∀ a b, a < p → b < p → HasseAt p a b :=
  fun a b ha hb => hasseB_sound (allBelow_sound _ p (allBelow_sound _ p h a ha) b hb)

/-! ## Instances -/

theorem chk2 : hasseAll 2 = true := by decide +kernel
theorem chk3 : hasseAll 3 = true := by decide +kernel
theorem chk5 : hasseAll 5 = true := by decide +kernel
theorem chk7 : hasseAll 7 = true := by decide +kernel
theorem chk11 : hasseAll 11 = true := by decide +kernel
theorem chk13 : hasseAll 13 = true := by decide +kernel
theorem chk17 : hasseAll 17 = true := by decide +kernel
theorem chk19 : hasseAll 19 = true := by decide +kernel
theorem chk23 : hasseAll 23 = true := by decide +kernel

/-- **Hasse over `F_2`**, every `a, b`. -/
theorem hasse_p2 : ∀ a b, a < 2 → b < 2 → HasseAt 2 a b := hasseAll_sound chk2
/-- **Hasse over `F_3`**, every `a, b`. -/
theorem hasse_p3 : ∀ a b, a < 3 → b < 3 → HasseAt 3 a b := hasseAll_sound chk3
/-- **Hasse over `F_5`**, every `a, b`. -/
theorem hasse_p5 : ∀ a b, a < 5 → b < 5 → HasseAt 5 a b := hasseAll_sound chk5
/-- **Hasse over `F_7`**, every `a, b`. -/
theorem hasse_p7 : ∀ a b, a < 7 → b < 7 → HasseAt 7 a b := hasseAll_sound chk7
/-- **Hasse over `F_11`**, every `a, b`. -/
theorem hasse_p11 : ∀ a b, a < 11 → b < 11 → HasseAt 11 a b := hasseAll_sound chk11
/-- **Hasse over `F_13`**, every `a, b`. -/
theorem hasse_p13 : ∀ a b, a < 13 → b < 13 → HasseAt 13 a b := hasseAll_sound chk13
/-- **Hasse over `F_17`**, every `a, b`. -/
theorem hasse_p17 : ∀ a b, a < 17 → b < 17 → HasseAt 17 a b := hasseAll_sound chk17
/-- **Hasse over `F_19`**, every `a, b`. -/
theorem hasse_p19 : ∀ a b, a < 19 → b < 19 → HasseAt 19 a b := hasseAll_sound chk19
/-- **Hasse over `F_23`**, every `a, b`. -/
theorem hasse_p23 : ∀ a b, a < 23 → b < 23 → HasseAt 23 a b := hasseAll_sound chk23

end Hasse

end TDLean.PureReal
