import TDLean.Constructive.CxPiLi

/-!
# Goal: the constructive prime number theorem with an explicit error term

**Headline (`Goals.PNT.Statement`).** There are explicit `C A N₀` with

  `|π(N) − Li(N)| ≤ C · N · blen(N)² / 2^s`   for every `N ≥ N₀` and every `s` with `(A+1)·s² ≤ ⌊log₂ N⌋`,

i.e. `π(N) = Li(N) + O(N · exp(−c √log N))` (de la Vallée Poussin), stated in `N` alone.
Here `Li(N) = Σ_{2 ≤ k ≤ N} 1/log k` (`Cx.liS`; within `1/log 2` of `∫₂^N dt/log t`), `π`, `log` and the
reals are those of `TDLean.Constructive` (no `Classical.choice`, no Mathlib).

## Goal tree

Convention: a node is a `def … : Prop`; it is **closed** when a `theorem <node>.proof` exists in this file,
**open** otherwise. `scripts/goals_status.py` reports the tree.

* `Statement` — the headline. **Closed from `ParamChoice`** by `Statement.of_paramChoice`.
  * `ParametricBound` — `|π(n+2) − Li(n+2)| ≤ rhs m r n` for all `4 ≤ m`, `1 ≤ r ≤ m/2`.
    **Closed** (`Cx.pi_li_sqrt`, W379; itself resting on W301–W378: the contour for `ψ₁`, the `1/log T`
    zero-free region, `ψ` from `ψ₁`, `θ` from `ψ`, partial summation).
  * `ParamChoice` — **open**: for `N ≥ N₀` a choice `m ≍ √log N`, `r = ⌊m/2⌋` with `rhs m r (N−2)` below the
    headline error. Pure `Nat`/`Q` arithmetic; its leaves:
    * the threshold term `2^{K}·blen(2^{K})`, `K = 12 K_d (m+1)² + 1`, is `≤ N / 2^r` (needs `2K ≤ log₂ N`);
    * `blen(2N) ≤ blen N + 1` and `(m+1)³ ≤ blen(N)²`;
    * `r ≥ s` whenever `(A+1)·s² ≤ ⌊log₂ N⌋`, for `A ≍ 24 K_d`.
-/

namespace TDLean.Goals.PNT

open TDLean.Constructive TDLean.Constructive.Cx Q

/-- The headline error `C·N·blen(N)² / 2^s` (used with `(A+1)·s² ≤ ⌊log₂ N⌋`, so `2^s ≍ exp(c√log N)`). -/
def errQ (C N s : Nat) : Q :=
  ⟨((C * N * blen N ^ 2 : Nat) : Int), 2 ^ s, Nat.two_pow_pos _⟩

/-- **The goal.** `π(N) = Li(N) + O(N·exp(−c√log N))` with explicit constants, in `N` alone. -/
def Statement : Prop :=
  ∃ C A N₀ : Nat, ∀ N s, N₀ ≤ N → (A + 1) * s * s ≤ N.log2 →
    R.Le (R.abs (piR N + -liS N)) (R.ofQ (errQ C N s))

/-- The right-hand side of `Cx.pi_li_sqrt` at parameters `m, r` and `N = n + 2`. -/
def rhs (m r n : Nat) : R :=
  R.ofQ (mq 4) * (R.ofQ (mq (2 ^ (12 * gKdU uP0 * (m + 1) ^ 2 + 1) * blen (2 ^ (12 * gKdU uP0 * (m + 1) ^ 2 + 1))
      + 2 ^ (12 * gKdU uP0 * (m + 1) ^ 2 + 1) + 1)) +
    (R.ofQ ⟨(((n + 2) * ((48 * gKEU uP0 + 2) * blen (2 * (n + 2)) ^ 2 + 48 * gKEU uP0 * (m + 1) ^ 3 + 1) : Nat) : Int),
      2 ^ r, Nat.two_pow_pos r⟩ + R.ofQ 1))

/-- **Node (closed).** The bound at free parameters `m, r`. -/
def ParametricBound : Prop :=
  ∀ m r n : Nat, 4 ≤ m → 1 ≤ r → 2 * r ≤ m → R.Le (R.abs (piR (n + 2) + -liS (n + 2))) (rhs m r n)

theorem ParametricBound.proof : ParametricBound := fun _ _ _ hm hr1 hr => pi_li_sqrt hm hr1 hr

/-- **Node (open).** Choosing `m, r` from `N` so that the parametric bound is below the headline error. -/
def ParamChoice : Prop :=
  ∃ C A N₀ : Nat, 2 ≤ N₀ ∧ ∀ n s, N₀ ≤ n + 2 → (A + 1) * s * s ≤ (n + 2).log2 →
    ∃ m r : Nat, 4 ≤ m ∧ 1 ≤ r ∧ 2 * r ≤ m ∧ R.Le (rhs m r n) (R.ofQ (errQ C (n + 2) s))

/-- **Edge (closed).** The headline follows from the parameter choice. -/
theorem Statement.of_paramChoice (h : ParamChoice) : Statement := by
  obtain ⟨C, A, N₀, h2, hc⟩ := h
  refine ⟨C, A, N₀, fun N s hN hs => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  obtain ⟨m, r, hm, hr1, hr, hle⟩ := hc n s hN hs
  exact R.le_trans (ParametricBound.proof m r n hm hr1 hr) hle

/-! ## Axiom guards (no `Classical.choice`) -/

/-- info: 'TDLean.Goals.PNT.ParametricBound.proof' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ParametricBound.proof

/-- info: 'TDLean.Goals.PNT.Statement.of_paramChoice' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Statement.of_paramChoice

end TDLean.Goals.PNT
