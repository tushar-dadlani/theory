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

* `Statement` — the headline. **Closed** (`Statement.proof`), via `Statement.of_paramChoice`.
  * `ParametricBound` — `|π(n+2) − Li(n+2)| ≤ rhs m r n` for all `4 ≤ m`, `1 ≤ r ≤ m/2`.
    **Closed** (`Cx.pi_li_sqrt`, W379; itself resting on W301–W378: the contour for `ψ₁`, the `1/log T`
    zero-free region, `ψ` from `ψ₁`, `θ` from `ψ`, partial summation).
  * `ParamChoice` — **closed** (`ParamChoice.proof`): `r = s + 2`, `m = 2s + 4`, `A = 1152 K_d + 3`,
    `N₀ = 2^{1200 K_d + 4}`, `C = 18192 K_E + 25`; the arithmetic is `nat_bound` (`2K ≤ log₂ N`, `4s ≤ log₂ N`,
    `(2s+5)³ ≤ 375 blen(N)²`, `blen(2N) ≤ blen N + 1`), proved for abstract `K_d, K_E` (`choice_gen`) so the
    kernel never unfolds the astronomically large constants.

The import closure is 518 modules, none from Mathlib; every closed node is guarded `[propext, Quot.sound]`.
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

/-- The right-hand side of `Cx.pi_li_sqrt` at constants `K_d, K_E`, parameters `m, r` and `N = n + 2`. -/
def rhsG (Kd KE m r n : Nat) : R :=
  R.ofQ (mq 4) * (R.ofQ (mq (2 ^ (12 * Kd * (m + 1) ^ 2 + 1) * blen (2 ^ (12 * Kd * (m + 1) ^ 2 + 1))
      + 2 ^ (12 * Kd * (m + 1) ^ 2 + 1) + 1)) +
    (R.ofQ ⟨(((n + 2) * ((48 * KE + 2) * blen (2 * (n + 2)) ^ 2 + 48 * KE * (m + 1) ^ 3 + 1) : Nat) : Int),
      2 ^ r, Nat.two_pow_pos r⟩ + R.ofQ 1))

/-- `rhsG` at the constants `K_d = gKdU uP0`, `K_E = gKEU uP0` of the unconditional region. -/
def rhs (m r n : Nat) : R := rhsG (gKdU uP0) (gKEU uP0) m r n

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

/-! ## Closing `ParamChoice`: the arithmetic

With `L = ⌊log₂ N⌋`, `B = blen N = L + 1`, `D = 2^s`, the choice is `r = s + 2`, `m = 2s + 4`,
`A = 1152 K_d + 3`, `N₀ = 2^{1200 K_d + 4}`, `C = 18192 K_E + 25`. Every step is `Nat` arithmetic with the
astronomical constants `K_d, K_E` kept abstract (never unfolded). -/

/-- `2K ≤ L` for the threshold exponent `K = 12 K_d (2s+5)² + 1`. -/
theorem twoK_le {Kd s L : Nat} (hs : (1152 * Kd + 4) * s * s ≤ L) (hL0 : 1200 * Kd + 4 ≤ L) :
    2 * (12 * Kd * (2 * s + 5) ^ 2 + 1) ≤ L := by
  have e1 : 12 * Kd * (2 * s + 5) ^ 2 + 1 = 48 * (Kd * (s * s)) + 240 * (Kd * s) + 300 * Kd + 1 := by iring
  have e2 : (1152 * Kd + 4) * s * s = 1152 * (Kd * (s * s)) + 4 * (s * s) := by iring
  have h3 : Kd * s ≤ Kd * (s * s) := Nat.mul_le_mul_left Kd (Nat.le_mul_self s)
  omega

/-- `4s ≤ L`. -/
theorem fours_le {Kd s L : Nat} (hs : (1152 * Kd + 4) * s * s ≤ L) : 4 * s ≤ L := by
  have e2 : (1152 * Kd + 4) * s * s = 1152 * (Kd * (s * s)) + 4 * (s * s) := by iring
  have := Nat.le_mul_self s
  omega

/-- `(2s+5)³ ≤ 375 B²` when `s² ≤ L`, `B = L + 1`. -/
theorem cube_le {s L : Nat} (hs : s * s ≤ L) : (2 * s + 5) ^ 3 ≤ 375 * ((L + 1) * (L + 1)) := by
  have h1 : s + 1 ≤ L + 1 := by have := Nat.le_mul_self s; omega
  have h2 : (s + 1) * (s + 1) ≤ 3 * (L + 1) := by
    have e : (s + 1) * (s + 1) = s * s + 2 * s + 1 := by iring
    have := Nat.le_mul_self s; omega
  have h3 : (s + 1) * (s + 1) * (s + 1) ≤ 3 * (L + 1) * (L + 1) := Nat.mul_le_mul h2 h1
  have e : (2 * s + 5) ^ 3 + 117 * (s * s * s) + 315 * (s * s) + 225 * s
      = 125 * ((s + 1) * (s + 1) * (s + 1)) := by iring
  have e2 : 3 * (L + 1) * (L + 1) = 3 * ((L + 1) * (L + 1)) := by iring
  omega

/-- `⌊log₂ 2^K⌋ = K`, choice-free (core `Nat.log2_two_pow` uses `Classical.choice`). -/
theorem log2_pow2 (K : Nat) : (2 ^ K).log2 = K := by
  have h0 : 2 ^ K ≠ 0 := by have := Nat.one_le_two_pow (n := K); omega
  have h1 : K ≤ (2 ^ K).log2 := (Nat.le_log2 h0).2 (Nat.le_refl _)
  have h2 : (2 ^ K).log2 < K + 1 :=
    (Nat.log2_lt h0).2 (by rw [Nat.pow_succ]; have := Nat.one_le_two_pow (n := K); omega)
  omega

/-- **The `Nat` core.** With `K = 12 K_d (2s+5)² + 1`:
  `(2^K·blen(2^K) + 2^K + 2)·4·2^s + N·W ≤ (18192 K_E + 25)·N·blen(N)²`,
  `W = (48 K_E + 2)·blen(2N)² + 48 K_E (2s+5)³ + 1`. -/
theorem nat_bound {Kd KE s N : Nat} (hN0 : 2 ^ (1200 * Kd + 4) ≤ N) (hs : (1152 * Kd + 4) * s * s ≤ N.log2) :
    (2 ^ (12 * Kd * (2 * s + 5) ^ 2 + 1) * blen (2 ^ (12 * Kd * (2 * s + 5) ^ 2 + 1))
        + 2 ^ (12 * Kd * (2 * s + 5) ^ 2 + 1) + 1 + 1) * (4 * 2 ^ s)
      + N * ((48 * KE + 2) * blen (2 * N) ^ 2 + 48 * KE * (2 * s + 5) ^ 3 + 1)
      ≤ (18192 * KE + 25) * N * blen N ^ 2 := by
  have hNz : N ≠ 0 := by have := Nat.one_le_two_pow (n := 1200 * Kd + 4); omega
  have hL0 : 1200 * Kd + 4 ≤ N.log2 := (Nat.le_log2 hNz).2 hN0
  have h2L : 2 ^ N.log2 ≤ N := Nat.log2_self_le hNz
  have hNL : N < 2 ^ (N.log2 + 1) := Nat.lt_log2_self
  have hb2 : blen (2 * N) ≤ N.log2 + 2 := by
    have : (2 * N).log2 < N.log2 + 2 := (Nat.log2_lt (by omega)).2 (by rw [Nat.pow_succ]; omega)
    unfold blen; omega
  have hK := twoK_le hs hL0
  have h4s := fours_le hs
  have hss : s * s ≤ N.log2 := by
    have e2 : (1152 * Kd + 4) * s * s = 1152 * (Kd * (s * s)) + 4 * (s * s) := by iring
    omega
  have hcube := cube_le hss
  unfold blen at *
  rw [log2_pow2]
  generalize 12 * Kd * (2 * s + 5) ^ 2 + 1 = K at hK
  generalize N.log2 = L at *
  -- the threshold term
  have hPD : 2 ^ K * 2 ^ s ≤ N := by
    rw [← Nat.pow_add]; exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) h2L
  have hP1 : 1 ≤ 2 ^ K := Nat.one_le_two_pow
  generalize 2 ^ K = P at hPD hP1
  generalize 2 ^ s = D at hPD
  have t1 : (P * (K + 1) + P + 1 + 1) * (4 * D) ≤ 16 * (N * ((L + 1) * (L + 1))) := by
    have a1 : P * (K + 1) + P + 1 + 1 ≤ (K + 4) * P := by
      have : (K + 4) * P = P * (K + 1) + 3 * P := by iring
      omega
    have a2 : (K + 4) * P * (4 * D) = 4 * (K + 4) * (P * D) := by iring
    have a3 : 4 * (K + 4) * (P * D) ≤ 4 * (K + 4) * N := Nat.mul_le_mul_left _ hPD
    have a4 : 4 * (K + 4) * N ≤ 16 * (L + 1) * N := Nat.mul_le_mul_right _ (by omega)
    have a5 : 16 * (L + 1) * N ≤ 16 * (N * ((L + 1) * (L + 1))) := by
      have : 16 * (N * ((L + 1) * (L + 1))) = 16 * (L + 1) * N * (L + 1) := by iring
      rw [this]; exact Nat.le_mul_of_pos_right _ (by omega)
    exact Nat.le_trans (Nat.mul_le_mul_right _ a1) (by rw [a2]; omega)
  -- the main term
  generalize hBq : (L + 1) * (L + 1) = Bq at t1 hcube
  have w1 : (L + 1 + 1) ^ 2 ≤ 4 * Bq := by
    have : (L + 1 + 1) ^ 2 + 3 * L * L + 4 * L = 4 * ((L + 1) * (L + 1)) := by iring
    omega
  have w2 : ((2 * N).log2 + 1) ^ 2 ≤ (L + 1 + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have w3 : (48 * KE + 2) * ((2 * N).log2 + 1) ^ 2 ≤ (48 * KE + 2) * (4 * Bq) :=
    Nat.mul_le_mul_left _ (Nat.le_trans w2 w1)
  have w4 : 48 * KE * (2 * s + 5) ^ 3 ≤ 48 * KE * (375 * Bq) := Nat.mul_le_mul_left _ hcube
  have w5 : 1 ≤ Bq := by rw [← hBq]; exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hW : (48 * KE + 2) * ((2 * N).log2 + 1) ^ 2 + 48 * KE * (2 * s + 5) ^ 3 + 1 ≤ (18192 * KE + 9) * Bq := by
    have e1 : (48 * KE + 2) * (4 * Bq) = 192 * (KE * Bq) + 8 * Bq := by iring
    have e2 : 48 * KE * (375 * Bq) = 18000 * (KE * Bq) := by iring
    have e3 : (18192 * KE + 9) * Bq = 18192 * (KE * Bq) + 9 * Bq := by iring
    omega
  have hNW := Nat.mul_le_mul_left N hW
  have e4 : N * ((18192 * KE + 9) * Bq) = 18192 * (KE * (N * Bq)) + 9 * (N * Bq) := by iring
  have e5 : (18192 * KE + 25) * N * (L + 1) ^ 2 = 18192 * (KE * (N * Bq)) + 25 * (N * Bq) := by
    rw [← hBq]; iring
  omega

/-- `a·(b + (c + d))` collapses to one rational. -/
theorem collapse (a b c d : Q) :
    R.Eqv (R.ofQ a * (R.ofQ b + (R.ofQ c + R.ofQ d))) (R.ofQ (a * (b + (c + d)))) :=
  RE.eqv [] (e1 := .mul (.const a) (.add (.const b) (.add (.const c) (.const d))))
    (e2 := .const (a * (b + (c + d)))) fun _ => Q.eqv_refl _

/-- The parameter choice for abstract constants (kept abstract so the kernel never unfolds them). -/
theorem choice_gen {Kd KE n s : Nat} (hN : 2 ^ (1200 * Kd + 4) ≤ n + 2)
    (hs : (1152 * Kd + 3 + 1) * s * s ≤ (n + 2).log2) :
    R.Le (rhsG Kd KE (2 * s + 4) (s + 2) n) (R.ofQ (errQ (18192 * KE + 25) (n + 2) s)) := by
  rw [show 1152 * Kd + 3 + 1 = 1152 * Kd + 4 by omega] at hs
  have hb := nat_bound (KE := KE) hN hs
  unfold rhsG
  refine R.le_trans (R.le_of_eqv (collapse _ _ _ _)) (R.ofQ_le ?_)
  have e5 : 2 * s + 4 + 1 = 2 * s + 5 := rfl
  rw [e5]
  unfold Q.Le errQ
  simp only [mul_num, mul_den, add_num, add_den, mq, ofInt, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]
  rw [show 2 ^ (s + 2) = 4 * 2 ^ s by rw [Nat.pow_succ, Nat.pow_succ]; omega]
  generalize 2 ^ (12 * Kd * (2 * s + 5) ^ 2 + 1) * blen (2 ^ (12 * Kd * (2 * s + 5) ^ 2 + 1)) +
    2 ^ (12 * Kd * (2 * s + 5) ^ 2 + 1) + 1 = M1 at hb ⊢
  generalize (n + 2) * ((48 * KE + 2) * blen (2 * (n + 2)) ^ 2 + 48 * KE * (2 * s + 5) ^ 3 + 1) = W at hb ⊢
  generalize (18192 * KE + 25) * (n + 2) * blen (n + 2) ^ 2 = Cn at hb ⊢
  generalize 2 ^ s = D at hb ⊢
  have key : 4 * (M1 * (4 * D * 1) + (W * 1 + 1 * (4 * D)) * 1) * D ≤ Cn * (1 * (1 * (4 * D * 1))) := by
    have h := Nat.mul_le_mul_right (4 * D) hb
    have e1 : 4 * (M1 * (4 * D * 1) + (W * 1 + 1 * (4 * D)) * 1) * D = ((M1 + 1) * (4 * D) + W) * (4 * D) := by iring
    have e2 : Cn * (1 * (1 * (4 * D * 1))) = Cn * (4 * D) := by iring
    rw [e1, e2]; exact h
  exact_mod_cast key



/-- **`ParamChoice`, closed.** `r = s + 2`, `m = 2s + 4`, `A = 1152 K_d + 3`, `N₀ = 2^{1200 K_d + 4}`,
  `C = 18192 K_E + 25`. -/
theorem ParamChoice.proof : ParamChoice :=
  ⟨18192 * gKEU uP0 + 25, 1152 * gKdU uP0 + 3, 2 ^ (1200 * gKdU uP0 + 4),
    Nat.le_trans (by decide : 2 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) (Nat.le_add_left 4 _)),
    fun _ s hN hs => ⟨2 * s + 4, s + 2, Nat.le_add_left 4 _, Nat.le_add_left 1 _,
      Nat.le_of_eq (by rw [Nat.mul_add]), choice_gen hN hs⟩⟩

/-! ## Axiom guards (no `Classical.choice`) -/

/-- info: 'TDLean.Goals.PNT.ParametricBound.proof' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ParametricBound.proof

/-- info: 'TDLean.Goals.PNT.Statement.of_paramChoice' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Statement.of_paramChoice

/-- info: 'TDLean.Goals.PNT.ParamChoice.proof' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ParamChoice.proof

/-- info: 'TDLean.Goals.PNT.log2_pow2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms log2_pow2

/-- **The goal, closed.** -/
theorem Statement.proof : Statement := Statement.of_paramChoice ParamChoice.proof

/-- info: 'TDLean.Goals.PNT.Statement.proof' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Statement.proof

end TDLean.Goals.PNT
