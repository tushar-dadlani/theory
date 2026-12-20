import TDLean.Constructive.CxPNTPi
import TDLean.Constructive.CxPsi1A
import TDLean.Constructive.CxMertens1
import TDLean.Constructive.CxD4Main

/-!
# Goal: Dirichlet's theorem, constructively and with a count

**Headline (`Goals.Dirichlet.Statement`).** For `q ≥ 1` and `gcd(a, q) = 1` there is an explicit `C` with

  `Σ_{p ≤ N, p ≡ a (mod q)} log p / p  ≥  log N / q − C`   for every `N`,

so the primes `≡ a (mod q)` are infinite, with a count (the classical form has `1/φ(q)`; `1/q` is weaker and
still diverges). Primes, `log` and the reals are those of `TDLean.Constructive` (no `Classical.choice`, no
Mathlib).

## Goal tree

Convention as in `Goals/PNT.lean`: a node is a `def … : Prop`, closed by `theorem <node>.proof`, reduced to a
child by `theorem <node>.of_<child>`. `lean/scripts/goals_status.py` reports the tree.

Stated here:
* `Statement` — the headline.
* `Infinitude` — `∀ M, ∃ p > M` prime with `p ≡ a (mod q)`; to be closed by an edge from `Statement`
  (bounded search over `(M, N]`, `N` from the divergence of `log N / q − C`).
* `Statement4` — **closed** (`Statement4.proof`, `C = 5`, from `Cx.d4dirichlet`): the headline for `q = 4`,
  both classes, with `1/4` in place of `1/φ(4) = 1/2`. Elementary, with no value `L(1, χ₄)`:
  `Σ_{n ≤ N} χ₄(n) log n/n = Σ_{p,k} χ₄(p^{k+1}) log p/p^{k+1} · T(⌊N/p^{k+1}⌋)` (`Cx.d4expand`,
  `T(M) = Σ_{m ≤ M} χ₄(m)/m`), the left side in `[−1, 1]` (alternating, `Cx.d4L_bounds`), prime powers
  `≤ 3` (`Cx.d4errp`), and **`2/3 ≤ T(M) ≤ 1`** (`Cx.d4T_bounds`) give `(2/3)S₃ ≤ S₁ + 4` and
  `(2/3)S₁ ≤ S₃ + 4`; with `MertensFirst`, `S_r ≥ log N/4 − 5`.

* `MertensFirst` — **closed** (`MertensFirst.proof`, `Cx.mertens1`): `|Σ_{p ≤ N} log p / p − log N| ≤ 4` for
  `N ≥ 1`, elementary through `log N! = Σ_p V_p(N) log p` (Legendre), `N log N − N ≤ log N! ≤ N log N`,
  `θ(N) ≤ 4N` and `Σ log n/(n(n−1)) ≤ 3`.

To be stated once their definitions are settled (design decisions, in order):
* `CharGroup q` — the characters mod `q` as data (values in `Cx` on roots of unity) and orthogonality
  `Σ_χ χ̄(a) χ(n) = φ(q)·[n ≡ a]`. Absent: only real tables mod 3, 4, 5, 7, 8 exist (`Cx.chi4_char`, …).
* `LOneApart q` — `|L(1, χ)| ≥ c_q > 0` for every non-principal `χ`, with `c_q` explicit; real `χ` via
  `χ ∗ 1 ≥ 0`, complex `χ` via the product over all characters. The analytic `L(s, χ)` (continuation,
  Euler product, growth) is proved (`Cx.lchL`, `Cx.lchChar_euler`, W1330–1334).
* `MertensChi` — `|Σ_{p ≤ N} χ(p) log p / p| ≤ B_χ` from `LOneApart`.
* edge `Statement.of_…` — orthogonality combines `MertensFirst` and `MertensChi`.
-/

namespace TDLean.Goals.Dirichlet

open TDLean.Constructive TDLean.Constructive.Cx Q

/-- The term `log p / p` at `n = d + 1` if `n` is a prime `≡ a (mod q)`, else `0`. -/
def mertTerm (q a d : Nat) : R :=
  if isPrimeB (d + 1) && ((d + 1) % q == a % q) then R.lg (d + 1) * R.ofQ (invSucc d) else R.ofQ 0

/-- `Σ_{p ≤ N+1, p ≡ a (mod q)} log p / p`. -/
def mertAP (q a N : Nat) : R := rs (mertTerm q a) N

/-- **The goal.** Dirichlet's theorem with a count: `Σ_{p ≤ N+1, p ≡ a} log p/p ≥ log(N+1)/q − C`. -/
def Statement : Prop :=
  ∀ q a : Nat, 1 ≤ q → Nat.gcd a q = 1 → ∃ C : Nat, ∀ N : Nat,
    R.Le (R.lg (N + 1) * R.ofQ (invSucc (q - 1)) + -R.ofQ (mq C)) (mertAP q a N)

/-- **Node.** Infinitely many primes in every coprime class, as a constructive search statement. -/
def Infinitude : Prop :=
  ∀ q a : Nat, 1 ≤ q → Nat.gcd a q = 1 → ∀ M : Nat, ∃ p : Nat, M < p ∧ isPrimeB p = true ∧ p % q = a % q

/-- **Node (closed).** The headline for `q = 4`, both classes `1` and `3`. -/
def Statement4 : Prop :=
  ∀ a : Nat, a % 2 = 1 → ∃ C : Nat, ∀ N : Nat,
    R.Le (R.lg (N + 1) * R.ofQ (invSucc 3) + -R.ofQ (mq C)) (mertAP 4 a N)

/-- **Node (closed).** Mertens' first theorem: `log N − 4 ≤ Σ_{p ≤ N} log p / p ≤ log N + 4`, `N = M + 1`
  (`Cx.mrtS N = Σ_{p ≤ N} [p prime] log p · 1/p`). -/
def MertensFirst : Prop :=
  ∀ M : Nat, R.Le (R.lg (M + 1) + -R.ofQ (mq 4)) (mrtS (M + 1)) ∧ R.Le (mrtS (M + 1)) (R.lg (M + 1) + R.ofQ (mq 4))

theorem MertensFirst.proof : MertensFirst := mertens1

/-- info: 'TDLean.Goals.Dirichlet.MertensFirst.proof' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms MertensFirst.proof

/-! ### `Statement4` from `Cx.d4dirichlet` -/

theorem d4term_eq (r a : Nat) (ha : a % 4 = r) (p : Nat) (hp : 1 ≤ p) :
    R.Eqv (R.ofQ (mq (ind (isPrimeB p) * ind (decide (p % 4 = r))) * invSucc (p - 1)) * R.lg p) (mertTerm 4 a (p - 1)) := by
  unfold mertTerm
  rw [show p - 1 + 1 = p by omega]
  cases hpr : isPrimeB p with
  | false =>
    show R.Eqv (R.ofQ (mq (0 * ind (decide (p % 4 = r))) * invSucc (p - 1)) * R.lg p) (R.ofQ 0)
    exact RE.eqv [R.lg p] (e1 := .mul (.const (mq (0 * ind (decide (p % 4 = r))) * invSucc (p - 1))) (.var 0)) (e2 := .const 0)
      fun v => by
        simp only [RE.ev]; unfold Q.Eqv
        simp only [mul_num, mul_den, mq, ofInt, invSucc, Nat.zero_mul, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
          show (0 : Q).den = 1 from rfl, Int.natCast_zero, Int.zero_mul, Int.mul_zero]
  | true =>
    by_cases h : p % 4 = r
    · have hb : (p % 4 == a % 4) = true := decide_eq_true (h.trans ha.symm)
      rw [decide_eq_true h, hb]
      show R.Eqv (R.ofQ (mq (1 * 1) * invSucc (p - 1)) * R.lg p) (R.lg p * R.ofQ (invSucc (p - 1)))
      exact RE.eqv [R.lg p] (e1 := .mul (.const (mq (1 * 1) * invSucc (p - 1))) (.var 0))
        (e2 := .mul (.var 0) (.const (invSucc (p - 1)))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv
          simp only [mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, Int.natCast_one]; iring
    · have hb : (p % 4 == a % 4) = false := by rw [ha]; exact beq_eq_false_iff_ne.2 h
      rw [decide_eq_false h, hb]
      show R.Eqv (R.ofQ (mq (1 * 0) * invSucc (p - 1)) * R.lg p) (R.ofQ 0)
      exact RE.eqv [R.lg p] (e1 := .mul (.const (mq (1 * 0) * invSucc (p - 1))) (.var 0)) (e2 := .const 0)
        fun v => by
          simp only [RE.ev]; unfold Q.Eqv
          simp only [mul_num, mul_den, mq, ofInt, invSucc, Nat.mul_zero, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
            show (0 : Q).den = 1 from rfl, Int.natCast_zero, Int.zero_mul, Int.mul_zero]

/-- `S_r(N+1) = mertAP 4 a N` for `a ≡ r (mod 4)`. -/
theorem d4bridge (r a : Nat) (ha : a % 4 = r) : ∀ N, R.Eqv (d4S r (N + 1)) (mertAP 4 a N)
  | 0 => by
    show R.Eqv ((R.ofQ 0 + R.ofQ (mq (ind (isPrimeB 0) * ind (decide (0 % 4 = r))) * invSucc (0 - 1)) * R.lg 0) +
      R.ofQ (mq (ind (isPrimeB 1) * ind (decide (1 % 4 = r))) * invSucc (1 - 1)) * R.lg 1) (mertTerm 4 a 0)
    refine R.eqv_trans ?_ (d4term_eq r a ha 1 (Nat.le_refl 1))
    have h0 : isPrimeB 0 = false := by decide
    rw [h0]
    exact RE.eqv [R.lg 0, R.ofQ (mq (ind (isPrimeB 1) * ind (decide (1 % 4 = r))) * invSucc (1 - 1)) * R.lg 1]
      (e1 := .add (.add (.const 0) (.mul (.const (mq (ind false * ind (decide (0 % 4 = r))) * invSucc (0 - 1))) (.var 0))) (.var 1))
      (e2 := .var 1) fun v => by
        simp only [RE.ev]; unfold Q.Eqv
        simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc, show ind false = 0 from rfl, Nat.zero_mul,
          Int.natCast_mul, Int.natCast_add, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring
  | N + 1 => by
    have ih := d4bridge r a ha N
    show R.Eqv (d4S r (N + 1) + R.ofQ (mq (ind (isPrimeB (N + 2)) * ind (decide ((N + 2) % 4 = r))) * invSucc (N + 2 - 1)) *
      R.lg (N + 2)) (mertAP 4 a N + mertTerm 4 a (N + 1))
    exact R.add_respects ih (d4term_eq r a ha (N + 2) (by omega))

/-- **`Statement4` is proved**, with `C = 5`. -/
theorem Statement4.proof : Statement4 := fun a ha => ⟨5, fun N => by
  obtain ⟨d1, d3⟩ := d4dirichlet N
  by_cases h : a % 4 = 1
  · exact R.le_of_le_of_eqv d1 (d4bridge 1 a h N)
  · exact R.le_of_le_of_eqv d3 (d4bridge 3 a (by omega) N)⟩

/-- info: 'TDLean.Goals.Dirichlet.Statement4.proof' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Statement4.proof

end TDLean.Goals.Dirichlet
