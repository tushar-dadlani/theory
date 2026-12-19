import TDLean.Constructive.CxPNTPi
import TDLean.Constructive.CxPsi1A
import TDLean.Constructive.CxMertens1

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
* `Statement4` — **pilot milestone**: the headline for `q = 4`. Route: `L(1, χ₄) ≥ 2/3` (alternating series),
  `−L′/L(s, χ₄) = Σ χ₄(n)Λ(n)n^{−s}` (`Cx.lamChi_logd_div`, W1367, proved), the pole of `ζ`, and
  `Σ_{p ≤ N} log p/p = log N + O(1)`.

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

/-- **Node (pilot).** The headline for `q = 4`, both classes `1` and `3`. -/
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

end TDLean.Goals.Dirichlet
