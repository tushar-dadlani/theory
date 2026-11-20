/-
  TDLean.Constructive.CxJgEDef -- **W1085: the derivatives of the truncated CNV kernel as polynomial lists** (move 15, P4).

  For `A > 0` put `X = A eᵗ`. Every derivative of one theta term `φ_A(t) = A² e^{(9/4)t − X} − (3/2) A e^{(5/4)t − X}`
  has the form `e^{t/4 − X}·p(X)` with a rational polynomial `p`: the term `A^d e^{(d + 1/4)t − X}` (`Cx.jeT`) has
  derivative `(d + 1/4) A^d e^{(d+1/4)t − X} − A^{d+1} e^{(d+1+1/4)t − X}`, so a coefficient list `p = [c₀, c₁, …]`
  (`Cx.jeS`, the sum `Σ cᵢ A^i e^{(i+1/4)t − X}`) is differentiated by `c′_d = (d + 1/4) c_d − c_{d−1}` (`Cx.jeD`).
  `φ_A` is the list `[0, −3/2, 1]` (`Cx.jeL0`), its `k`-th derivative `Cx.jePk k`, and the `k`-th derivative of the
  truncated kernel `P_M = Σ_{m≤M} φ_{A_m}` is **`Cx.jdP k M`** (a real function).

  Quadratic forms `Σ c·tˢ·P^{(i)}P^{(j)}` are lists `Cx.JeQ` (`Cx.jeG`), with the formal derivative `Cx.jeGD`;
  **`E_M = P_M P_M′ + t(P_M′² − P_M P_M″)`** is `Cx.jeE`, and **`Cx.JgE M₀`** says `E_M(t) ≥ 0` for `t ≥ 0`, `M ≥ M₀`.
  (`q_M = −P_M′/(tP_M)` has `q_M′ = E_M/(t²P_M²)`, so `JgE` is the monotonicity of `q_M`, i.e. log-concavity of
  `P_M(√s)`; this is the input to `Cx.JgLC`.)

  The Turán inequalities for the Taylor coefficients of `Ξ` are an unconditional family in the literature
  (Csordas–Norfolk–Varga 1986); they do not bear on RH, which is open. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxJgTurOne

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## One term and polynomial lists -/

/-- The exponent `d + 1/4`. -/
abbrev jeC (d : Nat) : Cx := jq + ofR (R.ofQ (mq d))

/-- **`A^d e^{(d + 1/4)t − A eᵗ}`** (as a complex number). -/
abbrev jeT (A : R) (d : Nat) (t : R) : Cx := ofR (R.pw A d) * eE (jeC d) (-(ofR A)) t

/-- **`Σᵢ cᵢ A^{d+i} e^{(d+i+1/4)t − A eᵗ}`** for the list `[c₀, c₁, …]` starting at degree `d`. -/
def jeS (A : R) : List Q → Nat → R → Cx
  | [], _, _ => ofR (R.ofQ 0)
  | c :: p, d, t => ofR (R.ofQ c) * jeT A d t + jeS A p (d + 1) t

/-- The derivative list from degree `d` on, `prev` the coefficient of degree `d − 1`:
  `c′_d = (d + 1/4) c_d − c_{d−1}`, and a last entry `−c_n`. -/
def jeD' : Q → Nat → List Q → List Q
  | prev, _, [] => [-prev]
  | prev, d, c :: p => ((invSucc 3 + mq d) * c + -prev) :: jeD' c (d + 1) p

/-- **The derivative of a polynomial list** (from degree `0`). -/
abbrev jeD (p : List Q) : List Q := jeD' 0 0 p

/-- **`φ_A = A² e^{(9/4)t − X} − (3/2)A e^{(5/4)t − X}`** as the list `[0, −3/2, 1]`. -/
def jeL0 : List Q := [0, -(1 + invSucc 1), 1]

/-- **The list of `φ_A^{(k)}`.** -/
def jePk : Nat → List Q
  | 0 => jeL0
  | k + 1 => jeD (jePk k)

/-- **`P_M^{(k)}(t) = Σ_{m≤M} φ_{A_m}^{(k)}(t)`**, `A_m = π(m+1)²`. -/
abbrev jdP (k M : Nat) (t : R) : R := (dsum (fun m => jeS (jmA m) (jePk k) 0 t) M).re

/-- Real Horner evaluation `c₀ + x(c₁ + x(c₂ + …))`. -/
def jePv : List Q → R → R
  | [], _ => R.ofQ 0
  | c :: p, x => R.ofQ c + x * jePv p x

/-- **`e^{−X} p(X)`** at `X = A_m eᵗ`. -/
abbrev jeH (p : List Q) (m : Nat) (t : R) : R := R.exp (-(jmA m * R.exp t)) * jePv p (jmA m * R.exp t)

/-- **`P̂_M^{(k)}(t) = Σ_{m≤M} e^{−X_m} p_k(X_m)`**, so that `P_M^{(k)}(t) = e^{t/4} P̂_M^{(k)}(t)`. -/
def jeQh (k : Nat) (t : R) : Nat → R
  | 0 => jeH (jePk k) 0 t
  | M + 1 => jeQh k t M + jeH (jePk k) (M + 1) t

/-! ## Quadratic forms in the derivatives -/

/-- Entries `(c, s, i, j)` mean `c·tˢ·P^{(i)}(t)·P^{(j)}(t)`. -/
abbrev JeQ := List (Q × Nat × Nat × Nat)

/-- **`Σ c·tˢ·P_M^{(i)}(t)·P_M^{(j)}(t)`.** -/
def jeG (M : Nat) (t : R) : JeQ → R
  | [] => R.ofQ 0
  | (c, s, i, j) :: L => R.ofQ c * (R.pw t s * (jdP i M t * jdP j M t)) + jeG M t L

/-- **The same form in the `P̂`** (`jeG M t L = e^{t/2}·jeGh M t L`). -/
def jeGh (M : Nat) (t : R) : JeQ → R
  | [] => R.ofQ 0
  | (c, s, i, j) :: L => R.ofQ c * (R.pw t s * (jeQh i t M * jeQh j t M)) + jeGh M t L

/-- The formal derivative of one entry. -/
def jeGD1 : Q × Nat × Nat × Nat → JeQ
  | (c, 0, i, j) => [(c, 0, i + 1, j), (c, 0, i, j + 1)]
  | (c, s + 1, i, j) => [(c * mq (s + 1), s, i, j), (c, s + 1, i + 1, j), (c, s + 1, i, j + 1)]

/-- **The formal derivative of a quadratic form.** -/
def jeGD : JeQ → JeQ
  | [] => []
  | e :: L => jeGD1 e ++ jeGD L

/-- Iterated formal derivative. -/
def jeGDn : Nat → JeQ → JeQ
  | 0, L => L
  | n + 1, L => jeGD (jeGDn n L)

/-- **`E = P P′ + t P′² − t P P″`.** -/
def jeE : JeQ := [(1, 0, 0, 1), (1, 1, 1, 1), (-1, 1, 0, 2)]

/-- **`E_M(t) ≥ 0` for all `t ≥ 0` and `M ≥ M₀`** (the monotonicity of `q_M = −P_M′/(tP_M)`). -/
def JgE (M0 : Nat) : Prop := ∀ M, M0 ≤ M → ∀ t : R, R.Le (R.ofQ 0) t → R.Le (R.ofQ 0) (jeG M t jeE)

end Cx

end TDLean.Constructive
