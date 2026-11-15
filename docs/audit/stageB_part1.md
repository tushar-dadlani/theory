# Stage B, part 1: fidelity of the foundational definitions

Date 2026-11-15, commit `3bd5cca`. Plan: `docs/audit_plan.md`, stage B. Scope: Q, R (order, apartness), Cx (norm),
exp, log, π (with sin/cos), Γ (with ψ = Γ′/Γ), in the Constructive tower (`C/` = `lean/TDLean/Constructive/`) and the
PureReal tower (`P/` = `lean/TDLean/PureReal/`), and the bridges between them.

Method: read the source; axiom sets from the proof database (`lean/.lake/proofdb/proofdb.sqlite`, query script over
`decls`); numerical checks with mpmath 25 digits. No build, no Lean run. The Riemann hypothesis is open; nothing
here bears on it.

Axiom notation: **PQ** = `[propext, Quot.sound]`, **none** = no axioms. Every Constructive name below is PQ (or none
for bare structures/Prop definitions), every PureReal name is none, every bridge name is PQ. No `Classical.choice`
anywhere in what was checked.

Verdict in one line: **every definition checked means the classical object, with the classical equality and order;
no defect found.** The risks are in scope and in what is *not* proved or *not* bridged (list at the end).

---

## 1. Q, the rationals

**(a)** ℚ.

**(b)** `C/Rat.lean`:
```lean
structure Q where  num : Int; den : Nat; den_pos : 0 < den
def Eqv (a b : Q) : Prop := a.num * b.den = b.num * a.den
def Le  (a b : Q) : Prop := a.num * b.den ≤ b.num * a.den
def Lt  (a b : Q) : Prop := a.num * b.den < b.num * a.den
instance (a b : Q) : Decidable (Eqv a b) := Int.decEq _ _      -- likewise Le, Lt
def add a b := ⟨a.num*b.den + b.num*a.den, a.den*b.den, _⟩;  mul a b := ⟨a.num*b.num, a.den*b.den, _⟩
def abs a := ⟨(a.num.natAbs : Int), a.den, _⟩;  def inv (a : Q) (h : 0 < a.num) : Q := ⟨a.den, a.num.toNat, _⟩
```
`P/Rat.lean`: the same fields over the axiom-free integers `Z` (`P/Int.lean`: `structure Z where p n : Nat`, read
`p − n`, `Z.Eqv a b := a.p + b.n = b.p + a.n`), denominator `den : Z` with `Z.Lt 0 den`; `Eqv/Le/Lt` are the same
cross-multiplications in `Z`, decidable through `Nat.decEq/decLe/decLt`.

**(c)** `Q.eqv_trans`, `Q.le_trans` (propext), `Q.le_of_forall_le_add_frac` (Archimedean property with computed
witness, PQ); ring laws `add_comm … mul_add` up to `Eqv`, `add_respects`, `mul_respects`. PureReal: `eqv_trans'` etc.,
none. Bridge: `PureBridge.qeqv_iff`, `qle_iff` (`UncountableBridge.qlt_iff`): equality, ≤, < are *the same relation*
under `toQ`; `toQ_add/mul/neg/abs`, `toQ_ofQ` (all PQ).

**(d)** Classical: `num/den` with `den > 0`; cross-multiplication by positive denominators is exactly equality/order of
the fractions. The two towers agree by the bridge (iff, not just one direction).

**(e)** Not normalised; equality is the setoid `Eqv`, never `=` (no quotient). Any statement with `=` on `Q` would be
about representatives; a grep of `theorem … ) = R.|Cx.|ofR` over both towers found none on Q/R/Cx except
`R.bound_neg` (a `Nat` equation about representatives, harmless). Lean core `Rat` is avoided because its
multiplication uses choice (documented). No risk.

## 2. R, the reals

**(a)** ℝ as Bishop reals: regular Cauchy sequences of rationals.

**(b)** `C/Real.lean`, `C/Order.lean`, `C/Deriv.lean`:
```lean
structure R where
  seq : Nat → Q
  reg : ∀ m n, Le (abs (seq m - seq n)) (invSucc m + invSucc n)          -- |x_m − x_n| ≤ 1/(m+1) + 1/(n+1)
def Eqv (x y : R) : Prop := ∀ n, Le (abs (x.seq n - y.seq n)) (invSucc n + invSucc n)   -- ≤ 2/(n+1)
def Le (x y : R) : Prop := ∀ n, Q.Le (x.seq n) (y.seq n + (invSucc n + invSucc n))
structure Lt (x y : R) where  n : Nat;  witness : Q.Lt (x.seq n + (invSucc n + invSucc n)) (y.seq n)
def Apart (x y : R) : Type := Lt x y ⊕ Lt y x
structure R.Pos (x : R) where  n : Nat;  witness : Lt (invSucc n) (x.seq n)        -- x_n > 1/(n+1)
structure R.PosBound (x : R) where  K c : Nat;  bound : ∀ m, K ≤ m → Le (invSucc c) (x.seq m)
def bound (x : R) : Nat := ((x.seq 0).num.natAbs + (x.seq 0).den - 1) / (x.seq 0).den + 2   -- ⌈|x₀|⌉ + 2
def add x y := seq n ↦ x(2n+1) + y(2n+1);   mul x y := seq n ↦ x(k)·y(k), k = 2B(n+1) − 1, B = bound x + bound y
def R.inv (x : R) (hx : R.PosBound x) : R   -- reads x at K + (c+1)²(n+1)
def R.abs (x : R) : R := ⟨fun n => Q.abs (x.seq n), _⟩
```
`P/Real.lean`, `P/Order.lean`: identical `R`, `Eqv`, `Le`, `Lt`, `Apart`, `Pos`, `PosBound`, `abs`; documented
changes only in indices/bounds to avoid `Nat` subtraction/division: `bound x = |num x₀| + 2` (valid since den ≥ 1),
product read at `2B(n+1)`, positivity threshold `2q(n+1)`.

**(c)** Constructive (all PQ): `R.eqv_trans` (Bishop's argument), `add_respects`, `mul_respects`, `bound_spec`
(`|x_n| ≤ bound x` for all n), `R.eqv_of_eventually` (Bishop's criterion), `R.mul_inv` (`x·(1/x) = 1`),
`R.le_trans`, `R.le_antisymm` (≤ both ways ⇒ Eqv), `R.le_of_lt`, `R.apart_not_eqv`, `R.Lt.cotrans`
(cotransitivity, computed), `R.Pos.toPosBound`, `R.le_of_not_lt` (¬(y<x) ⇒ x≤y). PureReal: the same names, none
(`R.mul_respects`, `R.mul_inv`, `R.Lt.cotrans` checked). Bridge: `PureBridge.toR`, `ofR`, `toR_ofR`, `ofR_toR`
(mutually inverse up to Eqv), `eqv_iffR`, `le_iffR` (same relations), `lt_toR`, `apart_toR`, `toR_add`, `toR_mul`,
`toR_neg`, `toR_abs`, `toR_ofQ` (PQ).

**(d)** Classical meaning, checked by hand: a regular sequence has a limit x with `|x_n − x| ≤ 1/(n+1)`. Then
- `Eqv`: `|x_n − y_n| ≤ 2/(n+1)` ∀n ⇔ lim x = lim y (⇐: each term within 1/(n+1) of the common limit). Bishop's
  definition.
- `Le`: `x_n ≤ y_n + 2/(n+1)` ∀n ⇔ x ≤ y (⇒ by limits; ⇐ since x_n ≤ x + 1/(n+1) ≤ y + 1/(n+1) ≤ y_n + 2/(n+1)).
- `Lt`: ∃N, `x_N + 2/(N+1) < y_N` ⇔ x < y (⇒: x ≤ x_N + 1/(N+1) < y_N − 1/(N+1) ≤ y; ⇐: take 4/(N+1) < y − x).
  Stored as data (a structure, not `∃`), which is stronger constructively, equivalent classically.
- `Pos`: `x_n > 1/(n+1)` for some n ⇔ x > 0 (same argument). `PosBound` (`x_m ≥ 1/(c+1)` for m ≥ K) ⇔ x > 0
  classically; `Pos ⇒ PosBound` is proved, the converse is immediate classically.
- `Apart` = `Lt x y ⊕ Lt y x` ⇔ x ≠ y classically; constructively the right notion for division.
- Regularity with `1/(m+1) + 1/(n+1)` is Bishop's `1/m + 1/n` shifted to start at 0. Standard.
The towers agree by the bridge (`eqv_iffR`, `le_iffR`, `lt_toR`, ring homomorphism).

**(e)**
- Equality is `Eqv`; every function must be shown to respect it. `R.bound` reads `x.seq 0` and is **not**
  `Eqv`-invariant; every definition indexed by `bound` (mul, exp, sin, cos, log, …) therefore needs a `_respects`
  lemma. Present for the core: `mul_respects`, `R.exp_respects`, `R.log_respects` (both towers), `cis_respects`,
  `Cx.Gam_resp` (both towers, also across the witnesses `j, S`). Stage C should confirm each *cited* definition of
  the RH chain has one.
- `Le` is a `Prop` with no data; `Lt`, `Pos`, `PosBound`, `Apart` are `Type`s (data). Hypotheses written `¬ Lt …`
  mean `Lt … → False`; correct (`R.le_of_not_lt`).
- No risk to classical meaning found.

## 3. Cx, the complex numbers, and the norm

**(a)** ℂ = ℝ², with `|z|` the Euclidean modulus classically.

**(b)** `C/Complex.lean`, `C/CxDeriv.lean`, `C/CxZero.lean`:
```lean
structure Cx where  re : R;  im : R
def Eqv (z w : Cx) : Prop := R.Eqv z.re w.re ∧ R.Eqv z.im w.im
instance : Mul Cx := ⟨fun z w => ⟨z.re * w.re + -(z.im * w.im), z.re * w.im + z.im * w.re⟩⟩
def conj (z : Cx) : Cx := ⟨z.re, -z.im⟩
def normSq (z : Cx) : R := z.re * z.re + z.im * z.im
def norm (z : Cx) : R := R.abs z.re + R.abs z.im                 -- ‖z‖ = |Re z| + |Im z|, the L1 norm
structure Apart0 (z : Cx) where …  -- a rate k with ‖z‖ ≥ 1/(k+1)
def inv (z : Cx) (a : Apart0 z) : Cx := ⟨z.re * R.inv (normSq z) _, -(z.im * R.inv (normSq z) _)⟩
def HasDerivOn (F G : Cx → Cx) (M : Nat) (ω : Nat → Nat) : Prop :=
  ∀ k z h, ‖z‖ ≤ M → ‖h‖ ≤ M → ‖h‖ ≤ 1/(ω k + 1) → ‖F(z+h) − F z − G z · h‖ ≤ ‖h‖/(k+1)
```
`P/Complex.lean`, `P/CDeriv.lean`: `structure C where re im : R`, same `Eqv`, ring operations, `conj`, `normSq`;
`def n1 (z : C) : R := R.abs z.re + R.abs z.im` (same L1 norm); apartness `CApart z := R.PosBound (normSq z)`
(a lower bound on `|z|²`) and `inv z h := conj z * ofR (R.inv (normSq z) h)`.

**(c)** `Cx.normSq_mul` (`|zw|² = |z|²|w|²`), `Cx.mul_conj` (`z z̄ = |z|²`), ring laws, `I_mul_I`, `Cx.norm_add_le`,
`Cx.norm_mul_le` (PQ); PureReal `C.mul_inv` (none). Classical inequalities `|z| ≤ ‖z‖ ≤ √2 |z|` are what make the
L1 norm equivalent; the repository has `normSq_le_norm_sq` (`|z|² ≤ ‖z‖²`, used in `CxDigammaBd`).

**(d)** Pairs of reals with componentwise equality: exactly ℂ. `Apart0` (Constructive, L1 norm ≥ 1/(k+1)) and
`CApart` (PureReal, `|z|²` ≥ 1/(c+1) eventually) are different but classically equivalent encodings of `z ≠ 0`.
**No bridge for Cx** exists (only `OneBridge.one_thread_Cx`, the number 1).

**(e)** **The norm is L1, not the modulus.** Consequences:
- Differentiability (`HasDerivOn`), continuity, boundedness: unaffected (norms equivalent within √2).
- "Balls" are L1 diamonds: `Ball`, `BallS`, `DBall` (`‖s‖ ≤ B`), the Γ/Stirling domains (`‖s‖ ≤ S`,
  `Z₀ ≤ ‖w‖`), `HasDerivDisk`. Classical, but a "disc of radius r" in a document is a diamond here unless stated.
- Numerical bounds: an upper bound on `‖·‖` is *stronger* than the same bound on `|·|`; a lower bound on `‖·‖`
  (e.g. `‖ξ‖ ≥ 1/(c+1)`, `Apart0`) is *weaker* by up to √2. Bounds stated with `normSq` are Euclidean (squared).
  Constants copied between the repository and the literature can be off by √2 in either direction.
- `HasDerivOn … M ω` quantifies over `‖z‖, ‖h‖ ≤ M`, so it evaluates `F` at points with `‖z+h‖` up to `2M`.
  Functions are total `Cx → Cx`; a clamped function is only "right" inside its domain. Fine for the definitions
  here (exp is entire); a stage-C check for clamped integrands (already in the plan).

## 4. exp, log, π (and sin, cos)

### exp
**(a)** eˣ on ℝ, eᶻ on ℂ.
**(b)** `C/Exp.lean`: `tm q k = q^k/k!` (recursive), `tay q K = Σ_{k≤K} tm q k`,
```lean
def R.exp (x : R) : R where seq n := tay (x.seq (expIdx (R.bound x) n)) (deg (R.bound x) n)
```
(degree `2M + log₂(A(2n+2)) + 1`, index `C(2n+2)`, `M = bound x`, with the tail bound `M^K/K!` and Lipschitz bound
proved). `C/Complex.lean`: `def exp (z : Cx) : Cx := ⟨R.exp z.re * R.cos z.im, R.exp z.re * R.sin z.im⟩`.
`P/Exp.lean`: same Taylor construction, degree `2M + A(2n+2)` (no `log₂`). `P/CTaylor.lean`:
`cexp w := ofR (R.exp w.re) * rot w.im`, `rot = cos + i sin`.
**(c)** `R.exp_respects`, `R.exp_zero`, `R.exp_add` (`exp(x+y) = exp x exp y`), `R.exp_one` (`exp 1 = e`, with
`e = Σ 1/t!` built separately in `C/E.lean`), `R.exp_hasDerivR` (`exp' = exp` at real points of `[−M, M]`; note
`R.exp_hasDeriv` is the weaker *rational-point* notion `R.HasDerivOn`), `Cx.exp_add`, `Cx.exp_hasDeriv`
(`exp' = exp` on ℂ), `Cx.exp_I_pi_add_one` (`e^{iπ} + 1 = 0`) — all PQ. PureReal `R.exp_add`, `R.exp_hasDerivR`,
none. **Bridge**: `PureBridge.toR_exp`, `ofR_exp`, `toR_e` (PQ): proved by uniqueness of normalised multiplicative
flows (`Factor.MulFlow.eq_exp`), a genuine identification, not a coincidence of code.
**(d)** exp with `exp(x+y)=exp x exp y`, `exp' = exp`, `exp 0 = 1` is uniquely the classical exponential. Agreement
of the towers is machine-checked.
**(e)** None. (Use `HasDerivOnR`, not the rational-point `R.HasDerivOn`, when citing differentiability.)

### log
**(a)** ln on (0, ∞); principal Log on ℂ ∖ (−∞, 0].
**(b)** `C/Log.lean`: `def R.log (y : R) (hy : R.PosBound y) : R` — bisection over a rational grid with decidable
comparisons `T_K(t) ≤ y_q < T_K(t + 1/D)`. `P/Log.lean`: **different algorithm**, trisection
`R.logOf y A` with `exp aₙ ≤ y ≤ exp(aₙ + wₙ)`, `R.log y hy := R.logOf y (bound y + c + 1) _`.
`C/ComplexLog.lean`:
```lean
def log (z : Cx) (ha : R.PosBound z.re) : Cx   -- ½ log(a² + b²) + i·arctan(b/a), right half-plane only
```
plus `logUp` (Im z > 0: `½ log|z|² + i(π/2 − arctan(re/im))`) and `logDown = conj ∘ logUp ∘ conj`. `P/CLogC.lean`
`C.log`, `P/CArctanInv.lean` `logUp/logDown`: same formulas.
**(c)** Constructive: `R.exp_log` (`exp(log y) = y`), `R.log_exp` (`log(exp x) = x`), `R.eqv_of_exp_eqv`
(injectivity), `R.log_respects`, `R.log_mul`, `R.log_one`, `Cx.exp_log`, `Cx.log_exp` (for `|Im w| ≤ 2`,
`cos Im w > 0`), `Cx.exp_logUp`, `Cx.exp_logDown`, `Cx.log_eqv_logUp` (the branches agree on overlaps) — PQ.
PureReal: `R.exp_log`, `R.exp_logOf`, `R.eqv_of_exp_eqv`, `R.log_respects` (none); `C.abs_im_log`
(`|Im log z| ≤ π/2`).
**(d)** `exp(log y) = y` plus injectivity of exp pins `log y` uniquely; so the two different algorithms define the
same function *mathematically*. The complex log with `exp(log z) = z` and `Im ∈ (−π/2, π/2)` (arctan) is the
principal branch on Re z > 0. **No bridge for log** (none for arctan either), though it would follow in a few lines
from `toR_exp`, `exp_log` and `eqv_of_exp_eqv`.
**(e)** Domain is data (`PosBound`): `log` is only defined with a positivity witness; the clamped `R.logC c y`
(`C/LogDeriv.lean`, `log(max(y, 1/(c+1)))`) equals `log` only where `y ≥ 1/(c+1)` (`R.clamp_eqv`); a stage-C item.
Complex log on the whole slit plane is three functions on three half-planes, glued by `log_eqv_logUp/Down`.
PureReal has no stated `log_exp` (derivable from `eqv_of_exp_eqv` + `exp_log`).

### sin, cos, π
**(a)** sin, cos; π.
**(b)** `C/Trig.lean`: `cosT q K = Σ_{k≤K} (−1)^k q^{2k}/(2k)!`, `sinT` likewise; `R.cos := R.ofSeries cosSeries`,
`R.sin := R.ofSeries sinSeries`. `P/Trig.lean`: one series `R.ser c` with coefficients `cs k = iᵏ`;
`R.cos = ser (re ∘ cs)`, `R.sin = ser (im ∘ cs)`. π, `C/Pi.lean`:
```lean
def R.piHalf : R    -- left ends of a sign-keeping trisection for the zero of cos in [1, 2]
def R.pi : R := R.piHalf + R.piHalf
```
`P/Pi.lean`, `P/PiDef.lean`: `PiT.z` (same trisection, simpler step), `def R.pi : R := PiT.z + PiT.z`.
**(c)** Constructive (PQ): `R.pyth` (cos² + sin² = 1), `R.cos_add`, `R.sin_add`, `R.cos_piHalf` (cos(π/2) = 0),
**`R.cos_zero_unique`** (any w ∈ [1, 2] with cos w = 0 equals π/2), `R.cos_pi`, `R.sin_pi`, `R.sin_periodic`,
`R.cos_periodic`, `Cx.cis_periodic`, `R.pi_eq_four_arctan_one`; derivatives in `TrigDeriv`. Certified values:
`Cx.pi_ge_cert/pi_le_cert` (3.1415926534 ≤ π ≤ 3.1415926536), `Cx.pi_ge_cert2/pi_le_cert2`
(3.141592653589793238 ≤ π ≤ 3.141592653589793240), `pi_ge_312` (π ≥ 3.12), `R.lpi := log π` with
`Cx.lpiL_le` (1.1447 ≤ log π), `Cx.lpi_le_S` (log π ≤ 1.145), `lpi_le_two`, `R.lpi_le4`. PureReal (none):
`R.cos_sq_add_sin_sq`, `R.cos_add`, `R.sin_add`, `R.cos_hasDerivR`, `R.sin_hasDerivR`, `PiT.cos_z`, `R.cos_pi`,
`R.sin_pi`, `C.rot_period`, `PiT.z_lo/z_hi` (same 10⁻¹⁸ bracket of π/2).
**(d)** Power series with `cos' = −sin`, `sin' = cos`, `cos 0 = 1`, `sin 0 = 0` are the classical functions; π/2 as
the unique zero of cos in [1, 2] is the classical π/2 (cos is decreasing there). The two towers' π are each pinned by
"zero of cos in [1, 2]" and by the same rational bracket of width 10⁻¹⁸, so they agree to 18 digits *by separate
proofs*; **no bridge for sin, cos or π**. PureReal has no stated uniqueness lemma for `PiT.z` (it is not needed for
the meaning: `cos z = 0`, z ∈ [1, 2] and the bracket pin it).
**(e)** None for meaning. Numerics (mpmath): π = 3.14159265358979323846… inside both brackets; log π = 1.1447298858…
inside [1.1447, 1.145]. ✔

## 5. Γ and ψ = Γ′/Γ

**(a)** Γ(s) = ∫₀^∞ t^{s−1} e^{−t} dt on Re s > 0, meromorphic continuation; ψ = Γ′/Γ.

**(b)** `C/CxGamma.lean` (substitution t = eᵘ):
```lean
abbrev gu (s : Cx) (u : R) : Cx := exp (s * ofR u + -ofR (R.exp u))         -- e^{su − e^u}
def gR (s : Cx) (n : Nat) : Cx := ∫_n^{n+1} gu s      -- intI over a clamped unit interval
def gL (s : Cx) (n : Nat) : Cx := ∫_{−n−1}^{−n} gu s
def Gam (j S : Nat) (s : Cx) (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S))) : Cx :=
  dLim (gR s) (gR_bound hS) + dLim (gL s) (gL_bound hs)
-- ZStrip j s := 1/(j+1) ≤ Re s
```
Left continuation `C/CxGammaLeft.lean`: `GamL j S N K s = Γ(s+N)/(s(s+1)⋯(s+N−1))` under `GLD` (s+N in the Γ domain
and `‖Pp N s‖ ≥ 1/(K+1)`, i.e. away from the poles, as data). `GamD` (`C/CxGammaHolo.lean`) = the derivative
∫ u e^{su−e^u} du. ψ is written `GamD · inv Gam`. PureReal: `P/CGamma.lean` `C.Gam` (same definition, `n1`
norm), `CGammaRec`, `CGammaHolo`, `CGammaLeft` (only `Pp`, `shN`), `CGamLow`, `CStirling`.

**(c)** Constructive (all PQ): `Cx.Gam_resp` (independent of s's representative and of `j, S`), `Cx.Gam_succ`
(Γ(s+1) = sΓ(s)), `Cx.Gam_one` (Γ(1) = 1), `Cx.Gam_holo` (holomorphic on `GD j S`), `Cx.gauss_rate` (Gauss product
with rate: `‖Γ(w) − N^w N!/(w⋯(w+N))‖ ≤ 4‖Γ(σ+2)‖/N`), `Cx.Gam_scale` (∫e^{su−λe^u} = λ^{−s}Γ(s)), `Cx.stirling`
(Γ(w)e^{−φ(w)−ρ(w)} is constant on Re w ≥ 1/(2j+2), ‖w‖ ≥ Z₀, φ(w) = (w−½)log w − w, ρ = Σ r(w+k)),
`Cx.stir_bracket` (that constant ∈ [2.5064, 2.5073]), `Cx.GamL_rec`, `Cx.GamL_succN`, `Cx.GamL_holo`,
`Cx.gam_low_all`, `Cx.gam_shift_low` (|Γ| bounded below on compact pieces); ψ: `Cx.GamD_succ` (Γ′(s+1) = Γ(s) +
sΓ′(s)), `Cx.psi_succ` (ψ(s+1) = ψ(s) + 1/s), `Cx.psi_stir` (ψ = φ′ + O(1)), `Cx.psi_all`, `Cx.psi_re_one`
(Re ψ(1+iy) ≥ −0.62), `Cx.psi_im_q` (Im ψ(x + 25.75i) ≥ 1 for ¼ ≤ x ≤ 1), `Cx.psi_line_low` (Re ψ(¼ + it/2) ≥
psiLow ≈ 1.6057 for t ≥ 100). PureReal (none): `C.Gam_resp`, `C.Gam_succ`, `C.Gam_one`, `C.Gam_hasDeriv`,
`C.Gam_holo`, `C.gam_low`, `C.gam_shift_low`, `C.stirling`.

**(d)** The integral is Euler's integral after t = eᵘ (mpmath: ∫ e^{su−e^u} du = Γ(s) at s = 2+i to 25 digits).
Γ(1) = 1, Γ(s+1) = sΓ(s), holomorphy, and the Gauss product (Bohr–Mollerup-type pinning) identify it with the
classical Γ on Re s > 0, independently of the integral formula. `GamL` is the standard continuation by the
recurrence. Towers: same definition text; **no bridge for Γ**.

**(e)**
- Defined only on `1/(j+1) ≤ Re s`, `‖s‖ ≤ S` (L1), with the witnesses as arguments; `GamL` additionally needs a
  lower bound on `|s(s+1)⋯|` as data. No total Γ; poles are excluded by hypothesis, not by a value.
- **Not proved**: the reflection formula Γ(s)Γ(1−s) = π/sin πs, the duplication formula, Γ(½) = √π (none found in
  Constructive or PureReal; they exist only in the mathlib areas `FE/Classical.lean`, `Spectral/`). The functional
  equation of ζ is obtained through theta, so this is a gap in coverage, not in correctness.
- The Stirling constant is **not identified symbolically** with √(2π); it is a real `cStir` defined from
  Γ(Z₀+1) (Z₀ = 8(l1pK+1), large), with a certified bracket [2.5064, 2.5073]. mpmath: √(2π) = 2.5066283 ∈ bracket ✔;
  the certificate's input log(1001²) ∈ [13.8175095586, 13.8175095587] ✔ (13.81750955863…).
- ψ certificates, mpmath: ψ(1) = −γ = −0.5772 ≥ −0.62 (min of Re ψ(1+iy) is at y = 0) ✔; min Im ψ(x + 25.75i) over
  x ∈ [¼, 1] ≈ 1.551 ≥ 1 ✔; Re ψ(¼ + it/2) at t ∈ {100,…,10⁴} ≥ 3.91 ≥ 1.6057 ✔.

---

## Agreement of the towers (bridges)

| object | bridge | status |
|---|---|---|
| Z, Q | `PureBridge.zInt_*`, `qeqv_iff`, `qle_iff`, `qlt_iff`, `toQ_*` | same relations (iff), PQ |
| R | `toR`, `ofR`, `toR_ofR`, `ofR_toR`, `eqv_iffR`, `le_iffR`, `lt_toR`, `apart_toR`, `toR_add/mul/neg/abs` | mutually inverse ring isomorphism up to Eqv, PQ |
| exp, e | `toR_exp`, `ofR_exp`, `toR_e` | by flow uniqueness, PQ |
| 1 in Cx | `OneBridge.one_thread_Cx` | the number 1 only |
| Cx, sin, cos, π, log, arctan, Γ, ψ (and everything above: ζ, ξ, …) | none | parallel definitions; agreement by porting, not checked |

(`CxSignVar` imports PureReal sign-variation lemmas into Constructive; that is a tool bridge, not a definition
bridge.)

## Risk items (ranked) and proposed actions

1. **No machine-checked bridge above exp** (Cx, sin/cos, π, log, Γ, and hence ζ, Ξ, the RH statements). The 8 cited
   theorems with a "Constructive and PureReal version" are two theorems about two sets of definitions that agree by
   construction and by separate characterisations, not by a Lean proof. *Action:* extend `PureReal/Bridge.lean`
   bottom-up: `toC` (componentwise, trivial); `toR_cos/sin` (series with the same coefficients, or ODE/addition
   uniqueness); `toR_pi` from `R.cos_zero_unique`; `toR_log` from `toR_exp` + `exp_log` + `eqv_of_exp_eqv`;
   `toC_Gam` from agreement of the unit integrals. Until then the documents should say "ported" rather than "the
   same theorem".
2. **L1 norm** in every `norm`/`n1` statement, ball, domain, `Apart0`, derivative modulus. Classically harmless for
   qualitative statements; quantitative lower bounds on `‖·‖` are up to √2 weaker than the same bound on `|·|`,
   upper bounds stronger. *Action:* documents write `‖z‖₁` (or "L1 norm") whenever a constant is quoted; stage C
   records for each cited numeric bound whether it is on `norm`, `normSq` or a real part.
3. **Γ coverage gaps**: reflection, duplication, Γ(½) = √π not proved; Stirling constant only bracketed
   ([2.5064, 2.5073]), not equal to √(2π). *Action:* state this in `docs/rh_status.md` when Γ facts are listed;
   optional: prove `cStir = √(2π)` (e.g. via Wallis or `CxGaussFT`) if a later step needs the exact value.
4. **Representative-dependent definitions**: `R.bound` (and everything indexed by it), and proof-carrying
   functions (`Gam j S s hs hS`, `R.log y hy`, `Cx.log z ha`, `GamL`). The core ones have `_respects` lemmas.
   *Action (stage C):* for every definition used in a headline statement, check there is a respects/independence
   lemma, or that the statement fixes the representative harmlessly.
5. **Totality tricks at the base**: `HasDerivOn` evaluates F on `‖z+h‖ ≤ 2M`; `R.logC`, `R.invC`, `clampQ`,
   `jarg` clamps agree with the intended function only on their domains (`R.clamp_eqv`). *Action:* already in stage
   C ("total-function tricks"); no defect seen in the definitions read here.
6. **Two derivative notions for reals**: `R.HasDerivOn` (rational points) and `R.HasDerivOnR` (real points). Both
   correct; citing the first for a real-variable claim would overstate. *Action:* docs cite `…HasDerivR`.
7. (Minor) PureReal lacks named `log_exp` and a uniqueness lemma for `PiT.z`; both follow from proved lemmas.
   *Action:* add as one-liners when the bridge (item 1) is written.

## Summary

- Q, R, Cx, exp, log, sin/cos, π, Γ, ψ: each Lean definition, read against its classical object, is correct. R's
  `Eqv`, `Le`, `Lt`, `Pos`, `PosBound`, `Apart` are classically equivalent to =, ≤, <, > 0, > 0, ≠ (hand-checked);
  regularity is Bishop's, shifted by one. Characterising theorems exist for every object (exp_add + exp′ = exp;
  exp∘log = id + injectivity; cos² + sin² = 1, addition laws, cos′ = −sin; π/2 the unique zero of cos in [1, 2];
  Γ(1) = 1, Γ(s+1) = sΓ(s), holomorphy, Gauss product, Stirling), with the claimed axioms (Constructive PQ,
  PureReal none, bridge PQ, no choice).
- Certified constants re-checked with mpmath: π brackets (10⁻¹⁰ and 10⁻¹⁸), 1.1447 ≤ log π ≤ 1.145, the
  Stirling constant bracket around √(2π), log(1001²), the three ψ bounds: all true.
- Main risks: no Lean bridge for anything above exp between the towers (1); the L1 norm in all quantitative complex
  statements (2); Γ facts not proved (reflection, duplication, √π, exact Stirling constant) (3).
- No defect found.
