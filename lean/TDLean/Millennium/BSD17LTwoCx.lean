import TDLean.Millennium.BSD17LTwoCx5

/-!
# BSD rank 2 for `y² = x³ − 17x` (conductor 9248): the second-derivative certificate, choice-free

For the shifted theta function `Ψ(u) = Φ(u − log 17) = Σ cₙ e^{−2πn eᵘ/√9248}` and the sign `+1` completed function
`Λ(w) = I(w) + I(2 − w)`, `I(v) = ∫_0^∞ e^{vu} Ψ(u) du` (`LamTwo 16 c`), generic in the coefficients `c`
(`CBd c B`), in the choice-free tier `[propext, Quot.sound]`:

* `Λ(2 − w) = Λ(w)` (`LamTwo_symm`);
* on the disk `‖w‖ ≤ 2`, `Λ` has the derivative `Λ'(w) = I'(w) − I'(2 − w)` (`LamTwo_hasDeriv`) and `Λ'` has the
  derivative `Λ''(w) = I''(w) + I''(2 − w)` (`LamTwo'_hasDeriv`), `I^{(k)}(v) = ∫_0^∞ uᵏ e^{vu} Ψ(u) du`;
* `Λ'(1) = 0` exactly (`LamTwo'_one`);
* **`Re Λ''(1) ≥ 20`** (`LamTwo''_one_ge`) whenever `c 1 = 1`, `c n ≥ −tN17 n` for `2 ≤ n ≤ 180` and
  `|c(n)| ≤ 256 n`.

`BSD17_LTwo_cf` states these together. What it does not contain: that `Λ` is the completed `L(E, s)` (the theta
transformation of `y² = x³ − 17x`, a parallel development) and `Λ(1) = 0` (not a consequence of the sign; it is the
genuinely hard input of analytic rank `2`).

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

theorem oneB_ball2' : Ball 2 oneB := R.le_trans (norm_ofQ_le 1) (mq_cast_le (by decide))

/-- **The rank-2 certificate at `w = 1`, conductor 9248, choice-free**, generic in the coefficients. -/
theorem BSD17_LTwo_cf (c : Nat → Int) {B : Nat} (hc : CBd c B) (h1 : c 1 = 1)
    (hneg : ∀ n, 2 ≤ n → n ≤ 180 → -((tN17 n : Nat) : Int) ≤ c n) (h256 : CBd c 256) :
    (∀ w : Cx, Eqv (LamTwo 16 c hc (two + -w)) (LamTwo 16 c hc w)) ∧
    (∃ ω : Nat → Nat, HasDerivOnD (Ball 2) (fun w _ => LamTwo 16 c hc w) (fun w _ => LamTwo' 16 c hc w) ω) ∧
    (∃ ω : Nat → Nat, HasDerivOnD (Ball 2) (fun w _ => LamTwo' 16 c hc w) (fun w _ => LamTwo'' 16 c hc w) ω) ∧
    Ball 2 oneB ∧ Eqv (LamTwo' 16 c hc oneB) (ofR (R.ofQ 0)) ∧
    R.Le (R.ofQ (mq 20)) (LamTwo'' 16 c hc oneB).re :=
  ⟨LamTwo_symm 16 c hc, LamTwo_hasDeriv 16 c hc 2, LamTwo'_hasDeriv 16 c hc 2, oneB_ball2',
    LamTwo'_one 16 c hc, LamTwo''_one_ge c hc h1 hneg h256⟩

end TDLean.Millennium.BSD.MCx
