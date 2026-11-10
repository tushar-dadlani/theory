/-
  TDLean.Constructive.CxZetaTile -- **a kernel certificate for `ζ(s)` uniformly over a two-dimensional tile**
  `σ₁ ≤ Re s ≤ σ₂`, `τ₁ ≤ Im s ≤ τ₂` (W757). The W575 certificate (`Cx.zseg_box`) covers a σ-segment at one rational
  height; here the height varies as well. The design is a **centred Taylor form**: with a rational centre `c` in the
  tile and `δ = s − c`,
    `(n+1)^{−s} = (n+1)^{−c} e^{−δ ℓ}`, `ℓ = log (n+1)`,
  and `e^{−δℓ}` is its Taylor polynomial of order `K` in `δ` up to `e^{x} x^{K+1}/(K+1)!`, `x ≥ ‖δ‖ ℓ`
  (`Cx.exp_remKs`, `Cx.term_tay`). The coefficients `(n+1)^{−c} (−ℓ)ᵏ/k!` are **summed over `n` first** and only then
  evaluated on the box of `δ` by Horner's rule (`Cx.hornB`): the width of the result is `|F′(c)|·‖δ‖` for the summed
  function `F` and not `Σ |(n+1)^{−s}| ℓ ‖δ‖`, which would be useless. The per-term data are exactly the point
  certificates `Cx.tchk` of W571 **at the centre**, one kernel call per term. The sums over `n` of the coefficient
  boxes are **prefix sums carried by the certificate** (`ZT.hs`), and the kernel call of the term `n` also checks
  the step `hs[n−1][k] + (coefficient k of the term n) ⊆ hs[n][k]`, `k ≤ K` (`Cx.tchk3`, `Cx.ZTTerms`): the cost
  of a kernel call grows quadratically with the number of distinct heavy evaluations in it, so the assembly call
  must not sum over `n` by itself; it reads the last row.

  The enclosed function is `G(s) = (s − 1) ζ(s)` (`Cx.zeta1`), which has no pole: in the Euler–Maclaurin form the term
  `(N₀+2)^{1−s}/(s−1)` becomes the polynomial `(N₀+2)(N₀+2)^{−s}`, the head `(s − 1) Σ` is multiplied out at the level
  of coefficients (`Cx.psumN_mul_lin`), and the tail of `Cx.emtail_tay` carries the factor `1/(s−1)` which cancels by
  `‖z‖‖1/z‖ ≤ 2` (`Cx.tail_fac`, `Cx.norm_mul_inv_two`). Hence `G(s) ∈ zgBox3` for every `s` of the tile
  (`Cx.ztile_G`), and `ζ(s) ∈ zdBox3 = zgBox3 · (1/(s − 1))` with the box of `s − 1` inverted by an exact interval
  inverse (`Cx.zbInvX`, `Cx.inZB_invX`): its check `Cx.zbInvOKX` only certifies that the box of `|s − 1|²` has a
  positive lower end, with **no size constant**, so that a tile is usable arbitrarily close to the pole, with
  `τ₁ = 0` and with `σ₁ < 1 < σ₂` (`Cx.ztile_box`). The lower bounds `q ≤ ‖G(s)‖`, `q ≤ ‖ζ(s)‖` are
  `Cx.ztile_G_low`, `Cx.ztile_low`. The only hypotheses on `s` are the four inequalities of the tile; the strip
  data and the apartness from `1` are the caller's.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZetaSeg

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace Cx

/-! ## Ring identities -/

theorem tl_shift (s c l : Cx) :
    Eqv (-(s * l)) (-(c * l) + -((s + -c) * l)) :=
  ⟨RE.eqv [(s).re, (s).im, (c).re, (c).im, (l).re, (l).im]
      (e1 := (.neg (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5))))))
      (e2 := (.add (.neg (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.neg (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 4)) (.neg (.mul (.add (.var 1) (.neg (.var 3))) (.var 5)))))))
      fun v => by qringc,
    RE.eqv [(s).re, (s).im, (c).re, (c).im, (l).re, (l).im]
      (e1 := (.neg (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))))
      (e2 := (.add (.neg (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.neg (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 5)) (.mul (.add (.var 1) (.neg (.var 3))) (.var 4))))))
      fun v => by qringc⟩

theorem tl_one_one  :
    Eqv (ofR (R.ofQ 1)) (ofR (R.ofQ 1) * ofR (R.ofQ 1)) :=
  ⟨RE.eqv []
      (e1 := (.const 1))
      (e2 := (.add (.mul (.const 1) (.const 1)) (.neg (.mul (.const 0) (.const 0)))))
      fun v => by simp only [RE.ev]; unfold Q.Eqv; decide,
    RE.eqv []
      (e1 := (.const 0))
      (e2 := (.add (.mul (.const 1) (.const 0)) (.mul (.const 0) (.const 1))))
      fun v => by simp only [RE.ev]; unfold Q.Eqv; decide⟩

theorem tl_pow_step (X d : Cx) (p l : R) :
    Eqv ((ofR p * X) * (-(d * ofR l))) (ofR (p * -l) * (X * d)) :=
  ⟨RE.eqv [(X).re, (X).im, (d).re, (d).im, p, l]
      (e1 := (.add (.mul (.add (.mul (.var 4) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (.neg (.add (.mul (.var 2) (.var 5)) (.neg (.mul (.var 3) (.const 0)))))) (.neg (.mul (.add (.mul (.var 4) (.var 1)) (.mul (.const 0) (.var 0))) (.neg (.add (.mul (.var 2) (.const 0)) (.mul (.var 3) (.var 5))))))))
      (e2 := (.add (.mul (.mul (.var 4) (.neg (.var 5))) (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))) (.neg (.mul (.const 0) (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))))))
      fun v => by qringc,
    RE.eqv [(X).re, (X).im, (d).re, (d).im, p, l]
      (e1 := (.add (.mul (.add (.mul (.var 4) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (.neg (.add (.mul (.var 2) (.const 0)) (.mul (.var 3) (.var 5))))) (.mul (.add (.mul (.var 4) (.var 1)) (.mul (.const 0) (.var 0))) (.neg (.add (.mul (.var 2) (.var 5)) (.neg (.mul (.var 3) (.const 0))))))))
      (e2 := (.add (.mul (.mul (.var 4) (.neg (.var 5))) (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))) (.mul (.const 0) (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))))))
      fun v => by qringc⟩

theorem tl_scale (P X : Cx) (t p : R) :
    Eqv (P * (ofR t * (ofR p * X))) ((P * ofR (t * p)) * X) :=
  ⟨RE.eqv [(P).re, (P).im, (X).re, (X).im, t, p]
      (e1 := (.add (.mul (.var 0) (.add (.mul (.var 4) (.add (.mul (.var 5) (.var 2)) (.neg (.mul (.const 0) (.var 3))))) (.neg (.mul (.const 0) (.add (.mul (.var 5) (.var 3)) (.mul (.const 0) (.var 2))))))) (.neg (.mul (.var 1) (.add (.mul (.var 4) (.add (.mul (.var 5) (.var 3)) (.mul (.const 0) (.var 2)))) (.mul (.const 0) (.add (.mul (.var 5) (.var 2)) (.neg (.mul (.const 0) (.var 3))))))))))
      (e2 := (.add (.mul (.add (.mul (.var 0) (.mul (.var 4) (.var 5))) (.neg (.mul (.var 1) (.const 0)))) (.var 2)) (.neg (.mul (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.mul (.var 4) (.var 5)))) (.var 3)))))
      fun v => by qringc,
    RE.eqv [(P).re, (P).im, (X).re, (X).im, t, p]
      (e1 := (.add (.mul (.var 0) (.add (.mul (.var 4) (.add (.mul (.var 5) (.var 3)) (.mul (.const 0) (.var 2)))) (.mul (.const 0) (.add (.mul (.var 5) (.var 2)) (.neg (.mul (.const 0) (.var 3))))))) (.mul (.var 1) (.add (.mul (.var 4) (.add (.mul (.var 5) (.var 2)) (.neg (.mul (.const 0) (.var 3))))) (.neg (.mul (.const 0) (.add (.mul (.var 5) (.var 3)) (.mul (.const 0) (.var 2)))))))))
      (e2 := (.add (.mul (.add (.mul (.var 0) (.mul (.var 4) (.var 5))) (.neg (.mul (.var 1) (.const 0)))) (.var 3)) (.mul (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.mul (.var 4) (.var 5)))) (.var 2))))
      fun v => by qringc⟩

theorem tl_diff (P e S : Cx) :
    Eqv (P * e + -(P * S)) (P * (e + -S)) :=
  ⟨RE.eqv [(P).re, (P).im, (e).re, (e).im, (S).re, (S).im]
      (e1 := (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.neg (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))))))
      (e2 := (.add (.mul (.var 0) (.add (.var 2) (.neg (.var 4)))) (.neg (.mul (.var 1) (.add (.var 3) (.neg (.var 5)))))))
      fun v => by qringc,
    RE.eqv [(P).re, (P).im, (e).re, (e).im, (S).re, (S).im]
      (e1 := (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.neg (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))))))
      (e2 := (.add (.mul (.var 0) (.add (.var 3) (.neg (.var 5)))) (.mul (.var 1) (.add (.var 2) (.neg (.var 4))))))
      fun v => by qringc⟩

theorem tl_add_sub (a b x y : Cx) :
    Eqv ((a + b) + -(x + y)) ((a + -x) + (b + -y)) :=
  ⟨RE.eqv [(a).re, (a).im, (b).re, (b).im, (x).re, (x).im, (y).re, (y).im]
      (e1 := (.add (.add (.var 0) (.var 2)) (.neg (.add (.var 4) (.var 6)))))
      (e2 := (.add (.add (.var 0) (.neg (.var 4))) (.add (.var 2) (.neg (.var 6)))))
      fun v => by qringc,
    RE.eqv [(a).re, (a).im, (b).re, (b).im, (x).re, (x).im, (y).re, (y).im]
      (e1 := (.add (.add (.var 1) (.var 3)) (.neg (.add (.var 5) (.var 7)))))
      (e2 := (.add (.add (.var 1) (.neg (.var 5))) (.add (.var 3) (.neg (.var 7)))))
      fun v => by qringc⟩

theorem tl_rdist (a b X : Cx) :
    Eqv ((a + b) * X) (a * X + b * X) :=
  ⟨RE.eqv [(a).re, (a).im, (b).re, (b).im, (X).re, (X).im]
      (e1 := (.add (.mul (.add (.var 0) (.var 2)) (.var 4)) (.neg (.mul (.add (.var 1) (.var 3)) (.var 5)))))
      (e2 := (.add (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))))
      fun v => by qringc,
    RE.eqv [(a).re, (a).im, (b).re, (b).im, (X).re, (X).im]
      (e1 := (.add (.mul (.add (.var 0) (.var 2)) (.var 5)) (.mul (.add (.var 1) (.var 3)) (.var 4))))
      (e2 := (.add (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))))
      fun v => by qringc⟩

theorem tl_add4 (Sa Sb a b X : Cx) :
    Eqv ((Sa + Sb) + (a + b) * X) ((Sa + a * X) + (Sb + b * X)) :=
  ⟨RE.eqv [(Sa).re, (Sa).im, (Sb).re, (Sb).im, (a).re, (a).im, (b).re, (b).im, (X).re, (X).im]
      (e1 := (.add (.add (.var 0) (.var 2)) (.add (.mul (.add (.var 4) (.var 6)) (.var 8)) (.neg (.mul (.add (.var 5) (.var 7)) (.var 9))))))
      (e2 := (.add (.add (.var 0) (.add (.mul (.var 4) (.var 8)) (.neg (.mul (.var 5) (.var 9))))) (.add (.var 2) (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9)))))))
      fun v => by qringc,
    RE.eqv [(Sa).re, (Sa).im, (Sb).re, (Sb).im, (a).re, (a).im, (b).re, (b).im, (X).re, (X).im]
      (e1 := (.add (.add (.var 1) (.var 3)) (.add (.mul (.add (.var 4) (.var 6)) (.var 9)) (.mul (.add (.var 5) (.var 7)) (.var 8)))))
      (e2 := (.add (.add (.var 1) (.add (.mul (.var 4) (.var 9)) (.mul (.var 5) (.var 8)))) (.add (.var 3) (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8))))))
      fun v => by qringc⟩

theorem tl_smul_step (c S a X : Cx) :
    Eqv (c * S + (c * a) * X) (c * (S + a * X)) :=
  ⟨RE.eqv [(c).re, (c).im, (S).re, (S).im, (a).re, (a).im, (X).re, (X).im]
      (e1 := (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7))))))
      (e2 := (.add (.mul (.var 0) (.add (.var 2) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))))) (.neg (.mul (.var 1) (.add (.var 3) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))))))))
      fun v => by qringc,
    RE.eqv [(c).re, (c).im, (S).re, (S).im, (a).re, (a).im, (X).re, (X).im]
      (e1 := (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6)))))
      (e2 := (.add (.mul (.var 0) (.add (.var 3) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))))) (.mul (.var 1) (.add (.var 2) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))))))
      fun v => by qringc⟩

theorem tl_h0 (a0 a1 z : Cx) :
    Eqv (a0 * ofR (R.ofQ 1) + a1 * (ofR (R.ofQ 1) * z)) (a0 + (a1 * ofR (R.ofQ 1)) * z) :=
  ⟨RE.eqv [(a0).re, (a0).im, (a1).re, (a1).im, (z).re, (z).im]
      (e1 := (.add (.add (.mul (.var 0) (.const 1)) (.neg (.mul (.var 1) (.const 0)))) (.add (.mul (.var 2) (.add (.mul (.const 1) (.var 4)) (.neg (.mul (.const 0) (.var 5))))) (.neg (.mul (.var 3) (.add (.mul (.const 1) (.var 5)) (.mul (.const 0) (.var 4))))))))
      (e2 := (.add (.var 0) (.add (.mul (.add (.mul (.var 2) (.const 1)) (.neg (.mul (.var 3) (.const 0)))) (.var 4)) (.neg (.mul (.add (.mul (.var 2) (.const 0)) (.mul (.var 3) (.const 1))) (.var 5))))))
      fun v => by qringc,
    RE.eqv [(a0).re, (a0).im, (a1).re, (a1).im, (z).re, (z).im]
      (e1 := (.add (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 1))) (.add (.mul (.var 2) (.add (.mul (.const 1) (.var 5)) (.mul (.const 0) (.var 4)))) (.mul (.var 3) (.add (.mul (.const 1) (.var 4)) (.neg (.mul (.const 0) (.var 5))))))))
      (e2 := (.add (.var 1) (.add (.mul (.add (.mul (.var 2) (.const 1)) (.neg (.mul (.var 3) (.const 0)))) (.var 5)) (.mul (.add (.mul (.var 2) (.const 0)) (.mul (.var 3) (.const 1))) (.var 4)))))
      fun v => by qringc⟩

theorem tl_h_step (a0 S z a2 X : Cx) :
    Eqv ((a0 + S * z) + a2 * (X * z)) (a0 + (S + a2 * X) * z) :=
  ⟨RE.eqv [(a0).re, (a0).im, (S).re, (S).im, (z).re, (z).im, (a2).re, (a2).im, (X).re, (X).im]
      (e1 := (.add (.add (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.add (.mul (.var 6) (.add (.mul (.var 8) (.var 4)) (.neg (.mul (.var 9) (.var 5))))) (.neg (.mul (.var 7) (.add (.mul (.var 8) (.var 5)) (.mul (.var 9) (.var 4))))))))
      (e2 := (.add (.var 0) (.add (.mul (.add (.var 2) (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9))))) (.var 4)) (.neg (.mul (.add (.var 3) (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8)))) (.var 5))))))
      fun v => by qringc,
    RE.eqv [(a0).re, (a0).im, (S).re, (S).im, (z).re, (z).im, (a2).re, (a2).im, (X).re, (X).im]
      (e1 := (.add (.add (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.add (.mul (.var 6) (.add (.mul (.var 8) (.var 5)) (.mul (.var 9) (.var 4)))) (.mul (.var 7) (.add (.mul (.var 8) (.var 4)) (.neg (.mul (.var 9) (.var 5))))))))
      (e2 := (.add (.var 1) (.add (.mul (.add (.var 2) (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9))))) (.var 5)) (.mul (.add (.var 3) (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8)))) (.var 4)))))
      fun v => by qringc⟩

theorem tl_ml0 (A z q0 : Cx) :
    Eqv ((A + z) * (q0 * ofR (R.ofQ 1))) ((A * q0 + ofR (R.ofQ 0)) * ofR (R.ofQ 1) + q0 * (ofR (R.ofQ 1) * z)) :=
  ⟨RE.eqv [(A).re, (A).im, (z).re, (z).im, (q0).re, (q0).im]
      (e1 := (.add (.mul (.add (.var 0) (.var 2)) (.add (.mul (.var 4) (.const 1)) (.neg (.mul (.var 5) (.const 0))))) (.neg (.mul (.add (.var 1) (.var 3)) (.add (.mul (.var 4) (.const 0)) (.mul (.var 5) (.const 1)))))))
      (e2 := (.add (.add (.mul (.add (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.const 0)) (.const 1)) (.neg (.mul (.add (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.const 0)) (.const 0)))) (.add (.mul (.var 4) (.add (.mul (.const 1) (.var 2)) (.neg (.mul (.const 0) (.var 3))))) (.neg (.mul (.var 5) (.add (.mul (.const 1) (.var 3)) (.mul (.const 0) (.var 2))))))))
      fun v => by qringc,
    RE.eqv [(A).re, (A).im, (z).re, (z).im, (q0).re, (q0).im]
      (e1 := (.add (.mul (.add (.var 0) (.var 2)) (.add (.mul (.var 4) (.const 0)) (.mul (.var 5) (.const 1)))) (.mul (.add (.var 1) (.var 3)) (.add (.mul (.var 4) (.const 1)) (.neg (.mul (.var 5) (.const 0)))))))
      (e2 := (.add (.add (.mul (.add (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.const 0)) (.const 0)) (.mul (.add (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.const 0)) (.const 1))) (.add (.mul (.var 4) (.add (.mul (.const 1) (.var 3)) (.mul (.const 0) (.var 2)))) (.mul (.var 5) (.add (.mul (.const 1) (.var 2)) (.neg (.mul (.const 0) (.var 3))))))))
      fun v => by qringc⟩

theorem tl_ml_step (Sr q0 X A z q1 : Cx) :
    Eqv ((Sr + q0 * X) + (A + z) * (q1 * X)) ((Sr + (A * q1 + q0) * X) + q1 * (X * z)) :=
  ⟨RE.eqv [(Sr).re, (Sr).im, (q0).re, (q0).im, (X).re, (X).im, (A).re, (A).im, (z).re, (z).im, (q1).re, (q1).im]
      (e1 := (.add (.add (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.add (.mul (.add (.var 6) (.var 8)) (.add (.mul (.var 10) (.var 4)) (.neg (.mul (.var 11) (.var 5))))) (.neg (.mul (.add (.var 7) (.var 9)) (.add (.mul (.var 10) (.var 5)) (.mul (.var 11) (.var 4))))))))
      (e2 := (.add (.add (.var 0) (.add (.mul (.add (.add (.mul (.var 6) (.var 10)) (.neg (.mul (.var 7) (.var 11)))) (.var 2)) (.var 4)) (.neg (.mul (.add (.add (.mul (.var 6) (.var 11)) (.mul (.var 7) (.var 10))) (.var 3)) (.var 5))))) (.add (.mul (.var 10) (.add (.mul (.var 4) (.var 8)) (.neg (.mul (.var 5) (.var 9))))) (.neg (.mul (.var 11) (.add (.mul (.var 4) (.var 9)) (.mul (.var 5) (.var 8))))))))
      fun v => by qringc,
    RE.eqv [(Sr).re, (Sr).im, (q0).re, (q0).im, (X).re, (X).im, (A).re, (A).im, (z).re, (z).im, (q1).re, (q1).im]
      (e1 := (.add (.add (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.add (.mul (.add (.var 6) (.var 8)) (.add (.mul (.var 10) (.var 5)) (.mul (.var 11) (.var 4)))) (.mul (.add (.var 7) (.var 9)) (.add (.mul (.var 10) (.var 4)) (.neg (.mul (.var 11) (.var 5))))))))
      (e2 := (.add (.add (.var 1) (.add (.mul (.add (.add (.mul (.var 6) (.var 10)) (.neg (.mul (.var 7) (.var 11)))) (.var 2)) (.var 5)) (.mul (.add (.add (.mul (.var 6) (.var 11)) (.mul (.var 7) (.var 10))) (.var 3)) (.var 4)))) (.add (.mul (.var 10) (.add (.mul (.var 4) (.var 9)) (.mul (.var 5) (.var 8)))) (.mul (.var 11) (.add (.mul (.var 4) (.var 8)) (.neg (.mul (.var 5) (.var 9))))))))
      fun v => by qringc⟩

theorem tl_G1 (m Z Np I hP T3 D : Cx) :
    Eqv (m * ((((Z + Np * I) + hP) + T3) + D)) (((m * (Z + hP) + Np * (m * I)) + m * T3) + m * D) :=
  ⟨RE.eqv [(m).re, (m).im, (Z).re, (Z).im, (Np).re, (Np).im, (I).re, (I).im, (hP).re, (hP).im, (T3).re, (T3).im, (D).re, (D).im]
      (e1 := (.add (.mul (.var 0) (.add (.add (.add (.add (.var 2) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))) (.var 8)) (.var 10)) (.var 12))) (.neg (.mul (.var 1) (.add (.add (.add (.add (.var 3) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))) (.var 9)) (.var 11)) (.var 13))))))
      (e2 := (.add (.add (.add (.add (.mul (.var 0) (.add (.var 2) (.var 8))) (.neg (.mul (.var 1) (.add (.var 3) (.var 9))))) (.add (.mul (.var 4) (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7))))) (.neg (.mul (.var 5) (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))))))) (.add (.mul (.var 0) (.var 10)) (.neg (.mul (.var 1) (.var 11))))) (.add (.mul (.var 0) (.var 12)) (.neg (.mul (.var 1) (.var 13))))))
      fun v => by qringc,
    RE.eqv [(m).re, (m).im, (Z).re, (Z).im, (Np).re, (Np).im, (I).re, (I).im, (hP).re, (hP).im, (T3).re, (T3).im, (D).re, (D).im]
      (e1 := (.add (.mul (.var 0) (.add (.add (.add (.add (.var 3) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))) (.var 9)) (.var 11)) (.var 13))) (.mul (.var 1) (.add (.add (.add (.add (.var 2) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))) (.var 8)) (.var 10)) (.var 12)))))
      (e2 := (.add (.add (.add (.add (.mul (.var 0) (.add (.var 3) (.var 9))) (.mul (.var 1) (.add (.var 2) (.var 8)))) (.add (.mul (.var 4) (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6)))) (.mul (.var 5) (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7))))))) (.add (.mul (.var 0) (.var 11)) (.mul (.var 1) (.var 10)))) (.add (.mul (.var 0) (.var 13)) (.mul (.var 1) (.var 12)))))
      fun v => by qringc⟩

theorem tl_G2 (m Qs Qp cM P Pp : Cx) :
    Eqv (m * Qs + cM * P) ((m * Qp + cM * Pp) + (m * (Qs + -Qp) + cM * (P + -Pp))) :=
  ⟨RE.eqv [(m).re, (m).im, (Qs).re, (Qs).im, (Qp).re, (Qp).im, (cM).re, (cM).im, (P).re, (P).im, (Pp).re, (Pp).im]
      (e1 := (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9))))))
      (e2 := (.add (.add (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.add (.mul (.var 6) (.var 10)) (.neg (.mul (.var 7) (.var 11))))) (.add (.add (.mul (.var 0) (.add (.var 2) (.neg (.var 4)))) (.neg (.mul (.var 1) (.add (.var 3) (.neg (.var 5)))))) (.add (.mul (.var 6) (.add (.var 8) (.neg (.var 10)))) (.neg (.mul (.var 7) (.add (.var 9) (.neg (.var 11)))))))))
      fun v => by qringc,
    RE.eqv [(m).re, (m).im, (Qs).re, (Qs).im, (Qp).re, (Qp).im, (cM).re, (cM).im, (P).re, (P).im, (Pp).re, (Pp).im]
      (e1 := (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8)))))
      (e2 := (.add (.add (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.add (.mul (.var 6) (.var 11)) (.mul (.var 7) (.var 10)))) (.add (.add (.mul (.var 0) (.add (.var 3) (.neg (.var 5)))) (.mul (.var 1) (.add (.var 2) (.neg (.var 4))))) (.add (.mul (.var 6) (.add (.var 9) (.neg (.var 11)))) (.mul (.var 7) (.add (.var 8) (.neg (.var 10))))))))
      fun v => by qringc⟩

theorem tl_G3 (Sr top Sc : Cx) :
    Eqv ((Sr + top) + Sc) ((Sr + Sc) + top) :=
  ⟨RE.eqv [(Sr).re, (Sr).im, (top).re, (top).im, (Sc).re, (Sc).im]
      (e1 := (.add (.add (.var 0) (.var 2)) (.var 4)))
      (e2 := (.add (.add (.var 0) (.var 4)) (.var 2)))
      fun v => by qringc,
    RE.eqv [(Sr).re, (Sr).im, (top).re, (top).im, (Sc).re, (Sc).im]
      (e1 := (.add (.add (.var 1) (.var 3)) (.var 5)))
      (e2 := (.add (.add (.var 1) (.var 5)) (.var 3)))
      fun v => by qringc⟩

theorem tl_G4 (Sg top Er mT mD : Cx) :
    Eqv ((((Sg + top) + Er) + mT) + mD) ((Sg + mT) + ((top + Er) + mD)) :=
  ⟨RE.eqv [(Sg).re, (Sg).im, (top).re, (top).im, (Er).re, (Er).im, (mT).re, (mT).im, (mD).re, (mD).im]
      (e1 := (.add (.add (.add (.add (.var 0) (.var 2)) (.var 4)) (.var 6)) (.var 8)))
      (e2 := (.add (.add (.var 0) (.var 6)) (.add (.add (.var 2) (.var 4)) (.var 8))))
      fun v => by qringc,
    RE.eqv [(Sg).re, (Sg).im, (top).re, (top).im, (Er).re, (Er).im, (mT).re, (mT).im, (mD).re, (mD).im]
      (e1 := (.add (.add (.add (.add (.var 1) (.var 3)) (.var 5)) (.var 7)) (.var 9)))
      (e2 := (.add (.add (.var 1) (.var 7)) (.add (.add (.var 3) (.var 5)) (.var 9))))
      fun v => by qringc⟩

theorem tl_zc (m z I : Cx) :
    Eqv ((m * z) * I) (z * (m * I)) :=
  ⟨RE.eqv [(m).re, (m).im, (z).re, (z).im, (I).re, (I).im]
      (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 4)) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 5)))))
      (e2 := (.add (.mul (.var 2) (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5))))) (.neg (.mul (.var 3) (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))))))
      fun v => by qringc,
    RE.eqv [(m).re, (m).im, (z).re, (z).im, (I).re, (I).im]
      (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 5)) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 4))))
      (e2 := (.add (.mul (.var 2) (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))) (.mul (.var 3) (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))))))
      fun v => by qringc⟩

theorem tl_split (x y : Cx) :
    Eqv (y + (x + -y)) (x) :=
  ⟨RE.eqv [(x).re, (x).im, (y).re, (y).im]
      (e1 := (.add (.var 2) (.add (.var 0) (.neg (.var 2)))))
      (e2 := (.var 0))
      fun v => by qringc,
    RE.eqv [(x).re, (x).im, (y).re, (y).im]
      (e1 := (.add (.var 3) (.add (.var 1) (.neg (.var 3)))))
      (e2 := (.var 1))
      fun v => by qringc⟩

theorem tl_qerr (Z h P Hp Pp : Cx) :
    Eqv ((Z + h * P) + -(Hp + h * Pp)) ((Z + -Hp) + h * (P + -Pp)) :=
  ⟨RE.eqv [(Z).re, (Z).im, (h).re, (h).im, (P).re, (P).im, (Hp).re, (Hp).im, (Pp).re, (Pp).im]
      (e1 := (.add (.add (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.neg (.add (.var 6) (.add (.mul (.var 2) (.var 8)) (.neg (.mul (.var 3) (.var 9))))))))
      (e2 := (.add (.add (.var 0) (.neg (.var 6))) (.add (.mul (.var 2) (.add (.var 4) (.neg (.var 8)))) (.neg (.mul (.var 3) (.add (.var 5) (.neg (.var 9))))))))
      fun v => by qringc,
    RE.eqv [(Z).re, (Z).im, (h).re, (h).im, (P).re, (P).im, (Hp).re, (Hp).im, (Pp).re, (Pp).im]
      (e1 := (.add (.add (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.neg (.add (.var 7) (.add (.mul (.var 2) (.var 9)) (.mul (.var 3) (.var 8)))))))
      (e2 := (.add (.add (.var 1) (.neg (.var 7))) (.add (.mul (.var 2) (.add (.var 5) (.neg (.var 9)))) (.mul (.var 3) (.add (.var 4) (.neg (.var 8)))))))
      fun v => by qringc⟩

theorem tl_m1 (s : Cx) (c : CQ) : Eqv (s + -ofR (R.ofQ 1)) (cqc (c.1 + -1, c.2) + (s + -cqc c)) :=
  ⟨RE.eqv [s.re] (e1 := .add (.var 0) (.neg (.const 1))) (e2 := .add (.const (c.1 + -1)) (.add (.var 0) (.neg (.const c.1))))
      fun v => by zq,
    RE.eqv [s.im] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .add (.const c.2) (.add (.var 0) (.neg (.const c.2))))
      fun v => by zq⟩

theorem q_rdist (a b e : Q) : R.Eqv (R.ofQ (a * e + b * e)) (R.ofQ ((a + b) * e)) :=
  RE.eqv [] (e1 := .const (a * e + b * e)) (e2 := .const ((a + b) * e)) fun v => by zq

/-! ## Finite power sums -/

theorem psumN_add (a b : Nat → Cx) (z : Cx) : ∀ N, Eqv (psumN (fun k => a k + b k) z N) (psumN a z N + psumN b z N)
  | 0 => tl_rdist _ _ _
  | N + 1 => eqv_trans (add_respects (psumN_add a b z N) (eqv_refl _)) (tl_add4 _ _ _ _ _)

theorem psumN_smul (c : Cx) (a : Nat → Cx) (z : Cx) : ∀ N, Eqv (psumN (fun k => c * a k) z N) (c * psumN a z N)
  | 0 => mul_assoc _ _ _
  | N + 1 => eqv_trans (add_respects (psumN_smul c a z N) (eqv_refl _)) (tl_smul_step _ _ _ _)

/-- Horner's step: `Σ_{k ≤ n+1} a_k zᵏ = a₀ + (Σ_{k ≤ n} a_{k+1} zᵏ) z`. -/
theorem psumN_horner (a : Nat → Cx) (z : Cx) : ∀ n, Eqv (psumN a z (n + 1)) (a 0 + psumN (fun k => a (k + 1)) z n * z)
  | 0 => tl_h0 _ _ _
  | n + 1 => eqv_trans (add_respects (psumN_horner a z n) (eqv_refl _)) (tl_h_step _ _ _ _ _)

/-- The coefficients shifted by one place. -/
def qsh (q : Nat → Cx) : Nat → Cx
  | 0 => ofR (R.ofQ 0)
  | k + 1 => q k

/-- **Multiplying a polynomial by `A + z`**, at the level of coefficients. -/
theorem psumN_mul_lin (A z : Cx) (q : Nat → Cx) : ∀ K,
    Eqv ((A + z) * psumN q z K) (psumN (fun k => A * q k + qsh q k) z K + q K * pow z (K + 1))
  | 0 => tl_ml0 _ _ _
  | K + 1 => eqv_trans (mul_add _ _ _) (eqv_trans (add_respects (psumN_mul_lin A z q K) (eqv_refl _)) (tl_ml_step _ _ _ _ _ _))

/-! ## The Taylor form of one term about the centre -/

/-- The real Taylor coefficient `(−ℓ)ᵏ/k!`. -/
def tlam (l : R) (k : Nat) : R := R.ofQ (tm (mq 1) k) * R.pw (-l) k

/-- `(n+1)^{−s} = (n+1)^{−c} e^{−(s−c) log(n+1)}`. -/
theorem npow_cshift (s c : Cx) (n : Nat) : Eqv (npow s n) (npow c n * exp (-((s + -c) * ofR (R.lnat n)))) :=
  eqv_trans (exp_respects (tl_shift s c (ofR (R.lnat n)))) (exp_add _ _)

theorem pow_neg_mul (d : Cx) (l : R) : ∀ k, Eqv (pow (-(d * ofR l)) k) (ofR (R.pw (-l) k) * pow d k)
  | 0 => tl_one_one
  | k + 1 => eqv_trans (mul_respects (pow_neg_mul d l k) (eqv_refl _)) (tl_pow_step (pow d k) d (R.pw (-l) k) l)

theorem scale_term (P d : Cx) (l : R) (k : Nat) :
    Eqv (P * (ecoef k * pow (-(d * ofR l)) k)) ((P * ofR (tlam l k)) * pow d k) :=
  eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (pow_neg_mul d l k)))
    (tl_scale P (pow d k) (R.ofQ (tm (mq 1) k)) (R.pw (-l) k))

theorem psumN_scale (P d : Cx) (l : R) : ∀ K,
    Eqv (P * psumN ecoef (-(d * ofR l)) K) (psumN (fun k => P * ofR (tlam l k)) d K)
  | 0 => scale_term P d l 0
  | K + 1 => eqv_trans (mul_add _ _ _) (add_respects (psumN_scale P d l K) (scale_term P d l (K + 1)))

/-- The remainder of the exponential series of order `K` at `‖w‖ ≤ x`, `e^x ≤ E`. -/
def texpR (K : Nat) (xm E : Q) : Q := tm (mq 1) (K + 1) * (qpw xm (K + 1) * E)

theorem exp_rem_q {w : Cx} {xm E : Q} (K : Nat) (hw : R.Le (norm w) (R.ofQ xm)) (hE : R.Le (R.exp (R.ofQ xm)) (R.ofQ E)) :
    R.Le (norm (exp w + -psumN ecoef w K)) (R.ofQ (texpR K xm E)) := by
  have h2 : R.Le (R.pw (norm w) (K + 1) * R.exp (norm w)) (R.ofQ (qpw xm (K + 1) * E)) :=
    prod_hi (pw_le (norm_nonneg _) hw _) (R.le_trans (R.exp_mono hw) hE) (R.pw_nonneg (norm_nonneg _) _) (R.exp_nonneg _)
  exact R.le_trans (exp_remKs w K) (R.le_of_le_of_eqv (R.mul_le_mul_left' (R.ofQ_le (tm_nonneg 1 _)) h2)
    (R.eqv_symm (ofQ_mul2 _ _)))

/-- The Taylor coefficients of the term `(n+1)^{−s}` about the centre `c`. -/
def tcf (c : CQ) (n k : Nat) : Cx := npow (cqc c) n * ofR (tlam (R.lnat n) k)

/-- **One term**: `‖(n+1)^{−s} − Σ_{k ≤ K} tcf c n k (s − c)ᵏ‖ ≤ ‖(n+1)^{−c}‖ · texpR`. -/
theorem term_tay {s : Cx} {c : CQ} {n K : Nat} {dd l2 xm E bn : Q} (hd : R.Le (norm (s + -cqc c)) (R.ofQ dd))
    (hl : R.Le (R.lnat n) (R.ofQ l2)) (hx : Q.Le (dd * l2) xm) (hE : R.Le (R.exp (R.ofQ xm)) (R.ofQ E))
    (hb : R.Le (norm (npow (cqc c) n)) (R.ofQ bn)) :
    R.Le (norm (npow s n + -psumN (tcf c n) (s + -cqc c) K)) (R.ofQ (bn * texpR K xm E)) := by
  have hw : R.Le (norm (-((s + -cqc c) * ofR (R.lnat n)))) (R.ofQ xm) :=
    R.le_trans (nnegB (nmul hd (R.le_of_eqv_of_le (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.lnat_nonneg n))) hl)))
      (R.ofQ_le hx)
  refine R.le_of_eqv_of_le (norm_respects ?_) (nmul hb (exp_rem_q K hw hE))
  exact eqv_trans (add_respects (npow_cshift s (cqc c) n) (neg_respects (eqv_symm (psumN_scale _ _ _ K)))) (tl_diff _ _ _)

/-- The Taylor coefficients of the head `Σ_{n ≤ N} (n+1)^{−s}`. -/
def hcf (c : CQ) (k : Nat) : Nat → Cx
  | 0 => tcf c 0 k
  | N + 1 => hcf c k N + tcf c (N + 1) k

/-- `Σ_{n ≤ N} ‖b_n‖`. -/
def bsNrm (bs : List ZBox) : Nat → Q
  | 0 => bxNrm (bs.getD 0 zb0)
  | N + 1 => bsNrm bs N + bxNrm (bs.getD (N + 1) zb0)

/-- **The head**: `‖Σ_{n ≤ N} (n+1)^{−s} − Σ_{k ≤ K} hcf c k N (s − c)ᵏ‖ ≤ (Σ ‖b_n‖) · texpR`. -/
theorem head_tay {s : Cx} {c : CQ} {bs : List ZBox} {K : Nat} {dd l2 xm E : Q} (hd : R.Le (norm (s + -cqc c)) (R.ofQ dd))
    (hx : Q.Le (dd * l2) xm) (hE : R.Le (R.exp (R.ofQ xm)) (R.ofQ E)) :
    ∀ N, (∀ n, n ≤ N → InZB (npow (cqc c) n) (bs.getD n zb0)) → (∀ n, n ≤ N → R.Le (R.lnat n) (R.ofQ l2)) →
      R.Le (norm (zsum s N + -psumN (fun k => hcf c k N) (s + -cqc c) K)) (R.ofQ (bsNrm bs N * texpR K xm E))
  | 0, hb, hl => term_tay hd (hl 0 (Nat.le_refl _)) hx hE (norm_le_of_box (hb 0 (Nat.le_refl _)))
  | N + 1, hb, hl => by
    have ih := head_tay (K := K) hd hx hE N (fun n hn => hb n (Nat.le_succ_of_le hn)) (fun n hn => hl n (Nat.le_succ_of_le hn))
    have ht := term_tay (K := K) hd (hl (N + 1) (Nat.le_refl _)) hx hE (norm_le_of_box (hb (N + 1) (Nat.le_refl _)))
    refine R.le_of_eqv_of_le (norm_respects ?_) (R.le_of_le_of_eqv (nadd ih ht) (q_rdist _ _ _))
    exact eqv_trans (add_respects (eqv_refl _) (neg_respects (psumN_add (fun k => hcf c k N) (tcf c (N + 1)) _ K)))
      (tl_add_sub _ _ _ _)

/-! ## The coefficient boxes -/

/-- An interval of `(−ℓ)ᵏ` for `ℓ ∈ [l₁, l₂]`. -/
def pwI (l1 l2 : Q) : Nat → Q × Q
  | 0 => (1, 1)
  | k + 1 => (rdn PRC (ivMul (pwI l1 l2 k) (-l2, -l1)).1, rup PRC (ivMul (pwI l1 l2 k) (-l2, -l1)).2)

theorem pwI_spec {l : R} {l1 l2 : Q} (h1 : R.Le (R.ofQ l1) l) (h2 : R.Le l (R.ofQ l2)) :
    ∀ k, R.Le (R.ofQ (pwI l1 l2 k).1) (R.pw (-l) k) ∧ R.Le (R.pw (-l) k) (R.ofQ (pwI l1 l2 k).2)
  | 0 => ⟨R.le_refl _, R.le_refl _⟩
  | k + 1 =>
    have hn := iv_in_neg (i := (l1, l2)) ⟨h1, h2⟩
    ⟨R.le_trans (R.ofQ_le (rdn_le _ _)) (ivMul_lo (pwI_spec h1 h2 k) hn),
      R.le_trans (ivMul_hi (pwI_spec h1 h2 k) hn) (R.ofQ_le (rup_ge _ _))⟩

/-- An interval of `(−ℓ)ᵏ/k!`. -/
def lamI (l1 l2 : Q) (k : Nat) : Q × Q := ivS (tm (mq 1) k) (pwI l1 l2 k)

theorem lamI_spec {l : R} {l1 l2 : Q} (h1 : R.Le (R.ofQ l1) l) (h2 : R.Le l (R.ofQ l2)) (k : Nat) :
    R.Le (R.ofQ (lamI l1 l2 k).1) (tlam l k) ∧ R.Le (tlam l k) (R.ofQ (lamI l1 l2 k).2) :=
  ⟨ivS_lo (pwI_spec h1 h2 k).1 (pwI_spec h1 h2 k).2, ivS_hi (pwI_spec h1 h2 k).1 (pwI_spec h1 h2 k).2⟩

/-- The box of `P · r`, `P` in a box and `r` in a real interval. -/
def trB (b : ZBox) (i : Q × Q) : ZBox := (ivMul b.1 i, ivMul b.2 i)

theorem trB_spec {P : Cx} {r : R} {b : ZBox} {i : Q × Q} (hP : InZB P b)
    (hr : R.Le (R.ofQ i.1) r ∧ R.Le r (R.ofQ i.2)) : InZB (P * ofR r) (trB b i) := by
  have e1 : R.Eqv (P * ofR r).re (P.re * r) :=
    RE.eqv [P.re, P.im, r] (e1 := .add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0))))
      (e2 := .mul (.var 0) (.var 2)) fun v => by zq
  have e2 : R.Eqv (P * ofR r).im (P.im * r) :=
    RE.eqv [P.re, P.im, r] (e1 := .add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.var 2)))
      (e2 := .mul (.var 1) (.var 2)) fun v => by zq
  exact ⟨R.le_of_le_of_eqv (ivMul_lo ⟨hP.1, hP.2.1⟩ hr) (R.eqv_symm e1),
    R.le_of_eqv_of_le e1 (ivMul_hi ⟨hP.1, hP.2.1⟩ hr),
    R.le_of_le_of_eqv (ivMul_lo ⟨hP.2.2.1, hP.2.2.2⟩ hr) (R.eqv_symm e2),
    R.le_of_eqv_of_le e2 (ivMul_hi ⟨hP.2.2.1, hP.2.2.2⟩ hr)⟩

/-- The box of the `k`-th Taylor coefficient of the term `n`, from the point certificate at the centre. -/
def tkB (D : ZD) (n k : Nat) : ZBox :=
  trB (D.bs.getD n zb0) (lamI (D.ds.getD n td0).l1 (D.ds.getD n td0).l2 k)

/-- The box of the `k`-th Taylor coefficient of the head. -/
def hcB (D : ZD) (k : Nat) : Nat → ZBox
  | 0 => tkB D 0 k
  | N + 1 => zbAdd (hcB D k N) (tkB D (N + 1) k)

theorem hcB_spec {c : CQ} {D : ZD} (k : Nat) : ∀ N, (∀ n, n ≤ N → InZB (tcf c n k) (tkB D n k)) →
    InZB (hcf c k N) (hcB D k N)
  | 0, h => h 0 (Nat.le_refl _)
  | N + 1, h => inZB_add (hcB_spec k N fun n hn => h n (Nat.le_succ_of_le hn)) (h (N + 1) (Nat.le_refl _))

/-- The prefix sums of the head coefficients carried by a certificate: `hs[n][k]` encloses the `k`-th Taylor
coefficient of `Σ_{m ≤ n} (m+1)^{−s}`. -/
def hsB (hs : List (List ZBox)) (n k : Nat) : ZBox := (hs.getD n []).getD k zb0

/-- The prefix sum through the term `n`, computed from the certified prefix sum through `n − 1`. -/
def hsNew (D : ZD) (hs : List (List ZBox)) (k : Nat) : Nat → ZBox
  | 0 => tkB D 0 k
  | n + 1 => zbAdd (hsB hs n k) (tkB D (n + 1) k)

/-- **The prefix step of the term `n`**, for the coefficients `k ≤ K`: a small computation, done in the kernel
call of that term, so that the assembly call only reads the last row. -/
def hsStep (D : ZD) (hs : List (List ZBox)) (n : Nat) : Nat → Bool
  | 0 => zbSub (hsNew D hs 0 n) (hsB hs n 0)
  | k + 1 => hsStep D hs n k && zbSub (hsNew D hs (k + 1) n) (hsB hs n (k + 1))

theorem hsStep_spec {D : ZD} {hs : List (List ZBox)} {n : Nat} : ∀ K, hsStep D hs n K = true →
    ∀ k, k ≤ K → zbSub (hsNew D hs k n) (hsB hs n k) = true
  | 0, h, k, hk => by cases Nat.eq_zero_of_le_zero hk; exact h
  | K + 1, h, k, hk => by
    have h' := (Bool.and_eq_true _ _).mp h
    rcases Nat.lt_or_eq_of_le hk with h1 | h1
    · exact hsStep_spec K h'.1 k (Nat.le_of_lt_succ h1)
    · subst h1; exact h'.2

theorem hs_spec {c : CQ} {D : ZD} {hs : List (List ZBox)} {K : Nat} : ∀ N,
    (∀ n, n ≤ N → ∀ k, k ≤ K → InZB (tcf c n k) (tkB D n k)) → (∀ n, n ≤ N → hsStep D hs n K = true) →
    ∀ k, k ≤ K → InZB (hcf c k N) (hsB hs N k)
  | 0, h, hc, k, hk => inZB_sub (hsStep_spec K (hc 0 (Nat.le_refl _)) k hk) (h 0 (Nat.le_refl _) k hk)
  | N + 1, h, hc, k, hk => inZB_sub (hsStep_spec K (hc (N + 1) (Nat.le_refl _)) k hk)
      (inZB_add (hs_spec N (fun n hn => h n (Nat.le_succ_of_le hn)) (fun n hn => hc n (Nat.le_succ_of_le hn)) k hk)
        (h (N + 1) (Nat.le_refl _) k hk))

/-- **Horner's rule on boxes**: the box of `Σ_{k ≤ n} b_k Δᵏ`. -/
def hornB (b : Nat → ZBox) (Δ : ZBox) : Nat → ZBox
  | 0 => b 0
  | n + 1 => zbAdd (b 0) (zbMul (hornB (fun k => b (k + 1)) Δ n) Δ)

theorem hornB_spec {z : Cx} {Δ : ZBox} (hz : InZB z Δ) : ∀ n (a : Nat → Cx) (b : Nat → ZBox),
    (∀ k, InZB (a k) (b k)) → InZB (psumN a z n) (hornB b Δ n)
  | 0, a, b, h => inZB_eqv (eqv_symm (mul_one_eqv _)) (h 0)
  | n + 1, a, b, h => inZB_eqv (eqv_symm (psumN_horner a z n))
      (inZB_add (h 0) (inZB_mul (hornB_spec hz n (fun k => a (k + 1)) (fun k => b (k + 1)) fun k => h (k + 1)) hz))

/-- The shifted boxes. -/
def qshB (b : Nat → ZBox) : Nat → ZBox
  | 0 => ((0, 0), (0, 0))
  | k + 1 => b k

theorem qsh_box {q : Nat → Cx} {b : Nat → ZBox} (h : ∀ k, InZB (q k) (b k)) : ∀ k, InZB (qsh q k) (qshB b k)
  | 0 => ⟨R.le_refl _, R.le_refl _, R.le_refl _, R.le_refl _⟩
  | k + 1 => h k

/-! ## Intervals: maxima, absolute values, squares, inverses -/

/-- The larger of two rationals. -/
def qmx (a b : Q) : Q := if Q.Le a b then b else a

theorem qmx_left (a b : Q) : Q.Le a (qmx a b) := by
  unfold qmx; split
  · assumption
  · exact Q.le_refl _

theorem qmx_right (a b : Q) : Q.Le b (qmx a b) := by
  unfold qmx; split
  · exact Q.le_refl _
  · rename_i h; exact Q.le_of_lt (Q.lt_of_not_le h)

theorem ofQ_negc (a : Q) : R.Eqv (-R.ofQ a) (R.ofQ (-a)) :=
  RE.eqv [] (e1 := .neg (.const a)) (e2 := .const (-a)) fun v => by zq

/-- A lower bound of `|x|` on an interval: the distance of the interval from `0`. -/
def ivAbsLo (i : Q × Q) : Q := if Q.Le 0 i.1 then i.1 else if Q.Le 0 (-i.2) then -i.2 else 0

theorem ivAbsLo_nonneg (i : Q × Q) : Q.Le 0 (ivAbsLo i) := by
  unfold ivAbsLo; split
  · assumption
  · split
    · assumption
    · exact Q.le_refl _

theorem ivAbsLo_spec {x : R} {i : Q × Q} (h1 : R.Le (R.ofQ i.1) x) (h2 : R.Le x (R.ofQ i.2)) :
    R.Le (R.ofQ (ivAbsLo i)) (R.abs x) := by
  unfold ivAbsLo; split
  · exact R.le_trans h1 (R.le_abs_self' x)
  · split
    · exact R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_negc _))) (R.le_trans (R.neg_le_neg h2) (R.neg_le_abs x))
    · exact R.abs_nonneg x

/-- An upper bound of `|x|` on an interval. -/
def ivAbsHi (i : Q × Q) : Q := qmx (-i.1) i.2

theorem ivAbsHi_spec {x : R} {i : Q × Q} (h1 : R.Le (R.ofQ i.1) x) (h2 : R.Le x (R.ofQ i.2)) :
    R.Le (R.abs x) (R.ofQ (ivAbsHi i)) :=
  R.abs_le_of_both (R.le_trans h2 (R.ofQ_le (qmx_right _ _)))
    (R.le_trans (R.neg_le_neg h1) (R.le_trans (R.le_of_eqv (ofQ_negc _)) (R.ofQ_le (qmx_left _ _))))

/-- The exact interval of `x²`. -/
def ivSq (i : Q × Q) : Q × Q := (ivAbsLo i * ivAbsLo i, ivAbsHi i * ivAbsHi i)

theorem ivSq_spec {x : R} {i : Q × Q} (h1 : R.Le (R.ofQ i.1) x) (h2 : R.Le x (R.ofQ i.2)) :
    R.Le (R.ofQ (ivSq i).1) (x * x) ∧ R.Le (x * x) (R.ofQ (ivSq i).2) :=
  ⟨R.le_of_le_of_eqv (prod_lo (ivAbsLo_spec h1 h2) (ivAbsLo_spec h1 h2) (ivAbsLo_nonneg i) (ivAbsLo_nonneg i))
      (abs_sq_eqv x),
    R.le_of_eqv_of_le (R.eqv_symm (abs_sq_eqv x))
      (prod_hi (ivAbsHi_spec h1 h2) (ivAbsHi_spec h1 h2) (R.abs_nonneg x) (R.abs_nonneg x))⟩

/-- `x·y` for `x` in an interval and `y ≥ 0` in an interval: exact, whatever the sign of `x`. -/
def ivMulP (a i : Q × Q) : Q × Q := ((ivS a.1 i).1, (ivS a.2 i).2)

theorem ivMulP_spec {x y : R} {a i : Q × Q} (hx : R.Le (R.ofQ a.1) x ∧ R.Le x (R.ofQ a.2))
    (hy : R.Le (R.ofQ i.1) y ∧ R.Le y (R.ofQ i.2)) (hy0 : R.Le (R.ofQ 0) y) :
    R.Le (R.ofQ (ivMulP a i).1) (x * y) ∧ R.Le (x * y) (R.ofQ (ivMulP a i).2) :=
  ⟨R.le_trans (ivS_lo hy.1 hy.2) (R.mul_le_mul_nonneg hx.1 hy0),
    R.le_trans (R.mul_le_mul_nonneg hx.2 hy0) (ivS_hi hy.1 hy.2)⟩

/-- `w ≤ 1/c` from `x w = 1`, `x ≥ c`, with no lower bound on the size of `c`. -/
theorem inv_up {x w : R} {c ci : Q} (hxw : R.Eqv (x * w) (R.ofQ 1)) (hw : R.Le (R.ofQ 0) w) (hx : R.Le (R.ofQ c) x)
    (hc : Q.Eqv (c * ci) 1) (h0 : Q.Le 0 ci) : R.Le w (R.ofQ ci) := by
  have e1 : R.Eqv w ((R.ofQ c * w) * R.ofQ ci) :=
    R.eqv_trans (RE.eqv [w] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0)) fun v => by qringc)
      (R.eqv_trans (R.mul_respects (R.eqv_trans (R.ofQ_eqv (Q.eqv_symm hc)) (ofQ_mul2 _ _)) (R.eqv_refl _))
        (RE.eqv [w, R.ofQ c, R.ofQ ci] (e1 := .mul (.mul (.var 1) (.var 2)) (.var 0))
          (e2 := .mul (.mul (.var 1) (.var 0)) (.var 2)) fun v => by qringc))
  exact R.le_trans (R.le_of_eqv e1) (R.le_trans (R.mul_le_mul_nonneg (R.le_trans (R.mul_le_mul_nonneg hx hw)
    (R.le_of_eqv hxw)) (R.ofQ_le h0)) (R.le_of_eqv (RE.eqv [R.ofQ ci] (e1 := .mul (.const 1) (.var 0))
      (e2 := .var 0) fun v => by qringc)))

/-- A bracket of `|z|²` from a box of `z`, exact on each coordinate. -/
def zbNsqX (b : ZBox) : Q × Q := ivAdd (ivSq b.1) (ivSq b.2)

/-- A bracket of `1/|z|²`. -/
def zbInvIX (b : ZBox) : Q × Q := (qinvS (zbNsqX b).2, qinvS (zbNsqX b).1)

/-- The box of `1/z = z̄/|z|²`. -/
def zbInvX (b : ZBox) : ZBox := (ivMulP b.1 (zbInvIX b), ivNeg (ivMulP b.2 (zbInvIX b)))

/-- The check: the two rational reciprocals are exact; in particular the lower bracket of `|z|²` is positive,
that is, **the box excludes `0`** (no size condition). -/
def zbInvOKX (b : ZBox) : Bool :=
  decide (Q.Eqv ((zbNsqX b).1 * qinvS (zbNsqX b).1) 1) && decide (Q.Le 0 (qinvS (zbNsqX b).1)) &&
  decide (Q.Eqv ((zbNsqX b).2 * qinvS (zbNsqX b).2) 1) && decide (Q.Le 0 (qinvS (zbNsqX b).2))

/-- **`1/z ∈ zbInvX b`** for `z ∈ b`, for any box that excludes `0`. -/
theorem inZB_invX {z : Cx} (a : Apart0 z) {b : ZBox} (h : zbInvOKX b = true) (hz : InZB z b) :
    InZB (inv z a) (zbInvX b) := by
  simp only [zbInvOKX, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h11, h10⟩, h21⟩, h20⟩ := h
  have h1 : R.Le (R.ofQ b.1.1) z.re ∧ R.Le z.re (R.ofQ b.1.2) := ⟨hz.1, hz.2.1⟩
  have h2 : R.Le (R.ofQ b.2.1) z.im ∧ R.Le z.im (R.ofQ b.2.2) := ⟨hz.2.2.1, hz.2.2.2⟩
  have hN : R.Le (R.ofQ (zbNsqX b).1) (normSq z) ∧ R.Le (normSq z) (R.ofQ (zbNsqX b).2) :=
    iv_in_add (ivSq_spec h1.1 h1.2) (ivSq_spec h2.1 h2.2)
  have hI0 := R.inv_nonneg (normSq z) (normSqPB a)
  have hNI := R.mul_inv (normSq z) (normSqPB a)
  have hI : R.Le (R.ofQ (zbInvIX b).1) (R.inv (normSq z) (normSqPB a)) ∧
      R.Le (R.inv (normSq z) (normSqPB a)) (R.ofQ (zbInvIX b).2) :=
    ⟨inv_lo hNI (R.eqv_trans (R.mul_comm _ _) (R.eqv_trans (R.eqv_symm (ofQ_mul2 _ _)) (R.ofQ_eqv h21)))
        (R.ofQ_le h20) hI0 hN.2, inv_up hNI hI0 hN.1 h11 h10⟩
  have hre := ivMulP_spec h1 hI hI0
  have hn := iv_in_neg (ivMulP_spec h2 hI hI0)
  exact ⟨hre.1, hre.2, hn.1, hn.2⟩

/-- A lower bound of `‖z‖` over a box: the distance of the box from `0` (in the 1-norm). -/
def boxLow (b : ZBox) : Q := ivAbsLo b.1 + ivAbsLo b.2

theorem boxLow_spec {z : Cx} {b : ZBox} (hz : InZB z b) : R.Le (R.ofQ (boxLow b)) (norm z) :=
  R.le_of_eqv_of_le (R.eqv_symm R.ofQ_add) (R.add_le_add (ivAbsLo_spec hz.1 hz.2.1) (ivAbsLo_spec hz.2.2.1 hz.2.2.2))

/-- **`‖z‖ ‖1/z‖ ≤ 2`** (the norm is the 1-norm). -/
theorem norm_mul_inv_two (z : Cx) (a : Apart0 z) : R.Le (norm z * norm (inv z a)) (R.ofQ 2) := by
  have hI := R.inv_nonneg (normSq z) (normSqPB a)
  have hNI := R.mul_inv (normSq z) (normSqPB a)
  have hX2 := R.le_of_le_of_eqv (sq_le_two_sq (R.abs z.re) (R.abs z.im)) (R.add_respects
    (R.add_respects (abs_sq_eqv _) (abs_sq_eqv _)) (R.add_respects (abs_sq_eqv _) (abs_sq_eqv _)))
  refine R.le_of_eqv_of_le (R.mul_respects (R.eqv_refl _) (norm_inv_eqv z a)) ?_
  change R.Le ((R.abs z.re + R.abs z.im) * ((R.abs z.re + R.abs z.im) * R.inv (normSq z) (normSqPB a))) _
  generalize R.inv (normSq z) (normSqPB a) = I at hI hNI ⊢
  unfold normSq at hNI
  generalize z.re * z.re + z.im * z.im = N at hNI hX2
  generalize R.abs z.re + R.abs z.im = X at hX2 ⊢
  refine R.le_trans (R.le_of_eqv (RE.eqv [X, I] (e1 := .mul (.var 0) (.mul (.var 0) (.var 1)))
    (e2 := .mul (.mul (.var 0) (.var 0)) (.var 1)) fun v => by qringc)) (R.le_trans (R.mul_le_mul_nonneg hX2 hI)
      (R.le_of_eqv (R.eqv_trans (RE.eqv [N, I] (e1 := .mul (.add (.var 0) (.var 0)) (.var 1))
        (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))) fun v => by qringc)
        (R.eqv_trans (R.add_respects hNI hNI) (RE.eqv [] (e1 := .add (.const 1) (.const 1))
          (e2 := .const 2) fun v => by simp only [RE.ev]; unfold Q.Eqv; decide)))))

/-! ## The tail, with the factor `1/(s − 1)` kept outside -/

/-- The rational tail bound, to be multiplied by `‖1/(s−1)‖`. -/
def tailQ (S N0 : Nat) (dq : Nat → Q) (p2 : Q) : Q :=
  rup PRC (mq 2 * p2 * (sumTo (fun i => tm (mq 1) (i + 5) * (dq (i + 5) * Q.qpw (invSucc N0) (i + 2))) zK' +
    emCK S (zK' + 5) * Q.qpw (invSucc N0) (zK' + 3)) * invSucc N0)

theorem tf_a1 (t d n p : R) : R.Eqv (t * ((n * d) * p)) ((t * (d * p)) * n) :=
  RE.eqv [t, d, n, p] (e1 := .mul (.var 0) (.mul (.mul (.var 2) (.var 1)) (.var 3)))
    (e2 := .mul (.mul (.var 0) (.mul (.var 1) (.var 3))) (.var 2)) fun v => by qringc

theorem tf_a2 (x y n : R) : R.Eqv (x * n + y * n) ((x + y) * n) :=
  RE.eqv [x, y, n] (e1 := .add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 2)))
    (e2 := .mul (.add (.var 0) (.var 1)) (.var 2)) fun v => by qringc

theorem tf_a3 (n a b c d : R) : R.Eqv (a * b * (c * n) * d) (n * (a * b * c * d)) :=
  RE.eqv [n, a, b, c, d] (e1 := .mul (.mul (.mul (.var 1) (.var 2)) (.mul (.var 3) (.var 0))) (.var 4))
    (e2 := .mul (.var 0) (.mul (.mul (.mul (.var 1) (.var 2)) (.var 3)) (.var 4))) fun v => by qringc

theorem ofQ_mul4 (a b c d : Q) : R.Eqv (R.ofQ a * R.ofQ b * R.ofQ c * R.ofQ d) (R.ofQ (a * b * c * d)) :=
  R.eqv_symm (R.eqv_trans (ofQ_mul2 _ _) (R.mul_respects (R.eqv_trans (ofQ_mul2 _ _)
    (R.mul_respects (ofQ_mul2 _ _) (R.eqv_refl _))) (R.eqv_refl _)))

/-- **The tail of `ζ_E` is at most `‖1/(s−1)‖` times the rational bound**, from bounds `‖S_k(s)‖ ≤ dq k`. -/
theorem tail_fac {S N0 : Nat} {s : Cx} (hS : R.Le (norm s) (R.ofQ (mq S))) (hσ : R.Le (R.ofQ 0) s.re)
    (hN0 : S + 2 ≤ N0 + 2) (a : Apart0 (s + -ofR (R.ofQ 1))) {dq : Nat → Q}
    (hd : ∀ k, R.Le (norm (emS s k)) (R.ofQ (dq k))) {K j : Nat}
    (hD : DBound (fun m => emterm s (N0 + 1 + m)) K j) {p2 : Q}
    (hp : R.Le (R.exp (-(s.re * R.lnat (N0 + 1)))) (R.ofQ p2)) :
    R.Le (norm (dLim _ hD)) (norm (inv (s + -ofR (R.ofQ 1)) a) * R.ofQ (tailQ S N0 dq p2)) := by
  have hT := emtail_tay hS a hσ hN0 hD zK'
  have hrp : R.Le (R.rpowNeg s.re (N0 + 1)) (R.ofQ p2) := hp
  have hh0 : R.Le (R.ofQ 0) (R.ofQ (invSucc N0)) := R.ofQ_le (invSucc_nonneg N0)
  have hn0 := norm_nonneg (inv (s + -ofR (R.ofQ 1)) a)
  have hck : R.Le (R.ofQ 0) (R.ofQ (emCK S (zK' + 5))) := R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _)
    (Q.mul_nonneg (tm_nonneg 1 _) (Q.mul_nonneg (ofInt_nonneg _) (ofInt_nonneg _))))
  have hY0 : R.Le (R.ofQ 0) (R.sumR (fun i => R.ofQ (tm (mq 1) (i + 5)) * (norm (dcoef s a (i + 5)) *
      R.pw (R.ofQ (invSucc N0)) (i + 2))) zK' +
      norm (inv (s + -ofR (R.ofQ 1)) a) * (R.ofQ (emCK S (zK' + 5)) * R.pw (R.ofQ (invSucc N0)) (zK' + 3))) :=
    R.le_trans (sumR_nonneg (fun i => R.mul_nonneg (R.ofQ_le (tm_nonneg 1 _))
      (R.mul_nonneg (norm_nonneg _) (R.pw_nonneg hh0 _))) zK') (le_add_nn (R.mul_nonneg hn0
        (R.mul_nonneg hck (R.pw_nonneg hh0 _))))
  have hBr : R.Le (R.sumR (fun i => R.ofQ (tm (mq 1) (i + 5)) * (norm (dcoef s a (i + 5)) *
      R.pw (R.ofQ (invSucc N0)) (i + 2))) zK' +
      norm (inv (s + -ofR (R.ofQ 1)) a) * (R.ofQ (emCK S (zK' + 5)) * R.pw (R.ofQ (invSucc N0)) (zK' + 3)))
      (R.ofQ (sumTo (fun i => tm (mq 1) (i + 5) * (dq (i + 5) * Q.qpw (invSucc N0) (i + 2))) zK' +
        emCK S (zK' + 5) * Q.qpw (invSucc N0) (zK' + 3)) * norm (inv (s + -ofR (R.ofQ 1)) a)) := by
    refine R.le_of_le_of_eqv (R.add_le_add ?_ ?_) (R.eqv_trans (tf_a2 _ _ _) (R.mul_respects R.ofQ_add (R.eqv_refl _)))
    · refine R.le_of_le_of_eqv (R.sumR_le (c := fun i => R.ofQ (tm (mq 1) (i + 5) * (dq (i + 5) *
        Q.qpw (invSucc N0) (i + 2))) * norm (inv (s + -ofR (R.ofQ 1)) a)) fun i _ => ?_)
        (R.eqv_trans (R.eqv_symm (sumR_mul_const (fun i => R.ofQ (tm (mq 1) (i + 5) * (dq (i + 5) *
          Q.qpw (invSucc N0) (i + 2)))) (norm (inv (s + -ofR (R.ofQ 1)) a)) zK'))
          (R.mul_respects (R.sumR_ofQ _ _) (R.eqv_refl _)))
      refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (tm_nonneg 1 _)) (R.mul_le_mul_nonneg
        (R.le_trans (norm_mul_le _ _) (R.mul_le_mul_left' hn0 (hd _))) (R.pw_nonneg hh0 _))) (R.le_of_eqv ?_)
      exact R.eqv_trans (tf_a1 _ _ _ _) (R.mul_respects (R.eqv_trans (R.mul_respects (R.eqv_refl _)
        (R.eqv_trans (R.mul_respects (R.eqv_refl _) (pw_ofQ _ _)) (R.eqv_symm (ofQ_mul2 _ _))))
          (R.eqv_symm (ofQ_mul2 _ _))) (R.eqv_refl _))
    · exact R.le_of_eqv (R.eqv_trans (R.mul_comm _ _) (R.mul_respects (R.eqv_trans (R.mul_respects (R.eqv_refl _)
        (pw_ofQ _ _)) (R.eqv_symm (ofQ_mul2 _ _))) (R.eqv_refl _)))
  have h2rp : R.Le (R.ofQ 0) (R.ofQ (mq 2) * R.rpowNeg s.re (N0 + 1)) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _)
  have hBr0 := R.le_trans hY0 hBr
  refine R.le_trans hT (R.le_trans (R.mul_le_mul_nonneg (R.le_trans (R.mul_le_mul_left' h2rp hBr)
    (R.mul_le_mul_nonneg (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hrp) hBr0)) hh0) ?_)
  exact R.le_trans (R.le_of_eqv (R.eqv_trans (tf_a3 _ _ _ _ _) (R.mul_respects (R.eqv_refl _) (ofQ_mul4 _ _ _ _))))
    (R.mul_le_mul_left' hn0 (R.ofQ_le (rup_ge _ _)))

/-- `(n+1)^{−x} ≤ p₂ E` from the bound `p₂` at the centre, `|x − c₁| ℓ ≤ x_m`, `e^{x_m} ≤ E`. -/
theorem mod_shift {x l : R} {c1 dd l2 xm p2 E : Q} (hd : R.Le (R.ofQ c1 + -x) (R.ofQ dd))
    (hdd : R.Le (R.ofQ 0) (R.ofQ dd)) (hl0 : R.Le (R.ofQ 0) l) (hl : R.Le l (R.ofQ l2)) (hx : Q.Le (dd * l2) xm)
    (hE : R.Le (R.exp (R.ofQ xm)) (R.ofQ E)) (hp : R.Le (R.exp (-(R.ofQ c1 * l))) (R.ofQ p2)) :
    R.Le (R.exp (-(x * l))) (R.ofQ (p2 * E)) := by
  have e : R.Eqv (-(x * l)) (-(R.ofQ c1 * l) + (R.ofQ c1 + -x) * l) :=
    RE.eqv [x, l, R.ofQ c1] (e1 := .neg (.mul (.var 0) (.var 1)))
      (e2 := .add (.neg (.mul (.var 2) (.var 1))) (.mul (.add (.var 2) (.neg (.var 0))) (.var 1))) fun v => by qringc
  have h2 : R.Le ((R.ofQ c1 + -x) * l) (R.ofQ xm) :=
    R.le_trans (R.mul_le_mul_nonneg hd hl0) (R.le_trans (R.mul_le_mul_left' hdd hl)
      (R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _))) (R.ofQ_le hx)))
  exact R.le_trans (R.le_of_eqv (R.eqv_trans (R.exp_respects e) (R.exp_add _ _)))
    (prod_hi hp (R.le_trans (R.exp_mono h2) hE) (R.exp_nonneg _) (R.exp_nonneg _))

/-! ## The tile -/

/-- The box of `s` over the tile. -/
def sgBox3 (σ1 σ2 τ1 τ2 : Q) : ZBox := ((σ1, σ2), (τ1, τ2))

/-- The box of `s − 1` over the tile. -/
def sm1Box3 (σ1 σ2 τ1 τ2 : Q) : ZBox := ((σ1 + -1, σ2 + -1), (τ1, τ2))

/-- The box of `δ = s − c` over the tile. -/
def ztDel (σ1 σ2 τ1 τ2 : Q) (c : CQ) : ZBox := ((σ1 + -c.1, σ2 + -c.1), (τ1 + -c.2, τ2 + -c.2))

/-- A bound of `‖s − c‖` over the tile. -/
def ztDd (σ1 σ2 τ1 τ2 : Q) (c : CQ) : Q := qmx (c.1 + -σ1) (σ2 + -c.1) + qmx (c.2 + -τ1) (τ2 + -c.2)

theorem abs_sub_mx {x : R} {a b c : Q} (h1 : R.Le (R.ofQ a) x) (h2 : R.Le x (R.ofQ b)) :
    R.Le (R.abs (x + -R.ofQ c)) (R.ofQ (qmx (c + -a) (b + -c))) :=
  R.abs_le_of_both (R.le_trans (zx_sub_hi h2 (R.le_refl _)) (R.ofQ_le (qmx_right _ _)))
    (R.le_trans (R.le_of_eqv (RE.eqv [x] (e1 := .neg (.add (.var 0) (.neg (.const c))))
      (e2 := .add (.const c) (.neg (.var 0))) fun v => by zq))
      (R.le_trans (zx_sub_hi (R.le_refl _) h1) (R.ofQ_le (qmx_left _ _))))

section Tile

variable {s : Cx} {σ1 σ2 τ1 τ2 : Q} (hx1 : R.Le (R.ofQ σ1) s.re) (hx2 : R.Le s.re (R.ofQ σ2))
  (ht1 : R.Le (R.ofQ τ1) s.im) (ht2 : R.Le s.im (R.ofQ τ2))

include hx1 hx2 ht1 ht2

set_option linter.unusedSectionVars false

theorem s_box3 : InZB s (sgBox3 σ1 σ2 τ1 τ2) := ⟨hx1, hx2, ht1, ht2⟩

theorem sm1_box3 : InZB (s + -ofR (R.ofQ 1)) (sm1Box3 σ1 σ2 τ1 τ2) :=
  have e : R.Eqv s.im (s.im + -R.ofQ 0) :=
    RE.eqv [s.im] (e1 := .var 0) (e2 := .add (.var 0) (.neg (.const 0))) fun v => by zq
  ⟨zx_sub_lo hx1 (R.le_refl _), zx_sub_hi hx2 (R.le_refl _), R.le_of_le_of_eqv ht1 e,
    R.le_of_eqv_of_le (R.eqv_symm e) ht2⟩

theorem del_box3 (c : CQ) : InZB (s + -cqc c) (ztDel σ1 σ2 τ1 τ2 c) :=
  ⟨zx_sub_lo hx1 (R.le_refl _), zx_sub_hi hx2 (R.le_refl _), zx_sub_lo ht1 (R.le_refl _), zx_sub_hi ht2 (R.le_refl _)⟩

theorem norm_del3 (c : CQ) : R.Le (norm (s + -cqc c)) (R.ofQ (ztDd σ1 σ2 τ1 τ2 c)) :=
  R.le_of_le_of_eqv (R.add_le_add (abs_sub_mx hx1 hx2) (abs_sub_mx ht1 ht2)) R.ofQ_add

theorem norm_s3 (hσ : Q.Le 0 σ1) (hτ : Q.Le 0 τ1) : R.Le (norm s) (R.ofQ (σ2 + τ2)) :=
  R.le_of_le_of_eqv (R.add_le_add
    (R.le_of_eqv_of_le (R.abs_of_nonneg (R.le_trans (R.ofQ_le hσ) hx1)) hx2)
    (R.le_of_eqv_of_le (R.abs_of_nonneg (R.le_trans (R.ofQ_le hτ) ht1)) ht2)) R.ofQ_add

end Tile

/-! ## The certificate -/

/-- **The data of a tile**: the point certificate `D` at the centre `c`, the order `K` of the Taylor form and a
rational `xm ≥ ‖δ‖ log(N₀+2)`, and the prefix sums `hs[n][k]` (`n ≤ N₀`, `k ≤ K`) of the Taylor coefficients of the
head, each row checked in the kernel call of its term. -/
structure ZT where
  D : ZD
  c : CQ
  K : Nat
  xm : Q
  hs : List (List ZBox)

/-- **The check of the term `n` of a tile**: the point check at the centre, and for `n ≤ N₀` the prefix step. -/
def tchk3 (T : ZT) (n : Nat) : Bool :=
  tchk T.c.1 T.c.2 n (T.D.ds.getD n td0) (T.D.bs.getD n zb0) && (decide (T.D.N0 < n) || hsStep T.D T.hs n T.K)

/-- All the term checks of a tile (one kernel call each). -/
def ZTTerms (T : ZT) : Prop := ∀ n, n ≤ T.D.N0 + 1 → tchk3 T n = true

theorem ztTerms_pt {T : ZT} (h : ZTTerms T) : ZDTerms T.c.1 T.c.2 T.D := fun n hn =>
  ((Bool.and_eq_true _ _).mp (h n hn)).1

theorem ztTerms_step {T : ZT} (h : ZTTerms T) (n : Nat) (hn : n ≤ T.D.N0) : hsStep T.D T.hs n T.K = true := by
  rcases (Bool.or_eq_true _ _).mp ((Bool.and_eq_true _ _).mp (h n (Nat.le_succ_of_le hn))).2 with h1 | h1
  · exact absurd (of_decide_eq_true h1) (Nat.not_lt.mpr hn)
  · exact h1

/-- The box of the `k`-th Taylor coefficient of the head: read off the certificate for `k ≤ K`. -/
def hsK (T : ZT) (k : Nat) : ZBox := if k ≤ T.K then hsB T.hs T.D.N0 k else hcB T.D k T.D.N0

/-- `e^{xm}`, rounded up. -/
def ztE (T : ZT) : Q := expHi T.xm (kE T.xm)

/-- The relative Taylor remainder of one term. -/
def ztE1 (T : ZT) : Q := texpR T.K T.xm (ztE T)

/-- The Taylor remainder of the head. -/
def ztHerr (T : ZT) : Q := bsNrm T.D.bs T.D.N0 * ztE1 T

/-- The Taylor remainder of the term `N₀ + 2`. -/
def ztPerr (T : ZT) : Q := bxNrm (zdB T.D) * ztE1 T

/-- The Taylor coefficients of `Σ_{n ≤ N₀} (n+1)^{−s} + ½ (N₀+2)^{−s}`. -/
def qcf (c : CQ) (N k : Nat) : Cx := hcf c k N + ofR (R.ofQ (invSucc 1)) * tcf c (N + 1) k

def qkB (T : ZT) (k : Nat) : ZBox := zbAdd (hsK T k) (zbMulC (qcR (invSucc 1)) (tkB T.D (T.D.N0 + 1) k))

/-- The Taylor coefficients of `(s − 1)(Σ + ½ (N₀+2)^{−s}) + (N₀+2)(N₀+2)^{−s}`, up to the top term. -/
def gcf (c : CQ) (N k : Nat) : Cx :=
  (cqc (c.1 + -1, c.2) * qcf c N k + qsh (qcf c N) k) + cqc (qcR (mq (N + 1 + 1))) * tcf c (N + 1) k

def gcB (T : ZT) (k : Nat) : ZBox :=
  zbAdd (zbAdd (zbMulC (T.c.1 + -1, T.c.2) (qkB T k)) (qshB (qkB T) k))
    (zbMulC (qcR (mq (T.D.N0 + 1 + 1))) (tkB T.D (T.D.N0 + 1) k))

/-- A symmetric error box. -/
def errB (e : Q) : ZBox := ((-e, e), (-e, e))

/-- The box of `(N₀+2)^{−s}` over the tile. -/
def ztPB (σ1 σ2 τ1 τ2 : Q) (T : ZT) : ZBox :=
  zbAdd (hornB (tkB T.D (T.D.N0 + 1)) (ztDel σ1 σ2 τ1 τ2 T.c) T.K) (errB (ztPerr T))

/-- The box of `(s − 1) · (s/12) (N₀+2)^{−s−1}`. -/
def ztT3 (σ1 σ2 τ1 τ2 : Q) (T : ZT) : ZBox :=
  zbMul (sm1Box3 σ1 σ2 τ1 τ2) (zbMul (trB (sgBox3 σ1 σ2 τ1 τ2) (invSucc 11, invSucc 11))
    (trB (ztPB σ1 σ2 τ1 τ2 T) (invSucc (T.D.N0 + 1), invSucc (T.D.N0 + 1))))

/-- The tail bound, to be multiplied by `‖1/(s−1)‖`. -/
def ztTail (σ1 σ2 τ1 τ2 : Q) (T : ZT) : Q :=
  tailQ T.D.S T.D.N0 (emSBk (σ2 + τ2) (ztDd σ1 σ2 τ1 τ2 T.c) T.c) ((zdD T.D).p2 * ztE T)

/-- The total error: the top term of the product, the Taylor remainders and the tail. -/
def ztErr (σ1 σ2 τ1 τ2 : Q) (T : ZT) : Q :=
  rup PRC ((bxNrm (qkB T T.K) * qpw (ztDd σ1 σ2 τ1 τ2 T.c) (T.K + 1) +
    (bxNrm (sm1Box3 σ1 σ2 τ1 τ2) * (ztHerr T + Q.abs (invSucc 1) * ztPerr T) +
      qcNrm (qcR (mq (T.D.N0 + 1 + 1))) * ztPerr T)) + 2 * Q.abs (ztTail σ1 σ2 τ1 τ2 T))

/-- **The box of `(s − 1) ζ(s)` over the tile.** -/
def zgBox3 (σ1 σ2 τ1 τ2 : Q) (T : ZT) : ZBox :=
  zbAdd (zbAdd (hornB (gcB T) (ztDel σ1 σ2 τ1 τ2 T.c) T.K) (ztT3 σ1 σ2 τ1 τ2 T)) (errB (ztErr σ1 σ2 τ1 τ2 T))

/-- **The check of a tile** (besides the per-term checks `ZTTerms T`). -/
def zgOK3 (σ1 σ2 τ1 τ2 : Q) (T : ZT) : Bool :=
  decide (Q.Le 0 σ1) && decide (Q.Le 0 τ1) && decide (Q.Le 0 T.c.1) && decide (Q.Le 0 T.c.2) &&
  decide (Q.Le (σ2 + τ2) (mq T.D.S)) && decide (T.D.S + 2 ≤ T.D.N0 + 2) && decide (Q.Le (qcNrm T.c) (σ2 + τ2)) &&
  decide (Q.Le (ztDd σ1 σ2 τ1 τ2 T.c * (zdD T.D).l2) T.xm) && expOK T.xm (kE T.xm)

theorem inZB_errB {z : Cx} {e : Q} (h : R.Le (norm z) (R.ofQ e)) : InZB z (errB e) := inZB_of_norm h

theorem tchk_c {c : CQ} (hc1 : Q.Le 0 c.1) (hc2 : Q.Le 0 c.2) {n : Nat} {d : TD} {b : ZBox}
    (h : tchk c.1 c.2 n d b = true) : InZB (npow (cqc c) n) b :=
  tchk_spec (s := cqc c) (R.eqv_refl _) (R.eqv_refl _) hc1 hc2 h

theorem tchk_l {σ τ : Q} {n : Nat} {d : TD} {b : ZBox} (h : tchk σ τ n d b = true) :
    R.Le (R.ofQ d.l1) (R.lnat n) ∧ R.Le (R.lnat n) (R.ofQ d.l2) := by
  simp only [tchk, tdOK, Bool.and_eq_true] at h
  exact td_l h.1.1.1

theorem tchk_mod {σ τ : Q} (hσ : Q.Le 0 σ) {n : Nat} {d : TD} {b : ZBox} (h : tchk σ τ n d b = true) :
    R.Le (R.exp (-(R.ofQ σ * R.lnat n))) (R.ofQ d.p2) := by
  simp only [tchk, tdOK, Bool.and_eq_true] at h
  exact (td_mod hσ h.1.1.1 h.1.1.2).2

section Tile

variable {s : Cx} {σ1 σ2 τ1 τ2 : Q} (hx1 : R.Le (R.ofQ σ1) s.re) (hx2 : R.Le s.re (R.ofQ σ2))
  (ht1 : R.Le (R.ofQ τ1) s.im) (ht2 : R.Le s.im (R.ofQ τ2))

include hx1 hx2 ht1 ht2

set_option linter.unusedSectionVars false

theorem ztile_dbound (T : ZT) (h : zgOK3 σ1 σ2 τ1 τ2 T = true) (a : Apart0 (s + -ofR (R.ofQ 1))) :
    DBound (fun m => emterm s (T.D.N0 + 1 + m)) (emK T.D.S a.k) 0 := by
  simp only [zgOK3, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hσ, hτ⟩, hc1⟩, hc2⟩, hSq⟩, hN0⟩, hcn⟩, hxm⟩, hEo⟩ := h
  exact emtail_dbound (R.le_trans (norm_s3 hx1 hx2 ht1 ht2 hσ hτ) (R.ofQ_le hSq)) a.bound hN0
    (R.le_trans (R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le (Q.le_trans (by decide) (Q.add_le_add hσ (Q.le_refl _)))))
      (R.le_of_eqv_of_le (R.eqv_symm R.ofQ_add) (R.add_le_add hx1 (R.le_refl _))))

/-- **`(s − 1) ζ_E(s) ∈ zgBox3`** for every `s` of the tile. -/
theorem zetaG_box3 (T : ZT) (h : zgOK3 σ1 σ2 τ1 τ2 T = true) (hall : ZTTerms T)
    (a : Apart0 (s + -ofR (R.ofQ 1))) {K j : Nat} (hD : DBound (fun m => emterm s (T.D.N0 + 1 + m)) K j) :
    InZB ((s + -ofR (R.ofQ 1)) * zetaE T.D.N0 s a hD) (zgBox3 σ1 σ2 τ1 τ2 T) := by
  simp only [zgOK3, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hσ, hτ⟩, hc1⟩, hc2⟩, hSq⟩, hN0⟩, hcn⟩, hxm⟩, hEo⟩ := h
  have hE : R.Le (R.exp (R.ofQ T.xm)) (R.ofQ (ztE T)) := (expEnc_spec hEo).2
  have hnd := norm_del3 hx1 hx2 ht1 ht2 T.c
  have hdel := del_box3 hx1 hx2 ht1 ht2 T.c
  have hsB := norm_s3 hx1 hx2 ht1 ht2 hσ hτ
  have hS' : R.Le (norm s) (R.ofQ (mq T.D.S)) := R.le_trans hsB (R.ofQ_le hSq)
  have hbn : ∀ n, n ≤ T.D.N0 + 1 → InZB (npow (cqc T.c) n) (T.D.bs.getD n zb0) := fun n hn =>
    tchk_c hc1 hc2 (ztTerms_pt hall n hn)
  have hln : ∀ n, n ≤ T.D.N0 + 1 → R.Le (R.ofQ (T.D.ds.getD n td0).l1) (R.lnat n) ∧
      R.Le (R.lnat n) (R.ofQ (T.D.ds.getD n td0).l2) := fun n hn => tchk_l (ztTerms_pt hall n hn)
  have hl2 : ∀ n, n ≤ T.D.N0 + 1 → R.Le (R.lnat n) (R.ofQ (zdD T.D).l2) := fun n hn =>
    R.le_trans (R.lnat_le hn) (hln (T.D.N0 + 1) (Nat.le_refl _)).2
  have htk : ∀ n, n ≤ T.D.N0 + 1 → ∀ k, InZB (tcf T.c n k) (tkB T.D n k) := fun n hn k =>
    trB_spec (hbn n hn) (lamI_spec (hln n hn).1 (hln n hn).2 k)
  have hhs : ∀ k, InZB (hcf T.c k T.D.N0) (hsK T k) := fun k => by
    by_cases hk : k ≤ T.K
    · rw [hsK, if_pos hk]
      exact hs_spec T.D.N0 (fun n hn k _ => htk n (Nat.le_succ_of_le hn) k) (ztTerms_step hall) k hk
    · rw [hsK, if_neg hk]
      exact hcB_spec k T.D.N0 fun n hn => htk n (Nat.le_succ_of_le hn) k
  have hq : ∀ k, InZB (qcf T.c T.D.N0 k) (qkB T k) := fun k =>
    inZB_add (hhs k)
      (inZB_mulC (qcR (invSucc 1)) (htk _ (Nat.le_refl _) k))
  have hg : ∀ k, InZB (gcf T.c T.D.N0 k) (gcB T k) := fun k =>
    inZB_add (inZB_add (inZB_mulC _ (hq k)) (qsh_box hq k)) (inZB_mulC _ (htk _ (Nat.le_refl _) k))
  have hmain := hornB_spec hdel T.K (gcf T.c T.D.N0) (gcB T) hg
  have hPerr : R.Le (norm (npow s (T.D.N0 + 1) + -psumN (tcf T.c (T.D.N0 + 1)) (s + -cqc T.c) T.K))
      (R.ofQ (ztPerr T)) :=
    term_tay hnd (hl2 _ (Nat.le_refl _)) hxm hE (norm_le_of_box (hbn _ (Nat.le_refl _)))
  have hPB : InZB (npow s (T.D.N0 + 1)) (ztPB σ1 σ2 τ1 τ2 T) :=
    inZB_eqv (tl_split _ _) (inZB_add (hornB_spec hdel T.K _ _ (htk _ (Nat.le_refl _))) (inZB_errB hPerr))
  have hHerr : R.Le (norm (zsum s T.D.N0 + -psumN (fun k => hcf T.c k T.D.N0) (s + -cqc T.c) T.K))
      (R.ofQ (ztHerr T)) :=
    head_tay hnd hxm hE T.D.N0 (fun n hn => hbn n (Nat.le_succ_of_le hn)) (fun n hn => hl2 n (Nat.le_succ_of_le hn))
  have hT3 : InZB ((s * ofR (R.ofQ (invSucc 11))) * npow (s + ofR (R.ofQ 1)) (T.D.N0 + 1))
      (zbMul (trB (sgBox3 σ1 σ2 τ1 τ2) (invSucc 11, invSucc 11))
        (trB (ztPB σ1 σ2 τ1 τ2 T) (invSucc (T.D.N0 + 1), invSucc (T.D.N0 + 1)))) :=
    inZB_eqv (mul_respects (eqv_refl _) (eqv_symm (npow_succ_s s _)))
      (inZB_mul (trB_spec (s_box3 hx1 hx2 ht1 ht2) ⟨R.le_refl _, R.le_refl _⟩) (trB_spec hPB ⟨R.le_refl _, R.le_refl _⟩))
  have hm1 := sm1_box3 hx1 hx2 ht1 ht2
  have hmT := inZB_mul hm1 hT3
  have htop : R.Le (norm (qcf T.c T.D.N0 T.K * pow (s + -cqc T.c) (T.K + 1)))
      (R.ofQ (bxNrm (qkB T T.K) * qpw (ztDd σ1 σ2 τ1 τ2 T.c) (T.K + 1))) :=
    nmul (norm_le_of_box (hq T.K)) (norm_pow_le hnd _)
  have hQe : R.Le (norm ((zsum s T.D.N0 + ofR (R.ofQ (invSucc 1)) * npow s (T.D.N0 + 1)) +
      -psumN (qcf T.c T.D.N0) (s + -cqc T.c) T.K)) (R.ofQ (ztHerr T + Q.abs (invSucc 1) * ztPerr T)) :=
    R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects (eqv_refl _) (neg_respects (eqv_trans
      (psumN_add (fun k => hcf T.c k T.D.N0) (fun k => ofR (R.ofQ (invSucc 1)) * tcf T.c (T.D.N0 + 1) k) _ T.K)
      (add_respects (eqv_refl _) (psumN_smul _ _ _ _))))) (tl_qerr _ _ _ _ _)))
      (nadd hHerr (nmul (nofQ _) hPerr))
  have hEr : R.Le (norm ((s + -ofR (R.ofQ 1)) * ((zsum s T.D.N0 + ofR (R.ofQ (invSucc 1)) * npow s (T.D.N0 + 1)) +
      -psumN (qcf T.c T.D.N0) (s + -cqc T.c) T.K) + cqc (qcR (mq (T.D.N0 + 1 + 1))) *
        (npow s (T.D.N0 + 1) + -psumN (tcf T.c (T.D.N0 + 1)) (s + -cqc T.c) T.K)))
      (R.ofQ (bxNrm (sm1Box3 σ1 σ2 τ1 τ2) * (ztHerr T + Q.abs (invSucc 1) * ztPerr T) +
        qcNrm (qcR (mq (T.D.N0 + 1 + 1))) * ztPerr T)) :=
    nadd (nmul (norm_le_of_box hm1) hQe) (nmul (norm_cqc _) hPerr)
  have hMod : R.Le (R.exp (-(s.re * R.lnat (T.D.N0 + 1)))) (R.ofQ ((zdD T.D).p2 * ztE T)) := by
    refine mod_shift ?_ (R.le_trans (norm_nonneg _) hnd) (R.lnat_nonneg _) (hl2 _ (Nat.le_refl _)) hxm hE
      (tchk_mod hc1 (ztTerms_pt hall (T.D.N0 + 1) (Nat.le_refl _)))
    exact R.le_trans (R.le_of_eqv (RE.eqv [s.re, R.ofQ T.c.1] (e1 := .add (.var 1) (.neg (.var 0)))
      (e2 := .neg (.add (.var 0) (.neg (.var 1)))) fun v => by qringc))
      (R.le_trans (R.neg_le_abs _) (R.le_trans (abs_re_le (s + -cqc T.c)) hnd))
  have hTl := tail_fac hS' (R.le_trans (R.ofQ_le hσ) hx1) hN0 a
    (norm_emS_le2 hsB (R.le_trans (norm_cqc T.c) (R.ofQ_le hcn)) hnd) hD hMod
  have hmD : R.Le (norm ((s + -ofR (R.ofQ 1)) * dLim (fun m => emterm s (T.D.N0 + 1 + m)) hD))
      (R.ofQ (2 * Q.abs (ztTail σ1 σ2 τ1 τ2 T))) := by
    refine R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_left' (norm_nonneg _) (R.le_trans hTl
      (R.mul_le_mul_left' (norm_nonneg _) (R.ofQ_le (Q.le_abs_self _))))) ?_)
    exact R.le_trans (R.le_of_eqv (R.eqv_symm (R.mul_assoc _ _ _))) (R.le_of_le_of_eqv
      (R.mul_le_mul_nonneg (norm_mul_inv_two _ a) (R.ofQ_le (Q.abs_nonneg _))) (R.eqv_symm (ofQ_mul2 _ _)))
  have hNp : Eqv (npow (s + -ofR (R.ofQ 1)) (T.D.N0 + 1) * ((s + -ofR (R.ofQ 1)) * inv (s + -ofR (R.ofQ 1)) a))
      (cqc (qcR (mq (T.D.N0 + 1 + 1))) * npow s (T.D.N0 + 1)) :=
    eqv_trans (mul_respects (npow_sub_one s _) (mul_inv _ a)) (eqv_trans (mul_one_eqv _) (mul_comm _ _))
  unfold zetaE
  refine inZB_eqv (eqv_symm ?_) (inZB_add (inZB_add hmain hmT) (inZB_errB (R.le_trans (nadd (nadd htop hEr) hmD)
    (R.ofQ_le (rup_ge _ _)))))
  refine eqv_trans (tl_G1 _ _ _ _ _ _ _) (eqv_trans (add_respects (add_respects ?_ (eqv_refl _)) (eqv_refl _))
    (tl_G4 _ _ _ _ _))
  refine eqv_trans (add_respects (eqv_refl _) hNp) (eqv_trans (tl_G2 _ _ (psumN (qcf T.c T.D.N0) (s + -cqc T.c) T.K)
    _ _ (psumN (tcf T.c (T.D.N0 + 1)) (s + -cqc T.c) T.K)) (add_respects ?_ (eqv_refl _)))
  exact eqv_trans (add_respects (eqv_trans (mul_respects (tl_m1 s T.c) (eqv_refl _)) (psumN_mul_lin _ _ _ _))
    (eqv_symm (psumN_smul _ _ _ _))) (eqv_trans (tl_G3 _ _ _) (add_respects (eqv_symm (psumN_add
      (fun k => cqc (T.c.1 + -1, T.c.2) * qcf T.c T.D.N0 k + qsh (qcf T.c T.D.N0) k)
      (fun k => cqc (qcR (mq (T.D.N0 + 1 + 1))) * tcf T.c (T.D.N0 + 1) k) _ T.K)) (eqv_refl _)))

end Tile

/-! ## The theorems -/

/-- **`(s − 1) ζ(s) ∈ zgBox3`** for every `s` with `σ₁ ≤ Re s ≤ σ₂`, `τ₁ ≤ Im s ≤ τ₂` and any strip data. -/
theorem ztile_G {σ1 σ2 τ1 τ2 : Q} (T : ZT) (h : zgOK3 σ1 σ2 τ1 τ2 T = true) (hall : ZTTerms T)
    {s : Cx} (hx1 : R.Le (R.ofQ σ1) s.re) (hx2 : R.Le s.re (R.ofQ σ2)) (ht1 : R.Le (R.ofQ τ1) s.im)
    (ht2 : R.Le s.im (R.ofQ τ2)) {j S : Nat} (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S)))
    (a : Apart s (ofR (R.ofQ 1))) : InZB (zeta1 j S s hs hS) (zgBox3 σ1 σ2 τ1 τ2 T) :=
  inZB_eqv (eqv_symm (eqv_trans (eqv_symm (zeta1_eq hs hS a)) (mul_respects (eqv_refl _)
    (zetaE_eqv_zetaC hs hS a (ztile_dbound hx1 hx2 ht1 ht2 T h a))))) (zetaG_box3 hx1 hx2 ht1 ht2 T h hall a _)

/-- The check of a tile for `ζ` itself: moreover the box of `s − 1` excludes `0`. -/
def zdOK3 (σ1 σ2 τ1 τ2 : Q) (T : ZT) : Bool := zgOK3 σ1 σ2 τ1 τ2 T && zbInvOKX (sm1Box3 σ1 σ2 τ1 τ2)

/-- **The box of `ζ(s)` over the tile**: the box of `(s − 1) ζ(s)` divided by the box of `s − 1`. -/
def zdBox3 (σ1 σ2 τ1 τ2 : Q) (T : ZT) : ZBox := zbMul (zgBox3 σ1 σ2 τ1 τ2 T) (zbInvX (sm1Box3 σ1 σ2 τ1 τ2))

/-- **`ζ(s) ∈ zdBox3`** for every `s` with `σ₁ ≤ Re s ≤ σ₂`, `τ₁ ≤ Im s ≤ τ₂` and any strip data. -/
theorem ztile_box {σ1 σ2 τ1 τ2 : Q} (T : ZT) (h : zdOK3 σ1 σ2 τ1 τ2 T = true) (hall : ZTTerms T)
    {s : Cx} (hx1 : R.Le (R.ofQ σ1) s.re) (hx2 : R.Le s.re (R.ofQ σ2)) (ht1 : R.Le (R.ofQ τ1) s.im)
    (ht2 : R.Le s.im (R.ofQ τ2)) {j S : Nat} (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S)))
    (a : Apart s (ofR (R.ofQ 1))) : InZB (zetaC j S s hs hS a) (zdBox3 σ1 σ2 τ1 τ2 T) := by
  simp only [zdOK3, Bool.and_eq_true] at h
  exact inZB_eqv (eqv_trans (mul_respects (eqv_symm (zeta1_eq hs hS a)) (eqv_refl _)) (eqv_trans (tl_zc _ _ _)
    (eqv_trans (mul_respects (eqv_refl _) (mul_inv _ a)) (mul_one_eqv _))))
    (inZB_mul (ztile_G T h.1 hall hx1 hx2 ht1 ht2 hs hS a) (inZB_invX a h.2 (sm1_box3 hx1 hx2 ht1 ht2)))

/-- The lower-bound check for `(s − 1) ζ(s)`: the tile check and `0` at distance `≥ q` from the box. -/
def zgLow (σ1 σ2 τ1 τ2 : Q) (T : ZT) (q : Q) : Bool :=
  zgOK3 σ1 σ2 τ1 τ2 T && decide (Q.Le q (boxLow (zgBox3 σ1 σ2 τ1 τ2 T)))

/-- The lower-bound check for `ζ(s)`. -/
def ztLow (σ1 σ2 τ1 τ2 : Q) (T : ZT) (q : Q) : Bool :=
  zdOK3 σ1 σ2 τ1 τ2 T && decide (Q.Le q (boxLow (zdBox3 σ1 σ2 τ1 τ2 T)))

/-- **`q ≤ ‖(s − 1) ζ(s)‖` on the tile.** -/
theorem ztile_G_low {σ1 σ2 τ1 τ2 : Q} (T : ZT) {q : Q} (h : zgLow σ1 σ2 τ1 τ2 T q = true)
    (hall : ZTTerms T) {s : Cx} (hx1 : R.Le (R.ofQ σ1) s.re) (hx2 : R.Le s.re (R.ofQ σ2))
    (ht1 : R.Le (R.ofQ τ1) s.im) (ht2 : R.Le s.im (R.ofQ τ2)) {j S : Nat} (hs : ZStrip j s)
    (hS : R.Le (norm s) (R.ofQ (mq S))) (a : Apart s (ofR (R.ofQ 1))) :
    R.Le (R.ofQ q) (norm (zeta1 j S s hs hS)) := by
  simp only [zgLow, Bool.and_eq_true, decide_eq_true_eq] at h
  exact R.le_trans (R.ofQ_le h.2) (boxLow_spec (ztile_G T h.1 hall hx1 hx2 ht1 ht2 hs hS a))

/-- **`q ≤ ‖ζ(s)‖` on the tile.** -/
theorem ztile_low {σ1 σ2 τ1 τ2 : Q} (T : ZT) {q : Q} (h : ztLow σ1 σ2 τ1 τ2 T q = true)
    (hall : ZTTerms T) {s : Cx} (hx1 : R.Le (R.ofQ σ1) s.re) (hx2 : R.Le s.re (R.ofQ σ2))
    (ht1 : R.Le (R.ofQ τ1) s.im) (ht2 : R.Le s.im (R.ofQ τ2)) {j S : Nat} (hs : ZStrip j s)
    (hS : R.Le (norm s) (R.ofQ (mq S))) (a : Apart s (ofR (R.ofQ 1))) :
    R.Le (R.ofQ q) (norm (zetaC j S s hs hS a)) := by
  simp only [ztLow, Bool.and_eq_true, decide_eq_true_eq] at h
  exact R.le_trans (R.ofQ_le h.2) (boxLow_spec (ztile_box T h.1 hall hx1 hx2 ht1 ht2 hs hS a))

end Cx

end TDLean.Constructive
