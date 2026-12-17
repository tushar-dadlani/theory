/-
  TDLean.Constructive.CxBeurlingNice -- **W1396: regular primes give a zero-free continuation** (move 21, explicit
  formula, step E7i).

  UNCONDITIONAL, and deliberately abstract. The condition on the primes is stated on the Dirichlet-series side: the
  prime series of the system is `log(1/(w − 1))` plus a function `G` that stays bounded on a region `D` reaching left of
  `Re w = 1` (for primes counted by `li(x) + O(x^β)` this holds on `Re w > β`; that translation is from the literature,
  not proved here). Equivalently `ζ_P(w)(w − 1) = e^{G(w)}`.
  * `Cx.zNice`: the continuation `e^{G(w)}/(w − 1)` on `D`, away from `w = 1`;
  * **`Cx.zNice_low`**: `|ζ_P(w)| ≥ 1/(2e^B(S+1)+1)` on all of `D`: an exponential has no zeros, so neither does the
    continuation;
  * `Cx.zNice_agree`, **`Cx.bsys_nice`**: for a W1392 system, wherever `ζ_P(w)(w − 1) = e^{G(w)}` holds, `ζ_P` is this
    zero-free continuation, with the same lower bound.
  The proof is short because the hypothesis carries the weight. For the ordinary primes, the condition with
  `β = 1/2 + ε` for every `ε` is equivalent to RH (`π(x) = li(x) + O(x^{1/2+ε})`, from the literature). So a condition on
  the primes alone that yields evenly spaced integers with `θ ≤ 1/2`, or a zero-free half-plane, is already of RH
  strength: this layer relocates the question to the primes, it does not answer it.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBeurlingLim
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

section Nice

variable {D : Cx → Prop} (Gr : (w : Cx) → D w → Cx) {B S : Nat}
  (hGr : ∀ w hw, R.Le (norm (Gr w hw)) (R.ofQ (mq B))) (hS : ∀ w, D w → R.Le (norm w) (R.ofQ (mq S)))

/-- **The continuation** `ζ_P(w) = e^{G(w)}/(w − 1)` on `D`, away from `w = 1`. -/
def zNice (w : Cx) (hw : D w) (a : Apart w (ofR (R.ofQ 1))) : Cx := exp (Gr w hw) * inv (w + -ofR (R.ofQ 1)) a

theorem nice_alg (E E' I W : Cx) (h1 : Eqv (E' * E) (ofR (R.ofQ 1))) (h2 : Eqv (W * I) (ofR (R.ofQ 1))) :
    Eqv ((E' * W) * (E * I)) (ofR (R.ofQ 1)) :=
  eqv_trans (CE.eqv [E, E', I, W] (e1 := .mul (.mul (.var 1) (.var 3)) (.mul (.var 0) (.var 2)))
    (e2 := .mul (.mul (.var 1) (.var 0)) (.mul (.var 3) (.var 2))) (fun v => by cering) (fun v => by cering))
    (eqv_trans (mul_respects h1 h2) (CE.eqv [] (e1 := .mul (.const 1) (.const 1)) (e2 := .const 1)
      (fun v => by simp only [CE.ri, RE.ev]; decide) (fun v => by simp only [CE.ri, RE.ev]; decide)))

include hGr hS in
/-- **No zeros on `D`**: `|ζ_P(w)| ≥ 1/(2e^B(S+1)+1)` uniformly, apart from `w = 1` or not. -/
theorem zNice_low (w : Cx) (hw : D w) (a : Apart w (ofR (R.ofQ 1))) :
    R.Le (R.ofQ (invSucc (2 * eB B * (S + 1)))) (norm (zNice Gr w hw a)) := by
  have hE : R.Le (norm (exp (-Gr w hw))) (R.ofQ (mq (2 * eB B))) :=
    norm_exp_ball (R.le_of_eqv_of_le (norm_neg _) (hGr w hw))
  have hW : R.Le (norm (w + -ofR (R.ofQ 1))) (R.ofQ (mq (S + 1))) :=
    R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (hS w hw) (R.le_of_eqv_of_le (norm_neg _) norm_one_le))
      (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq S)) (.const (mq 1))) (e2 := .const (mq (S + 1))) fun v => by qringc)))
  have hp := ev_nmul hE hW
  have hq : R.Le (R.ofQ (mq (2 * eB B)) * R.ofQ (mq (S + 1))) (R.ofQ (mq (2 * eB B * (S + 1) + 1))) :=
    R.le_of_eqv_of_le (RE.eqv [] (e1 := .mul (.const (mq (2 * eB B))) (.const (mq (S + 1))))
      (e2 := .const (mq (2 * eB B * (S + 1)))) fun v => by qringc)
      (R.ofQ_le (ofInt_le (Int.ofNat_le.2 (Nat.le_succ _))))
  have h1 : R.Le (R.ofQ 1) (R.ofQ (mq (2 * eB B * (S + 1) + 1)) * norm (zNice Gr w hw a)) :=
    R.le_of_eqv_of_le (R.eqv_symm norm_ofR_one) (R.le_of_eqv_of_le
      (norm_respects (eqv_symm (nice_alg _ _ _ _ (exp_neg_mul (Gr w hw)) (mul_inv _ a))))
      (norm_mul_le_of (R.le_trans hp hq)))
  refine div_out1 h1 (Q.le_of_eqv ?_)
  unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; push_cast; iring

/-- **Agreement**: where the prime-side zeta `F` satisfies `F(w)·(w − 1) = e^{G(w)}` (the prime series is
  `log(1/(w−1)) + G`), it equals the continuation. -/
theorem zNice_agree {F : Cx} {w : Cx} (hw : D w) (a : Apart w (ofR (R.ofQ 1)))
    (h : Eqv (F * (w + -ofR (R.ofQ 1))) (exp (Gr w hw))) : Eqv F (zNice Gr w hw a) :=
  eqv_trans (CE.eqv [F] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) (fun v => by cering) (fun v => by cering))
    (eqv_trans (mul_respects (eqv_refl F) (eqv_symm (mul_inv _ a))) (eqv_trans (CE.eqv [F, w + -ofR (R.ofQ 1),
      inv (w + -ofR (R.ofQ 1)) a] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2))
      (fun v => by cering) (fun v => by cering)) (mul_respects h (eqv_refl _))))

end Nice

/-- **For a generalized prime system** (W1392): if on a region `D` overlapping `Re w ≥ σ` the zeta `ζ_P = e^{L}`
  satisfies `ζ_P(w)(w − 1) = e^{G(w)}` with `G` bounded by `B`, then wherever both are defined `ζ_P` is the zero-free
  continuation, with `|ζ_P(w)| ≥ 1/(2e^B(S+1)+1)`. -/
theorem bsys_nice (P : BSys) {D : Cx → Prop} (Gr : (w : Cx) → D w → Cx) {B S : Nat}
    (hGr : ∀ w hw, R.Le (norm (Gr w hw)) (R.ofQ (mq B))) (hS : ∀ w, D w → R.Le (norm w) (R.ofQ (mq S)))
    {w : Cx} (hw : D w) (hwP : P.HP w) (a : Apart w (ofR (R.ofQ 1)))
    (h : Eqv (P.Z w hwP * (w + -ofR (R.ofQ 1))) (exp (Gr w hw))) :
    Eqv (P.Z w hwP) (zNice Gr w hw a) ∧ R.Le (R.ofQ (invSucc (2 * eB B * (S + 1)))) (norm (P.Z w hwP)) :=
  ⟨zNice_agree Gr hw a h, R.le_of_le_of_eqv (zNice_low Gr hGr hS w hw a) (R.eqv_symm (norm_respects (zNice_agree Gr hw a h)))⟩

end Cx

end TDLean.Constructive
