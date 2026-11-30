/-
  TDLean.Millennium.BSD800LOneCx1 -- **BSD, conductor 800, rank 1: the Dirichlet series is that of `W800`,
  `Λ(1) = 0`, and the derivative of `Λ`** (choice-free `L'(E, 1)`, part 1).

  For `E : y² = x³ − 25x` (`CF.W800`, Cremona 800) and `Λ(w) = I₈(w) − I₈(2 − w)` (`Lam800`, `BSD800Mellin3`):
  * **`c800_W800`**: `c800 n = χ₅(n) aₙ(32a2) = aₙ(W800)` for `n ≥ 1` (`CF.aN_W800`), so
    **`LB_W800`**: `Σ c800(n) n^{−w}` is the tower's `L(W800, w) = CF.Lsharp CF.W800 0 0`, and
    **`L_W800_cont'`**: the continuation of `BSD800ThetaGlue` with `L(W800, w)` itself;
  * **`Lam800_one`**: `Λ(1) = 0` (the functional equation `Λ(2 − w) = −Λ(w)` at the centre);
  * **`Lam800_hasDeriv`**: on every disk `‖w‖ ≤ S`, `Λ` has the derivative `Λ'(w) = I₈'(w) + I₈'(2 − w)`
    (`Lam800'`, `I₈'(v) = ∫_0^∞ u e^{vu} Ψ(u) du` is `IvC8'`), and **`Lam800'_one`**: `Λ'(1) = 2 I₈'(1)`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSD800ThetaGlue
import TDLean.Millennium.BSD800Coeff
import TDLean.Millennium.BSDLOneCx1

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false

/-! ## The coefficients are those of `W800` -/

theorem chi5v_chi5r : ∀ r, r < 5 → chi5v r = CF.chi5r r := by decide

/-- **`c800 n = aₙ(W800)`** for `n ≥ 1`. -/
theorem c800_W800 {n : Nat} (hn : 0 < n) : c800 n = CF.aN CF.W800 n := by
  rw [CF.aN_W800 hn]
  unfold c800 CF.chi5
  rw [chi5v_chi5r _ (Nat.mod_lt n (by decide))]

/-- **`Σ c800(n) n^{−w}` is the tower's `L(W800, w)`** on `Re w ≥ 3 + 1/(j+1)`. -/
theorem LB_W800 {j : Nat} {w : Cx} (hσ : SigB j w) :
    Eqv (LB c800 c800_bd hσ) (CF.Lsharp CF.W800 0 0 (zsharp_of hσ)) :=
  dLim_congr _ _ fun m => by
    show Eqv (ofZ (c800 (m + 1)) * npow w m) (cxInt (CF.aN CF.W800 (m + 1)) * npow w m)
    rw [c800_W800 (Nat.succ_pos m)]
    exact eqv_refl _

/-- **The entire continuation and functional equation (sign `−1`) of `L(W800, s)`, choice-free**:
  `Λ(w) = I₈(w) − I₈(2 − w)` is holomorphic on every disk, `Λ(2 − w) = −Λ(w)`, and
  `Λ(w) = (√800/2π)^w Γ(w) L(W800, w)` on `Re w ≥ 3 + 1/(j+1)`. -/
theorem L_W800_cont' :
    (∀ S : Nat, HoloOn (Ball S) (fun w _ => Lam800 c800 c800_bd w)) ∧
    (∀ w : Cx, Eqv (Lam800 c800 c800_bd (two + -w)) (-(Lam800 c800 c800_bd w))) ∧
    ∀ {j S : Nat} {w : Cx} (hσ : SigB j w) (hS : R.Le (norm w) (R.ofQ (mq S))),
      Eqv (Lam800 c800 c800_bd w)
        ((exp (-(w * ofR (lB + -R.lnat 4))) * Gam 1 S w (zstripB hσ) hS) *
          CF.Lsharp CF.W800 0 0 (zsharp_of hσ)) :=
  ⟨L_W800_continuation.1, L_W800_continuation.2.1, fun hσ hS =>
    eqv_trans (L_W800_continuation.2.2 hσ hS) (mul_respects (eqv_refl _) (LB_W800 hσ))⟩

section D800

variable (c : Nat → Int) {B : Nat} (hc : CBd c B)

/-! ## `Λ(1) = 0` -/

theorem Lam800_respects {v v' : Cx} (e : Eqv v v') : Eqv (Lam800 c hc v) (Lam800 c hc v') :=
  add_respects (IvC8_respects c hc e) (neg_respects (IvC8_respects c hc (add_respects (eqv_refl _)
    (neg_respects e))))

theorem req_zero_of_neg {a : R} (h : R.Eqv a (-a)) : R.Eqv a (R.ofQ 0) := by
  have e1 : R.Eqv a (R.ofQ ⟨1, 2, by decide⟩ * (a + a)) :=
    RE.eqv [a] (e1 := .var 0) (e2 := .mul (.const ⟨1, 2, by decide⟩) (.add (.var 0) (.var 0))) fun v => by qrc
  have e2 : R.Eqv (a + a) (a + -a) := R.add_respects (R.eqv_refl _) h
  refine R.eqv_trans e1 (R.eqv_trans (R.mul_respects (R.eqv_refl _) e2) ?_)
  exact RE.eqv [a] (e1 := .mul (.const ⟨1, 2, by decide⟩) (.add (.var 0) (.neg (.var 0)))) (e2 := .const 0)
    fun v => by qrc

theorem eqv_zero_of_neg {x : Cx} (h : Eqv x (-x)) : Eqv x (ofR (R.ofQ 0)) :=
  ⟨req_zero_of_neg h.1, req_zero_of_neg h.2⟩

/-- **`Λ(1) = 0`**: the centre is a zero of `Λ(w) = I₈(w) − I₈(2 − w)`. -/
theorem Lam800_one : Eqv (Lam800 c hc oneB) (ofR (R.ofQ 0)) :=
  eqv_zero_of_neg (eqv_trans (Lam800_respects c hc (eqv_symm two_one_B)) (Lam800_symm c hc oneB))

/-! ## The derivative -/

theorem IvC8'_respects {v v' : Cx} (e : Eqv v v') : Eqv (IvC8' c hc v) (IvC8' c hc v') :=
  dLim_congr _ _ fun n => intI_congr _ _ _ _ _ _ fun _ =>
    mul_respects (eqv_refl _) (Hv8_congr c hc e _ _ _)

/-- **`Λ'(w) = I₈'(w) + I₈'(2 − w)`**, `I₈'(v) = ∫_0^∞ u e^{vu} Ψ(u) du`. -/
def Lam800' (w : Cx) : Cx := IvC8' c hc w + IvC8' c hc (two + -w)

theorem lam8d_alg (a b : Cx) : Eqv (a + -(b * -(ofR (R.ofQ 1) * ofR (R.ofQ 1)))) (a + b) :=
  CE.eqv [a, b] (e1 := .add (.var 0) (.neg (.mul (.var 1) (.neg (.mul (.const 1) (.const 1))))))
    (e2 := .add (.var 0) (.var 1)) (fun v => by cering) (fun v => by cering)

/-- **`Λ` has the derivative `Λ'`** on every disk `‖w‖ ≤ S`, with an explicit modulus. -/
theorem Lam800_hasDeriv (S : Nat) :
    ∃ ω : Nat → Nat, HasDerivOnD (Ball S) (fun w _ => Lam800 c hc w) (fun w _ => Lam800' c hc w) ω := by
  have h := compD (D := Ball S) (E := Ball (2 + S))
    (fun e ha => R.le_of_eqv_of_le (norm_respects (eqv_symm e)) ha) (IvC8_hasDeriv c hc (2 + S))
    (fun e => IvC8_respects c hc e) (reflD2 S) (fun z hz => norm_twow hz) (B := IvB8' B (2 + S) + 1)
    (fun z hz => R.le_mq_up (IvC8'_bd c hc (norm_twow hz)) (Nat.le_succ _))
    (fun _ _ => R.le_mq_up norm_m11 (by omega))
  exact ⟨_, hasDerivOnD_congr (hasDerivOnD_congrG (addD (IvC8_hasDeriv c hc S) (negD h))
    fun z _ => lam8d_alg _ _) fun _ _ => eqv_refl _⟩

/-- **`Λ'(1) = 2 I₈'(1)`.** -/
theorem Lam800'_one : Eqv (Lam800' c hc oneB) (IvC8' c hc oneB + IvC8' c hc oneB) :=
  add_respects (eqv_refl _) (IvC8'_respects c hc two_one_B)

end D800

end TDLean.Millennium.BSD.MCx
