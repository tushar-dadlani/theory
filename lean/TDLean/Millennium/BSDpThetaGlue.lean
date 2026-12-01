import TDLean.Millennium.BSDpThetaQ2
import TDLean.Millennium.BSDpMellin3

/-!
# BSD for `E_p : y² = x³ − p²x`: the theta functional equation and the entire continuation of `L(E_p, s)`,
uniform in the odd prime `p`, conditional on the lattice Poisson identity, choice-free

`E_p` is the `χ_p`-twist of `32a2`, conductor `N = 32p²`. Its lattice coefficients are
`Cx.cPL p n = Σ_{a² + b² = n} TP p (a, b)·a` (`CxBSDpDefs`). For any `c` with `c(m+1) = cPL p (m+1)` and
`hc : CBd c B`:

* `Phi_latP` (`BSDpThetaQ2`): `Φ(v) = Σ c(n) e^{−βn eᵛ}` is the lattice sum `LatP p (TP p)` at `v − (3/2) log 2`;
* `LatRotP` (`BSDpThetaQ2`): the dual lattice sum is the original one rotated by `1 + i`, with the factor
  `4 χ_p(2)` (`χ_p(2n) = χ_p(2) χ_p(n)`, `chiMul2P`);
* the **hypothesis** `LatPoissonP p s` (the shape of `Cx.Lat41_transform` of `CxBSD41Ft`, with `13448 = 8·41²`
  replaced by `s·8p²`, `s = ±1`): `LatP p (TP p) (−u − log 4p) = e^{2(u − log 4p)} s 8p² LatP p (TqP p) (u − log 4p)`;

give
* **`PhiP_feq`**: `Φ(−u − log p) = ε e^{2u} Φ(u − log p)` with **`ε = s χ_p(2)`**, i.e. with
  `Ψ(u) = Φ(u − log p) = Σ c(n) e^{−2πn eᵘ/√N}`, `Ψ(−u) = ε e^{2u} Ψ(u)` (`ThetaFEP p ε c hc`);
* **`L_Wp_continuation`**: `Λ(w) = I(w) + ε I(2 − w)` is holomorphic on every disk, `Λ(2 − w) = ε Λ(w)`, and
  `Λ(w) = (√N/2π)^w Γ(w) Σ c(n) n^{−w}` on `Re w ≥ 3 + 1/(j+1)`.

The root number `ε = s χ_p(2)`; with `s = χ_p(−1)` (`+1` iff `p ≡ 1 mod 4`) this is `χ_p(−2)`.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.unusedSimpArgs false

/-! ## The hypothesis: the lattice Poisson identity -/

/-- **The lattice Poisson identity for `E_p`** (a hypothesis here), with sign `s`:
  `LatP p (TP p) (−u − log 4p) = e^{(3/2)(u − log 4p)} e^{(1/2)(u − log 4p)} · s 8p² · LatP p (TqP p) (u − log 4p)`. -/
abbrev LatPoissonP (p : Nat) (s : Int) : Prop :=
  ∀ u : R, Eqv (LatP p (TP p) (-u + -R.lnat (4 * p - 1)))
    ((ofR (R.exp (R.ofQ (mq 3 * invSucc 1) * (u + -R.lnat (4 * p - 1)))) *
      ofR (R.exp (R.ofQ (invSucc 1) * (u + -R.lnat (4 * p - 1))))) * ofZ (s * (8 * p * p)) *
      LatP p (TqP p) (u + -R.lnat (4 * p - 1)))

/-! ## The lattice sums respect the argument -/

theorem qt_respP {t t' : R} (h : R.Eqv t t') (m : Nat) : Eqv (qt t m) (qt t' m) :=
  ofR_respects' (R.exp_respects (R.neg_respects (R.mul_respects (R.eqv_refl _) (R.exp_respects h))))

theorem LatP_resp (p : Nat) (U : Nat → Nat → Int) {t t' : R} (h : R.Eqv t t') : Eqv (LatP p U t) (LatP p U t') := by
  have hW : ∀ w hw, Eqv (Psw41 w hw t) (Psw41 w hw t') := fun w hw =>
    dLim_congr _ _ fun m => mul_respects (eqv_refl _) (qt_respP h m)
  have hO : ∀ w hw, Eqv (Pso41 w hw t) (Pso41 w hw t') := fun w hw =>
    dLim_congr _ _ fun m => mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (qt_respP h m))
  unfold LatP
  refine esum_respects' fun r _ => esum_respects' fun s _ => mul_respects (eqv_refl _) (mul_respects ?_ ?_)
  · unfold Ocl41; exact add_respects (hO _ _) (neg_respects (hO _ _))
  · unfold Ecl41; exact add_respects (eqv_refl _) (add_respects (hW _ _) (hW _ _))

/-! ## Logarithms -/

/-- `log 4p = log 2 + log 2 + log p`. -/
theorem l4pP {p : Nat} (hp : 1 ≤ p) : R.Eqv (R.lnat (4 * p - 1)) (R.lnat 1 + R.lnat 1 + R.lnat (p - 1)) := by
  have e1 := lnat_add 1 1
  have e2 := lnat_add ((1 + 1) * (1 + 1) - 1) (p - 1)
  have e3 : ((1 + 1) * (1 + 1) - 1 + 1) * (p - 1 + 1) - 1 = 4 * p - 1 := by
    rw [show (1 + 1) * (1 + 1) - 1 + 1 = 4 by rfl, show p - 1 + 1 = p by omega]
  rw [e3] at e2
  exact R.eqv_symm (R.eqv_trans (R.add_respects e1 (R.eqv_refl _)) e2)

/-- `e^{log 2 + log 4p + log 4p} = 2·4p·4p`. -/
theorem exp32P {p : Nat} (hp : 1 ≤ p) :
    R.Eqv (R.exp (R.lnat 1 + R.lnat (4 * p - 1) + R.lnat (4 * p - 1)))
      (R.ofQ (mq 2) * R.ofQ (mq (4 * p)) * R.ofQ (mq (4 * p))) := by
  have h4 := R.exp_lnat (4 * p - 1)
  rw [show 4 * p - 1 + 1 = 4 * p by omega] at h4
  exact R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.eqv_trans (R.exp_add _ _)
    (R.mul_respects (R.exp_lnat 1) h4)) h4)

/-! ## The constant -/

/-- **The constant**: `e^{(3/2)t} e^{(1/2)t} · s8p² · 4χ_p(2) = s χ_p(2) e^{2u}` at `t = u − (1/2) log 2 − log 4p`. -/
theorem feq_constP {p : Nat} (hp : 1 ≤ p) (s χ : Int) (u : R) (X : Cx) :
    Eqv ((ofR (R.exp (R.ofQ (mq 3 * invSucc 1) * (u + -(R.ofQ (invSucc 1) * R.lnat 1) + -R.lnat (4 * p - 1)))) *
        ofR (R.exp (R.ofQ (invSucc 1) * (u + -(R.ofQ (invSucc 1) * R.lnat 1) + -R.lnat (4 * p - 1))))) *
        ofZ (s * (8 * p * p)) * (ofZ (4 * χ) * X))
      (ofZ (s * χ) * (exp (ofR (R.ofQ (mq 2) * u)) * X)) := by
  have e1 : R.Eqv (R.exp (R.ofQ (mq 3 * invSucc 1) * (u + -(R.ofQ (invSucc 1) * R.lnat 1) + -R.lnat (4 * p - 1))) *
      R.exp (R.ofQ (invSucc 1) * (u + -(R.ofQ (invSucc 1) * R.lnat 1) + -R.lnat (4 * p - 1))))
      (R.exp (R.ofQ (mq 2) * u) * R.exp (-(R.lnat 1 + R.lnat (4 * p - 1) + R.lnat (4 * p - 1)))) := by
    refine R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects ?_) (R.exp_add _ _))
    exact RE.eqv [u, R.lnat 1, R.lnat (4 * p - 1)]
      (e1 := .add (.mul (.const (mq 3 * invSucc 1)) (.add (.add (.var 0) (.neg (.mul (.const (invSucc 1)) (.var 1))))
          (.neg (.var 2))))
        (.mul (.const (invSucc 1)) (.add (.add (.var 0) (.neg (.mul (.const (invSucc 1)) (.var 1))))
          (.neg (.var 2)))))
      (e2 := .add (.mul (.const (mq 2)) (.var 0)) (.neg (.add (.add (.var 1) (.var 2)) (.var 2)))) fun v => by qrc
  generalize hZ0 : R.lnat 1 + R.lnat (4 * p - 1) + R.lnat (4 * p - 1) = Z0 at e1
  have eW := exp32P hp
  rw [hZ0] at eW
  have eZW : R.Eqv (R.exp (-Z0) * R.exp Z0) (R.ofQ 1) := R.eqv_trans (R.mul_comm _ _) (R.exp_mul_exp_neg _)
  have hK : Eqv (ofZ (s * (8 * p * p)) * ofZ (4 * χ)) (ofZ (s * χ) * ofR (R.exp Z0)) := by
    refine eqv_trans (eqv_symm (ofZ_mul _ _)) ?_
    rw [show s * (8 * (p : Int) * p) * (4 * χ) = (s * χ) * (2 * ((4 * p : Nat) : Int) * ((4 * p : Nat) : Int)) by
      push_cast; ring]
    refine eqv_trans (ofZ_mul _ _) (mul_respects (eqv_refl _) ?_)
    refine eqv_trans (ofZ_mul _ _) (eqv_trans (mul_respects (ofZ_mul _ _) (eqv_refl _)) ?_)
    refine eqv_trans ?_ (ofR_respects' (R.eqv_symm eW))
    refine eqv_symm (eqv_trans (ofR_mul' _ _) (mul_respects (ofR_mul' _ _) (eqv_refl _)))
  refine eqv_trans ?_ (mul_respects (eqv_refl _) (mul_respects (eqv_symm (exp_ofR _)) (eqv_refl _)))
  refine eqv_trans (mul_respects (mul_respects (eqv_trans (eqv_symm (ofR_mul' _ _)) (ofR_respects' e1))
    (eqv_refl _)) (eqv_refl _)) ?_
  refine eqv_trans (mul_respects (mul_respects (ofR_mul' _ _) (eqv_refl _)) (eqv_refl _)) ?_
  generalize R.exp (R.ofQ (mq 2) * u) = Y
  have e3 : Eqv ((ofR Y * ofR (R.exp (-Z0))) * ofZ (s * (8 * p * p)) * (ofZ (4 * χ) * X))
      ((ofR (R.exp (-Z0)) * (ofZ (s * (8 * p * p)) * ofZ (4 * χ))) * (ofR Y * X)) :=
    CE.eqv [ofR Y, ofR (R.exp (-Z0)), ofZ (s * (8 * p * p)), ofZ (4 * χ), X]
      (e1 := .mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.mul (.var 3) (.var 4)))
      (e2 := .mul (.mul (.var 1) (.mul (.var 2) (.var 3))) (.mul (.var 0) (.var 4)))
      (fun v => by cering) (fun v => by cering)
  refine eqv_trans e3 (eqv_trans (mul_respects (mul_respects (eqv_refl _) hK) (eqv_refl _)) ?_)
  have e4 : Eqv ((ofR (R.exp (-Z0)) * (ofZ (s * χ) * ofR (R.exp Z0))) * (ofR Y * X))
      (ofZ (s * χ) * (ofR Y * ((ofR (R.exp (-Z0)) * ofR (R.exp Z0)) * X))) :=
    CE.eqv [ofR (R.exp (-Z0)), ofZ (s * χ), ofR (R.exp Z0), ofR Y, X]
      (e1 := .mul (.mul (.var 0) (.mul (.var 1) (.var 2))) (.mul (.var 3) (.var 4)))
      (e2 := .mul (.var 1) (.mul (.var 3) (.mul (.mul (.var 0) (.var 2)) (.var 4))))
      (fun v => by cering) (fun v => by cering)
  refine eqv_trans e4 (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) ?_))
  refine eqv_trans (mul_respects (eqv_trans (eqv_symm (ofR_mul' _ _)) (ofR_respects' eZW)) (eqv_refl _)) ?_
  exact CE.eqv [X] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) (fun v => by cering) (fun v => by cering)

/-! ## The functional equation -/

/-- **The theta functional equation of `y² = x³ − p²x`, root number `ε = s χ_p(2)`**, from the lattice Poisson
  identity: `Φ(−u − log p) = ε e^{2u} Φ(u − log p)` for every real `u`, `Φ(v) = Σ c(n) e^{−βn eᵛ}`, for every
  `c` with `c(m+1) = cPL p (m+1)`. -/
theorem PhiP_feq {p : Nat} (hp : IsPrime p) (h3 : 3 ≤ p) {s : Int} (hF : LatPoissonP p s) {c : Nat → Int}
    (hcc : ∀ m, c (m + 1) = cPL p (m + 1)) {B : Nat} (hc : CBd c B) : ThetaFEP p (s * chiP p 2) c hc := fun u => by
  have hp1 : 1 ≤ p := by omega
  have hp0 : 0 < p := by omega
  have L4 := l4pP hp1
  have a1 : R.Eqv (tU41 (-u + -R.lnat (p - 1))) (-(u + -(R.ofQ (invSucc 1) * R.lnat 1)) + -R.lnat (4 * p - 1)) := by
    refine R.eqv_trans ?_ (R.add_respects (R.eqv_refl _) (R.neg_respects (R.eqv_symm L4)))
    exact RE.eqv [u, R.lnat 1, R.lnat (p - 1)]
      (e1 := .add (.add (.add (.neg (.var 0)) (.neg (.var 2))) (.neg (.mul (.const (mq 5 * invSucc 1)) (.var 1)))) (.var 1))
      (e2 := .add (.neg (.add (.var 0) (.neg (.mul (.const (invSucc 1)) (.var 1))))) (.neg (.add (.add (.var 1) (.var 1)) (.var 2))))
      fun v => by qrc
  have a2 : R.Eqv (u + -(R.ofQ (invSucc 1) * R.lnat 1) + -R.lnat (4 * p - 1)) (tU41 (u + -R.lnat 1 + -R.lnat (p - 1))) := by
    refine R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects L4)) ?_
    exact RE.eqv [u, R.lnat 1, R.lnat (p - 1)]
      (e1 := .add (.add (.var 0) (.neg (.mul (.const (invSucc 1)) (.var 1)))) (.neg (.add (.add (.var 1) (.var 1)) (.var 2))))
      (e2 := .add (.add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.var 2))) (.neg (.mul (.const (mq 5 * invSucc 1)) (.var 1)))) (.var 1))
      fun v => by qrc
  have a3 : R.Eqv (tU41 (u + -R.lnat 1 + -R.lnat (p - 1) + R.lnat 1)) (tU41 (u + -R.lnat (p - 1))) :=
    RE.eqv [u, R.lnat 1, R.lnat (p - 1)]
      (e1 := .add (.add (.add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.var 2))) (.var 1)) (.neg (.mul (.const (mq 5 * invSucc 1)) (.var 1)))) (.var 1))
      (e2 := .add (.add (.add (.var 0) (.neg (.var 2))) (.neg (.mul (.const (mq 5 * invSucc 1)) (.var 1)))) (.var 1))
      fun v => by qrc
  refine eqv_trans (Phi_latP hp0 hcc hc _) (eqv_trans (LatP_resp p (TP p) a1) ?_)
  refine eqv_trans (hF _) ?_
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans (LatP_resp p (TqP p) a2) (LatRotP hp h3 _))) ?_
  refine eqv_trans (feq_constP hp1 s (chiP p 2) u _) (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) ?_))
  exact eqv_trans (LatP_resp p (TP p) a3) (eqv_symm (Phi_latP hp0 hcc hc _))

/-- `χ_p(2) = ±1` for an odd prime `p`. -/
theorem chiP2_sq {p : Nat} (h3 : 3 ≤ p) : chiP p 2 * chiP p 2 = 1 := by
  unfold chiP
  rw [if_neg (by rw [Nat.mod_eq_of_lt (by omega)]; omega)]
  by_cases h : (2 % p) ^ ((p - 1) / 2) % p = 1
  · rw [if_pos h]; rfl
  · rw [if_neg h]; rfl

theorem rootP_sq {p : Nat} (h3 : 3 ≤ p) {s : Int} (hs : s * s = 1) : (s * chiP p 2) * (s * chiP p 2) = 1 := by
  have h2 := chiP2_sq h3
  have e : (s * chiP p 2) * (s * chiP p 2) = (s * s) * (chiP p 2 * chiP p 2) := by ring
  rw [e, hs, h2]; rfl

/-- **The entire continuation and functional equation of `L(y² = x³ − p²x, s)`, root number `ε = s χ_p(2)`,
  uniform in the odd prime `p`, conditional on the lattice Poisson identity `LatPoissonP p s`, choice-free**:
  for every `c` with `c(m+1) = cPL p (m+1)` and `CBd c B`, `Λ(w) = I(w) + ε I(2 − w)` is holomorphic on every
  disk, `Λ(2 − w) = ε Λ(w)`, and `Λ(w) = (√(32p²)/2π)^w Γ(w) Σ c(n) n^{−w}` on `Re w ≥ 3 + 1/(j+1)`. -/
theorem L_Wp_continuation {p : Nat} (hp : IsPrime p) (h3 : 3 ≤ p) {s : Int} (hs : s * s = 1)
    (hF : LatPoissonP p s) {c : Nat → Int} (hcc : ∀ m, c (m + 1) = cPL p (m + 1)) {B : Nat} (hc : CBd c B) :
    (∀ S : Nat, HoloOn (Ball S) (fun w _ => LamP p (s * chiP p 2) c hc w)) ∧
    (∀ w : Cx, Eqv (LamP p (s * chiP p 2) c hc (two + -w)) (ofZ (s * chiP p 2) * LamP p (s * chiP p 2) c hc w)) ∧
    ∀ {j S : Nat} {w : Cx} (hσ : SigB j w) (hS : R.Le (norm w) (R.ofQ (mq S))),
      Eqv (LamP p (s * chiP p 2) c hc w)
        ((exp (-(w * ofR (lB + -R.lnat (p - 1)))) * Gam 1 S w (zstripB hσ) hS) * LB c hc hσ) :=
  LamP_continuation p (s * chiP p 2) c hc (rootP_sq h3 hs) (PhiP_feq hp h3 hF hcc hc)

end TDLean.Millennium.BSD.MCx
