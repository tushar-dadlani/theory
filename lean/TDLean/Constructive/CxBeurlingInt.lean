/-
  TDLean.Constructive.CxBeurlingInt -- **W1393: evenly spaced generalized integers continue the zeta function past
  `Re w = 1`** (move 21, explicit formula, step E7f).

  UNCONDITIONAL. W1392 showed the Euler-product inputs of the explicit formula hold for any generalized prime system.
  This wave adds one assumption on the generalized integers: they are evenly spaced. Generalized integers are given
  as log-sizes `ℓ(k)` (`N_k = e^{ℓ(k)}`, repeated with multiplicity, any order), with
  `|ℓ(k) − log(k+1)| ≤ C(k+1)^{−τ}`, i.e. `N_k = (k+1)(1 + O((k+1)^{−τ}))`, so the counting function is
  `x + O(x^{θ})`, `θ = 1 − τ` (`Cx.ESys`). Then:
  * `ESys.F`: the terms `N_k^{−w} − (k+1)^{−w} = (k+1)^{−w}(e^{−w ε_k} − 1)`, `ε_k = ℓ(k) − log(k+1)`, with
    `|F| , |F'| ≤ c·|ε_k|(1 + L)²e^{L/(j+1)}e^{−σL}` and the second-order remainder `≤ c‖h‖²·(same)`
    (`ESys.F_bd`, `ESys.F'_bd`, `ESys.F_rem`, through `Cx.ev_brk`); **`Cx.ev_master`** turns
    `|ε_k|(1 + L)²e^{L/(j+1)}e^{−σL}` into `C(j+2)²(k+1)^{−1−1/(j+1)}` once `σ + τ ≥ 1 + 4/(j+1)`;
  * **`ESys.D_hasDeriv`**: `D(w) = Σ_k (N_k^{−w} − (k+1)^{−w})` is differentiable on `Re w ≥ σ`, `‖w‖ ≤ S`; for
    `τ > 0` this reaches below `Re w = 1`;
  * **`ESys.G_hasDeriv`**: the regular part `G = η + D` (`η = ζ − 1/(w−1)`, `Cx.eta_hasDeriv`) is differentiable on
    `Re w ≥ max(σ, 1/(j'+1))`, `‖w‖ ≤ S`, a region containing `w = 1`;
  * **`ESys.zetaP_tends`**: where the generalized-integer series converges, its partial sums `Σ_{k ≤ N} N_k^{−w}` tend
    to `1/(w − 1) + G(w)` (`zetaC + D`), with rate `4/(k+1)` past an explicit `N`.
  So `ζ_P(w) = Σ N_k^{−w}` continues to `Re w > θ` with only a simple pole at `w = 1`: the even spacing of the integers
  supplies what multiplicativity could not. What it still does not supply: continuation to the whole plane, a
  functional equation, or any statement about zeros in `θ < Re w < 1` (generalized systems whose integers are this
  regular can still have zeros there, Diamond–Montgomery–Vorhauer 2006, from the literature). Also not here: that
  these integers are the products of the primes of a W1392 system (`ζ_P = exp(Σ prime terms)` expanded).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBeurling
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Algebra -/

/-- `ofR ℓ = ofR L + ofR (ℓ − L)`. -/
theorem ev_split (ℓ L : R) : Eqv (ofR ℓ) (ofR L + ofR (ℓ + -L)) :=
  ⟨RE.eqv [ℓ, L] (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1)))) fun v => by qringc,
   RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun v => Q.eqv_refl _⟩

theorem ev_expsplit {A B Ep : Cx} (h : Eqv A (B + Ep)) (w : Cx) :
    Eqv (exp (-(A * w))) (exp (-(B * w)) * exp (-(Ep * w))) :=
  eqv_trans (exp_respects (eqv_trans (neg_respects (mul_respects h (eqv_refl w)))
    (CE.eqv [B, Ep, w] (e1 := .neg (.mul (.add (.var 0) (.var 1)) (.var 2)))
      (e2 := .add (.neg (.mul (.var 0) (.var 2))) (.neg (.mul (.var 1) (.var 2))))
      (fun v => by cering) (fun v => by cering)))) (exp_add _ _)

theorem ev_expsplit2 (B Ep s h : Cx) :
    Eqv (exp (-((B + Ep) * (s + h)))) (exp (-(B * s)) * exp (-(Ep * s)) * (exp (-(B * h)) * exp (-(Ep * h)))) := by
  have e1 : Eqv (-((B + Ep) * (s + h))) ((-(B * s) + -(Ep * s)) + (-(B * h) + -(Ep * h))) :=
    CE.eqv [B, Ep, s, h] (e1 := .neg (.mul (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3))))
      (e2 := .add (.add (.neg (.mul (.var 0) (.var 2))) (.neg (.mul (.var 1) (.var 2))))
        (.add (.neg (.mul (.var 0) (.var 3))) (.neg (.mul (.var 1) (.var 3)))))
      (fun v => by cering) (fun v => by cering)
  exact eqv_trans (exp_respects e1) (eqv_trans (exp_add _ _) (mul_respects (exp_add _ _) (exp_add _ _)))

theorem ev_expsplit3 (B s h : Cx) : Eqv (exp (-(B * (s + h)))) (exp (-(B * s)) * exp (-(B * h))) :=
  eqv_trans (exp_respects (CE.eqv [B, s, h] (e1 := .neg (.mul (.var 0) (.add (.var 1) (.var 2))))
    (e2 := .add (.neg (.mul (.var 0) (.var 1))) (.neg (.mul (.var 0) (.var 2))))
    (fun v => by cering) (fun v => by cering))) (exp_add _ _)

/-- The remainder identity: with `A = B + E`, `u = e^{−Bs}`, `v = e^{−Es}`, `b = e^{−Bh}`, `d = e^{−Eh}`. -/
theorem ev_rem_alg (u v b d B Ep h : Cx) :
    Eqv (u * v * (b * d) + -(u * b) + -(u * v + -u) + -((-((B + Ep) * (u * v)) + B * u) * h))
      (u * ((v + -ofR (R.ofQ 1)) * (b * d + -(ofR (R.ofQ 1) + -((B + Ep) * h))) +
        (b + -ofR (R.ofQ 1)) * (d + -ofR (R.ofQ 1)) + (d + -(ofR (R.ofQ 1) + -(Ep * h))))) :=
  CE.eqv [u, v, b, d, B, Ep, h]
    (e1 := .add (.add (.add (.mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
      (.neg (.mul (.var 0) (.var 2)))) (.neg (.add (.mul (.var 0) (.var 1)) (.neg (.var 0)))))
      (.neg (.mul (.add (.neg (.mul (.add (.var 4) (.var 5)) (.mul (.var 0) (.var 1))))
        (.mul (.var 4) (.var 0))) (.var 6))))
    (e2 := .mul (.var 0) (.add (.add (.mul (.add (.var 1) (.neg (.const 1)))
      (.add (.mul (.var 2) (.var 3)) (.neg (.add (.const 1) (.neg (.mul (.add (.var 4) (.var 5)) (.var 6)))))))
      (.mul (.add (.var 2) (.neg (.const 1))) (.add (.var 3) (.neg (.const 1)))))
      (.add (.var 3) (.neg (.add (.const 1) (.neg (.mul (.var 5) (.var 6))))))))
    (fun v => by cering) (fun v => by cering)

theorem ev_der_alg (u v B Ep : Cx) :
    Eqv (-((B + Ep) * (u * v)) + B * u) (u * (-(B * (v + -ofR (R.ofQ 1))) + -(Ep * v))) :=
  CE.eqv [u, v, B, Ep] (e1 := .add (.neg (.mul (.add (.var 2) (.var 3)) (.mul (.var 0) (.var 1))))
      (.mul (.var 2) (.var 0)))
    (e2 := .mul (.var 0) (.add (.neg (.mul (.var 2) (.add (.var 1) (.neg (.const 1))))) (.neg (.mul (.var 3) (.var 1)))))
    (fun v => by cering) (fun v => by cering)

theorem ev_val_alg (u v : Cx) : Eqv (u * v + -u) (u * (v + -ofR (R.ofQ 1))) :=
  CE.eqv [u, v] (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.var 0)))
    (e2 := .mul (.var 0) (.add (.var 1) (.neg (.const 1)))) (fun v => by cering) (fun v => by cering)

/-! ## Real inequalities -/

theorem ev_expB {x : R} {c : Nat} (h : R.Le x (R.ofQ (mq c))) : R.Le (R.exp x) (R.ofQ (mq (eB c))) :=
  R.le_trans (R.exp_mono h) (R.le_trans (R.le_abs_self' _) (R.abs_le_bound _))

theorem ev_le_add {a b : R} (hb : R.Le (R.ofQ 0) b) : R.Le a (a + b) :=
  R.le_of_eqv_of_le (RE.eqv [a] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qringc)
    (R.add_le_add (R.le_refl a) hb)

/-- `L ≤ (1 + L)²`. -/
theorem ev_L_le {L : R} (hL : R.Le (R.ofQ 0) L) : R.Le L ((R.ofQ 1 + L) * (R.ofQ 1 + L)) :=
  R.le_of_le_of_eqv (ev_le_add (b := R.ofQ 1 + (L + L * L)) (R.add_nonneg' (R.ofQ_le one_nonneg)
    (R.add_nonneg' hL (R.mul_self_nonneg L))))
    (RE.eqv [L] (e1 := .add (.var 0) (.add (.const 1) (.add (.var 0) (.mul (.var 0) (.var 0)))))
      (e2 := .mul (.add (.const 1) (.var 0)) (.add (.const 1) (.var 0))) fun v => by qringc)

/-- `1 ≤ (1 + L)²`. -/
theorem ev_one_le {L : R} (hL : R.Le (R.ofQ 0) L) : R.Le (R.ofQ 1) ((R.ofQ 1 + L) * (R.ofQ 1 + L)) :=
  R.le_of_le_of_eqv (ev_le_add (b := L + (L + L * L)) (R.add_nonneg' hL
    (R.add_nonneg' hL (R.mul_self_nonneg L))))
    (RE.eqv [L] (e1 := .add (.const 1) (.add (.var 0) (.add (.var 0) (.mul (.var 0) (.var 0)))))
      (e2 := .mul (.add (.const 1) (.var 0)) (.add (.const 1) (.var 0))) fun v => by qringc)

theorem ev_exp_ge1 {y : R} (hy : R.Le (R.ofQ 0) y) : R.Le (R.ofQ 1) (R.exp y) :=
  R.le_of_eqv_of_le (R.eqv_symm R.exp_zero) (R.exp_mono hy)

/-- `L + x ≤ (C + 1)(1 + L)` for `x ≤ C`. -/
theorem ev_Lx {L x : R} {C : Nat} (hL : R.Le (R.ofQ 0) L) (hx : R.Le x (R.ofQ (mq C))) :
    R.Le (L + x) (R.ofQ (mq (C + 1)) * (R.ofQ 1 + L)) :=
  R.le_trans (R.add_le_add (ev_le_add (a := L) (R.ofQ_le one_nonneg)) hx)
    (R.le_trans (ev_le_add (b := R.ofQ (mq C) * L) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg C)) hL))
      (R.le_of_eqv (RE.eqv [L] (e1 := .add (.add (.add (.var 0) (.const 1)) (.const (mq C))) (.mul (.const (mq C)) (.var 0)))
        (e2 := .mul (.const (mq (C + 1))) (.add (.const 1) (.var 0))) fun v => by qringc)))

/-- `(1 + L) e^{−L/(j+1)} ≤ j + 2`. -/
theorem ev_pk1 {L : R} (j : Nat) (hL : R.Le (R.ofQ 0) L) :
    R.Le ((R.ofQ 1 + L) * R.exp (-(L * R.ofQ (invSucc j)))) (R.ofQ (mq (j + 2))) := by
  have h1 : R.Le (R.exp (-(L * R.ofQ (invSucc j)))) (R.ofQ 1) :=
    R.le_of_le_of_eqv (R.exp_mono (R.le_of_le_of_eqv (R.neg_le_neg (R.mul_nonneg hL (R.ofQ_le (invSucc_nonneg j))))
      (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by simp only [RE.ev]; unfold Q.Eqv; rfl))) R.exp_zero
  have h2 := bgr_pk j hL
  generalize R.exp (-(L * R.ofQ (invSucc j))) = e at h1 h2 ⊢
  exact R.le_trans (R.le_of_eqv (RE.eqv [L, e] (e1 := .mul (.add (.const 1) (.var 0)) (.var 1))
    (e2 := .add (.var 1) (.mul (.var 0) (.var 1))) fun v => by qringc)) (R.le_trans (R.add_le_add h1 h2)
      (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.const (mq (j + 1)))) (e2 := .const (mq (j + 2)))
        fun v => by qringc)))

theorem ev_em1 {z : Cx} {a E : R} (ha : R.Le (norm z) a) (hE : R.Le (R.exp a) E) :
    R.Le (norm (exp z + -ofR (R.ofQ 1))) (a * E) :=
  R.le_trans (exp_rem0 z) (rmul_le2 ha (R.le_trans (R.exp_mono ha) hE) (R.le_trans (norm_nonneg z) ha)
    (R.exp_nonneg _))

theorem ev_em2 {z : Cx} {a E : R} (ha : R.Le (norm z) a) (hE : R.Le (R.exp a) E) :
    R.Le (norm (exp z + -(ofR (R.ofQ 1) + z))) (a * a * E) :=
  have h0 := R.le_trans (norm_nonneg z) ha
  R.le_trans (exp_rem_sharp z) (rmul_le2 (rmul_le2 ha ha h0 (norm_nonneg z)) (R.le_trans (R.exp_mono ha) hE)
    (R.mul_nonneg h0 h0) (R.exp_nonneg _))

theorem ev_nmul {z w : Cx} {a b : R} (ha : R.Le (norm z) a) (hb : R.Le (norm w) b) :
    R.Le (norm (z * w)) (a * b) :=
  R.le_trans (norm_mul_le z w) (rmul_le2 ha hb (R.le_trans (norm_nonneg z) ha) (norm_nonneg w))

theorem ev_exp3 (a b c : R) : R.Eqv (R.exp a * R.exp b * R.exp c) (R.exp (a + b + c)) :=
  R.eqv_symm (R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.exp_add _ _) (R.eqv_refl _)))

/-- **The master bound**: `x (1+L)² e^{L/(j+1)} e^{−σL} ≤ C(j+2)²(d+1)^{−1−1/(j+1)}` for `x ≤ C e^{−τL}`,
  `L = log(d+1)`, `σ + τ ≥ 1 + 4/(j+1)`. -/
theorem ev_master {x : R} {C j d : Nat} {σ τ : Q} (hσ : Q.Le (1 + mq 4 * invSucc j) (σ + τ))
    (hx : R.Le x (R.ofQ (mq C) * R.rpowNeg (R.ofQ τ) d)) :
    R.Le (x * (((R.ofQ 1 + R.lnat d) * (R.ofQ 1 + R.lnat d)) * R.exp (R.lnat d * R.ofQ (invSucc j))) *
        R.exp (-(R.lnat d * R.ofQ σ)))
      (R.ofQ (mq (C * ((j + 2) * (j + 2)))) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) d) := by
  have hL := R.lnat_nonneg d
  have hΛ : R.Le (R.ofQ 0) (((R.ofQ 1 + R.lnat d) * (R.ofQ 1 + R.lnat d)) * R.exp (R.lnat d * R.ofQ (invSucc j))) :=
    R.mul_nonneg (R.mul_self_nonneg _) (R.exp_nonneg _)
  have h1 := R.mul_le_mul_nonneg (R.mul_le_mul_nonneg hx hΛ) (R.exp_nonneg (-(R.lnat d * R.ofQ σ)))
  have ht : Q.Le (1 + invSucc j) (σ + τ + -(mq 3 * invSucc j)) := by
    refine Q.le_trans (Q.le_of_eqv ?_) (Q.add_le_add hσ (Q.le_refl _))
    unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den, mq, ofInt, invSucc,
      show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring
  have eexp : R.Eqv (R.rpowNeg (R.ofQ τ) d * R.exp (R.lnat d * R.ofQ (invSucc j)) * R.exp (-(R.lnat d * R.ofQ σ)))
      (R.exp (-(R.lnat d * R.ofQ (invSucc j))) * R.exp (-(R.lnat d * R.ofQ (invSucc j))) *
        R.exp (-(R.lnat d * R.ofQ (σ + τ + -(mq 3 * invSucc j))))) :=
    R.eqv_trans (ev_exp3 _ _ _) (R.eqv_trans (R.exp_respects (RE.eqv [R.lnat d]
      (e1 := .add (.add (.neg (.mul (.const τ) (.var 0))) (.mul (.var 0) (.const (invSucc j)))) (.neg (.mul (.var 0) (.const σ))))
      (e2 := .add (.add (.neg (.mul (.var 0) (.const (invSucc j)))) (.neg (.mul (.var 0) (.const (invSucc j)))))
        (.neg (.mul (.var 0) (.const (σ + τ + -(mq 3 * invSucc j)))))) fun v => by qringc)) (R.eqv_symm (ev_exp3 _ _ _)))
  have pk := ev_pk1 j hL
  have hpk0 : R.Le (R.ofQ 0) ((R.ofQ 1 + R.lnat d) * R.exp (-(R.lnat d * R.ofQ (invSucc j)))) :=
    R.mul_nonneg (R.add_nonneg' (R.ofQ_le one_nonneg) hL) (R.exp_nonneg _)
  have h2 := rmul_le2 (rmul_le2 pk pk (R.ofQ_le (ofInt_nonneg (j + 2))) hpk0) (bgr_tail j (R.le_refl (R.lnat d)) ht)
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg (j + 2))) (R.ofQ_le (ofInt_nonneg (j + 2))))
    (R.exp_nonneg (-(R.lnat d * R.ofQ (σ + τ + -(mq 3 * invSucc j)))))
  generalize R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) d = ρ at h2 ⊢
  generalize R.rpowNeg (R.ofQ τ) d = a1 at h1 eexp
  generalize R.exp (R.lnat d * R.ofQ (invSucc j)) = a2 at h1 eexp ⊢
  generalize R.exp (-(R.lnat d * R.ofQ σ)) = a3 at h1 eexp ⊢
  generalize R.exp (-(R.lnat d * R.ofQ (invSucc j))) = b1 at h2 eexp
  generalize R.exp (-(R.lnat d * R.ofQ (σ + τ + -(mq 3 * invSucc j)))) = b3 at h2 eexp
  generalize R.lnat d = L at *
  have E1 : R.Eqv (R.ofQ (mq C) * a1 * ((R.ofQ 1 + L) * (R.ofQ 1 + L) * a2) * a3)
      (R.ofQ (mq C) * ((R.ofQ 1 + L) * (R.ofQ 1 + L) * (a1 * a2 * a3))) :=
    RE.eqv [L, a1, a2, a3]
      (e1 := .mul (.mul (.mul (.const (mq C)) (.var 1)) (.mul (.mul (.add (.const 1) (.var 0)) (.add (.const 1) (.var 0))) (.var 2))) (.var 3))
      (e2 := .mul (.const (mq C)) (.mul (.mul (.add (.const 1) (.var 0)) (.add (.const 1) (.var 0)))
        (.mul (.mul (.var 1) (.var 2)) (.var 3)))) fun v => by qringc
  have E3 : R.Eqv (R.ofQ (mq C) * ((R.ofQ 1 + L) * (R.ofQ 1 + L) * (b1 * b1 * b3)))
      (R.ofQ (mq C) * ((R.ofQ 1 + L) * b1 * ((R.ofQ 1 + L) * b1) * b3)) :=
    RE.eqv [L, b1, b3]
      (e1 := .mul (.const (mq C)) (.mul (.mul (.add (.const 1) (.var 0)) (.add (.const 1) (.var 0))) (.mul (.mul (.var 1) (.var 1)) (.var 2))))
      (e2 := .mul (.const (mq C)) (.mul (.mul (.mul (.add (.const 1) (.var 0)) (.var 1)) (.mul (.add (.const 1) (.var 0)) (.var 1))) (.var 2)))
      fun v => by qringc
  have E4 : R.Eqv (R.ofQ (mq C) * (R.ofQ (mq (j + 2)) * R.ofQ (mq (j + 2)) * ρ)) (R.ofQ (mq (C * ((j + 2) * (j + 2)))) * ρ) :=
    RE.eqv [ρ] (e1 := .mul (.const (mq C)) (.mul (.mul (.const (mq (j + 2))) (.const (mq (j + 2)))) (.var 0)))
      (e2 := .mul (.const (mq (C * ((j + 2) * (j + 2))))) (.var 0)) fun v => by qringc
  exact R.le_trans h1 (R.le_trans (R.le_of_eqv (R.eqv_trans E1 (R.eqv_trans (R.mul_respects (R.eqv_refl _)
    (R.mul_respects (R.eqv_refl _) eexp)) E3))) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg C)) h2)
      (R.le_of_eqv E4)))

/-- **Evenly spaced generalized integers**: the `k`-th generalized integer `N_k = e^{ℓ(k)}` is within a factor
  `e^{C(k+1)^{−τ}}` of `k + 1`, i.e. `|N_k − (k+1)| ≲ C(k+1)^{1−τ}`, `θ = 1 − τ < 1` when `τ > 0`; plus a domain
  `Re w ≥ σ`, `‖w‖ ≤ S` with `σ + τ ≥ 1 + 4/(j+1)`. -/
structure ESys where
  ℓ : Nat → R
  τ : Q
  hτ : Q.Le 0 τ
  C : Nat
  hε : ∀ k, R.Le (R.abs (ℓ k + -R.lnat k)) (R.ofQ (mq C) * R.rpowNeg (R.ofQ τ) k)
  σ : Q
  S : Nat
  j : Nat
  hσ : Q.Le (1 + mq 4 * invSucc j) (σ + τ)

namespace ESys

variable (P : ESys)

/-- The domain `Re w ≥ σ`, `‖w‖ ≤ S`. -/
abbrev Dm (w : Cx) : Prop := R.Le (R.ofQ P.σ) w.re ∧ R.Le (norm w) (R.ofQ (mq P.S))

/-- `N_k^{−w} − (k+1)^{−w}`. -/
def F (w : Cx) (k : Nat) : Cx := exp (-(ofR (P.ℓ k) * w)) + -exp (-(ofR (R.lnat k) * w))

/-- Its derivative. -/
def F' (w : Cx) (k : Nat) : Cx :=
  -(ofR (P.ℓ k) * exp (-(ofR (P.ℓ k) * w))) + ofR (R.lnat k) * exp (-(ofR (R.lnat k) * w))

/-- `Φ = (1 + L)² e^{L/(j+1)}`. -/
abbrev Φ (k : Nat) : R := ((R.ofQ 1 + R.lnat k) * (R.ofQ 1 + R.lnat k)) * R.exp (R.lnat k * R.ofQ (invSucc P.j))

theorem x_C (k : Nat) : R.Le (R.abs (P.ℓ k + -R.lnat k)) (R.ofQ (mq P.C)) := by
  have h1 : R.Le (R.rpowNeg (R.ofQ P.τ) k) (R.ofQ 1) :=
    R.le_of_le_of_eqv (R.exp_mono (R.le_of_le_of_eqv (R.neg_le_neg (R.mul_nonneg (R.ofQ_le P.hτ) (R.lnat_nonneg k)))
      (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by simp only [RE.ev]; unfold Q.Eqv; rfl))) R.exp_zero
  exact R.le_trans (P.hε k) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg P.C)) h1)
    (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq P.C)) (.const 1)) (e2 := .const (mq P.C)) fun v => by qringc)))

theorem Φ_ge1 (k : Nat) : R.Le (R.ofQ 1) (P.Φ k) :=
  R.le_of_eqv_of_le (RE.eqv [] (e1 := .const 1) (e2 := .mul (.const 1) (.const 1)) fun _ => Q.eqv_refl _)
    (rmul_le2 (ev_one_le (R.lnat_nonneg k)) (ev_exp_ge1 (R.mul_nonneg (R.lnat_nonneg k) (R.ofQ_le (invSucc_nonneg _))))
      (R.mul_self_nonneg _) (R.ofQ_le one_nonneg))

theorem L_Φ (k : Nat) : R.Le (R.lnat k * R.exp (R.lnat k * R.ofQ (invSucc P.j))) (P.Φ k) :=
  R.mul_le_mul_nonneg (ev_L_le (R.lnat_nonneg k)) (R.exp_nonneg _)

theorem Φ_nonneg (k : Nat) : R.Le (R.ofQ 0) (P.Φ k) := R.mul_nonneg (R.mul_self_nonneg _) (R.exp_nonneg _)

theorem u_bd {s : Cx} (hs : P.Dm s) (k : Nat) :
    R.Le (norm (exp (-(ofR (R.lnat k) * s)))) (R.ofQ (mq 2) * R.exp (-(R.lnat k * R.ofQ P.σ))) :=
  R.le_trans (norm_exp_le2 _) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) (R.exp_mono
    (R.le_of_eqv_of_le (RE.eqv [R.lnat k, s.re, s.im]
      (e1 := .neg (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.var 2)))))
      (e2 := .neg (.mul (.var 0) (.var 1))) fun v => by qringc)
      (R.neg_le_neg (R.mul_le_mul_left' (R.lnat_nonneg k) hs.1)))))

theorem nB (k : Nat) : R.Eqv (norm (ofR (R.lnat k))) (R.lnat k) :=
  R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.lnat_nonneg k))

/-- The last step: `X ≤ c·x·Φ·e^{−σL}` gives the series bound. -/
theorem fin {X : R} {c : Nat} (k : Nat)
    (h : R.Le X (R.ofQ (mq c) * (R.abs (P.ℓ k + -R.lnat k) * P.Φ k * R.exp (-(R.lnat k * R.ofQ P.σ))))) :
    R.Le X (R.ofQ (mq (c * (P.C * ((P.j + 2) * (P.j + 2))))) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc P.j)) k) :=
  R.le_trans h (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg c)) (ev_master P.hσ (P.hε k)))
    (R.le_of_eqv (RE.eqv [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc P.j)) k]
      (e1 := .mul (.const (mq c)) (.mul (.const (mq (P.C * ((P.j + 2) * (P.j + 2))))) (.var 0)))
      (e2 := .mul (.const (mq (c * (P.C * ((P.j + 2) * (P.j + 2)))))) (.var 0)) fun v => by qringc)))

end ESys

/-- The bracket of the remainder, bounded through reals. -/
theorem ev_brk {x L η eL n1 nRa nb nd nRd : R} {C S E EC : Nat}
    (hx0 : R.Le (R.ofQ 0) x) (hL : R.Le (R.ofQ 0) L) (hη0 : R.Le (R.ofQ 0) η) (hxC : R.Le x (R.ofQ (mq C)))
    (hLe : R.Le (L * eL) (((R.ofQ 1 + L) * (R.ofQ 1 + L)) * eL)) (hΦ1 : R.Le (R.ofQ 1) (((R.ofQ 1 + L) * (R.ofQ 1 + L)) * eL))
    (he0 : R.Le (R.ofQ 0) eL)
    (h1 : R.Le n1 (x * R.ofQ (mq S) * R.ofQ (mq E)))
    (hRa : R.Le nRa ((L + x) * η * ((L + x) * η) * (eL * R.ofQ (mq EC))))
    (hb : R.Le nb (L * η * eL)) (hd : R.Le nd (x * η * R.ofQ (mq EC)))
    (hRd : R.Le nRd (x * η * (x * η) * R.ofQ (mq EC)))
    (hnRa : R.Le (R.ofQ 0) nRa) (hnd : R.Le (R.ofQ 0) nd) :
    R.Le (n1 * nRa + nb * nd + nRd)
      (η * η * (x * (((R.ofQ 1 + L) * (R.ofQ 1 + L)) * eL)) * R.ofQ (mq (S * E * ((C + 1) * (C + 1)) * EC + EC + C * EC))) := by
  have hLx := ev_Lx hL hxC
  have hLxη : R.Le ((L + x) * η) (R.ofQ (mq (C + 1)) * (R.ofQ 1 + L) * η) := R.mul_le_mul_nonneg hLx hη0
  have hLx0 : R.Le (R.ofQ 0) ((L + x) * η) := R.mul_nonneg (R.add_nonneg' hL hx0) hη0
  have hEC := R.ofQ_le (ofInt_nonneg EC)
  have hRa' := R.le_trans hRa (R.mul_le_mul_nonneg (rmul_le2 hLxη hLxη
    (R.le_trans hLx0 hLxη) hLx0) (R.mul_nonneg he0 hEC))
  have hxSE : R.Le (R.ofQ 0) (x * R.ofQ (mq S) * R.ofQ (mq E)) :=
    R.mul_nonneg (R.mul_nonneg hx0 (R.ofQ_le (ofInt_nonneg _))) (R.ofQ_le (ofInt_nonneg _))
  have t1 := rmul_le2 h1 hRa' hxSE hnRa
  have t2 := rmul_le2 hb hd (R.mul_nonneg (R.mul_nonneg hL hη0) he0) hnd
  have hq : R.Le (R.ofQ 0) (η * η * x * R.ofQ (mq EC)) := R.mul_nonneg (R.mul_nonneg (R.mul_self_nonneg η) hx0) hEC
  have t2' : R.Le (L * η * eL * (x * η * R.ofQ (mq EC)))
      (η * η * x * R.ofQ (mq EC) * (((R.ofQ 1 + L) * (R.ofQ 1 + L)) * eL)) :=
    R.le_of_eqv_of_le (RE.eqv [x, L, η, eL] (e1 := .mul (.mul (.mul (.var 1) (.var 2)) (.var 3)) (.mul (.mul (.var 0) (.var 2)) (.const (mq EC))))
      (e2 := .mul (.mul (.mul (.mul (.var 2) (.var 2)) (.var 0)) (.const (mq EC))) (.mul (.var 1) (.var 3))) fun v => by qringc)
      (R.mul_le_mul_left' hq hLe)
  have t3' : R.Le (x * η * (x * η) * R.ofQ (mq EC))
      (η * η * x * R.ofQ (mq EC) * R.ofQ (mq C) * (((R.ofQ 1 + L) * (R.ofQ 1 + L)) * eL)) :=
    R.le_of_eqv_of_le (RE.eqv [x, η] (e1 := .mul (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))) (.const (mq EC)))
      (e2 := .mul (.mul (.mul (.mul (.var 1) (.var 1)) (.var 0)) (.const (mq EC))) (.var 0)) fun v => by qringc)
      (R.le_trans (R.mul_le_mul_left' hq hxC) (R.le_of_eqv_of_le (RE.eqv [η * η * x * R.ofQ (mq EC) * R.ofQ (mq C)]
        (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) fun v => by qringc)
        (R.mul_le_mul_left' (R.mul_nonneg hq (R.ofQ_le (ofInt_nonneg C))) hΦ1)))
  refine R.le_trans (R.add_le_add (R.add_le_add t1 (R.le_trans t2 t2')) (R.le_trans hRd t3')) (R.le_of_eqv ?_)
  exact RE.eqv [x, L, η, eL]
    (e1 := .add (.add (.mul (.mul (.mul (.var 0) (.const (mq S))) (.const (mq E)))
        (.mul (.mul (.mul (.mul (.const (mq (C + 1))) (.add (.const 1) (.var 1))) (.var 2))
          (.mul (.mul (.const (mq (C + 1))) (.add (.const 1) (.var 1))) (.var 2))) (.mul (.var 3) (.const (mq EC)))))
      (.mul (.mul (.mul (.mul (.var 2) (.var 2)) (.var 0)) (.const (mq EC))) (.mul (.mul (.add (.const 1) (.var 1)) (.add (.const 1) (.var 1))) (.var 3))))
      (.mul (.mul (.mul (.mul (.mul (.var 2) (.var 2)) (.var 0)) (.const (mq EC))) (.const (mq C)))
        (.mul (.mul (.add (.const 1) (.var 1)) (.add (.const 1) (.var 1))) (.var 3))))
    (e2 := .mul (.mul (.mul (.var 2) (.var 2)) (.mul (.var 0) (.mul (.mul (.add (.const 1) (.var 1)) (.add (.const 1) (.var 1))) (.var 3))))
      (.const (mq (S * E * ((C + 1) * (C + 1)) * EC + EC + C * EC)))) fun v => by qringc

namespace ESys

variable (P : ESys)

theorem L_le_Φ (k : Nat) : R.Le (R.lnat k) (P.Φ k) :=
  R.le_trans (ev_L_le (R.lnat_nonneg k)) (R.le_of_eqv_of_le (RE.eqv [(R.ofQ 1 + R.lnat k) * (R.ofQ 1 + R.lnat k)]
    (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) fun v => by qringc)
    (R.mul_le_mul_left' (R.mul_self_nonneg _) (ev_exp_ge1 (R.mul_nonneg (R.lnat_nonneg k) (R.ofQ_le (invSucc_nonneg _))))))

theorem F_eq (s : Cx) (k : Nat) :
    Eqv (P.F s k) (exp (-(ofR (R.lnat k) * s)) * (exp (-(ofR (P.ℓ k + -R.lnat k) * s)) + -ofR (R.ofQ 1))) :=
  eqv_trans (add_respects (ev_expsplit (ev_split _ _) s) (eqv_refl _)) (ev_val_alg _ _)

theorem F'_eq (s : Cx) (k : Nat) :
    Eqv (P.F' s k) (exp (-(ofR (R.lnat k) * s)) * (-(ofR (R.lnat k) * (exp (-(ofR (P.ℓ k + -R.lnat k) * s)) +
      -ofR (R.ofQ 1))) + -(ofR (P.ℓ k + -R.lnat k) * exp (-(ofR (P.ℓ k + -R.lnat k) * s))))) :=
  eqv_trans (add_respects (neg_respects (mul_respects (ev_split _ _) (ev_expsplit (ev_split _ _) s))) (eqv_refl _))
    (ev_der_alg _ _ _ _)

theorem Es_bd {s : Cx} (hs : P.Dm s) (k : Nat) :
    R.Le (norm (-(ofR (P.ℓ k + -R.lnat k) * s))) (R.abs (P.ℓ k + -R.lnat k) * R.ofQ (mq P.S)) :=
  R.le_of_eqv_of_le (norm_neg _) (ev_nmul (R.le_of_eqv (norm_ofR _)) hs.2)

theorem xS_le (k : Nat) : R.Le (R.abs (P.ℓ k + -R.lnat k) * R.ofQ (mq P.S)) (R.ofQ (mq (P.C * P.S))) :=
  R.le_trans (R.mul_le_mul_nonneg (P.x_C k) (R.ofQ_le (ofInt_nonneg _)))
    (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq P.C)) (.const (mq P.S))) (e2 := .const (mq (P.C * P.S)))
      fun v => by qringc))

theorem v1_bd {s : Cx} (hs : P.Dm s) (k : Nat) :
    R.Le (norm (exp (-(ofR (P.ℓ k + -R.lnat k) * s)) + -ofR (R.ofQ 1)))
      (R.abs (P.ℓ k + -R.lnat k) * R.ofQ (mq P.S) * R.ofQ (mq (eB (P.C * P.S)))) :=
  ev_em1 (P.Es_bd hs k) (ev_expB (P.xS_le k))

theorem v_bd {s : Cx} (hs : P.Dm s) (k : Nat) :
    R.Le (norm (exp (-(ofR (P.ℓ k + -R.lnat k) * s)))) (R.ofQ (mq (2 * eB (P.C * P.S)))) :=
  norm_exp_ball (R.le_trans (P.Es_bd hs k) (P.xS_le k))

theorem F_bd {s : Cx} (hs : P.Dm s) (k : Nat) :
    R.Le (norm (P.F s k)) (R.ofQ (mq (2 * (P.S * eB (P.C * P.S)))) *
      (R.abs (P.ℓ k + -R.lnat k) * P.Φ k * R.exp (-(R.lnat k * R.ofQ P.σ)))) := by
  have h := ev_nmul (P.u_bd hs k) (P.v1_bd hs k)
  have hx := R.abs_nonneg (P.ℓ k + -R.lnat k)
  have hΦ := P.Φ_ge1 k
  have he := R.exp_nonneg (-(R.lnat k * R.ofQ P.σ))
  refine R.le_of_eqv_of_le (norm_respects (P.F_eq s k)) (R.le_trans h ?_)
  generalize R.abs (P.ℓ k + -R.lnat k) = x at *
  generalize P.Φ k = Φ at *
  generalize R.exp (-(R.lnat k * R.ofQ P.σ)) = e at *
  refine R.le_trans (R.le_of_eqv (RE.eqv [x, e]
    (e1 := .mul (.mul (.const (mq 2)) (.var 1)) (.mul (.mul (.var 0) (.const (mq P.S))) (.const (mq (eB (P.C * P.S))))))
    (e2 := .mul (.const (mq (2 * (P.S * eB (P.C * P.S))))) (.mul (.mul (.var 0) (.const 1)) (.var 1))) fun v => by qringc))
    (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.mul_le_mul_nonneg (R.mul_le_mul_left' hx hΦ) he))

theorem F_dbd : ∀ s, P.Dm s → DBound (fun k => P.F s k)
    (2 * (P.S * eB (P.C * P.S)) * (P.C * ((P.j + 2) * (P.j + 2)))) P.j :=
  fun _ hs k => P.fin k (P.F_bd hs k)

theorem F'_bd {s : Cx} (hs : P.Dm s) (k : Nat) :
    R.Le (norm (P.F' s k)) (R.ofQ (mq (2 * (P.S * eB (P.C * P.S) + 2 * eB (P.C * P.S)))) *
      (R.abs (P.ℓ k + -R.lnat k) * P.Φ k * R.exp (-(R.lnat k * R.ofQ P.σ)))) := by
  have hin : R.Le (norm (-(ofR (R.lnat k) * (exp (-(ofR (P.ℓ k + -R.lnat k) * s)) + -ofR (R.ofQ 1))) +
      -(ofR (P.ℓ k + -R.lnat k) * exp (-(ofR (P.ℓ k + -R.lnat k) * s)))))
      (R.lnat k * (R.abs (P.ℓ k + -R.lnat k) * R.ofQ (mq P.S) * R.ofQ (mq (eB (P.C * P.S)))) +
        R.abs (P.ℓ k + -R.lnat k) * R.ofQ (mq (2 * eB (P.C * P.S)))) :=
    R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_of_eqv_of_le (norm_neg _)
      (ev_nmul (R.le_of_eqv (nB k)) (P.v1_bd hs k)))
      (R.le_of_eqv_of_le (norm_neg _) (ev_nmul (R.le_of_eqv (norm_ofR _)) (P.v_bd hs k))))
  have h := ev_nmul (P.u_bd hs k) hin
  have hx := R.abs_nonneg (P.ℓ k + -R.lnat k)
  have hΦ := P.Φ_ge1 k
  have hLΦ := P.L_le_Φ k
  have he := R.exp_nonneg (-(R.lnat k * R.ofQ P.σ))
  refine R.le_of_eqv_of_le (norm_respects (P.F'_eq s k)) (R.le_trans h ?_)
  generalize R.abs (P.ℓ k + -R.lnat k) = x at *
  generalize P.Φ k = Φ at *
  generalize R.exp (-(R.lnat k * R.ofQ P.σ)) = e at *
  generalize R.lnat k = L at *
  have hc1 : R.Le (R.ofQ 0) (x * R.ofQ (mq P.S) * R.ofQ (mq (eB (P.C * P.S)))) :=
    R.mul_nonneg (R.mul_nonneg hx (R.ofQ_le (ofInt_nonneg _))) (R.ofQ_le (ofInt_nonneg _))
  have hc2 : R.Le (R.ofQ 0) (x * R.ofQ (mq (2 * eB (P.C * P.S)))) := R.mul_nonneg hx (R.ofQ_le (ofInt_nonneg _))
  have hm : R.Le (L * (x * R.ofQ (mq P.S) * R.ofQ (mq (eB (P.C * P.S)))) + x * R.ofQ (mq (2 * eB (P.C * P.S))))
      (Φ * (x * R.ofQ (mq P.S) * R.ofQ (mq (eB (P.C * P.S)))) + Φ * (x * R.ofQ (mq (2 * eB (P.C * P.S))))) :=
    R.add_le_add (R.mul_le_mul_nonneg hLΦ hc1) (R.le_of_eqv_of_le (RE.eqv [x * R.ofQ (mq (2 * eB (P.C * P.S)))]
      (e1 := .var 0) (e2 := .mul (.const 1) (.var 0)) fun v => by qringc) (R.mul_le_mul_nonneg hΦ hc2))
  refine R.le_trans (R.mul_le_mul_left' (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 2)) he) hm) (R.le_of_eqv ?_)
  exact RE.eqv [x, Φ, e]
    (e1 := .mul (.mul (.const (mq 2)) (.var 2)) (.add (.mul (.var 1) (.mul (.mul (.var 0) (.const (mq P.S))) (.const (mq (eB (P.C * P.S))))))
      (.mul (.var 1) (.mul (.var 0) (.const (mq (2 * eB (P.C * P.S))))))))
    (e2 := .mul (.const (mq (2 * (P.S * eB (P.C * P.S) + 2 * eB (P.C * P.S))))) (.mul (.mul (.var 0) (.var 1)) (.var 2)))
    fun v => by qringc

theorem F'_dbd : ∀ s, P.Dm s → DBound (fun k => P.F' s k)
    (2 * (P.S * eB (P.C * P.S) + 2 * eB (P.C * P.S)) * (P.C * ((P.j + 2) * (P.j + 2)))) P.j :=
  fun _ hs k => P.fin k (P.F'_bd hs k)

end ESys

namespace ESys

variable (P : ESys)

/-- The remainder constant. -/
abbrev cR : Nat :=
  P.S * eB (P.C * P.S) * ((P.C + 1) * (P.C + 1)) * eB P.C + eB P.C + P.C * eB P.C

/-- **The per-term second-order remainder** of `N_k^{−w} − (k+1)^{−w}`, with the factor `|ℓ(k) − log(k+1)|` kept, so
  it is summable down to `Re w ≥ σ`. -/
theorem F_rem : ∀ k s h, P.Dm s → P.Dm (s + h) → R.Le (norm h) (R.ofQ (invSucc P.j)) →
    R.Le (norm (P.F (s + h) k + -P.F s k + -(P.F' s k * h)))
      ((norm h * norm h * R.ofQ (mq (2 * P.cR * (P.C * ((P.j + 2) * (P.j + 2)))))) *
        R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc P.j)) k) := by
  intro k s h hs _ hh
  have sp := ev_split (P.ℓ k) (R.lnat k)
  generalize hBd : ofR (R.lnat k) = B at sp
  generalize hEd : ofR (P.ℓ k + -R.lnat k) = Ep at sp
  have eA : Eqv (P.F (s + h) k + -P.F s k + -(P.F' s k * h))
      (exp (-(B * s)) * exp (-(Ep * s)) * (exp (-(B * h)) * exp (-(Ep * h))) + -(exp (-(B * s)) * exp (-(B * h))) +
        -(exp (-(B * s)) * exp (-(Ep * s)) + -exp (-(B * s))) +
        -((-((B + Ep) * (exp (-(B * s)) * exp (-(Ep * s)))) + B * exp (-(B * s))) * h)) := by
    unfold F F'; rw [hBd]
    exact add_respects (add_respects (add_respects (eqv_trans (exp_respects (neg_respects (mul_respects sp (eqv_refl _))))
      (ev_expsplit2 _ _ s h)) (neg_respects (ev_expsplit3 _ s h)))
      (neg_respects (add_respects (ev_expsplit sp s) (eqv_refl _))))
      (neg_respects (mul_respects (add_respects (neg_respects (mul_respects sp (ev_expsplit sp s))) (eqv_refl _))
        (eqv_refl _)))
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans eA (ev_rem_alg _ _ _ _ _ _ _))) ?_
  have hL := R.lnat_nonneg k
  have hx0 := R.abs_nonneg (P.ℓ k + -R.lnat k)
  have hη0 := norm_nonneg h
  have hδ1 : R.Le (norm h) (R.ofQ 1) := R.le_trans hh (R.ofQ_le (invSucc_le_one _))
  have nBv : R.Le (norm B) (R.lnat k) := by rw [← hBd]; exact R.le_of_eqv (nB k)
  have nEv : R.Le (norm Ep) (R.abs (P.ℓ k + -R.lnat k)) := by rw [← hEd]; exact R.le_of_eqv (norm_ofR _)
  have hxC := P.x_C k
  have hxη : R.Le (R.abs (P.ℓ k + -R.lnat k) * norm h) (R.ofQ (mq P.C)) :=
    R.le_trans (R.mul_le_mul_left' hx0 hδ1) (R.le_of_eqv_of_le (RE.eqv [R.abs (P.ℓ k + -R.lnat k)]
      (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by qringc) hxC)
  have hLη : R.Le (R.lnat k * norm h) (R.lnat k * R.ofQ (invSucc P.j)) := R.mul_le_mul_left' hL hh
  have heL0 := R.exp_nonneg (R.lnat k * R.ofQ (invSucc P.j))
  -- the four exponential factors
  have hv1 := P.v1_bd hs k
  rw [hEd] at hv1
  have hb : R.Le (norm (exp (-(B * h)) + -ofR (R.ofQ 1))) (R.lnat k * norm h * R.exp (R.lnat k * R.ofQ (invSucc P.j))) :=
    ev_em1 (R.le_of_eqv_of_le (norm_neg _) (ev_nmul nBv (R.le_refl _))) (R.exp_mono hLη)
  have hd : R.Le (norm (exp (-(Ep * h)) + -ofR (R.ofQ 1))) (R.abs (P.ℓ k + -R.lnat k) * norm h * R.ofQ (mq (eB P.C))) :=
    ev_em1 (R.le_of_eqv_of_le (norm_neg _) (ev_nmul nEv (R.le_refl _))) (ev_expB hxη)
  have hRd : R.Le (norm (exp (-(Ep * h)) + -(ofR (R.ofQ 1) + -(Ep * h))))
      (R.abs (P.ℓ k + -R.lnat k) * norm h * (R.abs (P.ℓ k + -R.lnat k) * norm h) * R.ofQ (mq (eB P.C))) :=
    ev_em2 (R.le_of_eqv_of_le (norm_neg _) (ev_nmul nEv (R.le_refl _))) (ev_expB hxη)
  have hBE : R.Le (norm (B + Ep)) (R.lnat k + R.abs (P.ℓ k + -R.lnat k)) := R.le_trans (norm_add_le _ _) (R.add_le_add nBv nEv)
  have hexp : R.Le (R.exp ((R.lnat k + R.abs (P.ℓ k + -R.lnat k)) * norm h))
      (R.exp (R.lnat k * R.ofQ (invSucc P.j)) * R.ofQ (mq (eB P.C))) := by
    refine R.le_trans (R.exp_mono (R.le_of_eqv_of_le (RE.eqv [R.lnat k, R.abs (P.ℓ k + -R.lnat k), norm h]
      (e1 := .mul (.add (.var 0) (.var 1)) (.var 2)) (e2 := .add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 2)))
      fun v => by qringc) (R.add_le_add hLη hxη))) (R.le_of_eqv_of_le (R.exp_add _ _) ?_)
    exact R.mul_le_mul_left' heL0 (ev_expB (R.le_refl _))
  have hRa : R.Le (norm (exp (-(B * h)) * exp (-(Ep * h)) + -(ofR (R.ofQ 1) + -((B + Ep) * h))))
      ((R.lnat k + R.abs (P.ℓ k + -R.lnat k)) * norm h * ((R.lnat k + R.abs (P.ℓ k + -R.lnat k)) * norm h) *
        (R.exp (R.lnat k * R.ofQ (invSucc P.j)) * R.ofQ (mq (eB P.C)))) :=
    R.le_of_eqv_of_le (norm_respects (add_respects (eqv_symm (ev_expsplit (eqv_refl (B + Ep)) h)) (eqv_refl _)))
      (ev_em2 (R.le_of_eqv_of_le (norm_neg _) (ev_nmul hBE (R.le_refl _))) hexp)
  have hbr := ev_brk hx0 hL hη0 hxC (P.L_Φ k) (P.Φ_ge1 k) heL0 hv1 hRa hb hd hRd (norm_nonneg _) (norm_nonneg _)
  have hbr' := R.le_trans (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_trans (norm_add_le _ _)
    (R.add_le_add (norm_mul_le _ _) (norm_mul_le _ _))) (R.le_refl _))) hbr
  have hub := P.u_bd hs k
  rw [hBd] at hub
  have hu := ev_nmul hub hbr'
  have hηη := R.mul_self_nonneg (norm h)
  have hfin := P.fin (c := 2 * P.cR) k (R.le_refl _)
  refine R.le_trans hu (R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.mul_le_mul_left' hηη hfin) (R.le_of_eqv ?_)))
  · exact RE.eqv [norm h, R.abs (P.ℓ k + -R.lnat k), P.Φ k, R.exp (-(R.lnat k * R.ofQ P.σ))]
      (e1 := .mul (.mul (.const (mq 2)) (.var 3)) (.mul (.mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 2))) (.const (mq P.cR))))
      (e2 := .mul (.mul (.var 0) (.var 0)) (.mul (.const (mq (2 * P.cR))) (.mul (.mul (.var 1) (.var 2)) (.var 3))))
      fun v => by qringc
  · exact RE.eqv [norm h, R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc P.j)) k]
      (e1 := .mul (.mul (.var 0) (.var 0)) (.mul (.const (mq (2 * P.cR * (P.C * ((P.j + 2) * (P.j + 2)))))) (.var 1)))
      (e2 := .mul (.mul (.mul (.var 0) (.var 0)) (.const (mq (2 * P.cR * (P.C * ((P.j + 2) * (P.j + 2))))))) (.var 1))
      fun v => by qringc

end ESys

namespace ESys

variable (P : ESys)

/-- **The correction** `D(w) = Σ_k (N_k^{−w} − (k+1)^{−w})` on `Re w ≥ σ`, `‖w‖ ≤ S`. -/
def D (w : Cx) (hw : P.Dm w) : Cx := sF (D := P.Dm) (fun k w => P.F w k) P.F_dbd w hw

/-- Its termwise derivative. -/
def D' (w : Cx) (hw : P.Dm w) : Cx := sF' (D := P.Dm) (fun k w => P.F' w k) P.F'_dbd w hw

/-- **`D` is differentiable on `Re w ≥ σ`, `‖w‖ ≤ S`**, below the line `Re w = 1` when `τ > 0`. -/
theorem D_hasDeriv : HasDerivOnD P.Dm P.D P.D'
    (fun k => 2 * P.cR * (P.C * ((P.j + 2) * (P.j + 2))) * (P.j + 2) * (k + 1) + P.j) :=
  series_hasDeriv (D := P.Dm) (fun k w => P.F w k) (fun k w => P.F' w k) P.F_dbd P.F'_dbd
    (fun k s h => P.F_rem k s h)

/-- The domain of the regular part: `Re w ≥ max(σ, 1/(j'+1))`, `‖w‖ ≤ S`. -/
abbrev GDom (j' : Nat) (w : Cx) : Prop := ZStrip j' w ∧ P.Dm w

/-- **The regular part** `G = η + D`, so that `ζ_P(w) = 1/(w − 1) + G(w)`. -/
def G (j' : Nat) (w : Cx) (hw : P.GDom j' w) : Cx := eta j' P.S w hw.1 hw.2.2 + P.D w hw.2

/-- **`G` is differentiable** on `Re w ≥ max(σ, 1/(j'+1))`, `‖w‖ ≤ S`, a region containing `w = 1`. -/
theorem G_hasDeriv (j' : Nat) : HasDerivOnD (P.GDom j') (P.G j')
    (fun w hw => etaD j' P.S w hw.1 hw.2.2 + P.D' w hw.2)
    (fun k => (eC j' P.S * (2 * k + 1 + 1) + (4 * j' + 3)) +
      (2 * P.cR * (P.C * ((P.j + 2) * (P.j + 2))) * (P.j + 2) * (2 * k + 1 + 1) + P.j)) :=
  by
    have h1 := hasDerivOnD_mono (D := EDom j' P.S) (D' := P.GDom j') (fun _ hz => ⟨hz.1, hz.2.2⟩) (eta_hasDeriv j' P.S)
    have h2 := hasDerivOnD_mono (D := P.Dm) (D' := P.GDom j') (fun _ hz => hz.2) P.D_hasDeriv
    have h := addD h1 h2
    exact h

theorem dsum_npow (w : Cx) : ∀ N, Eqv (dsum (fun n => npow w n) N) (zsum w N)
  | 0 => eqv_refl _
  | N + 1 => add_respects (dsum_npow w N) (eqv_refl _)

theorem term_split (w : Cx) (n : Nat) : Eqv (exp (-(ofR (P.ℓ n) * w))) (P.F w n + npow w n) :=
  eqv_trans (CE.eqv [exp (-(ofR (P.ℓ n) * w)), exp (-(ofR (R.lnat n) * w))] (e1 := .var 0)
    (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) (fun v => by cering) (fun v => by cering))
    (add_respects (eqv_refl _) (exp_respects (neg_respects (CE.eqv [ofR (R.lnat n), w] (e1 := .mul (.var 0) (.var 1))
      (e2 := .mul (.var 1) (.var 0)) (fun v => by cering) (fun v => by cering)))))

theorem tend_alg (dF zs Z Dv : Cx) : Eqv (dF + zs + -(Z + Dv)) ((dF + -Dv) + (zs + -Z)) :=
  CE.eqv [dF, zs, Z, Dv] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.add (.var 2) (.var 3))))
    (e2 := .add (.add (.var 0) (.neg (.var 3))) (.add (.var 1) (.neg (.var 2)))) (fun v => by cering) (fun v => by cering)

/-- **The Dirichlet series of the generalized integers continues past `Re w = 1`**: where it converges
  (`Re w ≥ 1 + 1/(j₀+1)`), its partial sums `Σ_{k ≤ N} N_k^{−w}` tend to `1/(w − 1) + G(w)` (`zetaC + D`), and `G` is
  differentiable down to `Re w ≥ σ` (`G_hasDeriv`); the only singularity left is the pole at `w = 1`. -/
theorem zetaP_tends {j0 j' : Nat} {w : Cx} (hw : P.Dm w) (hz : ZHalf j0 w) (hs' : ZStrip j' w)
    (a : Apart w (ofR (R.ofQ 1))) (k N : Nat)
    (hN : zμ j0 k + dμ (2 * (P.S * eB (P.C * P.S)) * (P.C * ((P.j + 2) * (P.j + 2)))) P.j k ≤ N) :
    R.Le (norm (dsum (fun n => exp (-(ofR (P.ℓ n) * w))) N + -(zetaC j' P.S w hs' hw.2 a + P.D w hw)))
      (R.ofQ ((invSucc k + invSucc k) + (invSucc k + invSucc k))) := by
  have e1 : Eqv (dsum (fun n => exp (-(ofR (P.ℓ n) * w))) N) (dsum (fun n => P.F w n) N + zsum w N) :=
    eqv_trans (dsum_respects (P.term_split w) N) (eqv_trans (dsum_add' _ _ N) (add_respects (eqv_refl _) (dsum_npow w N)))
  have e2 := eqv_symm (zeta_eqv_zetaC hz hs' hw.2 a)
  have hD := dLim_spec (P.F_dbd w hw) k N (by omega)
  have hZ := zeta_spec hz k N (by omega)
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects e1 (neg_respects (add_respects e2 (eqv_refl _))))
    (tend_alg _ _ _ _))) (R.le_trans (norm_add_le _ _) (R.le_of_le_of_eqv (R.add_le_add hD hZ) ?_))
  exact RE.eqv [] (e1 := .add (.const (invSucc k + invSucc k)) (.const (invSucc k + invSucc k)))
    (e2 := .const ((invSucc k + invSucc k) + (invSucc k + invSucc k))) fun _ => Q.eqv_refl _

end ESys

end Cx

end TDLean.Constructive
