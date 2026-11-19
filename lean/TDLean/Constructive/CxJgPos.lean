/-
  TDLean.Constructive.CxJgPos -- **W1077: one theta term gives a positive combination** (move 15, P1).

  With `μ_k(c) = ∫₀^∞ uᵏ e^{cu − Aeᵘ} du` (`Cx.jmu`, W1076) and `c₀ = 1/4`:

  * `Cx.jm_comb`: `(j+2)(j+1)·μ_j(c₀) − μ_{j+2}(c₀)/16 = A²μ_{j+2}(c₀+2) − (3/2)A·μ_{j+2}(c₀+1)` (three instances of
    the recursion `Cx.jm_rec`);
  * the right side is `∫₀^∞ u^{j+2} e^{(5/4)u − Aeᵘ}·A(Aeᵘ − 3/2) du` (`Cx.jm_hcomb`), a real integrand which is
    `≥ 0` for `A ≥ 2`, `u ≥ 0`, and `≥ e^{−32}` on `[1, 2]` when also `A ≤ 4`;
  * `Cx.jm_hint_ge`: `Re ∫₀^∞ f ≥ δ` from `Re f ≥ 0` on `[0, ∞)` and `Re f ≥ δ` on `[1, 2]`;
  * **`Cx.jm_D_nonneg`** (`2 ≤ A`): `0 ≤ Re((j+2)(j+1)μ_j − μ_{j+2}/16)`, and **`Cx.jm_D_ge`** (`2 ≤ A ≤ 4`):
    `e^{−32} ≤ Re((j+2)(j+1)μ_j − μ_{j+2}/16)`.

  RH is open; nothing here bears on it. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxJgMom

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The combination -/

/-- `c₁ = 1/4 + 1`, `c₂ = c₁ + 1`. -/
abbrev jmc1 : Cx := jq + ofR (R.ofQ 1)
abbrev jmc2 : Cx := jmc1 + ofR (R.ofQ 1)

theorem jm_comb_alg (A P2 P11 P12 m0 m1 m2 K1 K2 : Cx)
    (h1 : Eqv (A * P2) (K2 * P11 + jmc1 * P12))
    (h2 : Eqv (A * P11) (K1 * m0 + jq * m1))
    (h3 : Eqv (A * P12) (K2 * m1 + jq * m2)) :
    Eqv (K2 * (K1 * m0) + -(ofR (R.ofQ (invSucc 15)) * m2))
      (A * (A * P2) + -(ofR (R.ofQ (1 + invSucc 1)) * (A * P12))) := by
  refine eqv_symm (eqv_trans (add_respects (mul_respects (eqv_refl A) h1) (eqv_refl _)) ?_)
  have e1 : Eqv (A * (K2 * P11 + jmc1 * P12) + -(ofR (R.ofQ (1 + invSucc 1)) * (A * P12)))
      (K2 * (A * P11) + jmc1 * (A * P12) + -(ofR (R.ofQ (1 + invSucc 1)) * (A * P12))) :=
    CE.eqv [A, P11, P12, K2]
      (e1 := .add (.mul (.var 0) (.add (.mul (.var 3) (.var 1)) (.mul (.add (.const (invSucc 3)) (.const 1)) (.var 2))))
        (.neg (.mul (.const (1 + invSucc 1)) (.mul (.var 0) (.var 2)))))
      (e2 := .add (.add (.mul (.var 3) (.mul (.var 0) (.var 1))) (.mul (.add (.const (invSucc 3)) (.const 1))
        (.mul (.var 0) (.var 2)))) (.neg (.mul (.const (1 + invSucc 1)) (.mul (.var 0) (.var 2)))))
      (fun v => by cering) (fun v => by cering)
  refine eqv_trans e1 (eqv_trans (add_respects (add_respects (mul_respects (eqv_refl _) h2)
    (mul_respects (eqv_refl _) h3)) (neg_respects (mul_respects (eqv_refl _) h3))) ?_)
  exact CE.eqv [m0, m1, m2, K1, K2]
    (e1 := .add (.add (.mul (.var 4) (.add (.mul (.var 3) (.var 0)) (.mul (.const (invSucc 3)) (.var 1))))
      (.mul (.add (.const (invSucc 3)) (.const 1)) (.add (.mul (.var 4) (.var 1)) (.mul (.const (invSucc 3)) (.var 2)))))
      (.neg (.mul (.const (1 + invSucc 1)) (.add (.mul (.var 4) (.var 1)) (.mul (.const (invSucc 3)) (.var 2))))))
    (e2 := .add (.mul (.var 4) (.mul (.var 3) (.var 0))) (.neg (.mul (.const (invSucc 15)) (.var 2))))
    (fun v => by cering) (fun v => by cering)

/-- **`(j+2)(j+1)μ_j(1/4) − μ_{j+2}(1/4)/16 = A(Aμ_{j+2}(9/4)) − (3/2)(Aμ_{j+2}(5/4))`.** -/
theorem jm_comb {A : R} (hA : R.Le (R.ofQ (invSucc 0)) A) (j : Nat) :
    Eqv (ofR (R.ofQ (mq (j + 1 + 1))) * (ofR (R.ofQ (mq (j + 1))) * jmu jq hA j) +
        -(ofR (R.ofQ (invSucc 15)) * jmu jq hA (j + 1 + 1)))
      (ofR A * (ofR A * jmu jmc2 hA (j + 1 + 1)) + -(ofR (R.ofQ (1 + invSucc 1)) * (ofR A * jmu jmc1 hA (j + 1 + 1)))) :=
  jm_comb_alg _ _ _ _ _ _ _ _ _ (jm_rec jmc1 hA (j + 1)) (jm_rec jq hA j) (jm_rec jq hA (j + 1))

/-! ## The real form of the integrand -/

theorem jm_kf_alg (c : Cx) (r A u E : R) (hc : Eqv c (ofR r)) (hE : Eqv (exp (ofR u)) (ofR E)) :
    Eqv (c * ofR u + (-(ofR A)) * exp (ofR u)) (ofR (r * u + -(A * E))) := by
  refine eqv_trans (add_respects (mul_respects hc (eqv_refl _)) (mul_respects (eqv_refl _) hE)) ?_
  exact ⟨RE.eqv [r, u, A, E] (e1 := .add (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.const 0))))
      (.add (.mul (.neg (.var 2)) (.var 3)) (.neg (.mul (.neg (.const 0)) (.const 0)))))
      (e2 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 2) (.var 3)))) fun v => by qrc,
    RE.eqv [r, u, A, E] (e1 := .add (.add (.mul (.var 0) (.const 0)) (.mul (.const 0) (.var 1)))
      (.add (.mul (.neg (.var 2)) (.const 0)) (.mul (.neg (.const 0)) (.var 3))))
      (e2 := .const 0) fun v => by qrc⟩

/-- **`uᵏ e^{cu − Aeᵘ}` is real** for `c = r` real. -/
theorem jm_real {c : Cx} {r : R} (hc : Eqv c (ofR r)) (A : R) (k : Nat) (u : R) :
    Eqv (jmF c A k u) (ofR (R.pw u k * R.exp (r * u + -(A * R.exp u)))) :=
  eqv_trans (mul_respects (eqv_refl _) (eqv_trans (exp_respects (jm_kf_alg c r A u _ hc (exp_ofR u)))
    (exp_ofR _))) (eqv_symm (ofR_mul' _ _))

abbrev jmr1 : R := R.ofQ (invSucc 3) + R.ofQ 1
abbrev jmr2 : R := jmr1 + R.ofQ 1

theorem jm_c1 : Eqv jmc1 (ofR jmr1) := eqv_symm (ofR_add' _ _)
theorem jm_c2 : Eqv jmc2 (ofR jmr2) := eqv_trans (add_respects jm_c1 (eqv_refl _)) (eqv_symm (ofR_add' _ _))

/-- The combined integrand `A² u^k e^{c₂u − Aeᵘ} − (3/2)A u^k e^{c₁u − Aeᵘ}`. -/
abbrev jmH (A : R) (k : Nat) (u : R) : Cx :=
  (ofR A * ofR A) * jmF jmc2 A k u + (-(ofR (R.ofQ (1 + invSucc 1)) * ofR A)) * jmF jmc1 A k u

/-- Its real value `uᵏ e^{c₁u − Aeᵘ}·A(Aeᵘ − 3/2)`. -/
abbrev jmV (A : R) (k : Nat) (u : R) : R :=
  (R.pw u k * R.exp (jmr1 * u + -(A * R.exp u))) * (A * (A * R.exp u + -R.ofQ (1 + invSucc 1)))

theorem jm_V_alg (A P E X : R) (hX : R.Eqv (R.exp (jmr2 * X + -(A * E))) (R.exp (jmr1 * X + -(A * E)) * E)) :
    R.Eqv ((A * A + -(R.ofQ 0 * R.ofQ 0)) * (P * R.exp (jmr2 * X + -(A * E))) + -((A * R.ofQ 0 + R.ofQ 0 * A) * R.ofQ 0) +
      ((-(R.ofQ (1 + invSucc 1) * A + -(R.ofQ 0 * R.ofQ 0))) * (P * R.exp (jmr1 * X + -(A * E))) +
        -((-(R.ofQ (1 + invSucc 1) * R.ofQ 0 + R.ofQ 0 * A)) * R.ofQ 0)))
      ((P * R.exp (jmr1 * X + -(A * E))) * (A * (A * E + -R.ofQ (1 + invSucc 1)))) := by
  refine R.eqv_trans (R.add_respects (R.add_respects (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) hX))
    (R.eqv_refl _)) (R.eqv_refl _)) ?_
  exact RE.eqv [A, P, R.exp (jmr1 * X + -(A * E)), E]
    (e1 := .add (.add (.mul (.add (.mul (.var 0) (.var 0)) (.neg (.mul (.const 0) (.const 0))))
        (.mul (.var 1) (.mul (.var 2) (.var 3))))
      (.neg (.mul (.add (.mul (.var 0) (.const 0)) (.mul (.const 0) (.var 0))) (.const 0))))
      (.add (.mul (.neg (.add (.mul (.const (1 + invSucc 1)) (.var 0)) (.neg (.mul (.const 0) (.const 0)))))
        (.mul (.var 1) (.var 2)))
        (.neg (.mul (.neg (.add (.mul (.const (1 + invSucc 1)) (.const 0)) (.mul (.const 0) (.var 0)))) (.const 0)))))
    (e2 := .mul (.mul (.var 1) (.var 2)) (.mul (.var 0) (.add (.mul (.var 0) (.var 3)) (.neg (.const (1 + invSucc 1))))))
    fun v => by qrc

theorem jm_exp_r2 (A X E : R) (hE : R.Eqv (R.exp X) E) :
    R.Eqv (R.exp (jmr2 * X + -(A * E))) (R.exp (jmr1 * X + -(A * E)) * E) :=
  R.eqv_trans (R.exp_respects (RE.eqv [X, A, E] (e1 := .add (.mul (.add (.add (.const (invSucc 3)) (.const 1)) (.const 1)) (.var 0))
      (.neg (.mul (.var 1) (.var 2))))
    (e2 := .add (.add (.mul (.add (.const (invSucc 3)) (.const 1)) (.var 0)) (.neg (.mul (.var 1) (.var 2)))) (.var 0))
    fun v => by qrc)) (R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.eqv_refl _) hE))

/-- **`Re H(u) = uᵏ e^{c₁u − Aeᵘ}·A(Aeᵘ − 3/2)`.** -/
theorem jm_H_re (A : R) (k : Nat) (u : R) : R.Eqv (jmH A k u).re (jmV A k u) := by
  have e2 := jm_real jm_c2 A k u
  have e1 := jm_real jm_c1 A k u
  have e := add_respects (mul_respects (eqv_refl (ofR A * ofR A)) e2)
    (mul_respects (eqv_refl (-(ofR (R.ofQ (1 + invSucc 1)) * ofR A))) e1)
  exact R.eqv_trans e.1 (jm_V_alg A (R.pw u k) (R.exp u) u (jm_exp_r2 A u (R.exp u) (R.eqv_refl _)))

/-! ## Pointwise bounds -/

theorem jm_V_nonneg {A : R} (hA : R.Le (R.ofQ 2) A) (k : Nat) {u : R} (hu : R.Le (R.ofQ 0) u) :
    R.Le (R.ofQ 0) (jmV A k u) := by
  have hA0 : R.Le (R.ofQ 0) A := R.le_trans (R.ofQ_le (by decide)) hA
  have he1 : R.Le (R.ofQ 1) (R.exp u) := R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1)
    (e2 := .add (.const 1) (.const 0)) fun v => by qr2)) (R.le_trans (R.add_le_add (R.le_refl _) hu) (R.one_add_le_exp hu))
  have hAe : R.Le (R.ofQ 2) (A * R.exp u) := R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 2)
    (e2 := .mul (.const 2) (.const 1)) fun v => by qr2)) (rmul_le2 hA he1 hA0 (R.ofQ_le (by decide)))
  have hs : R.Le (R.ofQ 0) (A * R.exp u + -R.ofQ (1 + invSucc 1)) :=
    R.le_trans (R.le_trans (R.ofQ_le (by decide : Q.Le 0 (2 + -(1 + invSucc 1)))) (R.le_of_eqv (RE.eqv []
      (e1 := .const (2 + -(1 + invSucc 1))) (e2 := .add (.const 2) (.neg (.const (1 + invSucc 1)))) fun v => by qr2)))
      (R.add_le_add hAe (R.le_refl _))
  exact R.mul_nonneg (R.mul_nonneg (R.pw_nonneg hu k) (R.exp_nonneg _)) (R.mul_nonneg hA0 hs)

theorem jm_pw_ge1 {u : R} (hu : R.Le (R.ofQ 1) u) : ∀ k, R.Le (R.ofQ 1) (R.pw u k)
  | 0 => R.le_refl _
  | k + 1 => R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1) (e2 := .mul (.const 1) (.const 1)) fun v => by qr2))
      (rmul_le2 (jm_pw_ge1 hu k) hu (R.le_trans (R.ofQ_le (by decide)) (jm_pw_ge1 hu k)) (R.ofQ_le (by decide)))

theorem jm_e2_le8 : R.Le (R.exp (R.ofQ (mq 2))) (R.ofQ (mq 8)) :=
  R.le_trans (R.exp_ofQ_le (mq 2) (K := 24) (by decide)) (R.ofQ_le (by decide +kernel))

/-- `δ = e^{−32}`. -/
abbrev jmδ : R := R.exp (-R.ofQ (mq 32))

theorem jm_V_ge {A : R} (hA : R.Le (R.ofQ 2) A) (hA4 : R.Le A (R.ofQ 4)) (k : Nat) {u : R}
    (hu1 : R.Le (R.ofQ 1) u) (hu2 : R.Le u (R.ofQ 2)) : R.Le jmδ (jmV A k u) := by
  have hu : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le (by decide)) hu1
  have hA0 : R.Le (R.ofQ 0) A := R.le_trans (R.ofQ_le (by decide)) hA
  have he1 : R.Le (R.ofQ 1) (R.exp u) := R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1)
    (e2 := .add (.const 1) (.const 0)) fun v => by qr2)) (R.le_trans (R.add_le_add (R.le_refl _) hu) (R.one_add_le_exp hu))
  have he8 : R.Le (R.exp u) (R.ofQ (mq 8)) :=
    R.le_trans (R.exp_mono (R.le_trans hu2 (R.le_of_eqv (R.ofQ_eqv (by decide))))) jm_e2_le8
  -- the exponent is `≥ −32`
  have hAe : R.Le (A * R.exp u) (R.ofQ (mq 32)) :=
    R.le_trans (rmul_le2 hA4 he8 (R.ofQ_le (by decide)) (R.exp_nonneg u))
      (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const 4) (.const (mq 8))) (e2 := .const (mq 32)) fun v => by qr2))
  have hr : R.Le (R.ofQ 0) (jmr1 * u) := R.mul_nonneg (R.le_trans (R.ofQ_le (by decide)) (R.le_of_eqv (RE.eqv []
    (e1 := .const (invSucc 3 + 1)) (e2 := .add (.const (invSucc 3)) (.const 1)) fun v => by qr2))) hu
  have hx : R.Le (-R.ofQ (mq 32)) (jmr1 * u + -(A * R.exp u)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (mq 32))) (e2 := .add (.const 0) (.neg (.const (mq 32))))
      fun v => by qr2)) (R.add_le_add hr (R.neg_le_neg hAe))
  have hE := R.exp_mono hx
  -- `A(Aeᵘ − 3/2) ≥ 1`
  have hAe2 : R.Le (R.ofQ 2) (A * R.exp u) := R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 2)
    (e2 := .mul (.const 2) (.const 1)) fun v => by qr2)) (rmul_le2 hA he1 hA0 (R.ofQ_le (by decide)))
  have hs : R.Le (R.ofQ (invSucc 1)) (A * R.exp u + -R.ofQ (1 + invSucc 1)) :=
    R.le_trans (R.le_trans (R.ofQ_le (by decide : Q.Le (invSucc 1) (2 + -(1 + invSucc 1)))) (R.le_of_eqv (RE.eqv []
      (e1 := .const (2 + -(1 + invSucc 1))) (e2 := .add (.const 2) (.neg (.const (1 + invSucc 1)))) fun v => by qr2)))
      (R.add_le_add hAe2 (R.le_refl _))
  have hq : R.Le (R.ofQ 1) (A * (A * R.exp u + -R.ofQ (1 + invSucc 1))) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1) (e2 := .mul (.const 2) (.const (invSucc 1))) fun v => by simp only [RE.ev]; decide))
      (rmul_le2 hA hs hA0 (R.ofQ_le (by decide)))
  have hp := jm_pw_ge1 hu1 k
  refine R.le_trans (R.le_of_eqv (RE.eqv [jmδ] (e1 := .var 0) (e2 := .mul (.mul (.const 1) (.var 0)) (.const 1))
    fun v => by qr2)) ?_
  exact rmul_le2 (rmul_le2 hp hE (R.pw_nonneg hu k) (R.exp_nonneg _)) hq
    (R.mul_nonneg (R.pw_nonneg hu k) (R.exp_nonneg _)) (R.ofQ_le (by decide))

/-! ## A lower bound for half-line integrals -/

theorem jm_dsum_ge {p : Nat → Cx} {δ : R} (h0 : ∀ n, R.Le (R.ofQ 0) (p n).re) (h1 : R.Le δ (p 1).re) :
    ∀ N, 1 ≤ N → R.Le δ (dsum p N).re
  | 0, h => absurd h (by decide)
  | 1, _ => by
    show R.Le δ ((p 0).re + (p 1).re)
    exact R.le_trans (R.le_of_eqv (RE.eqv [δ] (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) fun v => by qr2))
      (R.add_le_add (h0 0) h1)
  | N + 2, _ => by
    show R.Le δ ((dsum p (N + 1)).re + (p (N + 2)).re)
    exact R.le_trans (R.le_of_eqv (RE.eqv [δ] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qr2))
      (R.add_le_add (jm_dsum_ge h0 h1 (N + 1) (by omega)) (h0 _))

/-- **`Re ∫₀^∞ f ≥ δ`** from `Re f ≥ 0` on `[0, ∞)` and `Re f ≥ δ` on `[1, 2]`. -/
theorem jm_hint_ge {f : R → Cx} {ω : Nat → Nat → Nat} (hU : LocUC f ω) {K : Nat} (hD : RDecay f K) {δ : R}
    (h0 : ∀ u, R.Le (R.ofQ 0) u → R.Le (R.ofQ 0) (f u).re)
    (h1 : ∀ u, R.Le (R.ofQ 1) u → R.Le u (R.ofQ 2) → R.Le δ (f u).re) : R.Le δ (HInt f hU hD).re := by
  have hp : ∀ n, R.Le (R.ofQ 0) (hpiece f hU n).re := fun n =>
    intI_re_nonneg (pc_uc hU (argR_abs n)) (Nat.le_refl 1) q_abs0 q_abs1 (by decide)
      (fun y _ _ => h0 _ (R.le_trans (R.ofQ_le (ofInt_nonneg n)) (argR_ge n y)))
  have hp1 : R.Le δ (hpiece f hU 1).re := by
    have hu := pc_uc hU (argR_abs 1)
    have h := intI_re_ge hu (Nat.le_refl 1) q_abs0 q_abs1 (by decide) (c := δ)
      (C := R.ofQ (mq (uB (fun τ => f (R.ofQ (mq 1) + R.clampQ 0 1 τ)) 1 (ω (1 + 1)))))
      (fun y _ _ => h1 _ (argR_ge 1 y) (R.le_trans (R.add_le_add (R.le_refl _) (R.clampQ_hi (by decide) y))
        (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq 1)) (.const 1)) (e2 := .const 2) fun v => by qr2))))
      (fun y h1' h2' => by
        have hy : R.Le (R.abs y) (R.ofQ (mq 1)) := R.abs_le_of_both (R.le_trans h2' (R.ofQ_le (by decide)))
          (R.le_trans (R.neg_le_neg h1') (R.ofQ_le (by decide)))
        exact R.le_trans (R.le_abs_self' _) (R.le_trans (abs_re_le _) (uci_bounded hu hy)))
    refine R.le_trans (R.le_of_eqv ?_) h
    exact R.eqv_trans (RE.eqv [δ] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) fun v => by qr2)
      (R.mul_respects (R.eqv_refl _) (R.ofQ_eqv (by decide)))
  exact dLim_re_ge (hpiece_bound hU hD) 1 (jm_dsum_ge hp hp1)

/-! ## The combination is positive -/

theorem jm_HInt_alg (A P2 P1 : Cx) :
    Eqv ((A * A) * P2 + (-(ofR (R.ofQ (1 + invSucc 1)) * A)) * P1)
      (A * (A * P2) + -(ofR (R.ofQ (1 + invSucc 1)) * (A * P1))) :=
  CE.eqv [A, P2, P1]
    (e1 := .add (.mul (.mul (.var 0) (.var 0)) (.var 1)) (.mul (.neg (.mul (.const (1 + invSucc 1)) (.var 0))) (.var 2)))
    (e2 := .add (.mul (.var 0) (.mul (.var 0) (.var 1))) (.neg (.mul (.const (1 + invSucc 1)) (.mul (.var 0) (.var 2)))))
    (fun v => by cering) (fun v => by cering)

/-- **The combination as one integral.** -/
theorem jm_hcomb {A : R} (hA : R.Le (R.ofQ (invSucc 0)) A) (k : Nat) :
    ∃ (ω : Nat → Nat → Nat) (hU : LocUC (jmH A k) ω) (K : Nat) (hD : RDecay (jmH A k) K),
      Eqv (HInt (jmH A k) hU hD)
        (ofR A * (ofR A * jmu jmc2 hA k) + -(ofR (R.ofQ (1 + invSucc 1)) * (ofR A * jmu jmc1 hA k))) := by
  have hU1 := locuc_cmul (ofR A * ofR A) (jm_locuc jmc2 A k)
  have hD1 := rdecay_cmul' (ofR A * ofR A) (jm_rdecay jmc2 hA k)
  have hU2 := locuc_cmul (-(ofR (R.ofQ (1 + invSucc 1)) * ofR A)) (jm_locuc jmc1 A k)
  have hD2 := rdecay_cmul' (-(ofR (R.ofQ (1 + invSucc 1)) * ofR A)) (jm_rdecay jmc1 hA k)
  have hUg := locuc_add hU1 hU2
  have hDg := rdecay_add hD1 hD2
  refine ⟨_, hUg, _, hDg, ?_⟩
  have s := HInt_add hU1 hD1 hU2 hD2 hUg hDg
  have c1 := HInt_cmul (ofR A * ofR A) (jm_locuc jmc2 A k) (jm_rdecay jmc2 hA k) hU1 hD1
  have c2 := HInt_cmul (-(ofR (R.ofQ (1 + invSucc 1)) * ofR A)) (jm_locuc jmc1 A k) (jm_rdecay jmc1 hA k) hU2 hD2
  exact eqv_trans s (eqv_trans (add_respects c1 c2) (jm_HInt_alg _ _ _))

/-- The per-term difference `D = (j+2)(j+1)μ_j − μ_{j+2}/16`. -/
abbrev jmD {A : R} (hA : R.Le (R.ofQ (invSucc 0)) A) (j : Nat) : Cx :=
  ofR (R.ofQ (mq (j + 1 + 1))) * (ofR (R.ofQ (mq (j + 1))) * jmu jq hA j) +
    -(ofR (R.ofQ (invSucc 15)) * jmu jq hA (j + 1 + 1))

theorem jm_D_lb {A : R} (hA : R.Le (R.ofQ (invSucc 0)) A) (j : Nat) {δ : R}
    (h0 : ∀ u, R.Le (R.ofQ 0) u → R.Le (R.ofQ 0) (jmV A (j + 1 + 1) u))
    (h1 : ∀ u, R.Le (R.ofQ 1) u → R.Le u (R.ofQ 2) → R.Le δ (jmV A (j + 1 + 1) u)) :
    R.Le δ (jmD hA j).re := by
  obtain ⟨ω, hU, K, hD, e⟩ := jm_hcomb hA (j + 1 + 1)
  have hge := jm_hint_ge hU hD (δ := δ) (fun u hu => R.le_trans (h0 u hu) (R.le_of_eqv (R.eqv_symm (jm_H_re A _ u))))
    (fun u hu1 hu2 => R.le_trans (h1 u hu1 hu2) (R.le_of_eqv (R.eqv_symm (jm_H_re A _ u))))
  exact R.le_trans hge (R.le_of_eqv (eqv_trans e (eqv_symm (jm_comb hA j))).1)

theorem jm_hA2 {A : R} (hA : R.Le (R.ofQ 2) A) : R.Le (R.ofQ (invSucc 0)) A :=
  R.le_trans (R.ofQ_le (by decide)) hA

/-- **`0 ≤ Re((j+2)(j+1)μ_j − μ_{j+2}/16)`** for `A ≥ 2`. -/
theorem jm_D_nonneg {A : R} (hA : R.Le (R.ofQ 2) A) (j : Nat) : R.Le (R.ofQ 0) (jmD (jm_hA2 hA) j).re :=
  jm_D_lb (jm_hA2 hA) j (fun u hu => jm_V_nonneg hA _ hu)
    (fun u hu1 _ => jm_V_nonneg hA _ (R.le_trans (R.ofQ_le (by decide)) hu1))

/-- **`e^{−32} ≤ Re((j+2)(j+1)μ_j − μ_{j+2}/16)`** for `2 ≤ A ≤ 4`. -/
theorem jm_D_ge {A : R} (hA : R.Le (R.ofQ 2) A) (hA4 : R.Le A (R.ofQ 4)) (j : Nat) : R.Le jmδ (jmD (jm_hA2 hA) j).re :=
  jm_D_lb (jm_hA2 hA) j (fun u hu => jm_V_nonneg hA _ hu) (fun u hu1 hu2 => jm_V_ge hA hA4 _ hu1 hu2)

end Cx

end TDLean.Constructive
