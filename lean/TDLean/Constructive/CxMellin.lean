/-
  TDLean.Constructive.CxMellin -- **the Mellin transform of `ψ`**:
  `π^{−w} Γ(w) ζ(2w) = ∫_ℝ Σ_{m ≥ 1} e^{wu − πm² e^u} du`.

  Each term is the scaled `Γ` (`Cx.Gam_scale` with `λ = π(m+1)² = e^{L_m}`), and the series of the
  terms satisfies the product bound: for `u ≤ 0`,
  `e^{σu − λe^u} ≤ λ^{−σ'} e^{(σ−σ')u}` from `σ'v ≤ e^v` (`0 ≤ σ' ≤ 1`), and for `u ≥ 0`,
  `e^{σu − λe^u} ≤ e^{σu − e^u} e^{−(λ−1)}`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLineSeries
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

/-! ## `log π` and `L_m = log(π (m+1)²)` -/

theorem R.one_le_pi : R.Le (R.ofQ (invSucc 0)) R.pi :=
  R.le_trans (R.ofQ_le (by unfold Q.Le invSucc; decide)) R.two_le_pi

def R.piPB : R.PosBound R.pi := R.posBound_of_ge 0 R.one_le_pi

/-- `log π`. -/
def R.lpi : R := R.log R.pi R.piPB

theorem R.exp_lpi : R.Eqv (R.exp R.lpi) R.pi := R.exp_log _ _

theorem R.lpi_nonneg : R.Le (R.ofQ 0) R.lpi :=
  R.le_of_exp_le (R.le_of_eqv_of_le R.exp_zero (R.le_trans (R.ofQ_le (by unfold Q.Le invSucc; decide))
    (R.le_of_le_of_eqv R.one_le_pi (R.eqv_symm R.exp_lpi))))

/-- `L_m = log π + 2 log(m+1)`. -/
abbrev R.Lm (m : Nat) : R := R.lpi + (R.lnat m + R.lnat m)

theorem R.Lm_nonneg (m : Nat) : R.Le (R.ofQ 0) (R.Lm m) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.add (.const 0)
    (.const 0))) fun v => by qr2)) (R.add_le_add R.lpi_nonneg (R.add_le_add (R.lnat_nonneg m)
      (R.lnat_nonneg m)))

theorem R.exp_Lm (m : Nat) :
    R.Eqv (R.exp (R.Lm m)) (R.pi * (R.ofQ (mq (m + 1)) * R.ofQ (mq (m + 1)))) :=
  R.eqv_trans (R.exp_add _ _) (R.mul_respects R.exp_lpi (R.eqv_trans (R.exp_add _ _)
    (R.mul_respects (R.exp_lnat m) (R.exp_lnat m))))

/-- `x ≤ e^x`. -/
theorem R.le_exp_self {x : R} (hx : R.Le (R.ofQ 0) x) : R.Le x (R.exp x) :=
  R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [x] (e1 := .var 0) (e2 := .add (.const 0) (.var 0))
    fun v => by qr2)) (R.add_le_add (R.ofQ_le (by unfold Q.Le; decide)) (R.le_refl _)))
    (R.one_add_le_exp hx)

/-- The bound `L_m ≤ 4(m+1)²`. -/
abbrev LmB (m : Nat) : Nat := 4 * ((m + 1) * (m + 1))

theorem R.Lm_le (m : Nat) : R.Le (R.Lm m) (R.ofQ (mq (LmB m))) :=
  R.le_trans (R.le_exp_self (R.Lm_nonneg m)) (R.le_trans (R.le_of_eqv (R.exp_Lm m))
    (R.le_trans (R.mul_le_mul_nonneg R.pi_le_four (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _))
      (R.ofQ_le (ofInt_nonneg _)))) (R.le_of_eqv (RE.eqv []
        (e1 := .mul (.const 4) (.mul (.const (mq (m + 1))) (.const (mq (m + 1)))))
        (e2 := .const (mq (LmB m))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul,
            show (4 : Q).num = 4 from rfl, show (4 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)))))

theorem R.Lm_le_pow (m : Nat) : R.Le (R.Lm m) (R.ofQ (mq (2 ^ LmB m))) :=
  R.le_trans (R.Lm_le m) (R.ofQ_le (ofInt_le (Int.ofNat_le.2 (Nat.le_of_lt (Nat.lt_two_pow_self)))))

/-! ## The two estimates -/

/-- `σ' v ≤ e^v` for `0 ≤ σ' ≤ 1`. -/
theorem R.sig_le_exp {σ : R} (h0 : R.Le (R.ofQ 0) σ) (h1 : R.Le σ (R.ofQ 1)) (v : R) :
    R.Le (σ * v) (R.exp v) :=
  R.le_cases v (fun hv => R.le_trans (R.mul_le_mul_left' h0 hv) (R.le_trans (R.le_of_eqv (RE.eqv [σ]
      (e1 := .mul (.var 0) (.const 0)) (e2 := .const 0) fun v => by qringc)) (R.exp_nonneg v)))
    (fun hv => R.le_trans (R.mul_le_mul_nonneg h1 hv) (R.le_trans (R.le_of_eqv (RE.eqv [v]
      (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qringc)) (R.le_exp_self hv)))

/-- `σ' = (1 + 1/(j+1))/2`. -/
abbrev sigP (j : Nat) : Q := (1 + invSucc j) * invSucc 1

theorem sigP_facts (j : Nat) : Q.Le 0 (sigP j) ∧ Q.Le (sigP j) 1 ∧
    Q.Eqv (sigP j + sigP j) (1 + invSucc j) ∧
    Q.Eqv (invSucc j) (invSucc (2 * j + 1) + invSucc (2 * j + 1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold sigP Q.Le invSucc; simp only [add_num, add_den, mul_num, mul_den,
      show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
      show (0 : Q).den = 1 from rfl]; push_cast; iring_nf; omega
  · unfold sigP Q.Le invSucc; simp only [add_num, add_den, mul_num, mul_den,
      show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring_nf; omega
  · unfold sigP Q.Eqv invSucc; simp only [add_num, add_den, mul_num, mul_den,
      show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)
  · unfold Q.Eqv invSucc; simp only [add_num, add_den]; first | iring | (push_cast; iring)

/-- **The left estimate**: `e^{σu − λe^u} ≤ (m+1)^{−1−1/(j+1)} e^{−n/(2j+2)}` for `u ≤ −n`,
  `σ ≥ σ' + 1/(2j+2)`. -/
theorem thexp_left {j m n : Nat} {σ u : R}
    (hσ : R.Le (R.ofQ (sigP j + invSucc (2 * j + 1))) σ) (hu : R.Le u (-R.ofQ (mq n))) :
    R.Le (R.exp (σ * u + -(R.exp (R.Lm m) * R.exp u)))
      (R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) m *
        R.exp (-R.ofQ (invSucc (2 * j + 1) * mq n))) := by
  obtain ⟨s0, s1, s2, _⟩ := sigP_facts j
  have hv := R.sig_le_exp (R.ofQ_le s0) (R.ofQ_le s1) (u + R.Lm m)
  have hev : R.Eqv (R.exp (u + R.Lm m)) (R.exp (R.Lm m) * R.exp u) :=
    R.eqv_trans (R.exp_add _ _) (RE.eqv [R.exp u, R.exp (R.Lm m)] (e1 := .mul (.var 0) (.var 1))
      (e2 := .mul (.var 1) (.var 0)) fun v => by qring)
  have hu0 : R.Le u (R.ofQ 0) := R.le_trans hu (R.le_trans (R.neg_le_neg (R.ofQ_le (ofInt_nonneg n)))
    (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by qr2)))
  have hnu : R.Le (R.ofQ 0) (-u) := R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0)
    (e2 := .neg (.const 0)) fun v => by qr2)) (R.neg_le_neg hu0)
  -- `σu − λe^u ≤ −σ'L_m + (σ − σ')u`
  have h1 : R.Le (σ * u + -(R.exp (R.Lm m) * R.exp u))
      (-(R.ofQ (sigP j) * R.Lm m) + (σ + -R.ofQ (sigP j)) * u) := by
    refine R.le_trans (R.le_of_eqv (R.add_respects (R.eqv_refl _) (R.neg_respects
      (R.eqv_symm hev)))) ?_
    refine R.le_trans (R.le_of_eqv (RE.eqv [σ, u, R.Lm m, R.exp (u + R.Lm m)]
      (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.var 3)))
      (e2 := .add (.add (.mul (.const (sigP j)) (.add (.var 1) (.var 2))) (.neg (.var 3)))
        (.add (.neg (.mul (.const (sigP j)) (.var 2))) (.mul (.add (.var 0)
          (.neg (.const (sigP j)))) (.var 1)))) fun v => by qring)) ?_
    refine R.le_trans (R.add_le_add (R.le_trans (R.add_le_add hv (R.le_refl _)) (R.le_of_eqv
      (RE.eqv [R.exp (u + R.Lm m)] (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0)
        fun v => by qringc))) (R.le_refl _)) (R.le_of_eqv ?_)
    exact RE.eqv [-(R.ofQ (sigP j) * R.Lm m) + (σ + -R.ofQ (sigP j)) * u]
      (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) fun v => by qringc
  -- `−σ'L_m ≤ −(1 + 1/(j+1)) log(m+1)`
  have h2 : R.Le (-(R.ofQ (sigP j) * R.Lm m)) (-((R.ofQ 1 + R.ofQ (invSucc j)) * R.lnat m)) := by
    have eq1 : R.Eqv ((R.ofQ 1 + R.ofQ (invSucc j)) * R.lnat m) (R.ofQ (sigP j + sigP j) * R.lnat m) :=
      R.mul_respects (R.eqv_trans R.ofQ_add (R.ofQ_eqv (Q.eqv_symm s2))) (R.eqv_refl _)
    have st : R.Le (R.ofQ (sigP j + sigP j) * R.lnat m)
        (R.ofQ (sigP j + sigP j) * R.lnat m + R.ofQ (sigP j) * R.lpi) :=
      R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (sigP j + sigP j) * R.lnat m] (e1 := .var 0)
        (e2 := .add (.var 0) (.const 0)) fun v => by qringc))
        (R.add_le_add (R.le_refl _) (R.mul_nonneg (R.ofQ_le s0) R.lpi_nonneg))
    have eq2 : R.Eqv (R.ofQ (sigP j + sigP j) * R.lnat m + R.ofQ (sigP j) * R.lpi)
        (R.ofQ (sigP j) * R.Lm m) :=
      RE.eqv [R.lnat m, R.lpi]
        (e1 := .add (.mul (.const (sigP j + sigP j)) (.var 0)) (.mul (.const (sigP j)) (.var 1)))
        (e2 := .mul (.const (sigP j)) (.add (.var 1) (.add (.var 0) (.var 0)))) fun v => by qring
    exact R.neg_le_neg (R.le_trans (R.le_of_eqv eq1) (R.le_trans st (R.le_of_eqv eq2)))
  -- `(σ − σ')u ≤ −n/(2j+2)`
  have h3 : R.Le ((σ + -R.ofQ (sigP j)) * u) (-R.ofQ (invSucc (2 * j + 1) * mq n)) := by
    have hd : R.Le (R.ofQ (invSucc (2 * j + 1))) (σ + -R.ofQ (sigP j)) :=
      R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc (2 * j + 1)))
        (e2 := .add (.const (sigP j + invSucc (2 * j + 1))) (.neg (.const (sigP j))))
        fun v => by qr2)) (R.add_le_add hσ (R.le_refl _))
    refine R.le_trans (R.le_of_eqv (RE.eqv [σ + -R.ofQ (sigP j), u]
      (e1 := .mul (.var 0) (.var 1))
      (e2 := .add (.mul (.const (invSucc (2 * j + 1))) (.var 1))
        (.neg (.mul (.add (.var 0) (.neg (.const (invSucc (2 * j + 1))))) (.neg (.var 1)))))
      fun v => by qring)) ?_
    refine R.le_trans (R.add_le_add (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg _)) hu)
      (R.neg_le_neg (R.mul_nonneg (R.sub_nonneg hd) hnu))) (R.le_of_eqv ?_)
    exact RE.eqv [] (e1 := .add (.mul (.const (invSucc (2 * j + 1))) (.neg (.const (mq n))))
      (.neg (.const 0))) (e2 := .neg (.const (invSucc (2 * j + 1) * mq n))) fun v => by qr2
  exact R.le_trans (R.exp_mono (R.le_trans h1 (R.add_le_add h2 h3))) (R.le_of_eqv (R.exp_add _ _))

theorem R.lam_ge (m : Nat) : R.Le (R.ofQ (mq (m + 1))) (R.exp (R.Lm m)) := by
  have h1 : R.Le (R.ofQ 1) R.pi := R.le_trans (R.ofQ_le (by unfold Q.Le invSucc; decide)) R.one_le_pi
  have hm1 : R.Le (R.ofQ 1) (R.ofQ (mq (m + 1))) := R.ofQ_le (one_le_mq_succ' m)
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq (m + 1)))
    (e2 := .mul (.const 1) (.mul (.const (mq (m + 1))) (.const 1))) fun v => by qr2)) ?_
  refine R.le_trans (Cx.rmul_le2 h1 (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hm1)
    (R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) h1) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _))
      (R.ofQ_le (by unfold Q.Le; decide)))) (R.le_of_eqv (R.eqv_symm (R.exp_Lm m)))

/-- **The right estimate**: `e^{σu − λe^u} ≤ (S+4)! (n+1)^{−2} e^{−m}` for `u ≥ n`, `σ ≤ S`. -/
theorem thexp_right {S m n : Nat} {σ u : R} (hσS : R.Le σ (R.ofQ (mq S)))
    (hu : R.Le (R.ofQ (mq n)) u) :
    R.Le (R.exp (σ * u + -(R.exp (R.Lm m) * R.exp u)))
      ((R.ofQ (mq (fact (S + 4))) * Cx.r2 n) * R.exp (-R.ofQ (invSucc 0 * mq m))) := by
  have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le (ofInt_nonneg _)) hu
  have he1 : R.Le (R.ofQ 1) (R.exp u) := R.le_of_eqv_of_le (R.eqv_symm R.exp_zero) (R.exp_mono hu0)
  have hl := R.lam_ge m
  have hlm1 : R.Le (R.ofQ 0) (R.exp (R.Lm m) + -R.ofQ 1) :=
    R.sub_nonneg (R.le_trans (R.ofQ_le (one_le_mq_succ' m)) hl)
  have hlm : R.Le (R.ofQ 0) (R.exp (R.Lm m) + -R.ofQ 1 + -R.ofQ (mq m)) := by
    refine R.le_trans (R.sub_nonneg (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .const (mq m)) (e2 := .add (.const (mq (m + 1))) (.neg (.const 1))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, neg_num, neg_den,
          show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)))
      (R.add_le_add hl (R.le_refl _)))) (R.le_refl _)
  -- `λe^u ≥ e^u + m`
  have hge : R.Le (R.exp u + R.ofQ (mq m)) (R.exp (R.Lm m) * R.exp u) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.exp u, R.ofQ (mq m)] (e1 := .add (.var 0) (.var 1))
      (e2 := .add (.add (.var 0) (.var 1)) (.add (.const 0) (.const 0))) fun v => by qringc)) ?_
    refine R.le_trans (R.add_le_add (R.le_refl _) (R.add_le_add (R.mul_nonneg hlm1 (R.sub_nonneg he1))
      hlm)) (R.le_of_eqv ?_)
    exact RE.eqv [R.exp u, R.ofQ (mq m), R.exp (R.Lm m)]
      (e1 := .add (.add (.var 0) (.var 1)) (.add (.mul (.add (.var 2) (.neg (.const 1)))
        (.add (.var 0) (.neg (.const 1)))) (.add (.add (.var 2) (.neg (.const 1))) (.neg (.var 1)))))
      (e2 := .mul (.var 2) (.var 0)) fun v => by qringc
  have hX : R.Le (σ * u + -(R.exp (R.Lm m) * R.exp u))
      ((σ * u + -R.exp u) + -R.ofQ (invSucc 0 * mq m)) :=
    R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg hge)) (R.le_of_eqv (RE.eqv
      [σ * u, R.exp u] (e1 := .add (.var 0) (.neg (.add (.var 1) (.const (mq m)))))
      (e2 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.const (invSucc 0 * mq m))))
      fun v => by
        simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b; unfold Q.Eqv mq ofInt invSucc
        simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; first | iring | (push_cast; iring)))
  have hb := Cx.rexp_right (p := 0) (Nat.zero_le 2) hσS hu
  refine R.le_trans (R.exp_mono hX) (R.le_trans (R.le_of_eqv (R.exp_add _ _))
    (R.mul_le_mul_nonneg (R.le_trans (R.le_of_eqv (R.exp_respects (RE.eqv [σ, u, R.exp u]
      (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.var 2)))
      (e2 := .add (.mul (.add (.var 0) (.const (mq 0))) (.var 1)) (.neg (.var 2))) fun v => by
        simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b; generalize v 2 = c
        unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den]
        first | iring | (push_cast; iring)))) hb) (R.exp_nonneg _)))

namespace Cx

/-- **The `m`-th term** `e^{wu − π(m+1)² e^u}`. -/
abbrev thT (w : Cx) (m : Nat) (u : R) : Cx := exp (w * ofR u + -ofR (R.exp (R.Lm m) * R.exp u))

/-- The product-bound constant. -/
abbrev thK (j S : Nat) : Nat := 2 * (6 * fact (S + 4) + 6 * (2 * j + 1 + 1) * (2 * j + 1 + 1))

theorem prod_up {x A B : R} {c C : Nat} (hA : R.Le (R.ofQ 0) A) (hB : R.Le (R.ofQ 0) B)
    (hx : R.Le x (R.ofQ (mq c) * (A * B))) (hcC : c ≤ C) :
    R.Le x ((R.ofQ (mq C) * A) * B) :=
  R.le_trans hx (R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le (ofInt_le (Int.ofNat_le.2 hcC)))
    (R.mul_nonneg hA hB)) (R.le_of_eqv (RE.eqv [A, B] (e1 := .mul (.const (mq C)) (.mul (.var 0)
      (.var 1))) (e2 := .mul (.mul (.const (mq C)) (.var 0)) (.var 1)) fun v => by qring)))

/-- **The product bound for the `θ`-terms** on `σ ≥ 1/2 + 1/(j+1)`, `‖w‖ ≤ S`. -/
theorem thT_tpb {j S : Nat} {w : Cx} (hσ : R.Le (R.ofQ (sigP j + invSucc (2 * j + 1))) w.re)
    (hS : R.Le (norm w) (R.ofQ (mq S))) : TPB (thT w) (thK j S) j := by
  intro m n u hu
  have hA := R.rpow_nonneg (R.ofQ 1 + R.ofQ (invSucc j)) m
  have hB := R.rpow_nonneg (R.ofQ 1 + R.ofQ (invSucc 0)) n
  have hre : R.Eqv (w * ofR u + -ofR (R.exp (R.Lm m) * R.exp u)).re
      (w.re * u + -(R.exp (R.Lm m) * R.exp u)) :=
    RE.eqv [w.re, w.im, u, R.exp (R.Lm m) * R.exp u]
      (e1 := .add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0)))) (.neg (.var 3)))
      (e2 := .add (.mul (.var 0) (.var 2)) (.neg (.var 3))) fun v => by qringc
  have half : R.Le (R.exp (w.re * u + -(R.exp (R.Lm m) * R.exp u)))
      ((R.ofQ (mq (6 * fact (S + 4) + 6 * (2 * j + 1 + 1) * (2 * j + 1 + 1))) *
        R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) m) * r2 n) := by
    refine R.le_cases u (fun hneg => ?_) (fun hpos => ?_)
    · have hun : R.Le u (-R.ofQ (mq n)) := R.le_trans (R.le_of_eqv (RE.eqv [u]
        (e1 := .var 0) (e2 := .neg (.neg (.var 0))) fun v => by qring))
        (R.neg_le_neg (R.le_trans hu (R.le_of_eqv (abs_of_nonpos' hneg))))
      refine prod_up hA hB (c := 6 * (2 * j + 1 + 1) * (2 * j + 1 + 1)) ?_ (by omega)
      refine R.le_trans (thexp_left hσ hun) (R.le_trans (R.mul_le_mul_left' hA
        (exp_neg_lin_le (2 * j + 1) n)) (R.le_of_eqv (RE.eqv [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) m,
          r2 n] (e1 := .mul (.var 0) (.mul (.const (mq (6 * (2 * j + 1 + 1) * (2 * j + 1 + 1))))
            (.var 1))) (e2 := .mul (.const (mq (6 * (2 * j + 1 + 1) * (2 * j + 1 + 1))))
              (.mul (.var 0) (.var 1))) fun v => by qring)))
    · have hun : R.Le (R.ofQ (mq n)) u := R.le_trans hu (R.le_of_eqv (R.abs_of_nonneg hpos))
      have r2A : R.Le (r2 m) (R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) m) :=
        R.rpow_anti (R.add_le_add (R.le_refl _) (R.ofQ_le (invSucc_anti (Nat.zero_le j)))) m
      refine prod_up hA hB (c := 6 * fact (S + 4)) ?_ (by omega)
      refine R.le_trans (thexp_right (re_le_S hS) hun) (R.le_trans (R.mul_le_mul_left'
        (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) hB) (R.le_trans (exp_neg_lin_le 0 m)
          (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) r2A))) (R.le_of_eqv ?_))
      exact RE.eqv [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) m, r2 n]
        (e1 := .mul (.mul (.const (mq (fact (S + 4)))) (.var 1))
          (.mul (.const (mq (6 * (0 + 1) * (0 + 1)))) (.var 0)))
        (e2 := .mul (.const (mq (6 * fact (S + 4)))) (.mul (.var 0) (.var 1))) fun v => by
          simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b; generalize fact (S + 4) = F
          unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; first | iring | (push_cast; iring)
  refine R.le_trans (norm_exp_le2 _) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (R.le_trans (R.le_of_eqv (R.exp_respects hre)) half)) (R.le_of_eqv ?_))
  exact RE.eqv [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) m, r2 n]
    (e1 := .mul (.const (mq 2)) (.mul (.mul (.const (mq (6 * fact (S + 4) +
      6 * (2 * j + 1 + 1) * (2 * j + 1 + 1)))) (.var 0)) (.var 1)))
    (e2 := .mul (.mul (.const (mq (thK j S))) (.var 0)) (.var 1)) fun v => by
      simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b; unfold thK
      generalize 6 * fact (S + 4) + 6 * (2 * j + 1 + 1) * (2 * j + 1 + 1) = F
      unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; first | iring | (push_cast; iring)

theorem locuc_cmul (c : Cx) {g : R → Cx} {ω : Nat → Nat → Nat} (hU : LocUC g ω) :
    LocUC (fun u => c * g u) (fun A k => ω A (cxM c * (k + 1))) := fun A k x y hx hy h =>
  R.le_of_eqv_of_le (norm_respects (cmsub_alg c (g x) (g y)))
    (R.le_trans (norm_mul_le_of (norm_le_cxM c)) (R.le_trans
      (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (hU A _ x y hx hy h))
      (R.le_trans (R.le_of_eqv (RE.eqv []
        (e1 := .mul (.const (mq (cxM c))) (.const (invSucc (cxM c * (k + 1)))))
        (e2 := .const (ofInt ((cxM c : Nat) : Int) * invSucc (cxM c * (k + 1))))
        fun _ => Q.eqv_refl _)) (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _))))))

theorem one_mul_eqv' (Y : Cx) : Eqv (ofR (R.ofQ 1) * Y) Y :=
  ⟨RE.eqv [Y.re, Y.im] (e1 := .add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.var 1))))
      (e2 := .var 0) fun v => by qringc,
    RE.eqv [Y.re, Y.im] (e1 := .add (.mul (.const 1) (.var 1)) (.mul (.const 0) (.var 0)))
      (e2 := .var 1) fun v => by qringc⟩

theorem expneg_cancel (z Y : Cx) : Eqv (exp (-z) * (exp z * Y)) Y := by
  have a := mul_assoc (exp (-z)) (exp z) Y
  have b : Eqv (exp (-z) * exp z) (ofR (R.ofQ 1)) :=
    eqv_trans (mul_comm _ _) (exp_mul_exp_neg' z)
  exact eqv_trans (eqv_symm a) (eqv_trans (mul_respects b (eqv_refl Y)) (one_mul_eqv' Y))

theorem thT_eqv (w : Cx) (m : Nat) (u : R) :
    Eqv (exp (-(w * ofR (R.Lm m))) * gu w (u + R.Lm m)) (thT w m u) :=
  eqv_trans (mul_respects (eqv_refl _) (gu_shift_eqv w (R.Lm m) u)) (expneg_cancel _ _)

theorem Lm_abs (m : Nat) : R.Le (R.abs (R.Lm m)) (R.ofQ (mq (LmB m))) :=
  R.le_of_eqv_of_le (R.abs_of_nonneg (R.Lm_nonneg m)) (R.Lm_le m)

/-- Local uniform continuity of the `θ`-terms. -/
theorem thT_locuc (w : Cx) (m : Nat) :
    LocUC (thT w m) (fun A k => Lg (cxM w) (A + LmB m) * (cxM (exp (-(w * ofR (R.Lm m)))) * (k + 1)
      + 1)) := by
  have h := locuc_congr (thT_eqv w m) (locuc_cmul (exp (-(w * ofR (R.Lm m))))
    (gu_locuc w (Lm_abs m)))
  exact fun A k x y hx hy hxy => h A k x y hx hy hxy

theorem lexp_alg (w : Cx) (a l : R) :
    Eqv (-(w * ofR (a + (l + l)))) (-(w * ofR a) + -((w + w) * ofR l)) :=
  ⟨RE.eqv [w.re, w.im, a, l]
      (e1 := .neg (.add (.mul (.var 0) (.add (.var 2) (.add (.var 3) (.var 3))))
        (.neg (.mul (.var 1) (.const 0)))))
      (e2 := .add (.neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0)))))
        (.neg (.add (.mul (.add (.var 0) (.var 0)) (.var 3))
          (.neg (.mul (.add (.var 1) (.var 1)) (.const 0)))))) fun v => by qringc,
   RE.eqv [w.re, w.im, a, l]
      (e1 := .neg (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.add (.var 2)
        (.add (.var 3) (.var 3))))))
      (e2 := .add (.neg (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.var 2))))
        (.neg (.add (.mul (.add (.var 0) (.var 0)) (.const 0)) (.mul (.add (.var 1) (.var 1))
          (.var 3))))) fun v => by qringc⟩

/-- **The `m`-th term**: `∫_ℝ e^{wu − π(m+1)² e^u} du = π^{−w} (m+1)^{−2w} Γ(w)`. -/
theorem thT_LInt {S : Nat} {w : Cx} (hw0 : ZStrip 1 w) (hS : R.Le (norm w) (R.ofQ (mq S)))
    (m : Nat) {ω : Nat → Nat → Nat} {K : Nat} (hU : LocUC (thT w m) ω) (hD : TDecay (thT w m) K) :
    Eqv (LInt (thT w m) hU hD) ((exp (-(w * ofR R.lpi)) * Gam 1 S w hw0 hS) * npow (w + w) m) := by
  have g := Gam_scale (J := LmB m) hw0 hS (R.Lm_nonneg m) (R.Lm_le_pow m) hU hD
  have e1 : Eqv (LInt (thT w m) hU hD) (exp (-(w * ofR (R.Lm m))) * Gam 1 S w hw0 hS) :=
    eqv_trans (eqv_symm (expneg_cancel _ _)) (mul_respects (eqv_refl _) g)
  refine eqv_trans e1 (eqv_trans (mul_respects (eqv_trans (exp_respects (eqv_trans (neg_respects
    (mul_respects (eqv_refl _) (ofR_respects' (R.eqv_refl _)))) (lexp_alg w _ _))) (exp_add _ _))
    (eqv_refl _)) ?_)
  generalize exp (-(w * ofR R.lpi)) = A
  generalize Gam 1 S w hw0 hS = G
  unfold npow
  generalize exp (-((w + w) * ofR (R.lnat m))) = B
  exact ⟨RE.eqv [A.re, A.im, B.re, B.im, G.re, G.im]
      (e1 := .add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 4))
        (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 5))))
      (e2 := .add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 2))
        (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 3))))
      fun v => by qring,
    RE.eqv [A.re, A.im, B.re, B.im, G.re, G.im]
      (e1 := .add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 5))
        (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 4)))
      (e2 := .add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 3))
        (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 2)))
      fun v => by qring⟩

/-! ## The Mellin transform -/

theorem zstrip_of {j : Nat} {w : Cx} (hσ : R.Le (R.ofQ (sigP j + invSucc (2 * j + 1))) w.re) :
    ZStrip 1 w := by
  refine R.le_trans (R.ofQ_le ?_) hσ
  have e : Q.Eqv (sigP j + invSucc (2 * j + 1))
      (invSucc 1 + (invSucc j * invSucc 1 + invSucc (2 * j + 1))) := by
    unfold sigP Q.Eqv invSucc; simp only [add_num, add_den, mul_num, mul_den,
      show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)
  refine Q.le_of_le_of_eqv (Q.le_trans (Q.le_of_eqv (by
    unfold Q.Eqv; simp only [add_num, add_den, show (0 : Q).num = 0 from rfl,
      show (0 : Q).den = 1 from rfl]; first | iring | (push_cast; iring) : Q.Eqv (invSucc 1) (invSucc 1 + 0)))
    (Q.add_le_add (Q.le_refl _) (add_nonneg (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _))
      (invSucc_nonneg _)))) (Q.eqv_symm e)

theorem zhalf_of {j : Nat} {w : Cx} (hσ : R.Le (R.ofQ (sigP j + invSucc (2 * j + 1))) w.re) :
    ZHalf j (w + w) := by
  obtain ⟨_, _, s2, _⟩ := sigP_facts j
  refine R.le_trans ?_ (R.add_le_add hσ hσ)
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.const (invSucc j)))
    (e2 := .add (.add (.const (sigP j + sigP j)) (.const 0)) (.const 0)) fun v => by
      simp only [RE.ev]; refine Q.eqv_trans (Q.eqv_symm s2) ?_
      unfold Q.Eqv; simp only [add_num, add_den, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; first | iring | (push_cast; iring))) ?_
  refine R.le_trans (R.add_le_add (R.add_le_add (R.le_refl _) (R.ofQ_le (invSucc_nonneg (2 * j + 1))))
    (R.ofQ_le (invSucc_nonneg (2 * j + 1)))) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .add (.add (.const (sigP j + sigP j)) (.const (invSucc (2 * j + 1))))
      (.const (invSucc (2 * j + 1))))
    (e2 := .add (.const (sigP j + invSucc (2 * j + 1))) (.const (sigP j + invSucc (2 * j + 1))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den]; first | iring | (push_cast; iring)

theorem npow_dbound {j : Nat} {s : Cx} (hs : ZHalf j s) : DBound (npow s) 2 j := fun m =>
  R.le_trans (norm_npow_le s m) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (R.rpow_anti hs m))

theorem dsum_npow (s : Cx) : ∀ N, Eqv (dsum (npow s) N) (zsum s N)
  | 0 => eqv_refl _
  | N + 1 => add_respects (dsum_npow s N) (eqv_refl _)

theorem dLim_zeta {j : Nat} {s : Cx} (hs : ZHalf j s) :
    Eqv (dLim (npow s) (npow_dbound hs)) (zeta j s hs) :=
  dLim_eqv_of (npow_dbound hs) (C := 2) (fun k => zμ j k) fun k N hN =>
    R.le_of_eqv_of_le (norm_respects (add_respects (dsum_npow s N) (eqv_refl _)))
      (R.le_trans (zeta_spec hs k N hN) (R.le_of_eqv (two_k_eqv k)))

/-- **The Mellin transform of `ψ`**: for `Re w ≥ 1/2 + 1/(j+1)`,
  `∫_ℝ Σ_{m ≥ 1} e^{wu − πm² e^u} du = π^{−w} Γ(w) ζ(2w)`. -/
theorem mellin_psi {j S : Nat} {w : Cx} (hσ : R.Le (R.ofQ (sigP j + invSucc (2 * j + 1))) w.re)
    (hS : R.Le (norm w) (R.ofQ (mq S))) :
    Eqv (LInt (tsumF (thT w) (thT_tpb hσ hS)) (locuc_tsum (fun m => thT_locuc w m) (thT_tpb hσ hS))
        (tdecay_tsum (thT_tpb hσ hS)))
      ((exp (-(w * ofR R.lpi)) * Gam 1 S w (zstrip_of hσ) hS) * zeta j (w + w) (zhalf_of hσ)) := by
  have hP := thT_tpb hσ hS
  have eT := LInt_tsum (fun m => thT_locuc w m) hP
  have hN := npow_dbound (zhalf_of hσ)
  have hC := dLim_congr (lint_dbound (fun m => thT_locuc w m) hP)
    (DBound_cmul (exp (-(w * ofR R.lpi)) * Gam 1 S w (zstrip_of hσ) hS) hN)
    fun m => thT_LInt (zstrip_of hσ) hS m _ _
  have hM := dLim_cmul (exp (-(w * ofR R.lpi)) * Gam 1 S w (zstrip_of hσ) hS) hN
    (DBound_cmul (exp (-(w * ofR R.lpi)) * Gam 1 S w (zstrip_of hσ) hS) hN)
  exact eqv_trans eT (eqv_trans hC (eqv_trans hM (mul_respects (eqv_refl _) (dLim_zeta _))))

end Cx

end TDLean.Constructive
