/-
  TDLean.PureReal.CMellin -- **H60: the Mellin transform of `ψ`, `π^{−w} Γ(w) ζ(2w) = ∫_ℝ Σ_{m ≥ 1} e^{wu − πm² e^u} du`,
  with no axioms at all** (the parts of `TDLean.Constructive.CxMellin` the RH chain uses).

  `2 ≤ π ≤ 4` from the certified brackets of `π/2` (`PiT.z_lo`, `PiT.z_hi`); `log π` (`R.lpi`) and `L_m = log(π (m+1)²)`
  (`R.Lm`). Each term is the scaled `Γ` (`C.Gam_scale` with `λ = π(m+1)² = e^{L_m}`; `C.thT_LInt`), and the series of
  the terms satisfies the product bound (`C.thT_tpb`): for `u ≤ 0`, `e^{σu − λe^u} ≤ λ^{−σ'} e^{(σ−σ')u}` from `σ'v ≤ e^v`
  (`0 ≤ σ' ≤ 1`, `R.sig_le_exp`; `thexp_left`), and for `u ≥ 0`, `e^{σu − λe^u} ≤ e^{σu − e^u} e^{−(λ−1)}` (`thexp_right`):
  **`C.mellin_psi`**.

  Guards: `TDLean/Audit/PureRealWave100.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CLineSeries
import TDLean.PureReal.PiDef
import TDLean.PureReal.Log

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

/-! ### `log π` and `L_m = log(π (m+1)²)` -/

theorem R.two_le_piM : R.Le (R.ofQ 2) R.pi :=
  R.le_trans (R.ofQ_le (by decide +kernel : Q.Le 2 (qpiL2 + qpiL2)))
    (R.le_trans (R.le_of_eqv (R.eqv_symm R.ofQ_add)) (show R.Le _ (PiT.z + PiT.z) from R.add_le_add PiT.z_lo PiT.z_lo))

theorem R.pi_le_fourM : R.Le R.pi (R.ofQ 4) :=
  R.le_trans (show R.Le (PiT.z + PiT.z) _ from R.add_le_add PiT.z_hi PiT.z_hi)
    (R.le_trans (R.le_of_eqv R.ofQ_add) (R.ofQ_le (by decide +kernel : Q.Le (qpiU2 + qpiU2) 4)))

theorem R.one_le_pi : R.Le (R.ofQ (invSucc 0)) R.pi := R.le_trans (R.ofQ_le (by decide)) R.two_le_piM

def R.piPB : R.PosBound R.pi := R.posBound_of_ge 0 R.one_le_pi

/-- `log π`. -/
def R.lpi : R := R.log R.pi R.piPB

theorem R.exp_lpi : R.Eqv (R.exp R.lpi) R.pi := R.exp_log _ _

theorem R.lpi_nonneg : R.Le (R.ofQ 0) R.lpi :=
  R.le_of_exp_le (R.le_of_eqv_of_le R.exp_zero (R.le_trans (R.ofQ_le (by decide : Q.Le 1 (invSucc 0)))
    (R.le_trans R.one_le_pi (R.le_of_eqv (R.eqv_symm R.exp_lpi)))))

/-- `L_m = log π + 2 log(m+1)`. -/
abbrev R.Lm (m : Nat) : R := R.lpi + (R.lnat m + R.lnat m)

theorem R.Lm_nonneg (m : Nat) : R.Le (R.ofQ 0) (R.Lm m) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.add (.const 0) (.const 0))) fun _ =>
    show Q.Eqv 0 (0 + (0 + 0)) by decide)) (R.add_le_add R.lpi_nonneg (R.add_le_add (R.lnat_nonneg m) (R.lnat_nonneg m)))

theorem R.exp_Lm (m : Nat) : R.Eqv (R.exp (R.Lm m)) (R.pi * (R.ofQ (qn (m + 1)) * R.ofQ (qn (m + 1)))) :=
  R.eqv_trans (R.exp_add _ _) (R.mul_respects R.exp_lpi (R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.exp_lnat m) (R.exp_lnat m))))

/-- `x ≤ e^x`. -/
theorem R.le_exp_self {x : R} (hx : R.Le (R.ofQ 0) x) : R.Le x (R.exp x) :=
  R.le_trans (R.le_trans (R.le_of_eqv (R.eqv_symm (C.zero_add_r x))) (R.add_le_add (R.ofQ_le (by decide : Q.Le 0 1)) (R.le_refl _)))
    (R.one_add_le_exp hx)

/-- The bound `L_m ≤ 4(m+1)²`. -/
abbrev LmB (m : Nat) : Nat := 4 * ((m + 1) * (m + 1))

theorem R.Lm_le (m : Nat) : R.Le (R.Lm m) (R.ofQ (qn (LmB m))) :=
  R.le_trans (R.le_exp_self (R.Lm_nonneg m)) (R.le_trans (R.le_of_eqv (R.exp_Lm m))
    (R.le_trans (R.mul_le_mul_right_r R.pi_le_fourM (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) (R.ofQ_le (Q.ofNat_nonneg _))))
      (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const 4) (.mul (.const (qn (m + 1))) (.const (qn (m + 1))))) (e2 := .const (qn (LmB m)))
        fun _ => show Q.Eqv (4 * (qn (m + 1) * qn (m + 1))) (qn (4 * ((m + 1) * (m + 1)))) by pring))))

theorem le_two_pow_succ : ∀ n : Nat, n + 1 ≤ 2 ^ n
  | 0 => Nat.le_refl 1
  | n + 1 => by
    have ih := Nat.mul_le_mul_right 2 (le_two_pow_succ n)
    have e : (n + 1) * 2 = n + 1 + 1 + n := by nring
    rw [e] at ih
    exact Nat.le_trans (Nat.le_add_right _ n) ih

theorem R.Lm_le_pow (m : Nat) : R.Le (R.Lm m) (R.ofQ (qn (2 ^ LmB m))) :=
  R.le_trans (R.Lm_le m) (R.ofQ_le (Q.ofZ_le (Z.ofNat_le (Nat.le_trans (Nat.le_succ _) (le_two_pow_succ _)))))

/-! ### The two estimates -/

/-- `σ' v ≤ e^v` for `0 ≤ σ' ≤ 1`. -/
theorem R.sig_le_exp {σ : R} (h0 : R.Le (R.ofQ 0) σ) (h1 : R.Le σ (R.ofQ 1)) (v : R) : R.Le (σ * v) (R.exp v) :=
  R.le_cases v (fun hv => R.le_trans (R.mul_le_mul_left h0 hv) (R.le_trans (R.le_of_eqv (RE.eqv [σ] (e1 := .mul (.var 0) (.const 0))
      (e2 := .const 0) fun w => by
        show Q.Eqv (w 0 * 0) 0
        generalize w 0 = a; pring)) (R.exp_nonneg v)))
    (fun hv => R.le_trans (R.mul_le_mul_right_r h1 hv) (R.le_trans (R.le_of_eqv (RE.eqv [v] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0)
      fun w => by
        show Q.Eqv (1 * w 0) (w 0)
        generalize w 0 = a; pring)) (R.le_exp_self hv)))

/-- `σ' = (1 + 1/(j+1))/2`. -/
def sigP (j : Nat) : Q := (1 + invSucc j) * invSucc 1

theorem sigP_facts (j : Nat) : Q.Le 0 (sigP j) ∧ Q.Le (sigP j) 1 ∧ Q.Eqv (sigP j + sigP j) (1 + invSucc j) ∧
    Q.Eqv (invSucc j) (invSucc (2 * j + 1) + invSucc (2 * j + 1)) :=
  ⟨Q.mul_nonneg (Q.add_nonneg (by decide) (Q.invSucc_nonneg _)) (Q.invSucc_nonneg 1),
   Q.le_trans (Q.le_of_eqv' (show Q.Eqv (sigP j) (invSucc 1 + invSucc 1 * invSucc j) by unfold sigP; generalize invSucc j = i; pring))
    (Q.le_trans (Q.add_le_add (Q.le_refl _) (Q.mul_le_mul_left' (Q.invSucc_nonneg 1) (Q.invSucc_le_one j)))
      (by decide : Q.Le (invSucc 1 + invSucc 1 * 1) 1)),
   show Q.Eqv (sigP j + sigP j) (1 + invSucc j) by unfold sigP; generalize invSucc j = i; pring,
   show Q.Eqv (invSucc j) (invSucc (2 * j + 1) + invSucc (2 * j + 1)) by pring⟩

/-- **The left estimate**: `e^{σu − λe^u} ≤ (m+1)^{−1−1/(j+1)} e^{−n/(2j+2)}` for `u ≤ −n`, `σ ≥ σ' + 1/(2j+2)`. -/
theorem thexp_left {j m n : Nat} {σ u : R} (hσ : R.Le (R.ofQ (sigP j + invSucc (2 * j + 1))) σ) (hu : R.Le u (-R.ofQ (qn n))) :
    R.Le (R.exp (σ * u + -(R.exp (R.Lm m) * R.exp u)))
      (R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) m * R.exp (-R.ofQ (invSucc (2 * j + 1) * qn n))) := by
  obtain ⟨s0, s1, s2, _⟩ := sigP_facts j
  have hv := R.sig_le_exp (R.ofQ_le s0) (R.ofQ_le s1) (u + R.Lm m)
  have hev : R.Eqv (R.exp (u + R.Lm m)) (R.exp (R.Lm m) * R.exp u) := R.eqv_trans (R.exp_add _ _) (R.mul_comm _ _)
  have hu0 : R.Le u (R.ofQ 0) := R.le_trans hu (C.neg_qn_le_zero n)
  have hnu : R.Le (R.ofQ 0) (-u) := R.le_trans (R.le_of_eqv (R.eqv_symm R.neg_zero_eqv')) (R.neg_le_neg hu0)
  have h1 : R.Le (σ * u + -(R.exp (R.Lm m) * R.exp u)) (-(R.ofQ (sigP j) * R.Lm m) + (σ + -R.ofQ (sigP j)) * u) := by
    refine R.le_trans (R.le_of_eqv (R.add_respects (R.eqv_refl _) (R.neg_respects (R.eqv_symm hev)))) ?_
    generalize R.Lm m = L at hv ⊢
    generalize R.exp (u + L) = E at hv ⊢
    refine R.le_trans (R.le_of_eqv (RE.eqv [σ, u, L, E] (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.var 3)))
      (e2 := .add (.add (.mul (.const (sigP j)) (.add (.var 1) (.var 2))) (.neg (.var 3)))
        (.add (.neg (.mul (.const (sigP j)) (.var 2))) (.mul (.add (.var 0) (.neg (.const (sigP j)))) (.var 1)))) fun v => by
          show Q.Eqv (v 0 * v 1 + -v 3) (sigP j * (v 1 + v 2) + -v 3 + (-(sigP j * v 2) + (v 0 + -sigP j) * v 1))
          generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; generalize v 3 = d; generalize sigP j = p; pring)) ?_
    exact R.le_trans (R.add_le_add (R.le_trans (R.add_le_add hv (R.le_refl _)) (R.le_of_eqv (C.R.self_sub_eqv E))) (R.le_refl _))
      (R.le_of_eqv (C.zero_add_r _))
  have h2 : R.Le (-(R.ofQ (sigP j) * R.Lm m)) (-((R.ofQ 1 + R.ofQ (invSucc j)) * R.lnat m)) := by
    have eq1 : R.Eqv ((R.ofQ 1 + R.ofQ (invSucc j)) * R.lnat m) (R.ofQ (sigP j + sigP j) * R.lnat m) :=
      R.mul_respects (R.eqv_trans R.ofQ_add (R.ofQ_eqv (Q.eqv_symm' s2))) (R.eqv_refl _)
    have st : R.Le (R.ofQ (sigP j + sigP j) * R.lnat m) (R.ofQ (sigP j + sigP j) * R.lnat m + R.ofQ (sigP j) * R.lpi) :=
      R.le_trans (R.le_of_eqv (R.eqv_symm (C.add_zero_r _))) (R.add_le_add (R.le_refl _) (R.mul_nonneg (R.ofQ_le s0) R.lpi_nonneg))
    have eq2 : R.Eqv (R.ofQ (sigP j + sigP j) * R.lnat m + R.ofQ (sigP j) * R.lpi) (R.ofQ (sigP j) * R.Lm m) :=
      RE.eqv [R.lnat m, R.lpi] (e1 := .add (.mul (.const (sigP j + sigP j)) (.var 0)) (.mul (.const (sigP j)) (.var 1)))
        (e2 := .mul (.const (sigP j)) (.add (.var 1) (.add (.var 0) (.var 0)))) fun v => by
          show Q.Eqv ((sigP j + sigP j) * v 0 + sigP j * v 1) (sigP j * (v 1 + (v 0 + v 0)))
          generalize v 0 = a; generalize v 1 = b; generalize sigP j = p; pring
    exact R.neg_le_neg (R.le_trans (R.le_of_eqv eq1) (R.le_trans st (R.le_of_eqv eq2)))
  have h3 : R.Le ((σ + -R.ofQ (sigP j)) * u) (-R.ofQ (invSucc (2 * j + 1) * qn n)) := by
    have hd : R.Le (R.ofQ (invSucc (2 * j + 1))) (σ + -R.ofQ (sigP j)) :=
      R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc (2 * j + 1))) (e2 := .add (.const (sigP j + invSucc (2 * j + 1))) (.neg (.const (sigP j))))
        fun _ => by
          show Q.Eqv (invSucc (2 * j + 1)) (sigP j + invSucc (2 * j + 1) + -sigP j)
          generalize sigP j = p; generalize invSucc (2 * j + 1) = i; pring)) (R.add_le_add hσ (R.le_refl _))
    generalize σ + -R.ofQ (sigP j) = D at hd ⊢
    refine R.le_trans (R.le_of_eqv (RE.eqv [D, u] (e1 := .mul (.var 0) (.var 1))
      (e2 := .add (.mul (.const (invSucc (2 * j + 1))) (.var 1)) (.neg (.mul (.add (.var 0) (.neg (.const (invSucc (2 * j + 1))))) (.neg (.var 1)))))
      fun v => by
        show Q.Eqv (v 0 * v 1) (invSucc (2 * j + 1) * v 1 + -((v 0 + -invSucc (2 * j + 1)) * -v 1))
        generalize v 0 = a; generalize v 1 = b; generalize invSucc (2 * j + 1) = i; pring)) ?_
    refine R.le_trans (R.add_le_add (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg _)) hu) (R.neg_le_neg (R.mul_nonneg (R.sub_nonneg hd) hnu)))
      (R.le_of_eqv ?_)
    exact RE.eqv [] (e1 := .add (.mul (.const (invSucc (2 * j + 1))) (.neg (.const (qn n)))) (.neg (.const 0)))
      (e2 := .neg (.const (invSucc (2 * j + 1) * qn n))) fun _ => by
        show Q.Eqv (invSucc (2 * j + 1) * -qn n + -0) (-(invSucc (2 * j + 1) * qn n))
        generalize invSucc (2 * j + 1) = i; generalize qn n = q; pring
  exact R.le_trans (R.exp_mono (R.le_trans h1 (R.add_le_add h2 h3))) (R.le_of_eqv (R.exp_add _ _))

theorem R.lam_ge (m : Nat) : R.Le (R.ofQ (qn (m + 1))) (R.exp (R.Lm m)) := by
  have h1 : R.Le (R.ofQ 1) R.pi := R.le_trans (R.ofQ_le (by decide : Q.Le 1 (invSucc 0))) R.one_le_pi
  have hm1 : R.Le (R.ofQ 1) (R.ofQ (qn (m + 1))) := R.ofQ_le (one_le_mq_succ' m)
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (qn (m + 1))) (e2 := .mul (.const 1) (.mul (.const (qn (m + 1))) (.const 1)))
    fun _ => show Q.Eqv (qn (m + 1)) (1 * (qn (m + 1) * 1)) by generalize qn (m + 1) = q; pring)) ?_
  exact R.le_trans (C.rmul_le2 h1 (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) hm1) (R.le_trans (R.ofQ_le (by decide)) h1)
    (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) (R.ofQ_le (by decide)))) (R.le_of_eqv (R.eqv_symm (R.exp_Lm m)))

/-- **The right estimate**: `e^{σu − λe^u} ≤ (S+4)! (n+1)^{−2} e^{−m}` for `u ≥ n`, `σ ≤ S`. -/
theorem thexp_right {S m n : Nat} {σ u : R} (hσS : R.Le σ (R.ofQ (qn S))) (hu : R.Le (R.ofQ (qn n)) u) :
    R.Le (R.exp (σ * u + -(R.exp (R.Lm m) * R.exp u))) ((R.ofQ (qn (C.fact (S + 4))) * C.r2 n) * R.exp (-R.ofQ (invSucc 0 * qn m))) := by
  have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le (Q.ofNat_nonneg _)) hu
  have he1 : R.Le (R.ofQ 1) (R.exp u) := R.le_of_eqv_of_le (R.eqv_symm R.exp_zero) (R.exp_mono hu0)
  have hl := R.lam_ge m
  have hlm1 : R.Le (R.ofQ 0) (R.exp (R.Lm m) + -R.ofQ 1) := R.sub_nonneg (R.le_trans (R.ofQ_le (one_le_mq_succ' m)) hl)
  have hlm : R.Le (R.ofQ 0) (R.exp (R.Lm m) + -R.ofQ 1 + -R.ofQ (qn m)) :=
    R.sub_nonneg (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (qn m)) (e2 := .add (.const (qn (m + 1))) (.neg (.const 1)))
      fun _ => show Q.Eqv (qn m) (qn (m + 1) + -1) by pring)) (R.add_le_add hl (R.le_refl _)))
  generalize R.exp (R.Lm m) = Λ at hl hlm1 hlm ⊢
  have hge : R.Le (R.exp u + R.ofQ (qn m)) (Λ * R.exp u) := by
    generalize R.exp u = eu at he1 ⊢
    refine R.le_trans (R.le_of_eqv (RE.eqv [eu, R.ofQ (qn m)] (e1 := .add (.var 0) (.var 1))
      (e2 := .add (.add (.var 0) (.var 1)) (.add (.const 0) (.const 0))) fun v => by
        show Q.Eqv (v 0 + v 1) (v 0 + v 1 + (0 + 0))
        generalize v 0 = a; generalize v 1 = b; pring)) ?_
    refine R.le_trans (R.add_le_add (R.le_refl _) (R.add_le_add (R.mul_nonneg hlm1 (R.sub_nonneg he1)) hlm)) (R.le_of_eqv ?_)
    exact RE.eqv [eu, R.ofQ (qn m), Λ]
      (e1 := .add (.add (.var 0) (.var 1)) (.add (.mul (.add (.var 2) (.neg (.const 1))) (.add (.var 0) (.neg (.const 1))))
        (.add (.add (.var 2) (.neg (.const 1))) (.neg (.var 1)))))
      (e2 := .mul (.var 2) (.var 0)) fun v => by
        show Q.Eqv (v 0 + v 1 + ((v 2 + -1) * (v 0 + -1) + (v 2 + -1 + -v 1))) (v 2 * v 0)
        generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; pring
  have hX : R.Le (σ * u + -(Λ * R.exp u)) ((σ * u + -R.exp u) + -R.ofQ (invSucc 0 * qn m)) :=
    R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg hge)) (R.le_of_eqv (RE.eqv [σ * u, R.exp u]
      (e1 := .add (.var 0) (.neg (.add (.var 1) (.const (qn m))))) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.const (invSucc 0 * qn m))))
      fun v => by
        show Q.Eqv (v 0 + -(v 1 + qn m)) (v 0 + -v 1 + -(invSucc 0 * qn m))
        generalize v 0 = a; generalize v 1 = b; generalize qn m = q; pring))
  have hb := C.rexp_right (p := 0) (Nat.zero_le 2) hσS hu
  refine R.le_trans (R.exp_mono hX) (R.le_trans (R.le_of_eqv (R.exp_add _ _)) (R.mul_le_mul_right_r (R.le_trans (R.le_of_eqv (R.exp_respects
    (RE.eqv [σ, u, R.exp u] (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.var 2))) (e2 := .add (.mul (.add (.var 0) (.const (qn 0))) (.var 1)) (.neg (.var 2)))
      fun v => by
        show Q.Eqv (v 0 * v 1 + -v 2) ((v 0 + qn 0) * v 1 + -v 2)
        generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; pring))) hb) (R.exp_nonneg _)))

namespace C

def onemul_algL : CE := (.mul (.ofQ 1) (.var 0))
def onemul_algR : CE := (.var 0)

theorem onemul_alg (Y : C) : Eqv ((ofR (R.ofQ 1)) * Y) Y := by
  have e : Eqv (onemul_algL.toC [Y]) (onemul_algR.toC [Y]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def lexpb_algL : CE := (.neg (.mul (.var 0) (.add (.var 1) (.add (.var 2) (.var 2)))))
def lexpb_algR : CE := (.add (.neg (.mul (.var 0) (.var 1))) (.neg (.mul (.add (.var 0) (.var 0)) (.var 2))))

theorem lexpb_alg (w A Lc : C) : Eqv (-((w * (A + (Lc + Lc))))) ((-((w * A))) + (-(((w + w) * Lc)))) := by
  have e : Eqv (lexpb_algL.toC [w, A, Lc]) (lexpb_algR.toC [w, A, Lc]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def swap3_algL : CE := (.mul (.mul (.var 0) (.var 1)) (.var 2))
def swap3_algR : CE := (.mul (.mul (.var 0) (.var 2)) (.var 1))

theorem swap3_alg (A B G : C) : Eqv ((A * B) * G) ((A * G) * B) := by
  have e : Eqv (swap3_algL.toC [A, B, G]) (swap3_algR.toC [A, B, G]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e


/-- **The `m`-th term** `e^{wu − π(m+1)² e^u}`. -/
abbrev thT (w : C) (m : Nat) (u : R) : C := cexp (w * ofR u + -ofR (R.exp (R.Lm m) * R.exp u))

/-- The product-bound constant. -/
abbrev thK (j S : Nat) : Nat := 2 * (6 * fact (S + 4) + 6 * (2 * j + 1 + 1) * (2 * j + 1 + 1))

theorem prod_up {x A B : R} {c Cn : Nat} (hA : R.Le (R.ofQ 0) A) (hB : R.Le (R.ofQ 0) B) (hx : R.Le x (R.ofQ (qn c) * (A * B))) (hcC : c ≤ Cn) :
    R.Le x ((R.ofQ (qn Cn) * A) * B) :=
  R.le_trans hx (R.le_trans (R.mul_le_mul_right_r (R.ofQ_le (Q.ofZ_le (Z.ofNat_le hcC))) (R.mul_nonneg hA hB)) (R.le_of_eqv (RE.eqv [A, B]
    (e1 := .mul (.const (qn Cn)) (.mul (.var 0) (.var 1))) (e2 := .mul (.mul (.const (qn Cn)) (.var 0)) (.var 1)) fun v => by
      show Q.Eqv (qn Cn * (v 0 * v 1)) (qn Cn * v 0 * v 1)
      generalize v 0 = a; generalize v 1 = b; generalize qn Cn = q; pring)))

theorem tpbL_c (c : Nat) (A B : R) : R.Eqv (A * (R.ofQ (qn c) * B)) (R.ofQ (qn c) * (A * B)) :=
  RE.eqv [A, B] (e1 := .mul (.var 0) (.mul (.const (qn c)) (.var 1))) (e2 := .mul (.const (qn c)) (.mul (.var 0) (.var 1))) fun v => by
    show Q.Eqv (v 0 * (qn c * v 1)) (qn c * (v 0 * v 1))
    generalize v 0 = a; generalize v 1 = b; generalize qn c = q; pring

theorem tpbR_c (F : Nat) (A B : R) : R.Eqv ((R.ofQ (qn F) * B) * (R.ofQ (qn (6 * (0 + 1) * (0 + 1))) * A)) (R.ofQ (qn (6 * F)) * (A * B)) :=
  RE.eqv [A, B] (e1 := .mul (.mul (.const (qn F)) (.var 1)) (.mul (.const (qn (6 * (0 + 1) * (0 + 1)))) (.var 0)))
    (e2 := .mul (.const (qn (6 * F))) (.mul (.var 0) (.var 1))) fun v => by
      show Q.Eqv (qn F * v 1 * (qn (6 * (0 + 1) * (0 + 1)) * v 0)) (qn (6 * F) * (v 0 * v 1))
      generalize v 0 = a; generalize v 1 = b; pring

theorem tpbF_c (X : Nat) (A B : R) : R.Eqv (R.ofQ (qn 2) * ((R.ofQ (qn X) * A) * B)) ((R.ofQ (qn (2 * X)) * A) * B) :=
  RE.eqv [A, B] (e1 := .mul (.const (qn 2)) (.mul (.mul (.const (qn X)) (.var 0)) (.var 1))) (e2 := .mul (.mul (.const (qn (2 * X))) (.var 0)) (.var 1))
    fun v => by
      show Q.Eqv (qn 2 * (qn X * v 0 * v 1)) (qn (2 * X) * v 0 * v 1)
      generalize v 0 = a; generalize v 1 = b; pring

/-- **The product bound for the `θ`-terms** on `σ ≥ 1/2 + 1/(j+1)`, `n1 w ≤ S`. -/
theorem thT_tpb {j S : Nat} {w : C} (hσ : R.Le (R.ofQ (sigP j + invSucc (2 * j + 1))) w.re) (hS : R.Le (n1 w) (R.ofQ (qn S))) :
    TPB (thT w) (thK j S) j := by
  intro m n u hu
  have hA := R.rpow_nonneg (R.ofQ 1 + R.ofQ (invSucc j)) m
  have hB := R.rpow_nonneg (R.ofQ 1 + R.ofQ (invSucc 0)) n
  have hre : R.Eqv (w * ofR u + -ofR (R.exp (R.Lm m) * R.exp u)).re (w.re * u + -(R.exp (R.Lm m) * R.exp u)) :=
    RE.eqv [w.re, w.im, u, R.exp (R.Lm m) * R.exp u] (e1 := .add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0)))) (.neg (.var 3)))
      (e2 := .add (.mul (.var 0) (.var 2)) (.neg (.var 3))) fun v => by
        show Q.Eqv (v 0 * v 2 + -(v 1 * 0) + -v 3) (v 0 * v 2 + -v 3)
        generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; generalize v 3 = d; pring
  have half : R.Le (R.exp (w.re * u + -(R.exp (R.Lm m) * R.exp u)))
      ((R.ofQ (qn (6 * fact (S + 4) + 6 * (2 * j + 1 + 1) * (2 * j + 1 + 1))) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) m) * r2 n) := by
    refine R.le_cases u (fun hneg => ?_) (fun hpos => ?_)
    · have hun : R.Le u (-R.ofQ (qn n)) :=
        R.le_trans (R.le_of_eqv (R.eqv_symm (R.neg_neg_eqv u))) (R.neg_le_neg (R.le_trans hu (R.le_of_eqv (R.abs_of_nonposG hneg))))
      refine prod_up hA hB (c := 6 * (2 * j + 1 + 1) * (2 * j + 1 + 1)) ?_ (Nat.le_add_left _ _)
      exact R.le_trans (thexp_left hσ hun) (R.le_trans (R.mul_le_mul_left hA (exp_neg_lin_le (2 * j + 1) n)) (R.le_of_eqv (tpbL_c _ _ _)))
    · have hun : R.Le (R.ofQ (qn n)) u := R.le_trans hu (R.le_of_eqv (R.abs_of_nonneg' hpos))
      have r2A : R.Le (r2 m) (R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) m) :=
        R.rpow_anti (R.add_le_add (R.le_refl _) (R.ofQ_le (Q.invSucc_anti (Nat.zero_le j)))) m
      refine prod_up hA hB (c := 6 * fact (S + 4)) ?_ (Nat.le_add_right _ _)
      exact R.le_trans (thexp_right (re_le_S hS) hun) (R.le_trans (R.mul_le_mul_left (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) hB)
        (R.le_trans (exp_neg_lin_le 0 m) (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) r2A))) (R.le_of_eqv (tpbR_c _ _ _)))
  exact R.le_trans (norm_exp_le2 _) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (R.le_trans (R.le_of_eqv (R.exp_respects hre)) half))
    (R.le_of_eqv (tpbF_c _ _ _)))

theorem locuc_cmul (c : C) {g : R → C} {ω : Nat → Nat → Nat} (hU : LocUC g ω) : LocUC (fun u => c * g u) (fun A k => ω A (cxM c * (k + 1))) :=
  fun A k x y hx hy h => R.le_of_eqv_of_le (n1_respects (cmsub_alg c (g x) (g y)))
    (R.le_trans (n1_mul_le_ofQ (n1_le_cxM c)) (small_mul (hU A _ x y hx hy h)))

theorem expneg_cancel (z Y : C) : Eqv (cexp (-z) * (cexp z * Y)) Y :=
  eqv_trans (eqv_symm (mul_assoc _ _ _)) (eqv_trans (mul_respects (eqv_trans (mul_comm _ _) (exp_mul_exp_neg' z)) (eqv_refl Y)) (onemul_alg Y))

theorem thT_eqv (w : C) (m : Nat) (u : R) : Eqv (cexp (-(w * ofR (R.Lm m))) * gu w (u + R.Lm m)) (thT w m u) :=
  eqv_trans (mul_respects (eqv_refl _) (gu_shift_eqv w (R.Lm m) u)) (expneg_cancel _ _)

theorem Lm_abs (m : Nat) : R.Le (R.abs (R.Lm m)) (R.ofQ (qn (LmB m))) := R.le_of_eqv_of_le (R.abs_of_nonneg' (R.Lm_nonneg m)) (R.Lm_le m)

/-- Local uniform continuity of the `θ`-terms. -/
theorem thT_locuc (w : C) (m : Nat) :
    LocUC (thT w m) (fun A k => Lg (cxM w) (A + LmB m) * (cxM (cexp (-(w * ofR (R.Lm m)))) * (k + 1) + 1)) := by
  have h := locuc_congr (thT_eqv w m) (locuc_cmul (cexp (-(w * ofR (R.Lm m)))) (gu_locuc w (Lm_abs m)))
  exact fun A k x y hx hy hxy => h A k x y hx hy hxy

theorem lexp_alg (w : C) (a l : R) : Eqv (-(w * ofR (a + (l + l)))) (-(w * ofR a) + -((w + w) * ofR l)) :=
  eqv_trans (neg_respects (mul_respects (eqv_refl _) (eqv_trans (ofR_add _ _) (add_respects (eqv_refl _) (ofR_add _ _))))) (lexpb_alg _ _ _)

/-- **The `m`-th term**: `∫_ℝ e^{wu − π(m+1)² e^u} du = π^{−w} (m+1)^{−2w} Γ(w)`. -/
theorem thT_LInt {S : Nat} {w : C} (hw0 : ZStrip 1 w) (hS : R.Le (n1 w) (R.ofQ (qn S))) (m : Nat) {ω : Nat → Nat → Nat} {K : Nat}
    (hU : LocUC (thT w m) ω) (hD : TDecay (thT w m) K) :
    Eqv (LInt (thT w m) hU hD) ((cexp (-(w * ofR R.lpi)) * Gam 1 S w hw0 hS) * npowN (w + w) m) := by
  have g := Gam_scale (J := LmB m) hw0 hS (R.Lm_nonneg m) (R.Lm_le_pow m) hU hD
  have e1 : Eqv (LInt (thT w m) hU hD) (cexp (-(w * ofR (R.Lm m))) * Gam 1 S w hw0 hS) :=
    eqv_trans (eqv_symm (expneg_cancel _ _)) (mul_respects (eqv_refl _) g)
  exact eqv_trans e1 (eqv_trans (mul_respects (eqv_trans (cexp_respects (lexp_alg w _ _)) (cexp_add _ _)) (eqv_refl _)) (swap3_alg _ _ _))

/-! ### The Mellin transform -/

theorem zstrip_of {j : Nat} {w : C} (hσ : R.Le (R.ofQ (sigP j + invSucc (2 * j + 1))) w.re) : ZStrip 1 w :=
  R.le_trans (R.ofQ_le (Q.le_trans (Q.le_of_eqv' (show Q.Eqv (invSucc 1) (invSucc 1 + 0) by pring))
    (Q.le_trans (Q.add_le_add (Q.le_refl _) (Q.add_nonneg (Q.mul_nonneg (Q.invSucc_nonneg j) (Q.invSucc_nonneg 1)) (Q.invSucc_nonneg (2 * j + 1))))
      (Q.le_of_eqv' (show Q.Eqv (invSucc 1 + (invSucc j * invSucc 1 + invSucc (2 * j + 1))) (sigP j + invSucc (2 * j + 1)) by
        unfold sigP; generalize invSucc j = i; generalize invSucc (2 * j + 1) = i2; pring))))) hσ

theorem zhalf_of {j : Nat} {w : C} (hσ : R.Le (R.ofQ (sigP j + invSucc (2 * j + 1))) w.re) : ZHalf j (w + w) :=
  R.le_trans (R.le_of_eqv R.ofQ_add) (R.le_trans (R.ofQ_le (Q.le_trans (Q.le_of_eqv' (show Q.Eqv (1 + invSucc j) (sigP j + sigP j + 0) by
      unfold sigP; generalize invSucc j = i; pring))
    (Q.le_trans (Q.add_le_add (Q.le_refl _) (Q.add_nonneg (Q.invSucc_nonneg (2 * j + 1)) (Q.invSucc_nonneg (2 * j + 1))))
      (Q.le_of_eqv' (show Q.Eqv (sigP j + sigP j + (invSucc (2 * j + 1) + invSucc (2 * j + 1)))
          ((sigP j + invSucc (2 * j + 1)) + (sigP j + invSucc (2 * j + 1))) by
        generalize sigP j = p; generalize invSucc (2 * j + 1) = i2; pring)))))
    (R.le_trans (R.le_of_eqv (R.eqv_symm R.ofQ_add)) (R.add_le_add hσ hσ)))

theorem npow_dbound {j : Nat} {s : C} (hs : ZHalf j s) : DBound (npowN s) 2 j := fun m =>
  R.le_trans (n1_npowN_le s m) (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (R.rpow_anti hs m))

theorem dsum_npow (s : C) : ∀ N, Eqv (dsum (npowN s) N) (zsum s N)
  | 0 => eqv_refl _
  | N + 1 => add_respects (dsum_npow s N) (eqv_refl _)

theorem dLim_zeta {j : Nat} {s : C} (hs : ZHalf j s) : Eqv (dLim (npowN s) (npow_dbound hs)) (zeta j s hs) :=
  dLim_eqv_of (npow_dbound hs) (Cn := 2) (fun k => zμ j k) fun k N hN =>
    R.le_of_eqv_of_le (n1_respects (add_respects (dsum_npow s N) (eqv_refl _))) (R.le_trans (zeta_spec hs k N hN) (R.le_of_eqv (two_k_eqv k)))

/-- **The Mellin transform of `ψ`**: for `Re w ≥ 1/2 + 1/(j+1)`, `∫_ℝ Σ_{m ≥ 1} e^{wu − πm² e^u} du = π^{−w} Γ(w) ζ(2w)`. -/
theorem mellin_psi {j S : Nat} {w : C} (hσ : R.Le (R.ofQ (sigP j + invSucc (2 * j + 1))) w.re) (hS : R.Le (n1 w) (R.ofQ (qn S))) :
    Eqv (LInt (tsumF (thT w) (thT_tpb hσ hS)) (locuc_tsum (fun m => thT_locuc w m) (thT_tpb hσ hS)) (tdecay_tsum (thT_tpb hσ hS)))
      ((cexp (-(w * ofR R.lpi)) * Gam 1 S w (zstrip_of hσ) hS) * zeta j (w + w) (zhalf_of hσ)) := by
  have hP := thT_tpb hσ hS
  have eT := LInt_tsum (fun m => thT_locuc w m) hP
  have hN := npow_dbound (zhalf_of hσ)
  have hC := dLim_congr (lint_dbound (fun m => thT_locuc w m) hP) (DBound_cmul (cexp (-(w * ofR R.lpi)) * Gam 1 S w (zstrip_of hσ) hS) hN)
    fun m => thT_LInt (zstrip_of hσ) hS m _ _
  have hM := dLim_cmul (cexp (-(w * ofR R.lpi)) * Gam 1 S w (zstrip_of hσ) hS) hN (DBound_cmul (cexp (-(w * ofR R.lpi)) * Gam 1 S w (zstrip_of hσ) hS) hN)
  exact eqv_trans eT (eqv_trans hC (eqv_trans hM (mul_respects (eqv_refl _) (dLim_zeta _))))

end C

end TDLean.PureReal
