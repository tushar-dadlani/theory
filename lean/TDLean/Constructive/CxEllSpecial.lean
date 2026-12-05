/-
  TDLean.Constructive.CxEllSpecial -- **two special theta values at `τ = i`** (route C, C3-5 inputs:
  `ε = 1` and `κ = 0`), choice-free.

  With the theta functions of `CxEllTheta` (`q = e^{−π}`) and the derivatives of `CxEllDeriv`:
  * **`Cx.ell_eps`** (`ε = 1`, the self-duality of `τ = i`): **`θ₂(0) = θ₄(0)`**, i.e.
    `Σ_n e^{−π(n+½)²} = Σ_n (−1)ⁿ e^{−πn²}`. Proof: the theta transformation of the residue-class sums mod 2
    (`Cx.Ecl41_transform`, `P = 1`, at `u = log 2`) reads `Σ_{n odd} e^{−πn²/4} = Σ_{n even} e^{−πn²} −
    Σ_{n odd} e^{−πn²}`; the bridges `Cx.Eb_Ecl` turn both sides into two-sided series over `ℤ`, and a
    parity split (`Cx.bzs_parity`) of the left side gives `θ₂(0)`.
  * **`Cx.ell_kappa`** (`κ = 0`): **`π·θ₃''(0) = −θ₃(0)`**, i.e. `θ₃''(0)/θ₃(0) = −1/π` in multiplied form.
    Proof: `θ₃''(0) = −4 Σ_n n² e^{−πn²}` and `θ₃(0) = 1 + 2Σ_{m≥1} e^{−πm²}`, so the claim is
    `Σ_{m≥1} (πm² − ¼) e^{−πm²} = ⅛` (`4ψ′(1) + ψ(1) = −½`), which is `Cx.jo_id_n1` (`CxJgOddB`: the
    derivative at `u = 0` of the real theta transformation `Cx.theta_u`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEllDeriv
import TDLean.Constructive.CxClassLimit2
import TDLean.Constructive.CxJgOddB

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Small facts -/

theorem elsp_ph0 (j : Int) : Eqv (ellPh j (ofR (R.ofQ 0))) (ofR (R.ofQ 1)) :=
  eqv_trans (exp_respects (CE.eqv [ofZ j] (e1 := .mul (.var 0) (.mul .ci (.const 0))) (e2 := .const 0)
    (fun v => by cering) (fun v => by cering))) exp_zero

/-- `gq` respects its argument: `Ny = N'y'` gives `e^{−πNy} = e^{−πN'y'}`. -/
theorem elsp_gq {y y' : R} {N N' : Int} (h : R.Eqv (R.ofQ (ofInt N) * y) (R.ofQ (ofInt N') * y')) :
    Eqv (gq y N) (gq y' N') := by
  refine ofR_respects' (R.exp_respects (R.neg_respects ?_))
  refine R.eqv_trans (RE.eqv [R.pi, R.ofQ (ofInt N), y] (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2))
    (e2 := .mul (.var 0) (.mul (.var 1) (.var 2))) fun v => by qrell) (R.eqv_trans (R.mul_respects (R.eqv_refl _) h) ?_)
  exact RE.eqv [R.pi, R.ofQ (ofInt N'), y'] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
    (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2)) fun v => by qrell

theorem elsp_imod (n : Int) : ((imod 1 n : Nat) : Int) = n % 2 := by
  cases n with
  | ofNat m =>
    show ((m % (1 + 1) : Nat) : Int) = ((m : Nat) : Int) % 2
    omega
  | negSucc m =>
    show (((1 + 1 - (m + 1) % (1 + 1)) % (1 + 1) : Nat) : Int) = Int.negSucc m % 2
    rw [Int.negSucc_eq]
    omega

theorem elsp_imod_even (n : Int) : imod 1 (2 * n) = 0 := by
  have h := elsp_imod (2 * n); omega

theorem elsp_imod_odd (n : Int) : imod 1 (2 * n + 1) = 1 := by
  have h := elsp_imod (2 * n + 1); omega

theorem elsp_icl_off {c n : Nat} {m : Int} (h : imod 1 m = n) (hc : n ≠ c) (X : Cx) :
    Eqv (icl 1 c m * X) (ofR (R.ofQ 0)) := by
  unfold icl; rw [h, if_neg hc]; exact zero_mul_eqv X

theorem elsp_icl_on {c : Nat} {m : Int} (h : imod 1 m = c) (X : Cx) : Eqv (icl 1 c m * X) X := by
  unfold icl; rw [h, if_pos rfl]; exact one_mul_eqv' X

/-- `e(1/2) = −1`. -/
theorem elsp_eQ11 : Eqv (eQ 1 1) (-ofR (R.ofQ 1)) := by
  have h2 : R.Eqv (R.ofQ 2 * R.pi * R.ofQ (mq 1 * invSucc 1)) R.pi :=
    RE.eqv [R.pi] (e1 := .mul (.mul (.const 2) (.var 0)) (.const (mq 1 * invSucc 1))) (e2 := .var 0)
      fun v => by qrell
  refine eqv_trans (ee_trig _) ⟨R.eqv_trans (R.cos_respects h2) R.cos_pi,
    R.eqv_trans (R.sin_respects h2) (R.eqv_trans R.sin_pi ?_)⟩
  exact RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun v => by qrell

/-- `e^{−2 log 2} = 1/4`. -/
theorem elsp_exp_q : R.Eqv (R.exp (-R.lnat 1 + -R.lnat 1)) (R.ofQ (invSucc 3)) := by
  have e1 : R.Eqv (R.exp (-R.lnat 1 + -R.lnat 1) * R.exp (R.lnat 1 + R.lnat 1)) (R.ofQ 1) :=
    R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects (RE.eqv [R.lnat 1]
      (e1 := .add (.add (.neg (.var 0)) (.neg (.var 0))) (.add (.var 0) (.var 0))) (e2 := .const 0)
      fun v => by qrell)) R.exp_zero)
  have e2 : R.Eqv (R.exp (R.lnat 1 + R.lnat 1)) (R.ofQ 4) :=
    R.eqv_trans (R.exp_add _ _) (R.eqv_trans (R.mul_respects (R.exp_lnat 1) (R.exp_lnat 1))
      (RE.eqv [] (e1 := .mul (.const (mq (1 + 1))) (.const (mq (1 + 1)))) (e2 := .const 4) fun v => by qrell))
  have e3 : R.Eqv (R.exp (-R.lnat 1 + -R.lnat 1) * R.ofQ 4) (R.ofQ 1) :=
    R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_symm e2)) e1
  generalize R.exp (-R.lnat 1 + -R.lnat 1) = X at e3 ⊢
  refine R.eqv_trans (RE.eqv [X] (e1 := .var 0) (e2 := .mul (.mul (.var 0) (.const 4)) (.const (invSucc 3)))
    fun v => by qrell) (R.eqv_trans (R.mul_respects e3 (R.eqv_refl _)) ?_)
  exact RE.eqv [] (e1 := .mul (.const 1) (.const (invSucc 3))) (e2 := .const (invSucc 3)) fun v => by qrell

/-- `e^{log 2 − log 2} = 1`. -/
theorem elsp_exp_one : R.Eqv (R.exp (R.lnat 1 + -R.lnat 1)) (R.ofQ 1) :=
  R.eqv_trans (R.exp_respects (RE.eqv [R.lnat 1] (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0)
    fun v => by qrell)) R.exp_zero

theorem elsp_hy4 : R.Le (R.ofQ (invSucc 3)) (R.exp (-R.lnat 1 + -R.lnat 1)) :=
  R.le_of_eqv (R.eqv_symm elsp_exp_q)

theorem elsp_hy1 : R.Le (R.ofQ (invSucc 0)) (R.exp (R.lnat 1 + -R.lnat 1)) :=
  R.le_of_eqv (R.eqv_trans (R.ofQ_eqv (by unfold Q.Eqv invSucc; decide)) (R.eqv_symm elsp_exp_one))

theorem elsp_zd0 : BZD (fun _ => ofR (R.ofQ 0)) 0 0 := fun _ =>
  R.le_trans (R.le_of_eqv (norm_zero_eqv (eqv_refl _))) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _))
    (R.rpow_nonneg _ _))

/-! ## `θ₂(0)` as the odd class sum at `y = 1/4` -/

theorem elsp_th2t (n : Int) :
    Eqv (icl 1 1 (2 * n + 1) * gq (R.exp (-R.lnat 1 + -R.lnat 1)) ((2 * n + 1) * (2 * n + 1)))
      (ell2t 1 (ofR (R.ofQ 0)) n) := by
  refine eqv_trans (elsp_icl_on (elsp_imod_odd n) _) (eqv_trans ?_ (eqv_symm (mul_respects (eqv_refl _)
    (elsp_ph0 (2 * n + 1)))))
  refine eqv_trans (elsp_gq (N' := 1 * ((2 * n + 1) * (2 * n + 1))) (y' := R.ofQ (invSucc 3)) ?_)
    (eqv_symm (CE.eqv [gq (R.ofQ (invSucc 3)) (1 * ((2 * n + 1) * (2 * n + 1)))]
      (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) (fun v => by cering) (fun v => by cering)))
  rw [Int.one_mul]; exact R.mul_respects (R.eqv_refl _) elsp_exp_q

theorem elsp_th2e (n : Int) :
    Eqv (icl 1 1 (2 * n) * gq (R.exp (-R.lnat 1 + -R.lnat 1)) ((2 * n) * (2 * n))) (ofR (R.ofQ 0)) :=
  elsp_icl_off (elsp_imod_even n) (by decide) _

theorem elsp_th2 :
    Eqv (ellTh2 (ofR (R.ofQ 0))) (Eb elsp_hy4 1 1) := by
  have h := zd_icl 1 1 (zd_gE elsp_hy4)
  have hO : BZD (fun n => icl 1 1 (2 * n + 1) * gq (R.exp (-R.lnat 1 + -R.lnat 1)) ((2 * n + 1) * (2 * n + 1)))
      (ellC (cxM (ofR (R.ofQ 0))) * latKP 7) 0 :=
    zd_of_eqv (zd_ell2 ell_w1 (norm_le_cxM (ofR (R.ofQ 0)))) elsp_th2t
  have hE : BZD (fun n => icl 1 1 (2 * n) * gq (R.exp (-R.lnat 1 + -R.lnat 1)) ((2 * n) * (2 * n))) 0 0 :=
    zd_of_eqv elsp_zd0 elsp_th2e
  have sp : Eqv (Eb elsp_hy4 1 1) (bzs _ hE + bzs _ hO) := bzs_parity h hE hO
  have z : Eqv (bzs _ hE) (ofR (R.ofQ 0)) := bzs_zero hE fun m =>
    eqv_trans (add_respects (elsp_th2e _) (elsp_th2e _)) (zero_add' _)
  have c : Eqv (bzs _ hO) (ellTh2 (ofR (R.ofQ 0))) := bzs_congr _ _ elsp_th2t
  exact eqv_symm (eqv_trans sp (eqv_trans (add_respects z (eqv_refl _)) (eqv_trans (zero_add' _) c)))

/-! ## `θ₄(0)` as the difference of the class sums at `y = 1` -/

theorem elsp_par0 (n : Int) (h : n % 2 = 0) : imod 1 n = 0 ∧ bsgn n = 1 :=
  ⟨by have := elsp_imod n; omega, by show 1 - 2 * (n % 2) = 1; omega⟩

theorem elsp_par1 (n : Int) (h : n % 2 = 1) : imod 1 n = 1 ∧ bsgn n = -1 :=
  ⟨by have := elsp_imod n; omega, by show 1 - 2 * (n % 2) = -1; omega⟩

theorem elsp_th4t (n : Int) :
    Eqv (icl 1 0 n * gq (R.exp (R.lnat 1 + -R.lnat 1)) (n * n) + -(icl 1 1 n * gq (R.exp (R.lnat 1 + -R.lnat 1)) (n * n)))
      (ell4t (ofR (R.ofQ 0)) n) := by
  have hg : Eqv (gq (R.exp (R.lnat 1 + -R.lnat 1)) (n * n))
      (gq (R.ofQ (invSucc 3)) (1 * ((2 * n) * (2 * n))) * ellPh (2 * n) (ofR (R.ofQ 0))) := by
    refine eqv_trans (elsp_gq (N' := 1 * ((2 * n) * (2 * n))) (y' := R.ofQ (invSucc 3)) ?_)
      (eqv_symm (eqv_trans (mul_respects (eqv_refl _) (elsp_ph0 _)) (CE.eqv [gq (R.ofQ (invSucc 3)) (1 * ((2 * n) * (2 * n)))]
          (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) (fun v => by cering) (fun v => by cering))))
    refine R.eqv_trans (R.mul_respects (R.eqv_refl _) elsp_exp_one) ?_
    exact RE.eqv [] (e1 := .mul (.const (ofInt (n * n))) (.const 1))
      (e2 := .mul (.const (ofInt (1 * ((2 * n) * (2 * n))))) (.const (invSucc 3))) fun v => by qrell
  show Eqv _ (ofZ (bsgn n) * (gq (R.ofQ (invSucc 3)) (1 * ((2 * n) * (2 * n))) * ellPh (2 * n) (ofR (R.ofQ 0))))
  generalize gq (R.exp (R.lnat 1 + -R.lnat 1)) (n * n) = X at hg ⊢
  generalize gq (R.ofQ (invSucc 3)) (1 * ((2 * n) * (2 * n))) * ellPh (2 * n) (ofR (R.ofQ 0)) = Y at hg ⊢
  rcases Int.emod_two_eq_zero_or_one n with h2 | h2
  · rw [(elsp_par0 n h2).2]
    have e := (elsp_par0 n h2).1
    refine eqv_trans (add_respects (elsp_icl_on e X) (neg_respects (elsp_icl_off e (by decide) X)))
      (eqv_trans (eqv_trans (add_respects (eqv_refl _) neg_zero_eqv) (eqv_symm (add_zero' _))) (eqv_trans hg ?_))
    exact eqv_symm (eqv_trans (mul_respects (eqv_symm one_ofZ) (eqv_refl _)) (one_mul_eqv' _))
  · rw [(elsp_par1 n h2).2]
    have e1 := (elsp_par1 n h2).1
    refine eqv_trans (add_respects (elsp_icl_off e1 (by decide) X) (neg_respects (elsp_icl_on e1 X)))
      (eqv_trans (zero_add' _) (eqv_trans (neg_respects hg) ?_))
    exact CE.eqv [Y] (e1 := .neg (.var 0)) (e2 := .mul (.const (ofInt (-1))) (.var 0))
      (fun v => by cering) (fun v => by cering)

theorem elsp_th4 :
    Eqv (ellTh4 (ofR (R.ofQ 0))) (Eb elsp_hy1 1 0 + -Eb elsp_hy1 1 1) := by
  have h0 := zd_icl 1 0 (zd_gE elsp_hy1)
  have h1 := zd_icl 1 1 (zd_gE elsp_hy1)
  have hs := zd_add h0 (zd_neg h1)
  have a : Eqv (bzs _ hs) (Eb elsp_hy1 1 0 + bzs _ (zd_neg h1)) := bzs_add h0 (zd_neg h1) hs
  have ng : Eqv (bzs _ (zd_neg h1)) (-Eb elsp_hy1 1 1) := bzs_neg h1 (zd_neg h1)
  have c : Eqv (bzs _ hs) (ellTh4 (ofR (R.ofQ 0))) := bzs_congr _ _ elsp_th4t
  exact eqv_symm (eqv_trans (add_respects (eqv_refl _) (eqv_symm ng)) (eqv_trans (eqv_symm a) c))

/-! ## `ε = 1` -/

/-- **`θ₂(0) = θ₄(0)`** at `q = e^{−π}` (`ε = θ₄(0)²/θ₂(0)² = 1`). -/
theorem ell_eps : Eqv (ellTh2 (ofR (R.ofQ 0))) (ellTh4 (ofR (R.ofQ 0))) := by
  have T := Ecl41_transform 1 1 (by decide) (R.lnat 1)
  have b2 := Eb_Ecl 1 1 (by decide) (-R.lnat 1 + -R.lnat 1) elsp_hy4
  have b0 := Eb_Ecl 1 0 (by decide) (R.lnat 1 + -R.lnat 1) elsp_hy1
  have b1 := Eb_Ecl 1 1 (by decide) (R.lnat 1 + -R.lnat 1) elsp_hy1
  have hf : R.Eqv (R.exp (R.ofQ (invSucc 1) * (R.lnat 1 + -R.lnat 1))) (R.ofQ 1) :=
    R.eqv_trans (R.exp_respects (RE.eqv [R.lnat 1] (e1 := .mul (.const (invSucc 1)) (.add (.var 0) (.neg (.var 0))))
      (e2 := .const 0) fun v => by qrell)) R.exp_zero
  have T' : Eqv (Ecl41 1 1 (-R.lnat 1 + -R.lnat 1))
      (ofR (R.exp (R.ofQ (invSucc 1) * (R.lnat 1 + -R.lnat 1))) *
        ((ofR (R.ofQ 0) + eQ 1 0 * Ecl41 1 0 (R.lnat 1 + -R.lnat 1)) + eQ 1 1 * Ecl41 1 1 (R.lnat 1 + -R.lnat 1))) := T
  refine eqv_trans elsp_th2 (eqv_trans b2 (eqv_trans T' (eqv_trans (mul_respects (ofR_respects' hf)
    (add_respects (add_respects (eqv_refl _) (mul_respects (eQ_zero41 1) (eqv_symm b0)))
      (mul_respects elsp_eQ11 (eqv_symm b1)))) ?_)))
  refine eqv_trans ?_ (eqv_symm elsp_th4)
  generalize Eb elsp_hy1 1 0 = A; generalize Eb elsp_hy1 1 1 = B
  exact CE.eqv [A, B] (e1 := .mul (.const 1) (.add (.add (.const 0) (.mul (.const 1) (.var 0)))
      (.mul (.neg (.const 1)) (.var 1)))) (e2 := .add (.var 0) (.neg (.var 1)))
    (fun v => by cering) (fun v => by cering)

/-! ## `κ = 0` -/

theorem elsp_negR (B : R) : Eqv (ofR (-B)) (-ofR B) :=
  ⟨R.eqv_refl _, RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun v => by qrell⟩

/-- The second termwise derivative of a `θ₃` term at `0`: `(ij)² e^{−πj²/4}`. -/
theorem elsp_K2 (j : Int) :
    Eqv (ellK 2 1 j (ofR (R.ofQ 0))) (-(ofZ (j * j) * gq (R.ofQ (invSucc 3)) (1 * (j * j)))) := by
  show Eqv ((ofZ j * cI) * ((ofZ j * cI) * (gq (R.ofQ (invSucc 3)) (1 * (j * j)) * ellPh j (ofR (R.ofQ 0))))) _
  refine eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (elsp_ph0 j))))
    (eqv_trans ?_ (neg_respects (mul_respects (eqv_symm (ofZ_mul j j)) (eqv_refl _))))
  exact CE.eqv [ofZ j, gq (R.ofQ (invSucc 3)) (1 * (j * j))]
    (e1 := .mul (.mul (.var 0) .ci) (.mul (.mul (.var 0) .ci) (.mul (.var 1) (.const 1))))
    (e2 := .neg (.mul (.mul (.var 0) (.var 0)) (.var 1))) (fun v => by cering) (fun v => by cering)

theorem elsp_Dt (n : Int) : Eqv (ellT ellF3 2 (ofR (R.ofQ 0)) n)
    (-(ofZ ((2 * n) * (2 * n)) * gq (R.ofQ (invSucc 3)) (1 * ((2 * n) * (2 * n))))) :=
  eqv_trans (eqv_trans (mul_respects (eqv_symm one_ofZ) (eqv_refl _)) (one_mul_eqv' _)) (elsp_K2 (2 * n))

theorem elsp_negsq (m : Nat) :
    (2 * Int.negSucc m) * (2 * Int.negSucc m) = (2 * ((m + 1 : Nat) : Int)) * (2 * ((m + 1 : Nat) : Int)) := by
  rw [Int.negSucc_eq]; push_cast; ring

theorem elsp_Th3t (n : Int) : Eqv (ell3t 1 (ofR (R.ofQ 0)) n) (gq (R.ofQ (invSucc 3)) (1 * ((2 * n) * (2 * n)))) :=
  eqv_trans (mul_respects (eqv_refl _) (elsp_ph0 _)) (CE.eqv [gq (R.ofQ (invSucc 3)) (1 * ((2 * n) * (2 * n)))]
    (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) (fun v => by cering) (fun v => by cering))

/-- `e^{−π(2(m+1))²/4} = e^{−λ_m}`. -/
theorem elsp_gl (m : Nat) : Eqv (gq (R.ofQ (invSucc 3)) (1 * ((2 * ((m + 1 : Nat) : Int)) * (2 * ((m + 1 : Nat) : Int)))))
    (ofR (R.exp (-lamN m))) := by
  refine ofR_respects' (R.exp_respects (R.neg_respects (R.eqv_trans ?_ (R.eqv_symm (R.exp_Lm m)))))
  exact RE.eqv [R.pi] (e1 := .mul (.mul (.var 0) (.const (ofInt (1 * ((2 * ((m + 1 : Nat) : Int)) *
      (2 * ((m + 1 : Nat) : Int))))))) (.const (invSucc 3)))
    (e2 := .mul (.var 0) (.mul (.const (mq (m + 1))) (.const (mq (m + 1))))) fun v => by qrell

theorem elsp_J2q (m : Nat) :
    Q.Eqv (ofInt ((2 * ((m + 1 : Nat) : Int)) * (2 * ((m + 1 : Nat) : Int)))) (mq (4 * ((m + 1) * (m + 1)))) := by
  unfold Q.Eqv mq ofInt
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  ring

theorem elsp_J2 (m : Nat) : Eqv (ofZ ((2 * ((m + 1 : Nat) : Int)) * (2 * ((m + 1 : Nat) : Int))))
    (ofR (R.ofQ (mq (4 * ((m + 1) * (m + 1)))))) :=
  ofR_respects' (R.ofQ_eqv (elsp_J2q m))

/-- `π·D_m = −4(m+1)²·π e^{−λ_m}` for the derivative terms `D_m` (index `m + 1`). -/
theorem elsp_piD (m : Nat) : Eqv (ofR R.pi * ellT ellF3 2 (ofR (R.ofQ 0)) ((m + 1 : Nat) : Int))
    (-ofR (R.ofQ (mq (4 * ((m + 1) * (m + 1)))) * (R.pi * R.exp (-lamN m)))) := by
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans (elsp_Dt _) (neg_respects (mul_respects (elsp_J2 m)
    (elsp_gl m))))) ?_
  refine eqv_trans ?_ (neg_respects (eqv_symm (eqv_trans (ofR_mul' _ _) (mul_respects (eqv_refl _) (ofR_mul' _ _)))))
  exact CE.eqv [ofR R.pi, ofR (R.ofQ (mq (4 * ((m + 1) * (m + 1))))), ofR (R.exp (-lamN m))]
    (e1 := .mul (.var 0) (.neg (.mul (.var 1) (.var 2)))) (e2 := .neg (.mul (.var 1) (.mul (.var 0) (.var 2))))
    (fun v => by cering) (fun v => by cering)

/-- The same from the theta-identity terms: `−4·(λ_m − ¼)e^{−λ_m} − e^{−λ_m}`. -/
theorem elsp_Tm (m : Nat) : Eqv (ofR (R.ofQ (ofInt (-4))) * jTm jcN1 m + -ofR (R.exp (-lamN m)))
    (-ofR (R.ofQ (mq (4 * ((m + 1) * (m + 1)))) * (R.pi * R.exp (-lamN m)))) := by
  have hP : R.Eqv (joPs jcN1 (lamN m) 5) (R.pi * (R.ofQ (mq (m + 1)) * R.ofQ (mq (m + 1))) + -R.ofQ (invSucc 3)) :=
    R.eqv_trans (jo_Ps_n1 _) (R.add_respects (R.exp_Lm m) (R.eqv_refl _))
  show Eqv (ofR (R.ofQ (ofInt (-4))) * ofR (joPs jcN1 (lamN m) 5 * R.exp (-lamN m)) + -ofR (R.exp (-lamN m))) _
  refine eqv_trans (add_respects (eqv_trans (eqv_symm (ofR_mul' _ _)) (ofR_respects' (R.mul_respects (R.eqv_refl _)
    (R.mul_respects hP (R.eqv_refl _))))) (eqv_symm (elsp_negR _))) ?_
  refine eqv_trans (eqv_symm (ofR_add' _ _)) (eqv_trans (ofR_respects' ?_) (elsp_negR _))
  exact RE.eqv [R.pi, R.exp (-lamN m)]
    (e1 := .add (.mul (.const (ofInt (-4))) (.mul (.add (.mul (.var 0) (.mul (.const (mq (m + 1))) (.const (mq (m + 1)))))
      (.neg (.const (invSucc 3)))) (.var 1))) (.neg (.var 1)))
    (e2 := .neg (.mul (.const (mq (4 * ((m + 1) * (m + 1))))) (.mul (.var 0) (.var 1)))) fun v => by qrell

theorem elsp_kap_alg (S T U : Cx) (hT : Eqv T (ofR (R.ofQ (invSucc 7))))
    (hU : Eqv U (ofR (R.ofQ (ofInt (-4))) * T + -S)) :
    Eqv (ofR (R.ofQ 2) * U) (-(ofR (R.ofQ 1) + ofR (R.ofQ 2) * S)) := by
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans hU (add_respects (mul_respects (eqv_refl _) hT)
    (eqv_refl _)))) ?_
  exact CE.eqv [S] (e1 := .mul (.const 2) (.add (.mul (.const (ofInt (-4))) (.const (invSucc 7))) (.neg (.var 0))))
    (e2 := .neg (.add (.const 1) (.mul (.const 2) (.var 0)))) (fun v => by cering) (fun v => by cering)

/-- **`κ = 0`**: `π·θ₃''(0) = −θ₃(0)`, i.e. `θ₃''(0)/θ₃(0) = −1/π`. -/
theorem ell_kappa : Eqv (ofR R.pi * ellTh3dd (ofR (R.ofQ 0))) (-ellTh3 (ofR (R.ofQ 0))) := by
  -- θ₃ as `1 + 2 Σ e^{−λ_m}`
  have h3 := zd_ell3 ell_w1 (norm_le_cxM (ofR (R.ofQ 0)))
  have h3s := dbound_succ (fun m : Nat => h3 (m : Int))
  have e3 := bzs_even0 h3 (fun m => eqv_trans (elsp_Th3t _) (eqv_trans (by rw [elsp_negsq]; exact eqv_refl _)
    (eqv_symm (elsp_Th3t _)))) h3s
  have he : DBound (fun m => ofR (R.exp (-lamN m))) _ _ :=
    dbound_of_eqv h3s fun m => eqv_symm (eqv_trans (elsp_Th3t _) (elsp_gl m))
  have c3 : Eqv (dLim _ h3s) (dLim _ he) := dLim_congr _ _ fun m => eqv_trans (elsp_Th3t _) (elsp_gl m)
  have z3 : Eqv (ell3t 1 (ofR (R.ofQ 0)) ((0 : Nat) : Int)) (ofR (R.ofQ 1)) :=
    eqv_trans (elsp_Th3t _) (eqv_trans (elsp_gq (N' := 0) (y' := R.ofQ 0) (RE.eqv []
      (e1 := .mul (.const (ofInt (1 * ((2 * ((0 : Nat) : Int)) * (2 * ((0 : Nat) : Int)))))) (.const (invSucc 3)))
      (e2 := .mul (.const (ofInt 0)) (.const 0)) fun v => by qrell)) (ofR_respects' (R.eqv_trans
        (R.exp_respects (RE.eqv [R.pi] (e1 := .neg (.mul (.mul (.var 0) (.const (ofInt 0))) (.const 0)))
          (e2 := .const 0) fun v => by qrell)) R.exp_zero)))
  -- θ₃'' as `2 Σ D_m`
  have hd := zd_ellT ellF3 2 (imB_cxM (ofR (R.ofQ 0)))
  have hds := dbound_succ (fun m : Nat => hd (m : Int))
  have ed := bzs_even0 hd (fun m => eqv_trans (elsp_Dt _) (eqv_trans (by rw [elsp_negsq]; exact eqv_refl _)
    (eqv_symm (elsp_Dt _)))) hds
  have zd : Eqv (ellT ellF3 2 (ofR (R.ofQ 0)) ((0 : Nat) : Int)) (ofR (R.ofQ 0)) :=
    eqv_trans (elsp_Dt _) (eqv_trans (neg_respects (mul_respects (eqv_symm ofZ_zero) (eqv_refl _)))
      (eqv_trans (neg_respects (zero_mul_eqv _)) neg_zero_eqv))
  -- π Σ D_m through the theta identity
  have hpd := DBound_cmul (ofR R.pi) hds
  have hT := jo_dbT_n1
  have hT4 := DBound_cmul (ofR (R.ofQ (ofInt (-4)))) hT
  have hen := DBound_neg he
  have hTe := DBound_add hT4 hen
  have cpd : Eqv (dLim _ hpd) (dLim _ hTe) :=
    dLim_congr _ _ fun m => eqv_trans (elsp_piD m) (eqv_symm (elsp_Tm m))
  have aTe : Eqv (dLim _ hTe) (ofR (R.ofQ (ofInt (-4))) * dLim _ hT + -dLim _ he) :=
    eqv_trans (dLim_add hT4 hen hTe) (add_respects (dLim_cmul _ hT hT4) (dLim_neg he hen))
  have U : Eqv (dLim _ hpd) (ofR (R.ofQ (ofInt (-4))) * dLim _ hT + -dLim _ he) := eqv_trans cpd aTe
  have K := elsp_kap_alg _ _ _ (jo_id_n1 hT) U
  -- assemble
  have m1 : Eqv (ofR R.pi * ellTh3dd (ofR (R.ofQ 0))) (ofR (R.ofQ 2) * dLim _ hpd) := by
    refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans ed (add_respects zd (eqv_refl _)))) ?_
    refine eqv_trans ?_ (mul_respects (eqv_refl _) (eqv_symm (dLim_cmul _ hds hpd)))
    generalize dLim _ hds = X
    exact CE.eqv [ofR R.pi, X] (e1 := .mul (.var 0) (.add (.const 0) (.mul (.const 2) (.var 1))))
      (e2 := .mul (.const 2) (.mul (.var 0) (.var 1))) (fun v => by cering) (fun v => by cering)
  refine eqv_trans m1 (eqv_trans K (neg_respects (eqv_symm ?_)))
  exact eqv_trans e3 (add_respects z3 (mul_respects (eqv_refl _) c3))

end Cx

end TDLean.Constructive
