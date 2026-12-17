/-
  TDLean.Constructive.CxHardyH -- **G4 (Hardy): the kernel `H(u) = ½e^{−u/4} − e^{u/4}ψ(eᵘ)` on a strip box**.

  `H = cosh(u/4) − ½E(u)` is holomorphic on the box (`Cx.HT_hasDeriv`) with explicit bounds, and even on the
  inner box (`Cx.HT_even`, from the complex θ transformation).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxThetaI
import TDLean.Constructive.CxFubini
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

section HBox
variable (A : Nat) {C0 : Nat} {y0 : Q} (hy0 : Q.Le 0 y0)
  (hcos : ∀ y : R, R.Le (R.ofQ (-y0)) y → R.Le y (R.ofQ y0) → R.Le (R.ofQ (invSucc C0)) (R.cos y))
  (hy : Q.Le y0 2)

/-- **`H(u) = ½e^{−u/4} − e^{u/4}ψ(eᵘ)`** (box-clamped `ψ`). -/
abbrev HT (u : Cx) : Cx := ofR (R.ofQ (invSucc 1)) * eq4 (-u) + -(eq4 u * psiT A hy0 hcos u)

/-- Its derivative. -/
abbrev HT' (u : Cx) : Cx := ofR (R.ofQ (invSucc 1)) * ((eq4 (-u) * (ofR (R.ofQ (invSucc 3)) * ofR (R.ofQ 1))) * -ofR (R.ofQ 1)) +
  -((eq4 u * (ofR (R.ofQ (invSucc 3)) * ofR (R.ofQ 1))) * psiT A hy0 hcos u + eq4 u * psiT' A hy0 hcos u)

theorem eq4_resp {u v : Cx} (h : Eqv u v) : Eqv (eq4 u) (eq4 v) := exp_respects (mul_respects (eqv_refl _) h)

theorem HT_resp {u v : Cx} (h : Eqv u v) : Eqv (HT A hy0 hcos u) (HT A hy0 hcos v) :=
  add_respects (mul_respects (eqv_refl _) (eq4_resp (neg_respects h)))
    (neg_respects (mul_respects (eq4_resp h) (psiT_resp A hy0 hcos h)))

theorem HT'_resp {u v : Cx} (h : Eqv u v) : Eqv (HT' A hy0 hcos u) (HT' A hy0 hcos v) :=
  add_respects (mul_respects (eqv_refl _) (mul_respects (mul_respects (eq4_resp (neg_respects h)) (eqv_refl _)) (eqv_refl _)))
    (neg_respects (add_respects (mul_respects (mul_respects (eq4_resp h) (eqv_refl _)) (psiT_resp A hy0 hcos h))
      (mul_respects (eq4_resp h) (psiT'_resp A hy0 hcos h))))

include hy in
theorem eq4d_bd {u : Cx} (hu : sBox A y0 u) :
    R.Le (norm (eq4 u * (ofR (R.ofQ (invSucc 3)) * ofR (R.ofQ 1)))) (R.ofQ (mq (2 * eB (A + 2) * (1 * 1)))) :=
  bd_mul (eq4_bd A hy hu) (bd_mul norm_c4 te_one)

abbrev bHT' (A C0 : Nat) : Nat :=
  1 * (2 * eB (A + 2) * (1 * 1) * 1) + (2 * eB (A + 2) * (1 * 1) * bPs A C0 + 2 * eB (A + 2) * bPs' A C0)

theorem half_bd : R.Le (norm (ofR (R.ofQ (invSucc 1)))) (R.ofQ (mq 1)) :=
  R.le_trans (R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg 1))))) (R.ofQ_le (by
    unfold Q.Le mq ofInt invSucc; decide))

include hy0 hcos hy in
theorem HT'_bd {u : Cx} (hu : sBox A y0 u) : R.Le (norm (HT' A hy0 hcos u)) (R.ofQ (mq (bHT' A C0))) :=
  bd_add (bd_mul half_bd (bd_mul (eq4d_bd A hy (sBox_neg A hu)) (bd_neg te_one)))
    (bd_neg (bd_add (bd_mul (eq4d_bd A hy hu) (psiT_bd A hy0 hcos u)) (bd_mul (eq4_bd A hy hu) (psiT'_bd A hy0 hcos u))))

include hy0 hcos hy in
/-- **`H` is holomorphic on the box.** -/
theorem HT_hasDeriv : ∃ ω, HasDerivOnD (sBox A y0) (fun u _ => HT A hy0 hcos u) (fun u _ => HT' A hy0 hcos u) ω := by
  obtain ⟨ω, he⟩ := eq4_hasDeriv A hy
  have hn := compD (fun e h => sBox_resp e h) he (fun e => eq4_resp e)
    (K := fun z _ => -z) (GK := fun _ _ => -ofR (R.ofQ 1)) (negD (id_hasDerivOnD (sBox A y0)))
    (fun z hz => sBox_neg A hz) (B := 2 * eB (A + 2) * (1 * 1) + 1)
    (fun z hz => R.le_trans (eq4d_bd A hy (sBox_neg A hz)) (R.ofQ_le (mq_le_of (Nat.le_succ _))))
    (fun z hz => R.le_trans (bd_neg te_one) (R.ofQ_le (mq_le_of (by omega))))
  exact ⟨_, addD (cmulD hn _ half_bd) (negD (mulD he (psiT_hasDeriv A hy0 hcos) (fun z hz => eq4_bd A hy hz)
    (fun z hz => eq4d_bd A hy hz) (fun z _ => psiT_bd A hy0 hcos z) (fun z _ => psiT'_bd A hy0 hcos z)))⟩

end HBox

/-! ### Decay to the right -/

theorem exp_q4_re (u : Cx) : R.Eqv (ofR (R.ofQ (invSucc 3)) * u).re (R.ofQ (invSucc 3) * u.re) :=
  RE.eqv [u.re, u.im] (e1 := .add (.mul (.const (invSucc 3)) (.var 0)) (.neg (.mul (.const 0) (.var 1))))
    (e2 := .mul (.const (invSucc 3)) (.var 0)) fun v => by qr2

theorem eq4_norm_le (u : Cx) : R.Le (norm (eq4 u)) (R.ofQ (mq 2) * R.exp (R.ofQ (invSucc 3) * u.re)) :=
  R.le_trans (norm_exp_le2 _) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_of_eqv (R.exp_respects (exp_q4_re u))))

/-- `e^{x/4} = e^{x/2} e^{−x/4}`. -/
theorem exp_q4_split (x : R) : R.Eqv (R.exp (R.ofQ (invSucc 3) * x))
    (R.exp (R.ofQ (invSucc 1) * x) * R.exp (-(R.ofQ (invSucc 3) * x))) :=
  R.eqv_trans (R.exp_respects (RE.eqv [x] (e1 := .mul (.const (invSucc 3)) (.var 0))
    (e2 := .add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.const (invSucc 3)) (.var 0)))) fun v => by simp only [RE.ev]; qeq))
    (R.exp_add _ _)

/-- `e^{x/2} ≤ eˣ` for `x ≥ 0`. -/
theorem exp_half_le {x : R} (hx : R.Le (R.ofQ 0) x) : R.Le (R.exp (R.ofQ (invSucc 1) * x)) (R.exp x) :=
  R.exp_mono (R.le_trans (R.le_of_eqv (RE.eqv [x] (e1 := .mul (.const (invSucc 1)) (.var 0))
    (e2 := .add (.var 0) (.neg (.mul (.const (invSucc 1)) (.var 0)))) fun v => by simp only [RE.ev]; qeq))
    (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.mul_nonneg (R.ofQ_le (invSucc_nonneg 1)) hx)))
      (R.le_of_eqv (RE.eqv [x] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by qr2))))

section HDecay
variable (A : Nat) {C0 : Nat} {y0 : Q} (hy0 : Q.Le 0 y0)
  (hcos : ∀ y : R, R.Le (R.ofQ (-y0)) y → R.Le y (R.ofQ y0) → R.Le (R.ofQ (invSucc C0)) (R.cos y))

include hcos in
theorem re_exp_ge {u : Cx} (hu : sBox A y0 u) :
    R.Le (R.ofQ (invSucc C0) * R.exp u.re) (exp u).re := by
  show R.Le _ (R.exp u.re * R.cos u.im)
  exact R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (invSucc C0), R.exp u.re] (e1 := .mul (.var 0) (.var 1))
    (e2 := .mul (.var 1) (.var 0)) fun v => by qr2)) (R.mul_le_mul_left' (R.exp_nonneg _) (hcos _ hu.2.1 hu.2.2))

/-- The bound of `ψ(eᵘ)` on `Re u ≥ 0`, independent of the box size. -/
abbrev bPs0 (C0 : Nat) : Nat := (C0 + 1) * (0 + 2) + 2

include hy0 hcos in
/-- **`|ψ(eᵘ)| ≤ 2(C₀+1) + 2`** for `Re u ≥ 0`: there `Re eᵘ ≥ cos(Im u) ≥ 1/(C₀+1)`. -/
theorem psiT_bd0 {u : Cx} (hu : sBox A y0 u) (hx : R.Le (R.ofQ 0) u.re) :
    R.Le (norm (psiT A hy0 hcos u)) (R.ofQ (mq (bPs0 C0))) := by
  have h1 : R.Le (R.ofQ 1) (R.exp u.re) := R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1)
    (e2 := .add (.const 1) (.const 0)) fun v => by qr2)) (R.add_le_add (R.le_refl _) hx)) (R.one_add_le_exp hx)
  have hk : R.Le (R.ofQ (invSucc C0)) (exp u).re := R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc C0))
    (e2 := .mul (.const (invSucc C0)) (.const 1)) fun v => by simp only [RE.ev]; qeq)) (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg _)) h1))
    (re_exp_ge A hcos hu)
  have h0 := tmC_dbound (D := fun z => R.Le (R.ofQ (invSucc C0)) (exp z).re) (Kk := C0) (fun _ h => h) hk
  exact R.le_of_eqv_of_le (norm_respects (eqv_trans (psiT_eq A hy0 hcos hu) (dLim_congr _ h0 (fun _ => eqv_refl _)))) (dLim_bd h0)

include hy0 hcos in
/-- **`e^{x/2}|ψ(eᵘ)| ≤ (C₀+1)(B₀ + 4)`** for `x = Re u ≥ 0`. -/
theorem psi_decay {u : Cx} (hu : sBox A y0 u) (hx : R.Le (R.ofQ 0) u.re) :
    R.Le (R.exp (R.ofQ (invSucc 1) * u.re) * norm (psiT A hy0 hcos u)) (R.ofQ (mq ((C0 + 1) * (bPs0 C0 + 4)))) := by
  have eL := R.exp_lnat C0
  refine R.le_cases (u.re + -R.lnat C0) (fun h1 => ?_) (fun h2 => ?_)
  · have hxL : R.Le u.re (R.lnat C0) := R.le_trans (R.le_of_eqv (RE.eqv [u.re, R.lnat C0] (e1 := .var 0)
      (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) fun v => by qring)) (R.le_trans (R.add_le_add h1 (R.le_refl _))
        (R.le_of_eqv (RE.eqv [R.lnat C0] (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) fun v => by qr2)))
    have he : R.Le (R.exp (R.ofQ (invSucc 1) * u.re)) (R.ofQ (mq (C0 + 1))) :=
      R.le_trans (exp_half_le hx) (R.le_trans (R.exp_mono hxL) (R.le_of_eqv eL))
    refine R.le_trans (rmul_le2 he (psiT_bd0 A hy0 hcos hu hx) (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))
      (R.le_trans (R.le_of_eqv (fq_mul _ _)) (R.ofQ_le ?_))
    generalize bPs0 C0 = B
    unfold Q.Le mq ofInt; simp only [mul_num, mul_den]; push_cast
    have h := Int.mul_le_mul_of_nonneg_left (show (B : Int) ≤ (B : Int) + 4 by omega) (show (0 : Int) ≤ (C0 : Int) + 1 by omega)
    simp only [Int.mul_one, Int.one_mul]; exact h
  · have hLx : R.Le (R.lnat C0) u.re := R.le_trans (R.le_of_eqv (RE.eqv [R.lnat C0] (e1 := .var 0)
      (e2 := .add (.const 0) (.var 0)) fun v => by qr2)) (R.le_trans (R.add_le_add h2 (R.le_refl _))
        (R.le_of_eqv (RE.eqv [u.re, R.lnat C0] (e1 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) (e2 := .var 0)
          fun v => by qring)))
    have hex : R.Le (R.ofQ (mq (C0 + 1))) (R.exp u.re) := R.le_trans (R.le_of_eqv (R.eqv_symm eL)) (R.exp_mono hLx)
    -- `c = κ eˣ ≥ 1`
    have hc1 : R.Le (R.ofQ 1) (R.ofQ (invSucc C0) * R.exp u.re) :=
      R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1) (e2 := .mul (.const (invSucc C0)) (.const (mq (C0 + 1))))
        fun v => by simp only [RE.ev]; qeq)) (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg _)) hex)
    have hw := re_exp_ge A hcos hu
    have hp : R.Le (norm (psiT A hy0 hcos u)) ((R.ofQ (mq 2) * R.exp (-(R.ofQ (invSucc C0) * R.exp u.re))) *
        R.ofQ (mq (0 + 2))) :=
      R.le_of_eqv_of_le (norm_respects (psiT_eq A hy0 hcos hu))
        (dLim_norm_real _ (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _)) (tmC_big hc1 hw))
    have he : R.Le (R.exp (R.ofQ (invSucc 1) * u.re)) (R.ofQ (mq (C0 + 1)) * (R.ofQ (invSucc C0) * R.exp u.re)) :=
      R.le_trans (exp_half_le hx) (R.le_of_eqv (RE.eqv [R.exp u.re] (e1 := .var 0)
        (e2 := .mul (.const (mq (C0 + 1))) (.mul (.const (invSucc C0)) (.var 0))) fun v => by simp only [RE.ev]; qeq))
    have hcc := exp_neg_mul_self (R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) hc1)
    refine R.le_trans (rmul_le2 he hp (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.mul_nonneg (R.ofQ_le (invSucc_nonneg _))
      (R.exp_nonneg _))) (norm_nonneg _)) (R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.mul_le_mul_left'
        (R.ofQ_le (ofInt_nonneg (4 * (C0 + 1)))) hcc) (R.le_trans (R.le_of_eqv (RE.eqv []
          (e1 := .mul (.const (mq (4 * (C0 + 1)))) (.const 1)) (e2 := .const (mq (4 * (C0 + 1)))) fun v => by
            simp only [RE.ev]; qeq)) (R.ofQ_le ?_))))
    · exact RE.eqv [R.ofQ (invSucc C0) * R.exp u.re, R.exp (-(R.ofQ (invSucc C0) * R.exp u.re))]
        (e1 := .mul (.mul (.const (mq (C0 + 1))) (.var 0)) (.mul (.mul (.const (mq 2)) (.var 1)) (.const (mq (0 + 2)))))
        (e2 := .mul (.const (mq (4 * (C0 + 1)))) (.mul (.var 1) (.var 0))) fun v => by simp only [RE.ev]; qeq
    · generalize bPs0 C0 = B
      unfold Q.Le mq ofInt; simp only [mul_num, mul_den]; push_cast
      have h := Int.mul_le_mul_of_nonneg_left (show (4 : Int) ≤ (B : Int) + 4 by omega) (show (0 : Int) ≤ (C0 : Int) + 1 by omega)
      simp only [Int.mul_one, Int.one_mul]
      have e : 4 * ((C0 : Int) + 1) = ((C0 : Int) + 1) * 4 := by iring
      rw [e]; exact h

abbrev bHD (A C0 : Nat) : Nat := 1 + 2 * ((C0 + 1) * (bPs0 C0 + 4))

include hy0 hcos in
/-- **`|H(u)| ≤ K e^{−Re u/4}`** for `Re u ≥ 0` in the box. -/
theorem HT_decay {u : Cx} (hu : sBox A y0 u) (hx : R.Le (R.ofQ 0) u.re) :
    R.Le (norm (HT A hy0 hcos u)) (R.ofQ (mq (bHD A C0)) * R.exp (-(R.ofQ (invSucc 3) * u.re))) := by
  have h1 : R.Le (norm (ofR (R.ofQ (invSucc 1)) * eq4 (-u))) (R.exp (-(R.ofQ (invSucc 3) * u.re))) := by
    refine R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_left' (norm_nonneg _) (eq4_norm_le (-u))) ?_)
    refine R.le_trans (R.mul_le_mul_nonneg (R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg 1)))))
      (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _))) (R.le_of_eqv ?_)
    refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (R.exp_respects
      (RE.eqv [u.re] (e1 := .mul (.const (invSucc 3)) (.neg (.var 0))) (e2 := .neg (.mul (.const (invSucc 3)) (.var 0)))
        fun v => by simp only [RE.ev]; qeq)))) ?_
    exact RE.eqv [R.exp (-(R.ofQ (invSucc 3) * u.re))] (e1 := .mul (.const (invSucc 1)) (.mul (.const (mq 2)) (.var 0)))
      (e2 := .var 0) fun v => by simp only [RE.ev]; qeq
  have h2 : R.Le (norm (eq4 u * psiT A hy0 hcos u))
      (R.ofQ (mq 2) * (R.ofQ (mq ((C0 + 1) * (bPs0 C0 + 4))) * R.exp (-(R.ofQ (invSucc 3) * u.re)))) := by
    refine R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_nonneg (eq4_norm_le u) (norm_nonneg _)) ?_)
    refine R.le_trans (R.le_of_eqv (R.mul_respects (R.mul_respects (R.eqv_refl _) (exp_q4_split u.re)) (R.eqv_refl _))) ?_
    refine R.le_trans (R.le_of_eqv ?_) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.mul_le_mul_nonneg
      (psi_decay A hy0 hcos hu hx) (R.exp_nonneg _)))
    exact RE.eqv [R.exp (R.ofQ (invSucc 1) * u.re), R.exp (-(R.ofQ (invSucc 3) * u.re)), norm (psiT A hy0 hcos u)]
      (e1 := .mul (.mul (.const (mq 2)) (.mul (.var 0) (.var 1))) (.var 2))
      (e2 := .mul (.const (mq 2)) (.mul (.mul (.var 0) (.var 2)) (.var 1))) fun v => by qring
  refine R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add h1 (R.le_of_eqv_of_le (norm_neg _) h2)) (R.le_of_eqv ?_))
  exact RE.eqv [R.exp (-(R.ofQ (invSucc 3) * u.re))]
    (e1 := .add (.var 0) (.mul (.const (mq 2)) (.mul (.const (mq ((C0 + 1) * (bPs0 C0 + 4)))) (.var 0))))
    (e2 := .mul (.const (mq (bHD A C0))) (.var 0)) fun v => by
      simp only [RE.ev]; unfold bHD; generalize bPs0 C0 = B; unfold Q.Eqv mq ofInt
      simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring

end HDecay

theorem ht_alg (P N S : Cx) : Eqv (ofR (R.ofQ (invSucc 1)) * N + -(P * S))
    (ofR (R.ofQ (invSucc 1)) * (P + N) + -(ofR (R.ofQ (invSucc 1)) * (P * Th S))) :=
  ⟨RE.eqv [P.re, P.im, N.re, N.im, S.re, S.im]
      (e1 := .add (.add (.mul (.const (invSucc 1)) (.var 2)) (.neg (.mul (.const 0) (.var 3))))
        (.neg (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5))))))
      (e2 := .add (.add (.mul (.const (invSucc 1)) (.add (.var 0) (.var 2))) (.neg (.mul (.const 0) (.add (.var 1) (.var 3)))))
        (.neg (.add (.mul (.const (invSucc 1)) (.add (.mul (.var 0) (.add (.const 1) (.add (.var 4) (.var 4))))
            (.neg (.mul (.var 1) (.add (.const 0) (.add (.var 5) (.var 5)))))))
          (.neg (.mul (.const 0) (.add (.mul (.var 0) (.add (.const 0) (.add (.var 5) (.var 5))))
            (.mul (.var 1) (.add (.const 1) (.add (.var 4) (.var 4))))))))))
      fun v => by simp only [RE.ev]; qeq,
    RE.eqv [P.re, P.im, N.re, N.im, S.re, S.im]
      (e1 := .add (.add (.mul (.const (invSucc 1)) (.var 3)) (.mul (.const 0) (.var 2)))
        (.neg (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))))
      (e2 := .add (.add (.mul (.const (invSucc 1)) (.add (.var 1) (.var 3))) (.mul (.const 0) (.add (.var 0) (.var 2))))
        (.neg (.add (.mul (.const (invSucc 1)) (.add (.mul (.var 0) (.add (.const 0) (.add (.var 5) (.var 5))))
            (.mul (.var 1) (.add (.const 1) (.add (.var 4) (.var 4))))))
          (.mul (.const 0) (.add (.mul (.var 0) (.add (.const 1) (.add (.var 4) (.var 4))))
            (.neg (.mul (.var 1) (.add (.const 0) (.add (.var 5) (.var 5))))))))))
      fun v => by simp only [RE.ev]; qeq⟩

section HEven
variable (A : Nat) {C0 : Nat} {y0 : Q} (hy0 : Q.Le 0 y0)
  (hcos : ∀ y : R, R.Le (R.ofQ (-y0)) y → R.Le y (R.ofQ y0) → R.Le (R.ofQ (invSucc C0)) (R.cos y))

include hy0 hcos in
/-- **`H(−u) = H(u)`** on the inner box. -/
theorem HT_even (hy : Q.Le y0 2) {A' m : Nat} {y1 : Q} (hm : 3 ≤ m) (hA : A' + 1 ≤ A)
    (hy1 : Q.Le (y1 + mq 4 * rho m) y0) {u : Cx} (hre : R.Le (R.abs u.re) (R.ofQ (mq A')))
    (him : R.Le (R.abs u.im) (R.ofQ y1)) : Eqv (HT A hy0 hcos (-u)) (HT A hy0 hcos u) := by
  have t := theta_cx A hy0 hcos hy hm hA hy1 hre him
  have nn : Eqv (-(-u)) u := ⟨RE.eqv [u.re] (e1 := .neg (.neg (.var 0))) (e2 := .var 0) fun v => by qring,
    RE.eqv [u.im] (e1 := .neg (.neg (.var 0))) (e2 := .var 0) fun v => by qring⟩
  refine eqv_trans (ht_alg _ _ _) (eqv_trans ?_ (eqv_symm (ht_alg _ _ _)))
  exact add_respects (mul_respects (eqv_refl _) (eqv_trans (add_comm' _ _) (add_respects (eq4_resp nn) (eqv_refl _))))
    (neg_respects (mul_respects (eqv_refl _) (eqv_symm t)))

end HEven

section HReal
variable (A : Nat) {C0 : Nat} {y0 : Q} (hy0 : Q.Le 0 y0)
  (hcos : ∀ y : R, R.Le (R.ofQ (-y0)) y → R.Le y (R.ofQ y0) → R.Le (R.ofQ (invSucc C0)) (R.cos y))

include hy0 hcos in
/-- **On the real axis** `H(x) = ½e^{−x/4} − e^{x/4}ψ(eˣ)` with the real theta series. -/
theorem HT_real {x : R} (h1 : R.Le (R.ofQ (-(mq A))) x) (h2 : R.Le x (R.ofQ (mq A))) {K j : Nat} (h : DBound (qt x) K j) :
    Eqv (HT A hy0 hcos (ofR x)) (ofR (R.ofQ (invSucc 1)) * ofR (R.exp (R.ofQ (invSucc 3) * -x)) +
      -(ofR (R.exp (R.ofQ (invSucc 3) * x)) * dLim (qt x) h)) := by
  have hp : Eqv (psiT A hy0 hcos (ofR x)) (dLim (qt x) h) :=
    eqv_trans (psiT_eq A hy0 hcos (sBox_ofR A hy0 h1 h2)) (dLim_congr _ _ (fun n => tmC_real n x))
  exact add_respects (mul_respects (eqv_refl _) (eqv_trans (eq4_resp (neg_ofR' x)) (eq4_real _)))
    (neg_respects (mul_respects (eq4_real x) hp))

end HReal

end Cx

end TDLean.Constructive
