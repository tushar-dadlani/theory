/-
  TDLean.PureReal.CArctan -- **H57: `arctan x = ∫₀ˣ dt/(1 + t²)`, with `sin (arctan t) = t cos (arctan t)` and
  `cos (arctan t) > 0`, with no axioms at all** (the parts of `TDLean.Constructive.Arctan`, `ArctanTan` and of the
  positivity part of `ComplexLog` the RH chain uses).

  * `atanF t = 1/(1 + t²)` (`R.atanF`), bounded by `1`, `1`-Lipschitz in `t²`, uniformly continuous; the clamped
    reciprocal is Lipschitz (`R.invC_lip`, `R.invC_bound`, by the identity `1/x − 1/y = (y − x)/(xy)`).
  * **`R.arctan x`** = `R.Gr` of `atanF` from a base chosen from `R.bound x`; any two bases agree
    (`R.atanK_indep`), so `arctan' = atanF` (`R.arctan_hasDeriv`), `arctan 0 = 0`, `|arctan x| ≤ |x|`, `arctan` odd.
  * **`sin (arctan t) = t cos (arctan t)`** (`R.sin_arctan`). In place of the constructive Grönwall argument:
    `G = sin A − t cos A` has `G' = t F G`, `F' = −2t F²`, so `G² F` has derivative `0`, vanishes at `0`, and `F > 0`.
  * `cos² (arctan t) (1 + t²) = 1` and, by persistence of a lower bound along mean-value steps (`R.persist`),
    **`cos (arctan t) ≥ 1/(bound t + 2)`** (`R.cos_arctan_ge`).

  Guards: `TDLean/Audit/PureRealWave97.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CFTCReal

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

/-! ### The clamped reciprocal -/

theorem R.invC_mul {c : Nat} (y : R) : R.Eqv (R.clampLo (invSucc c) y * R.invC c y) (R.ofQ 1) := R.mul_inv _ _

theorem R.clampLo_ge (c : Nat) (y : R) : R.Le (R.ofQ (invSucc c)) (R.clampLo (invSucc c) y) := fun n =>
  Q.le_trans (Q.le_max_right _ _) (Q.le_add_of_nonneg_right (Q.two_inv_nonneg n))

theorem R.invC_nonneg (c : Nat) (y : R) : R.Le (R.ofQ 0) (R.invC c y) := C.R.inv_nonneg _

theorem R.invC_bound (c : Nat) (y : R) : R.Le (R.abs (R.invC c y)) (R.ofQ (qn (c + 1))) := by
  have hI := R.invC_mul (c := c) y
  have h0 := R.invC_nonneg c y
  have hx := R.clampLo_ge c y
  generalize R.invC c y = I at hI h0 ⊢
  generalize R.clampLo (invSucc c) y = X at hI hx
  refine R.le_of_eqv_of_le (R.abs_of_nonneg' h0) ?_
  have p : R.Le (R.ofQ 1) (X * R.ofQ (qn (c + 1))) := R.le_trans (R.le_of_eqv (RE.eqv []
    (e1 := .const 1) (e2 := .mul (.const (invSucc c)) (.const (qn (c + 1)))) fun _ =>
      show Q.Eqv 1 (invSucc c * qn (c + 1)) by pring)) (R.mul_le_mul_right_r hx (R.ofQ_le (Q.ofNat_nonneg _)))
  refine R.le_trans (R.le_of_eqv (RE.eqv [I] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) fun v => by
      show Q.Eqv (v 0) (v 0 * 1)
      generalize v 0 = a; pring)) (R.le_trans (R.mul_le_mul_left h0 p) (R.le_of_eqv ?_))
  refine R.eqv_trans (RE.eqv [I, X] (e1 := .mul (.var 0) (.mul (.var 1) (.const (qn (c + 1)))))
    (e2 := .mul (.mul (.var 1) (.var 0)) (.const (qn (c + 1)))) fun v => by
      show Q.Eqv (v 0 * (v 1 * qn (c + 1))) (v 1 * v 0 * qn (c + 1))
      generalize v 0 = a; generalize v 1 = b; generalize qn (c + 1) = d; pring) ?_
  exact R.eqv_trans (R.mul_respects hI (R.eqv_refl _)) (RE.eqv [] (e1 := .mul (.const 1) (.const (qn (c + 1))))
    (e2 := .const (qn (c + 1))) fun _ => show Q.Eqv (1 * qn (c + 1)) (qn (c + 1)) by pring)

/-- **`1/x` (clamped at `1/(c+1)`) is Lipschitz** with constant `(c+1)²`. -/
theorem R.invC_lip (c : Nat) (y y' : R) :
    R.Le (R.abs (R.invC c y + -R.invC c y')) (R.ofQ (qn ((c + 1) * (c + 1))) * R.abs (y + -y')) := by
  have h1 := R.invC_mul (c := c) y
  have h2 := R.invC_mul (c := c) y'
  have b1 := R.invC_bound c y
  have b2 := R.invC_bound c y'
  have hl := R.le_trans (R.clampLo_lip (invSucc c) y' y) (R.le_of_eqv (C.R.abs_sub_comm' y y'))
  generalize R.invC c y = I at h1 b1 ⊢
  generalize R.invC c y' = J at h2 b2 ⊢
  generalize R.clampLo (invSucc c) y = X at h1 hl
  generalize R.clampLo (invSucc c) y' = Y at h2 hl
  have e : R.Eqv (I + -J) (I * J * (Y + -X)) := by
    refine R.eqv_trans (R.add_respects (R.eqv_trans (RE.eqv [I] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) fun v => by
        show Q.Eqv (v 0) (v 0 * 1)
        generalize v 0 = a; pring) (R.mul_respects (R.eqv_refl I) (R.eqv_symm h2)))
      (R.neg_respects (R.eqv_trans (RE.eqv [J] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) fun v => by
        show Q.Eqv (v 0) (v 0 * 1)
        generalize v 0 = a; pring) (R.mul_respects (R.eqv_refl J) (R.eqv_symm h1))))) ?_
    exact RE.eqv [I, J, X, Y] (e1 := .add (.mul (.var 0) (.mul (.var 3) (.var 1))) (.neg (.mul (.var 1) (.mul (.var 2) (.var 0)))))
      (e2 := .mul (.mul (.var 0) (.var 1)) (.add (.var 3) (.neg (.var 2)))) fun v => by
        show Q.Eqv (v 0 * (v 3 * v 1) + -(v 1 * (v 2 * v 0))) (v 0 * v 1 * (v 3 + -v 2))
        generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; generalize v 3 = d; pring
  refine R.le_of_eqv_of_le (R.abs_respects e) (R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (R.le_trans
    (R.le_trans (R.mul_le_mul_right_r (R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (R.le_trans (R.mul_le_mul_right_r b1 (R.abs_nonneg _))
      (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) b2))) (R.abs_nonneg _)) (R.mul_le_mul_left
        (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) (R.ofQ_le (Q.ofNat_nonneg _))) hl))
    (R.le_of_eqv (R.mul_respects (C.qn_mul_eqv _ _) (R.eqv_refl _)))))

/-! ### The integrand `1/(1 + t²)` -/

/-- `1/(1 + t²)`. -/
def R.atanF (t : R) : R := R.invC 0 (R.ofQ 1 + t * t)

theorem Q.mul_self_nonneg (v : Q) : Q.Le 0 (v * v) := Q.sq_nonneg v

theorem R.mul_self_nonneg (t : R) : R.Le (R.ofQ 0) (t * t) := R.sq_nonneg t

theorem R.one_le_one_add_sq (t : R) : R.Le (R.ofQ (invSucc 0)) (R.ofQ 1 + t * t) :=
  R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (invSucc 0)) (e2 := .add (.const 1) (.const 0)) fun _ =>
    show Q.Eqv (invSucc 0) (1 + 0) by decide) (R.add_le_add (R.le_refl _) (R.mul_self_nonneg t))

/-- **`(1 + t²) · atanF t = 1`.** -/
theorem R.one_add_sq_mul_atanF (t : R) : R.Eqv ((R.ofQ 1 + t * t) * R.atanF t) (R.ofQ 1) :=
  R.eqv_trans (R.mul_respects (R.eqv_symm (R.clamp_eqv (R.one_le_one_add_sq t))) (R.eqv_refl _)) (R.mul_inv _ _)

theorem R.sub_self_eqv (x : R) : R.Eqv (x + -x) (R.ofQ 0) := R.add_neg_self' x

theorem R.atanF_lip (x y : R) : R.Le (R.abs (R.atanF x + -R.atanF y)) (R.ofQ (qn 1) * R.abs (x * x + -(y * y))) :=
  R.le_of_le_of_eqv (R.invC_lip 0 _ _) (R.mul_respects (R.ofQ_eqv (by decide)) (R.abs_respects
    (RE.eqv [x, y] (e1 := .add (.add (.const 1) (.mul (.var 0) (.var 0))) (.neg (.add (.const 1) (.mul (.var 1) (.var 1)))))
      (e2 := .add (.mul (.var 0) (.var 0)) (.neg (.mul (.var 1) (.var 1)))) fun v => by
        show Q.Eqv (1 + v 0 * v 0 + -(1 + v 1 * v 1)) (v 0 * v 0 + -(v 1 * v 1))
        generalize v 0 = a; generalize v 1 = b; pring)))

theorem R.atanF_respects {x y : R} (h : R.Eqv x y) : R.Eqv (R.atanF x) (R.atanF y) :=
  R.eqv_of_abs_sub_le_zero (R.le_trans (R.atanF_lip x y) (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _)
    (R.eqv_trans (R.abs_respects (R.eqv_trans (R.add_respects (R.mul_respects h h) (R.eqv_refl _)) (R.sub_self_eqv _))) R.abs_zero_eqv))
    (RE.eqv [] (e1 := .mul (.const (qn 1)) (.const 0)) (e2 := .const 0) fun _ => show Q.Eqv (qn 1 * 0) 0 by decide))))

theorem R.atanF_bound (y : R) : R.Le (R.abs (R.atanF y)) (R.ofQ (qn 1)) := R.invC_bound 0 _

theorem R.atanF_nonneg (t : R) : R.Le (R.ofQ 0) (R.atanF t) := R.invC_nonneg _ _

/-- The modulus of `atanF` on `[−(K+1), K+1]`. -/
def atanω (K : Nat) (k : Nat) : Nat := (2 * K + 2) * (k + 1)

theorem R.atanF_ucOn (K : Nat) : R.UCOn R.atanF (K + 1) (atanω K) := by
  intro k x y hx hy hxy
  have s : R.Le (R.abs (x * x + -(y * y))) (R.ofQ (qn (2 * K + 2)) * R.abs (x + -y)) :=
    R.le_of_eqv_of_le (R.abs_respects (RE.eqv [x, y] (e1 := .add (.mul (.var 0) (.var 0)) (.neg (.mul (.var 1) (.var 1))))
      (e2 := .mul (.add (.var 0) (.var 1)) (.add (.var 0) (.neg (.var 1)))) fun v => by
        show Q.Eqv (v 0 * v 0 + -(v 1 * v 1)) ((v 0 + v 1) * (v 0 + -v 1))
        generalize v 0 = a; generalize v 1 = b; pring))
      (R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (R.mul_le_mul_right_r (R.le_mq (R.abs_add_mq hx hy)
        (Nat.le_of_eq (by nring))) (R.abs_nonneg _)))
  refine R.le_trans (R.atanF_lip x y) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _))
    (R.le_trans s (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) hxy))) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (qn 1)) (.mul (.const (qn (2 * K + 2))) (.const (invSucc (atanω K k)))))
      (e2 := .const (qn (2 * K + 2) * invSucc (atanω K k))) fun _ => by
        show Q.Eqv (qn 1 * (qn (2 * K + 2) * invSucc (atanω K k))) (qn (2 * K + 2) * invSucc (atanω K k))
        generalize qn (2 * K + 2) = a; generalize invSucc (atanω K k) = b; pring))
    (R.ofQ_le (Q.ofNat_mul_invSucc_le (Nat.le_succ _)))))

/-! ### `arctan` -/

/-- `∫₀ˣ dt/(1 + t²)`, from the base `−(K+1)`. -/
def R.atanK (K : Nat) (x : R) : R :=
  R.Gr (R.atanF_ucOn K) R.atanF_respects (fun y _ => R.atanF_bound y) x +
    -R.Gr (R.atanF_ucOn K) R.atanF_respects (fun y _ => R.atanF_bound y) (R.ofQ 0)

theorem R.atanK_respects (K : Nat) {x y : R} (h : R.Eqv x y) : R.Eqv (R.atanK K x) (R.atanK K y) :=
  R.add_respects (R.Gr_respects _ _ _ h) (R.eqv_refl _)

theorem R.atanK_zero (K : Nat) : R.Eqv (R.atanK K (R.ofQ 0)) (R.ofQ 0) := R.sub_self_eqv _

/-- **`(atanK K)' = 1/(1 + x²)`** on `[−M, M]`, `2M + 4 ≤ K`. -/
theorem R.atanK_hasDeriv {K M : Nat} (hK : 2 * M + 4 ≤ K) : ∃ ω, R.HasDerivOnR (R.atanK K) R.atanF M ω :=
  ⟨_, R.HasDerivOnR.congr (R.HasDerivOnR.add (R.ftcR (R.atanF_ucOn K) R.atanF_respects (fun y _ => R.atanF_bound y) hK)
    (R.HasDerivOnR.const _ M (fun _ => 0))) fun t =>
    RE.eqv [R.atanF t] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) fun v => by
      show Q.Eqv (v 0 + 0) (v 0)
      generalize v 0 = a; pring⟩

theorem R.abs_zero_le (M : Nat) : R.Le (R.abs (R.ofQ 0)) (R.ofQ (qn M)) := R.abs_ofQ_le (Q.le_trans (by decide) (Q.ofNat_nonneg _))

/-- **The base does not matter**: `atanK K = atanK K'` on `[−M, M]` when `2M + 4 ≤ K, K'`. -/
theorem R.atanK_indep {K K' M : Nat} (hK : 2 * M + 4 ≤ K) (hK' : 2 * M + 4 ≤ K') (hM : 1 ≤ M)
    {x : R} (hx : R.Le (R.abs x) (R.ofQ (qn M))) : R.Eqv (R.atanK K x) (R.atanK K' x) := by
  obtain ⟨ω, h1⟩ := R.atanK_hasDeriv hK
  obtain ⟨ω', h2⟩ := R.atanK_hasDeriv hK'
  have D := R.HasDerivOnR.congr (R.HasDerivOnR.add h1 (R.HasDerivOnR.neg h2)) fun t => R.sub_self_eqv (R.atanF t)
  have c : R.Eqv (R.atanK K x + -R.atanK K' x) (R.atanK K (R.ofQ 0) + -R.atanK K' (R.ofQ 0)) :=
    R.const_of_deriv_zero (F := fun t => R.atanK K t + -R.atanK K' t) D
      (fun h => R.add_respects (R.atanK_respects K h) (R.neg_respects (R.atanK_respects K' h))) hM (R.abs_zero_le M) hx
  have z : R.Eqv (R.atanK K (R.ofQ 0) + -R.atanK K' (R.ofQ 0)) (R.ofQ 0) :=
    R.eqv_trans (R.add_respects (R.atanK_zero K) (R.neg_respects (R.atanK_zero K'))) (R.sub_self_eqv _)
  exact R.eqv_of_abs_sub_le_zero (R.le_of_eqv (R.eqv_trans (R.abs_respects (R.eqv_trans c z)) R.abs_zero_eqv))

/-- The base used for `x`: `K = 2(bound x + 1) + 4`. -/
def atanBase (x : R) : Nat := 2 * (R.bound x + 1) + 4

/-- **`arctan x = ∫₀ˣ dt/(1 + t²)`**, a function on all of `R`. -/
def R.arctan (x : R) : R := R.atanK (atanBase x) x

theorem R.abs_le_bound1 (x : R) : R.Le (R.abs x) (R.ofQ (qn (R.bound x + 1))) := R.le_mq (R.abs_le_bound x) (Nat.le_succ _)

theorem nat_two_le {a b : Nat} (h : a ≤ b) : 2 * a + 4 ≤ 2 * b + 4 := Nat.add_le_add_right (Nat.mul_le_mul_left 2 h) 4

/-- `arctan` agrees with `atanK K` on `[−M, M]` for `2M + 4 ≤ K`. -/
theorem R.arctan_eqv_atanK {K M : Nat} (hK : 2 * M + 4 ≤ K) (hM : 1 ≤ M) {x : R} (hx : R.Le (R.abs x) (R.ofQ (qn M))) :
    R.Eqv (R.arctan x) (R.atanK K x) :=
  R.eqv_trans (R.atanK_indep (K' := 2 * (R.bound x + 1 + M) + 4) (M := R.bound x + 1) (Nat.le_refl _)
      (nat_two_le (Nat.le_add_right _ _)) (Nat.le_add_left 1 _) (R.abs_le_bound1 x))
    (R.eqv_symm (R.atanK_indep (K' := 2 * (R.bound x + 1 + M) + 4) hK (nat_two_le (Nat.le_add_left _ _)) hM hx))

/-- Values may be changed where the function is evaluated (`|t| ≤ 2M`). -/
theorem R.HasDerivOnR.congrFL {F F' G : R → R} {M : Nat} {ω : Nat → Nat} (hD : R.HasDerivOnR F G M ω)
    (hF : ∀ t, R.Le (R.abs t) (R.ofQ (qn (2 * M))) → R.Eqv (F t) (F' t)) : R.HasDerivOnR F' G M ω := fun k x h hx hh hsm =>
  R.le_of_eqv_of_le (R.abs_respects (R.add_respects (R.add_respects
    (R.eqv_symm (hF _ (R.le_mq (R.abs_add_mq hx hh) (Nat.le_refl _))))
    (R.neg_respects (R.eqv_symm (hF x (R.le_mq hx (nle_two_mul M)))))) (R.eqv_refl _))) (hD k x h hx hh hsm)

/-- **`arctan' = 1/(1 + x²)`** on `[−M, M]` (`1 ≤ M`). -/
theorem R.arctan_hasDeriv {M : Nat} (hM : 1 ≤ M) : ∃ ω, R.HasDerivOnR R.arctan R.atanF M ω := by
  have hK : 2 * M + 4 ≤ 4 * M + 4 := Nat.add_le_add_right (Nat.mul_le_mul_right M (by decide)) 4
  obtain ⟨ω, hD⟩ := R.atanK_hasDeriv (K := 4 * M + 4) (M := M) hK
  have h2 : 2 * (2 * M) + 4 ≤ 4 * M + 4 := Nat.le_of_eq (by nring)
  exact ⟨ω, R.HasDerivOnR.congrFL hD fun t ht =>
    R.eqv_symm (R.arctan_eqv_atanK (M := 2 * M) h2 (Nat.le_trans hM (nle_two_mul M)) ht)⟩

/-- **`arctan 0 = 0`.** -/
theorem R.arctan_zero : R.Eqv (R.arctan (R.ofQ 0)) (R.ofQ 0) := R.atanK_zero _

theorem R.arctan_respects {x y : R} (h : R.Eqv x y) : R.Eqv (R.arctan x) (R.arctan y) := by
  have hx := R.le_mq (R.abs_le_bound1 x) (Nat.le_add_right _ (R.bound y + 1))
  have hy := R.le_mq (R.abs_le_bound1 y) (Nat.le_add_left (R.bound y + 1) (R.bound x + 1))
  exact R.eqv_trans (R.arctan_eqv_atanK (K := 2 * (R.bound x + 1 + (R.bound y + 1)) + 4) (Nat.le_refl _) (Nat.le_add_left 1 _) hx)
    (R.eqv_trans (R.atanK_respects _ h) (R.eqv_symm (R.arctan_eqv_atanK (Nat.le_refl _) (Nat.le_add_left 1 _) hy)))

/-- **`|arctan x| ≤ |x|`** on `[−M, M]` (`1 ≤ M`). -/
theorem R.abs_arctan_le {M : Nat} (hM : 1 ≤ M) {x : R} (hx : R.Le (R.abs x) (R.ofQ (qn M))) :
    R.Le (R.abs (R.arctan x)) (R.abs x) := by
  obtain ⟨ω, hD⟩ := R.arctan_hasDeriv hM
  have m := R.mean_value_le hD (fun h => R.arctan_respects h) (B := 1) (fun z _ => R.le_trans (R.atanF_bound z) (R.ofQ_le (by decide)))
    (by decide) hM (R.abs_zero_le M) hx
  refine R.le_of_eqv_of_le (R.abs_respects (R.eqv_symm (R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects R.arctan_zero))
    (RE.eqv [R.arctan x] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by
      show Q.Eqv (v 0 + -0) (v 0)
      generalize v 0 = a; pring)))) (R.le_of_le_of_eqv m (R.eqv_trans (RE.eqv [x]
        (e1 := .mul (.const 1) (.abs (.add (.var 0) (.neg (.const 0))))) (e2 := .abs (.add (.var 0) (.neg (.const 0)))) fun v => by
          show Q.Eqv (1 * Q.abs (v 0 + -0)) (Q.abs (v 0 + -0))
          generalize Q.abs (v 0 + -0) = a; pring) (R.abs_respects (RE.eqv [x] (e1 := .add (.var 0) (.neg (.const 0)))
            (e2 := .var 0) fun v => by
              show Q.Eqv (v 0 + -0) (v 0)
              generalize v 0 = a; pring))))

theorem R.abs_arctan_mq {M : Nat} (hM : 1 ≤ M) {x : R} (hx : R.Le (R.abs x) (R.ofQ (qn M))) :
    R.Le (R.abs (R.arctan x)) (R.ofQ (qn M)) := R.le_trans (R.abs_arctan_le hM hx) hx

/-! ### `atanF' = −2t atanF²` -/

theorem R.abs_one_qn : R.Le (R.abs (R.ofQ 1)) (R.ofQ (qn 1)) := R.abs_ofQ_le (by decide)

theorem R.abs_sin_qn (y : R) : R.Le (R.abs (R.sin y)) (R.ofQ (qn 1)) := R.le_trans (R.abs_sin_le_one y) (R.ofQ_le (by decide))
theorem R.abs_cos_qn (y : R) : R.Le (R.abs (R.cos y)) (R.ofQ (qn 1)) := R.le_trans (R.abs_cos_le_one y) (R.ofQ_le (by decide))

/-- **`(1/(1 + t²))' = −2t/(1 + t²)²`** on `[−M, M]`. -/
theorem R.atanF_hasDeriv (M : Nat) :
    R.HasDerivOnR R.atanF (fun t => -(R.ofQ (qn 2) * t) * (R.atanF t * R.atanF t)) M (fun k => (6 * M * M + 1) * (k + 1)) := by
  intro k x h hx hh hs
  show R.Le (R.abs (R.atanF (x + h) + -R.atanF x + -(-(R.ofQ (qn 2) * x) * (R.atanF x * R.atanF x) * h))) (R.ofQ (invSucc k) * R.abs h)
  have ea := R.one_add_sq_mul_atanF (x + h)
  have eb := R.one_add_sq_mul_atanF x
  have ba := R.atanF_bound (x + h)
  have bb := R.atanF_bound x
  have lip := R.atanF_lip x (x + h)
  generalize R.atanF (x + h) = a at ea ba lip ⊢
  generalize R.atanF x = b at eb bb lip ⊢
  have e : R.Eqv (a + -b + -(-(R.ofQ (qn 2) * x) * (b * b) * h)) (b * h * (R.ofQ (qn 2) * x * (b + -a) + -(a * h))) := by
    refine R.eqv_trans (R.add_respects (R.add_respects (R.eqv_trans (RE.eqv [a] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) fun v => by
        show Q.Eqv (v 0) (v 0 * 1)
        generalize v 0 = y; pring) (R.mul_respects (R.eqv_refl a) (R.eqv_symm eb)))
      (R.neg_respects (R.eqv_trans (RE.eqv [b] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) fun v => by
        show Q.Eqv (v 0) (v 0 * 1)
        generalize v 0 = y; pring) (R.mul_respects (R.eqv_refl b) (R.eqv_symm ea))))) (R.eqv_refl _)) ?_
    exact RE.eqv [a, b, x, h]
      (e1 := .add (.add (.mul (.var 0) (.mul (.add (.const 1) (.mul (.var 2) (.var 2))) (.var 1)))
        (.neg (.mul (.var 1) (.mul (.add (.const 1) (.mul (.add (.var 2) (.var 3)) (.add (.var 2) (.var 3)))) (.var 0)))))
        (.neg (.mul (.mul (.neg (.mul (.const (qn 2)) (.var 2))) (.mul (.var 1) (.var 1))) (.var 3))))
      (e2 := .mul (.mul (.var 1) (.var 3)) (.add (.mul (.mul (.const (qn 2)) (.var 2)) (.add (.var 1) (.neg (.var 0))))
        (.neg (.mul (.var 0) (.var 3))))) fun v => by
        show Q.Eqv (v 0 * ((1 + v 2 * v 2) * v 1) + -(v 1 * ((1 + (v 2 + v 3) * (v 2 + v 3)) * v 0)) + -(-(qn 2 * v 2) * (v 1 * v 1) * v 3))
          (v 1 * v 3 * (qn 2 * v 2 * (v 1 + -v 0) + -(v 0 * v 3)))
        generalize v 0 = a0; generalize v 1 = a1; generalize v 2 = a2; generalize v 3 = a3; pring
  -- `|b − a| ≤ 3M |h|`
  have hsq : R.Le (R.abs (x * x + -((x + h) * (x + h)))) (R.ofQ (qn (2 * M + M)) * R.abs h) := by
    refine R.le_of_eqv_of_le (R.eqv_trans (R.abs_respects (RE.eqv [x, h] (e1 := .add (.mul (.var 0) (.var 0))
      (.neg (.mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1))))) (e2 := .neg (.mul (.add (.mul (.const (qn 2)) (.var 0)) (.var 1)) (.var 1)))
      fun v => by
        show Q.Eqv (v 0 * v 0 + -((v 0 + v 1) * (v 0 + v 1))) (-((qn 2 * v 0 + v 1) * v 1))
        generalize v 0 = a0; generalize v 1 = a1; pring)) (R.eqv_trans (R.abs_neg_eqv _) (R.abs_mul_eqv _ _))) ?_
    exact R.mul_le_mul_right_r (R.abs_add_qn (R.abs_mul_qn (R.abs_ofQ_le (Q.le_of_eqv (Q.abs_of_nonneg (Q.ofNat_nonneg 2)))) hx) hh)
      (R.abs_nonneg _)
  have hba : R.Le (R.abs (b + -a)) (R.ofQ (qn (2 * M + M)) * R.abs h) :=
    R.le_trans lip (R.le_trans (R.le_of_eqv (RE.eqv [R.abs (x * x + -((x + h) * (x + h)))] (e1 := .mul (.const (qn 1)) (.var 0)) (e2 := .var 0)
      fun v => by
        show Q.Eqv (qn 1 * v 0) (v 0)
        generalize v 0 = y; pring)) hsq)
  have hn := R.abs_nonneg h
  have hE : R.Le (R.abs (R.ofQ (qn 2) * x * (b + -a) + -(a * h))) (R.ofQ (qn (2 * M * (2 * M + M) + 1)) * R.abs h) := by
    refine R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add (R.le_of_eqv (R.abs_mul_eqv _ _)) (R.le_of_eqv_of_le (R.abs_neg_eqv _)
      (R.le_of_eqv (R.abs_mul_eqv _ _)))) ?_)
    have t1 := C.rmul_le2 (R.abs_mul_qn (R.abs_ofQ_le (Q.le_of_eqv (Q.abs_of_nonneg (Q.ofNat_nonneg 2)))) hx) hba (R.ofQ_le (Q.ofNat_nonneg _))
      (R.abs_nonneg _)
    have t2 := R.mul_le_mul_right_r ba hn
    refine R.le_trans (R.add_le_add t1 t2) (R.le_of_eqv ?_)
    refine R.eqv_trans ?_ (R.mul_respects (R.eqv_trans R.ofQ_add (R.ofQ_eqv (show Q.Eqv (qn (2 * M * (2 * M + M)) + qn 1) (qn (2 * M * (2 * M + M) + 1)) by
      pring))) (R.eqv_refl _))
    refine R.eqv_trans (R.add_respects (R.eqv_trans (R.eqv_symm (R.mul_assoc _ _ _)) (R.mul_respects (C.qn_mul_eqv _ _) (R.eqv_refl _))) (R.eqv_refl _)) ?_
    exact RE.eqv [R.abs h] (e1 := .add (.mul (.const (qn (2 * M * (2 * M + M)))) (.var 0)) (.mul (.const (qn 1)) (.var 0)))
      (e2 := .mul (.add (.const (qn (2 * M * (2 * M + M)))) (.const (qn 1))) (.var 0)) fun v => by
        show Q.Eqv (qn (2 * M * (2 * M + M)) * v 0 + qn 1 * v 0) ((qn (2 * M * (2 * M + M)) + qn 1) * v 0)
        generalize v 0 = y; generalize qn (2 * M * (2 * M + M)) = c; pring
  have hN : 2 * M * (2 * M + M) + 1 = 6 * M * M + 1 := by nring
  rw [hN] at hE
  have hsm : R.Le (R.ofQ (qn (6 * M * M + 1)) * R.abs h) (R.ofQ (invSucc k)) :=
    R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) hs) (R.le_trans (R.le_of_eqv (R.ofQ_mulE _ _))
      (R.ofQ_le (Q.ofNat_mul_invSucc_le (Nat.le_succ _))))
  refine R.le_of_eqv_of_le (R.abs_respects e) (R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (R.le_trans
    (R.mul_le_mul_right_r (R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (R.mul_le_mul_right_r bb hn)) (R.abs_nonneg _)) ?_))
  refine R.le_trans (R.mul_le_mul_left (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) hn) (R.le_trans hE hsm)) (R.le_of_eqv ?_)
  exact RE.eqv [R.abs h] (e1 := .mul (.mul (.const (qn 1)) (.var 0)) (.const (invSucc k))) (e2 := .mul (.const (invSucc k)) (.var 0)) fun v => by
    show Q.Eqv (qn 1 * v 0 * invSucc k) (invSucc k * v 0)
    generalize v 0 = y; generalize invSucc k = i; pring

/-! ### `sin (arctan t) = t cos (arctan t)` -/

/-- `G t = sin (arctan t) − t cos (arctan t)`. -/
def R.atanG (t : R) : R := R.sin (R.arctan t) + -(t * R.cos (R.arctan t))

theorem R.atanG_respects {u v : R} (h : R.Eqv u v) : R.Eqv (R.atanG u) (R.atanG v) :=
  R.add_respects (R.sin_respects (R.arctan_respects h)) (R.neg_respects (R.mul_respects h (R.cos_respects (R.arctan_respects h))))

theorem R.atanG_zero : R.Eqv (R.atanG (R.ofQ 0)) (R.ofQ 0) := by
  refine R.eqv_trans (R.add_respects (R.eqv_trans (R.sin_respects R.arctan_zero) R.sin_zero) (R.eqv_refl _)) ?_
  exact RE.eqv [R.cos (R.arctan (R.ofQ 0))] (e1 := .add (.const 0) (.neg (.mul (.const 0) (.var 0)))) (e2 := .const 0) fun v => by
    show Q.Eqv (0 + -(0 * v 0)) 0
    generalize v 0 = a; pring

theorem R.atanG_bound {T : Nat} {t : R} (ht : R.Le (R.abs t) (R.ofQ (qn T))) : R.Le (R.abs (R.atanG t)) (R.ofQ (qn (1 + T * 1))) :=
  R.abs_add_qn (R.abs_sin_qn _) (R.abs_neg_mq (R.abs_mul_qn ht (R.abs_cos_qn _)))

/-- The derivative of `G`. -/
def R.atanG' (t : R) : R := R.cos (R.arctan t) * R.atanF t + -(R.ofQ 1 * R.cos (R.arctan t) + t * (-R.sin (R.arctan t) * R.atanF t))

theorem R.atanG'_bound {M : Nat} {t : R} (ht : R.Le (R.abs t) (R.ofQ (qn M))) :
    R.Le (R.abs (R.atanG' t)) (R.ofQ (qn (1 * 1 + (1 * 1 + M * (1 * 1))))) :=
  R.abs_add_qn (R.abs_mul_qn (R.abs_cos_qn _) (R.atanF_bound t)) (R.abs_neg_mq (R.abs_add_qn (R.abs_mul_qn R.abs_one_qn (R.abs_cos_qn _))
    (R.abs_mul_qn ht (R.abs_mul_qn (R.abs_neg_mq (R.abs_sin_qn _)) (R.atanF_bound t)))))

theorem R.atanG_hasDeriv {M : Nat} (hM : 1 ≤ M) : ∃ ω, R.HasDerivOnR R.atanG R.atanG' M ω := by
  obtain ⟨ωA, hA⟩ := R.arctan_hasDeriv hM
  have hKb : ∀ x, R.Le (R.abs x) (R.ofQ (qn M)) → R.Le (R.abs (R.arctan x)) (R.ofQ (qn M)) := fun x hx => R.abs_arctan_mq hM hx
  have ds := R.HasDerivOnR.comp (F := R.sin) (G := R.cos) (K := R.arctan) (GK := R.atanF) (MF := M) (B := 1) (R.sin_hasDerivR M) hA
    (fun h => R.sin_respects h) hKb (fun y _ => R.abs_cos_qn y) (fun x _ => R.atanF_bound x) hM
  have dc := R.HasDerivOnR.comp (F := R.cos) (G := fun y => -R.sin y) (K := R.arctan) (GK := R.atanF) (MF := M) (B := 1) (R.cos_hasDerivR M) hA
    (fun h => R.cos_respects h) hKb (fun y _ => R.abs_neg_mq (R.abs_sin_qn y)) (fun x _ => R.atanF_bound x) hM
  have dt := R.HasDerivOnR.mul (F1 := fun t => t) (G1 := fun _ => R.ofQ 1) (B := 2 * M + 1) (R.HasDerivOnR.id M (fun _ => 0)) dc
    (fun x h hx hh => R.le_mq (R.abs_add_mq hx hh) (Nat.le_succ _)) (fun x _ => R.le_mq (R.abs_cos_qn _) (Nat.le_add_left 1 _))
    (fun x _ => R.le_mq R.abs_one_qn (Nat.le_add_left 1 _))
    (fun x _ => R.le_mq (R.abs_mul_qn (R.abs_neg_mq (R.abs_sin_qn _)) (R.atanF_bound x)) (Nat.le_add_left 1 _))
  exact ⟨_, R.HasDerivOnR.add ds (R.HasDerivOnR.neg dt)⟩

/-- The invariant `W = G² · atanF` has derivative `0`. -/
theorem R.atanW_alg (s c F t : R) :
    R.Eqv ((R.ofQ (qn 2) * (s + -(t * c)) * F * c) * ((R.ofQ 1 + t * t) * F + -R.ofQ 1))
      (((c * F + -(R.ofQ 1 * c + t * (-s * F))) * (s + -(t * c)) + (s + -(t * c)) * (c * F + -(R.ofQ 1 * c + t * (-s * F)))) * F +
        ((s + -(t * c)) * (s + -(t * c))) * (-(R.ofQ (qn 2) * t) * (F * F))) :=
  RE.eqv [s, c, F, t]
    (e1 := .mul (.mul (.mul (.mul (.const (qn 2)) (.add (.var 0) (.neg (.mul (.var 3) (.var 1))))) (.var 2)) (.var 1))
      (.add (.mul (.add (.const 1) (.mul (.var 3) (.var 3))) (.var 2)) (.neg (.const 1))))
    (e2 := .add (.mul (.add (.mul (.add (.mul (.var 1) (.var 2)) (.neg (.add (.mul (.const 1) (.var 1)) (.mul (.var 3) (.mul (.neg (.var 0)) (.var 2))))))
        (.add (.var 0) (.neg (.mul (.var 3) (.var 1)))))
        (.mul (.add (.var 0) (.neg (.mul (.var 3) (.var 1))))
          (.add (.mul (.var 1) (.var 2)) (.neg (.add (.mul (.const 1) (.var 1)) (.mul (.var 3) (.mul (.neg (.var 0)) (.var 2))))))))
        (.var 2))
      (.mul (.mul (.add (.var 0) (.neg (.mul (.var 3) (.var 1)))) (.add (.var 0) (.neg (.mul (.var 3) (.var 1)))))
        (.mul (.neg (.mul (.const (qn 2)) (.var 3))) (.mul (.var 2) (.var 2))))) fun v => by
    show Q.Eqv (qn 2 * (v 0 + -(v 3 * v 1)) * v 2 * v 1 * ((1 + v 3 * v 3) * v 2 + -1))
      (((v 1 * v 2 + -(1 * v 1 + v 3 * (-v 0 * v 2))) * (v 0 + -(v 3 * v 1)) + (v 0 + -(v 3 * v 1)) * (v 1 * v 2 + -(1 * v 1 + v 3 * (-v 0 * v 2)))) * v 2 +
        (v 0 + -(v 3 * v 1)) * (v 0 + -(v 3 * v 1)) * (-(qn 2 * v 3) * (v 2 * v 2)))
    generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; generalize v 3 = d; pring

theorem R.atanW_deriv_zero (t : R) :
    R.Eqv ((R.atanG' t * R.atanG t + R.atanG t * R.atanG' t) * R.atanF t + (R.atanG t * R.atanG t) * (-(R.ofQ (qn 2) * t) * (R.atanF t * R.atanF t)))
      (R.ofQ 0) := by
  refine R.eqv_trans (R.eqv_symm (R.atanW_alg (R.sin (R.arctan t)) (R.cos (R.arctan t)) (R.atanF t) t)) ?_
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.add_respects (R.one_add_sq_mul_atanF t) (R.eqv_refl _))) ?_
  exact RE.eqv [R.ofQ (qn 2) * (R.sin (R.arctan t) + -(t * R.cos (R.arctan t))) * R.atanF t * R.cos (R.arctan t)]
    (e1 := .mul (.var 0) (.add (.const 1) (.neg (.const 1)))) (e2 := .const 0) fun v => by
      show Q.Eqv (v 0 * (1 + -1)) 0
      generalize v 0 = a; pring

theorem R.sin_arctan_on {M : Nat} (hM : 1 ≤ M) {y : R} (hy : R.Le (R.abs y) (R.ofQ (qn M))) :
    R.Eqv (R.sin (R.arctan y)) (y * R.cos (R.arctan y)) := by
  obtain ⟨ωG, dG⟩ := R.atanG_hasDeriv hM
  have bG2 : ∀ x h, R.Le (R.abs x) (R.ofQ (qn M)) → R.Le (R.abs h) (R.ofQ (qn M)) → R.Le (R.abs (R.atanG (x + h))) (R.ofQ (qn (1 + 2 * M * 1))) :=
    fun x h hx hh => R.atanG_bound (R.abs_add_mq hx hh)
  have hMM : 1 + M * 1 ≤ 1 + 2 * M * 1 := Nat.add_le_add_left (Nat.mul_le_mul_right 1 (nle_two_mul M)) 1
  have bG1 : ∀ x, R.Le (R.abs x) (R.ofQ (qn M)) → R.Le (R.abs (R.atanG x)) (R.ofQ (qn (1 + 2 * M * 1))) :=
    fun x hx => R.le_mq (R.atanG_bound hx) hMM
  have dGG := R.HasDerivOnR.mul (B := (1 + 2 * M * 1) + (1 * 1 + (1 * 1 + M * (1 * 1)))) dG dG
    (fun x h hx hh => R.le_mq (bG2 x h hx hh) (Nat.le_add_right _ _)) (fun x hx => R.le_mq (bG1 x hx) (Nat.le_add_right _ _))
    (fun x hx => R.le_mq (R.atanG'_bound hx) (Nat.le_add_left _ _)) (fun x hx => R.le_mq (R.atanG'_bound hx) (Nat.le_add_left _ _))
  have dF := R.atanF_hasDeriv M
  have bW1 : ∀ x h, R.Le (R.abs x) (R.ofQ (qn M)) → R.Le (R.abs h) (R.ofQ (qn M)) →
      R.Le (R.abs (R.atanG (x + h) * R.atanG (x + h))) (R.ofQ (qn ((1 + 2 * M * 1) * (1 + 2 * M * 1)))) :=
    fun x h hx hh => R.abs_mul_qn (bG2 x h hx hh) (bG2 x h hx hh)
  have bW3 : ∀ x, R.Le (R.abs x) (R.ofQ (qn M)) → R.Le (R.abs (R.atanG' x * R.atanG x + R.atanG x * R.atanG' x))
      (R.ofQ (qn ((1 * 1 + (1 * 1 + M * (1 * 1))) * (1 + 2 * M * 1) + (1 + 2 * M * 1) * (1 * 1 + (1 * 1 + M * (1 * 1)))))) :=
    fun x hx => R.abs_add_qn (R.abs_mul_qn (R.atanG'_bound hx) (bG1 x hx)) (R.abs_mul_qn (bG1 x hx) (R.atanG'_bound hx))
  have bW4 : ∀ x, R.Le (R.abs x) (R.ofQ (qn M)) → R.Le (R.abs (-(R.ofQ (qn 2) * x) * (R.atanF x * R.atanF x))) (R.ofQ (qn (2 * M * (1 * 1)))) :=
    fun x hx => R.abs_mul_qn (R.abs_neg_mq (R.abs_mul_qn (R.abs_ofQ_le (Q.le_of_eqv (Q.abs_of_nonneg (Q.ofNat_nonneg 2)))) hx))
      (R.abs_mul_qn (R.atanF_bound x) (R.atanF_bound x))
  generalize ((1 + 2 * M * 1) * (1 + 2 * M * 1)) = b1 at bW1
  generalize ((1 * 1 + (1 * 1 + M * (1 * 1))) * (1 + 2 * M * 1) + (1 + 2 * M * 1) * (1 * 1 + (1 * 1 + M * (1 * 1)))) = b3 at bW3
  generalize 2 * M * (1 * 1) = b4 at bW4
  have dW := R.HasDerivOnR.mul (B := b1 + 1 + b3 + b4) dGG dF
    (fun x h hx hh => R.le_mq (bW1 x h hx hh) (Nat.le_trans (Nat.le_add_right b1 1) (Nat.le_trans (Nat.le_add_right _ b3) (Nat.le_add_right _ b4))))
    (fun x _ => R.le_mq (R.atanF_bound x) (Nat.le_trans (Nat.le_add_left 1 b1) (Nat.le_trans (Nat.le_add_right _ b3) (Nat.le_add_right _ b4))))
    (fun x hx => R.le_mq (bW3 x hx) (Nat.le_trans (Nat.le_add_left b3 (b1 + 1)) (Nat.le_add_right _ b4)))
    (fun x hx => R.le_mq (bW4 x hx) (Nat.le_add_left b4 _))
  have D := R.HasDerivOnR.congr dW fun t => R.atanW_deriv_zero t
  have c := R.const_of_deriv_zero (F := fun t => R.atanG t * R.atanG t * R.atanF t) D
    (fun h => R.mul_respects (R.mul_respects (R.atanG_respects h) (R.atanG_respects h)) (R.atanF_respects h)) hM (R.abs_zero_le M) hy
  have z0 : R.Eqv (R.atanG (R.ofQ 0) * R.atanG (R.ofQ 0) * R.atanF (R.ofQ 0)) (R.ofQ 0) :=
    R.eqv_trans (R.mul_respects (R.mul_respects R.atanG_zero R.atanG_zero) (R.eqv_refl _))
      (RE.eqv [R.atanF (R.ofQ 0)] (e1 := .mul (.mul (.const 0) (.const 0)) (.var 0)) (e2 := .const 0) fun v => by
        show Q.Eqv (0 * 0 * v 0) 0
        generalize v 0 = a; pring)
  have hW : R.Eqv (R.atanG y * R.atanG y * R.atanF y) (R.ofQ 0) := R.eqv_trans c z0
  have e1 := R.one_add_sq_mul_atanF y
  have hsq : R.Eqv (R.atanG y * R.atanG y) (R.ofQ 0) := by
    generalize R.atanG y = g at hW ⊢
    generalize R.atanF y = F at hW e1
    refine R.eqv_trans (RE.eqv [g] (e1 := .mul (.var 0) (.var 0)) (e2 := .mul (.mul (.var 0) (.var 0)) (.const 1)) fun v => by
      show Q.Eqv (v 0 * v 0) (v 0 * v 0 * 1)
      generalize v 0 = a; pring) (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_symm e1)) ?_)
    refine R.eqv_trans (RE.eqv [g, F, y] (e1 := .mul (.mul (.var 0) (.var 0)) (.mul (.add (.const 1) (.mul (.var 2) (.var 2))) (.var 1)))
      (e2 := .mul (.mul (.mul (.var 0) (.var 0)) (.var 1)) (.add (.const 1) (.mul (.var 2) (.var 2)))) fun v => by
        show Q.Eqv (v 0 * v 0 * ((1 + v 2 * v 2) * v 1)) (v 0 * v 0 * v 1 * (1 + v 2 * v 2))
        generalize v 0 = a; generalize v 1 = b; generalize v 2 = d; pring) ?_
    show R.Eqv (g * g * F * (R.ofQ 1 + y * y)) (R.ofQ 0)
    exact R.eqv_trans (R.mul_respects hW (R.eqv_refl _)) (RE.eqv [y] (e1 := .mul (.const 0) (.add (.const 1) (.mul (.var 0) (.var 0))))
      (e2 := .const 0) fun v => by
        show Q.Eqv (0 * (1 + v 0 * v 0)) 0
        generalize v 0 = a; pring)
  have g0 := C.R.eqv_zero_of_sq (R.le_of_eqv hsq)
  have e2 : R.Eqv (R.sin (R.arctan y)) (R.atanG y + y * R.cos (R.arctan y)) :=
    RE.eqv [R.sin (R.arctan y), y * R.cos (R.arctan y)] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) fun v => by
      show Q.Eqv (v 0) (v 0 + -v 1 + v 1)
      generalize v 0 = a; generalize v 1 = b; pring
  exact R.eqv_trans e2 (R.eqv_trans (R.add_respects g0 (R.eqv_refl _)) (RE.eqv [y * R.cos (R.arctan y)]
    (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) fun v => by
      show Q.Eqv (0 + v 0) (v 0)
      generalize v 0 = a; pring))

/-- **`sin (arctan y) = y cos (arctan y)`.** -/
theorem R.sin_arctan (y : R) : R.Eqv (R.sin (R.arctan y)) (y * R.cos (R.arctan y)) :=
  R.sin_arctan_on (Nat.le_add_left 1 _) (R.abs_le_bound1 y)

/-! ### Positivity tools -/

/-- A positive bound gives `x ≥ 0`. -/
theorem R.PosBound.nonneg {x : R} (hx : R.PosBound x) : R.Le (R.ofQ 0) x :=
  R.le_trans (R.ofQ_le (Q.invSucc_nonneg _)) (R.le_of_posBound hx)

/-- A positive bound gives `x ≥ 1/(c+1)`. -/
theorem R.PosBound.ge {x : R} (hx : R.PosBound x) : R.Le (R.ofQ (invSucc hx.c)) x := R.le_of_posBound hx

theorem R.nonneg_of_mul_pos {d w : R} (hw : R.PosBound w) (hdw : R.Le (R.ofQ 0) (d * w)) : R.Le (R.ofQ 0) d := by
  have p := R.mul_nonneg hdw (C.R.inv_nonneg hw)
  refine R.le_of_le_of_eqv p ?_
  refine R.eqv_trans (RE.eqv [d, w, R.inv w hw] (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 0) (.mul (.var 1) (.var 2)))
    fun v => by
      show Q.Eqv (v 0 * v 1 * v 2) (v 0 * (v 1 * v 2))
      generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; pring) ?_
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_inv w hw)) ?_
  exact RE.eqv [d] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by
    show Q.Eqv (v 0 * 1) (v 0)
    generalize v 0 = a; pring

/-- **`x ≥ 0` and `x² ≥ ε²` give `x ≥ ε`** (`ε = 1/(e+1)`). -/
theorem R.ge_of_sq {x : R} {e : Nat} (hx : R.Le (R.ofQ 0) x) (hsq : R.Le (R.ofQ (invSucc e * invSucc e)) (x * x)) :
    R.Le (R.ofQ (invSucc e)) x := by
  have z : R.Eqv (R.ofQ (invSucc e)) (R.ofQ 0 + R.ofQ (invSucc e)) := RE.eqv [] (e1 := .const (invSucc e))
    (e2 := .add (.const 0) (.const (invSucc e))) fun _ => show Q.Eqv (invSucc e) (0 + invSucc e) by generalize invSucc e = i; pring
  have hw : R.Le (R.ofQ (invSucc e)) (x + R.ofQ (invSucc e)) := R.le_of_eqv_of_le z (R.add_le_add hx (R.le_refl _))
  have dw : R.Le (R.ofQ 0) ((x + -R.ofQ (invSucc e)) * (x + R.ofQ (invSucc e))) :=
    R.le_of_le_of_eqv (R.sub_nonneg hsq) (RE.eqv [x] (e1 := .add (.mul (.var 0) (.var 0)) (.neg (.const (invSucc e * invSucc e))))
      (e2 := .mul (.add (.var 0) (.neg (.const (invSucc e)))) (.add (.var 0) (.const (invSucc e)))) fun v => by
        show Q.Eqv (v 0 * v 0 + -(invSucc e * invSucc e)) ((v 0 + -invSucc e) * (v 0 + invSucc e))
        generalize v 0 = a; generalize invSucc e = i; pring)
  have d0 := R.nonneg_of_mul_pos (R.posBound_of_ge e hw) dw
  exact R.le_of_eqv_of_le z (R.le_of_le_of_eqv (R.add_le_add d0 (R.le_refl _)) (RE.eqv [x]
    (e1 := .add (.add (.var 0) (.neg (.const (invSucc e)))) (.const (invSucc e))) (e2 := .var 0) fun v => by
      show Q.Eqv (v 0 + -invSucc e + invSucc e) (v 0)
      generalize v 0 = a; generalize invSucc e = i; pring))

/-- **Square roots are unique**: `u ≥ ε`, `v ≥ 0`, `u² = v²` give `u = v`. -/
theorem R.eqv_of_sq_eqv {u v : R} {e : Nat} (hu : R.Le (R.ofQ (invSucc e)) u) (hv : R.Le (R.ofQ 0) v) (h : R.Eqv (u * u) (v * v)) :
    R.Eqv u v := by
  have huv : R.Le (R.ofQ (invSucc e)) (R.abs (u + v)) :=
    R.le_trans (R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (invSucc e)) (e2 := .add (.const (invSucc e)) (.const 0)) fun _ =>
      show Q.Eqv (invSucc e) (invSucc e + 0) by generalize invSucc e = i; pring) (R.add_le_add hu hv)) (R.le_abs_self' _)
  have p := R.mul_le_mul_right_r huv (R.abs_nonneg (u + -v))
  have z : R.Eqv (R.abs (u + v) * R.abs (u + -v)) (R.ofQ 0) :=
    R.eqv_trans (R.eqv_symm (R.abs_mul_eqv _ _)) (R.eqv_trans (R.abs_respects (R.eqv_trans (RE.eqv [u, v]
      (e1 := .mul (.add (.var 0) (.var 1)) (.add (.var 0) (.neg (.var 1)))) (e2 := .add (.mul (.var 0) (.var 0)) (.neg (.mul (.var 1) (.var 1))))
      fun w => by
        show Q.Eqv ((w 0 + w 1) * (w 0 + -w 1)) (w 0 * w 0 + -(w 1 * w 1))
        generalize w 0 = a; generalize w 1 = b; pring) (R.eqv_trans (R.add_respects h (R.eqv_refl _)) (R.sub_self_eqv _)))) R.abs_zero_eqv)
  have q := R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg (e + 1))) (R.le_of_le_of_eqv p z)
  have a0 : R.Le (R.abs (u + -v)) (R.ofQ 0) :=
    R.le_of_eqv_of_le (RE.eqv [R.abs (u + -v)] (e1 := .var 0) (e2 := .mul (.const (qn (e + 1))) (.mul (.const (invSucc e)) (.var 0)))
      fun w => by
        show Q.Eqv (w 0) (qn (e + 1) * (invSucc e * w 0))
        generalize w 0 = a; pring)
      (R.le_of_le_of_eqv q (RE.eqv [] (e1 := .mul (.const (qn (e + 1))) (.const 0)) (e2 := .const 0) fun _ =>
        show Q.Eqv (qn (e + 1) * 0) 0 by pring))
  exact R.eqv_of_abs_sub_le_zero a0

/-- The number of steps for persistence: `N = L M (2e + 2)`. -/
def perN (L M e : Nat) : Nat := L * M * (2 * e + 2)

/-- **Persistence**: `|c'| ≤ L` on `[−M, M]`, `c 0 ≥ ε` and `c² ≥ ε²` there give `c ≥ ε` on `[−M, M]`. -/
theorem R.persist {c c' : R → R} {M : Nat} {ω : Nat → Nat} (hD : R.HasDerivOnR c c' M ω)
    (hcr : ∀ {u v : R}, R.Eqv u v → R.Eqv (c u) (c v)) (hM : 1 ≤ M) {L e : Nat}
    (hc' : ∀ t, R.Le (R.abs t) (R.ofQ (qn M)) → R.Le (R.abs (c' t)) (R.ofQ (qn L)))
    (hsq : ∀ t, R.Le (R.abs t) (R.ofQ (qn M)) → R.Le (R.ofQ (invSucc e * invSucc e)) (c t * c t))
    (h0 : R.Le (R.ofQ (invSucc e)) (c (R.ofQ 0))) {y : R} (hy : R.Le (R.abs y) (R.ofQ (qn M))) :
    R.Le (R.ofQ (invSucc e)) (c y) := by
  have hx0 := R.abs_zero_le M
  have hstep : R.Le (R.ofQ (qn L) * R.abs (R.mvStep (R.ofQ 0) y (perN L M e))) (R.ofQ (invSucc (2 * e + 1))) := by
    have hs : R.Le (R.abs (R.mvStep (R.ofQ 0) y (perN L M e))) (R.ofQ (invSucc (perN L M e)) * R.ofQ (qn M)) :=
      R.abs_ofQ_mul_le (Q.invSucc_nonneg _) (R.le_of_eqv_of_le (R.abs_respects (RE.eqv [y] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0)
        fun v => by
          show Q.Eqv (v 0 + -0) (v 0)
          generalize v 0 = a; pring)) hy)
    refine R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) hs) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (qn L)) (.mul (.const (invSucc (perN L M e))) (.const (qn M)))) (e2 := .const (qn (L * M) * invSucc (perN L M e))) fun _ => by
        show Q.Eqv (qn L * (invSucc (perN L M e) * qn M)) (qn (L * M) * invSucc (perN L M e))
        generalize invSucc (perN L M e) = i; pring))
      (R.ofQ_le (Q.ofNat_mul_invSucc_le (Nat.le_succ _))))
  have claim : ∀ i, i ≤ perN L M e + 1 → R.Le (R.ofQ (invSucc e)) (c (R.mvPt (R.ofQ 0) y (perN L M e) i)) := by
    intro i
    induction i with
    | zero => exact fun _ => R.le_of_le_of_eqv h0 (hcr (R.eqv_symm (R.mvPt_zero _ _ _)))
    | succ i ih =>
      intro hi
      have hi' : i ≤ perN L M e + 1 := Nat.le_trans (Nat.le_succ i) hi
      have hp := R.mvPt_bound hx0 hy (N := perN L M e) (i := i) hi'
      have hp' := R.mvPt_bound hx0 hy (N := perN L M e) (i := i + 1) hi
      have lip := R.mean_value_le hD hcr (B := qn L) hc' (Q.ofNat_nonneg _) hM hp hp'
      have d : R.Eqv (R.abs (R.mvPt (R.ofQ 0) y (perN L M e) (i + 1) + -R.mvPt (R.ofQ 0) y (perN L M e) i))
          (R.abs (R.mvStep (R.ofQ 0) y (perN L M e))) :=
        R.abs_respects (R.eqv_trans (R.add_respects (R.mvPt_succ _ _ _ i) (R.eqv_refl _))
          (RE.eqv [R.mvPt (R.ofQ 0) y (perN L M e) i, R.mvStep (R.ofQ 0) y (perN L M e)] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 0)))
            (e2 := .var 1) fun v => by
              show Q.Eqv (v 0 + v 1 + -v 0) (v 1)
              generalize v 0 = a; generalize v 1 = b; pring))
      have g := R.ge_of_abs_add' (R.le_trans lip (R.le_trans (R.le_of_eqv (R.mul_respects (R.eqv_refl _) d)) hstep))
      have prev := ih hi'
      have hs2 := hsq _ hp'
      generalize c (R.mvPt (R.ofQ 0) y (perN L M e) (i + 1)) = X at g hs2 ⊢
      generalize c (R.mvPt (R.ofQ 0) y (perN L M e) i) = Y at g prev
      have k : R.Le (R.ofQ (invSucc (2 * e + 1))) X :=
        R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (invSucc (2 * e + 1))) (e2 := .add (.const (invSucc e)) (.neg (.const (invSucc (2 * e + 1)))))
          fun _ => show Q.Eqv (invSucc (2 * e + 1)) (invSucc e + -invSucc (2 * e + 1)) by pring)
          (R.le_trans (R.add_le_add (R.le_trans prev g) (R.le_refl _)) (R.le_of_eqv (RE.eqv [X]
            (e1 := .add (.add (.var 0) (.const (invSucc (2 * e + 1)))) (.neg (.const (invSucc (2 * e + 1))))) (e2 := .var 0) fun v => by
              show Q.Eqv (v 0 + invSucc (2 * e + 1) + -invSucc (2 * e + 1)) (v 0)
              generalize v 0 = a; generalize invSucc (2 * e + 1) = j; pring)))
      exact R.ge_of_sq (R.le_trans (R.ofQ_le (Q.invSucc_nonneg _)) k) hs2
  exact R.le_of_le_of_eqv (claim _ (Nat.le_refl _)) (hcr (R.mvPt_last _ _ _))

/-! ### `cos (arctan t) > 0` -/

/-- **`cos² (arctan t) (1 + t²) = 1`.** -/
theorem R.cos_arctan_sq (t : R) : R.Eqv (R.cos (R.arctan t) * R.cos (R.arctan t) * (R.ofQ 1 + t * t)) (R.ofQ 1) := by
  have sc := R.sin_arctan t
  have py := R.cos_sq_add_sin_sq (R.arctan t)
  generalize R.sin (R.arctan t) = sn at sc py
  generalize R.cos (R.arctan t) = c at sc py ⊢
  refine R.eqv_trans (RE.eqv [c, t] (e1 := .mul (.mul (.var 0) (.var 0)) (.add (.const 1) (.mul (.var 1) (.var 1))))
    (e2 := .add (.mul (.var 0) (.var 0)) (.mul (.mul (.var 1) (.var 0)) (.mul (.var 1) (.var 0)))) fun v => by
      show Q.Eqv (v 0 * v 0 * (1 + v 1 * v 1)) (v 0 * v 0 + v 1 * v 0 * (v 1 * v 0))
      generalize v 0 = a; generalize v 1 = b; pring) ?_
  show R.Eqv (c * c + t * c * (t * c)) (R.ofQ 1)
  exact R.eqv_trans (R.add_respects (R.eqv_refl _) (R.mul_respects (R.eqv_symm sc) (R.eqv_symm sc))) py

theorem R.cos_arctan_hasDeriv {M : Nat} (hM : 1 ≤ M) :
    ∃ ω, R.HasDerivOnR (fun t => R.cos (R.arctan t)) (fun t => (fun y => -R.sin y) (R.arctan t) * R.atanF t) M ω := by
  obtain ⟨ωA, hA⟩ := R.arctan_hasDeriv hM
  exact ⟨_, R.HasDerivOnR.comp (F := R.cos) (G := fun y => -R.sin y) (K := R.arctan) (GK := R.atanF) (MF := M) (B := 1) (R.cos_hasDerivR M) hA
    (fun h => R.cos_respects h) (fun _ h => R.abs_arctan_mq hM h) (fun y _ => R.abs_neg_mq (R.abs_sin_qn y)) (fun x _ => R.atanF_bound x) hM⟩

theorem R.cos_arctan_sq_ge {M : Nat} {t : R} (ht : R.Le (R.abs t) (R.ofQ (qn M))) :
    R.Le (R.ofQ (invSucc M * invSucc M)) (R.cos (R.arctan t) * R.cos (R.arctan t)) := by
  have one := R.cos_arctan_sq t
  have hN : 1 + M * M ≤ (M + 1) * (M + 1) := by
    have e : (M + 1) * (M + 1) = (1 + M * M) + 2 * M := by nring
    rw [e]; exact Nat.le_add_right _ _
  have tt : R.Le (R.ofQ 1 + t * t) (R.ofQ (qn ((M + 1) * (M + 1)))) :=
    R.le_trans (R.add_le_add (R.le_refl _) (R.le_trans (R.le_abs_self' _) (R.abs_mul_qn ht ht))) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const 1) (.const (qn (M * M)))) (e2 := .const (qn (1 + M * M))) fun _ =>
        show Q.Eqv (1 + qn (M * M)) (qn (1 + M * M)) by pring)) (R.ofQ_le (Q.ofZ_le (Z.ofNat_le hN))))
  have cc := R.sq_nonneg (R.cos (R.arctan t))
  generalize R.cos (R.arctan t) * R.cos (R.arctan t) = C at one cc ⊢
  have p : R.Le (R.ofQ 1) (R.ofQ (qn ((M + 1) * (M + 1))) * C) :=
    R.le_of_eqv_of_le (R.eqv_trans (R.eqv_symm one) (R.mul_comm _ _)) (R.mul_le_mul_right_r tt cc)
  refine R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (invSucc M * invSucc M)) (e2 := .mul (.const (invSucc M * invSucc M)) (.const 1))
    fun _ => show Q.Eqv (invSucc M * invSucc M) (invSucc M * invSucc M * 1) by generalize invSucc M = i; pring)
    (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.mul_nonneg (Q.invSucc_nonneg _) (Q.invSucc_nonneg _))) p) (R.le_of_eqv ?_))
  exact RE.eqv [C] (e1 := .mul (.const (invSucc M * invSucc M)) (.mul (.const (qn ((M + 1) * (M + 1)))) (.var 0))) (e2 := .var 0) fun v => by
    show Q.Eqv (invSucc M * invSucc M * (qn ((M + 1) * (M + 1)) * v 0)) (v 0)
    generalize v 0 = a; pring

/-- **`cos (arctan t) ≥ 1/(M+1)`** on `[−M, M]`. -/
theorem R.cos_arctan_ge_on {M : Nat} (hM : 1 ≤ M) {y : R} (hy : R.Le (R.abs y) (R.ofQ (qn M))) :
    R.Le (R.ofQ (invSucc M)) (R.cos (R.arctan y)) := by
  obtain ⟨ω, hC⟩ := R.cos_arctan_hasDeriv hM
  refine R.persist hC (fun h => R.cos_respects (R.arctan_respects h)) hM (L := 1 * 1)
    (fun t _ => R.abs_mul_qn (R.abs_neg_mq (R.abs_sin_qn _)) (R.atanF_bound t)) (fun t ht => R.cos_arctan_sq_ge ht) ?_ hy
  exact R.le_of_le_of_eqv (R.ofQ_le (Q.invSucc_le_one M)) (R.eqv_symm (R.eqv_trans (R.cos_respects R.arctan_zero) R.cos_zero))

/-- **`cos (arctan t) > 0`**, with the witness `1/(bound t + 2)`. -/
theorem R.cos_arctan_ge (y : R) : R.Le (R.ofQ (invSucc (R.bound y + 1))) (R.cos (R.arctan y)) :=
  R.cos_arctan_ge_on (Nat.le_add_left 1 _) (R.abs_le_bound1 y)

/-! ### Oddness and small bounds -/

theorem R.atanF_neg (t : R) : R.Eqv (R.atanF (-t)) (R.atanF t) :=
  R.eqv_of_abs_sub_le_zero (R.le_trans (R.atanF_lip (-t) t) (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _)
    (R.eqv_trans (R.abs_respects (RE.eqv [t] (e1 := .add (.mul (.neg (.var 0)) (.neg (.var 0))) (.neg (.mul (.var 0) (.var 0))))
      (e2 := .const 0) fun v => by
        show Q.Eqv (-v 0 * -v 0 + -(v 0 * v 0)) 0
        generalize v 0 = a; pring)) R.abs_zero_eqv))
    (RE.eqv [] (e1 := .mul (.const (qn 1)) (.const 0)) (e2 := .const 0) fun _ => show Q.Eqv (qn 1 * 0) 0 by decide))))

/-- **`arctan` is odd.** -/
theorem R.arctan_neg {M : Nat} (hM : 1 ≤ M) {x : R} (hx : R.Le (R.abs x) (R.ofQ (qn M))) : R.Eqv (R.arctan (-x)) (-R.arctan x) := by
  obtain ⟨ω, hD⟩ := R.arctan_hasDeriv hM
  have hN := R.HasDerivOnR.comp_neg hD (fun h => R.arctan_respects h)
  have hA := R.HasDerivOnR.add hN hD
  have D : R.HasDerivOnR (fun t => R.arctan (-t) + R.arctan t) (fun _ => R.ofQ 0) M _ :=
    R.HasDerivOnR.congr hA fun t => R.eqv_trans (R.add_respects (R.neg_respects (R.atanF_neg t)) (R.eqv_refl _))
      (RE.eqv [R.atanF t] (e1 := .add (.neg (.var 0)) (.var 0)) (e2 := .const 0) fun v => by
        show Q.Eqv (-v 0 + v 0) 0
        generalize v 0 = a; pring)
  have c : R.Eqv (R.arctan (-x) + R.arctan x) (R.arctan (-R.ofQ 0) + R.arctan (R.ofQ 0)) :=
    R.const_of_deriv_zero (F := fun t => R.arctan (-t) + R.arctan t) D
      (fun h => R.add_respects (R.arctan_respects (R.neg_respects h)) (R.arctan_respects h)) hM (R.abs_zero_le M) hx
  have n0 : R.Eqv (-R.ofQ 0) (R.ofQ 0) := RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun _ => show Q.Eqv (-0) 0 by decide
  have z : R.Eqv (R.arctan (-R.ofQ 0) + R.arctan (R.ofQ 0)) (R.ofQ 0) :=
    R.eqv_trans (R.add_respects (R.eqv_trans (R.arctan_respects n0) R.arctan_zero) R.arctan_zero) (RE.eqv []
      (e1 := .add (.const 0) (.const 0)) (e2 := .const 0) fun _ => show Q.Eqv (0 + 0) 0 by decide)
  have s0 : R.Eqv (R.arctan (-x) + R.arctan x) (R.ofQ 0) := R.eqv_trans c z
  generalize R.arctan (-x) = A at s0 ⊢
  generalize R.arctan x = B at s0 ⊢
  exact R.eqv_trans (RE.eqv [A, B] (e1 := .var 0) (e2 := .add (.add (.var 0) (.var 1)) (.neg (.var 1))) fun v => by
      show Q.Eqv (v 0) (v 0 + v 1 + -v 1)
      generalize v 0 = a; generalize v 1 = b; pring)
    (R.eqv_trans (R.add_respects s0 (R.eqv_refl _)) (RE.eqv [B] (e1 := .add (.const 0) (.neg (.var 0))) (e2 := .neg (.var 0)) fun v => by
      show Q.Eqv (0 + -v 0) (-v 0)
      generalize v 0 = a; pring))

theorem one_le_Cbd (M : Nat) : 1 ≤ Cbd M := Nat.le_add_left 1 _

theorem R.abs_sin_le {M : Nat} {y : R} (_hy : R.Le (R.abs y) (R.ofQ (qn M))) : R.Le (R.abs (R.sin y)) (R.ofQ (qn (Cbd (M + 2)))) :=
  R.le_mq (R.abs_sin_qn y) (one_le_Cbd _)

theorem R.abs_cos_le {M : Nat} {y : R} (_hy : R.Le (R.abs y) (R.ofQ (qn M))) : R.Le (R.abs (R.cos y)) (R.ofQ (qn (Cbd (M + 2)))) :=
  R.le_mq (R.abs_cos_qn y) (one_le_Cbd _)

theorem R.abs_mul_mq {a b : R} {A B : Nat} (ha : R.Le (R.abs a) (R.ofQ (qn A))) (hb : R.Le (R.abs b) (R.ofQ (qn B))) :
    R.Le (R.abs (a * b)) (R.ofQ (qn (A * B))) := R.abs_mul_qn ha hb

theorem R.arctan_one_le : R.Le (R.arctan (R.ofQ 1)) (R.ofQ 1) :=
  R.le_trans (R.le_abs_self' _) (R.le_trans (R.abs_arctan_le (M := 1) (Nat.le_refl 1) R.abs_one_qn) (R.abs_ofQ_le (by decide)))

end TDLean.PureReal
