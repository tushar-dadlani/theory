import TDLean.Millennium.BSDRVZK1
import TDLean.Constructive.CxIntegral
import TDLean.Constructive.TaylorLeft

/-!
# Route T, M1, piece (b2), part 2: the substitution `v = α e^{u/2} − β e^{−u/2}`, choice-free

For reals `α, β` and `u ∈ [−M, M]`, with `e_± = e^{±u/2}`:

* `v = α e₊ − β e₋` and `w = α e₊ + β e₋` have `v' = w/2`, `w' = v/2` (`rkv_deriv`, `rkw_deriv`);
* `v² = α² eᵘ − 2αβ + β² e^{−u}`, `w² = α² eᵘ + 2αβ + β² e^{−u}`, so with `c = 2παβ` and
  `E(u) = e^{−π(α² eᵘ + β² e^{−u})}`:  `e^{−c} e^{−πv²} = E = e^{c} e^{−πw²}` (`rk_cG_v`, `rk_cG_w`);
* hence **`e^{−c} e^{−πv²} w/2 − e^{c} e^{−πw²} v/2 = β e^{−u/2} E(u) = β f(u)`** (`rk_comb`), with the
  integrand `f(u) = e^{−u/2 − π(α² eᵘ + β² e^{−u})}` (`rkf`);
* `(Φ ∘ v)' = e^{−πv²} w/2` and `(Φ ∘ w)' = e^{−πw²} v/2` (chain rule, `rkPhiv_deriv`), and the fundamental
  theorem of calculus gives, for every uniform-continuity witness of `f` on `[−M, M]`,
  **`β ∫_{−M}^{M} f = e^{−c} (Φ(v(M)) − Φ(v(−M))) − e^{c} (Φ(w(M)) − Φ(w(−M)))`** (`rk_int_eq`).

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.RVZ

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false

/-! ## 1. Bounds -/

theorem rkb_mul {a b : R} {A B : Nat} (ha : R.Le (R.abs a) (R.ofQ (mq A))) (hb : R.Le (R.abs b) (R.ofQ (mq B))) :
    R.Le (R.abs (a * b)) (R.ofQ (mq (A * B))) :=
  R.le_trans (R.abs_mul_le_of (ofInt_nonneg _) ha) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hb)
    (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq A)) (.const (mq B))) (e2 := .const (mq (A * B))) fun v => by qringc)))

theorem rkb_add {a b : R} {A B : Nat} (ha : R.Le (R.abs a) (R.ofQ (mq A))) (hb : R.Le (R.abs b) (R.ofQ (mq B))) :
    R.Le (R.abs (a + b)) (R.ofQ (mq (A + B))) :=
  R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add ha hb)
    (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq A)) (.const (mq B))) (e2 := .const (mq (A + B))) fun v => by qringc)))

theorem rkb_neg {a : R} {A : Nat} (ha : R.Le (R.abs a) (R.ofQ (mq A))) : R.Le (R.abs (-a)) (R.ofQ (mq A)) :=
  R.le_of_eqv_of_le (R.abs_neg_eqv a) ha

theorem rkb_mono {a : R} {A B : Nat} (ha : R.Le (R.abs a) (R.ofQ (mq A))) (h : A ≤ B) : R.Le (R.abs a) (R.ofQ (mq B)) :=
  R.le_trans ha (rk_mqN_le h)

/-- `|1/2| ≤ 1`. -/
theorem rkb_half : R.Le (R.abs (R.ofQ (invSucc 1))) (R.ofQ (mq 1)) :=
  R.abs_ofQ_le (by unfold Q.Le Q.abs mq ofInt invSucc; decide)

theorem rkb_half_mul {x : R} {M : Nat} (hx : R.Le (R.abs x) (R.ofQ (mq M))) :
    R.Le (R.abs (R.ofQ (invSucc 1) * x)) (R.ofQ (mq M)) := by
  have h := rkb_mul rkb_half hx
  rwa [Nat.one_mul] at h

theorem rkb_exp {y : R} {M : Nat} (hy : R.Le (R.abs y) (R.ofQ (mq M))) : R.Le (R.abs (R.exp y)) (R.ofQ (mq (Cbd (M + 2)))) :=
  R.exp_bounded M y hy

/-! ## 2. Derivatives -/

/-- **The chain rule through `exp`**, with an existential modulus. -/
theorem rk_exp_comp {K K' : R → R} {M MF B : Nat} {ω : Nat → Nat} (hK : R.HasDerivOnR K K' M ω)
    (hKb : ∀ x, R.Le (R.abs x) (R.ofQ (mq M)) → R.Le (R.abs (K x)) (R.ofQ (mq MF)))
    (hK'b : ∀ x, R.Le (R.abs x) (R.ofQ (mq M)) → R.Le (R.abs (K' x)) (R.ofQ (mq B))) (hMF : 1 ≤ MF) :
    ∃ ω', R.HasDerivOnR (fun x => R.exp (K x)) (fun x => R.exp (K x) * K' x) M ω' :=
  ⟨_, R.HasDerivOnR.comp (R.exp_hasDerivR MF) hK (fun _ _ h => R.exp_respects h) hKb
    (fun _ hy => rkb_mono (rkb_exp hy) (Nat.le_add_right (Cbd (MF + 2)) B))
    (fun x hx => rkb_mono (hK'b x hx) (Nat.le_add_left B (Cbd (MF + 2)))) hMF⟩

/-- `1/2`. -/
abbrev rkh : R := R.ofQ (invSucc 1)

/-- `e^{u/2}`. -/
def rkep (u : R) : R := R.exp (rkh * u)

/-- `e^{−u/2}`. -/
def rkem (u : R) : R := R.exp (-(rkh * u))

theorem rkep_resp {x y : R} (h : R.Eqv x y) : R.Eqv (rkep x) (rkep y) :=
  R.exp_respects (R.mul_respects (R.eqv_refl _) h)

theorem rkem_resp {x y : R} (h : R.Eqv x y) : R.Eqv (rkem x) (rkem y) :=
  R.exp_respects (R.neg_respects (R.mul_respects (R.eqv_refl _) h))

theorem rkep_bd {M : Nat} {x : R} (hx : R.Le (R.abs x) (R.ofQ (mq M))) : R.Le (R.abs (rkep x)) (R.ofQ (mq (Cbd (M + 2)))) :=
  rkb_exp (rkb_half_mul hx)

theorem rkem_bd {M : Nat} {x : R} (hx : R.Le (R.abs x) (R.ofQ (mq M))) : R.Le (R.abs (rkem x)) (R.ofQ (mq (Cbd (M + 2)))) :=
  rkb_exp (rkb_neg (rkb_half_mul hx))

theorem rkep_deriv {M : Nat} (hM : 1 ≤ M) :
    ∃ ω, R.HasDerivOnR rkep (fun x => rkep x * (rkh * R.ofQ 1)) M ω :=
  rk_exp_comp (K := fun x => rkh * x) (K' := fun _ => rkh * R.ofQ 1) (MF := M) (B := 1)
    (R.HasDerivOnR.const_mul rkh (R.HasDerivOnR.id M (fun k => k)))
    (fun x hx => rkb_half_mul hx) (fun x _ => rkb_half_mul (R.abs_ofQ_le (by unfold Q.Le Q.abs mq ofInt; decide))) hM

theorem rkem_deriv {M : Nat} (hM : 1 ≤ M) :
    ∃ ω, R.HasDerivOnR rkem (fun x => rkem x * -(rkh * R.ofQ 1)) M ω :=
  rk_exp_comp (K := fun x => -(rkh * x)) (K' := fun _ => -(rkh * R.ofQ 1)) (MF := M) (B := 1)
    (R.HasDerivOnR.neg (R.HasDerivOnR.const_mul rkh (R.HasDerivOnR.id M (fun k => k))))
    (fun x hx => rkb_neg (rkb_half_mul hx))
    (fun x _ => rkb_neg (rkb_half_mul (R.abs_ofQ_le (by unfold Q.Le Q.abs mq ofInt; decide)))) hM

/-- `v(u) = α e^{u/2} − β e^{−u/2}`. -/
def rkv (α β : R) (u : R) : R := α * rkep u + -(β * rkem u)

/-- `w(u) = α e^{u/2} + β e^{−u/2}`. -/
def rkw (α β : R) (u : R) : R := α * rkep u + β * rkem u

theorem rkv_resp (α β : R) {x y : R} (h : R.Eqv x y) : R.Eqv (rkv α β x) (rkv α β y) :=
  R.add_respects (R.mul_respects (R.eqv_refl _) (rkep_resp h)) (R.neg_respects (R.mul_respects (R.eqv_refl _) (rkem_resp h)))

theorem rkw_resp (α β : R) {x y : R} (h : R.Eqv x y) : R.Eqv (rkw α β x) (rkw α β y) :=
  R.add_respects (R.mul_respects (R.eqv_refl _) (rkep_resp h)) (R.mul_respects (R.eqv_refl _) (rkem_resp h))

/-- **`v' = w/2`**. -/
theorem rkv_deriv (α β : R) {M : Nat} (hM : 1 ≤ M) :
    ∃ ω, R.HasDerivOnR (rkv α β) (fun x => rkh * rkw α β x) M ω := by
  obtain ⟨_, hp⟩ := rkep_deriv hM
  obtain ⟨_, hm⟩ := rkem_deriv hM
  refine ⟨_, R.HasDerivOnR.congr (R.HasDerivOnR.add (R.HasDerivOnR.const_mul α hp)
    (R.HasDerivOnR.neg (R.HasDerivOnR.const_mul β hm))) fun x => ?_⟩
  exact RE.eqv [α, β, rkep x, rkem x]
    (e1 := .add (.mul (.var 0) (.mul (.var 2) (.mul (.const (invSucc 1)) (.const 1))))
      (.neg (.mul (.var 1) (.mul (.var 3) (.neg (.mul (.const (invSucc 1)) (.const 1)))))))
    (e2 := .mul (.const (invSucc 1)) (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3)))) fun v => by rkq

/-- **`w' = v/2`**. -/
theorem rkw_deriv (α β : R) {M : Nat} (hM : 1 ≤ M) :
    ∃ ω, R.HasDerivOnR (rkw α β) (fun x => rkh * rkv α β x) M ω := by
  obtain ⟨_, hp⟩ := rkep_deriv hM
  obtain ⟨_, hm⟩ := rkem_deriv hM
  refine ⟨_, R.HasDerivOnR.congr (R.HasDerivOnR.add (R.HasDerivOnR.const_mul α hp)
    (R.HasDerivOnR.const_mul β hm)) fun x => ?_⟩
  exact RE.eqv [α, β, rkep x, rkem x]
    (e1 := .add (.mul (.var 0) (.mul (.var 2) (.mul (.const (invSucc 1)) (.const 1))))
      (.mul (.var 1) (.mul (.var 3) (.neg (.mul (.const (invSucc 1)) (.const 1))))))
    (e2 := .mul (.const (invSucc 1)) (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))) fun v => by rkq

/-! ## 3. Bounds on `v`, `w`, and the chain rule through `Φ` -/

/-- `|v|, |w| ≤ 2A·C` on `[−M, M]`, `C = Cbd (M + 2)`. -/
abbrev rkVb (A M : Nat) : Nat := A * Cbd (M + 2) + A * Cbd (M + 2)

/-- The range bound `M_F = 2AC + 1` and the base `K = 2 M_F + 4` of `Φ`. -/
abbrev rkMF (A M : Nat) : Nat := rkVb A M + 1

abbrev rkKc (A M : Nat) : Nat := 2 * rkMF A M + 4

theorem rkG_bdMF (A M : Nat) (y : R) : R.Le (R.abs (rkG y)) (R.ofQ (mq (rkMF A M))) :=
  rkb_mono (rkG_abs_le y) (Nat.succ_le_succ (Nat.zero_le _))

section
variable {α β : R} {A : Nat} (hα : R.Le (R.abs α) (R.ofQ (mq A))) (hβ : R.Le (R.abs β) (R.ofQ (mq A)))
include hα hβ

theorem rkv_bd {M : Nat} {x : R} (hx : R.Le (R.abs x) (R.ofQ (mq M))) : R.Le (R.abs (rkv α β x)) (R.ofQ (mq (rkVb A M))) :=
  rkb_add (rkb_mul hα (rkep_bd hx)) (rkb_neg (rkb_mul hβ (rkem_bd hx)))

theorem rkw_bd {M : Nat} {x : R} (hx : R.Le (R.abs x) (R.ofQ (mq M))) : R.Le (R.abs (rkw α β x)) (R.ofQ (mq (rkVb A M))) :=
  rkb_add (rkb_mul hα (rkep_bd hx)) (rkb_mul hβ (rkem_bd hx))

theorem rkhw_bd {M : Nat} {x : R} (hx : R.Le (R.abs x) (R.ofQ (mq M))) :
    R.Le (R.abs (rkh * rkw α β x)) (R.ofQ (mq (rkMF A M))) :=
  rkb_mono (rkb_half_mul (rkw_bd hα hβ hx)) (Nat.le_succ _)

theorem rkhv_bd {M : Nat} {x : R} (hx : R.Le (R.abs x) (R.ofQ (mq M))) :
    R.Le (R.abs (rkh * rkv α β x)) (R.ofQ (mq (rkMF A M))) :=
  rkb_mono (rkb_half_mul (rkv_bd hα hβ hx)) (Nat.le_succ _)

/-- **`(Φ ∘ v)' = e^{−πv²} w/2`** on `[−M, M]`. -/
theorem rkPhiv_deriv {M : Nat} (hM : 1 ≤ M) :
    ∃ ω, R.HasDerivOnR (fun x => rkPhi (rkKc A M) (rkv α β x)) (fun x => rkG (rkv α β x) * (rkh * rkw α β x)) M ω := by
  obtain ⟨_, hv⟩ := rkv_deriv α β hM
  exact ⟨_, R.HasDerivOnR.comp (B := rkMF A M) (rkPhi_deriv (K := rkKc A M) (M := rkMF A M) (Nat.le_refl _)) hv
    (fun _ _ h => rkPhi_resp _ h) (fun x hx => rkb_mono (rkv_bd hα hβ hx) (Nat.le_succ _))
    (fun y _ => rkG_bdMF A M y) (fun x hx => rkhw_bd hα hβ hx) (Nat.succ_le_succ (Nat.zero_le _))⟩

/-- **`(Φ ∘ w)' = e^{−πw²} v/2`** on `[−M, M]`. -/
theorem rkPhiw_deriv {M : Nat} (hM : 1 ≤ M) :
    ∃ ω, R.HasDerivOnR (fun x => rkPhi (rkKc A M) (rkw α β x)) (fun x => rkG (rkw α β x) * (rkh * rkv α β x)) M ω := by
  obtain ⟨_, hw⟩ := rkw_deriv α β hM
  exact ⟨_, R.HasDerivOnR.comp (B := rkMF A M) (rkPhi_deriv (K := rkKc A M) (M := rkMF A M) (Nat.le_refl _)) hw
    (fun _ _ h => rkPhi_resp _ h) (fun x hx => rkb_mono (rkw_bd hα hβ hx) (Nat.le_succ _))
    (fun y _ => rkG_bdMF A M y) (fun x hx => rkhv_bd hα hβ hx) (Nat.succ_le_succ (Nat.zero_le _))⟩

end

/-! ## 4. The exponential algebra -/

theorem rk_ep_sq (x : R) : R.Eqv (rkep x * rkep x) (R.exp x) :=
  R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.exp_respects (RE.eqv [x]
    (e1 := .add (.mul (.const (invSucc 1)) (.var 0)) (.mul (.const (invSucc 1)) (.var 0))) (e2 := .var 0) fun v => by rkq))

theorem rk_em_sq (x : R) : R.Eqv (rkem x * rkem x) (R.exp (-x)) :=
  R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.exp_respects (RE.eqv [x]
    (e1 := .add (.neg (.mul (.const (invSucc 1)) (.var 0))) (.neg (.mul (.const (invSucc 1)) (.var 0))))
    (e2 := .neg (.var 0)) fun v => by rkq))

theorem rk_epm (x : R) : R.Eqv (rkep x * rkem x) (R.ofQ 1) :=
  R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects (RE.eqv [x]
    (e1 := .add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.const (invSucc 1)) (.var 0))))
    (e2 := .const 0) fun v => by rkq)) R.exp_zero)

/-- `S(u) = α² eᵘ + β² e^{−u}`. -/
def rkS (α β : R) (u : R) : R := α * α * R.exp u + β * β * R.exp (-u)

/-- `E(u) = e^{−π S(u)}`. -/
def rkE (α β : R) (u : R) : R := R.exp (-(R.pi * rkS α β u))

/-- `c = 2παβ`. -/
def rkc (α β : R) : R := R.ofQ (mq 2) * (R.pi * (α * β))

/-- **The integrand** `f(u) = e^{−u/2 − π(α² eᵘ + β² e^{−u})}` (`= T^{−3/2} e^{−π(α²T + β²/T)} dT/du` at `T = eᵘ`). -/
def rkf (α β : R) (u : R) : R := R.exp (-(rkh * u) + -(R.pi * rkS α β u))

theorem rkS_resp (α β : R) {x y : R} (h : R.Eqv x y) : R.Eqv (rkS α β x) (rkS α β y) :=
  R.add_respects (R.mul_respects (R.eqv_refl _) (R.exp_respects h))
    (R.mul_respects (R.eqv_refl _) (R.exp_respects (R.neg_respects h)))

theorem rkf_resp (α β : R) {x y : R} (h : R.Eqv x y) : R.Eqv (rkf α β x) (rkf α β y) :=
  R.exp_respects (R.add_respects (R.neg_respects (R.mul_respects (R.eqv_refl _) h))
    (R.neg_respects (R.mul_respects (R.eqv_refl _) (rkS_resp α β h))))

theorem rk_vsq (α β x : R) : R.Eqv (rkv α β x * rkv α β x) (rkS α β x + -(R.ofQ (mq 2) * (α * β))) := by
  have e1 : R.Eqv (rkv α β x * rkv α β x) (α * α * (rkep x * rkep x) + -(R.ofQ (mq 2) * (α * β) * (rkep x * rkem x)) +
      β * β * (rkem x * rkem x)) := by
    unfold rkv
    exact RE.eqv [α, β, rkep x, rkem x]
      (e1 := .mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))))
      (e2 := .add (.add (.mul (.mul (.var 0) (.var 0)) (.mul (.var 2) (.var 2))) (.neg (.mul (.mul (.const (mq 2)) (.mul (.var 0) (.var 1))) (.mul (.var 2) (.var 3))))) (.mul (.mul (.var 1) (.var 1)) (.mul (.var 3) (.var 3))))
      fun v => by qringc
  refine R.eqv_trans e1 (R.eqv_trans (R.add_respects (R.add_respects (R.mul_respects (R.eqv_refl _) (rk_ep_sq x))
    (R.neg_respects (R.mul_respects (R.eqv_refl _) (rk_epm x)))) (R.mul_respects (R.eqv_refl _) (rk_em_sq x))) ?_)
  unfold rkS
  exact RE.eqv [α, β, R.exp x, R.exp (-x)]
    (e1 := .add (.add (.mul (.mul (.var 0) (.var 0)) (.var 2)) (.neg (.mul (.mul (.const (mq 2)) (.mul (.var 0) (.var 1))) (.const 1)))) (.mul (.mul (.var 1) (.var 1)) (.var 3)))
    (e2 := .add (.add (.mul (.mul (.var 0) (.var 0)) (.var 2)) (.mul (.mul (.var 1) (.var 1)) (.var 3))) (.neg (.mul (.const (mq 2)) (.mul (.var 0) (.var 1)))))
    fun v => by qringc

theorem rk_wsq (α β x : R) : R.Eqv (rkw α β x * rkw α β x) (rkS α β x + R.ofQ (mq 2) * (α * β)) := by
  have e1 : R.Eqv (rkw α β x * rkw α β x) (α * α * (rkep x * rkep x) + R.ofQ (mq 2) * (α * β) * (rkep x * rkem x) +
      β * β * (rkem x * rkem x)) := by
    unfold rkw
    exact RE.eqv [α, β, rkep x, rkem x]
      (e1 := .mul (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))) (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))))
      (e2 := .add (.add (.mul (.mul (.var 0) (.var 0)) (.mul (.var 2) (.var 2))) (.mul (.mul (.const (mq 2)) (.mul (.var 0) (.var 1))) (.mul (.var 2) (.var 3)))) (.mul (.mul (.var 1) (.var 1)) (.mul (.var 3) (.var 3))))
      fun v => by qringc
  refine R.eqv_trans e1 (R.eqv_trans (R.add_respects (R.add_respects (R.mul_respects (R.eqv_refl _) (rk_ep_sq x))
    (R.mul_respects (R.eqv_refl _) (rk_epm x))) (R.mul_respects (R.eqv_refl _) (rk_em_sq x))) ?_)
  unfold rkS
  exact RE.eqv [α, β, R.exp x, R.exp (-x)]
    (e1 := .add (.add (.mul (.mul (.var 0) (.var 0)) (.var 2)) (.mul (.mul (.const (mq 2)) (.mul (.var 0) (.var 1))) (.const 1))) (.mul (.mul (.var 1) (.var 1)) (.var 3)))
    (e2 := .add (.add (.mul (.mul (.var 0) (.var 0)) (.var 2)) (.mul (.mul (.var 1) (.var 1)) (.var 3))) (.mul (.const (mq 2)) (.mul (.var 0) (.var 1))))
    fun v => by qringc

/-- **`e^{−c} e^{−πv²} = E`**. -/
theorem rk_cG_v (α β x : R) : R.Eqv (R.exp (-rkc α β) * rkG (rkv α β x)) (rkE α β x) := by
  refine R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.exp_respects ?_)
  refine R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects (R.mul_respects (R.eqv_refl _) (rk_vsq α β x)))) ?_
  unfold rkc
  exact RE.eqv [R.pi, α, β, rkS α β x]
    (e1 := .add (.neg (.mul (.const (mq 2)) (.mul (.var 0) (.mul (.var 1) (.var 2))))) (.neg (.mul (.var 0) (.add (.var 3) (.neg (.mul (.const (mq 2)) (.mul (.var 1) (.var 2))))))))
    (e2 := .neg (.mul (.var 0) (.var 3))) fun v => by qringc

/-- **`e^{c} e^{−πw²} = E`**. -/
theorem rk_cG_w (α β x : R) : R.Eqv (R.exp (rkc α β) * rkG (rkw α β x)) (rkE α β x) := by
  refine R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.exp_respects ?_)
  refine R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects (R.mul_respects (R.eqv_refl _) (rk_wsq α β x)))) ?_
  unfold rkc
  exact RE.eqv [R.pi, α, β, rkS α β x]
    (e1 := .add (.mul (.const (mq 2)) (.mul (.var 0) (.mul (.var 1) (.var 2)))) (.neg (.mul (.var 0) (.add (.var 3) (.mul (.const (mq 2)) (.mul (.var 1) (.var 2)))))))
    (e2 := .neg (.mul (.var 0) (.var 3))) fun v => by qringc

theorem rk_f_eq (α β x : R) : R.Eqv (rkf α β x) (rkem x * rkE α β x) := R.exp_add _ _

/-- **The combination**: `e^{−c} e^{−πv²} w/2 − e^{c} e^{−πw²} v/2 = β f`. -/
theorem rk_comb (α β x : R) :
    R.Eqv (R.exp (-rkc α β) * (rkG (rkv α β x) * (rkh * rkw α β x)) + -(R.exp (rkc α β) * (rkG (rkw α β x) * (rkh * rkv α β x))))
      (β * rkf α β x) := by
  have e1 : R.Eqv (R.exp (-rkc α β) * (rkG (rkv α β x) * (rkh * rkw α β x)) + -(R.exp (rkc α β) * (rkG (rkw α β x) * (rkh * rkv α β x))))
      ((R.exp (-rkc α β) * rkG (rkv α β x)) * (rkh * rkw α β x) + -((R.exp (rkc α β) * rkG (rkw α β x)) * (rkh * rkv α β x))) :=
    RE.eqv [R.exp (-rkc α β), rkG (rkv α β x), rkh * rkw α β x, R.exp (rkc α β), rkG (rkw α β x), rkh * rkv α β x]
      (e1 := .add (.mul (.var 0) (.mul (.var 1) (.var 2))) (.neg (.mul (.var 3) (.mul (.var 4) (.var 5)))))
      (e2 := .add (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.neg (.mul (.mul (.var 3) (.var 4)) (.var 5)))) fun v => by qring
  refine R.eqv_trans e1 (R.eqv_trans (R.add_respects (R.mul_respects (rk_cG_v α β x) (R.eqv_refl _))
    (R.neg_respects (R.mul_respects (rk_cG_w α β x) (R.eqv_refl _)))) (R.eqv_trans ?_
      (R.mul_respects (R.eqv_refl _) (R.eqv_symm (rk_f_eq α β x)))))
  unfold rkv rkw
  exact RE.eqv [rkE α β x, α, β, rkep x, rkem x]
    (e1 := .add (.mul (.var 0) (.mul (.const (invSucc 1)) (.add (.mul (.var 1) (.var 3)) (.mul (.var 2) (.var 4)))))
      (.neg (.mul (.var 0) (.mul (.const (invSucc 1)) (.add (.mul (.var 1) (.var 3)) (.neg (.mul (.var 2) (.var 4))))))))
    (e2 := .mul (.var 2) (.mul (.var 4) (.var 0))) fun v => by rkq

/-! ## 5. The integral identity -/

theorem rk_pi_abs : R.Le (R.abs R.pi) (R.ofQ (mq 4)) :=
  R.le_of_eqv_of_le (R.abs_of_nonneg rk_pi_nonneg) (R.le_trans R.pi_le_four (R.ofQ_le (by unfold Q.Le mq ofInt; decide)))

theorem rk_two_abs : R.Le (R.abs (R.ofQ (mq 2))) (R.ofQ (mq 2)) := R.abs_ofQ_le (mq_abs_le 2)

/-- `|c| = |2παβ| ≤ 8A²`. -/
abbrev rkCc (A : Nat) : Nat := 2 * (4 * (A * A))

theorem rkc_bd {α β : R} {A : Nat} (hα : R.Le (R.abs α) (R.ofQ (mq A))) (hβ : R.Le (R.abs β) (R.ofQ (mq A))) :
    R.Le (R.abs (rkc α β)) (R.ofQ (mq (rkCc A))) :=
  rkb_mul rk_two_abs (rkb_mul rk_pi_abs (rkb_mul hα hβ))

/-- **The substitution identity**: for every uniform-continuity witness of `f` on `[−M, M]`,
`β ∫_{−M}^{M} f = e^{−c}(Φ(v(M)) − Φ(v(−M))) − e^{c}(Φ(w(M)) − Φ(w(−M)))`, `c = 2παβ`. -/
theorem rk_int_eq {α β : R} {A M : Nat} (hα : R.Le (R.abs α) (R.ofQ (mq A))) (hβ : R.Le (R.abs β) (R.ofQ (mq A)))
    (hM : 1 ≤ M) {ω : Nat → Nat} (hf : R.UCOn (rkf α β) M ω) :
    R.Eqv (β * R.integral hf (negmq_abs_le M) (mq_abs_le M))
      (R.exp (-rkc α β) * (rkPhi (rkKc A M) (rkv α β (R.ofQ (mq M))) + -rkPhi (rkKc A M) (rkv α β (R.ofQ (-(mq M))))) +
        -(R.exp (rkc α β) * (rkPhi (rkKc A M) (rkw α β (R.ofQ (mq M))) + -rkPhi (rkKc A M) (rkw α β (R.ofQ (-(mq M))))))) := by
  obtain ⟨_, h1⟩ := rkPhiv_deriv hα hβ hM
  obtain ⟨_, h2⟩ := rkPhiw_deriv hα hβ hM
  have I1 := R.ftc h1 (fun _ _ h => rkPhi_resp _ (rkv_resp α β h)) hM (negmq_abs_le M) (mq_abs_le M)
  have I2 := R.ftc h2 (fun _ _ h => rkPhi_resp _ (rkw_resp α β h)) hM (negmq_abs_le M) (mq_abs_le M)
  have hc := rkc_bd hα hβ
  have S := R.IsIntegralOn_add (R.IsIntegralOn_smul (R.exp (-rkc α β)) (rkb_exp (rkb_neg hc)) I1)
    (R.IsIntegralOn_neg (R.IsIntegralOn_smul (R.exp (rkc α β)) (rkb_exp hc) I2))
  have S' := R.IsIntegralOn_congr (fun x => rk_comb α β x) S
  exact R.integral_unique (R.IsIntegralOn_smul β hβ (R.integral_spec hf _ _)) S'

/-! ## 6. Uniform continuity of the integrand -/

/-- The exponent `K(u) = −u/2 − π S(u)` of `f`. -/
abbrev rkKf (α β : R) (u : R) : R := -(rkh * u) + -(R.pi * rkS α β u)

/-- A bound for `|S|` on `[−M, M]`. -/
abbrev rkSb (A M : Nat) : Nat := A * A * Cbd (M + 2) + A * A * Cbd (M + 2)

section
variable {α β : R} {A : Nat} (hα : R.Le (R.abs α) (R.ofQ (mq A))) (hβ : R.Le (R.abs β) (R.ofQ (mq A)))
include hα hβ

omit hα hβ in
theorem rkS_deriv (M : Nat) :
    ∃ ω, R.HasDerivOnR (rkS α β) (fun x => α * α * R.exp x + β * β * -R.exp (-x)) M ω :=
  ⟨_, R.HasDerivOnR.add (R.HasDerivOnR.const_mul (α * α) (R.exp_hasDerivR M))
    (R.HasDerivOnR.const_mul (β * β) (R.HasDerivOnR.comp_neg (R.exp_hasDerivR M) (fun h => R.exp_respects h)))⟩

omit hα hβ in
theorem rkKf_deriv (M : Nat) :
    ∃ ω, R.HasDerivOnR (rkKf α β) (fun x => -(rkh * R.ofQ 1) + -(R.pi * (α * α * R.exp x + β * β * -R.exp (-x)))) M ω := by
  obtain ⟨_, hS⟩ := rkS_deriv (α := α) (β := β) M
  exact ⟨_, R.HasDerivOnR.add (R.HasDerivOnR.neg (R.HasDerivOnR.const_mul rkh (R.HasDerivOnR.id M (fun k => k))))
    (R.HasDerivOnR.neg (R.HasDerivOnR.const_mul R.pi hS))⟩

theorem rkS_bd {M : Nat} {x : R} (hx : R.Le (R.abs x) (R.ofQ (mq M))) : R.Le (R.abs (rkS α β x)) (R.ofQ (mq (rkSb A M))) :=
  rkb_add (rkb_mul (rkb_mul hα hα) (rkb_exp hx)) (rkb_mul (rkb_mul hβ hβ) (rkb_exp (rkb_neg hx)))

theorem rkS'_bd {M : Nat} {x : R} (hx : R.Le (R.abs x) (R.ofQ (mq M))) :
    R.Le (R.abs (α * α * R.exp x + β * β * -R.exp (-x))) (R.ofQ (mq (rkSb A M))) :=
  rkb_add (rkb_mul (rkb_mul hα hα) (rkb_exp hx)) (rkb_mul (rkb_mul hβ hβ) (rkb_neg (rkb_exp (rkb_neg hx))))

theorem rkKf_bd {M : Nat} {x : R} (hx : R.Le (R.abs x) (R.ofQ (mq M))) :
    R.Le (R.abs (rkKf α β x)) (R.ofQ (mq (M + 4 * rkSb A M))) :=
  rkb_add (rkb_neg (rkb_half_mul hx)) (rkb_neg (rkb_mul rk_pi_abs (rkS_bd hα hβ hx)))

theorem rkKf'_bd {M : Nat} {x : R} (hx : R.Le (R.abs x) (R.ofQ (mq M))) :
    R.Le (R.abs (-(rkh * R.ofQ 1) + -(R.pi * (α * α * R.exp x + β * β * -R.exp (-x))))) (R.ofQ (mq (1 + 4 * rkSb A M))) :=
  rkb_add (rkb_neg (rkb_half_mul (R.abs_ofQ_le (by unfold Q.Le Q.abs mq ofInt; decide))))
    (rkb_neg (rkb_mul rk_pi_abs (rkS'_bd hα hβ hx)))

/-- **`f` is uniformly continuous on `[−M, M]`**. -/
theorem rkf_ucOn {M : Nat} (hM : 1 ≤ M) : ∃ ω, R.UCOn (rkf α β) M ω := by
  obtain ⟨_, hK⟩ := rkKf_deriv (α := α) (β := β) M
  obtain ⟨_, hE⟩ := rk_exp_comp hK (fun x hx => rkKf_bd hα hβ hx) (fun x hx => rkKf'_bd hα hβ hx)
    (Nat.le_trans hM (Nat.le_add_right M _))
  exact ⟨_, R.HasDerivOnR.ucOn hE (fun _ _ h => rkf_resp α β h)
    (fun x hx => rkb_mul (rkb_exp (rkKf_bd hα hβ hx)) (rkKf'_bd hα hβ hx)) hM⟩

end

end TDLean.Millennium.BSD.RVZ

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rkb_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rkb_mul

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rkb_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rkb_add

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rkb_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rkb_neg

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rkb_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rkb_mono

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rkb_half' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rkb_half

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rkb_half_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rkb_half_mul

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rkb_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rkb_exp

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rk_exp_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rk_exp_comp

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rkep_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rkep_resp

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rkem_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rkem_resp

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rkep_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rkep_bd

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rkem_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rkem_bd

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rkep_deriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rkep_deriv

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rkem_deriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rkem_deriv

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rkv_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rkv_resp

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rkw_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rkw_resp

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rkv_deriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rkv_deriv

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rkw_deriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rkw_deriv

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rkG_bdMF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rkG_bdMF

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rkv_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rkv_bd

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rkw_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rkw_bd

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rkhw_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rkhw_bd

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rkhv_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rkhv_bd

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rkPhiv_deriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rkPhiv_deriv

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rkPhiw_deriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rkPhiw_deriv

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rk_ep_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rk_ep_sq

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rk_em_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rk_em_sq

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rk_epm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rk_epm

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rkS_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rkS_resp

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rkf_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rkf_resp

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rk_vsq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rk_vsq

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rk_wsq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rk_wsq

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rk_cG_v' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rk_cG_v

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rk_cG_w' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rk_cG_w

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rk_f_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rk_f_eq

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rk_comb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rk_comb

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rk_pi_abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rk_pi_abs

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rk_two_abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rk_two_abs

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rkc_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rkc_bd

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rk_int_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rk_int_eq

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rkS_deriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rkS_deriv

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rkKf_deriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rkKf_deriv

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rkS_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rkS_bd

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rkS'_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rkS'_bd

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rkKf_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rkKf_bd

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rkKf'_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rkKf'_bd

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rkf_ucOn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rkf_ucOn
