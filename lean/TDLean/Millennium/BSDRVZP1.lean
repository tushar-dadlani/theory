import TDLean.Millennium.BSDRVZK4
import TDLean.Constructive.CxBSD41Cls6

/-!
# Route T, M1, piece (b1): the row-wise Poisson sum with a linear weight, in the Mellin variable, choice-free

The trace-weighted class theta of `g = ā + b̄ω` mod `Q` splits into rows `z + nω + m`. In the row `n` the lattice
points are `ζ = X + iY` with `2X = j ≡ c_n (mod N)`, `N = 2Q`, and `Y = (√3/2)(b̄ + Qn)`, and the weight is
`Tr ζ = 2X = j`. With the Mellin variable `t` (`π eᵗ = c t′/4` for the theta variable `t′`, so `dt′ ∝ eᵗ dt`)
the row's Mellin integrand is

    `eᵗ e^{−π a² eᵗ} Σ_{j ≡ c (N)} j e^{−π j² eᵗ} = eᵗ e^{−π a² eᵗ} Ocl41 P c t`,      `a = √3 |b̄ + Qn|`, `N = P + 1`.

The odd class theta transformation (`Cx.Ocl41_transform`, twisted Poisson summation in the row variable) and the
regrouping of its dual by classes (`Cx.esumO41`) turn this into the dual series, **term by term a `K_{1/2}`
integrand** (`rp_row`):

    **`eᵗ e^{−π a² eᵗ} Ocl41 P c t = (1/N) Σ_{m ≥ 0} φ_m · β_m f_{a, β_m}(t)`**,

    `β_m = (m+1)/N` (`rpB`),  `φ_m = −i (e((m+1)c/N) − e(−(m+1)c/N)) = 2 sin(2π(m+1)c/N)` (`rpPh`, `‖φ_m‖ ≤ 4`),
    `f_{α, β}(t) = e^{−t/2 − π(α² eᵗ + β² e^{−t})}` (`BSDRVZK2.rkf`).

The linear weight has **no `k = 0` term** (the `m = 0` dual frequency of `Σ j e^{−πj²eᵗ}` is `0 · e^0`), so the
trace-weighted row is all `F#`; the `F0` constant `1 − 2b` of `BSDRVZ4` belongs to the imaginary (`Y`-weighted) part
of the complex weight `ζ̄`, which is purely imaginary and drops from `Re 𝓔`. By `BSDRVZK3.rkK_lim` each term
integrates to `∫_ℝ φ_m β_m f_{a, β_m} = φ_m e^{−2π a β_m}`; the interchange is `BSDRVZP2`–`P3`.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.RVZ

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false

/-- `β_m = (m + 1)/(P + 1)`. -/
def rpB (P m : Nat) : R := R.ofQ (mq (m + 1) * invSucc P)

/-- The dual phase `φ_m = −i (e((m+1)c/N) − e(−(m+1)c/N))`, `N = P + 1`. -/
def rpPh (P c m : Nat) : Cx := -(I * ωO'41 P c m)

/-- **The dual term** `φ_m β_m f_{a, β_m}(t)`. -/
def rpT (P c : Nat) (a t : R) (m : Nat) : Cx := rpPh P c m * ofR (rpB P m * rkf a (rpB P m) t)

/-- The Mellin weight of the row, `eᵗ e^{−π a² eᵗ}`. -/
def rpE (a t : R) : R := R.exp t * R.exp (-(R.pi * (a * a) * R.exp t))

theorem rpPh_bd (P c m : Nat) : R.Le (norm (rpPh P c m)) (R.ofQ (mq 4)) :=
  R.le_trans (R.le_of_eqv (norm_neg _)) (R.le_trans (norm_mul_le_of norm_I)
    (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) (ωO'41_bd P c m)) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq 1)) (.const (mq 4))) (e2 := .const (mq 4)) fun v => by rkq))))

theorem rp_Ocl41_resp (P c : Nat) {t t' : R} (e : R.Eqv t t') : Eqv (Ocl41 P c t) (Ocl41 P c t') :=
  add_respects (dLim_congr _ _ fun m => mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (qt_respects41 e m)))
    (neg_respects (dLim_congr _ _ fun m => mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (qt_respects41 e m))))

/-! ## The real identity behind each term -/

section
variable (P m : Nat) (a t : R)

/-- `e^{u − ℓ} = e^{−t} ν²` at `u = −t − ℓ`, `ν = e^{−ℓ} = 1/(P+1)`. -/
theorem rp_e1 : R.Eqv (R.exp (-t + -R.lnat P + -R.lnat P)) (R.exp (-t) * (R.ofQ (invSucc P) * R.ofQ (invSucc P))) :=
  R.eqv_trans (R.exp_add _ _) (R.eqv_trans (R.mul_respects (R.exp_add _ _) (R.exp_neg_lnat P))
    (R.eqv_trans (R.mul_respects (R.mul_respects (R.eqv_refl _) (R.exp_neg_lnat P)) (R.eqv_refl _))
      (RE.eqv [R.exp (-t), R.ofQ (invSucc P)] (e1 := .mul (.mul (.var 0) (.var 1)) (.var 1))
        (e2 := .mul (.var 0) (.mul (.var 1) (.var 1))) fun v => by rkq)))

/-- `e^{3(u − ℓ)/2} = e^{−t/2} e^{−t} ν³`. -/
theorem rp_e2 : R.Eqv (R.exp (R.ofQ (mq 3 * invSucc 1) * (-t + -R.lnat P + -R.lnat P)))
    (R.exp (-(rkh * t)) * R.exp (-t) * (R.ofQ (invSucc P) * R.ofQ (invSucc P) * R.ofQ (invSucc P))) := by
  have e : R.Eqv (R.ofQ (mq 3 * invSucc 1) * (-t + -R.lnat P + -R.lnat P))
      (-(rkh * t) + -t + (-R.lnat P + -R.lnat P + -R.lnat P)) :=
    RE.eqv [t, R.lnat P] (e1 := .mul (.const (mq 3 * invSucc 1)) (.add (.add (.neg (.var 0)) (.neg (.var 1))) (.neg (.var 1))))
      (e2 := .add (.add (.neg (.mul (.const (invSucc 1)) (.var 0))) (.neg (.var 0)))
        (.add (.add (.neg (.var 1)) (.neg (.var 1))) (.neg (.var 1)))) fun v => by rkq
  refine R.eqv_trans (R.exp_respects e) (R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.exp_add _ _) ?_))
  refine R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.exp_neg_lnat P)
    (R.exp_neg_lnat P))) (R.exp_neg_lnat P))

/-- The Gaussian factor of the dual term: `e^{−π(m+1)² e^{u−ℓ}} = e^{−π β_m² e^{−t}}`. -/
theorem rp_e3 : R.Eqv (R.exp (-(R.exp (R.Lm m) * R.exp (-t + -R.lnat P + -R.lnat P))))
    (R.exp (-(R.pi * (rpB P m * rpB P m * R.exp (-t))))) := by
  refine R.exp_respects (R.neg_respects (R.eqv_trans (R.mul_respects (R.exp_Lm m) (rp_e1 P t)) ?_))
  unfold rpB
  exact RE.eqv [R.pi, R.exp (-t)]
    (e1 := .mul (.mul (.var 0) (.mul (.const (mq (m + 1))) (.const (mq (m + 1))))) (.mul (.var 1) (.mul (.const (invSucc P)) (.const (invSucc P)))))
    (e2 := .mul (.var 0) (.mul (.mul (.const (mq (m + 1) * invSucc P)) (.const (mq (m + 1) * invSucc P))) (.var 1))) fun v => by rkq

/-- `f_{a, β}(t) = e^{−t/2} e^{−π a² eᵗ} e^{−π β² e^{−t}}`. -/
theorem rp_e4 (β : R) : R.Eqv (rkf a β t)
    (R.exp (-(rkh * t)) * R.exp (-(R.pi * (a * a) * R.exp t)) * R.exp (-(R.pi * (β * β * R.exp (-t))))) := by
  unfold rkf rkS
  refine R.eqv_trans (R.exp_respects ?_) (R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.exp_add _ _) (R.eqv_refl _)))
  exact RE.eqv [rkh * t, R.pi, a, R.exp t, β, R.exp (-t)]
    (e1 := .add (.neg (.var 0)) (.neg (.mul (.var 1) (.add (.mul (.mul (.var 2) (.var 2)) (.var 3)) (.mul (.mul (.var 4) (.var 4)) (.var 5))))))
    (e2 := .add (.add (.neg (.var 0)) (.neg (.mul (.mul (.var 1) (.mul (.var 2) (.var 2))) (.var 3))))
      (.neg (.mul (.var 1) (.mul (.mul (.var 4) (.var 4)) (.var 5))))) fun v => by rkq

/-- The product of the prefactors. -/
abbrev rpCst : R := R.ofQ (mq (P + 1)) * R.ofQ (mq (P + 1)) *
  (rpE a t * R.exp (R.ofQ (mq 3 * invSucc 1) * (-t + -R.lnat P + -R.lnat P)))

/-- **The real identity of one term**: `N² eᵗ e^{−πa²eᵗ} e^{3(u−ℓ)/2} (m+1) e^{−π(m+1)²e^{u−ℓ}} = β_m f_{a, β_m}(t)`. -/
theorem rp_term : R.Eqv (rpCst P a t * (R.ofQ (mq (m + 1)) * R.exp (-(R.exp (R.Lm m) * R.exp (-t + -R.lnat P + -R.lnat P)))))
    (rpB P m * rkf a (rpB P m) t) := by
  unfold rpCst rpE
  refine R.eqv_trans (R.mul_respects (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (rp_e2 P t)))
    (R.mul_respects (R.eqv_refl _) (rp_e3 P m t))) ?_
  refine R.eqv_trans ?_ (R.mul_respects (R.eqv_refl _) (R.eqv_symm (rp_e4 a t _)))
  have h1 := R.exp_mul_exp_neg t
  generalize R.exp t = E1 at h1 ⊢
  generalize R.exp (-t) = E2 at h1 ⊢
  generalize R.exp (-(R.pi * (a * a) * E1)) = Ea
  generalize R.exp (-(rkh * t)) = Eh
  generalize R.exp (-(R.pi * (rpB P m * rpB P m * E2))) = Eb
  refine R.eqv_trans (RE.eqv [E1, E2, Ea, Eh, Eb]
    (e1 := .mul (.mul (.mul (.const (mq (P + 1))) (.const (mq (P + 1)))) (.mul (.mul (.var 0) (.var 2))
      (.mul (.mul (.var 3) (.var 1)) (.mul (.mul (.const (invSucc P)) (.const (invSucc P))) (.const (invSucc P))))))
      (.mul (.const (mq (m + 1))) (.var 4)))
    (e2 := .mul (.mul (.var 0) (.var 1)) (.mul (.const (mq (m + 1) * invSucc P)) (.mul (.mul (.var 3) (.var 2)) (.var 4))))
    fun v => by rkq) ?_
  unfold rpB
  refine R.eqv_trans (R.mul_respects h1 (R.eqv_refl _)) ?_
  exact RE.eqv [Ea, Eh, Eb] (e1 := .mul (.const 1) (.mul (.const (mq (m + 1) * invSucc P)) (.mul (.mul (.var 1) (.var 0)) (.var 2))))
    (e2 := .mul (.const (mq (m + 1) * invSucc P)) (.mul (.mul (.var 1) (.var 0)) (.var 2))) fun v => by rkq

end

/-! ## The row identity -/

/-- **The row-wise Poisson sum with the linear weight, in the Mellin variable**: for `N = P + 1`, a class `c < N`,
a row height `a` and every `t`,
`eᵗ e^{−π a² eᵗ} Σ_{j ≡ c (N)} j e^{−π j² eᵗ} = (1/N) Σ_{m≥0} φ_m β_m f_{a, β_m}(t)` (any domination of the dual
series), with `β_m = (m+1)/N`, `φ_m = −i(e((m+1)c/N) − e(−(m+1)c/N))` and `f_{α,β}(t) = e^{−t/2 − π(α²eᵗ + β²e^{−t})}`. -/
theorem rp_row (P c : Nat) (hc : c < P + 1) (a t : R) {K j : Nat} (h : DBound (rpT P c a t) K j) :
    Eqv (ofR (rpE a t) * Ocl41 P c t) (ofR (R.ofQ (invSucc P)) * dLim (rpT P c a t) h) := by
  have hT := Ocl41_transform P c hc (-t + -R.lnat P)
  have e0 : R.Eqv t (-(-t + -R.lnat P) + -R.lnat P) :=
    RE.eqv [t, R.lnat P] (e1 := .var 0) (e2 := .add (.neg (.add (.neg (.var 0)) (.neg (.var 1)))) (.neg (.var 1))) fun v => by rkq
  have hA : DBound (fun m => ωO'41 P c m * qto (-t + -R.lnat P + -R.lnat P) m) _ _ :=
    dbound_wmul41 (ωO'41_bd P c) (qto_dbound (R.abs_le_bound1 _))
  have hS := esumO41 P c (-t + -R.lnat P + -R.lnat P) hA
  have hB : DBound (fun m => -I * (ωO'41 P c m * qto (-t + -R.lnat P + -R.lnat P) m)) _ _ :=
    dbound_wmul41 (ω := fun _ => -I) (W := 1) (fun _ => R.le_of_eqv_of_le (norm_neg _) norm_I) hA
  have hC := dLim_cmul (-I) hA hB
  -- termwise: `rpT m = Cst · (−i ωO' m qto m)`
  have tm : ∀ m, Eqv (rpT P c a t m) (ofR (rpCst P a t) * (-I * (ωO'41 P c m * qto (-t + -R.lnat P + -R.lnat P) m))) := fun m => by
    unfold rpT rpPh qto qt
    refine eqv_trans (mul_respects (eqv_refl _) (ofR_respects (R.eqv_symm (rp_term P m a t)))) ?_
    refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans (ofR_mul' _ _) (mul_respects (eqv_refl _) (ofR_mul' _ _)))) ?_
    exact CE.eqv [I, ωO'41 P c m, ofR (rpCst P a t), ofR (R.ofQ (mq (m + 1))),
        ofR (R.exp (-(R.exp (R.Lm m) * R.exp (-t + -R.lnat P + -R.lnat P))))]
      (e1 := .mul (.neg (.mul (.var 0) (.var 1))) (.mul (.var 2) (.mul (.var 3) (.var 4))))
      (e2 := .mul (.var 2) (.mul (.neg (.var 0)) (.mul (.var 1) (.mul (.var 3) (.var 4))))) (fun v => by cering) (fun v => by cering)
  have hD : DBound (fun m => ofR (rpCst P a t) * (-I * (ωO'41 P c m * qto (-t + -R.lnat P + -R.lnat P) m))) K j :=
    fun n => R.le_of_eqv_of_le (norm_respects (eqv_symm (tm n))) (h n)
  have hE := dLim_cmul (ofR (rpCst P a t)) hB hD
  have hL : Eqv (dLim (rpT P c a t) h) (ofR (rpCst P a t) * (-I * dLim _ hA)) :=
    eqv_trans (dLim_congr h hD tm) (eqv_trans hE (mul_respects (eqv_refl _) hC))
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans (rp_Ocl41_resp P c e0) hT)) ?_
  refine eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (mul_respects (eqv_refl _)
    (neg_respects (mul_respects (eqv_refl _) hS))))) ?_
  refine eqv_trans ?_ (mul_respects (eqv_refl _) (eqv_symm hL))
  generalize dLim _ hA = L
  -- both sides are `(real scalar) · (−i L)`
  have s1 : Eqv (ofR (rpE a t) * (ofR (R.exp (R.ofQ (mq 3 * invSucc 1) * (-t + -R.lnat P + -R.lnat P))) *
      (ofR (R.ofQ (mq (P + 1))) * -(I * L))))
      (ofR (rpE a t * (R.exp (R.ofQ (mq 3 * invSucc 1) * (-t + -R.lnat P + -R.lnat P)) * R.ofQ (mq (P + 1)))) * (-I * L)) := by
    refine eqv_trans ?_ (mul_respects (eqv_symm (eqv_trans (ofR_mul' _ _) (mul_respects (eqv_refl _) (ofR_mul' _ _)))) (eqv_refl _))
    exact CE.eqv [ofR (rpE a t), ofR (R.exp (R.ofQ (mq 3 * invSucc 1) * (-t + -R.lnat P + -R.lnat P))), ofR (R.ofQ (mq (P + 1))), I, L]
      (e1 := .mul (.var 0) (.mul (.var 1) (.mul (.var 2) (.neg (.mul (.var 3) (.var 4))))))
      (e2 := .mul (.mul (.var 0) (.mul (.var 1) (.var 2))) (.mul (.neg (.var 3)) (.var 4))) (fun v => by cering) (fun v => by cering)
  have s2 : Eqv (ofR (R.ofQ (invSucc P)) * (ofR (rpCst P a t) * (-I * L)))
      (ofR (R.ofQ (invSucc P) * rpCst P a t) * (-I * L)) := by
    refine eqv_trans ?_ (mul_respects (eqv_symm (ofR_mul' _ _)) (eqv_refl _))
    exact CE.eqv [ofR (R.ofQ (invSucc P)), ofR (rpCst P a t), I, L]
      (e1 := .mul (.var 0) (.mul (.var 1) (.mul (.neg (.var 2)) (.var 3))))
      (e2 := .mul (.mul (.var 0) (.var 1)) (.mul (.neg (.var 2)) (.var 3))) (fun v => by cering) (fun v => by cering)
  refine eqv_trans s1 (eqv_trans ?_ (eqv_symm s2))
  refine mul_respects (ofR_respects ?_) (eqv_refl _)
  unfold rpCst
  generalize rpE a t = Ee
  generalize R.exp (R.ofQ (mq 3 * invSucc 1) * (-t + -R.lnat P + -R.lnat P)) = X
  exact RE.eqv [Ee, X] (e1 := .mul (.var 0) (.mul (.var 1) (.const (mq (P + 1)))))
    (e2 := .mul (.const (invSucc P)) (.mul (.mul (.const (mq (P + 1))) (.const (mq (P + 1)))) (.mul (.var 0) (.var 1)))) fun v => by rkq

end TDLean.Millennium.BSD.RVZ

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rpPh_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rpPh_bd

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rp_Ocl41_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rp_Ocl41_resp

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rp_e1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rp_e1

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rp_e2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rp_e2

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rp_e3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rp_e3

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rp_e4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rp_e4

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rp_term' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rp_term

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rp_row' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rp_row
