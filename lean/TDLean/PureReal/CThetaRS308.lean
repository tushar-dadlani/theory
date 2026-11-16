/-
  TDLean.PureReal.CThetaRS308 -- **H269: the Riemann–Siegel theta `θ(t) = Im E(t)`, with no axioms at all** (the
  parts of `TDLean.Constructive.CxThetaRS` the height-308 chain uses: `thetaRS`, its box, the closed main term
  `theta0` and the Stirling remainder bound).

  The pure `wl_im_log` gives `Im log w = arctan(2t)`; the closed form keeps the constructive `π/2 − arctan(1/(2t))` through
  `arctan x + arctan(1/x) = π/2` (`C.wl_im_comp`; the algebra `R.arctan_add_algT` and `R.arctan_nonnegT` are local copies of
  the lemmas of `CLxiFacts308`, which lies outside this import closure).

  Guards: `TDLean/Audit/PureRealWave316.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CStirConst1000308
import TDLean.PureReal.CRSTerm308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

theorem R.arctan_nonneg_onT {M : Nat} (hM : 1 ≤ M) {y : R} (hy : R.Le (R.abs y) (R.ofQ (qn M)))
    (h0 : R.Le (R.ofQ 0) y) : R.Le (R.ofQ 0) (R.arctan y) := by
  obtain ⟨ω, hA⟩ := R.arctan_hasDeriv hM
  have c := R.mean_value_cmp (F := R.arctan) (F' := R.atanF) (G := R.arctan) (G' := R.atanF)
    hA hA (fun h => R.arctan_respects h) (fun h => R.arctan_respects h)
    (fun t _ _ => R.le_of_eqv (R.abs_of_nonneg' (R.atanF_nonneg t))) hM (R.abs_zero_le M) hy h0
  have z := R.arctan_zero
  generalize R.arctan y = A at c ⊢
  generalize R.arctan (R.ofQ 0) = A0 at c z
  have k := R.le_trans (R.abs_nonneg _) c
  exact R.le_of_le_of_eqv k (R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects z))
    (RE.eqvQ [A] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) (by decide +kernel)))

theorem R.arctan_nonnegT {y : R} (h0 : R.Le (R.ofQ 0) y) : R.Le (R.ofQ 0) (R.arctan y) :=
  R.arctan_nonneg_onT (M := R.bound y + 1) (Nat.le_add_left 1 _) (R.abs_le_bound1 y) h0

/-- The algebra: `u + v − π/2` from `sin u = t cos u`, `sin v = s cos v`, `t s = 1`. -/
theorem R.arctan_add_algT {u v t s : R} (hts : R.Eqv (t * s) (R.ofQ 1))
    (su : R.Eqv (R.sin u) (t * R.cos u)) (sv : R.Eqv (R.sin v) (s * R.cos v))
    (cu : R.Le (R.ofQ 0) (R.cos u)) (cv : R.Le (R.ofQ 0) (R.cos v))
    (t0 : R.Le (R.ofQ 0) t) (s0 : R.Le (R.ofQ 0) s)
    (u0 : R.Le (R.ofQ 0) u) (v0 : R.Le (R.ofQ 0) v)
    (u1 : R.Le (R.abs u) R.piHalf) (v1 : R.Le (R.abs v) R.piHalf) :
    R.Eqv (u + v) R.piHalf := by
  have sd := R.sin_sub (u + v) R.piHalf
  have cd := R.cos_sub (u + v) R.piHalf
  have sa := R.sin_add u v
  have ca := R.cos_add u v
  have e1 : R.Eqv (R.cos u * R.cos v + -((t * R.cos u) * (s * R.cos v)))
      (R.cos u * R.cos v + -(R.cos u * R.cos v * (t * s))) :=
    RE.eqvQ [R.cos u, R.cos v, t, s]
      (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.mul (.var 2) (.var 0)) (.mul (.var 3) (.var 1)))))
      (e2 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3))))) (by decide +kernel)
  have e2 : R.Eqv (R.cos u * R.cos v + -(R.cos u * R.cos v * R.ofQ 1)) (R.ofQ 0) :=
    RE.eqvQ [R.cos u * R.cos v] (e1 := .add (.var 0) (.neg (.mul (.var 0) (.const 1)))) (e2 := .const 0) (by decide +kernel)
  have c0 : R.Eqv (R.cos (u + v)) (R.ofQ 0) :=
    R.eqv_trans ca (R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects (R.mul_respects su sv)))
      (R.eqv_trans e1 (R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects (R.mul_respects (R.eqv_refl _) hts))) e2)))
  have e3 : R.Eqv ((t * R.cos u) * R.cos v + R.cos u * (s * R.cos v)) ((R.cos u * R.cos v) * (t + s)) :=
    RE.eqvQ [R.cos u, R.cos v, t, s]
      (e1 := .add (.mul (.mul (.var 2) (.var 0)) (.var 1)) (.mul (.var 0) (.mul (.var 3) (.var 1))))
      (e2 := .mul (.mul (.var 0) (.var 1)) (.add (.var 2) (.var 3))) (by decide +kernel)
  have z00 : R.Eqv (R.ofQ 0) (R.ofQ 0 + R.ofQ 0) :=
    RE.eqvQ [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) (by decide +kernel)
  have s0' : R.Le (R.ofQ 0) (R.sin (u + v)) :=
    R.le_of_le_of_eqv (R.mul_nonneg (R.mul_nonneg cu cv) (R.le_of_eqv_of_le z00 (R.add_le_add t0 s0)))
      (R.eqv_symm (R.eqv_trans sa (R.eqv_trans (R.add_respects (R.mul_respects su (R.eqv_refl _))
        (R.mul_respects (R.eqv_refl _) sv)) e3)))
  have e4 : ∀ S : R, R.Eqv (S * R.ofQ 0 + -(R.ofQ 0 * R.ofQ 1)) (R.ofQ 0) := fun S =>
    RE.eqvQ [S] (e1 := .add (.mul (.var 0) (.const 0)) (.neg (.mul (.const 0) (.const 1)))) (e2 := .const 0) (by decide +kernel)
  have sd0 : R.Eqv (R.sin (u + v + -R.piHalf)) (R.ofQ 0) :=
    R.eqv_trans sd (R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _)
      R.cos_piHalf) (R.neg_respects (R.mul_respects c0 R.sin_piHalf))) (e4 _))
  have e5 : ∀ S : R, R.Eqv (R.ofQ 0 * R.ofQ 0 + S * R.ofQ 1) S := fun S =>
    RE.eqvQ [S] (e1 := .add (.mul (.const 0) (.const 0)) (.mul (.var 0) (.const 1))) (e2 := .var 0) (by decide +kernel)
  have cd0 : R.Le (R.ofQ 0) (R.cos (u + v + -R.piHalf)) :=
    R.le_of_le_of_eqv s0' (R.eqv_symm (R.eqv_trans cd (R.eqv_trans (R.add_respects
      (R.mul_respects c0 R.cos_piHalf) (R.mul_respects (R.eqv_refl _) R.sin_piHalf)) (e5 _))))
  have hu := R.le_trans (R.le_abs_self' u) u1
  have hv := R.le_trans (R.le_abs_self' v) v1
  have P2 : R.Le R.piHalf (R.ofQ (qn 2)) := R.le_trans R.piHalf_le_two (R.ofQ_le (by decide))
  generalize R.piHalf = P at hu hv u1 v1 sd0 cd0 P2 ⊢
  have hd : R.Le (R.abs (u + v + -P)) (R.ofQ (qn 4)) := by
    refine R.le_trans (R.abs_le_of_both' (x := u + v + -P) (c := P) ?_ ?_)
      (R.le_trans P2 (R.ofQ_le (by decide)))
    · exact R.le_of_le_of_eqv (R.add_le_add (R.add_le_add hu hv) (R.le_refl _))
        (RE.eqvQ [P] (e1 := .add (.add (.var 0) (.var 0)) (.neg (.var 0))) (e2 := .var 0) (by decide +kernel))
    · refine R.le_of_eqv_of_le (RE.eqvQ [u, v, P] (e1 := .neg (.add (.add (.var 0) (.var 1))
          (.neg (.var 2)))) (e2 := .add (.var 2) (.neg (.add (.var 0) (.var 1)))) (by decide +kernel)) ?_
      refine R.le_trans (R.add_le_add (R.le_refl P) (R.neg_le_neg (R.add_le_add u0 v0)))
        (R.le_of_eqv ?_)
      exact RE.eqvQ [P] (e1 := .add (.var 0) (.neg (.add (.const 0) (.const 0)))) (e2 := .var 0) (by decide +kernel)
  have d0 := R.eqv_zero_of_sin_cos hd sd0 cd0
  exact R.eqv_trans (RE.eqvQ [u + v, P] (e1 := .var 0)
    (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) (by decide +kernel))
    (R.eqv_trans (R.add_respects d0 (R.eqv_refl _)) (RE.eqvQ [P]
      (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) (by decide +kernel)))

namespace C

/-- `u ≥ 0` from `x u = 1`, `x ≥ 1`. -/
theorem thrs_u_nonneg {x u : Q} (hu : Q.Eqv (x * u) 1) (hx : Q.Le (invSucc 0) x) : Q.Le 0 u := by
  refine Q.le_of_not_lt fun hlt => ?_
  have hx0 : Q.Le 0 x := Q.le_trans (Q.invSucc_nonneg 0) hx
  have h1 : Q.Le (x * u) (x * 0) := Q.mul_le_mul_left' hx0 (Q.le_of_lt hlt)
  have h2 : Q.Le 1 0 := Q.le_of_eqv_of_le hu (Q.le_of_le_of_eqv h1 (show Q.Eqv (x * 0) 0 by pring))
  exact absurd h2 (by decide)

/-- **`Im log w = π/2 − arctan u`** for `u = 1/(2t)`, `2t ≥ 1`. -/
theorem wl_im_comp {t u : Q} (hu : Q.Eqv (qn 2 * t * u) 1) (ht : Q.Le (invSucc 0) (qn 2 * t)) :
    R.Eqv (lzk (wLine (R.ofQ t)) (wLine_hd (R.ofQ t)) 0).im (R.piHalf + -R.arctan (R.ofQ u)) := by
  have hx0 : Q.Le 0 (qn 2 * t) := Q.le_trans (Q.invSucc_nonneg 0) ht
  have hu0 : Q.Le 0 u := thrs_u_nonneg hu ht
  have hts : R.Eqv (R.ofQ (qn 2 * t) * R.ofQ u) (R.ofQ 1) := R.eqv_trans (R.eqv_symm (ofQ_mul2 _ _)) (R.ofQ_eqv hu)
  have hsum : R.Eqv (R.arctan (R.ofQ (qn 2 * t)) + R.arctan (R.ofQ u)) R.piHalf :=
    R.arctan_add_algT hts (R.sin_arctan _) (R.sin_arctan _)
      (R.le_trans (R.ofQ_le (Q.invSucc_nonneg _)) (R.cos_arctan_ge _))
      (R.le_trans (R.ofQ_le (Q.invSucc_nonneg _)) (R.cos_arctan_ge _))
      (R.ofQ_le hx0) (R.ofQ_le hu0) (R.arctan_nonnegT (R.ofQ_le hx0)) (R.arctan_nonnegT (R.ofQ_le hu0))
      (R.abs_arctan_le_piHalf _) (R.abs_arctan_le_piHalf _)
  refine R.eqv_trans (wl_im_log t) ?_
  refine R.eqv_trans ?_ (R.add_respects hsum (R.eqv_refl _))
  exact RE.eqvQ [R.arctan (R.ofQ (qn 2 * t)), R.arctan (R.ofQ u)] (e1 := .var 0)
    (e2 := .add (.add (.var 0) (.var 1)) (.neg (.var 1))) (by decide +kernel)

/-- **`θ(t) = Im E(t)`**: the argument of `π^{−w}Γ(w)` on the Stirling branch, `w = ¼ + it/2`. -/
def thetaRS (t : R) : R := (phE t).im

/-- **The box of `θ(t)`** from a phase datum. -/
theorem thetaRS_box {t : Q} (D : PhaseD) (h : phOK t D) :
    R.Le (R.ofQ (phBox t D).1) (thetaRS (R.ofQ t)) ∧ R.Le (thetaRS (R.ofQ t)) (R.ofQ (phBox t D).2) :=
  phase_box D h

/-- The closed main term `θ₀(t) = (t/2)(½ log v) − (t/2) log π − t/2 + (¼ − ½)(π/2 − arctan u)`, `v = 1/16 + t²/4`,
  `u = 1/(2t)` (so `θ₀ = (t/4) log v − (t/2) log π − t/2 − π/8 + ¼ arctan(1/(2t))`). -/
def theta0 (t : Q) (v : Q) (hv : R.PosBound (R.ofQ v)) (u : Q) : R :=
  R.ofQ (invSucc 1) * R.ofQ t * (R.ofQ qhalf * R.log (R.ofQ v) hv) + -(R.ofQ (invSucc 1) * R.ofQ t * R.lpi) +
    -(R.ofQ (invSucc 1) * R.ofQ t) + R.ofQ (invSucc 3 + -qhalf) * R.piHalf + -(R.ofQ (invSucc 3 + -qhalf) * R.arctan (R.ofQ u))

/-- **The closed form of `θ`**: `θ(t) = θ₀(t) + Im ρ(w)` at rational `t ≥ 1/2`. -/
theorem thetaRS_closed {t u v : Q} (hu : Q.Eqv (qn 2 * t * u) 1) (ht : Q.Le (invSucc 0) (qn 2 * t))
    (hv : Q.Eqv (invSucc 15 + invSucc 3 * (t * t)) v) (hv1 : Q.Le (invSucc 0) v) :
    R.Eqv (thetaRS (R.ofQ t))
      (theta0 t v (R.posBound_of_ge 0 (R.ofQ_le hv1)) u + (rhoA (wLine_hd (R.ofQ t))).im) := by
  have hA := wl_im_comp hu ht
  have hL := wl_re_log hv hv1
  refine R.eqv_trans (phE_im (R.ofQ t)) ?_
  refine R.eqv_trans (R.add_respects (R.eqv_refl _) (R.add_respects (phk0_im _) (R.eqv_refl _))) ?_
  refine R.eqv_trans (R.add_respects (R.eqv_refl _) (R.add_respects (R.add_respects (R.add_respects
    (R.mul_respects (R.eqv_refl _) hA) (R.mul_respects (R.eqv_refl _) hL)) (R.eqv_refl _)) (R.eqv_refl _))) ?_
  unfold theta0
  exact RE.eqv [R.ofQ t, R.lpi, R.piHalf, R.arctan (R.ofQ u), R.log (R.ofQ v) (R.posBound_of_ge 0 (R.ofQ_le hv1)),
      (rhoA (wLine_hd (R.ofQ t))).im]
    (e1 := .add (.neg (.mul (.mul (.const (invSucc 1)) (.var 0)) (.var 1)))
      (.add (.add (.add (.mul (.add (.const (invSucc 3)) (.neg (.const qhalf))) (.add (.var 2) (.neg (.var 3))))
        (.mul (.mul (.const (invSucc 1)) (.var 0)) (.mul (.const qhalf) (.var 4))))
        (.neg (.mul (.const (invSucc 1)) (.var 0)))) (.var 5)))
    (e2 := .add (.add (.add (.add (.add (.mul (.mul (.const (invSucc 1)) (.var 0)) (.mul (.const qhalf) (.var 4)))
      (.neg (.mul (.mul (.const (invSucc 1)) (.var 0)) (.var 1))))
      (.neg (.mul (.const (invSucc 1)) (.var 0)))) (.mul (.const (invSucc 3 + -qhalf)) (.var 2)))
      (.neg (.mul (.const (invSucc 3 + -qhalf)) (.var 3)))) (.var 5))
    fun _ => by dsimp only [RE.ev]; pring

/-- **The Stirling remainder in `θ`**: `|θ(t) − θ₀(t)| ≤ rhoBd Y'` for `t ≥ 2(Y' + 1)`. -/
theorem thetaRS_rho_bd {t u v : Q} (hu : Q.Eqv (qn 2 * t * u) 1) (ht : Q.Le (invSucc 0) (qn 2 * t))
    (hv : Q.Eqv (invSucc 15 + invSucc 3 * (t * t)) v) (hv1 : Q.Le (invSucc 0) v) {Y' : Nat}
    (hY : Q.Le (qn (Y' + 1)) (invSucc 1 * t)) :
    R.Le (R.abs (thetaRS (R.ofQ t) + -theta0 t v (R.posBound_of_ge 0 (R.ofQ_le hv1)) u)) (R.ofQ (rhoBd Y')) := by
  have hrho := rhoA_im_bd (wLine_hd (R.ofQ t)) (Y' := Y') (R.le_of_le_of_eqv (R.ofQ_le hY) (ofQ_mul2 _ _))
  refine R.le_of_eqv_of_le (R.abs_respects ?_) hrho
  refine R.eqv_trans (R.add_respects (thetaRS_closed hu ht hv hv1) (R.eqv_refl _)) ?_
  exact RE.eqv [theta0 t v (R.posBound_of_ge 0 (R.ofQ_le hv1)) u, (rhoA (wLine_hd (R.ofQ t))).im]
    (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) (e2 := .var 1) fun _ => by dsimp only [RE.ev]; pring

end C

end TDLean.PureReal
