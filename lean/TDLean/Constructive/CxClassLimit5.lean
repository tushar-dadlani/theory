/-
  TDLean.Constructive.CxClassLimit5 -- **C2, part 5: the class sum as a half-line integral of `π eᵘ Θ(u)`,
  and the Poisson symmetry of that integrand**, choice-free.

  With `M = P + 1`, `ℓ = log M` (`R.lnat P`) and a weight `z` on `(ℤ/M)²`, put

    **`Cx.fT P z u = π eᵘ · cgTh P z u`**  `= π eᵘ Σ_{α} z(α mod M) α e^{−π|α|²eᵘ}`

  (`cgTh` of `CxClassLimit`, defined for every real `u`). UNCONDITIONAL:
  * congruences: `Cx.cgTh_resp` (in `u`), `Cx.Th1_resp`, `Cx.Cls1_resp` (in `y`, any lower bounds);
  * **`Cx.phiC_fT`**: at `y = eᵗ` the summed lattice integrand of `CxClassLimit4` is
    `Σ_a Σ_b phiC a b x = fT P (cgPt r s) (t + |x|)` (the `Th1` congruence in `y` plus `Cx.Th1_cgTh`);
  * **`Cx.Cls1_fT`**: **`Cls1 P r s (eᵗ) = ∫_0^∞ fT P (cgPt r s) (σ + t) dσ`** `= π ∫_t^∞ eᵘ Θ_{r,s}(u) du`,
    for any continuity/decay data of the shifted integrand;
  * **`Cx.fT_poisson`**: `fT P z v = (−i/M) · fT P ẑ (−v − 2ℓ)`, `ẑ = cgFt P z` (from `Cx.cgTh_transform`);
  * **`Cx.fT_lin`**: `fT P z u = Σ_{k,l<M} z(k,l) fT P (cgPt k l) u`.

  Continued in `CxClassLimit6` (continuity and two-sided decay of `fT`, the exact fixed-`t` identity and the
  class limit).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxClassLimit4
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Congruences in the Mellin variable -/

theorem Psw41_resp (w : Nat → Int) (hw : ∀ i, -1 ≤ w i ∧ w i ≤ 1) {t t' : R} (e : R.Eqv t t') :
    Eqv (Psw41 w hw t) (Psw41 w hw t') :=
  dLim_congr _ _ fun m => mul_respects (eqv_refl _) (qt_respects41 e m)

theorem Pso41_resp (w : Nat → Int) (hw : ∀ i, -1 ≤ w i ∧ w i ≤ 1) {t t' : R} (e : R.Eqv t t') :
    Eqv (Pso41 w hw t) (Pso41 w hw t') :=
  dLim_congr _ _ fun m => mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (qt_respects41 e m))

theorem Ecl41_resp (P c : Nat) {t t' : R} (e : R.Eqv t t') : Eqv (Ecl41 P c t) (Ecl41 P c t') :=
  add_respects (eqv_refl _) (add_respects (Psw41_resp _ _ e) (Psw41_resp _ _ e))

theorem Ocl41_resp (P c : Nat) {t t' : R} (e : R.Eqv t t') : Eqv (Ocl41 P c t) (Ocl41 P c t') :=
  add_respects (Pso41_resp _ _ e) (neg_respects (Pso41_resp _ _ e))

/-- **`cgTh` respects equality of the Mellin variable.** -/
theorem cgTh_resp (P : Nat) (z : Nat → Nat → Cx) {t t' : R} (e : R.Eqv t t') :
    Eqv (cgTh P z t) (cgTh P z t') :=
  esum_respects' fun r _ => esum_respects' fun s _ => mul_respects (eqv_refl _)
    (add_respects (mul_respects (Ocl41_resp P r e) (Ecl41_resp P s e))
      (mul_respects (eqv_refl _) (mul_respects (Ecl41_resp P r e) (Ocl41_resp P s e))))

/-- **The integrand** `π eᵘ cgTh P z u`. -/
def fT (P : Nat) (z : Nat → Nat → Cx) (u : R) : Cx := ofR (R.pi * R.exp u) * cgTh P z u

theorem fT_resp (P : Nat) (z : Nat → Nat → Cx) {u u' : R} (e : R.Eqv u u') : Eqv (fT P z u) (fT P z u') :=
  mul_respects (ofR_respects' (R.mul_respects (R.eqv_refl _) (R.exp_respects e))) (cgTh_resp P z e)

theorem fT_wcongr (P : Nat) {z z' : Nat → Nat → Cx} (h : ∀ r s, Eqv (z r s) (z' r s)) (u : R) :
    Eqv (fT P z u) (fT P z' u) :=
  mul_respects (eqv_refl _) (cgTh_congr P h u)

/-! ## Congruences in `y` -/

theorem gq_resp {y y' : R} (e : R.Eqv y y') (N : Int) : Eqv (gq y N) (gq y' N) :=
  ofR_respects' (R.exp_respects (R.neg_respects (R.mul_respects (R.eqv_refl _) e)))

theorem clThS_resp (P r s : Nat) {y y' : R} (e : R.Eqv y y') (a b : Int) :
    Eqv (clThS P r s y a b) (clThS P r s y' a b) :=
  add_respects
    (mul_respects (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (gq_resp e _)))
      (mul_respects (eqv_refl _) (gq_resp e _)))
    (mul_respects (eqv_refl _) (mul_respects (mul_respects (eqv_refl _) (gq_resp e _))
      (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (gq_resp e _)))))

/-- **The lattice theta integrand respects equality of `y`** (with any lower bounds). -/
theorem Th1_resp (P r s : Nat) {L L' : Nat} {y y' : R} (e : R.Eqv y y') (hy : R.Le (R.ofQ (invSucc L)) y)
    (hy' : R.Le (R.ofQ (invSucc L')) y') : Eqv (Th1 P r s hy) (Th1 P r s hy') := by
  unfold Th1
  exact bzs_congr _ _ fun a => bzs_congr _ _ fun b => clThS_resp P r s e a b

theorem cgS_resp (P r s : Nat) {y y' : R} (e : R.Eqv y y') (a b : Int) :
    Eqv (cgS P r s y a b) (cgS P r s y' a b) :=
  mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (mul_respects (eqv_refl _)
    (mul_respects (gq_resp e _) (gq_resp e _))))

/-- **The class sum respects equality of `y`** (with any lower bounds). -/
theorem Cls1_resp (P r s : Nat) {L L' : Nat} {y y' : R} (e : R.Eqv y y') (hy : R.Le (R.ofQ (invSucc L)) y)
    (hy' : R.Le (R.ofQ (invSucc L')) y') : Eqv (Cls1 P r s hy) (Cls1 P r s hy') := by
  unfold Cls1
  exact bzs_congr _ _ fun a => bzs_congr _ _ fun b => cgS_resp P r s e a b

/-! ## The summed integrand is `fT` -/

/-- **At `y = eᵗ`, `Σ_a Σ_b phiC a b x = fT P (cgPt r s) (t + |x|)`.** -/
theorem phiC_fT (P r s : Nat) (hr : r < P + 1) (hs : s < P + 1) (t : R) {L : Nat}
    (hy : R.Le (R.ofQ (invSucc L)) (R.exp t)) (x : R) :
    Eqv (tsumF (hbOut (phiC P r s (R.exp t)) (hb_tpb_in (phiC_dom hy P r s))) (hb_tpb_out (phiC_dom hy P r s)) x)
      (fT P (cgPt r s) (t + R.abs x)) := by
  have ee : R.Eqv (R.exp t * R.exp (R.abs x)) (R.exp (t + R.abs x)) := R.eqv_symm (R.exp_add _ _)
  have hY := yexp_ge hy (R.abs x) (R.abs_nonneg x)
  have hY' : R.Le (R.ofQ (invSucc L)) (R.exp (t + R.abs x)) := R.le_trans hY (R.le_of_eqv ee)
  refine eqv_trans (phiC_sum P r s hy x) (mul_respects (ofR_respects' (R.mul_respects (R.eqv_refl _) ee)) ?_)
  exact eqv_trans (Th1_resp P r s ee hY hY') (Th1_cgTh P r s hr hs _ hY')

/-- **The class sum as a half-line integral**: `Cls1 P r s (eᵗ) = ∫_0^∞ fT P (cgPt r s) (σ + t) dσ`. -/
theorem Cls1_fT (P r s : Nat) (hr : r < P + 1) (hs : s < P + 1) (t : R) {L : Nat}
    (hy : R.Le (R.ofQ (invSucc L)) (R.exp t)) {ω : Nat → Nat → Nat} {K : Nat}
    (hU : LocUC (fun σ => fT P (cgPt r s) (σ + t)) ω) (hD : RDecay (fun σ => fT P (cgPt r s) (σ + t)) K) :
    Eqv (Cls1 P r s hy) (HInt (fun σ => fT P (cgPt r s) (σ + t)) hU hD) := by
  refine eqv_trans (Cls1_int P r s hy) ?_
  unfold ClsInt
  refine HInt_congr_nonneg _ _ _ _ fun u hu => eqv_trans (phiC_fT P r s hr hs t hy u) (fT_resp _ _ ?_)
  refine R.eqv_trans (R.add_respects (R.eqv_refl _) (R.abs_of_nonneg hu)) ?_
  exact RE.eqv [t, u] (e1 := .add (.var 0) (.var 1)) (e2 := .add (.var 1) (.var 0)) fun v => by qring

/-! ## The Poisson symmetry of the integrand -/

/-- `−i/M`. -/
abbrev cDM (P : Nat) : Cx := ofR (R.ofQ (invSucc P)) * -I

theorem fp_exp_alg (v l w : R) (hw : R.Eqv w (-v + -(l + l))) :
    R.Eqv (v + (R.ofQ (mq 3 * invSucc 1) * ((-v + -l) + -l) + R.ofQ (invSucc 1) * ((-v + -l) + -l)))
      ((-l + -l) + w) := by
  refine R.eqv_trans ?_ (R.add_respects (R.eqv_refl _) (R.eqv_symm hw))
  exact RE.eqv [v, l] (e1 := .add (.var 0) (.add (.mul (.const (mq 3 * invSucc 1))
      (.add (.add (.neg (.var 0)) (.neg (.var 1))) (.neg (.var 1))))
      (.mul (.const (invSucc 1)) (.add (.add (.neg (.var 0)) (.neg (.var 1))) (.neg (.var 1))))))
    (e2 := .add (.add (.neg (.var 1)) (.neg (.var 1))) (.add (.neg (.var 0)) (.neg (.add (.var 1) (.var 1)))))
    fun v => by
      simp only [RE.ev]; generalize v 0 = x0; generalize v 1 = x1; unfold Q.Eqv mq ofInt invSucc
      simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den]; push_cast; iring

/-- The real constant: `π eᵛ · e^{(3/2)w′} e^{(1/2)w′} · M = (1/M) · π e^w` (`w′ = −v − 2ℓ = w`). -/
theorem fp_real (P : Nat) (v w : R) (hw : R.Eqv w (-v + -(R.lnat P + R.lnat P))) :
    R.Eqv ((R.pi * R.exp v) * ((R.exp (R.ofQ (mq 3 * invSucc 1) * ((-v + -R.lnat P) + -R.lnat P)) *
        R.exp (R.ofQ (invSucc 1) * ((-v + -R.lnat P) + -R.lnat P))) * R.ofQ (mq (P + 1))))
      (R.ofQ (invSucc P) * (R.pi * R.exp w)) := by
  have e1 : R.Eqv (R.exp v * (R.exp (R.ofQ (mq 3 * invSucc 1) * ((-v + -R.lnat P) + -R.lnat P)) *
      R.exp (R.ofQ (invSucc 1) * ((-v + -R.lnat P) + -R.lnat P))))
      ((R.exp (-R.lnat P) * R.exp (-R.lnat P)) * R.exp w) := by
    refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_symm (R.exp_add _ _)))
      (R.eqv_trans (R.eqv_symm (R.exp_add _ _)) ?_)
    refine R.eqv_trans (R.exp_respects (fp_exp_alg v (R.lnat P) w hw)) ?_
    exact R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.exp_add _ _) (R.eqv_refl _))
  have e2 := R.exp_neg_lnat P
  have e3 : R.Eqv ((R.pi * R.exp v) * ((R.exp (R.ofQ (mq 3 * invSucc 1) * ((-v + -R.lnat P) + -R.lnat P)) *
        R.exp (R.ofQ (invSucc 1) * ((-v + -R.lnat P) + -R.lnat P))) * R.ofQ (mq (P + 1))))
      ((R.pi * (R.exp v * (R.exp (R.ofQ (mq 3 * invSucc 1) * ((-v + -R.lnat P) + -R.lnat P)) *
        R.exp (R.ofQ (invSucc 1) * ((-v + -R.lnat P) + -R.lnat P))))) * R.ofQ (mq (P + 1))) :=
    RE.eqv [R.pi, R.exp v, R.exp (R.ofQ (mq 3 * invSucc 1) * ((-v + -R.lnat P) + -R.lnat P)),
      R.exp (R.ofQ (invSucc 1) * ((-v + -R.lnat P) + -R.lnat P))]
      (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.mul (.var 2) (.var 3)) (.const (mq (P + 1)))))
      (e2 := .mul (.mul (.var 0) (.mul (.var 1) (.mul (.var 2) (.var 3)))) (.const (mq (P + 1)))) fun v => by qring
  refine R.eqv_trans e3 (R.eqv_trans (R.mul_respects (R.mul_respects (R.eqv_refl _)
    (R.eqv_trans e1 (R.mul_respects (R.mul_respects e2 e2) (R.eqv_refl _)))) (R.eqv_refl _)) ?_)
  exact RE.eqv [R.pi, R.exp w]
    (e1 := .mul (.mul (.var 0) (.mul (.mul (.const (invSucc P)) (.const (invSucc P))) (.var 1))) (.const (mq (P + 1))))
    (e2 := .mul (.const (invSucc P)) (.mul (.var 0) (.var 1))) fun v => by
      simp only [RE.ev]; generalize v 0 = x0; generalize v 1 = x1; unfold Q.Eqv mq ofInt invSucc
      simp only [mul_num, mul_den]; push_cast; iring

theorem fp_cx_alg (A B C m nI T : Cx) : Eqv (A * ((B * C) * (m * nI) * T)) ((A * ((B * C) * m)) * nI * T) :=
  CE.eqv [A, B, C, m, nI, T]
    (e1 := .mul (.var 0) (.mul (.mul (.mul (.var 1) (.var 2)) (.mul (.var 3) (.var 4))) (.var 5)))
    (e2 := .mul (.mul (.mul (.var 0) (.mul (.mul (.var 1) (.var 2)) (.var 3))) (.var 4)) (.var 5))
    (fun v => by cering) (fun v => by cering)

theorem fp_cx_alg3 (X nI T : Cx) (iP E : Cx) (h : Eqv X (iP * E)) :
    Eqv ((X * nI) * T) ((iP * nI) * (E * T)) := by
  refine eqv_trans (mul_respects (mul_respects h (eqv_refl _)) (eqv_refl _)) ?_
  exact CE.eqv [iP, E, nI, T] (e1 := .mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.var 3))
    (e2 := .mul (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))) (fun v => by cering) (fun v => by cering)

/-- **The Poisson symmetry of the integrand**: `fT P z v = (−i/M) · fT P (cgFt P z) (−v − 2ℓ)`. -/
theorem fT_poisson (P : Nat) (z : Nat → Nat → Cx) (v : R) :
    Eqv (fT P z v) (cDM P * fT P (cgFt P z) (-v + -(R.lnat P + R.lnat P))) := by
  have hu : R.Eqv (-(-v + -R.lnat P) + -R.lnat P) v :=
    RE.eqv [v, R.lnat P] (e1 := .add (.neg (.add (.neg (.var 0)) (.neg (.var 1)))) (.neg (.var 1)))
      (e2 := .var 0) fun v => by qring
  have hw : R.Eqv ((-v + -R.lnat P) + -R.lnat P) (-v + -(R.lnat P + R.lnat P)) :=
    RE.eqv [v, R.lnat P] (e1 := .add (.add (.neg (.var 0)) (.neg (.var 1))) (.neg (.var 1)))
      (e2 := .add (.neg (.var 0)) (.neg (.add (.var 1) (.var 1)))) fun v => by qring
  have hT := eqv_trans (cgTh_resp P z (R.eqv_symm hu)) (cgTh_transform P z (-v + -R.lnat P))
  unfold fT
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans hT (mul_respects (eqv_refl _)
    (cgTh_resp P (cgFt P z) hw)))) ?_
  refine eqv_trans (fp_cx_alg _ _ _ _ _ _) ?_
  refine fp_cx_alg3 _ _ _ _ _ ?_
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans (mul_respects (cl_ofR_mul _ _) (eqv_refl _))
    (cl_ofR_mul _ _))) (eqv_trans (cl_ofR_mul _ _) ?_)
  exact eqv_trans (ofR_respects' (fp_real P v _ (R.eqv_refl _))) (eqv_symm (cl_ofR_mul _ _))

/-! ## Linearity in the weight -/

theorem fl_alg (c z X : Cx) : Eqv (c * (z * X)) (z * (c * X)) :=
  CE.eqv [c, z, X] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.var 1) (.mul (.var 0) (.var 2)))
    (fun v => by cering) (fun v => by cering)

/-- **`fT P z u = Σ_{k,l<M} z(k,l) fT P (cgPt k l) u`.** -/
theorem fT_lin (P : Nat) (z : Nat → Nat → Cx) (u : R) :
    Eqv (fT P z u) (esum (fun k => esum (fun l => z k l * fT P (cgPt k l) u) (P + 1)) (P + 1)) := by
  unfold fT cgTh
  refine eqv_trans (mul_esum' _ _ (P + 1)) (esum_respects' fun k hk => ?_)
  refine eqv_trans (mul_esum' _ _ (P + 1)) (esum_respects' fun l hl => ?_)
  refine eqv_trans (fl_alg _ _ _) (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) ?_))
  exact eqv_symm (cgTh_pt hk hl u)

end Cx

end TDLean.Constructive

/-! ## Axiom audit -/

/-- info: 'TDLean.Constructive.Cx.cgTh_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cgTh_resp

/-- info: 'TDLean.Constructive.Cx.Th1_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Th1_resp

/-- info: 'TDLean.Constructive.Cx.Cls1_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Cls1_resp

/-- info: 'TDLean.Constructive.Cx.phiC_fT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.phiC_fT

/-- info: 'TDLean.Constructive.Cx.Cls1_fT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Cls1_fT

/-- info: 'TDLean.Constructive.Cx.fT_poisson' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fT_poisson

/-- info: 'TDLean.Constructive.Cx.fT_lin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fT_lin
