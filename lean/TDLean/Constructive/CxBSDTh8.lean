/-
  TDLean.Constructive.CxBSDTh8 -- **BSD-5: the theta transformation of the weight-2 CM form of
  `y² = x³ − x`** (Cremona 32a2, `f = η(4τ)²η(8τ)²`), choice-free.

  UNCONDITIONAL. Mellin variable `t`, `y = e^t`; series of `CxBSDTh7` (`ℓ_n = log(n+1)`, `R.lnat n`):
  * `Cx.thA_transform`: `θ_A(e^{−s}) = e^{s/2} · 2 oddT(s − log 4)`, i.e. `θ_A(1/v) = √v θ_B(v)` with
    `θ_B(v) = Σ_{n∈ℤ} e^{−π(n+1/2)²v} = 2 Σ_{k≥0} e^{−π(2k+1)²v/4}` (from `Cx.theta_u`, no new Poisson);
  * `Cx.psi1_transform`: `Ψ₁(e^{−u}/4) = e^{3u/2} Ψ₁(e^u/4)` (from `Cx.theta_u_odd` and `τ(χ₄) = 2i`), i.e.
    `θ_O(a) = a^{−3/2} θ_S(1/a)` in the classical normalisation;
  * the lattice identity `Cx.lattice_mellin` (`CxBSDTh7`);
  * **`Cx.F32_transform`**: with **`F(y) = θ_A(8y) Ψ₁(2y)`** (`Cx.F32 t`, `y = e^t`), where
    `θ_A(x) = Σ_{n∈ℤ} (−1)^n e^{−πn²x}` and `Ψ₁(x) = Σ_{m≥1} χ₄(m) m e^{−πm²x} = 4θ_O(16x)`, so that
    `F(y) = θ_A(8y)·4θ_O(32y) = Σ_{a ≡ 1 (4), c ∈ ℤ} (−1)^c a e^{−2π(a² + 4c²)y}` is the classical
    `TDLean.Millennium.BSD.Theta.F`: **`F(1/(32y)) = 32 y² F(y)`**;
  * **`Cx.Phi32_feq`**: with `Φ(u) = F(e^u/√32)` (`Cx.Phi32`), **`Φ(−u) = e^{2u} Φ(u)` for every real `u`**.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBSDTh7
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## `θ_A` against `ψ` -/

/-- `Σ_{k≥0} e^{−π(2k+2)²e^x}`. -/
def evenT (x : R) : Cx :=
  dLim (fun k => qt x ((1 + 1) * k + 1)) (dbound_res (qt_dbound (R.abs_le_bound1 x)) 1 1)

theorem psiJ_split (x : R) : Eqv (psiJ x) (oddT x + evenT x) :=
  eqv_trans (dLim_regroup _ 1) (esum2 _)

theorem evenT_eq (x : R) : Eqv (evenT x) (psiJ (x + R.lnat 3)) :=
  dLim_congr _ _ fun k => eqv_trans (qt_one x _) (eqv_trans (eqv_symm (gq_pts _ 1 _ (Eq.refl _)))
    (eqv_trans (gq_congr _ (by push_cast; iring)) (eqv_trans (gq_pts _ 4 k (Eq.refl _)) (eqv_symm (qt_scale x 3 k)))))

theorem bsgn_odd (k : Nat) : bsgn ((((1 + 1) * k + 0 : Nat) : Int) + 1) = -1 := by simp only [bsgn]; omega
theorem bsgn_even (k : Nat) : bsgn ((((1 + 1) * k + 1 : Nat) : Int) + 1) = 1 := by simp only [bsgn]; omega

theorem thA_series (x : R) : Eqv (dLim (thAterm x) (thAterm_dbound x)) (-oddT x + evenT x) := by
  refine eqv_trans (dLim_regroup _ 1) (eqv_trans (esum2 _) (add_respects ?_ ?_))
  · refine eqv_trans (dLim_congr _ (DBound_neg (dbound_res (qt_dbound (R.abs_le_bound1 x)) 1 0)) fun k => ?_)
      (dLim_neg _ _)
    show Eqv (ofZ (bsgn ((((1 + 1) * k + 0 : Nat) : Int) + 1)) * qt x ((1 + 1) * k + 0)) _
    rw [bsgn_odd]
    exact eqv_trans (mul_respects (ofZ_negE 1) (eqv_refl _)) (eqv_trans (mul_respects (neg_respects ofZ_one)
      (eqv_refl _)) (CE.eqv [qt x ((1 + 1) * k + 0)] (e1 := .mul (.neg (.const 1)) (.var 0)) (e2 := .neg (.var 0))
        (fun v => by cering) (fun v => by cering)))
  · refine dLim_congr _ _ fun k => ?_
    show Eqv (ofZ (bsgn ((((1 + 1) * k + 1 : Nat) : Int) + 1)) * qt x ((1 + 1) * k + 1)) _
    rw [bsgn_even]
    exact eqv_trans (mul_respects ofZ_one (eqv_refl _)) (CE.eqv [qt x ((1 + 1) * k + 1)]
      (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) (fun v => by cering) (fun v => by cering))

/-- `θ = 1 + 2ψ` at `e^u` and `e^{−u}`: `e^{u/2} θ(e^u) = θ(e^{−u})`. -/
theorem theta_psiJ (u : R) : Eqv (ofR (R.exp (R.ofQ (invSucc 1) * u)) * Th (psiJ u)) (Th (psiJ (-u))) :=
  theta_u (R.abs_le_bound1 u) _ _

theorem l3_eq : R.Eqv (R.lnat 3) (R.ofQ (mq 2) * R.lnat 1) := lnat_pow2 2
theorem l7_eq : R.Eqv (R.lnat 7) (R.ofQ (mq 3) * R.lnat 1) := lnat_pow2 3
theorem l31_eq : R.Eqv (R.lnat 31) (R.ofQ (mq 5) * R.lnat 1) := lnat_pow2 5

/-- `e^{a/2}·2 = e^{s/2}` for `a = s − log 4`. -/
theorem half_shift (s : R) :
    Eqv (ofR (R.exp (R.ofQ (invSucc 1) * (s + -R.lnat 3))) * ofR (R.ofQ (mq 2))) (ofR (R.exp (R.ofQ (invSucc 1) * s))) := by
  refine eqv_trans (eqv_symm (ofR_mul' _ _)) (ofR_respects' ?_)
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_symm (R.exp_lnat 1))) (R.eqv_trans (R.eqv_symm (R.exp_add _ _))
    (R.exp_respects ?_))
  refine R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) (R.add_respects (R.eqv_refl _) (R.neg_respects l3_eq)))
    (R.eqv_refl _)) ?_
  exact RE.eqv [s, R.lnat 1] (e1 := .add (.mul (.const (invSucc 1)) (.add (.var 0) (.neg (.mul (.const (mq 2)) (.var 1)))))
    (.var 1)) (e2 := .mul (.const (invSucc 1)) (.var 0)) fun v => by qrz

theorem thA_alg (Pm Ps Om Pa Pss Oa ea es : Cx)
    (hOm : Eqv Om (Ps + -Pm))
    (h1 : Eqv (ofR (R.ofQ 1) + (Pm + Pm)) (ea * (ofR (R.ofQ 1) + (Pa + Pa))))
    (h2 : Eqv (ofR (R.ofQ 1) + (Ps + Ps)) (es * (ofR (R.ofQ 1) + (Pss + Pss))))
    (hPa : Eqv Pa (Oa + Pss)) (hes : Eqv (ea * ofR (R.ofQ (mq 2))) es) :
    Eqv (ofR (R.ofQ 1) + ofR (R.ofQ 2) * (-Om + Pm)) (es * (ofR (R.ofQ 2) * Oa)) := by
  have e1 : Eqv (ofR (R.ofQ 1) + ofR (R.ofQ 2) * (-Om + Pm))
      (ofR (R.ofQ 2) * (ofR (R.ofQ 1) + (Pm + Pm)) + -(ofR (R.ofQ 1) + (Ps + Ps))) := by
    refine eqv_trans (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (add_respects (neg_respects hOm) (eqv_refl _)))) ?_
    exact CE.eqv [Pm, Ps] (e1 := .add (.const 1) (.mul (.const 2) (.add (.neg (.add (.var 1) (.neg (.var 0)))) (.var 0))))
      (e2 := .add (.mul (.const 2) (.add (.const 1) (.add (.var 0) (.var 0)))) (.neg (.add (.const 1) (.add (.var 1) (.var 1)))))
      (fun v => by cering) (fun v => by cering)
  refine eqv_trans e1 (eqv_trans (add_respects (mul_respects (eqv_refl _) (eqv_trans h1 (mul_respects (eqv_refl _)
    (add_respects (eqv_refl _) (add_respects hPa hPa))))) (neg_respects (eqv_trans h2 (mul_respects (eqv_symm hes)
      (eqv_refl _))))) ?_)
  refine eqv_trans ?_ (mul_respects hes (eqv_refl _))
  exact CE.eqv [Oa, Pss, ea] (e1 := .add (.mul (.const 2) (.mul (.var 2) (.add (.const 1) (.add (.add (.var 0) (.var 1))
      (.add (.var 0) (.var 1)))))) (.neg (.mul (.mul (.var 2) (.const (mq 2))) (.add (.const 1) (.add (.var 1) (.var 1))))))
    (e2 := .mul (.mul (.var 2) (.const (mq 2))) (.mul (.const 2) (.var 0))) (fun v => by cering) (fun v => by cering)

/-- **`θ_A(e^{−s}) = e^{s/2} · 2 Σ_{k≥0} e^{−π(2k+1)²e^{s}/4}`**: `θ_A(1/v) = √v θ_B(v)`. -/
theorem thA_transform (s : R) :
    Eqv (thAt (-s)) (ofR (R.exp (R.ofQ (invSucc 1) * s)) * (ofR (R.ofQ 2) * oddT (s + -R.lnat 3))) := by
  have hOm : Eqv (oddT (-s)) (psiJ (-s) + -psiJ (-(s + -R.lnat 3))) := by
    refine eqv_trans (CE.eqv [oddT (-s), evenT (-s)] (e1 := .var 0)
      (e2 := .add (.add (.var 0) (.var 1)) (.neg (.var 1))) (fun v => by cering) (fun v => by cering))
      (add_respects (eqv_symm (psiJ_split _)) (neg_respects (eqv_trans (evenT_eq _) (psiJ_respects ?_))))
    exact RE.eqv [s, R.lnat 3] (e1 := .add (.neg (.var 0)) (.var 1)) (e2 := .neg (.add (.var 0) (.neg (.var 1))))
      fun v => by qring
  have hPm : Eqv (evenT (-s)) (psiJ (-(s + -R.lnat 3))) :=
    eqv_trans (evenT_eq _) (psiJ_respects (RE.eqv [s, R.lnat 3] (e1 := .add (.neg (.var 0)) (.var 1))
      (e2 := .neg (.add (.var 0) (.neg (.var 1)))) fun v => by qring))
  have hPa : Eqv (psiJ (s + -R.lnat 3)) (oddT (s + -R.lnat 3) + psiJ s) :=
    eqv_trans (psiJ_split _) (add_respects (eqv_refl _) (eqv_trans (evenT_eq _) (psiJ_respects
      (RE.eqv [s, R.lnat 3] (e1 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) (e2 := .var 0) fun v => by qring))))
  unfold thAt
  refine eqv_trans (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (eqv_trans (thA_series _)
    (add_respects (eqv_refl _) hPm)))) ?_
  exact thA_alg _ _ _ _ _ _ _ _ hOm (eqv_symm (theta_psiJ _)) (eqv_symm (theta_psiJ _)) hPa (half_shift s)

/-! ## `Ψ₁` -/

/-- **`Ψ₁(e^{−u}/4) = e^{3u/2} Ψ₁(e^u/4)`**. -/
theorem psi1_transform (u : R) :
    Eqv (psiC4 (-u + -R.lnat 3)) (ofR (R.exp (R.ofQ (mq 3 * invSucc 1) * u)) * psiC4 (u + -R.lnat 3)) := by
  have T := theta_u_odd 3 chi4v chi4_bd (by decide) (by decide) chi4_gauss (by decide) u
    (dbound_ofZ_mul (z := fun i => vN 3 chi4v (i + 1)) (fun i => vN_bd' 3 chi4v chi4_bd (i + 1))
      (qto_dbound (R.abs_le_bound1 (-u + -R.lnat 3))))
    (dbound_ofZ_mul (z := fun i => vN 3 chi4v (i + 1)) (fun i => vN_bd' 3 chi4v chi4_bd (i + 1))
      (qto_dbound (R.abs_le_bound1 (u + -R.lnat 3))))
  change Eqv (psiC4 (-u + -R.lnat 3)) (ofR _ * (tauN 3 chi4v * psiC4 (u + -R.lnat 3))) at T
  refine eqv_trans T ?_
  have e : Eqv (ofR (R.exp (R.ofQ (mq 3 * invSucc 1) * (u + -R.lnat 3))))
      (ofR (R.exp (R.ofQ (mq 3 * invSucc 1) * u)) * ofR (R.exp (-(R.ofQ (mq 3 * invSucc 1) * R.lnat 3)))) :=
    eqv_trans (ofR_respects' (R.eqv_trans (R.exp_respects (RE.eqv [u, R.lnat 3]
      (e1 := .mul (.const (mq 3 * invSucc 1)) (.add (.var 0) (.neg (.var 1))))
      (e2 := .add (.mul (.const (mq 3 * invSucc 1)) (.var 0)) (.neg (.mul (.const (mq 3 * invSucc 1)) (.var 1))))
      fun v => by qring)) (R.exp_add _ _))) (ofR_mul' _ _)
  have eps := epsO_one_chi4
  unfold epsO at eps
  refine eqv_trans (mul_respects e (eqv_refl _)) ?_
  refine eqv_trans (CE.eqv [ofR (R.exp (R.ofQ (mq 3 * invSucc 1) * u)), ofR (R.exp (-(R.ofQ (mq 3 * invSucc 1) * R.lnat 3))),
    tauN 3 chi4v, psiC4 (u + -R.lnat 3)] (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
    (e2 := .mul (.var 0) (.mul (.mul (.var 2) (.var 1)) (.var 3))) (fun v => by cering) (fun v => by cering)) ?_
  refine mul_respects (eqv_refl _) (eqv_trans (mul_respects eps (eqv_refl _)) ?_)
  exact CE.eqv [psiC4 (u + -R.lnat 3)] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) (fun v => by cering)
    (fun v => by cering)


/-! ## The functional equation -/

/-- **`F(y) = θ_A(8y) Ψ₁(2y) = θ_A(8y)·4θ_O(32y)`** at `y = e^t`. -/
def F32 (t : R) : Cx := thAt (t + R.lnat 7) * psiC4 (t + R.lnat 1)

theorem F32_respects {t t' : R} (h : R.Eqv t t') : Eqv (F32 t) (F32 t') :=
  mul_respects (thAt_respects (R.add_respects h (R.eqv_refl _))) (psiC4_respects (R.add_respects h (R.eqv_refl _)))

theorem fe_scalar (t : R) :
    Eqv ((ofR (R.exp (R.ofQ (invSucc 1) * (t + R.lnat 3))) * ofR (R.ofQ 2)) *
        ofR (R.exp (R.ofQ (mq 3 * invSucc 1) * (t + R.lnat 3))))
      (ofR (R.ofQ (mq 32)) * ofR (R.exp (R.ofQ (mq 2) * t))) := by
  have e : R.Eqv (R.exp (R.ofQ (invSucc 1) * (t + R.lnat 3)) * R.exp (R.ofQ (mq 3 * invSucc 1) * (t + R.lnat 3)))
      (R.exp (R.ofQ (mq 2) * t) * R.ofQ (mq 16)) := by
    refine R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects ?_) (R.eqv_trans (R.exp_add _ _)
      (R.mul_respects (R.eqv_refl _) (R.exp_mul_lnat 1 4))))
    refine R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) (R.add_respects (R.eqv_refl _) l3_eq))
      (R.mul_respects (R.eqv_refl _) (R.add_respects (R.eqv_refl _) l3_eq))) ?_
    exact RE.eqv [t, R.lnat 1] (e1 := .add (.mul (.const (invSucc 1)) (.add (.var 0) (.mul (.const (mq 2)) (.var 1))))
      (.mul (.const (mq 3 * invSucc 1)) (.add (.var 0) (.mul (.const (mq 2)) (.var 1)))))
      (e2 := .add (.mul (.const (mq 2)) (.var 0)) (.mul (.const (mq 4)) (.var 1))) fun v => by qrz
  have e' : Eqv (ofR (R.exp (R.ofQ (invSucc 1) * (t + R.lnat 3))) * ofR (R.exp (R.ofQ (mq 3 * invSucc 1) * (t + R.lnat 3))))
      (ofR (R.exp (R.ofQ (mq 2) * t)) * ofR (R.ofQ (mq 16))) :=
    eqv_trans (eqv_symm (ofR_mul' _ _)) (eqv_trans (ofR_respects' e) (ofR_mul' _ _))
  refine eqv_trans (CE.eqv [ofR (R.exp (R.ofQ (invSucc 1) * (t + R.lnat 3))), ofR (R.exp (R.ofQ (mq 3 * invSucc 1) * (t + R.lnat 3)))]
    (e1 := .mul (.mul (.var 0) (.const 2)) (.var 1)) (e2 := .mul (.const 2) (.mul (.var 0) (.var 1)))
    (fun v => by cering) (fun v => by cering)) (eqv_trans (mul_respects (eqv_refl _) e') ?_)
  exact CE.eqv [ofR (R.exp (R.ofQ (mq 2) * t))] (e1 := .mul (.const 2) (.mul (.var 0) (.const (mq 16))))
    (e2 := .mul (.const (mq 32)) (.var 0)) (fun v => by cering) (fun v => by cering)

/-- **The theta transformation of `y² = x³ − x`, `y`-form**: `F(1/(32y)) = 32 y² F(y)` at `y = e^t`
(`1/(32y) = e^{−t − log 32}`). -/
theorem F32_transform (t : R) :
    Eqv (F32 (-t + -R.lnat 31)) (ofR (R.ofQ (mq 32)) * (ofR (R.exp (R.ofQ (mq 2) * t)) * F32 t)) := by
  have r1 : R.Eqv (-t + -R.lnat 31 + R.lnat 7) (-(t + R.lnat 3)) := by
    refine R.eqv_trans (R.add_respects (R.add_respects (R.eqv_refl _) (R.neg_respects l31_eq)) l7_eq)
      (R.eqv_trans ?_ (R.neg_respects (R.add_respects (R.eqv_refl _) (R.eqv_symm l3_eq))))
    exact RE.eqv [t, R.lnat 1] (e1 := .add (.add (.neg (.var 0)) (.neg (.mul (.const (mq 5)) (.var 1))))
      (.mul (.const (mq 3)) (.var 1))) (e2 := .neg (.add (.var 0) (.mul (.const (mq 2)) (.var 1)))) fun v => by qrz
  have r2 : R.Eqv (-t + -R.lnat 31 + R.lnat 1) (-(t + R.lnat 3) + -R.lnat 3) := by
    refine R.eqv_trans (R.add_respects (R.add_respects (R.eqv_refl _) (R.neg_respects l31_eq)) (R.eqv_refl _))
      (R.eqv_trans ?_ (R.add_respects (R.neg_respects (R.add_respects (R.eqv_refl _) (R.eqv_symm l3_eq)))
        (R.neg_respects (R.eqv_symm l3_eq))))
    exact RE.eqv [t, R.lnat 1] (e1 := .add (.add (.neg (.var 0)) (.neg (.mul (.const (mq 5)) (.var 1)))) (.var 1))
      (e2 := .add (.neg (.add (.var 0) (.mul (.const (mq 2)) (.var 1)))) (.neg (.mul (.const (mq 2)) (.var 1))))
      fun v => by qrz
  have r3 : R.Eqv (t + R.lnat 3 + -R.lnat 3) t :=
    RE.eqv [t, R.lnat 3] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 1))) (e2 := .var 0) fun v => by qring
  have A := eqv_trans (thAt_respects r1) (eqv_trans (thA_transform _) (mul_respects (eqv_refl _)
    (mul_respects (eqv_refl _) (oddT_respects r3))))
  have P := eqv_trans (psiC4_respects r2) (eqv_trans (psi1_transform _) (mul_respects (eqv_refl _) (psiC4_respects r3)))
  unfold F32
  refine eqv_trans (mul_respects A P) ?_
  refine eqv_trans (CE.eqv [ofR (R.exp (R.ofQ (invSucc 1) * (t + R.lnat 3))), oddT t,
    ofR (R.exp (R.ofQ (mq 3 * invSucc 1) * (t + R.lnat 3))), psiC4 t]
    (e1 := .mul (.mul (.var 0) (.mul (.const 2) (.var 1))) (.mul (.var 2) (.var 3)))
    (e2 := .mul (.mul (.mul (.var 0) (.const 2)) (.var 2)) (.mul (.var 1) (.var 3))) (fun v => by cering) (fun v => by cering)) ?_
  refine eqv_trans (mul_respects (fe_scalar t) (lattice_mellin t)) ?_
  exact mul_assoc _ _ _

/-- **`Φ(u) = F(e^u/√32)`** (`√32 = e^{(5/2) log 2}`). -/
def Phi32 (u : R) : Cx := F32 (u + -(R.ofQ (mq 5 * invSucc 1) * R.lnat 1))

/-- **The theta functional equation of the CM form of `y² = x³ − x`**: `Φ(−u) = e^{2u} Φ(u)` for every real `u`. -/
theorem Phi32_feq (u : R) : Eqv (Phi32 (-u)) (ofR (R.exp (R.ofQ (mq 2) * u)) * Phi32 u) := by
  unfold Phi32
  have r : R.Eqv (-u + -(R.ofQ (mq 5 * invSucc 1) * R.lnat 1))
      (-(u + -(R.ofQ (mq 5 * invSucc 1) * R.lnat 1)) + -R.lnat 31) := by
    refine R.eqv_trans ?_ (R.add_respects (R.eqv_refl _) (R.neg_respects (R.eqv_symm l31_eq)))
    exact RE.eqv [u, R.lnat 1] (e1 := .add (.neg (.var 0)) (.neg (.mul (.const (mq 5 * invSucc 1)) (.var 1))))
      (e2 := .add (.neg (.add (.var 0) (.neg (.mul (.const (mq 5 * invSucc 1)) (.var 1)))))
        (.neg (.mul (.const (mq 5)) (.var 1)))) fun v => by qrz
  refine eqv_trans (F32_respects r) (eqv_trans (F32_transform _) ?_)
  have e : Eqv (ofR (R.ofQ (mq 32)) * ofR (R.exp (R.ofQ (mq 2) * (u + -(R.ofQ (mq 5 * invSucc 1) * R.lnat 1)))))
      (ofR (R.exp (R.ofQ (mq 2) * u))) := by
    refine eqv_trans (eqv_symm (ofR_mul' _ _)) (ofR_respects' ?_)
    refine R.eqv_trans (R.mul_respects (R.eqv_symm (R.exp_mul_lnat 1 5)) (R.eqv_refl _)) (R.eqv_trans
      (R.eqv_symm (R.exp_add _ _)) (R.exp_respects ?_))
    exact RE.eqv [u, R.lnat 1] (e1 := .add (.mul (.const (mq 5)) (.var 1))
      (.mul (.const (mq 2)) (.add (.var 0) (.neg (.mul (.const (mq 5 * invSucc 1)) (.var 1))))))
      (e2 := .mul (.const (mq 2)) (.var 0)) fun v => by qrz
  exact eqv_trans (eqv_symm (mul_assoc _ _ _)) (mul_respects e (eqv_refl _))

end Cx

end TDLean.Constructive
