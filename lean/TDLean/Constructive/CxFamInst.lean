/-
  TDLean.Constructive.CxFamInst -- **W1295: instances of S1 — every prime `q ≥ 10007` gives `W̄_q(f ∗ f̃) ≥ 4‖f‖²` on the
  range of `PWL(5)` and `≥ 1.5‖f‖²` on the range of `PWL(6)`** (family track F1).

  STATEMENTS ABOUT EXPLICIT-FORMULA FUNCTIONALS ON THE ARITHMETIC SIDE, NOT ABOUT ZEROS; RH and GRH are open.
  Numeric inputs (all certified, no floating point): `log q ≥ 46/5` (`e^{46/5} ≤ 10007`, Taylor certificate
  `R.exp_ofQ_le`), `log N ≤ 10` for `N ≤ 22000` (`e^{10} ≥ 22000`), `√N ≤ 149` (AM–GM from `N ≤ 149²`), `log π ≤ 1.145`,
  the enclosures of `γ`, `digS = ψ(¼) + γ`, `dhDig3 = ψ(¾) + γ`, and `α ≤ ½`, `β ≤ ½ + 1/20010`.
  * **`Cx.fam_inst`**: for `q = p + 3 ≥ 10007` (no primality is used in the inequality; the averaging interpretation
    needs `q` prime), every `M ≤ 21999` and every `f ∈ PWL a`: `famWbar f q M ≥ ½·(4·Re I₀)`, i.e. in Python units
    `W̄_q ≥ 4‖f‖²`. The cutoff `n ≤ 22000 < e^{10}` is the support range of `PWL(5)` (`e^{2a}` with `a = 5`; the
    vanishing of the terms beyond `e^{2a}` is Paley–Wiener, not proved here). At `q = 10007`, `a = 5` this is
    `σ = 2a/log q ≈ 1.09`, past the range `σ < 1` where single characters are numerically tight (memo §3).
  * **`Cx.fam_inst6`** (the memo's sample instance): `q ≥ 10007`, `M ≤ 162753` (`n ≤ 162754 = ⌊e^{12}⌋`, the range of
    `PWL(6)`, `σ ≈ 1.30`): `famWbar ≥ ½·(3/2·Re I₀)`, i.e. `W̄_q ≥ 1.5‖f‖²` (margin ≈ 0.04; `log q ≥ 9.211`,
    `log π ≤ 1.14474`, `log N ≤ 12`, `√N ≤ 403.43`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxFamSum
import TDLean.Constructive.CxEulerVal
import TDLean.Constructive.CxPhaseCert
import TDLean.Constructive.CxExpCert

namespace TDLean.Constructive

open Q

namespace Cx

/-- push_cast-free copy (core `push_cast` loops here). -/
local macro "qrcN" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; try iring))


/-- The Taylor degree used for `log π`. -/
abbrev famKE (y : Q) : Nat := 2 * R.bound (R.ofQ y) + 30

theorem fam_lpi_le : R.Le R.lpi (R.ofQ ⟨1145, 1000, by decide⟩) :=
  lpi_hi (K := famKE ⟨1145, 1000, by decide⟩) (by decide +kernel) (by decide +kernel)

/-- `log q ≥ 46/5` for `q ≥ 10007`. -/
theorem fam_lg_q (p : Nat) (hp : 10004 ≤ p) : R.Le (R.ofQ ⟨46, 5, by decide⟩) (R.lg (p + 3)) := by
  have h1 : R.Le (R.ofQ ⟨46, 5, by decide⟩) (R.lnat 10006) := by
    apply R.le_of_exp_le
    refine R.le_trans (R.exp_ofQ_le ⟨46, 5, by decide⟩ (K := 60) (by decide +kernel)) ?_
    refine R.le_trans (R.ofQ_le (by decide +kernel : Q.Le _ (mq 10007))) (R.le_of_eqv (R.eqv_symm (R.exp_lnat 10006)))
  exact R.le_trans h1 (R.lnat_le (by omega))

/-- `log N ≤ 10` for `N = M + 1 ≤ 22000`. -/
theorem fam_lnat_M (M : Nat) (hM : M ≤ 21999) : R.Le (R.lnat M) (R.ofQ (mq 10)) := by
  have h1 : R.Le (R.lnat 21999) (R.ofQ (mq 10)) := by
    apply R.le_of_exp_le
    refine R.le_trans (R.le_of_eqv (R.exp_lnat 21999)) (R.le_trans (R.ofQ_le (by decide +kernel : Q.Le (mq (21999 + 1)) _))
      (R.exp_ofQ_ge (mq 10) (K := 80) (by decide +kernel)))
  exact R.le_trans (R.lnat_le hM) h1

/-- `√N ≤ 149` for `N = M + 1 ≤ 22000`. -/
theorem fam_sq_M (M : Nat) (hM : M ≤ 21999) : R.Le (famSq M) (R.ofQ (mq 149)) := by
  have hmono : R.Le (famSq M) (famSq 21999) :=
    R.exp_mono (R.mul_le_mul_nonneg (R.lnat_le hM) (R.ofQ_le (invSucc_nonneg 1)))
  have hsq := famSq_sq 21999
  generalize famSq 21999 = X at hmono hsq
  have s := R.mul_self_nonneg (X + -R.ofQ (mq 149))
  -- `298 X ≤ X² + 149² = 44201`
  have h298 : R.Le (R.ofQ (mq 298) * X) (R.ofQ (mq 44201)) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [X] (e1 := .mul (.const (mq 298)) (.var 0))
      (e2 := .add (.add (.mul (.var 0) (.var 0)) (.const (mq 22201))) (.neg (.mul (.add (.var 0) (.neg (.const (mq 149))))
        (.add (.var 0) (.neg (.const (mq 149))))))) fun v => by qrcN)) ?_
    refine R.le_trans (R.add_le_add (R.add_le_add (R.le_of_eqv hsq) (R.le_refl _)) (R.neg_le_neg s)) (R.le_of_eqv ?_)
    exact RE.eqv [] (e1 := .add (.add (.const (mq (21999 + 1))) (.const (mq 22201))) (.neg (.const 0))) (e2 := .const (mq 44201))
      fun v => by simp only [RE.ev]; decide
  have h2 := R.mul_le_mul_left' (R.ofQ_le (show Q.Le 0 ⟨1, 298, by decide⟩ by decide)) h298
  refine R.le_trans hmono (R.le_trans (R.le_of_eqv ?_) (R.le_trans h2 (R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _)))
    (R.ofQ_le (by decide)))))
  exact RE.eqv [X] (e1 := .var 0) (e2 := .mul (.const ⟨1, 298, by decide⟩) (.mul (.const (mq 298)) (.var 0))) fun v => by qrcN

/-- `W·ℓ ≤ w·X` for `0 ≤ w ≤ W`, `ℓ ≤ 0`, `ℓ ≤ X`. -/
theorem fam_mono_neg (w W l : Q) (X : R) (hw0 : Q.Le 0 w) (hwW : Q.Le w W) (hl : Q.Le l 0) (hX : R.Le (R.ofQ l) X) :
    R.Le (R.ofQ W * R.ofQ l) (R.ofQ w * X) := by
  have d1 : R.Le (R.ofQ 0) (R.ofQ W + -R.ofQ w) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const w) (.neg (.const w))) fun v => by qrc))
      (R.add_le_add (R.ofQ_le hwW) (R.le_refl _))
  have d2 : R.Le (R.ofQ 0) (-R.ofQ l) :=
    R.le_trans (R.le_of_eqv (R.eqv_symm (R.eqv_trans (fam_negq 0) (R.ofQ_eqv (by decide))))) (R.neg_le_neg (R.ofQ_le hl))
  have n := R.mul_nonneg d1 d2
  have m := R.mul_le_mul_left' (R.ofQ_le hw0) hX
  refine R.le_trans ?_ m
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const W) (.const l))
    (e2 := .add (.mul (.const w) (.const l)) (.neg (.mul (.add (.const W) (.neg (.const w))) (.neg (.const l))))) fun v => by qrc))
    (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg n)) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .add (.mul (.const w) (.const l)) (.neg (.const 0))) (e2 := .mul (.const w) (.const l)) fun v => by qrc

theorem fam_ae_le (p : Nat) : Q.Le (famAe (p + 3)) (invSucc 1) := by
  unfold famAe Q.Le invSucc; show ((p + 3 - 3 : Nat) : Int) * ((1 + 1 : Nat) : Int) ≤ 1 * ((2 * (p + 3 - 3 + 1) : Nat) : Int)
  push_cast; omega

theorem fam_ao_le (p : Nat) (hp : 10004 ≤ p) : Q.Le (famAo (p + 3)) ⟨10006, 20010, by decide⟩ := by
  unfold famAo Q.Le; show ((p + 3 - 1 : Nat) : Int) * ((20010 : Nat) : Int) ≤ 10006 * ((2 * (p + 3 - 3 + 1) : Nat) : Int)
  omega

abbrev famL1 : Q := ⟨-365023786847473262, 100000000000000000, by decide⟩ + -⟨57721566490153291, 100000000000000000, by decide⟩
abbrev famL2 : Q := ⟨-50864521488493932, 100000000000000000, by decide⟩ + -⟨57721566490153291, 100000000000000000, by decide⟩
abbrev famCq : Q := invSucc 10006 + invSucc 10004

theorem fam_psi_lb (D G : R) (lo hi : Q) (hD : R.Le (R.ofQ lo) D) (hG : R.Le G (R.ofQ hi)) :
    R.Le (R.ofQ (lo + -hi)) (D + -G) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (lo + -hi)) (e2 := .add (.const lo) (.neg (.const hi))) fun v => by qrc))
    (R.add_le_add hD (R.neg_le_neg hG))

theorem fam_q4 (a b c d : Q) : R.Eqv (R.ofQ (a * b + c * d)) (R.ofQ a * R.ofQ b + R.ofQ c * R.ofQ d) :=
  RE.eqv [] (e1 := .const (a * b + c * d)) (e2 := .add (.mul (.const a) (.const b)) (.mul (.const c) (.const d))) fun v => by qrc

theorem fam_q5 (a b c d e : Q) : R.Eqv (R.ofQ (a + -b + c + -(mq 2 * e))) (R.ofQ a + -R.ofQ b + R.ofQ c + -(R.ofQ (mq 2) * R.ofQ e)) :=
  RE.eqv [] (e1 := .const (a + -b + c + -(mq 2 * e)))
    (e2 := .add (.add (.add (.const a) (.neg (.const b))) (.const c)) (.neg (.mul (.const (mq 2)) (.const e)))) fun v => by qrc

theorem fam_q3 (a b c d : Q) : R.Eqv (R.ofQ (a * (b * c) * d)) (R.ofQ a * (R.ofQ b * R.ofQ c) * R.ofQ d) :=
  RE.eqv [] (e1 := .const (a * (b * c) * d)) (e2 := .mul (.mul (.const a) (.mul (.const b) (.const c))) (.const d)) fun v => by qrc

theorem fam_lin_lb' (p : Nat) (hp : 10004 ≤ p) :
    R.Le (R.ofQ (invSucc 1 * famL1 + ⟨10006, 20010, by decide⟩ * famL2))
      (R.ofQ (famAe (p + 3)) * (digS + -eulerGamma.re) + R.ofQ (famAo (p + 3)) * (dhDig3 + -eulerGamma.re)) := by
  have h1 := fam_mono_neg (famAe (p + 3)) (invSucc 1) famL1 _ (tq_nonneg_of (Int.natCast_nonneg _)) (fam_ae_le p) (by decide)
    (fam_psi_lb _ _ _ _ digS_in.1 eulerGamma_in.2)
  have h2 := fam_mono_neg (famAo (p + 3)) ⟨10006, 20010, by decide⟩ famL2 _ (tq_nonneg_of (Int.natCast_nonneg _)) (fam_ao_le p hp) (by decide)
    (fam_psi_lb _ _ _ _ dhDig3_in.1 eulerGamma_in.2)
  exact R.le_trans (R.le_of_eqv (fam_q4 _ _ _ _)) (R.add_le_add h1 h2)

theorem fam_inst_alg (lg lp ps e : Q) (hK : Q.Le (mq 4) (lg + -lp + ps + -(mq 2 * e))) (Lg Lp Ps E I : R)
    (hLg : R.Le (R.ofQ lg) Lg) (hLp : R.Le Lp (R.ofQ lp)) (hPs : R.Le (R.ofQ ps) Ps) (hE : R.Le E (R.ofQ e))
    (hI : R.Le (R.ofQ 0) I) :
    R.Le (R.ofQ (invSucc 1) * (R.ofQ (mq 4) * I)) (R.ofQ (invSucc 1) * (((Lg + -Lp) + Ps + -(R.ofQ (mq 2) * E)) * I)) := by
  have hC : R.Le (R.ofQ (mq 4)) ((Lg + -Lp) + Ps + -(R.ofQ (mq 2) * E)) :=
    R.le_trans (R.ofQ_le hK) (R.le_trans (R.le_of_eqv (fam_q5 lg lp ps e e)) (R.add_le_add (R.add_le_add (R.add_le_add hLg
      (R.neg_le_neg hLp)) hPs) (R.neg_le_neg (R.mul_le_mul_left' (R.ofQ_le (by decide)) hE))))
  exact R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) (R.mul_le_mul_nonneg hC hI)

theorem fam_inst_K : Q.Le (mq 4) (⟨46, 5, by decide⟩ + -⟨1145, 1000, by decide⟩ + (invSucc 1 * famL1 + ⟨10006, 20010, by decide⟩ * famL2) +
    -(mq 2 * (mq 10 * (mq 2 * mq 149) * famCq))) := by decide +kernel

/-- **S1, instance**: for `q = p + 3 ≥ 10007`, every cutoff `M ≤ 21999` (`n ≤ 22000 < e^{10}`, the range of `PWL(5)`)
and every `f ∈ PWL a`: `famWbar f q M ≥ ½·(4·Re I₀)`, i.e. `W̄_q(f ∗ f̃) ≥ 4‖f‖²` in Python units. -/
theorem fam_inst {a : Q} (f : PWL a) (p M : Nat) (hp : 10004 ≤ p) (hM : M ≤ 21999) :
    R.Le (R.ofQ (invSucc 1) * (R.ofQ (mq 4) * (wfI0 f).re)) (famWbar f (p + 3) M) := by
  have hF := fam_F1 f (p + 3) M
  have hPs := fam_lin_lb' p hp
  have hE : R.Le (famES (famCf (p + 3)) M) (R.ofQ (mq 10 * (mq 2 * mq 149) * famCq)) := by
    have hs2 : R.Le (R.ofQ (mq 2) * famSq M) (R.ofQ (mq 2) * R.ofQ (mq 149)) :=
      R.mul_le_mul_left' (R.ofQ_le (show Q.Le 0 (mq 2) by decide)) (fam_sq_M M hM)
    have hb0 : R.Le (R.ofQ 0) (R.ofQ (mq 10)) := R.ofQ_le (by decide)
    have hc0 : R.Le (R.ofQ 0) (R.ofQ (mq 2) * famSq M) := R.mul_nonneg (R.ofQ_le (by decide)) (R.exp_nonneg _)
    have s1 := rmul_le2 (fam_lnat_M M hM) hs2 hb0 hc0
    have hb1 : R.Le (R.ofQ 0) (R.ofQ (mq 10) * (R.ofQ (mq 2) * R.ofQ (mq 149))) :=
      R.mul_nonneg hb0 (R.mul_nonneg (R.ofQ_le (by decide)) (R.ofQ_le (by decide)))
    have hq : Q.Le (invSucc (p + 2) + invSucc p) famCq := Q.add_le_add (invSucc_anti (by omega)) (invSucc_anti hp)
    have s2 := rmul_le2 s1 (R.ofQ_le hq) hb1 (R.ofQ_le (Q.add_nonneg (invSucc_nonneg _) (invSucc_nonneg _)))
    exact R.le_trans (fam_ES_le p M) (R.le_trans s2 (R.le_of_eqv (R.eqv_symm (fam_q3 _ _ _ _))))
  exact R.le_trans (fam_inst_alg _ _ _ _ fam_inst_K _ _ _ _ _ (fam_lg_q p hp) fam_lpi_le hPs hE (wf_I0_nn f)) hF

/-! ## The memo's sample instance: `a ≤ 6` (`n ≤ 162754 = ⌊e^{12}⌋`), `W̄_q ≥ 1.5‖f‖²` -/

theorem fam_lpi_le6 : R.Le R.lpi (R.ofQ ⟨114474, 100000, by decide⟩) :=
  lpi_hi (K := famKE ⟨114474, 100000, by decide⟩) (by decide +kernel) (by decide +kernel)

theorem fam_lg_q6 (p : Nat) (hp : 10004 ≤ p) : R.Le (R.ofQ ⟨9211, 1000, by decide⟩) (R.lg (p + 3)) := by
  have h1 : R.Le (R.ofQ ⟨9211, 1000, by decide⟩) (R.lnat 10006) := by
    apply R.le_of_exp_le
    refine R.le_trans (R.exp_ofQ_le ⟨9211, 1000, by decide⟩ (K := 70) (by decide +kernel)) ?_
    refine R.le_trans (R.ofQ_le (by decide +kernel : Q.Le _ (mq 10007))) (R.le_of_eqv (R.eqv_symm (R.exp_lnat 10006)))
  exact R.le_trans h1 (R.lnat_le (by omega))

theorem fam_lnat_M6 (M : Nat) (hM : M ≤ 162753) : R.Le (R.lnat M) (R.ofQ (mq 12)) := by
  have h1 : R.Le (R.lnat 162753) (R.ofQ (mq 12)) := by
    apply R.le_of_exp_le
    refine R.le_trans (R.le_of_eqv (R.exp_lnat 162753)) (R.le_trans (R.ofQ_le (by decide +kernel : Q.Le (mq (162753 + 1)) _))
      (R.exp_ofQ_ge (mq 12) (K := 100) (by decide +kernel)))
  exact R.le_trans (R.lnat_le hM) h1

/-- `X ≤ c` from `X² ≤ N`, `N + c² ≤ 2c²·…` (AM–GM `2cX ≤ X² + c²`), `c = 40343/100`. -/
theorem fam_amgm (X : R) (c : Q) : R.Eqv (R.ofQ (mq 2 * c) * X) ((X * X + R.ofQ (c * c)) + -((X + -R.ofQ c) * (X + -R.ofQ c))) :=
  RE.eqv [X] (e1 := .mul (.const (mq 2 * c)) (.var 0))
    (e2 := .add (.add (.mul (.var 0) (.var 0)) (.const (c * c))) (.neg (.mul (.add (.var 0) (.neg (.const c))) (.add (.var 0) (.neg (.const c))))))
    fun v => by qrc

theorem fam_q2 (a b : Q) : R.Eqv (R.ofQ a + R.ofQ b + -R.ofQ 0) (R.ofQ (a + b)) :=
  RE.eqv [] (e1 := .add (.add (.const a) (.const b)) (.neg (.const 0))) (e2 := .const (a + b)) fun v => by qrc

theorem fam_q1 (X : R) (u w : Q) (h : Q.Eqv (u * w) 1) : R.Eqv X (R.ofQ u * (R.ofQ w * X)) :=
  R.eqv_trans (RE.eqv [X] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0)) fun v => by qrc)
    (R.eqv_trans (R.mul_respects (R.ofQ_eqv (Q.eqv_symm h)) (R.eqv_refl _))
      (RE.eqv [X] (e1 := .mul (.const (u * w)) (.var 0)) (e2 := .mul (.const u) (.mul (.const w) (.var 0))) fun v => by qrc))

theorem fam_sq_M6 (M : Nat) (hM : M ≤ 162753) : R.Le (famSq M) (R.ofQ ⟨40343, 100, by decide⟩) := by
  have hmono : R.Le (famSq M) (famSq 162753) :=
    R.exp_mono (R.mul_le_mul_nonneg (R.lnat_le hM) (R.ofQ_le (invSucc_nonneg 1)))
  have hsq := famSq_sq 162753
  generalize famSq 162753 = X at hmono hsq
  have s := R.mul_self_nonneg (X + -R.ofQ ⟨40343, 100, by decide⟩)
  have h2c : R.Le (R.ofQ (mq 2 * ⟨40343, 100, by decide⟩) * X) (R.ofQ (mq (162753 + 1) + ⟨40343, 100, by decide⟩ * ⟨40343, 100, by decide⟩)) := by
    refine R.le_trans (R.le_of_eqv (fam_amgm X ⟨40343, 100, by decide⟩)) ?_
    refine R.le_trans (R.add_le_add (R.add_le_add (R.le_of_eqv hsq) (R.le_refl _)) (R.neg_le_neg s)) (R.le_of_eqv ?_)
    exact fam_q2 _ _
  have h2 := R.mul_le_mul_left' (R.ofQ_le (show Q.Le 0 ⟨100, 80686, by decide⟩ by decide)) h2c
  refine R.le_trans hmono (R.le_trans (R.le_of_eqv (fam_q1 X _ _ (by decide))) (R.le_trans h2 (R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _)))
    (R.ofQ_le (by decide +kernel)))))

theorem fam_inst_K6 : Q.Le ⟨3, 2, by decide⟩ (⟨9211, 1000, by decide⟩ + -⟨114474, 100000, by decide⟩ +
    (invSucc 1 * famL1 + ⟨10006, 20010, by decide⟩ * famL2) +
    -(mq 2 * (mq 12 * (mq 2 * ⟨40343, 100, by decide⟩) * famCq))) := by decide +kernel

theorem fam_inst_alg' (t lg lp ps e : Q) (hK : Q.Le t (lg + -lp + ps + -(mq 2 * e))) (Lg Lp Ps E I : R)
    (hLg : R.Le (R.ofQ lg) Lg) (hLp : R.Le Lp (R.ofQ lp)) (hPs : R.Le (R.ofQ ps) Ps) (hE : R.Le E (R.ofQ e))
    (hI : R.Le (R.ofQ 0) I) :
    R.Le (R.ofQ (invSucc 1) * (R.ofQ t * I)) (R.ofQ (invSucc 1) * (((Lg + -Lp) + Ps + -(R.ofQ (mq 2) * E)) * I)) := by
  have hC : R.Le (R.ofQ t) ((Lg + -Lp) + Ps + -(R.ofQ (mq 2) * E)) :=
    R.le_trans (R.ofQ_le hK) (R.le_trans (R.le_of_eqv (fam_q5 lg lp ps e e)) (R.add_le_add (R.add_le_add (R.add_le_add hLg
      (R.neg_le_neg hLp)) hPs) (R.neg_le_neg (R.mul_le_mul_left' (R.ofQ_le (by decide)) hE))))
  exact R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) (R.mul_le_mul_nonneg hC hI)

/-- **S1, the memo's sample instance**: for `q = p + 3 ≥ 10007`, every cutoff `M ≤ 162753` (`n ≤ 162754 = ⌊e^{12}⌋`, the
range of `PWL(6)`) and every `f ∈ PWL a`: `famWbar f q M ≥ ½·(3/2·Re I₀)`, i.e. `W̄_q(f ∗ f̃) ≥ 1.5‖f‖²` (Python units). -/
theorem fam_inst6 {a : Q} (f : PWL a) (p M : Nat) (hp : 10004 ≤ p) (hM : M ≤ 162753) :
    R.Le (R.ofQ (invSucc 1) * (R.ofQ ⟨3, 2, by decide⟩ * (wfI0 f).re)) (famWbar f (p + 3) M) := by
  have hF := fam_F1 f (p + 3) M
  have hPs := fam_lin_lb' p hp
  have hE : R.Le (famES (famCf (p + 3)) M) (R.ofQ (mq 12 * (mq 2 * ⟨40343, 100, by decide⟩) * famCq)) := by
    have hs2 : R.Le (R.ofQ (mq 2) * famSq M) (R.ofQ (mq 2) * R.ofQ ⟨40343, 100, by decide⟩) :=
      R.mul_le_mul_left' (R.ofQ_le (show Q.Le 0 (mq 2) by decide)) (fam_sq_M6 M hM)
    have hb0 : R.Le (R.ofQ 0) (R.ofQ (mq 12)) := R.ofQ_le (by decide)
    have hc0 : R.Le (R.ofQ 0) (R.ofQ (mq 2) * famSq M) := R.mul_nonneg (R.ofQ_le (by decide)) (R.exp_nonneg _)
    have s1 := rmul_le2 (fam_lnat_M6 M hM) hs2 hb0 hc0
    have hb1 : R.Le (R.ofQ 0) (R.ofQ (mq 12) * (R.ofQ (mq 2) * R.ofQ ⟨40343, 100, by decide⟩)) :=
      R.mul_nonneg hb0 (R.mul_nonneg (R.ofQ_le (by decide)) (R.ofQ_le (by decide)))
    have hq : Q.Le (invSucc (p + 2) + invSucc p) famCq := Q.add_le_add (invSucc_anti (by omega)) (invSucc_anti hp)
    have s2 := rmul_le2 s1 (R.ofQ_le hq) hb1 (R.ofQ_le (Q.add_nonneg (invSucc_nonneg _) (invSucc_nonneg _)))
    exact R.le_trans (fam_ES_le p M) (R.le_trans s2 (R.le_of_eqv (R.eqv_symm (fam_q3 _ _ _ _))))
  exact R.le_trans (fam_inst_alg' _ _ _ _ _ fam_inst_K6 _ _ _ _ _ (fam_lg_q6 p hp) fam_lpi_le6 hPs hE (wf_I0_nn f)) hF

end Cx

end TDLean.Constructive
