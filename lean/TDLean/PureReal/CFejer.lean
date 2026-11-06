/-
  TDLean.PureReal.CFejer -- **H66: Fejér's kernel `K_M(u) = |Σ_{j<M} e(ju)|²` and Fejér's theorem at `0`, with no axioms at
  all** (the parts of `TDLean.Constructive.CxFejer` the RH chain uses).

  `(e(u) − 1) Σ_{j<M} e(ju) = e(Mu) − 1` (`C.fejer_geom`) and `|e(u) − 1|² = 4 sin²(πu)` (`C.normSq_ee_sin`), so on
  `[δ, 1 − δ]`, `δ = 1/(d+1)`, the kernel is `≤ 4(d+1)²` (`C.FKr_le`); orthogonality (`C.ortho`) gives `∫₀¹ K_M = M`
  (`C.int_FK`); **`C.fejer`**: `n1 (∫₀¹ H K_M − M H(0)) ≤ 2(M/(k+1) + 8B(d+1)²)` for a periodic uniformly continuous `H`.

  Guards: `TDLean/Audit/PureRealWave106.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CGaussFT

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

def fgeo1_algL : CE := (.mul (.add (.var 0) (.neg (.ofQ 1))) (.add (.var 1) (.var 2)))
def fgeo1_algR : CE := (.add (.mul (.add (.var 0) (.neg (.ofQ 1))) (.var 1)) (.mul (.add (.var 0) (.neg (.ofQ 1))) (.var 2)))

theorem fgeo1_alg (a S f : C) : Eqv ((a + (-(ofR (R.ofQ 1)))) * (S + f)) (((a + (-(ofR (R.ofQ 1)))) * S) + ((a + (-(ofR (R.ofQ 1)))) * f)) := by
  have e : Eqv (fgeo1_algL.toC [a, S, f]) (fgeo1_algR.toC [a, S, f]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def fgeo2_algL : CE := (.add (.add (.var 1) (.neg (.ofQ 1))) (.mul (.add (.var 0) (.neg (.ofQ 1))) (.var 1)))
def fgeo2_algR : CE := (.add (.mul (.var 0) (.var 1)) (.neg (.ofQ 1)))

theorem fgeo2_alg (a f : C) : Eqv ((f + (-(ofR (R.ofQ 1)))) + ((a + (-(ofR (R.ofQ 1)))) * f)) ((a * f) + (-(ofR (R.ofQ 1)))) := by
  have e : Eqv (fgeo2_algL.toC [a, f]) (fgeo2_algR.toC [a, f]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def rdist_algL : CE := (.mul (.add (.var 0) (.var 1)) (.var 2))
def rdist_algR : CE := (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 2)))

theorem rdist_alg (x y z : C) : Eqv ((x + y) * z) ((x * z) + (y * z)) := by
  have e : Eqv (rdist_algL.toC [x, y, z]) (rdist_algR.toC [x, y, z]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def fej_algL : CE := (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 2))))
def fej_algR : CE := (.mul (.add (.var 0) (.neg (.var 1))) (.var 2))

theorem fej_alg (A B K : C) : Eqv ((A * K) + (-((B * K)))) ((A + (-B)) * K) := by
  have e : Eqv (fej_algL.toC [A, B, K]) (fej_algR.toC [A, B, K]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e


theorem normSq_nonnegF (z : C) : R.Le (R.ofQ 0) (normSq z) := R.add_nonneg2 (R.sq_nonneg _) (R.sq_nonneg _)

theorem twoPi_mul (t : R) : R.Eqv (R.twoPi * t) (R.pi * t + R.pi * t) := by
  show R.Eqv ((R.pi + R.pi) * t) _
  exact RE.eqv [R.pi, t] (e1 := .mul (.add (.var 0) (.var 0)) (.var 1)) (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))) fun v => by
    show Q.Eqv ((v 0 + v 0) * v 1) (v 0 * v 1 + v 0 * v 1)
    generalize v 0 = a; generalize v 1 = b; pring

/-- `|e(t) − 1|² = 2 − 2 cos 2πt`. -/
theorem normSq_ee_sub (t : R) : R.Eqv (normSq (ee t + -ofR (R.ofQ 1))) (R.ofQ 2 + -(R.ofQ 2 * R.cos (R.twoPi * t))) := by
  refine R.eqv_trans (normSq_respects (add_respects (ee_trig t) (eqv_refl _))) ?_
  generalize R.twoPi * t = θ
  show R.Eqv ((R.cos θ + -R.ofQ 1) * (R.cos θ + -R.ofQ 1) + (R.sin θ + -R.ofQ 0) * (R.sin θ + -R.ofQ 0)) _
  have p := R.cos_sq_add_sin_sq θ
  generalize R.cos θ = c at p ⊢
  generalize R.sin θ = s at p ⊢
  refine R.eqv_trans (RE.eqv [c, s] (e1 := .add (.mul (.add (.var 0) (.neg (.const 1))) (.add (.var 0) (.neg (.const 1))))
      (.mul (.add (.var 1) (.neg (.const 0))) (.add (.var 1) (.neg (.const 0)))))
    (e2 := .add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.add (.const 1) (.neg (.mul (.const 2) (.var 0))))) fun v => by
      show Q.Eqv ((v 0 + -1) * (v 0 + -1) + (v 1 + -0) * (v 1 + -0)) (v 0 * v 0 + v 1 * v 1 + (1 + -(2 * v 0)))
      generalize v 0 = a; generalize v 1 = b; pring) (R.eqv_trans (R.add_respects p (R.eqv_refl _)) ?_)
  exact RE.eqv [c] (e1 := .add (.const 1) (.add (.const 1) (.neg (.mul (.const 2) (.var 0))))) (e2 := .add (.const 2) (.neg (.mul (.const 2) (.var 0))))
    fun v => by
      show Q.Eqv (1 + (1 + -(2 * v 0))) (2 + -(2 * v 0))
      generalize v 0 = a; pring

theorem normSq_ee_sub_le (t : R) : R.Le (normSq (ee t + -ofR (R.ofQ 1))) (R.ofQ 4) := by
  refine R.le_trans (R.le_of_eqv (normSq_ee_sub t)) ?_
  have hc : R.Le (-R.cos (R.twoPi * t)) (R.ofQ 1) := R.le_trans (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.abs_neg_eqv _))) (R.abs_cos_le_one _)
  generalize R.cos (R.twoPi * t) = c at hc ⊢
  refine R.le_trans (R.le_of_eqv (RE.eqv [c] (e1 := .add (.const 2) (.neg (.mul (.const 2) (.var 0)))) (e2 := .add (.const 2) (.mul (.const 2) (.neg (.var 0))))
    fun v => by
      show Q.Eqv (2 + -(2 * v 0)) (2 + 2 * -v 0)
      generalize v 0 = a; pring)) ?_
  exact R.le_trans (R.add_le_add (R.le_refl _) (R.mul_le_mul_left (R.ofQ_le (by decide)) hc)) (R.le_of_eqv (RE.eqv []
    (e1 := .add (.const 2) (.mul (.const 2) (.const 1))) (e2 := .const 4) fun _ => show Q.Eqv (2 + 2 * 1) 4 by decide))

/-- `|e(t) − 1|² = 4 sin²(πt)`. -/
theorem normSq_ee_sin (t : R) : R.Eqv (normSq (ee t + -ofR (R.ofQ 1))) (R.ofQ 4 * (R.sin (R.pi * t) * R.sin (R.pi * t))) := by
  refine R.eqv_trans (normSq_ee_sub t) ?_
  refine R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects (R.mul_respects (R.eqv_refl _)
    (R.eqv_trans (R.cos_respects (twoPi_mul t)) (R.cos_add _ _))))) ?_
  have p := R.cos_sq_add_sin_sq (R.pi * t)
  generalize R.cos (R.pi * t) = c at p ⊢
  generalize R.sin (R.pi * t) = s at p ⊢
  have h2 : R.Eqv (R.ofQ 2) (R.ofQ 2 * (c * c + s * s)) :=
    R.eqv_trans (RE.eqv [] (e1 := .const 2) (e2 := .mul (.const 2) (.const 1)) fun _ => show Q.Eqv 2 (2 * 1) by decide)
      (R.mul_respects (R.eqv_refl _) (R.eqv_symm p))
  refine R.eqv_trans (R.add_respects h2 (R.eqv_refl _)) ?_
  exact RE.eqv [c, s] (e1 := .add (.mul (.const 2) (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))))
      (.neg (.mul (.const 2) (.add (.mul (.var 0) (.var 0)) (.neg (.mul (.var 1) (.var 1)))))))
    (e2 := .mul (.const 4) (.mul (.var 1) (.var 1))) fun v => by
      show Q.Eqv (2 * (v 0 * v 0 + v 1 * v 1) + -(2 * (v 0 * v 0 + -(v 1 * v 1)))) (4 * (v 1 * v 1))
      generalize v 0 = a; generalize v 1 = b; pring

/-! ### The kernel -/

/-- `e(ju)`. -/
abbrev fe (j : Nat) (u : R) : C := ee (R.ofQ (qn j) * u)
/-- `Σ_{j<M} e(ju)`. -/
abbrev FS (M : Nat) (u : R) : C := esum (fun j => fe j u) M
/-- **Fejér's kernel** (times `M`): `|Σ_{j<M} e(ju)|²`. -/
abbrev FKr (M : Nat) (u : R) : R := normSq (FS M u)

theorem fgeo_alg (a S f : C) (h : Eqv ((a + -ofR (R.ofQ 1)) * S) (f + -ofR (R.ofQ 1))) :
    Eqv ((a + -ofR (R.ofQ 1)) * (S + f)) (a * f + -ofR (R.ofQ 1)) :=
  eqv_trans (fgeo1_alg _ _ _) (eqv_trans (add_respects h (eqv_refl _)) (fgeo2_alg _ _))

/-- **The geometric sum**: `(e(u) − 1) Σ_{j<M} e(ju) = e(Mu) − 1`. -/
theorem fejer_geom (u : R) : ∀ M, Eqv ((fe 1 u + -ofR (R.ofQ 1)) * FS M u) (fe M u + -ofR (R.ofQ 1))
  | 0 => by
    have e0 : Eqv (fe 0 u) (ofR (R.ofQ 1)) := eqv_trans (ee_respects (RE.eqv [u] (e1 := .mul (.const (qn 0)) (.var 0)) (e2 := .const 0) fun v => by
      show Q.Eqv (qn 0 * v 0) 0
      generalize v 0 = x; pring)) ee_zero
    exact eqv_trans (mul_zero_eqv _) (eqv_symm (eqv_trans (add_respects e0 (eqv_refl _)) (sub_self_zero _)))
  | M + 1 => eqv_trans (fgeo_alg _ _ _ (fejer_geom u M)) (add_respects (eqv_trans (ee_add _ _) (ee_respects (RE.eqv [u]
      (e1 := .add (.mul (.const (qn 1)) (.var 0)) (.mul (.const (qn M)) (.var 0))) (e2 := .mul (.const (qn (M + 1))) (.var 0)) fun v => by
        show Q.Eqv (qn 1 * v 0 + qn M * v 0) (qn (M + 1) * v 0)
        generalize v 0 = x; pring))) (eqv_refl _))

theorem FKr_nonneg (M : Nat) (u : R) : R.Le (R.ofQ 0) (FKr M u) := normSq_nonnegF _

/-- `K_M(u) · 4 sin²(πu) ≤ 4`. -/
theorem FKr_sin (M : Nat) (u : R) :
    R.Le (FKr M u * (R.ofQ 4 * (R.sin (R.pi * (R.ofQ (qn 1) * u)) * R.sin (R.pi * (R.ofQ (qn 1) * u))))) (R.ofQ 4) :=
  R.le_trans (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_symm (normSq_ee_sin _))) (R.eqv_trans (R.mul_comm _ _)
    (R.eqv_trans (R.eqv_symm (normSq_mul _ _)) (normSq_respects (fejer_geom u M)))))) (normSq_ee_sub_le _)

/-- **The kernel away from `0` and `1`**: `K_M(u) ≤ 4(d+1)²` on `[1/(d+1), 1 − 1/(d+1)]`. -/
theorem FKr_le {d : Nat} (hd : 1 ≤ d) (M : Nat) {u : R} (h1 : R.Le (R.ofQ (invSucc d)) u) (h2 : R.Le u (R.ofQ 1 + -R.ofQ (invSucc d))) :
    R.Le (FKr M u) (R.ofQ (qn (4 * ((d + 1) * (d + 1))))) := by
  have hδ : Q.Le (invSucc d) qhalf := Q.le_trans (Q.invSucc_anti hd) (by decide)
  have hδ0 := Q.invSucc_nonneg d
  have hu1 : R.Eqv (R.ofQ (qn 1) * u) u := R.eqv_trans (R.mul_respects (R.ofQ_eqv (by decide : Q.Eqv (qn 1) 1)) (R.eqv_refl _)) (R.one_mulR u)
  have hpi1 : R.Le (R.ofQ 1) R.pi := R.le_trans (R.ofQ_le (by decide)) R.two_le_piM
  have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le hδ0) h1
  have t1 : R.Le (R.ofQ (invSucc d)) (R.pi * (R.ofQ (qn 1) * u)) :=
    R.le_trans h1 (R.le_trans (R.le_of_eqv (R.eqv_symm (R.one_mulR u))) (R.le_trans (R.mul_le_mul_right_r hpi1 hu0)
      (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.eqv_symm hu1)))))
  have t2 : R.Le (R.pi * (R.ofQ (qn 1) * u)) (R.pi + -R.ofQ (invSucc d)) := by
    have hs := R.sub_nonneg h2
    have h1u : R.Le (R.ofQ (invSucc d)) (R.ofQ 1 + -u) :=
      R.le_trans (R.le_of_eqv (RE.eqv [u] (e1 := .const (invSucc d))
        (e2 := .add (.add (.const 1) (.neg (.var 0))) (.neg (.add (.add (.const 1) (.neg (.const (invSucc d)))) (.neg (.var 0))))) fun v => by
          show Q.Eqv (invSucc d) (1 + -v 0 + -(1 + -invSucc d + -v 0))
          generalize v 0 = x; generalize invSucc d = i; pring))
        (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg hs)) (R.le_of_eqv (RE.eqv [R.ofQ 1 + -u] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0)
          fun v => by
            show Q.Eqv (v 0 + -0) (v 0)
            generalize v 0 = x; pring)))
    have h1u0 : R.Le (R.ofQ 0) (R.ofQ 1 + -u) := R.le_trans (R.ofQ_le hδ0) h1u
    have hm : R.Le (R.ofQ (invSucc d)) (R.pi * (R.ofQ 1 + -u)) :=
      R.le_trans h1u (R.le_trans (R.le_of_eqv (R.eqv_symm (R.one_mulR _))) (R.mul_le_mul_right_r hpi1 h1u0))
    generalize R.pi = P at hm ⊢
    exact R.le_trans (R.le_of_eqv (RE.eqv [P, u] (e1 := .mul (.var 0) (.mul (.const (qn 1)) (.var 1)))
      (e2 := .add (.var 0) (.neg (.mul (.var 0) (.add (.const 1) (.neg (.var 1)))))) fun v => by
        show Q.Eqv (v 0 * (qn 1 * v 1)) (v 0 + -(v 0 * (1 + -v 1)))
        generalize v 0 = a; generalize v 1 = b; pring)) (R.add_le_add (R.le_refl _) (R.neg_le_neg hm))
  have hK := FKr_sin M u
  have hK0 := FKr_nonneg M u
  have hs0 := R.sin_ge_mid hδ0 hδ t1 t2
  have hq : Q.Eqv qhalf (invSucc 1) := by decide
  have hs := R.le_trans (R.le_of_eqv (R.ofQ_eqv (Q.mul_respects (Q.eqv_refl' _) (Q.eqv_symm' hq)))) hs0
  generalize R.sin (R.pi * (R.ofQ (qn 1) * u)) = sn at hs hK
  generalize FKr M u = K at hK hK0 ⊢
  have hq0 : Q.Le 0 (invSucc d * invSucc 1) := Q.mul_nonneg hδ0 (Q.invSucc_nonneg 1)
  have hss : R.Le (R.ofQ (invSucc d * invSucc 1) * R.ofQ (invSucc d * invSucc 1)) (sn * sn) := rmul_le2 hs hs (R.le_trans (R.ofQ_le hq0) hs) (R.ofQ_le hq0)
  have h4 : R.Le (R.ofQ (invSucc d * invSucc d)) (R.ofQ 4 * (sn * sn)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc d * invSucc d))
      (e2 := .mul (.const 4) (.mul (.const (invSucc d * invSucc 1)) (.const (invSucc d * invSucc 1)))) fun _ => by
        show Q.Eqv (invSucc d * invSucc d) (4 * (invSucc d * invSucc 1 * (invSucc d * invSucc 1)))
        generalize invSucc d = i; pring)) (R.mul_le_mul_left (R.ofQ_le (by decide)) hss)
  have hKd : R.Le (K * R.ofQ (invSucc d * invSucc d)) (R.ofQ 4) := R.le_trans (R.mul_le_mul_left hK0 h4) hK
  have e1 : Q.Eqv (invSucc d * invSucc d * qn ((d + 1) * (d + 1))) 1 := by pring
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.eqv_symm (R.mul_one_eqv K)) (R.eqv_trans (R.mul_respects (R.eqv_refl K) (R.ofQ_eqv (Q.eqv_symm' e1)))
    (R.eqv_trans (R.mul_respects (R.eqv_refl K) (R.eqv_symm (R.ofQ_mulE _ _))) (R.eqv_symm (R.mul_assoc _ _ _))))))
    (R.le_trans (R.mul_le_mul_right_r hKd (R.ofQ_le (Q.ofNat_nonneg _))) (R.le_of_eqv (R.eqv_trans (R.ofQ_mulE _ _) (R.ofQ_eqv (by pring)))))

/-! ### Orthogonality -/

theorem eeS_uc {κ : R} {K : Nat} (hκ : R.Le (R.abs κ) (R.ofQ (qn K))) : UC01 (fun t => ee (κ * t)) (fun k => eeSω K 0 + (16 * K + 1) * (k + 1)) :=
  uc_of_lip (lip_eeS hκ)

theorem abs_mq_R (n : Nat) : R.Le (R.abs (R.ofQ (qn n))) (R.ofQ (qn n)) := R.le_of_eqv_of_le (R.abs_of_nonneg' (R.ofQ_le (Q.ofNat_nonneg _))) (R.le_refl _)

theorem abs_negmq_R (n : Nat) : R.Le (R.abs (-R.ofQ (qn n))) (R.ofQ (qn n)) := R.le_of_eqv_of_le (R.abs_neg_eqv _) (abs_mq_R n)

/-- **`∫₀¹ e(nt) dt = 0`** for `n ≥ 1`, by the reflection `t ↦ 1 − t`. -/
theorem int_eeS_pos (n : Nat) (hn : 1 ≤ n) {ω : Nat → Nat} (hg : UC01 (fun t => ee (R.ofQ (qn n) * t)) ω) : Eqv (int01 _ hg) (ofR (R.ofQ 0)) := by
  have hneg := eeS_uc (abs_negmq_R n)
  have pt : ∀ x, Eqv (ee (-R.ofQ (qn n) * x)) (ee (R.ofQ (qn n) * (R.ofQ 1 + -x))) := fun x =>
    eqv_trans (eqv_symm (eqv_trans (mul_respects (ee_nat n) (eqv_refl _)) (onemul_alg _)))
      (eqv_trans (ee_add _ _) (ee_respects (RE.eqv [R.ofQ (qn n), x] (e1 := .add (.var 0) (.mul (.neg (.var 0)) (.var 1)))
        (e2 := .mul (.var 0) (.add (.const 1) (.neg (.var 1)))) fun v => by
          show Q.Eqv (v 0 + -v 0 * v 1) (v 0 * (1 + -v 1))
          generalize v 0 = a; generalize v 1 = b; pring)))
  have hg' : UCI (fun x => ee (R.ofQ (qn n) * (R.ofQ 1 + -x))) 1 _ := uci_congr hneg pt
  have h11 : Q.Le (Q.abs (1 - 1)) (qn 1) := by decide
  have h10 : Q.Le (Q.abs (1 - 0)) (qn 1) := by decide
  have r := intI_refl 1 hg hg' (fun x y h => ee_respects (R.mul_respects (R.eqv_refl _) h)) (by decide) q_abs0 q_abs1 h11 h10
  have en := intI_endpoints hg hg (fun x y h => ee_respects (R.mul_respects (R.eqv_refl _) h)) (by decide : Q.Eqv (1 - 1) 0)
    (by decide : Q.Eqv (1 - 0) 1) h11 h10 q_abs0 q_abs1
  have c := intI_congr hg' hneg q_abs0 q_abs1 q_abs0 q_abs1 fun x => eqv_symm (pt x)
  exact eqv_trans (eqv_symm (eqv_trans r en)) (eqv_trans c (int_eeS_zero n hn hneg))

/-- `e(−lu)`. -/
abbrev fc (l : Nat) (u : R) : C := ee (-(R.ofQ (qn l) * u))

theorem fefc (j l : Nat) (u : R) : Eqv (fe j u * fc l u) (ee ((R.ofQ (qn j) + -R.ofQ (qn l)) * u)) :=
  eqv_trans (ee_add _ _) (ee_respects (RE.eqv [R.ofQ (qn j), R.ofQ (qn l), u] (e1 := .add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 2))))
    (e2 := .mul (.add (.var 0) (.neg (.var 1))) (.var 2)) fun v => by
      show Q.Eqv (v 0 * v 2 + -(v 1 * v 2)) ((v 0 + -v 1) * v 2)
      generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; pring))

theorem split_gap {j l : Nat} (h : j < l) : l = j + (l - (j + 1) + 1) := by
  have w := TDLean.Factor.Pure.add_sub_of_le' h
  have e : j + 1 + (l - (j + 1)) = j + (l - (j + 1) + 1) := by generalize l - (j + 1) = m; nring
  rw [← e]; exact w.symm

/-- **Orthogonality**: `∫₀¹ e(ju) e(−lu) du = [j = l]`. -/
theorem ortho {ω : Nat → Nat} (j l : Nat) (hg : UC01 (fun u => fe j u * fc l u) ω) :
    Eqv (int01 _ hg) (if j = l then ofR (R.ofQ 1) else ofR (R.ofQ 0)) := by
  cases Nat.decEq j l with
  | isTrue hjl =>
    subst hjl
    rw [if_pos rfl]
    have e : ∀ u, Eqv (fe j u * fc j u) (ofR (R.ofQ 1)) := fun u =>
      eqv_trans (fefc j j u) (eqv_trans (ee_respects (RE.eqv [R.ofQ (qn j), u] (e1 := .mul (.add (.var 0) (.neg (.var 0))) (.var 1)) (e2 := .const 0)
        fun v => by
          show Q.Eqv ((v 0 + -v 0) * v 1) 0
          generalize v 0 = a; generalize v 1 = b; pring)) ee_zero)
    exact eqv_trans (int01_congr hg (uc_const _) e) (int01_const _ _)
  | isFalse hjl =>
    rw [if_neg hjl]
    cases Nat.decLt j l with
    | isTrue h =>
      have hl := split_gap h
      generalize l - (j + 1) = n at hl
      subst hl
      have hκ := abs_negmq_R (n + 1)
      have e : ∀ u, Eqv (fe j u * fc (j + (n + 1)) u) (ee (-R.ofQ (qn (n + 1)) * u)) := fun u =>
        eqv_trans (fefc _ _ u) (ee_respects (R.mul_respects (RE.eqv [] (e1 := .add (.const (qn j)) (.neg (.const (qn (j + (n + 1)))))) (e2 := .neg (.const (qn (n + 1))))
          fun _ => show Q.Eqv (qn j + -qn (j + (n + 1))) (-qn (n + 1)) by pring) (R.eqv_refl u)))
      exact eqv_trans (int01_congr hg (eeS_uc hκ) e) (int_eeS_zero (n + 1) (Nat.succ_le_succ (Nat.zero_le n)) _)
    | isFalse h =>
      have h' : l < j := Nat.lt_of_le_of_ne (Nat.le_of_not_lt h) (fun e => hjl e.symm)
      have hl := split_gap h'
      generalize j - (l + 1) = n at hl
      subst hl
      have hκ := abs_mq_R (n + 1)
      have e : ∀ u, Eqv (fe (l + (n + 1)) u * fc l u) (ee (R.ofQ (qn (n + 1)) * u)) := fun u =>
        eqv_trans (fefc _ _ u) (ee_respects (R.mul_respects (RE.eqv [] (e1 := .add (.const (qn (l + (n + 1)))) (.neg (.const (qn l)))) (e2 := .const (qn (n + 1)))
          fun _ => show Q.Eqv (qn (l + (n + 1)) + -qn l) (qn (n + 1)) by pring) (R.eqv_refl u)))
      exact eqv_trans (int01_congr hg (eeS_uc hκ) e) (int_eeS_pos (n + 1) (Nat.succ_le_succ (Nat.zero_le n)) _)

/-! ### `∫₀¹ K_M = M` -/

/-- `Σ_{l<M} e(−lu)`. -/
abbrev FSc (M : Nat) (u : R) : C := esum (fun l => fc l u) M

theorem mul_esum' (c : C) (b : Nat → C) : ∀ N, Eqv (c * esum b N) (esum (fun l => c * b l) N)
  | 0 => mul_zero_eqv _
  | N + 1 => eqv_trans (eqv_symm (cadd_alg _ _ _)) (add_respects (mul_esum' c b N) (eqv_refl _))

theorem esum_mul_esum (a b : Nat → C) (N : Nat) : ∀ M, Eqv (esum a M * esum b N) (esum (fun j => esum (fun l => a j * b l) N) M)
  | 0 => zero_mul_eqv _
  | M + 1 => eqv_trans (rdist_alg _ _ _) (add_respects (esum_mul_esum a b N M) (mul_esum' _ _ N))

theorem esum_respects' {f g : Nat → C} : ∀ {M : Nat}, (∀ j, j < M → Eqv (f j) (g j)) → Eqv (esum f M) (esum g M)
  | 0, _ => eqv_refl _
  | _ + 1, h => add_respects (esum_respects' fun j hj => h j (Nat.lt_succ_of_lt hj)) (h _ (Nat.lt_succ_self _))

theorem esum_zero_below (j : Nat) : ∀ M', M' ≤ j → Eqv (esum (fun l => if j = l then ofR (R.ofQ 1) else ofR (R.ofQ 0)) M') (ofR (R.ofQ 0))
  | 0, _ => eqv_refl _
  | M'' + 1, h => by
    show Eqv (esum _ M'' + (if j = M'' then ofR (R.ofQ 1) else ofR (R.ofQ 0))) _
    rw [if_neg (Nat.ne_of_gt h)]
    exact eqv_trans (add_respects (esum_zero_below j M'' (Nat.le_of_succ_le h)) (eqv_refl _)) (zero_add' _)

theorem esum_delta (j : Nat) : ∀ M, j < M → Eqv (esum (fun l => if j = l then ofR (R.ofQ 1) else ofR (R.ofQ 0)) M) (ofR (R.ofQ 1))
  | 0, h => absurd h (Nat.not_lt_zero _)
  | M + 1, h => by
    show Eqv (esum _ M + (if j = M then ofR (R.ofQ 1) else ofR (R.ofQ 0))) _
    cases Nat.decEq j M with
    | isTrue hj =>
      rw [if_pos hj]
      exact eqv_trans (add_respects (esum_zero_below j M (Nat.le_of_eq hj.symm)) (eqv_refl _)) (zero_add' _)
    | isFalse hj =>
      rw [if_neg hj]
      exact eqv_trans (add_respects (esum_delta j M (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) hj)) (eqv_refl _)) (add_zero_c _)


theorem esum_ones : ∀ M, Eqv (esum (fun _ => ofR (R.ofQ 1)) M) (ofR (R.ofQ (qn M)))
  | 0 => ⟨R.ofQ_eqv (by decide), R.eqv_refl _⟩
  | M + 1 => eqv_trans (add_respects (esum_ones M) (eqv_refl _))
      ⟨R.eqv_trans R.ofQ_add (R.ofQ_eqv (show Q.Eqv (qn M + 1) (qn (M + 1)) by pring)),
       RE.eqv [] (e1 := .add (.const 0) (.const 0)) (e2 := .const 0) fun _ => show Q.Eqv (0 + 0) 0 by decide⟩

theorem fefc_uc (j l : Nat) : UC01 (fun u => fe j u * fc l u) (fun k => eeSω (j + l) 0 + (16 * (j + l) + 1) * (k + 1)) := by
  have hκ : R.Le (R.abs (R.ofQ (qn j) + -R.ofQ (qn l))) (R.ofQ (qn (j + l))) :=
    R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add (abs_mq_R j) (abs_negmq_R l)) (R.le_of_eqv (qnR_add _ _)))
  exact uci_congr (eeS_uc hκ) fun u => eqv_symm (fefc j l u)

/-- **`∫₀¹ |Σ_{j<M} e(ju)|² du = M`.** -/
theorem int_FK (M : Nat) {ω : Nat → Nat} (hg : UC01 (fun u => FS M u * FSc M u) ω) : Eqv (int01 _ hg) (ofR (R.ofQ (qn M))) := by
  have hin : ∀ j, UC01 (fun u => esum (fun l => fe j u * fc l u) M) (ωsum (fun l => fun k => eeSω (j + l) 0 + (16 * (j + l) + 1) * (k + 1)) M) :=
    fun j => uc_esum (f := fun l u => fe j u * fc l u) (fun l => fefc_uc j l) M
  have hout := uc_esum (f := fun j u => esum (fun l => fe j u * fc l u) M) hin M
  have e1 := int01_congr hg hout fun u => esum_mul_esum (fun j => fe j u) (fun l => fc l u) M M
  have e2 := int01_esum (f := fun j u => esum (fun l => fe j u * fc l u) M) hin M
  refine eqv_trans e1 (eqv_trans e2 (eqv_trans (esum_respects' fun j hj => ?_) (esum_ones M)))
  exact eqv_trans (int01_esum (f := fun l u => fe j u * fc l u) (fun l => fefc_uc j l) M)
    (eqv_trans (esum_respects' fun l _ => ortho j l _) (esum_delta j M hj))

/-! ### `Σ · conj Σ = |Σ|²` -/

theorem fc_conj (l : Nat) (u : R) : Eqv (fc l u) (conj (fe l u)) := by
  have hn : R.Eqv (R.twoPi * -(R.ofQ (qn l) * u)) (-(R.twoPi * (R.ofQ (qn l) * u))) := by
    generalize R.twoPi = T; generalize R.ofQ (qn l) * u = x
    exact RE.eqv [T, x] (e1 := .mul (.var 0) (.neg (.var 1))) (e2 := .neg (.mul (.var 0) (.var 1))) fun v => by
      show Q.Eqv (v 0 * -v 1) (-(v 0 * v 1))
      generalize v 0 = a; generalize v 1 = b; pring
  refine eqv_trans (ee_trig _) (eqv_trans ?_ (conj_respects (eqv_symm (ee_trig _))))
  exact ⟨R.eqv_trans (R.cos_respects hn) (R.cos_neg _), R.eqv_trans (R.sin_respects hn) (R.sin_neg _)⟩

theorem conj_esum (f : Nat → C) : ∀ M, Eqv (conj (esum f M)) (esum (fun j => conj (f j)) M)
  | 0 => ⟨R.eqv_refl _, R.neg_zero_eqv'⟩
  | M + 1 => eqv_trans (show Eqv (conj (esum f M + f M)) (conj (esum f M) + conj (f M)) from
      ⟨R.eqv_refl _, RE.eqv [(esum f M).im, (f M).im] (e1 := .neg (.add (.var 0) (.var 1))) (e2 := .add (.neg (.var 0)) (.neg (.var 1))) fun v => by
        show Q.Eqv (-(v 0 + v 1)) (-v 0 + -v 1)
        generalize v 0 = a; generalize v 1 = b; pring⟩) (add_respects (conj_esum f M) (eqv_refl _))

theorem mul_conj_self (z : C) : Eqv (z * conj z) (ofR (normSq z)) :=
  ⟨RE.eqv [z.re, z.im] (e1 := .add (.mul (.var 0) (.var 0)) (.neg (.mul (.var 1) (.neg (.var 1))))) (e2 := .add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
      fun v => by
        show Q.Eqv (v 0 * v 0 + -(v 1 * -v 1)) (v 0 * v 0 + v 1 * v 1)
        generalize v 0 = a; generalize v 1 = b; pring,
   RE.eqv [z.re, z.im] (e1 := .add (.mul (.var 0) (.neg (.var 1))) (.mul (.var 1) (.var 0))) (e2 := .const 0) fun v => by
        show Q.Eqv (v 0 * -v 1 + v 1 * v 0) 0
        generalize v 0 = a; generalize v 1 = b; pring⟩

/-- `Σ_{j<M} e(ju) · Σ_{l<M} e(−lu) = K_M(u)`. -/
theorem FS_FSc (M : Nat) (u : R) : Eqv (FS M u * FSc M u) (ofR (FKr M u)) :=
  eqv_trans (mul_respects (eqv_refl _) (eqv_trans (esum_respects' fun l _ => fc_conj l u) (eqv_symm (conj_esum _ M)))) (mul_conj_self _)

/-! ### Data for the kernel -/

theorem esum_norm_c {f : Nat → C} {c : Nat} (hf : ∀ j, R.Le (n1 (f j)) (R.ofQ (qn c))) : ∀ M, R.Le (n1 (esum f M)) (R.ofQ (qn (M * c)))
  | 0 => R.le_trans (R.le_of_eqv (R.eqv_trans (n1_ofR _) R.abs_zero_eqv)) (R.ofQ_le (Q.ofNat_nonneg _))
  | M + 1 => R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add (esum_norm_c hf M) (hf M))
      (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (show Q.Eqv (qn (M * c) + qn c) (qn ((M + 1) * c)) by pring)))))

theorem fc_eq (l : Nat) (u : R) : Eqv (ee (-R.ofQ (qn l) * u)) (fc l u) :=
  ee_respects (RE.eqv [R.ofQ (qn l), u] (e1 := .mul (.neg (.var 0)) (.var 1)) (e2 := .neg (.mul (.var 0) (.var 1))) fun v => by
    show Q.Eqv (-v 0 * v 1) (-(v 0 * v 1))
    generalize v 0 = a; generalize v 1 = b; pring)

theorem FS_uc (M : Nat) : UC01 (FS M) (ωsum (fun j k => eeSω j 0 + (16 * j + 1) * (k + 1)) M) :=
  uc_esum (f := fun j u => fe j u) (fun j => eeS_uc (abs_mq_R j)) M

theorem FSc_uc (M : Nat) : UC01 (FSc M) (ωsum (fun l k => eeSω l 0 + (16 * l + 1) * (k + 1)) M) :=
  uc_esum (f := fun l u => fc l u) (fun l => uci_congr (eeS_uc (abs_negmq_R l)) (fc_eq l)) M

theorem FS_bd (M : Nat) (u : R) : R.Le (n1 (FS M u)) (R.ofQ (qn (M * 2))) := esum_norm_c (f := fun j => fe j u) (fun _ => n1_ee_le _) M

theorem FSc_bd (M : Nat) (u : R) : R.Le (n1 (FSc M u)) (R.ofQ (qn (M * 2))) := esum_norm_c (f := fun l => fc l u) (fun _ => n1_ee_le _) M

theorem FK_uc (M : Nat) : UC01 (fun u => FS M u * FSc M u) (fun k =>
    ωsum (fun j k => eeSω j 0 + (16 * j + 1) * (k + 1)) M ((M * 2) * (2 * k + 1 + 1)) +
    ωsum (fun l k => eeSω l 0 + (16 * l + 1) * (k + 1)) M ((M * 2) * (2 * k + 1 + 1))) :=
  uc_mul (B1 := M * 2) (B2 := M * 2) (FS_uc M) (FSc_uc M) (fun t _ => FS_bd M t) (fun t _ => FSc_bd M t)

/-! ### Fejér's theorem -/

theorem uc_clamp {g : R → C} {ω : Nat → Nat} (hg : UC01 g ω) : UC01 (fun u => g (R.clampQ 0 1 u)) ω := fun k x y _ _ h =>
  hg k _ _ (clamp01_abs x) (clamp01_abs y) (R.le_trans (R.clampQ_lip _ _ x y) h)

/-- The middle constant `2B · 4(d+1)²`. -/
abbrev fejC (B d : Nat) : Nat := 2 * B * (4 * ((d + 1) * (d + 1)))

theorem abs01 : R.Le (R.abs (R.ofQ 0)) (R.ofQ (qn 1)) := R.abs_ofQ_le q_abs0
theorem abs11 : R.Le (R.abs (R.ofQ 1)) (R.ofQ (qn 1)) := R.abs_ofQ_le q_abs1

theorem uc01_respects {g : R → C} {ω : Nat → Nat} (hg : UC01 g ω) {x y : R} (hx : R.Le (R.abs x) (R.ofQ (qn 1))) (hy : R.Le (R.abs y) (R.ofQ (qn 1)))
    (h : R.Eqv x y) : Eqv (g x) (g y) := by
  refine eqv_of_n1_sub (R.le_of_le_add_small (c := 1) fun k => ?_)
  have hxy : R.Le (R.abs (x + -y)) (R.ofQ (invSucc (ω k))) :=
    R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects (R.eqv_trans (R.add_respects h (R.eqv_refl _)) (R.self_sub_eqv y))) R.abs_zero_eqv))
      (R.ofQ_le (Q.invSucc_nonneg _))
  exact R.le_trans (hg k x y hx hy hxy) (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc k)) (e2 := .add (.const 0) (.const (qn 1 * invSucc k)))
    fun _ => by
      show Q.Eqv (invSucc k) (0 + qn 1 * invSucc k)
      generalize invSucc k = i; pring))

theorem fejC_eqv (B d : Nat) : R.Eqv (R.ofQ (qn (2 * B)) * R.ofQ (qn (4 * ((d + 1) * (d + 1))))) (R.ofQ (qn (fejC B d))) :=
  R.eqv_trans (R.ofQ_mulE _ _) (R.ofQ_eqv (by show Q.Eqv (qn (2 * B) * qn (4 * ((d + 1) * (d + 1)))) (qn (2 * B * (4 * ((d + 1) * (d + 1))))); pring))

section
variable {H : R → C} {ωH : Nat → Nat} (hH : UC01 H ωH) {B : Nat} (hB : ∀ t, R.Le (R.abs t) (R.ofQ (qn 1)) → R.Le (n1 (H t)) (R.ofQ (qn B)))
  (hper : Eqv (H (R.ofQ 1)) (H (R.ofQ 0)))

include hH hB hper in
/-- **The pointwise bound**: `n1 ((H(u) − H(0)) K_M(u)) ≤ K_M(u)/(k+1) + 8B(d+1)²`, `d = ω k + 1`. -/
theorem fejer_pt (k M : Nat) (u : R) :
    R.Le (n1 ((H (R.clampQ 0 1 u) + -H (R.ofQ 0)) * (FS M (R.clampQ 0 1 u) * FSc M (R.clampQ 0 1 u))))
      (R.ofQ (invSucc k) * FKr M (R.clampQ 0 1 u) + R.ofQ (qn (fejC B (ωH k + 1)))) := by
  have hc0 := R.clampQ_lo 0 1 u
  have hc1 := R.clampQ_hi (show Q.Le 0 1 by decide) u
  have hca := clamp01_abs u
  generalize R.clampQ 0 1 u = c at hc0 hc1 hca ⊢
  have hF0 := FKr_nonneg M c
  have hK : R.Eqv (n1 (FS M c * FSc M c)) (FKr M c) := R.eqv_trans (n1_respects (FS_FSc M c)) (R.eqv_trans (n1_ofR _) (R.abs_of_nonneg' hF0))
  have hX0 := n1_nonneg (H c + -H (R.ofQ 0))
  have hC0 : R.Le (R.ofQ 0) (R.ofQ (qn (fejC B (ωH k + 1)))) := R.ofQ_le (Q.ofNat_nonneg _)
  have hε0 : R.Le (R.ofQ 0) (R.ofQ (invSucc k)) := R.ofQ_le (Q.invSucc_nonneg _)
  refine R.le_trans (n1_mul_le _ _) (R.le_trans (R.mul_le_mul_left hX0 (R.le_of_eqv hK)) ?_)
  have small : R.Le (n1 (H c + -H (R.ofQ 0))) (R.ofQ (invSucc k)) →
      R.Le (n1 (H c + -H (R.ofQ 0)) * FKr M c) (R.ofQ (invSucc k) * FKr M c + R.ofQ (qn (fejC B (ωH k + 1)))) :=
    fun hX => R.le_trans (R.mul_le_mul_right_r hX hF0) (R.le_trans (R.le_of_eqv (R.eqv_symm (add_zero_r _))) (R.add_le_add (R.le_refl _) hC0))
  have hδ : Q.Le (invSucc (ωH k + 1)) (invSucc (ωH k)) := Q.invSucc_anti (Nat.le_succ _)
  refine R.le_cases (c + -R.ofQ (invSucc (ωH k + 1))) (fun hA => small ?_) (fun hB' => ?_)
  · refine hH k c (R.ofQ 0) hca abs01 (R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects (RE.eqv [c] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0)
      fun v => by
        show Q.Eqv (v 0 + -0) (v 0)
        generalize v 0 = a; pring)) (R.abs_of_nonneg' hc0))) (R.le_trans (R.le_of_sub_nonpos' hA) (R.ofQ_le hδ)))
  · refine R.le_cases (c + -(R.ofQ 1 + -R.ofQ (invSucc (ωH k + 1)))) (fun hB1 => ?_) (fun hB2 => small ?_)
    · have hF := FKr_le (d := ωH k + 1) (Nat.succ_le_succ (Nat.zero_le _)) M (R.ge_of_sub_nonneg' hB') (R.le_of_sub_nonpos' hB1)
      have hX : R.Le (n1 (H c + -H (R.ofQ 0))) (R.ofQ (qn (2 * B))) :=
        R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add (hB c hca) (R.le_of_eqv_of_le (n1_neg _) (hB _ abs01)))
          (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (show Q.Eqv (qn B + qn B) (qn (2 * B)) by pring)))))
      exact R.le_trans (rmul_le2 hX hF (R.ofQ_le (Q.ofNat_nonneg _)) hF0) (R.le_trans (R.le_of_eqv (fejC_eqv B (ωH k + 1)))
        (R.le_trans (R.le_of_eqv (R.eqv_symm (zero_add_r _))) (R.add_le_add (R.mul_nonneg hε0 hF0) (R.le_refl _))))
    · have h := R.ge_of_sub_nonneg' hB2
      have hd1 : R.Le (R.abs (c + -R.ofQ 1)) (R.ofQ (invSucc (ωH k))) := by
        refine R.abs_le_of_two ?_ (R.le_trans (R.add_le_add hc1 (R.le_refl _)) (R.le_trans (R.le_of_eqv (R.self_sub_eqv _)) (R.ofQ_le (Q.invSucc_nonneg _))))
        refine R.le_trans (R.ofQ_le (Q.neg_le_neg' hδ)) ?_
        refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-invSucc (ωH k + 1)))
          (e2 := .add (.add (.const 1) (.neg (.const (invSucc (ωH k + 1))))) (.neg (.const 1))) fun _ => by
            show Q.Eqv (-invSucc (ωH k + 1)) (1 + -invSucc (ωH k + 1) + -1)
            generalize invSucc (ωH k + 1) = i; pring)) (R.add_le_add h (R.le_refl _))
      exact R.le_of_eqv_of_le (n1_respects (add_respects (eqv_refl _) (neg_respects (eqv_symm hper)))) (hH k c (R.ofQ 1) hca abs11 hd1)

end

theorem FS_respects (M : Nat) {x y : R} (h : R.Eqv x y) : Eqv (FS M x) (FS M y) :=
  esum_respects' fun _ _ => ee_respects (R.mul_respects (R.eqv_refl _) h)

theorem FSc_respects (M : Nat) {x y : R} (h : R.Eqv x y) : Eqv (FSc M x) (FSc M y) :=
  esum_respects' fun _ _ => ee_respects (R.neg_respects (R.mul_respects (R.eqv_refl _) h))

section
variable {H : R → C} {ωH : Nat → Nat} (hH : UC01 H ωH) {B : Nat} (hB : ∀ t, R.Le (R.abs t) (R.ofQ (qn 1)) → R.Le (n1 (H t)) (R.ofQ (qn B)))
  (hper : Eqv (H (R.ofQ 1)) (H (R.ofQ 0)))

include hH hB hper in
/-- **Fejér's theorem** at `0`: `n1 (∫₀¹ H K_M − M H(0)) ≤ 2(M/(k+1) + 8B(d+1)²)`, `d = ω k + 1`. -/
theorem fejer (k M : Nat) {ω : Nat → Nat} (hG : UC01 (fun u => H u * (FS M u * FSc M u)) ω) :
    R.Le (n1 (int01 _ hG + -(ofR (R.ofQ (qn M)) * H (R.ofQ 0)))) (R.ofQ (qn 2) * (R.ofQ (invSucc k) * R.ofQ (qn M) + R.ofQ (qn (fejC B (ωH k + 1))))) := by
  have hKc := uc_clamp (FK_uc M)
  have hHc := uc_clamp hH
  have bH : ∀ t, R.Le (R.abs t) (R.ofQ (qn 1)) → R.Le (n1 (H (R.clampQ 0 1 t))) (R.ofQ (qn B)) := fun t _ => hB _ (clamp01_abs t)
  have bK : ∀ t, R.Le (R.abs t) (R.ofQ (qn 1)) → R.Le (n1 (FS M (R.clampQ 0 1 t) * FSc M (R.clampQ 0 1 t))) (R.ofQ (qn (M * 2 * (M * 2)))) :=
    fun t _ => bd_mul (FS_bd M _) (FSc_bd M _)
  have hHK := uc_mul hHc hKc bH bK
  have hH0K := uci_cmul (H (R.ofQ 0)) hKc
  have hnH0K := uc_neg hH0K
  have hφ := uc_add hHK hnH0K
  have cl : ∀ q : Q, Q.Le 0 q → Q.Le q 1 → R.Eqv (R.ofQ q) (R.clampQ 0 1 (R.ofQ q)) := fun q h0 h1 => R.eqv_symm (clamp_self h0 h1)
  have qabs : ∀ q : Q, Q.Le 0 q → Q.Le q 1 → R.Le (R.abs (R.ofQ q)) (R.ofQ (qn 1)) := fun q h0 h1 =>
    R.abs_ofQ_le (qabs_le h0 (Q.le_trans h1 (by decide)))
  have e1 : Eqv (int01 _ hG) (int01 _ hHK) :=
    intI_congr_on hG hHK q_abs0 q_abs1 q_abs0 q_abs1 (by decide) fun q h0 h1 =>
      mul_respects (uc01_respects hH (qabs q h0 h1) (clamp01_abs _) (cl q h0 h1)) (mul_respects (FS_respects M (cl q h0 h1)) (FSc_respects M (cl q h0 h1)))
  have eK : Eqv (int01 _ hKc) (ofR (R.ofQ (qn M))) :=
    eqv_trans (intI_congr_on hKc (FK_uc M) q_abs0 q_abs1 q_abs0 q_abs1 (by decide) fun q h0 h1 =>
      mul_respects (FS_respects M (R.eqv_symm (cl q h0 h1))) (FSc_respects M (R.eqv_symm (cl q h0 h1)))) (int_FK M (FK_uc M))
  have e3 := int01_cmul (H (R.ofQ 0)) hKc hH0K
  have e4 := int01_add hHK hnH0K hφ
  have e5 := int01_neg hH0K hnH0K
  have hM : Eqv (ofR (R.ofQ (qn M)) * H (R.ofQ 0)) (int01 _ hH0K) :=
    eqv_trans (mul_comm _ _) (eqv_trans (mul_respects (eqv_refl _) (eqv_symm eK)) (eqv_symm e3))
  have hmain : Eqv (int01 _ hG + -(ofR (R.ofQ (qn M)) * H (R.ofQ 0))) (int01 _ hφ) :=
    eqv_trans (add_respects e1 (neg_respects hM)) (eqv_symm (eqv_trans e4 (add_respects (eqv_refl _) e5)))
  have hεK := uci_cmul (ofR (R.ofQ (invSucc k))) hKc
  have hGg := uc_add hεK (uc_const (ofR (R.ofQ (qn (fejC B (ωH k + 1))))))
  have eG0 := eqv_trans (int01_add hεK (uc_const _) hGg) (add_respects (eqv_trans (int01_cmul _ hKc hεK) (mul_respects (eqv_refl _) eK)) (int01_const _ _))
  have eG : R.Eqv (int01 _ hGg).re (R.ofQ (invSucc k) * R.ofQ (qn M) + R.ofQ (qn (fejC B (ωH k + 1)))) :=
    R.eqv_trans eG0.1 (RE.eqv [] (e1 := .add (.add (.mul (.const (invSucc k)) (.const (qn M))) (.neg (.mul (.const 0) (.const 0)))) (.const (qn (fejC B (ωH k + 1)))))
      (e2 := .add (.mul (.const (invSucc k)) (.const (qn M))) (.const (qn (fejC B (ωH k + 1))))) fun _ => by
        show Q.Eqv (invSucc k * qn M + -(0 * 0) + qn (fejC B (ωH k + 1))) (invSucc k * qn M + qn (fejC B (ωH k + 1)))
        generalize invSucc k * qn M = a; generalize qn (fejC B (ωH k + 1)) = b; pring)
  have pt : ∀ y, R.Le (n1 (H (R.clampQ 0 1 y) * (FS M (R.clampQ 0 1 y) * FSc M (R.clampQ 0 1 y)) + -(H (R.ofQ 0) * (FS M (R.clampQ 0 1 y) * FSc M (R.clampQ 0 1 y)))))
      (ofR (R.ofQ (invSucc k)) * (FS M (R.clampQ 0 1 y) * FSc M (R.clampQ 0 1 y)) + ofR (R.ofQ (qn (fejC B (ωH k + 1))))).re := by
    intro y
    have hre : R.Eqv (FS M (R.clampQ 0 1 y) * FSc M (R.clampQ 0 1 y)).re (FKr M (R.clampQ 0 1 y)) := (FS_FSc M _).1
    refine R.le_of_eqv_of_le (n1_respects (fej_alg _ _ _)) (R.le_trans (fejer_pt hH hB hper k M y) (R.le_of_eqv ?_))
    generalize FS M (R.clampQ 0 1 y) * FSc M (R.clampQ 0 1 y) = Kz at hre
    generalize FKr M (R.clampQ 0 1 y) = Fk at hre
    refine R.eqv_symm (R.eqv_trans (RE.eqv [Kz.re, Kz.im]
      (e1 := .add (.add (.mul (.const (invSucc k)) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (.const (qn (fejC B (ωH k + 1)))))
      (e2 := .add (.mul (.const (invSucc k)) (.var 0)) (.const (qn (fejC B (ωH k + 1))))) fun v => by
        show Q.Eqv (invSucc k * v 0 + -(0 * v 1) + qn (fejC B (ωH k + 1))) (invSucc k * v 0 + qn (fejC B (ωH k + 1)))
        generalize v 0 = a; generalize v 1 = b; generalize invSucc k = i; generalize qn (fejC B (ωH k + 1)) = q; pring)
      (R.add_respects (R.mul_respects (R.eqv_refl _) hre) (R.eqv_refl _)))
  have cre := R.integral_abs_le_int (reUC hφ) (reUC hGg) (fun y _ => R.le_trans (abs_re_le _) (pt y)) (by decide) q_abs0 q_abs1
  have cim := R.integral_abs_le_int (imUC hφ) (reUC hGg) (fun y _ => R.le_trans (abs_im_le _) (pt y)) (by decide) q_abs0 q_abs1
  refine R.le_of_eqv_of_le (n1_respects hmain) (R.le_trans (R.add_le_add cre cim) ?_)
  refine R.le_of_eqv (R.eqv_trans (R.add_respects eG eG) ?_)
  generalize R.ofQ (invSucc k) * R.ofQ (qn M) + R.ofQ (qn (fejC B (ωH k + 1))) = X
  exact RE.eqv [X] (e1 := .add (.var 0) (.var 0)) (e2 := .mul (.const (qn 2)) (.var 0)) fun v => by
    show Q.Eqv (v 0 + v 0) (qn 2 * v 0)
    generalize v 0 = x; pring

end

end C

end TDLean.PureReal
