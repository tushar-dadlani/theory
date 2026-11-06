/-
  TDLean.PureReal.CFE2 -- **H75: the exponential on a half-line, with no axioms at all** (the parts of
  `TDLean.Constructive.CxFE2` the RH chain uses): `e^{−cu}` (`C.eL`, from `TDLean.PureReal.CBeta`) is locally uniformly
  continuous (`C.eL_locuc`), decays to the right for `Re c > 0` (`C.eL_rdecay`), its unit pieces are `(e^{−cn} − e^{−c(n+1)})/c`
  (`C.hpiece_eL`, from `C.J_eq`), and **`C.HInt_eL`**: `∫_0^∞ e^{−cu} du = 1/c`. Also: `∫_0^∞` only sees `u ≥ 0`
  (`C.HInt_congr_nonneg`).

  Guards: `TDLean/Audit/PureRealWave115.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CFE1
import TDLean.PureReal.CNewmanHead
import TDLean.PureReal.CZetaMisc

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

def feexpo_bL : CE := (.neg (.mul (.var 0) (.add (.var 1) (.var 2))))
def feexpo_bR : CE := (.add (.neg (.mul (.var 0) (.var 1))) (.neg (.mul (.add (.var 0) (.ofQ 0)) (.var 2))))

theorem feexpo_b (c A B : C) : Eqv (-((c * (A + B)))) ((-((c * A))) + (-(((c + (ofR (R.ofQ 0))) * B)))) := by
  have e : Eqv (feexpo_bL.toC [c, A, B]) (feexpo_bR.toC [c, A, B]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def feexpo2_bL : CE := (.add (.neg (.mul (.var 0) (.var 1))) (.neg (.mul (.add (.var 0) (.ofQ 0)) (.ofQ 1))))
def feexpo2_bR : CE := (.neg (.mul (.var 0) (.add (.var 1) (.ofQ 1))))

theorem feexpo2_b (c A : C) : Eqv ((-((c * A))) + (-(((c + (ofR (R.ofQ 0))) * (ofR (R.ofQ 1)))))) (-((c * (A + (ofR (R.ofQ 1)))))) := by
  have e : Eqv (feexpo2_bL.toC [c, A]) (feexpo2_bR.toC [c, A]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def fe_step5_algL : CE := (.mul (.var 0) (.mul (.add (.ofQ 1) (.neg (.var 1))) (.var 2)))
def fe_step5_algR : CE := (.mul (.add (.var 0) (.neg (.mul (.var 0) (.var 1)))) (.var 2))

theorem fe_step5_alg (E X I : C) : Eqv (E * (((ofR (R.ofQ 1)) + (-X)) * I)) ((E + (-((E * X)))) * I) := by
  have e : Eqv (fe_step5_algL.toC [E, X, I]) (fe_step5_algR.toC [E, X, I]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def fe_tele_algL : CE := (.add (.mul (.add (.var 0) (.neg (.var 1))) (.var 3)) (.mul (.add (.var 1) (.neg (.var 2))) (.var 3)))
def fe_tele_algR : CE := (.mul (.add (.var 0) (.neg (.var 2))) (.var 3))

theorem fe_tele_alg (A B D I : C) : Eqv (((A + (-B)) * I) + ((B + (-D)) * I)) ((A + (-D)) * I) := by
  have e : Eqv (fe_tele_algL.toC [A, B, D, I]) (fe_tele_algR.toC [A, B, D, I]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def fe_fin_algL : CE := (.add (.mul (.add (.ofQ 1) (.neg (.var 0))) (.var 1)) (.neg (.var 1)))
def fe_fin_algR : CE := (.neg (.mul (.var 0) (.var 1)))

theorem fe_fin_alg (e I : C) : Eqv ((((ofR (R.ofQ 1)) + (-e)) * I) + (-I)) (-((e * I))) := by
  have e : Eqv (fe_fin_algL.toC [e, I]) (fe_fin_algR.toC [e, I]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def elip_bL : CE := (.add (.neg (.mul (.var 0) (.var 1))) (.neg (.neg (.mul (.var 0) (.var 2)))))
def elip_bR : CE := (.mul (.var 0) (.add (.var 2) (.neg (.var 1))))

theorem elip_b (c X Y : C) : Eqv ((-((c * X))) + (-((-((c * Y)))))) (c * (Y + (-X))) := by
  have e : Eqv (elip_bL.toC [c, X, Y]) (elip_bR.toC [c, X, Y]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e


/-- **`∫_0^∞` only depends on `[0, ∞)`.** -/
theorem HInt_congr_nonneg {f g : R → C} {ω ω' : Nat → Nat → Nat} {K K' : Nat} (hU : LocUC f ω) (hD : RDecay f K) (hU' : LocUC g ω') (hD' : RDecay g K')
    (h : ∀ u, R.Le (R.ofQ 0) u → Eqv (f u) (g u)) : Eqv (HInt f hU hD) (HInt g hU' hD') :=
  dLim_congr _ _ fun n => intI_congr _ _ _ _ _ _ fun τ => h _ (R.le_trans (R.ofQ_le (Q.ofNat_nonneg n)) (argR_ge n τ))

theorem eL_respects (c : C) {u v : R} (h : R.Eqv u v) : Eqv (eL c u) (eL c v) := cexp_respects (neg_respects (mul_respects (eqv_refl _) (ofR_respects' h)))

abbrev eLip (Cn A : Nat) : Nat := 2 * eB (Cn * A) * ((1 + Cn * eB Cn) * Cn)

theorem elip_c (X Y Z : Nat) (x : R) : R.Eqv (R.ofQ (qn X) * (R.ofQ (qn Y) * (R.ofQ (qn Z) * x))) (R.ofQ (qn (X * (Y * Z))) * x) :=
  RE.eqv [x] (e1 := .mul (.const (qn X)) (.mul (.const (qn Y)) (.mul (.const (qn Z)) (.var 0)))) (e2 := .mul (.const (qn (X * (Y * Z)))) (.var 0)) fun v => by
    show Q.Eqv (qn X * (qn Y * (qn Z * v 0))) (qn (X * (Y * Z)) * v 0)
    generalize v 0 = y; pring

theorem eL_lip {c : C} {Cn A : Nat} (hC : R.Le (n1 c) (R.ofQ (qn Cn))) {x y : R} (hx : R.Le (R.abs x) (R.ofQ (qn A))) (hy : R.Le (R.abs y) (R.ofQ (qn A)))
    (hxy : R.Le (R.abs (x + -y)) (R.ofQ (qn 1))) : R.Le (n1 (eL c x + -eL c y)) (R.ofQ (qn (eLip Cn A)) * R.abs (x + -y)) := by
  have hd : R.Le (n1 (-(c * ofR x) + -(-(c * ofR y)))) (R.ofQ (qn Cn) * R.abs (x + -y)) :=
    R.le_of_eqv_of_le (n1_respects (elip_b _ _ _)) (R.le_trans (n1_mul_le_ofQ hC) (R.mul_le_mul_ofQ (Q.ofNat_nonneg _)
      (R.le_trans (norm_ofR_sub y x) (R.le_of_eqv (R.abs_sub_commR y x)))))
  have hd1 : R.Le (n1 (-(c * ofR x) + -(-(c * ofR y)))) (R.ofQ (qn Cn)) :=
    R.le_trans hd (R.le_trans (R.mul_le_mul_ofQ (Q.ofNat_nonneg _) hxy) (R.le_of_eqv (R.eqv_trans (qmul_nat _ _) (R.ofQ_eqv (by pring)))))
  have hb : R.Le (n1 (eL c y)) (R.ofQ (qn (2 * eB (Cn * A)))) := norm_exp_ball (bd_neg (bd_mul hC (R.le_of_eqv_of_le (n1_ofR _) hy)))
  exact R.le_trans (exp_sub_le _ _ hd1) (R.le_trans (rmul_le2 hb (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) hd) (R.ofQ_le (Q.ofNat_nonneg _))
    (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) (n1_nonneg _))) (R.le_of_eqv (elip_c _ _ _ _)))

theorem eL_locuc (c : C) : LocUC (eL c) (fun A k => eLip (cxM c) A * (k + 1)) := by
  intro A k x y hx hy h
  have hc1 : R.Le (R.abs (x + -y)) (R.ofQ (qn 1)) := R.le_trans h (R.ofQ_le (Q.le_trans (Q.invSucc_le_one _) (by decide)))
  exact R.le_trans (eL_lip (n1_le_cxM c) hx hy hc1) (small_mul h)

theorem rdec_c (E G : Nat) (z : R) : R.Eqv (R.ofQ (qn 2) * (R.ofQ (qn E) * (R.ofQ (qn G) * z))) (R.ofQ (qn (2 * (E * G))) * z) :=
  RE.eqv [z] (e1 := .mul (.const (qn 2)) (.mul (.const (qn E)) (.mul (.const (qn G)) (.var 0)))) (e2 := .mul (.const (qn (2 * (E * G)))) (.var 0)) fun v => by
    show Q.Eqv (qn 2 * (qn E * (qn G * v 0))) (qn (2 * (E * G)) * v 0)
    generalize v 0 = y; pring

/-- **Decay of `e^{−cu}`** for `Re c ≥ 1/(2j+2)`, `n1 c ≤ S`. -/
theorem eL_rdecay {c : C} {j S : Nat} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) c.re) (hS : R.Le (n1 c) (R.ofQ (qn S))) : RDecay (eL c) (2 * (eB S * gKL j)) := by
  intro n u hu
  have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le (Q.ofNat_nonneg _)) hu
  have hre : R.Eqv (-(c * ofR u)).re (c.re + -(c.re * (u + R.ofQ 1))) := by
    show R.Eqv (-(c.re * u + -(c.im * R.ofQ 0))) _
    generalize c.re = a; generalize c.im = b
    exact RE.eqv [a, b, u] (e1 := .neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0))))) (e2 := .add (.var 0) (.neg (.mul (.var 0) (.add (.var 2) (.const 1)))))
      fun v => by
        show Q.Eqv (-(v 0 * v 2 + -(v 1 * 0))) (v 0 + -(v 0 * (v 2 + 1)))
        generalize v 0 = x; generalize v 1 = y; generalize v 2 = z; pring
  have hx : R.Le (R.ofQ (qn n)) (u + R.ofQ 1) := R.le_trans hu (R.le_trans (R.le_of_eqv (R.eqv_symm (add_zero_r u))) (R.add_le_add (R.le_refl u) (R.ofQ_le (by decide))))
  have h1 : R.Le (R.ofQ 1) (u + R.ofQ 1) := R.le_trans (R.le_of_eqv (R.eqv_symm (zero_add_r _))) (R.add_le_add hu0 (R.le_refl _))
  have h11 : R.Le (R.ofQ 1) ((u + R.ofQ 1) * (u + R.ofQ 1)) :=
    R.le_trans (R.le_of_eqv (R.eqv_symm (R.one_mulR _))) (rmul_le2 h1 h1 (R.le_trans (R.ofQ_le (by decide)) h1) (R.ofQ_le (by decide)))
  have hE := R.exp_nonneg (-(c.re * (u + R.ofQ 1)))
  have key : R.Le (R.exp (-(c.re * (u + R.ofQ 1)))) ((u + R.ofQ 1) * (u + R.ofQ 1) * R.exp (-(c.re * (u + R.ofQ 1)))) :=
    R.le_trans (R.le_of_eqv (R.eqv_symm (R.one_mulR _))) (R.mul_le_mul_right_r h11 hE)
  exact R.le_trans (norm_exp_le2 _) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _))
    (R.le_trans (R.le_of_eqv (R.eqv_trans (R.exp_respects hre) (R.exp_add _ _))) (rmul_le2 (rexp_le_eB' (re_le_S hS)) (R.le_trans key (rexp_left hd hx))
      (R.ofQ_le (Q.ofNat_nonneg _)) (R.exp_nonneg _)))) (R.le_of_eqv (rdec_c _ _ _)))

theorem fe_expo_alg (c : C) (a b : R) : Eqv (-(c * ofR (a + b))) (-(c * ofR a) + -((c + ofR (R.ofQ 0)) * ofR (R.ofQ 1 * b))) :=
  eqv_trans (neg_respects (mul_respects (eqv_refl _) (ofR_add a b))) (eqv_trans (feexpo_b _ _ _)
    (add_respects (eqv_refl _) (neg_respects (mul_respects (eqv_refl _) (ofR_respects' (R.eqv_symm (R.one_mulR b)))))))

theorem fe_expo2_alg (c : C) (a : R) : Eqv (-(c * ofR a) + -((c + ofR (R.ofQ 0)) * ofR (R.ofQ 1))) (-(c * ofR (a + R.ofQ 1))) :=
  eqv_trans (feexpo2_b _ _) (neg_respects (mul_respects (eqv_refl _) (eqv_symm (ofR_add a (R.ofQ 1)))))

/-- **The unit pieces**: `∫_n^{n+1} e^{−cu} du = (e^{−cn} − e^{−c(n+1)})/c`. -/
theorem hpiece_eL (c : C) (a : Apart0 c) (n : Nat) :
    Eqv (hpiece (eL c) (eL_locuc c) n) ((eL c (R.ofQ (qn n)) + -eL c (R.ofQ (qn (n + 1)))) * invA c a) := by
  have b : Apart0 (c + ofR (R.ofQ 0)) := a.congr (cz_eqv c)
  have hE := uci_cmul (eL c (R.ofQ (qn n))) (jint_ucω (ofR (R.ofQ 0)) (R.ofQ 1) c)
  have s1 : Eqv (hpiece (eL c) (eL_locuc c) n) (intI (fun τ => eL c (R.ofQ (qn n)) * jint (ofR (R.ofQ 0)) (R.ofQ 1) c τ) hE q_abs0 q_abs1) := by
    unfold hpiece
    refine intI_congr_on _ _ _ _ _ _ (by decide) fun q h0 h1 => ?_
    have cq := clamp_self h0 h1
    have jq := jarg_self (q01_abs h0 h1)
    refine eqv_trans (eL_respects c (R.add_respects (R.eqv_refl _) cq)) ?_
    refine eqv_trans (cexp_respects (fe_expo_alg c _ _)) (eqv_trans (cexp_add _ _) ?_)
    refine mul_respects (eqv_refl _) (eqv_trans (cexp_respects ?_) (eqv_symm (onemul_alg _)))
    exact neg_respects (mul_respects (eqv_refl _) (ofR_respects' (R.mul_respects (R.eqv_refl _) (R.eqv_symm jq))))
  have s2 := intI_cmul (eL c (R.ofQ (qn n))) (jint_ucω (ofR (R.ofQ 0)) (R.ofQ 1) c) hE q_abs0 q_abs1
  have s3 := J_eq (ofR (R.ofQ 0)) (R.ofQ 1) c b
  unfold J at s3
  refine eqv_trans s1 (eqv_trans s2 (eqv_trans (mul_respects (eqv_refl _) (eqv_trans s3 (mul_respects (eqv_refl _) (inv_resp (eqv_symm (cz_eqv c)) b a)))) ?_))
  refine eqv_trans (fe_step5_alg _ _ _) (mul_respects (add_respects (eqv_refl _) (neg_respects ?_)) (eqv_refl _))
  exact eqv_trans (eqv_symm (cexp_add _ _)) (cexp_respects (eqv_trans (fe_expo2_alg c _) (neg_respects (mul_respects (eqv_refl _) (ofR_respects' (R.eqv_symm (qn_succ_eqvR n)))))))

theorem dsum_eL (c : C) (a : Apart0 c) : ∀ N, Eqv (dsum (hpiece (eL c) (eL_locuc c)) N) ((eL c (R.ofQ (qn 0)) + -eL c (R.ofQ (qn (N + 1)))) * invA c a)
  | 0 => hpiece_eL c a 0
  | N + 1 => eqv_trans (add_respects (dsum_eL c a N) (hpiece_eL c a (N + 1))) (fe_tele_alg _ _ _ _)

theorem eL_zero (c : C) : Eqv (eL c (R.ofQ (qn 0))) (ofR (R.ofQ 1)) :=
  eqv_trans (cexp_respects (eqv_trans (neg_respects (mul_respects (eqv_refl _) (ofR_respects' (R.ofQ_eqv (by decide))))) (zz_alg c))) cexp_zero

theorem heL_c (E A : Nat) (z : R) : R.Eqv ((R.ofQ (qn E) * z) * R.ofQ (qn A)) (R.ofQ (qn (E * A * (0 + 1))) * z) :=
  RE.eqv [z] (e1 := .mul (.mul (.const (qn E)) (.var 0)) (.const (qn A))) (e2 := .mul (.const (qn (E * A * (0 + 1)))) (.var 0)) fun v => by
    show Q.Eqv (qn E * v 0 * qn A) (qn (E * A * (0 + 1)) * v 0)
    generalize v 0 = y; pring

/-- **`∫_0^∞ e^{−cu} du = 1/c`** for `Re c ≥ 1/(2j+2)`. -/
theorem HInt_eL {c : C} {j S : Nat} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) c.re) (hS : R.Le (n1 c) (R.ofQ (qn S))) :
    Eqv (HInt (eL c) (eL_locuc c) (eL_rdecay hd hS)) (invA c (apart_of_re hd)) := by
  have hI := n1_invA_le c (apart_of_re hd)
  show Eqv (dLim (hpiece (eL c) (eL_locuc c)) (hpiece_bound (eL_locuc c) (eL_rdecay hd hS))) _
  refine dLim_eqv_of _ (Cn := 1) (fun k => dμ (2 * (eB S * gKL j) * (2 * ((apart_of_re hd).k + 1))) 0 k) fun k N hN => ?_
  have e := dsum_eL c (apart_of_re hd) N
  have hdec := eL_rdecay hd hS (N + 1) (R.ofQ (qn (N + 1))) (R.le_refl _)
  have hX : R.Le (r2 (N + 1)) (R.rpowNeg (R.ofQ (invSucc 0)) N) :=
    R.le_trans (r2_anti (Nat.le_succ N)) (R.rpow_anti (R.le_trans (R.le_of_eqv (R.eqv_symm (zero_add_r _))) (R.add_le_add (R.ofQ_le (by decide)) (R.le_refl _))) N)
  refine R.le_of_eqv_of_le (n1_respects (eqv_trans (add_respects (eqv_trans e (mul_respects (add_respects (eL_zero c) (eqv_refl _)) (eqv_refl _))) (eqv_refl _)) (fe_fin_alg _ _))) ?_
  refine R.le_of_eqv_of_le (n1_neg _) (R.le_trans (n1_mul_le _ _) (R.le_trans (rmul_le2 hdec hI (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) (R.rpow_nonneg _ _)) (n1_nonneg _)) ?_))
  refine R.le_trans (R.mul_le_mul_right_r (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) hX) (R.ofQ_le (Q.ofNat_nonneg _)))
    (R.le_trans (R.le_of_eqv (heL_c _ _ _)) (R.le_trans (derr hN) (R.le_of_eqv (R.ofQ_eqv (show Q.Eqv (invSucc k) (qn 1 * invSucc k) by generalize invSucc k = i; pring)))))

end C

end TDLean.PureReal
