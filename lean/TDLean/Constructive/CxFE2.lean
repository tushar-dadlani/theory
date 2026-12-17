/-
  TDLean.Constructive.CxFE2 -- **the exponential on a half-line**: `e^{−cu}` is locally
  uniformly continuous, decays to the right for `Re c > 0`, its unit pieces are
  `(e^{−cn} − e^{−c(n+1)})/c`, and **`∫_0^∞ e^{−cu} du = 1/c`**. Also: `∫_0^∞` only sees `u ≥ 0`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxFE1
import TDLean.Constructive.CxNewmanHead
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **`∫_0^∞` only depends on `[0, ∞)`.** -/
theorem HInt_congr_nonneg {f g : R → Cx} {ω ω' : Nat → Nat → Nat} {K K' : Nat} (hU : LocUC f ω)
    (hD : RDecay f K) (hU' : LocUC g ω') (hD' : RDecay g K')
    (h : ∀ u, R.Le (R.ofQ 0) u → Eqv (f u) (g u)) :
    Eqv (HInt f hU hD) (HInt g hU' hD') :=
  dLim_congr _ _ fun n => intI_congr _ _ _ _ _ _ fun τ =>
    h _ (R.le_trans (R.ofQ_le (ofInt_nonneg n)) (argR_ge n τ))

/-- `e^{−cu}`. -/
abbrev eL (c : Cx) (u : R) : Cx := exp (-(c * ofR u))

theorem eL_respects (c : Cx) {u v : R} (h : R.Eqv u v) : Eqv (eL c u) (eL c v) :=
  exp_respects (neg_respects (mul_respects (eqv_refl _) (ofR_respects' h)))

abbrev eLip (C A : Nat) : Nat := 2 * eB (C * A) * ((1 + C * eB C) * C)

theorem eL_lip {c : Cx} {C A : Nat} (hC : R.Le (norm c) (R.ofQ (mq C))) {x y : R}
    (hx : R.Le (R.abs x) (R.ofQ (mq A))) (hy : R.Le (R.abs y) (R.ofQ (mq A)))
    (hxy : R.Le (R.abs (x + -y)) (R.ofQ (mq 1))) :
    R.Le (norm (eL c x + -eL c y)) (R.ofQ (mq (eLip C A)) * R.abs (x + -y)) := by
  have e : Eqv (-(c * ofR x) + -(-(c * ofR y))) (c * (ofR y + -ofR x)) :=
    ⟨RE.eqv [c.re, c.im, x, y]
        (e1 := .add (.neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0)))))
          (.neg (.neg (.add (.mul (.var 0) (.var 3)) (.neg (.mul (.var 1) (.const 0)))))))
        (e2 := .add (.mul (.var 0) (.add (.var 3) (.neg (.var 2))))
          (.neg (.mul (.var 1) (.add (.const 0) (.neg (.const 0)))))) fun v => by qringc,
     RE.eqv [c.re, c.im, x, y]
        (e1 := .add (.neg (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.var 2))))
          (.neg (.neg (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.var 3))))))
        (e2 := .add (.mul (.var 0) (.add (.const 0) (.neg (.const 0))))
          (.mul (.var 1) (.add (.var 3) (.neg (.var 2))))) fun v => by qringc⟩
  have hd : R.Le (norm (-(c * ofR x) + -(-(c * ofR y)))) (R.ofQ (mq C) * R.abs (x + -y)) :=
    R.le_of_eqv_of_le (norm_respects e) (R.le_trans (norm_mul_le_of hC) (R.mul_le_mul_ofQ
      (ofInt_nonneg _) (R.le_trans (norm_ofR_sub y x) (R.le_of_eqv (R.abs_sub_comm' x y)))))
  have hd1 : R.Le (norm (-(c * ofR x) + -(-(c * ofR y)))) (R.ofQ (mq C)) :=
    R.le_trans hd (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) hxy) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq C)) (.const (mq 1))) (e2 := .const (mq C)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; first | iring | (push_cast; iring))))
  have hb : R.Le (norm (eL c y)) (R.ofQ (mq (2 * eB (C * A)))) :=
    norm_exp_ball (bd_neg (bd_mul hC (R.le_of_eqv_of_le (norm_ofR _) hy)))
  refine R.le_trans (exp_sub_le _ _ hd1) (R.le_trans (rmul_le2 hb (R.mul_le_mul_left'
    (R.ofQ_le (ofInt_nonneg _)) hd) (R.ofQ_le (ofInt_nonneg _)) (R.mul_nonneg (R.ofQ_le
      (ofInt_nonneg _)) (norm_nonneg _))) (R.le_of_eqv ?_))
  exact RE.eqv [R.abs (x + -y)] (e1 := .mul (.const (mq (2 * eB (C * A))))
    (.mul (.const (mq (1 + C * eB C))) (.mul (.const (mq C)) (.var 0))))
    (e2 := .mul (.const (mq (eLip C A))) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = z; unfold eLip; generalize eB (C * A) = E1
      generalize eB C = E2
      unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, Int.natCast_mul]; first | iring | (push_cast; iring)

theorem eL_locuc (c : Cx) : LocUC (eL c) (fun A k => eLip (cxM c) A * (k + 1)) := by
  intro A k x y hx hy h
  have hc1 : R.Le (R.abs (x + -y)) (R.ofQ (mq 1)) :=
    R.le_trans h (R.ofQ_le (Q.le_trans (invSucc_le_one _) (by unfold Q.Le mq ofInt; decide)))
  refine R.le_trans (eL_lip (norm_le_cxM c) hx hy hc1) (R.le_trans
    (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) h) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq (eLip (cxM c) A))) (.const (invSucc (eLip (cxM c) A * (k + 1)))))
      (e2 := .const (ofInt ((eLip (cxM c) A : Nat) : Int) * invSucc (eLip (cxM c) A * (k + 1))))
      fun _ => Q.eqv_refl _)) (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _)))))

/-- **Decay of `e^{−cu}`** for `Re c ≥ 1/(2j+2)`, `‖c‖ ≤ S`. -/
theorem eL_rdecay {c : Cx} {j S : Nat} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) c.re)
    (hS : R.Le (norm c) (R.ofQ (mq S))) : RDecay (eL c) (2 * (eB S * gKL j)) := by
  intro n u hu
  have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le (ofInt_nonneg _)) hu
  have hre : R.Eqv (-(c * ofR u)).re (c.re + -(c.re * (u + R.ofQ 1))) :=
    RE.eqv [c.re, c.im, u] (e1 := .neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0)))))
      (e2 := .add (.var 0) (.neg (.mul (.var 0) (.add (.var 2) (.const 1))))) fun v => by qringc
  have hx : R.Le (R.ofQ (mq n)) (u + R.ofQ 1) :=
    R.le_trans hu (R.le_trans (R.le_of_eqv (RE.eqv [u] (e1 := .var 0) (e2 := .add (.var 0) (.const 0))
      fun v => by qringc)) (R.add_le_add (R.le_refl u) (R.ofQ_le (by unfold Q.Le; decide))))
  have h1 : R.Le (R.ofQ 1) (u + R.ofQ 1) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1) (e2 := .add (.const 0) (.const 1))
      fun v => by qr2)) (R.add_le_add hu0 (R.le_refl _))
  have h11 : R.Le (R.ofQ 1) ((u + R.ofQ 1) * (u + R.ofQ 1)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1) (e2 := .mul (.const 1) (.const 1))
      fun v => by qr2)) (rmul_le2 h1 h1 (R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) h1)
        (R.ofQ_le (by unfold Q.Le; decide)))
  have hE := R.exp_nonneg (-(c.re * (u + R.ofQ 1)))
  have key : R.Le (R.exp (-(c.re * (u + R.ofQ 1))))
      ((u + R.ofQ 1) * (u + R.ofQ 1) * R.exp (-(c.re * (u + R.ofQ 1)))) :=
    R.le_trans (R.le_of_eqv (RE.eqv [R.exp (-(c.re * (u + R.ofQ 1)))] (e1 := .var 0)
      (e2 := .mul (.const 1) (.var 0)) fun v => by qringc)) (R.mul_le_mul_nonneg h11 hE)
  refine R.le_trans (norm_exp_le2 _) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (R.le_trans (R.le_of_eqv (R.eqv_trans (R.exp_respects hre) (R.exp_add _ _)))
      (rmul_le2 (rexp_le_eB' (re_le_S hS)) (R.le_trans key (rexp_left hd hx))
        (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _)))) (R.le_of_eqv ?_))
  exact RE.eqv [r2 n] (e1 := .mul (.const (mq 2)) (.mul (.const (mq (eB S)))
    (.mul (.const (mq (gKL j))) (.var 0))))
    (e2 := .mul (.const (mq (2 * (eB S * gKL j)))) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = z; generalize eB S = E; generalize gKL j = G
      unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, Int.natCast_mul]; first | iring | (push_cast; iring)

theorem fe_expo_alg (c : Cx) (a b : R) : Eqv (-(c * ofR (a + b)))
    (-(c * ofR a) + -((c + ofR (R.ofQ 0)) * ofR (R.ofQ 1 * b))) :=
  ⟨RE.eqv [c.re, c.im, a, b]
      (e1 := (.neg (.add (.mul (.var 0) (.add (.var 2) (.var 3))) (.neg (.mul (.var 1) (.const 0))))))
      (e2 := (.add (.neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0))))) (.neg (.add (.mul (.add (.var 0) (.const 0)) (.mul (.const 1) (.var 3))) (.neg (.mul (.add (.var 1) (.const 0)) (.const 0))))))) fun v => by qringc,
    RE.eqv [c.re, c.im, a, b]
      (e1 := (.neg (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.add (.var 2) (.var 3))))))
      (e2 := (.add (.neg (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.var 2)))) (.neg (.add (.mul (.add (.var 0) (.const 0)) (.const 0)) (.mul (.add (.var 1) (.const 0)) (.mul (.const 1) (.var 3))))))) fun v => by qringc⟩

theorem fe_expo2_alg (c : Cx) (a : R) : Eqv (-(c * ofR a) + -((c + ofR (R.ofQ 0)) * ofR (R.ofQ 1)))
    (-(c * ofR (a + R.ofQ 1))) :=
  ⟨RE.eqv [c.re, c.im, a]
      (e1 := (.add (.neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0))))) (.neg (.add (.mul (.add (.var 0) (.const 0)) (.const 1)) (.neg (.mul (.add (.var 1) (.const 0)) (.const 0)))))))
      (e2 := (.neg (.add (.mul (.var 0) (.add (.var 2) (.const 1))) (.neg (.mul (.var 1) (.const 0)))))) fun v => by qringc,
    RE.eqv [c.re, c.im, a]
      (e1 := (.add (.neg (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.var 2)))) (.neg (.add (.mul (.add (.var 0) (.const 0)) (.const 0)) (.mul (.add (.var 1) (.const 0)) (.const 1))))))
      (e2 := (.neg (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.add (.var 2) (.const 1)))))) fun v => by qringc⟩

theorem fe_step5_alg (E X I : Cx) : Eqv (E * ((ofR (R.ofQ 1) + -X) * I)) ((E + -(E * X)) * I) :=
  ⟨RE.eqv [E.re, E.im, X.re, X.im, I.re, I.im]
      (e1 := (.add (.mul (.var 0) (.add (.mul (.add (.const 1) (.neg (.var 2))) (.var 4)) (.neg (.mul (.add (.const 0) (.neg (.var 3))) (.var 5))))) (.neg (.mul (.var 1) (.add (.mul (.add (.const 1) (.neg (.var 2))) (.var 5)) (.mul (.add (.const 0) (.neg (.var 3))) (.var 4)))))))
      (e2 := (.add (.mul (.add (.var 0) (.neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))))) (.var 4)) (.neg (.mul (.add (.var 1) (.neg (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))))) (.var 5))))) fun v => by qringc,
    RE.eqv [E.re, E.im, X.re, X.im, I.re, I.im]
      (e1 := (.add (.mul (.var 0) (.add (.mul (.add (.const 1) (.neg (.var 2))) (.var 5)) (.mul (.add (.const 0) (.neg (.var 3))) (.var 4)))) (.mul (.var 1) (.add (.mul (.add (.const 1) (.neg (.var 2))) (.var 4)) (.neg (.mul (.add (.const 0) (.neg (.var 3))) (.var 5)))))))
      (e2 := (.add (.mul (.add (.var 0) (.neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))))) (.var 5)) (.mul (.add (.var 1) (.neg (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))))) (.var 4)))) fun v => by qringc⟩

theorem fe_tele_alg (A B D I : Cx) : Eqv ((A + -B) * I + (B + -D) * I) ((A + -D) * I) :=
  ⟨RE.eqv [A.re, A.im, B.re, B.im, D.re, D.im, I.re, I.im]
      (e1 := (.add (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 6)) (.neg (.mul (.add (.var 1) (.neg (.var 3))) (.var 7)))) (.add (.mul (.add (.var 2) (.neg (.var 4))) (.var 6)) (.neg (.mul (.add (.var 3) (.neg (.var 5))) (.var 7))))))
      (e2 := (.add (.mul (.add (.var 0) (.neg (.var 4))) (.var 6)) (.neg (.mul (.add (.var 1) (.neg (.var 5))) (.var 7))))) fun v => by qringc,
    RE.eqv [A.re, A.im, B.re, B.im, D.re, D.im, I.re, I.im]
      (e1 := (.add (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 7)) (.mul (.add (.var 1) (.neg (.var 3))) (.var 6))) (.add (.mul (.add (.var 2) (.neg (.var 4))) (.var 7)) (.mul (.add (.var 3) (.neg (.var 5))) (.var 6)))))
      (e2 := (.add (.mul (.add (.var 0) (.neg (.var 4))) (.var 7)) (.mul (.add (.var 1) (.neg (.var 5))) (.var 6)))) fun v => by qringc⟩

theorem fe_fin_alg (e I : Cx) : Eqv ((ofR (R.ofQ 1) + -e) * I + -I) (-(e * I)) :=
  ⟨RE.eqv [e.re, e.im, I.re, I.im]
      (e1 := (.add (.add (.mul (.add (.const 1) (.neg (.var 0))) (.var 2)) (.neg (.mul (.add (.const 0) (.neg (.var 1))) (.var 3)))) (.neg (.var 2))))
      (e2 := (.neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))))) fun v => by qringc,
    RE.eqv [e.re, e.im, I.re, I.im]
      (e1 := (.add (.add (.mul (.add (.const 1) (.neg (.var 0))) (.var 3)) (.mul (.add (.const 0) (.neg (.var 1))) (.var 2))) (.neg (.var 3))))
      (e2 := (.neg (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))))) fun v => by qringc⟩

/-- `Re c ≥ 1/(d+1)` makes `c` apart from `0`. -/
def apart_of_re {c : Cx} {d : Nat} (hd : R.Le (R.ofQ (invSucc d)) c.re) : Apart0 c :=
  ⟨d, R.le_trans hd (R.le_trans (R.le_abs_self' _) (abs_re_le c))⟩

theorem cz_eqv (c : Cx) : Eqv c (c + ofR (R.ofQ 0)) :=
  ⟨RE.eqv [c.re] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qringc,
   RE.eqv [c.im] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qringc⟩

/-- **The unit pieces**: `∫_n^{n+1} e^{−cu} du = (e^{−cn} − e^{−c(n+1)})/c`. -/
theorem hpiece_eL (c : Cx) (a : Apart0 c) (n : Nat) :
    Eqv (hpiece (eL c) (eL_locuc c) n)
      ((eL c (R.ofQ (mq n)) + -eL c (R.ofQ (mq (n + 1)))) * inv c a) := by
  have b : Apart0 (c + ofR (R.ofQ 0)) := a.congr (cz_eqv c)
  have hE := uci_cmul (eL c (R.ofQ (mq n))) (jint_ucω (ofR (R.ofQ 0)) (R.ofQ 1) c)
  have s1 : Eqv (hpiece (eL c) (eL_locuc c) n)
      (intI (fun τ => eL c (R.ofQ (mq n)) * jint (ofR (R.ofQ 0)) (R.ofQ 1) c τ) hE q_abs0 q_abs1) := by
    unfold hpiece
    refine intI_congr_on _ _ _ _ _ _ (by unfold Q.Le; decide) fun q h0 h1 => ?_
    have cq := clamp_self h0 h1
    have jq := jarg_self (q01_abs h0 h1)
    refine eqv_trans (eL_respects c (R.add_respects (R.eqv_refl _) cq)) ?_
    refine eqv_trans (exp_respects (fe_expo_alg c _ _)) (eqv_trans (exp_add _ _) ?_)
    refine mul_respects (eqv_refl _) (eqv_trans (exp_respects ?_) (eqv_symm (one_mul_eqv' _)))
    exact neg_respects (mul_respects (eqv_refl _) (ofR_respects' (R.mul_respects (R.eqv_refl _)
      (R.eqv_symm jq))))
  have s2 := intI_cmul (eL c (R.ofQ (mq n))) (jint_ucω (ofR (R.ofQ 0)) (R.ofQ 1) c) hE q_abs0 q_abs1
  have s3 := J_eq (ofR (R.ofQ 0)) (R.ofQ 1) c b
  unfold J at s3
  refine eqv_trans s1 (eqv_trans s2 (eqv_trans (mul_respects (eqv_refl _) (eqv_trans s3
    (mul_respects (eqv_refl _) (inv_respects (eqv_symm (cz_eqv c)) b a)))) ?_))
  refine eqv_trans (fe_step5_alg _ _ _) (mul_respects (add_respects (eqv_refl _) (neg_respects ?_))
    (eqv_refl _))
  refine eqv_trans (eqv_symm (exp_add _ _)) (exp_respects (eqv_trans (fe_expo2_alg c _)
    (neg_respects (mul_respects (eqv_refl _) (ofR_respects' (R.eqv_symm (mq_succ_eqv n)))))))

theorem dsum_eL (c : Cx) (a : Apart0 c) : ∀ N,
    Eqv (dsum (hpiece (eL c) (eL_locuc c)) N)
      ((eL c (R.ofQ (mq 0)) + -eL c (R.ofQ (mq (N + 1)))) * inv c a)
  | 0 => hpiece_eL c a 0
  | N + 1 => eqv_trans (add_respects (dsum_eL c a N) (hpiece_eL c a (N + 1))) (fe_tele_alg _ _ _ _)

theorem eL_zero (c : Cx) : Eqv (eL c (R.ofQ (mq 0))) (ofR (R.ofQ 1)) :=
  eqv_trans (exp_respects (zz_alg c)) exp_zero

/-- **`∫_0^∞ e^{−cu} du = 1/c`** for `Re c ≥ 1/(2j+2)`. -/
theorem HInt_eL {c : Cx} {j S : Nat} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) c.re)
    (hS : R.Le (norm c) (R.ofQ (mq S))) :
    Eqv (HInt (eL c) (eL_locuc c) (eL_rdecay hd hS)) (inv c (apart_of_re hd)) := by
  have hI := norm_inv_le c (apart_of_re hd)
  show Eqv (dLim (hpiece (eL c) (eL_locuc c)) (hpiece_bound (eL_locuc c) (eL_rdecay hd hS))) _
  refine dLim_eqv_of _ (C := 1) (fun k => dμ (2 * (eB S * gKL j) * (2 * ((apart_of_re hd).k + 1))) 0 k)
    fun k N hN => ?_
  have e := dsum_eL c (apart_of_re hd) N
  have hdec := eL_rdecay hd hS (N + 1) (R.ofQ (mq (N + 1))) (R.le_refl _)
  have hX : R.Le (r2 (N + 1)) (R.rpowNeg (R.ofQ (invSucc 0)) N) :=
    R.le_trans (r2_anti (Nat.le_succ N)) (R.rpow_anti (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .const (invSucc 0)) (e2 := .add (.const 0) (.const (invSucc 0))) fun v => by qr2))
      (R.add_le_add (R.ofQ_le (by unfold Q.Le; decide)) (R.le_refl _))) N)
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects (eqv_trans e (mul_respects
    (add_respects (eL_zero c) (eqv_refl _)) (eqv_refl _))) (eqv_refl _)) (fe_fin_alg _ _))) ?_
  refine R.le_of_eqv_of_le (norm_neg _) (R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 hdec hI
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ _)) (norm_nonneg _)) ?_))
  refine R.le_trans (R.mul_le_mul_nonneg (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hX)
    (R.ofQ_le (ofInt_nonneg _))) (R.le_trans (R.le_of_eqv ?_) (R.le_trans (derr hN)
      (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc k)) (e2 := .const (ofInt ((1 : Nat) : Int) *
        invSucc k)) fun v => by
          simp only [RE.ev]; unfold Q.Eqv ofInt invSucc; simp only [mul_num, mul_den]; first | iring | (push_cast; iring)))))
  exact RE.eqv [R.rpowNeg (R.ofQ (invSucc 0)) N]
    (e1 := .mul (.mul (.const (mq (2 * (eB S * gKL j)))) (.var 0)) (.const (mq (2 * ((apart_of_re hd).k + 1)))))
    (e2 := .mul (.const (mq (2 * (eB S * gKL j) * (2 * ((apart_of_re hd).k + 1)) * (0 + 1)))) (.var 0))
    fun v => by
      simp only [RE.ev]; generalize v 0 = z; generalize eB S * gKL j = E
      generalize (apart_of_re hd).k = A
      unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, Int.natCast_mul]; first | iring | (push_cast; iring)

end Cx

end TDLean.Constructive
