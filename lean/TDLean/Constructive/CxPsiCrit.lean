/-
  TDLean.Constructive.CxPsiCrit -- **W936: the digamma and constant terms moved to the critical line** (move 11,
  Weil positivity for all test functions of small support).

  In the variable `z` of an admissible weight (`adW A (rE t) = H(−2t + i)`, `Cx.adW_rE`) the right edge `Re w = 3/4`
  is the line `Im z = 1` and the critical line `Re w = 1/4` is the real axis. Here:
  * strip shifts (`Cx.ps_shift_one`, `Cx.ps_shift_k`): `∫ H(x + i) dx = ∫ H(x) dx` and the same with a kernel
    `1/(z − p)` whose pole is far from the strip `0 ≤ Im z ≤ 1` (`Cx.rect_cauchy`, `Cx.far_zero`, `Cx.shift_gen`, the strip
    decay of `AdmW`);
  * the change of variables `x = −2t` (`Cx.ps_cov`);
  * **`Cx.ps_int0`**: `2·∫ adW A (rE t) dt = ∫_ℝ H(x) dx`;
  * **`Cx.ps_ws`**: `2·∫ adW A (rE t)·(1/(k+1) − 1/(rE t + k)) dt = (1/(k+1))∫_ℝ H − 2i∫_ℝ H(x)/(x + i(2k+½)) dx`
    (the Weierstrass terms of `ψ`, `Cx.gwPsi_split`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPWUp
import TDLean.Constructive.CxGWPsi
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Bounds on the strip -/

/-- **`‖H(z)‖ ≤ C_H/(n+1)²`** on `|Im z| ≤ 1`, `|Re z| ≥ n`. -/
theorem ps_H_bd (A : AdmW) {z : Cx} (hy : R.Le (R.abs z.im) (R.ofQ (mq 1))) {n : Nat} (hn : R.Le (R.ofQ (mq n)) (R.abs z.re)) :
    R.Le (norm (A.H z)) (R.ofQ (mq A.CH * (invSucc n * invSucc n))) := by
  have hd := A.dec z hy
  have hx2 : R.Le (R.ofQ (mq n * mq n)) (z.re * z.re) := sq_ge (ofInt_nonneg _) hn
  have hq : Q.Le (mq (n + 1)) (1 + mq n * mq n) :=
    Q.le_trans (mq_le_of (Nat.add_le_add_right (Nat.le_mul_self n) 1)) (Q.le_of_eqv (by
      unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; push_cast; iring))
  have h1 : R.Le (R.ofQ (mq (n + 1))) (R.ofQ 1 + z.re * z.re) :=
    R.le_trans (R.le_trans (R.ofQ_le hq) (R.le_of_eqv (R.eqv_symm R.ofQ_add))) (R.add_le_add (R.le_refl _) hx2)
  have hP0 : R.Le (R.ofQ 0) (R.ofQ (mq (n + 1))) := R.ofQ_le (ofInt_nonneg _)
  have hP : R.Le (R.ofQ (mq (n + 1)) * R.ofQ (mq (n + 1))) ((R.ofQ 1 + z.re * z.re) * (R.ofQ 1 + z.re * z.re)) :=
    rmul_le2 h1 h1 (R.le_trans hP0 h1) hP0
  have hN := norm_nonneg (A.H z)
  have h2 : R.Le (norm (A.H z) * (R.ofQ (mq (n + 1)) * R.ofQ (mq (n + 1)))) (R.ofQ (mq A.CH)) :=
    R.le_trans (R.mul_le_mul_left' hN hP) hd
  generalize norm (A.H z) = X at h2 hN ⊢
  generalize A.CH = CH at h2 ⊢
  have e : R.Eqv X (X * (R.ofQ (mq (n + 1)) * R.ofQ (mq (n + 1))) * R.ofQ (invSucc n * invSucc n)) :=
    RE.eqv [X] (e1 := .var 0) (e2 := .mul (.mul (.var 0) (.mul (.const (mq (n + 1))) (.const (mq (n + 1)))))
      (.const (invSucc n * invSucc n))) fun v => by qrc
  refine R.le_trans (R.le_of_eqv e) (R.le_trans (R.mul_le_mul_nonneg h2 (R.ofQ_le (Q.mul_nonneg (invSucc_nonneg _)
    (invSucc_nonneg _)))) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .mul (.const (mq CH)) (.const (invSucc n * invSucc n))) (e2 := .const (mq CH * (invSucc n * invSucc n)))
    fun v => by qrc

theorem ps_H_bd0 (A : AdmW) {z : Cx} (hy : R.Le (R.abs z.im) (R.ofQ (mq 1))) : R.Le (norm (A.H z)) (R.ofQ (mq A.CH)) :=
  R.le_trans (ps_H_bd A hy (n := 0) (R.le_trans (R.ofQ_le (ofInt_nonneg 0)) (R.abs_nonneg _)))
    (R.le_of_eqv (R.ofQ_eqv (by generalize A.CH = c; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring)))

/-- An entire function along a horizontal line is locally uniformly continuous. -/
theorem ps_locE {F F' : Cx → Cx} (E : Ent F F') (y0 : Q) {Yb : Nat} (hy : R.Le (R.abs (R.ofQ y0)) (R.ofQ (mq Yb))) :
    LocUC (fun u => F ⟨u, R.ofQ y0⟩) (fun A k => E.ωu (A + Yb) k) := by
  intro A k x y hx hy' hxy
  have bx : Ball (A + Yb) ⟨x, R.ofQ y0⟩ := R.le_trans (R.add_le_add hx hy) (R.le_of_eqv (mq_add _ _))
  have byy : Ball (A + Yb) ⟨y, R.ofQ y0⟩ := R.le_trans (R.add_le_add hy' hy) (R.le_of_eqv (mq_add _ _))
  refine E.uc (A + Yb) k _ _ bx byy (R.le_trans ?_ hxy)
  show R.Le (R.abs (x + -y) + R.abs (R.ofQ y0 + -R.ofQ y0)) _
  refine R.le_of_eqv (R.eqv_trans (R.add_respects (R.eqv_refl _) (R.eqv_trans (R.abs_respects (RE.eqv []
    (e1 := .add (.const y0) (.neg (.const y0))) (e2 := .const 0) fun v => by qrc)) (R.abs_ofQ_eqv 0))) ?_)
  exact RE.eqv [R.abs (x + -y)] (e1 := .add (.var 0) (.const (Q.abs 0))) (e2 := .var 0) fun v => by
    simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, show (Q.abs 0).num = 0 from rfl,
      show (Q.abs 0).den = 1 from rfl]; push_cast; iring

theorem ps_abs0 : R.Le (R.abs (R.ofQ 0)) (R.ofQ (mq 1)) := R.le_trans (R.le_of_eqv (R.abs_ofQ_eqv 0)) (R.ofQ_le (by decide))

theorem ps_abs1 : R.Le (R.abs (R.ofQ (mq 1))) (R.ofQ (mq 1)) := R.abs_ofQ_le (mq_abs_le 1)

theorem ps_absp (y0 : Q) (hy : R.Le (R.abs (R.ofQ y0)) (R.ofQ (mq 1))) {py : Q} {C : Nat} (hC2 : Q.Le (Q.abs py) (mq C)) :
    R.Le (R.abs (R.ofQ y0 + -R.ofQ py)) (R.ofQ (mq (1 + C))) :=
  R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add hy (R.le_trans (R.le_of_eqv (R.abs_neg_eqv _))
    (R.le_trans (R.le_of_eqv (R.abs_ofQ_eqv py)) (R.ofQ_le hC2)))) (R.le_of_eqv (mq_add _ _)))

/-! ## Line functions on `Im z = y₀ ∈ {0, 1}` -/

/-- `H` on the line `Im z = y₀`. -/
abbrev psP (A : AdmW) (y0 : Q) (u : R) : Cx := A.H ⟨u, R.ofQ y0⟩

/-- `H(z)/(z − p)` on the line `Im z = y₀`. -/
abbrev psK (A : AdmW) (px py : Q) (E : Nat) (y0 : Q) (u : R) : Cx := A.H ⟨u, R.ofQ y0⟩ * kern px py (E + 1) ⟨u, R.ofQ y0⟩

theorem psP_dec (A : AdmW) (y0 : Q) (hy : R.Le (R.abs (R.ofQ y0)) (R.ofQ (mq 1))) : TDecay (psP A y0) A.CH :=
  pu_tdec fun _ _ hu => ps_H_bd A hy hu

def psP_loc (A : AdmW) (y0 : Q) (hy : R.Le (R.abs (R.ofQ y0)) (R.ofQ (mq 1))) : (ω : Nat → Nat → Nat) ×' LocUC (psP A y0) ω :=
  ⟨_, ps_locE A.ent y0 hy⟩

/-- Every point of the strip `0 ≤ Im z ≤ 1` is far from `p`. -/
abbrev PsFar (px py : Q) (E : Nat) : Prop := ∀ z : Cx, R.Le (R.ofQ 0) z.im → R.Le z.im (R.ofQ (mq 1)) → Far px py E z

theorem ps_im01 {y0 : Q} (h0 : Q.Le 0 y0) (h1 : Q.Le y0 (mq 1)) (u : R) :
    R.Le (R.ofQ 0) (⟨u, R.ofQ y0⟩ : Cx).im ∧ R.Le (⟨u, R.ofQ y0⟩ : Cx).im (R.ofQ (mq 1)) := ⟨R.ofQ_le h0, R.ofQ_le h1⟩

theorem psK_pt (A : AdmW) {px py : Q} {E : Nat} (hFS : PsFar px py E) {y0 : Q} (h0 : Q.Le 0 y0) (h1 : Q.Le y0 (mq 1))
    (hy : R.Le (R.abs (R.ofQ y0)) (R.ofQ (mq 1))) (n : Nat) (u : R) (hu : R.Le (R.ofQ (mq n)) (R.abs u)) :
    R.Le (norm (psK A px py E y0 u)) (R.ofQ (mq (A.CH * (2 * (E + 1))) * (invSucc n * invSucc n))) := by
  refine R.le_trans (qbd_mul (Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg (invSucc_nonneg n) (invSucc_nonneg n)))
    (ps_H_bd A hy hu) (pu_kern_bd (hFS _ (ps_im01 h0 h1 u).1 (ps_im01 h0 h1 u).2))) (R.le_of_eqv (R.ofQ_eqv ?_))
  generalize invSucc n = i; generalize A.CH = c
  unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring

theorem psK_dec (A : AdmW) {px py : Q} {E : Nat} (hFS : PsFar px py E) {y0 : Q} (h0 : Q.Le 0 y0) (h1 : Q.Le y0 (mq 1))
    (hy : R.Le (R.abs (R.ofQ y0)) (R.ofQ (mq 1))) : TDecay (psK A px py E y0) (A.CH * (2 * (E + 1))) :=
  pu_tdec (psK_pt A hFS h0 h1 hy)

def psK_loc (A : AdmW) {px py : Q} {E : Nat} (hFS : PsFar px py E) {y0 : Q} (h0 : Q.Le 0 y0) (h1 : Q.Le y0 (mq 1))
    (hy : R.Le (R.abs (R.ofQ y0)) (R.ofQ (mq 1))) {C : Nat} (hC1 : Q.Le (Q.abs px) (mq C)) (hC2 : Q.Le (Q.abs py) (mq C)) :
    (ω : Nat → Nat → Nat) ×' LocUC (psK A px py E y0) ω :=
  ⟨_, locuc_mul (ps_locE A.ent y0 hy) (pu_lock px py y0 E (C := 1 + C) (Q.le_trans hC1 (mq_le_of (Nat.le_add_left _ _)))
    (ps_absp y0 hy hC2)) (fun u => ps_H_bd0 A hy) (fun u => pu_kern_bd (hFS _ (ps_im01 h0 h1 u).1 (ps_im01 h0 h1 u).2))⟩

/-! ## The strip shifts -/

theorem ps_hy : Q.Lt 0 (mq 1) := by unfold Q.Lt mq ofInt; decide

theorem ps_hb1 : Q.Le (Q.abs 0) (mq 1) := zero_abs_le 1

theorem ps_hb2 : Q.Le (Q.abs (mq 1)) (mq 1) := mq_abs_le 1

theorem ps_vim (N : Nat) {x : Q} (t : R) :
    R.Le (R.ofQ 0) (vp x 0 (mq 1) t).im ∧ R.Le (vp x 0 (mq 1) t).im (R.ofQ (mq 1)) ∧
      R.Le (R.abs (vp x 0 (mq 1) t).im) (R.ofQ (mq 1)) := by
  have a := R.clampQ_lo 0 (mq 1) t
  have b := R.clampQ_hi (Q.le_of_lt ps_hy) t
  refine ⟨a, b, R.abs_le_of_both b (R.le_trans (R.neg_le_neg a) (R.le_trans (R.le_of_eqv (RE.eqv []
    (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by simp only [RE.ev]; decide)) (R.ofQ_le (by decide))))⟩

theorem ps_vre (N : Nat) {x : Q} (hx : Q.Le (mq (N + 1)) (Q.abs x)) (t : R) :
    R.Le (R.ofQ (mq (N + 1))) (R.abs (vp x 0 (mq 1) t).re) :=
  R.le_trans (R.ofQ_le hx) (R.le_of_eqv (R.eqv_symm (R.abs_ofQ_eqv x)))

theorem ps_qN (c : Nat) (N : Nat) : Q.Le (mq c * (invSucc (N + 1) * invSucc (N + 1))) (mq c * invSucc N) := by
  refine Q.mul_le_mul_left' (ofInt_nonneg _) (Q.le_trans (Q.mul_le_mul_left' (invSucc_nonneg _) (invSucc_le_one _))
    (Q.le_trans (Q.le_of_eqv (qmul1 _)) (invSucc_anti (Nat.le_succ N))))

theorem ps_vside_one (A : AdmW) (N : Nat) {x : Q} (hx : Q.Le (mq (N + 1)) (Q.abs x)) (t : R) :
    R.Le (norm (A.H (vp x 0 (mq 1) t))) (R.ofQ (mq A.CH * invSucc N)) :=
  R.le_trans (ps_H_bd A (ps_vim N t).2.2 (ps_vre N hx t)) (R.ofQ_le (ps_qN _ N))

theorem ps_vside_k (A : AdmW) {px py : Q} {E : Nat} (hFS : PsFar px py E) (N : Nat) {x : Q}
    (hx : Q.Le (mq (N + 1)) (Q.abs x)) (t : R) :
    R.Le (norm (A.H (vp x 0 (mq 1) t) * kern px py (E + 1) (vp x 0 (mq 1) t))) (R.ofQ (mq (A.CH * (2 * (E + 1))) * invSucc N)) := by
  refine R.le_trans (qbd_mul (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)) (ps_vside_one A N hx t)
    (pu_kern_bd (hFS _ (ps_vim N t).1 (ps_vim N t).2.1))) (R.le_of_eqv (R.ofQ_eqv ?_))
  generalize invSucc N = i; generalize A.CH = c
  unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring

theorem ps_lim_alg (T B : Cx) (h : Eqv (T + -B) (-ofR (R.ofQ 0))) : Eqv T B :=
  eqv_of_norm_sub (R.le_of_eqv (norm_zero_eqv (eqv_trans h (CE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0)
    (fun v => by pwcer) (fun v => by pwcer)))))

/-- **`∫ H(x + i) dx = ∫ H(x) dx`.** -/
theorem ps_shift_one (A : AdmW) {ω1 ω0 : Nat → Nat → Nat} {K1 K0 : Nat} (hU1 : LocUC (psP A (mq 1)) ω1)
    (hD1 : TDecay (psP A (mq 1)) K1) (hU0 : LocUC (psP A 0) ω0) (hD0 : TDecay (psP A 0) K0) :
    Eqv (LInt (psP A (mq 1)) hU1 hD1) (LInt (psP A 0) hU0 hD0) :=
  ps_lim_alg _ _ (shift_gen (F := A.H) (fun h => A.ent.eF h) ps_hy ps_hb1 ps_hb2
    (fun N => ((A.ent.holo (sgR_bd N ps_hy ps_hb1 ps_hb2)).uF.mono (fun _ h => h)))
    (fun N => rect_cauchy (F := A.H) (fun e => A.ent.eF e) (A.ent.holo (sgR_bd N ps_hy ps_hb1 ps_hb2)).uF
      (A.ent.holo (sgR_bd N ps_hy ps_hb1 ps_hb2)).der (show 1 ≤ N + 1 + 1 by omega) (sgR N ps_hy) (fun _ h => h)
      (sgR_bd N ps_hy ps_hb1 ps_hb2))
    hU1 hD1 hU0 hD0 (C := A.CH) (fun N t => ps_vside_one A N (Q.le_abs_self _) t)
    (fun N t => ps_vside_one A N (Q.le_trans (Q.le_abs_self _) (Q.le_of_eqv (Q.eqv_symm (Q.abs_neg _)))) t))

/-- **`∫ H(x + i)/(x + i − p) dx = ∫ H(x)/(x − p) dx`** for `p` far from the strip. -/
theorem ps_shift_k (A : AdmW) {px py : Q} {E : Nat} (hFS : PsFar px py E) {C : Nat} (hC1 : Q.Le (Q.abs px) (mq C))
    (hC2 : Q.Le (Q.abs py) (mq C)) {ω1 ω0 : Nat → Nat → Nat} {K1 K0 : Nat} (hU1 : LocUC (psK A px py E (mq 1)) ω1)
    (hD1 : TDecay (psK A px py E (mq 1)) K1) (hU0 : LocUC (psK A px py E 0) ω0) (hD0 : TDecay (psK A px py E 0) K0) :
    Eqv (LInt (psK A px py E (mq 1)) hU1 hD1) (LInt (psK A px py E 0) hU0 hD0) := by
  have hU : ∀ N, UCS (sgR N ps_hy).In (fun z => A.H z * kern px py (E + 1) z) _ := fun N =>
    ucs_mul (A.ent.holo (sgR_bd N ps_hy ps_hb1 ps_hb2)).uF
      ((kern_ucs px py (E + 1) (N + 1 + 1 + C)).mono fun z hz => pu_pbox hC1 hC2 (sgR_bd N ps_hy ps_hb1 ps_hb2) hz)
      (A.ent.holo (sgR_bd N ps_hy ps_hb1 ps_hb2)).bF
      (fun z hz => kern_bd_box (pu_pbox hC1 hC2 (sgR_bd N ps_hy ps_hb1 ps_hb2) hz))
  exact ps_lim_alg _ _ (shift_gen (F := fun z => A.H z * kern px py (E + 1) z)
    (fun h => mul_respects (A.ent.eF h) (kern_respects _ _ _ h)) ps_hy ps_hb1 ps_hb2 hU
    (fun N => far_zero (F := A.H) (fun e => A.ent.eF e) (A.ent.holo (sgR_bd N ps_hy ps_hb1 ps_hb2)).der
      (A.ent.holo (sgR_bd N ps_hy ps_hb1 ps_hb2)).bF (fun z hz => (A.ent.holo (sgR_bd N ps_hy ps_hb1 ps_hb2)).bF' z hz)
      (show 1 ≤ N + 1 + 1 by omega) (Nat.le_refl E) (sgR N ps_hy) (fun _ h => h) (fun z hz => hFS z hz.2.1 hz.2.2) _ _)
    hU1 hD1 hU0 hD0 (C := A.CH * (2 * (E + 1))) (fun N t => ps_vside_k A hFS N (Q.le_abs_self _) t)
    (fun N t => ps_vside_k A hFS N (Q.le_trans (Q.le_abs_self _) (Q.le_of_eqv (Q.eqv_symm (Q.abs_neg _)))) t))

/-! ## The change of variables `x = −2t` -/

theorem ps_tdneg {f : R → Cx} {K : Nat} (hD : TDecay f K) : TDecay (fun u => f (-u)) K := fun n u hu =>
  hD n (-u) (R.le_trans hu (R.le_of_eqv (R.eqv_symm (R.abs_neg_eqv u))))

/-- **`2 ∫ f(−2t) dt = ∫ f`.** -/
theorem ps_cov {f : R → Cx} {ω ω' : Nat → Nat → Nat} {K K' : Nat} (hU : LocUC f ω) (hD : TDecay f K)
    (hU' : LocUC (fun t => f (R.ofQ (qr 2 0) * -t)) ω') (hD' : TDecay (fun t => f (R.ofQ (qr 2 0) * -t)) K') :
    Eqv (ofR (R.ofQ (qr 2 0)) * LInt (fun t => f (R.ofQ (qr 2 0) * -t)) hU' hD') (LInt f hU hD) :=
  eqv_trans (mul_respects (eqv_refl _) (LInt_neg (f := fun u => f (R.ofQ (qr 2 0) * u)) (locuc_sc2 hU) (decay_sc2 hD) hU' hD'))
    (LInt_scale (by decide) hU hD (locuc_sc2 hU) (decay_sc2 hD))

/-- Line data of `t ↦ f(−2t)`. -/
theorem ps_cov_loc {f : R → Cx} {ω : Nat → Nat → Nat} (hU : LocUC f ω) :
    LocUC (fun t => f (R.ofQ (qr 2 0) * -t)) (fun A k => 2 * ω (2 * A) k + 1) := locuc_neg (f := fun u => f (R.ofQ (qr 2 0) * u)) (locuc_sc2 hU)

theorem ps_cov_dec {f : R → Cx} {K : Nat} (hD : TDecay f K) : TDecay (fun t => f (R.ofQ (qr 2 0) * -t)) K :=
  ps_tdneg (f := fun u => f (R.ofQ (qr 2 0) * u)) (decay_sc2 hD)

/-! ## The constant term -/

/-- **`2·∫ adW A (rE t) dt = ∫_ℝ H(x) dx`.** -/
theorem ps_int0 (A : AdmW) :
    Eqv (ofR (R.ofQ (qr 2 0)) * gwInt0 A) (LInt (psP A 0) (psP_loc A 0 ps_abs0).2 (psP_dec A 0 ps_abs0)) := by
  have c := LInt_congr (gw0_loc A).2 (gw0_dec A) (ps_cov_loc (psP_loc A (mq 1) ps_abs1).2) (ps_cov_dec (psP_dec A (mq 1) ps_abs1))
    (fun t => adW_rE A t)
  exact eqv_trans (mul_respects (eqv_refl _) c) (eqv_trans (ps_cov (psP_loc A (mq 1) ps_abs1).2 (psP_dec A (mq 1) ps_abs1) _ _)
    (ps_shift_one A (psP_loc A (mq 1) ps_abs1).2 (psP_dec A (mq 1) ps_abs1) _ _))

/-! ## The Weierstrass terms -/

/-- The pole `−i(2k + ½)` of the `k`-th term in the variable `z`. -/
abbrev psy (k : Nat) : Q := -(mq (2 * k) + invSucc 1)

theorem psy_far (k : Nat) : PsFar 0 (psy k) 1 := by
  intro z h0 _
  refine Or.inr (R.le_trans ?_ (R.le_abs_self' _))
  have hk : R.Le (R.ofQ 0) (R.ofQ (mq (2 * k))) := R.ofQ_le (ofInt_nonneg _)
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 1)) (e2 := .add (.add (.const 0) (.const 0)) (.const (invSucc 1)))
    fun v => by simp only [RE.ev]; decide)) (R.le_trans (R.add_le_add (R.add_le_add h0 hk) (R.le_refl _)) (R.le_of_eqv ?_))
  exact RE.eqv [z.im] (e1 := .add (.add (.var 0) (.const (mq (2 * k)))) (.const (invSucc 1)))
    (e2 := .add (.var 0) (.neg (.const (-(mq (2 * k) + invSucc 1))))) fun v => by qrc

theorem psy_abs (k : Nat) : Q.Le (Q.abs (psy k)) (mq (2 * k + 1)) := by
  refine Q.le_trans (Q.le_of_eqv (Q.abs_neg _)) (Q.le_trans (Q.abs_add_le _ _) (Q.le_trans (Q.add_le_add (mq_abs_le _)
    (show Q.Le (Q.abs (invSucc 1)) (mq 1) by decide)) ?_))
  unfold Q.Le mq ofInt; simp only [add_num, add_den]; push_cast; omega

/-- `w + k = (−i/2)(z − p_k)` for `w = rE t`, `z = −2t + i`. -/
theorem ps_wz (t : R) (k : Nat) :
    Eqv (rE t + ofR (R.ofQ (mq k))) (-(cI * ofR (R.ofQ (invSucc 1))) * (⟨R.ofQ (qr 2 0) * -t, R.ofQ (mq 1)⟩ + -ctr 0 (psy k))) :=
  ⟨RE.eqv [t] (e1 := (.add (.const (invSucc 3 + invSucc 1)) (.const (mq k))))
      (e2 := (.add (.mul (.neg (.add (.mul (.const (0)) (.const (invSucc 1))) (.neg (.mul (.const (1)) (.const (0)))))) (.add (.mul (.const (qr 2 0)) (.neg (.var 0))) (.neg (.const (0))))) (.neg (.mul (.neg (.add (.mul (.const (0)) (.const (0))) (.mul (.const (1)) (.const (invSucc 1))))) (.add (.const (mq 1)) (.neg (.const (-(mq (2 * k) + invSucc 1)))))))))
      fun v => by qrc,
   RE.eqv [t] (e1 := (.add (.var 0) (.const (0))))
      (e2 := (.add (.mul (.neg (.add (.mul (.const (0)) (.const (invSucc 1))) (.neg (.mul (.const (1)) (.const (0)))))) (.add (.const (mq 1)) (.neg (.const (-(mq (2 * k) + invSucc 1)))))) (.mul (.neg (.add (.mul (.const (0)) (.const (0))) (.mul (.const (1)) (.const (invSucc 1))))) (.add (.mul (.const (qr 2 0)) (.neg (.var 0))) (.neg (.const (0)))))))
      fun v => by qrc⟩

theorem ps_z_far (t : R) (k : Nat) : Far 0 (psy k) 1 ⟨R.ofQ (qr 2 0) * -t, R.ofQ (mq 1)⟩ :=
  psy_far k _ (R.ofQ_le (ofInt_nonneg 1)) (R.le_refl _)

/-- **`1/(w + k) = 2i/(z − p_k)`.** -/
theorem ps_inv (t : R) (k : Nat) :
    Eqv (inv (rE t + ofR (R.ofQ (mq k))) (wsA t k))
      (ofR (R.ofQ (mq 2)) * cI * kern 0 (psy k) (1 + 1) ⟨R.ofQ (qr 2 0) * -t, R.ofQ (mq 1)⟩) := by
  refine eqv_symm (inv_unique ?_ (mul_inv _ (wsA t k)))
  have hk := kern_mul (far_dsq (Nat.le_refl 1) (ps_z_far t k))
  refine eqv_trans (mul_respects (ps_wz t k) (eqv_refl _)) ?_
  generalize (⟨R.ofQ (qr 2 0) * -t, R.ofQ (mq 1)⟩ : Cx) + -ctr 0 (psy k) = W at hk ⊢
  generalize kern 0 (psy k) (1 + 1) ⟨R.ofQ (qr 2 0) * -t, R.ofQ (mq 1)⟩ = K at hk ⊢
  refine eqv_trans (CE.eqv [W, K] (e1 := .mul (.mul (.neg (.mul .ci (.const (invSucc 1)))) (.var 0))
      (.mul (.mul (.const (mq 2)) .ci) (.var 1)))
    (e2 := .mul (.mul (.var 0) (.var 1)) (.const 1)) (fun v => by pwcer) (fun v => by pwcer)) ?_
  exact eqv_trans (mul_respects hk (eqv_refl _)) (CE.eqv [] (e1 := .mul (.const 1) (.const 1)) (e2 := .const 1)
    (fun v => by pwcer) (fun v => by pwcer))

theorem ps_ws_pt (A : AdmW) (k : Nat) (t : R) :
    Eqv ((gwsF A) k t) (ofR (R.ofQ (invSucc k)) * psP A (mq 1) (R.ofQ (qr 2 0) * -t) +
      -(ofR (R.ofQ (mq 2)) * cI) * psK A 0 (psy k) 1 (mq 1) (R.ofQ (qr 2 0) * -t)) := by
  show Eqv (adW A (rE t) * (ofR (R.ofQ (invSucc k)) + -inv (rE t + ofR (R.ofQ (mq k))) (wsA t k))) _
  refine eqv_trans (mul_respects (adW_rE A t) (add_respects (eqv_refl _) (neg_respects (ps_inv t k)))) ?_
  exact CE.eqv [A.H ⟨R.ofQ (qr 2 0) * -t, R.ofQ (mq 1)⟩, kern 0 (psy k) (1 + 1) ⟨R.ofQ (qr 2 0) * -t, R.ofQ (mq 1)⟩]
    (e1 := .mul (.var 0) (.add (.const (invSucc k)) (.neg (.mul (.mul (.const (mq 2)) .ci) (.var 1)))))
    (e2 := .add (.mul (.const (invSucc k)) (.var 0)) (.mul (.neg (.mul (.const (mq 2)) .ci)) (.mul (.var 0) (.var 1))))
    (fun v => by pwcer) (fun v => by pwcer)

/-- Line data of the `k`-th kernel term on the real axis. -/
def psK0_loc (A : AdmW) (k : Nat) := psK_loc A (psy_far k) (Q.le_refl 0) (show Q.Le 0 (mq 1) by decide) ps_abs0
  (zero_abs_le (2 * k + 1)) (psy_abs k)


theorem psy_h01 : Q.Le 0 (mq 1) := by decide

/-- Line data of the `k`-th kernel term on `Im z = 1`. -/
def psK1_loc (A : AdmW) (k : Nat) := psK_loc A (psy_far k) psy_h01 (Q.le_refl _) ps_abs1 (zero_abs_le (2 * k + 1)) (psy_abs k)

theorem psK1_dec (A : AdmW) (k : Nat) : TDecay (psK A 0 (psy k) 1 (mq 1)) (A.CH * (2 * (1 + 1))) := psK_dec A (psy_far k) psy_h01 (Q.le_refl (mq 1)) ps_abs1

theorem psK0_dec (A : AdmW) (k : Nat) : TDecay (psK A 0 (psy k) 1 0) (A.CH * (2 * (1 + 1))) := psK_dec A (psy_far k) (Q.le_refl 0) psy_h01 ps_abs0

theorem ps_ws_alg (a b L1 L2 : Cx) : Eqv (ofR (R.ofQ (qr 2 0)) * (a * L1 + b * L2))
    (a * (ofR (R.ofQ (qr 2 0)) * L1) + b * (ofR (R.ofQ (qr 2 0)) * L2)) :=
  CE.eqv [a, b, L1, L2] (e1 := .mul (.const (qr 2 0)) (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))))
    (e2 := .add (.mul (.var 0) (.mul (.const (qr 2 0)) (.var 2))) (.mul (.var 1) (.mul (.const (qr 2 0)) (.var 3))))
    (fun v => by pwcer) (fun v => by pwcer)

/-- **The `k`-th Weierstrass term on the critical line**:
`2·∫ adW A (rE t)·(1/(k+1) − 1/(rE t + k)) dt = (1/(k+1))·∫_ℝ H − 2i·∫_ℝ H(x)/(x + i(2k+½)) dx`. -/
theorem ps_ws (A : AdmW) (k : Nat) :
    Eqv (ofR (R.ofQ (qr 2 0)) * LInt ((gwsF A) k) ((gwsF_loc A) k).2 (tdecay_m (gws_tpb A) k))
      (ofR (R.ofQ (invSucc k)) * LInt (psP A 0) (psP_loc A 0 ps_abs0).2 (psP_dec A 0 ps_abs0) +
        -(ofR (R.ofQ (mq 2)) * cI) * LInt (psK A 0 (psy k) 1 0) (psK0_loc A k).2 (psK0_dec A k)) := by
  have U1 := ps_cov_loc (psP_loc A (mq 1) ps_abs1).2
  have D1 := ps_cov_dec (psP_dec A (mq 1) ps_abs1)
  have U2 := ps_cov_loc (psK1_loc A k).2
  have D2 := ps_cov_dec (psK1_dec A k)
  have U1c := locuc_cmul (ofR (R.ofQ (invSucc k))) U1
  have D1c := tdecay_cmul' (ofR (R.ofQ (invSucc k))) D1
  have U2c := locuc_cmul (-(ofR (R.ofQ (mq 2)) * cI)) U2
  have D2c := tdecay_cmul' (-(ofR (R.ofQ (mq 2)) * cI)) D2
  have c0 := LInt_congr ((gwsF_loc A) k).2 (tdecay_m (gws_tpb A) k) (locuc_add U1c U2c) (tdecay_add' D1c D2c) (ps_ws_pt A k)
  have c1 := LInt_add' U1c D1c U2c D2c (locuc_add U1c U2c) (tdecay_add' D1c D2c)
  have c2 := LInt_cmul (ofR (R.ofQ (invSucc k))) U1 D1 U1c D1c
  have c3 := LInt_cmul (-(ofR (R.ofQ (mq 2)) * cI)) U2 D2 U2c D2c
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans c0 (eqv_trans c1 (add_respects c2 c3)))) (eqv_trans (ps_ws_alg _ _ _ _) ?_)
  refine add_respects (mul_respects (eqv_refl _) (eqv_trans (ps_cov (psP_loc A (mq 1) ps_abs1).2 (psP_dec A (mq 1) ps_abs1) U1 D1)
    (ps_shift_one A _ _ _ _))) (mul_respects (eqv_refl _) (eqv_trans (ps_cov (psK1_loc A k).2 (psK1_dec A k) U2 D2)
    (ps_shift_k A (psy_far k) (zero_abs_le (2 * k + 1)) (psy_abs k) _ _ _ _)))


end Cx

end TDLean.Constructive
