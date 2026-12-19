/-
  TDLean.Constructive.CxDBNLow -- **W1220: `|H_0|` is bounded below off the strip `|Im z| ≤ 1`, with a constant
  that is only exponential in `|z|`** (de Bruijn plan, Part D, step 1).

  `H_0(z) = Ξ(z/2)/8 = ξ(2w)/8` at `w = 1/4 + iz/4`. Off the strip, `|Im z| ≥ 1 + δ`, the point `2w` (or its mirror
  `1 − 2w`) lies in `Re s ≥ 1 + δ/2`, where `ξ(s) = s(s−1)/2·π^{−s/2}Γ(s/2)ζ(s)` has the four factors bounded below.
  The polynomial-model argument of Part D needs `log(1/|H_0|) = o(|z|²)`, so the crude `Γ` bound `Cx.gam_low_all`
  (exponent of order `|w|⁴`) is not enough. Here instead:

  * `Cx.dbl_gline`: on the line `Re w = 1/4`, `|Γ(1/4 + it/2)|² ≥ c·e^{−(½ log(T+1) + (π/2)T)}` (`Cx.zgam_nsq8` above
    height 47, `Cx.gam_low_all` at the fixed bound 49 below);
  * **`Cx.dbl_gam`**: for `Re v ≥ 1/4`, `|Im v| ≤ T`: `|Γ(v)|² ≥ dbGc·e^{−(½ log(2T+1) + (π/2)·2T)}` by moving right
    along the horizontal line (`Cx.gam_hratio`, Gauss's product), with `Γ(Re v) ≥ c` (`Cx.gam_real_low`) and
    `|Γ(1/4)| ≤ GamB 3 1`;
  * `Cx.dbl_expT`: `e^{−(½ log(2T+1) + (π/2)·2T)} ≥ 1/((2T+1)·81^{2T})`;
  * **`Cx.dbl_xi`**, **`Cx.dbn_low`**: for `|Im z| ≥ 1 + 1/(d+1)` and `‖z‖ ≤ U`:
    `|H_0(z)|² ≥ 1/(dbLK d·dbLM^{U+1})` with explicit `dbLK d`, `dbLM`.

  This uses only that `ζ` has no zeros in `Re s > 1` (the Möbius series, `Cx.zeta_lower`); zeros of `ξ` are not
  data, and nothing here concerns the critical strip. Unconditional; RH is open.
  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxDBNId
import TDLean.Constructive.CxGamSharp
import TDLean.Constructive.CxGamRealLow
import TDLean.Constructive.CxEFRefl
import TDLean.Constructive.CxXiLowWide
import TDLean.Constructive.CxWeilPrime
import TDLean.Constructive.CxPiCert
import TDLean.Constructive.CxZetaLowMu

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- push_cast-free copy (core `push_cast` loops here). -/
local macro "dbqN" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; (try iring)))


theorem dbl_piHalf_nn : R.Le (R.ofQ 0) R.piHalf :=
  R.le_trans (R.ofQ_le (by decide : Q.Le 0 qpiL)) piHalf_ge_cert

/-- The exponent `½ log(T+1) + (π/2)T`. -/
abbrev dbLE (T : Nat) : R := R.ofQ (invSucc 1) * R.lnat T + R.piHalf * R.ofQ (mq T)

theorem dbl_E_nn (T : Nat) : R.Le (R.ofQ 0) (dbLE T) :=
  R.add_nonneg' (R.mul_nonneg (R.ofQ_le (invSucc_nonneg 1)) (R.lnat_nonneg T))
    (R.mul_nonneg dbl_piHalf_nn (R.ofQ_le (ofInt_nonneg T)))

theorem dbl_expE_le1 (T : Nat) : R.Le (R.exp (-dbLE T)) (R.ofQ 1) :=
  R.le_trans (R.exp_mono (R.le_trans (R.neg_le_neg (dbl_E_nn T)) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0))
    (e2 := .const 0) fun v => by dbq)))) (R.le_of_eqv R.exp_zero)

theorem dbl_mulc_le {X : R} {q : Q} (hq0 : Q.Le 0 q) (hq : Q.Le q 1) (hX : R.Le (R.ofQ 0) X) :
    R.Le (R.ofQ q * X) X :=
  R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le hq) hX) (R.le_of_eqv (RE.eqv [X] (e1 := .mul (.const 1) (.var 0))
    (e2 := .var 0) fun v => by dbq))

theorem dbl_low_aux {G : Nat} {E Y : R} (hE0 : R.Le (R.ofQ 0) E) (hE1 : R.Le E (R.ofQ 1))
    (hg : R.Le (R.ofQ (invSucc G)) Y) : R.Le (R.ofQ (invSucc G * invSucc 7) * E) Y := by
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.mul_respects (ofQ_mul2 _ _) (R.eqv_refl _)) (R.mul_assoc _ _ _)))
    (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg G)) (R.le_trans (dbl_mulc_le (invSucc_nonneg 7)
      (invSucc_le_one 7) hE0) hE1)) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (invSucc G)) (.const 1))
        (e2 := .const (invSucc G)) fun v => by dbq)) hg))

theorem dbl_high_aux {G : Nat} {E Y : R} (hE0 : R.Le (R.ofQ 0) E) (h : R.Le (R.ofQ (invSucc 7) * E) Y) :
    R.Le (R.ofQ (invSucc G * invSucc 7) * E) Y :=
  R.le_trans (R.le_of_eqv (R.eqv_trans (R.mul_respects (ofQ_mul2 _ _) (R.eqv_refl _)) (R.mul_assoc _ _ _)))
    (R.le_trans (dbl_mulc_le (invSucc_nonneg _) (invSucc_le_one _) (R.mul_nonneg (R.ofQ_le (invSucc_nonneg 7)) hE0)) h)

/-- **`Γ` on the line `Re w = 1/4`.** -/
theorem dbl_gline {S' T : Nat} (t : R) (ht0 : R.Le (R.ofQ 0) t) (ht : R.Le t (R.ofQ (mq T)))
    (hd : R.Le (R.ofQ (invSucc 3)) (wLine t).re) (hS : R.Le (norm (wLine t)) (R.ofQ (mq S'))) :
    R.Le (R.ofQ (invSucc (GLA 49) * invSucc 7) * R.exp (-dbLE T)) (normSq (Gam 3 S' (wLine t) hd hS)) := by
  refine R.le_cases ((wLine t).im + -R.ofQ (mq 48)) (fun h1 => ?_) (fun h1 => ?_)
  · -- low: `‖w‖ ≤ 49`, the fixed-bound estimate
    have him0 : R.Le (R.ofQ 0) (wLine t).im := R.mul_nonneg (R.ofQ_le (invSucc_nonneg 1)) ht0
    have him : R.Le (wLine t).im (R.ofQ (mq 48)) := by
      have := R.add_le_add h1 (R.le_refl (R.ofQ (mq 48)))
      exact R.le_of_eqv_of_le (RE.eqv [(wLine t).im] (e1 := .var 0)
        (e2 := .add (.add (.var 0) (.neg (.const (mq 48)))) (.const (mq 48))) fun v => by dbq)
        (R.le_trans this (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 0) (.const (mq 48))) (e2 := .const (mq 48))
          fun v => by dbq)))
    have h49 : R.Le (norm (wLine t)) (R.ofQ (mq 49)) := by
      show R.Le (R.abs (R.ofQ (invSucc 3)) + R.abs (wLine t).im) _
      refine R.le_trans (R.add_le_add (R.abs_ofQ_le (by decide : Q.Le (Q.abs (invSucc 3)) (mq 1)))
        (R.le_trans (R.le_of_eqv (R.abs_of_nonneg him0)) him)) (R.le_of_eqv ?_)
      exact RE.eqv [] (e1 := .add (.const (mq 1)) (.const (mq 48))) (e2 := .const (mq 49)) fun v => by dbq
    have hg := gam_low_all hd h49
    have hr : R.Eqv (normSq (Gam 3 49 (wLine t) hd h49)) (normSq (Gam 3 S' (wLine t) hd hS)) :=
      normSq_respects (Gam_resp (eqv_refl _) _ _ _ _)
    exact dbl_low_aux (R.exp_nonneg _) (dbl_expE_le1 T) (R.le_trans hg (R.le_of_eqv hr))
  · -- high: Stirling on the line
    have hIm : R.Le (R.ofQ (mq 47)) (wLine t).im := by
      refine R.le_trans (R.ofQ_le (jg_mq_nat_le (by decide : 47 ≤ 48))) ?_
      have := R.add_le_add h1 (R.le_refl (R.ofQ (mq 48)))
      refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq 48)) (e2 := .add (.const 0) (.const (mq 48)))
        fun v => by dbq)) (R.le_trans this (R.le_of_eqv ?_))
      exact RE.eqv [(wLine t).im] (e1 := .add (.add (.var 0) (.neg (.const (mq 48)))) (.const (mq 48)))
        (e2 := .var 0) fun v => by dbq
    have hz := zgam_nsq8 t ht0 ht hIm
    have habs : R.Le (R.abs t) (R.ofQ (mq T)) := R.le_of_eqv_of_le (R.abs_of_nonneg ht0) ht
    have hex : R.Le (R.exp (-dbLE T)) (R.exp (-(R.ofQ (invSucc 1) * R.lnat T + R.piHalf * R.abs t))) :=
      R.exp_mono (R.neg_le_neg (R.add_le_add (R.le_refl _) (R.mul_le_mul_left' dbl_piHalf_nn habs)))
    have hzg : R.Le (normSq (zGam t)) (normSq (Gam 3 S' (wLine t) hd hS)) := by
      show R.Le (normSq (exp (-(wLine t * ofR R.lpi)) * Gam 3 (cxM (wLine t)) (wLine t) (FD_gd (wFD t)).1
        (FD_gd (wFD t)).2)) _
      refine R.le_trans (R.le_of_eqv (normSq_mul _ _)) (R.le_trans (R.mul_le_mul_nonneg (exp_lpi_up
        (R.le_trans (R.ofQ_le (invSucc_nonneg 3)) hd)) (normSq_nonneg _)) (R.le_of_eqv ?_))
      refine R.eqv_trans (RE.eqv [normSq (Gam 3 (cxM (wLine t)) (wLine t) (FD_gd (wFD t)).1 (FD_gd (wFD t)).2)]
        (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by dbq) ?_
      exact normSq_respects (Gam_resp (eqv_refl _) _ _ _ _)
    exact dbl_high_aux (R.exp_nonneg _) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 7)) hex)
      (R.le_trans hz hzg))

/-! ## `Γ` at every point of `Re v ≥ 1/4` -/

theorem dbl_nsq_re (u : Cx) : R.Le (u.re * u.re) (normSq u) :=
  R.le_trans (R.le_of_eqv (RE.eqv [u.re * u.re] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by dbq))
    (R.add_le_add (R.le_refl _) (R.mul_self_nonneg _))

theorem dbl_div_aux {A B C D cA : R} {b : Q} {G : Nat} (hA : R.Le cA A) (hcA : R.Le (R.ofQ 0) cA)
    (hB : R.Le (R.ofQ b) B) (hb : Q.Le 0 b) (hD : R.Le D (R.ofQ (mq G))) (hC0 : R.Le (R.ofQ 0) C)
    (h : R.Le (A * B) (C * D)) : R.Le (R.ofQ (invSucc G) * (cA * R.ofQ b)) C := by
  have h1 := rmul_le2 hA hB (R.le_trans hcA hA) (R.ofQ_le hb)
  have h2 : R.Le (C * D) (C * R.ofQ (mq (G + 1))) :=
    R.mul_le_mul_left' hC0 (R.le_trans hD (mq_cast_le (Nat.le_succ G)))
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg G)) (R.le_trans h1 (R.le_trans h h2)))
    (R.le_of_eqv ?_)
  exact RE.eqv [C] (e1 := .mul (.const (invSucc G)) (.mul (.var 0) (.const (mq (G + 1))))) (e2 := .var 0)
    fun v => by dbq

/-- **`|Γ(v)|²` for `Re v ≥ 1/4`, `|Im v| ≤ T`**, with a constant exponential in `T` only. -/
theorem dbl_gam {S T : Nat} {v : Cx} (hre : R.Le (R.ofQ (invSucc 3)) v.re) (hS : R.Le (norm v) (R.ofQ (mq S)))
    (hT : R.Le (R.abs v.im) (R.ofQ (mq T))) :
    R.Le (R.ofQ (invSucc (GamB 3 1 * GamB 3 1)) * ((R.ofQ (invSucc (GLA 49) * invSucc 7) * R.exp (-dbLE (2 * T))) *
      R.ofQ (invSucc (2 * eB (eB 1)) * invSucc (2 * eB (eB 1))))) (normSq (Gam 3 S v hre hS)) := by
  have hy0 := R.abs_nonneg v.im
  have ht0 : R.Le (R.ofQ 0) (R.abs v.im + R.abs v.im) := R.add_nonneg' hy0 hy0
  have ht : R.Le (R.abs v.im + R.abs v.im) (R.ofQ (mq (2 * T))) :=
    R.le_trans (R.add_le_add hT hT) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq T)) (.const (mq T)))
      (e2 := .const (mq (2 * T))) fun v => by dbq))
  have hd : R.Le (R.ofQ (invSucc 3)) (wLine (R.abs v.im + R.abs v.im)).re := R.le_refl _
  have hui : R.Eqv (wLine (R.abs v.im + R.abs v.im)).im (R.abs v.im) :=
    RE.eqv [R.abs v.im] (e1 := .mul (.const (invSucc 1)) (.add (.var 0) (.var 0))) (e2 := .var 0) fun v => by dbq
  have hyn : R.Le (R.abs v.im) (norm v) := dbn_le_add_left (R.abs_nonneg v.re)
  have hrn : R.Le (R.abs v.re) (norm v) := R.le_of_eqv_of_le (RE.eqv [R.abs v.re] (e1 := .var 0)
    (e2 := .add (.var 0) (.const 0)) fun v => by dbq) (R.add_le_add (R.le_refl _) (R.abs_nonneg v.im))
  have hS1 : R.Le (norm v) (R.ofQ (mq (S + 1))) := R.le_trans hS (mq_cast_le (Nat.le_succ S))
  have hSu : R.Le (norm (wLine (R.abs v.im + R.abs v.im))) (R.ofQ (mq (S + 1))) := by
    show R.Le (R.abs (R.ofQ (invSucc 3)) + R.abs (wLine (R.abs v.im + R.abs v.im)).im) _
    refine R.le_trans (R.add_le_add (R.abs_ofQ_le (by decide : Q.Le (Q.abs (invSucc 3)) (mq 1)))
      (R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_of_nonneg (R.le_of_le_of_eqv hy0 (R.eqv_symm hui))) hui))
        (R.le_trans hyn hS))) (R.le_of_eqv ?_)
    exact RE.eqv [] (e1 := .add (.const (mq 1)) (.const (mq S))) (e2 := .const (mq (S + 1))) fun v => by dbq
  have hl := dbl_gline (S' := S + 1) (T := 2 * T) _ ht0 ht hd hSu
  have hdur : R.Le (R.ofQ (invSucc 3)) (ofR (wLine (R.abs v.im + R.abs v.im)).re).re := R.le_refl _
  have hdvr : R.Le (R.ofQ (invSucc 3)) (ofR v.re).re := hre
  have hSur : R.Le (norm (ofR (wLine (R.abs v.im + R.abs v.im)).re)) (R.ofQ (mq (S + 1))) := by
    show R.Le (R.abs (R.ofQ (invSucc 3)) + R.abs (R.ofQ 0)) _
    refine R.le_trans (R.add_le_add (R.abs_ofQ_le (by decide : Q.Le (Q.abs (invSucc 3)) (mq 1)))
      (R.abs_ofQ_le (by decide : Q.Le (Q.abs 0) (mq 0)))) (R.le_trans (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const (mq 1)) (.const (mq 0))) (e2 := .const (mq 1)) fun v => by dbq)) (mq_cast_le (by omega)))
  have hS1' : R.Le (norm (ofR (wLine (R.abs v.im + R.abs v.im)).re)) (R.ofQ (mq 1)) := by
    show R.Le (R.abs (R.ofQ (invSucc 3)) + R.abs (R.ofQ 0)) _
    refine R.le_trans (R.add_le_add (R.abs_ofQ_le (by decide : Q.Le (Q.abs (invSucc 3)) (mq 1)))
      (R.abs_ofQ_le (by decide : Q.Le (Q.abs 0) (mq 0)))) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const (mq 1)) (.const (mq 0))) (e2 := .const (mq 1)) fun v => by dbq))
  have hSvr : R.Le (norm (ofR v.re)) (R.ofQ (mq (S + 1))) := by
    show R.Le (R.abs v.re + R.abs (R.ofQ 0)) _
    refine R.le_trans (R.add_le_add hrn (R.le_of_eqv (R.abs_of_nonneg (R.le_refl _)))) (R.le_trans (R.le_of_eqv
      (RE.eqv [norm v] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) fun v => by dbq)) hS1)
  have him : R.Eqv (v.im * v.im) ((wLine (R.abs v.im + R.abs v.im)).im * (wLine (R.abs v.im + R.abs v.im)).im) :=
    R.eqv_symm (R.eqv_trans (R.mul_respects hui hui) (st_abs_sq _))
  have hr := gam_hratio (j := 1) (S := S + 1) hd hre hdur hdvr hSu hS1 hSur hSvr hre him
  have hB : R.Le (R.ofQ (invSucc (2 * eB (eB 1)) * invSucc (2 * eB (eB 1))))
      (normSq (Gam (2 * 1 + 1) (S + 1) (ofR v.re) hdvr hSvr)) := by
    have g := gam_real_low (R.le_trans (R.ofQ_le (invSucc_nonneg 3)) hre) hdvr hSvr
    exact R.le_trans (R.le_of_eqv (ofQ_mul2 _ _)) (R.le_trans (rmul_le2 g g (R.le_trans (R.ofQ_le (invSucc_nonneg _)) g)
      (R.ofQ_le (invSucc_nonneg _))) (dbl_nsq_re _))
  have hD : R.Le (normSq (Gam (2 * 1 + 1) (S + 1) (ofR (wLine (R.abs v.im + R.abs v.im)).re) hdur hSur))
      (R.ofQ (mq (GamB 3 1 * GamB 3 1))) := by
    have e := Gam_resp (eqv_refl (ofR (wLine (R.abs v.im + R.abs v.im)).re)) hdur hSur hdur hS1'
    have g := Gam_le hdur hS1'
    refine R.le_trans (R.le_of_eqv (normSq_respects e)) (R.le_trans (normSq_le_norm_sq _) (R.le_trans
      (rmul_le2 g g (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)) (R.le_of_eqv ?_)))
    exact RE.eqv [] (e1 := .mul (.const (mq (GamB 3 1))) (.const (mq (GamB 3 1))))
      (e2 := .const (mq (GamB 3 1 * GamB 3 1))) fun v => by dbqN
  have hC : R.Eqv (normSq (Gam (2 * 1 + 1) (S + 1) v hre hS1)) (normSq (Gam 3 S v hre hS)) :=
    normSq_respects (Gam_resp (eqv_refl _) _ _ _ _)
  refine R.le_trans (dbl_div_aux hl (R.mul_nonneg (R.ofQ_le (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _)))
    (R.exp_nonneg _)) hB (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _)) hD (normSq_nonneg _) hr)
    (R.le_of_eqv hC)

/-! ## The exponential in rational form -/

theorem dbl_inv_of {x : R} {M : Nat} (hM : 1 ≤ M) (h : R.Le (R.exp x) (R.ofQ (mq M))) :
    R.Le (R.ofQ (invSucc (M - 1))) (R.exp (-x)) := by
  have h1 : R.Le (R.ofQ 1) (R.ofQ (mq M) * R.exp (-x)) :=
    R.le_trans (R.le_of_eqv (R.eqv_symm (R.exp_mul_exp_neg x))) (R.mul_le_mul_nonneg h (R.exp_nonneg _))
  have h2 := R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg (M - 1))) h1
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans h2 (R.le_of_eqv ?_))
  · exact RE.eqv [] (e1 := .const (invSucc (M - 1))) (e2 := .mul (.const (invSucc (M - 1))) (.const 1)) fun v => by dbq
  · obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
    rw [show M' + 1 - 1 = M' from by omega]
    exact RE.eqv [R.exp (-x)] (e1 := .mul (.const (invSucc M')) (.mul (.const (mq (M' + 1))) (.var 0))) (e2 := .var 0)
      fun v => by dbq

/-- **`e^{−(½ log(T+1) + (π/2)T)} ≥ 1/((T+1)·3^{2T})`.** -/
theorem dbl_expT (T : Nat) : R.Le (R.ofQ (invSucc ((T + 1) * 3 ^ (2 * T) - 1))) (R.exp (-dbLE T)) := by
  refine dbl_inv_of (Nat.mul_pos (Nat.succ_pos T) (Nat.pow_pos (n := 2 * T) (by decide : 0 < 3))) ?_
  have h1 : R.Le (R.exp (R.ofQ (invSucc 1) * R.lnat T)) (R.ofQ (mq (T + 1))) := by
    refine R.le_trans (R.exp_mono ?_) (R.le_of_eqv (R.exp_lnat T))
    exact R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le (invSucc_le_one 1)) (R.lnat_nonneg T)) (R.le_of_eqv (RE.eqv
      [R.lnat T] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by dbq))
  have h2 : R.Le (R.exp (R.piHalf * R.ofQ (mq T))) (R.ofQ (mq (3 ^ (2 * T)))) := by
    refine R.le_trans (R.exp_mono (R.le_trans (R.mul_le_mul_nonneg R.piHalf_le_two (R.ofQ_le (ofInt_nonneg T)))
      (R.le_of_eqv (R.eqv_trans (R.eqv_symm (ofQ_mul2 _ _)) (R.ofQ_eqv (show Q.Eqv (2 * mq T) (mq (2 * T) * mq 1) by
        unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, show (2 : Q).num = 2 from rfl,
          show (2 : Q).den = 1 from rfl]; push_cast; iring)))))) ?_
    refine R.le_trans (exp_pw_le (2 * T) e_le3) (R.le_of_eqv (R.ofQ_eqv ?_))
    rw [dbd_qpw]; exact jg_pq_nat 3 (2 * T)
  refine R.le_trans (R.le_of_eqv (R.exp_add _ _)) (R.le_trans (rmul_le2 h1 h2 (R.ofQ_le (ofInt_nonneg _))
    (R.exp_nonneg _)) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .mul (.const (mq (T + 1))) (.const (mq (3 ^ (2 * T)))))
    (e2 := .const (mq ((T + 1) * 3 ^ (2 * T)))) fun v => by dbq

/-! ## `ξ` right of `Re s = 1`, and `H_0` off the strip -/

/-- `1/A` as `invSucc (A − 1)`. -/
theorem dbl_R_mul {A B : Nat} (hA : 1 ≤ A) (hB : 1 ≤ B) :
    Q.Eqv (invSucc (A - 1) * invSucc (B - 1)) (invSucc (A * B - 1)) := by
  obtain ⟨a, rfl⟩ : ∃ a, A = a + 1 := ⟨A - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, B = b + 1 := ⟨B - 1, by omega⟩
  have e : (a + 1) * (b + 1) - 1 + 1 = (a + 1) * (b + 1) := Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos a)
    (Nat.succ_pos b))
  unfold Q.Eqv invSucc; simp only [mul_num, mul_den, e, show a + 1 - 1 + 1 = a + 1 from by omega,
    show b + 1 - 1 + 1 = b + 1 from by omega]; push_cast; iring

theorem dbl_ofQ_mul {a b : Q} {X Y : R} (ha : Q.Le 0 a) (hb : Q.Le 0 b) (hX : R.Le (R.ofQ a) X)
    (hY : R.Le (R.ofQ b) Y) : R.Le (R.ofQ (a * b)) (X * Y) :=
  R.le_trans (R.le_of_eqv (ofQ_mul2 _ _)) (rmul_le2 hX hY (R.le_trans (R.ofQ_le ha) hX) (R.ofQ_le hb))

theorem dbl_re_le (u : Cx) : R.Le u.re (norm u) :=
  R.le_trans (R.le_abs_self' _) (R.le_of_eqv_of_le (RE.eqv [R.abs u.re] (e1 := .var 0)
    (e2 := .add (.var 0) (.const 0)) fun v => by dbq) (R.add_le_add (R.le_refl _) (R.abs_nonneg u.im)))

theorem dbl_nsq_half {e : Nat} {z : Cx} (h : R.Le (R.ofQ (invSucc e)) (norm z)) :
    R.Le (R.ofQ (invSucc (2 * ((e + 1) * (e + 1)) - 1))) (normSq z) := by
  refine R.le_trans ?_ (normSq_ge_half z)
  refine R.le_trans (R.le_of_eqv ?_) (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) (rmul_le2 h h
    (norm_nonneg _) (R.ofQ_le (invSucc_nonneg _))))
  refine R.eqv_trans (R.ofQ_eqv (Q.eqv_symm (Q.eqv_trans (Q.mul_respects (Q.eqv_refl _) (dbl_R_mul (A := e + 1)
    (B := e + 1) (by omega) (by omega))) (dbl_R_mul (A := 2) (by omega) (Nat.mul_pos (Nat.succ_pos e)
      (Nat.succ_pos e)))))) ?_
  refine R.eqv_trans (ofQ_mul2 _ _) (R.mul_respects (R.eqv_refl _) (ofQ_mul2 _ _))

/-- The real part of `w = 1/4 + iz/4`. -/
theorem dbl_wre (z : Cx) : R.Eqv (jq + dbQ4 * (cI * z)).re (R.ofQ (invSucc 3) + -(R.ofQ (invSucc 3) * z.im)) :=
  RE.eqv [z.re, z.im] (e1 := .add (.const (invSucc 3)) (.add (.mul (.const (invSucc 3)) (.add (.mul (.const 0) (.var 0))
    (.neg (.mul (.const 1) (.var 1))))) (.neg (.mul (.const 0) (.add (.mul (.const 0) (.var 1)) (.mul (.const 1) (.var 0)))))))
    (e2 := .add (.const (invSucc 3)) (.neg (.mul (.const (invSucc 3)) (.var 1)))) fun v => by dbq

theorem dbl_wim (z : Cx) : R.Eqv (jq + dbQ4 * (cI * z)).im (R.ofQ (invSucc 3) * z.re) :=
  RE.eqv [z.re, z.im] (e1 := .add (.const 0) (.add (.mul (.const (invSucc 3)) (.add (.mul (.const 0) (.var 1))
    (.mul (.const 1) (.var 0)))) (.mul (.const 0) (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.var 1)))))))
    (e2 := .mul (.const (invSucc 3)) (.var 0)) fun v => by dbq

theorem dbl_p1 (n : Nat) : 0 < n + 1 := Nat.succ_pos n

theorem dbl_Q3 {G4 GL E2 X : Nat} (hX : 1 ≤ X) :
    Q.Eqv (invSucc G4 * ((invSucc GL * invSucc 7 * invSucc (X - 1)) * (invSucc E2 * invSucc E2)))
      (invSucc ((G4 + 1) * ((GL + 1) * 8 * X) * ((E2 + 1) * (E2 + 1)) - 1)) := by
  obtain ⟨x, rfl⟩ : ∃ x, X = x + 1 := ⟨X - 1, by omega⟩
  have hp : 1 ≤ (G4 + 1) * ((GL + 1) * 8 * (x + 1)) * ((E2 + 1) * (E2 + 1)) :=
    Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (by decide))
      (Nat.succ_pos _))) (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
  have e := Nat.sub_add_cancel hp
  unfold Q.Eqv invSucc; simp only [mul_num, mul_den, e, show x + 1 - 1 = x from by omega]; push_cast; iring

theorem dbl_Q5 {AP AE AG AZ : Nat} (h1 : 1 ≤ AP) (h2 : 1 ≤ AE) (h3 : 1 ≤ AG) (h4 : 1 ≤ AZ) :
    Q.Eqv (invSucc 63 * (invSucc (AP - 1) * ((invSucc (AE - 1) * invSucc (AG - 1)) * invSucc (AZ - 1))))
      (invSucc (64 * AP * ((AE * AG) * AZ) - 1)) := by
  obtain ⟨a, rfl⟩ : ∃ a, AP = a + 1 := ⟨AP - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, AE = b + 1 := ⟨AE - 1, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, AG = c + 1 := ⟨AG - 1, by omega⟩
  obtain ⟨e, rfl⟩ : ∃ e, AZ = e + 1 := ⟨AZ - 1, by omega⟩
  have hp : 1 ≤ 64 * (a + 1) * ((b + 1) * (c + 1) * (e + 1)) :=
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _)
      (Nat.succ_pos _)) (Nat.succ_pos _))
  have ee := Nat.sub_add_cancel hp
  unfold Q.Eqv invSucc; simp only [mul_num, mul_den, ee, show a + 1 - 1 = a from by omega,
    show b + 1 - 1 = b from by omega, show c + 1 - 1 = c from by omega, show e + 1 - 1 = e from by omega]
  push_cast; iring

/-- The constant of the lower bound. -/
abbrev dbLA (d U : Nat) : Nat :=
  64 * ((4 * d + 4) * (4 * d + 4)) * ((2 * ((4 ^ (U + 1) - 1 + 1) * (4 ^ (U + 1) - 1 + 1))) *
    ((GamB 3 1 * GamB 3 1 + 1) * ((GLA 49 + 1) * 8 * ((2 * U + 1) * 3 ^ (2 * (2 * U)))) *
      ((2 * eB (eB 1) + 1) * (2 * eB (eB 1) + 1))) * (2 * ((zK (2 * d + 1) + 1) * (zK (2 * d + 1) + 1))))

/-- **`|H_0(z)|² ≥ 1/dbLA(d,U)`** for `‖z‖ ≤ U` and `Im z ≤ −(1 + 1/(d+1))`. -/
theorem dbl_xi {d U : Nat} {z : Cx} (hz : R.Le (norm z) (R.ofQ (mq U)))
    (hy : R.Le (R.ofQ (1 + invSucc d)) (-z.im)) :
    R.Le (R.ofQ (invSucc (dbLA d U - 1))) (normSq (Hdb (R.ofQ 0) z)) := by
  -- the point `w`
  have hwre : R.Le (R.ofQ (invSucc 1 + invSucc (4 * d + 3))) (jq + dbQ4 * (cI * z)).re := by
    have h1 : R.Le (R.ofQ (invSucc 3) * R.ofQ (1 + invSucc d)) (-(R.ofQ (invSucc 3) * z.im)) :=
      R.le_of_le_of_eqv (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 3)) hy) (RE.eqv [z.im]
        (e1 := .mul (.const (invSucc 3)) (.neg (.var 0))) (e2 := .neg (.mul (.const (invSucc 3)) (.var 0)))
        fun v => by dbq)
    refine R.le_trans ?_ (R.le_of_le_of_eqv (R.add_le_add (R.le_refl _) h1) (R.eqv_symm (dbl_wre z)))
    exact R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 1 + invSucc (4 * d + 3)))
      (e2 := .add (.const (invSucc 3)) (.mul (.const (invSucc 3)) (.const (1 + invSucc d)))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv invSucc; simp only [add_num, add_den, mul_num, mul_den,
          show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring)
  have hq0 : Q.Le 0 (invSucc (4 * d + 3)) := invSucc_nonneg _
  have hhalf : R.Le (R.ofQ (invSucc 1)) (jq + dbQ4 * (cI * z)).re :=
    R.le_trans (R.ofQ_le (Q.le_add_of_nonneg_right hq0)) hwre
  have hre4 : R.Le (R.ofQ (invSucc 3)) (jq + dbQ4 * (cI * z)).re :=
    R.le_trans (R.ofQ_le (by decide : Q.Le (invSucc 3) (invSucc 1))) hhalf
  have hWn : R.Le (norm (jq + dbQ4 * (cI * z))) (R.ofQ (mq (U + 1))) := by
    have h1 : R.Le (norm jq) (R.ofQ (mq 1)) := by
      show R.Le (R.abs (R.ofQ (invSucc 3)) + R.abs (R.ofQ 0)) _
      refine R.le_trans (R.add_le_add (R.abs_ofQ_le (by decide : Q.Le (Q.abs (invSucc 3)) (mq 1)))
        (R.abs_ofQ_le (by decide : Q.Le (Q.abs 0) (mq 0)))) (R.le_of_eqv (RE.eqv []
          (e1 := .add (.const (mq 1)) (.const (mq 0))) (e2 := .const (mq 1)) fun v => by dbq))
    refine R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add h1 (dbd_q4_bd (dbz_norm_cI z hz)))
      (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq 1)) (.const (mq U))) (e2 := .const (mq (U + 1)))
        fun v => by dbq)))
  have hk : R.Le (R.ofQ (invSucc (4 * d + 3))) (norm (jq + dbQ4 * (cI * z) + -hf)) := by
    refine R.le_trans ?_ (dbl_re_le _)
    have e : R.Eqv (jq + dbQ4 * (cI * z) + -hf).re ((jq + dbQ4 * (cI * z)).re + -R.ofQ (invSucc 1)) := R.eqv_refl _
    refine R.le_trans ?_ (R.le_of_le_of_eqv (R.add_le_add hwre (R.le_refl _)) (R.eqv_symm e))
    exact R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc (4 * d + 3)))
      (e2 := .add (.const (invSucc 1 + invSucc (4 * d + 3))) (.neg (.const (invSucc 1)))) fun v => by dbq)
  have hw : FD 3 (U + 1) (4 * d + 3) (jq + dbQ4 * (cI * z)) := ⟨hre4, hWn, hk⟩
  have st := Xi_strip hw
  have hT : R.Le (R.abs (jq + dbQ4 * (cI * z)).im) (R.ofQ (mq U)) := by
    have hzr : R.Le (R.abs z.re) (norm z) := R.le_of_eqv_of_le (RE.eqv [R.abs z.re] (e1 := .var 0)
      (e2 := .add (.var 0) (.const 0)) fun v => by dbq) (R.add_le_add (R.le_refl _) (R.abs_nonneg z.im))
    refine R.le_of_eqv_of_le (R.eqv_trans (R.abs_respects (dbl_wim z)) (R.abs_mul_eqv _ _)) (R.le_trans
      (rmul_le2 (R.abs_ofQ_le (by decide : Q.Le (Q.abs (invSucc 3)) 1)) hzr (R.ofQ_le (by decide)) (R.abs_nonneg _))
      (R.le_trans (R.le_of_eqv (RE.eqv [norm z] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by dbq)) hz))
  have hHX := dbn_H0 z
  generalize jq + dbQ4 * (cI * z) = W at hwre hhalf hre4 hWn hk hw st hT hHX
  -- (P) the polynomial factor
  have hP : R.Le (R.ofQ (invSucc ((4 * d + 4) * (4 * d + 4) - 1))) (normSq (ofR (R.ofQ 2) * (W * (W + -hf)))) := by
    have a1 : R.Le (R.ofQ (invSucc 1 * invSucc 1)) (normSq W) :=
      R.le_trans (dbl_ofQ_mul (invSucc_nonneg 1) (invSucc_nonneg 1) hhalf hhalf) (dbl_nsq_re W)
    have hk' : R.Le (R.ofQ (invSucc (4 * d + 3))) (W + -hf).re :=
      R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc (4 * d + 3)))
        (e2 := .add (.const (invSucc 1 + invSucc (4 * d + 3))) (.neg (.const (invSucc 1)))) fun v => by dbq))
        (R.add_le_add hwre (R.le_refl _))
    have a2 : R.Le (R.ofQ (invSucc (4 * d + 3) * invSucc (4 * d + 3))) (normSq (W + -hf)) :=
      R.le_trans (dbl_ofQ_mul hq0 hq0 hk' hk') (dbl_nsq_re _)
    have a3 : R.Le (R.ofQ 4) (normSq (ofR (R.ofQ 2))) := R.le_of_eqv (RE.eqv []
      (e1 := .const 4) (e2 := .add (.mul (.const 2) (.const 2)) (.mul (.const 0) (.const 0))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; decide)
    have a4 := dbl_ofQ_mul (by decide) (Q.mul_nonneg (Q.mul_nonneg (invSucc_nonneg 1) (invSucc_nonneg 1))
      (Q.mul_nonneg hq0 hq0)) a3 (dbl_ofQ_mul (Q.mul_nonneg (invSucc_nonneg 1) (invSucc_nonneg 1))
        (Q.mul_nonneg hq0 hq0) a1 a2)
    refine R.le_trans (R.le_of_eqv (R.ofQ_eqv ?_)) (R.le_of_le_of_eqv a4 (R.eqv_symm (R.eqv_trans (normSq_mul _ _)
      (R.mul_respects (R.eqv_refl _) (normSq_mul _ _)))))
    have e := dbl_R_mul (A := 4 * d + 4) (B := 4 * d + 4) (by omega) (by omega)
    rw [show 4 * d + 4 - 1 = 4 * d + 3 from by omega] at e
    refine Q.eqv_trans (Q.eqv_symm e) ?_
    generalize invSucc (4 * d + 3) = q
    unfold Q.Eqv invSucc; simp only [mul_num, mul_den, show (4 : Q).num = 4 from rfl,
      show (4 : Q).den = 1 from rfl]; push_cast; iring
  -- (E) `π^{−w}`
  have hE := dbl_nsq_half (expE_lowN (N := U + 1) (R.le_trans (R.ofQ_le (invSucc_nonneg 3)) hre4)
    (R.le_trans (dbl_re_le W) hWn))
  -- (Γ)
  have hG0 := dbl_gam (S := U + 1) (T := U) hre4 hWn hT
  have hX := dbl_expT (2 * U)
  have hG : R.Le (R.ofQ (invSucc ((GamB 3 1 * GamB 3 1 + 1) * ((GLA 49 + 1) * 8 * ((2 * U + 1) * 3 ^ (2 * (2 * U)))) *
      ((2 * eB (eB 1) + 1) * (2 * eB (eB 1) + 1)) - 1))) (normSq (Gam 3 (U + 1) W (FD_gd hw).1 (FD_gd hw).2)) := by
    have hX1 : 1 ≤ (2 * U + 1) * 3 ^ (2 * (2 * U)) := Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by decide))
    refine R.le_trans (R.le_of_eqv (R.ofQ_eqv (Q.eqv_symm (dbl_Q3 hX1)))) (R.le_trans ?_ hG0)
    have q1 := Q.mul_nonneg (invSucc_nonneg (GLA 49)) (invSucc_nonneg 7)
    exact dbl_ofQ_mul (invSucc_nonneg _) (Q.mul_nonneg (Q.mul_nonneg q1 (invSucc_nonneg _))
      (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _))) (R.le_refl _) (dbl_ofQ_mul (Q.mul_nonneg q1
        (invSucc_nonneg _)) (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _)) (dbl_ofQ_mul q1 (invSucc_nonneg _)
          (R.le_refl _) hX) (R.le_refl _))
  -- (Z) `ζ(2w)` by the Möbius series
  have zh : ZHalf (2 * d + 1) (W + W) := by
    refine R.le_trans ?_ (R.add_le_add hwre hwre)
    exact R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.const (invSucc (2 * d + 1))))
      (e2 := .add (.const (invSucc 1 + invSucc (4 * d + 3))) (.const (invSucc 1 + invSucc (4 * d + 3)))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv invSucc; simp only [add_num, add_den, show (1 : Q).num = 1 from rfl,
          show (1 : Q).den = 1 from rfl]; push_cast; iring)
  have hZ : R.Le (R.ofQ (invSucc (2 * ((zK (2 * d + 1) + 1) * (zK (2 * d + 1) + 1)) - 1)))
      (normSq (zetaC 3 ((U + 1) + (U + 1)) (W + W) (FD_cdom hw).1.1 (FD_cdom hw).1.2 ⟨4 * d + 3, (FD_cdom hw).2⟩)) :=
    dbl_nsq_half (R.le_of_le_of_eqv (zeta_lower zh) (norm_respects (zeta_eqv_zetaC zh _ _ _)))
  -- assemble
  have hXi := dbl_ofQ_mul (invSucc_nonneg _) (Q.mul_nonneg (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _))
    (invSucc_nonneg _)) hP (dbl_ofQ_mul (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _)) (invSucc_nonneg _)
      (dbl_ofQ_mul (invSucc_nonneg _) (invSucc_nonneg _) hE hG) hZ)
  have eXi : R.Eqv (normSq (Xi W)) (normSq (ofR (R.ofQ 2) * (W * (W + -hf))) *
      ((normSq (exp (-(W * ofR R.lpi))) * normSq (Gam 3 (U + 1) W (FD_gd hw).1 (FD_gd hw).2)) *
        normSq (zetaC 3 ((U + 1) + (U + 1)) (W + W) (FD_cdom hw).1.1 (FD_cdom hw).1.2 ⟨4 * d + 3, (FD_cdom hw).2⟩))) :=
    R.eqv_trans (normSq_respects st) (R.eqv_trans (normSq_mul _ _) (R.mul_respects (R.eqv_refl _)
      (R.eqv_trans (normSq_mul _ _) (R.mul_respects (normSq_mul _ _) (R.eqv_refl _)))))
  have h8 : R.Le (R.ofQ (invSucc 63)) (normSq (ofR (R.ofQ (invSucc 7)))) := R.le_of_eqv (RE.eqv []
    (e1 := .const (invSucc 63)) (e2 := .add (.mul (.const (invSucc 7)) (.const (invSucc 7))) (.mul (.const 0) (.const 0)))
      fun v => by simp only [RE.ev]; unfold Q.Eqv; decide)
  have hfin := dbl_ofQ_mul (invSucc_nonneg 63) (Q.mul_nonneg (invSucc_nonneg _) (Q.mul_nonneg (Q.mul_nonneg
    (invSucc_nonneg _) (invSucc_nonneg _)) (invSucc_nonneg _))) h8 (R.le_of_le_of_eqv hXi (R.eqv_symm eXi))
  refine R.le_trans (R.le_of_eqv (R.ofQ_eqv (Q.eqv_symm (dbl_Q5 ?_ ?_ ?_ ?_)))) (R.le_of_le_of_eqv hfin
    (R.eqv_symm (R.eqv_trans (normSq_respects hHX) (normSq_mul _ _))))
  · exact Nat.mul_pos (dbl_p1 _) (dbl_p1 _)
  · exact Nat.mul_pos (by decide : 0 < 2) (Nat.mul_pos (dbl_p1 _) (dbl_p1 _))
  · exact Nat.mul_pos (Nat.mul_pos (dbl_p1 _) (Nat.mul_pos (Nat.mul_pos (dbl_p1 _) (by decide : 0 < 8))
      (Nat.mul_pos (dbl_p1 _) (Nat.pow_pos (by decide : 0 < 3))))) (Nat.mul_pos (dbl_p1 _) (dbl_p1 _))
  · exact Nat.mul_pos (by decide : 0 < 2) (Nat.mul_pos (dbl_p1 _) (dbl_p1 _))

/-- `H_0` is even. -/
theorem dbl_even (z : Cx) : Eqv (Hdb (R.ofQ 0) (-z)) (Hdb (R.ofQ 0) z) := by
  refine eqv_trans (dbn_H0 (-z)) (eqv_trans (mul_respects (eqv_refl _) ?_) (eqv_symm (dbn_H0 z)))
  refine eqv_trans (Xi_respects ?_) (Xi_symm (jq + dbQ4 * (cI * z)))
  exact CE.eqv [z] (e1 := .add (.const (invSucc 3)) (.mul (.const (invSucc 3)) (.mul .ci (.neg (.var 0)))))
    (e2 := .add (.const (invSucc 1)) (.neg (.add (.const (invSucc 3)) (.mul (.const (invSucc 3)) (.mul .ci (.var 0))))))
    (fun v => by dbc) (fun v => by dbc)

/-- **`|H_0(z)|² ≥ 1/dbLA(d,U)`** for `‖z‖ ≤ U` and `|Im z| ≥ 1 + 1/(d+1)` (either sign). -/
theorem dbn_low0 {d U : Nat} {z : Cx} (hz : R.Le (norm z) (R.ofQ (mq U)))
    (hy : R.Le (R.ofQ (1 + invSucc d)) z.im ∨ R.Le (R.ofQ (1 + invSucc d)) (-z.im)) :
    R.Le (R.ofQ (invSucc (dbLA d U - 1))) (normSq (Hdb (R.ofQ 0) z)) := by
  rcases hy with h | h
  · have hz' : R.Le (norm (-z)) (R.ofQ (mq U)) := R.le_of_eqv_of_le (norm_neg z) hz
    have h' : R.Le (R.ofQ (1 + invSucc d)) (-(-z).im) := R.le_of_le_of_eqv h (R.eqv_symm (R.neg_neg_eqv _))
    exact R.le_of_le_of_eqv (dbl_xi hz' h') (normSq_respects (dbl_even z))
  · exact dbl_xi hz h

/-- The constant `K_d` of the clean form. -/
abbrev dbLK (d : Nat) : Nat :=
  64 * ((4 * d + 4) * (4 * d + 4)) * ((2 * 16) * ((GamB 3 1 * GamB 3 1 + 1) * ((GLA 49 + 1) * 8) *
    ((2 * eB (eB 1) + 1) * (2 * eB (eB 1) + 1))) * (2 * ((zK (2 * d + 1) + 1) * (zK (2 * d + 1) + 1))))

theorem dbl_3pow : ∀ U : Nat, 2 * U + 1 ≤ 3 ^ U
  | 0 => Nat.le_refl _
  | U + 1 => by have ih := dbl_3pow U; rw [Nat.pow_succ]; omega

theorem dbl_LA_le (d U : Nat) : dbLA d U ≤ dbLK d * 3888 ^ U := by
  unfold dbLA dbLK
  rw [Nat.sub_add_cancel (Nat.pow_pos (n := U + 1) (by decide : 0 < 4))]
  generalize GLA 49 = L0
  generalize eB (eB 1) = E0
  generalize GamB 3 1 = G0
  generalize zK (2 * d + 1) = Z0'
  generalize G0 * G0 + 1 = G
  generalize L0 + 1 = L
  generalize 2 * E0 + 1 = E
  generalize 2 * ((Z0' + 1) * (Z0' + 1)) = Z
  generalize (4 * d + 4) * (4 * d + 4) = P
  have h4 : 4 ^ (U + 1) * 4 ^ (U + 1) = 16 * 16 ^ U := by
    rw [Nat.pow_succ, show (16 : Nat) = 4 * 4 from rfl, Nat.mul_pow]; iring
  have h3 : (2 * U + 1) * 3 ^ (2 * (2 * U)) ≤ 243 ^ U := by
    have e : 3 ^ (2 * (2 * U)) = 81 ^ U := by
      rw [← Nat.mul_assoc, Nat.pow_mul, show (3 : Nat) ^ (2 * 2) = 81 from rfl]
    rw [e, show (243 : Nat) = 3 * 81 from rfl, Nat.mul_pow]
    exact Nat.mul_le_mul_right _ (dbl_3pow U)
  have e2 : (3888 : Nat) ^ U = 16 ^ U * 243 ^ U := by rw [← Nat.mul_pow]
  rw [h4, e2]
  have m := Nat.mul_le_mul_left (64 * P * (2 * 16) * (G * (L * 8) * (E * E)) * Z * 16 ^ U) h3
  calc 64 * P * (2 * (16 * 16 ^ U) * (G * (L * 8 * ((2 * U + 1) * 3 ^ (2 * (2 * U)))) * (E * E)) * Z)
      = 64 * P * (2 * 16) * (G * (L * 8) * (E * E)) * Z * 16 ^ U * ((2 * U + 1) * 3 ^ (2 * (2 * U))) := by as_aux_lemma => iring
    _ ≤ 64 * P * (2 * 16) * (G * (L * 8) * (E * E)) * Z * 16 ^ U * 243 ^ U := m
    _ = 64 * P * (2 * 16 * (G * (L * 8) * (E * E)) * Z) * (16 ^ U * 243 ^ U) := by as_aux_lemma => iring

/-- **The lower bound in clean form**: for `‖z‖ ≤ U` and `|Im z| ≥ 1 + 1/(d+1)`,
`|H_0(z)|² ≥ 1/(K_d·3888^U)`. -/
theorem dbn_low {d U : Nat} {z : Cx} (hz : R.Le (norm z) (R.ofQ (mq U)))
    (hy : R.Le (R.ofQ (1 + invSucc d)) z.im ∨ R.Le (R.ofQ (1 + invSucc d)) (-z.im)) :
    R.Le (R.ofQ (invSucc (dbLK d * 3888 ^ U))) (normSq (Hdb (R.ofQ 0) z)) :=
  R.le_trans (R.ofQ_le (invSucc_anti (Nat.le_trans (Nat.sub_le _ _) (dbl_LA_le d U)))) (dbn_low0 hz hy)

end Cx

end TDLean.Constructive
