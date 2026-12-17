/-
  TDLean.Constructive.CxEFLeftEdge -- **W352: EF11k, `G′/G` on the left edge `Re s = 1/(X+1)`**.

  All apartness witnesses built in place: `ζ(s)` from `G = (s−1)ζ`, `Γ(s/2)` from `Γ(p+1) = pΓ(p)` (`Cx.apart_div`),
  `Γ((1−s)/2)` by `Cx.gam_low_all`, `π^{−w}` by `Cx.exp_neg_low`, `ζ(1−s)` by `Cx.zeta_low_reg`; then `Cx.psi_all` twice,
  `Cx.zlogd_near1` and `Cx.left_logd_glue`:
  * **`Cx.left_edge_logd`**: on the clamp box, at `Re s = 1/(X+1)`, `4 ≤ |Im s| ≤ T`, `X ≥ 2a + 3`, `X ≥ 4X_T + 3`:
    `2‖G′/G(s)‖ ≤ 2·2 + 2‖log π‖ + Ψ(S₀+1) + Ψ(S₀+2) + 2Z(a, T)`, `Ψ` the digamma bound of `Cx.psi_all2`
    (`O(log S₀)`, independent of `X`), `Z` the bound of `Cx.zlogd_near1` (polylogarithmic).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZetaLogdNear1
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem apart_div_q (k B : Nat) : Q.Le (mq (k + 1) * invSucc ((k + 1) * B) * mq B) 1 := by
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; push_cast; generalize (k : Int) * B = t; iring_nf; omega

/-- **Apart after dividing by a bounded factor**: `y x` apart and `‖y‖ ≤ B` give `x` apart. -/
def apart_div {x y : Cx} {B : Nat} (hy : R.Le (norm y) (R.ofQ (mq B))) (a : Apart0 (y * x)) : Apart0 x :=
  ⟨(a.k + 1) * B, by
    have h1 : R.Le (R.ofQ (invSucc a.k)) (R.ofQ (mq B) * norm x) :=
      R.le_trans a.bound (R.le_trans (norm_mul_le _ _) (R.mul_le_mul_nonneg hy (norm_nonneg _)))
    have h2 := R.mul_le_mul_ofQ (Q.mul_nonneg (ofInt_nonneg (a.k + 1)) (invSucc_nonneg ((a.k + 1) * B))) h1
    refine R.le_trans (R.le_of_eqv ?_) (R.le_trans h2 (R.le_trans (R.le_of_eqv ?_) (R.le_trans
      (R.mul_le_mul_nonneg (R.ofQ_le (apart_div_q a.k B)) (norm_nonneg x)) (R.le_of_eqv ?_))))
    · exact RE.eqv [] (e1 := .const (invSucc ((a.k + 1) * B)))
        (e2 := .mul (.const (mq (a.k + 1) * invSucc ((a.k + 1) * B))) (.const (invSucc a.k))) fun v => by qrpr
    · exact RE.eqv [norm x] (e1 := .mul (.const (mq (a.k + 1) * invSucc ((a.k + 1) * B))) (.mul (.const (mq B)) (.var 0)))
        (e2 := .mul (.const (mq (a.k + 1) * invSucc ((a.k + 1) * B) * mq B)) (.var 0)) fun v => by qrpr
    · exact RE.eqv [norm x] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qrpr⟩
theorem hp2_alg (s : Cx) : Eqv (hf * s + hf * s) (s) :=
  ⟨RE.eqv [(s).re, (s).im]
      (e1 := (.add (.add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (.add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.const 0) (.var 1))))))
      (e2 := (.var 0))
      fun v => by qrpr,
   RE.eqv [(s).re, (s).im]
      (e1 := (.add (.add (.mul (.const (invSucc 1)) (.var 1)) (.mul (.const 0) (.var 0))) (.add (.mul (.const (invSucc 1)) (.var 1)) (.mul (.const 0) (.var 0)))))
      (e2 := (.var 1))
      fun v => by qrpr⟩

theorem hz1_alg (s : Cx) : Eqv (hf + -(hf * s) + (hf + -(hf * s))) (ofR (R.ofQ 1) + -s) :=
  ⟨RE.eqv [(s).re, (s).im]
      (e1 := (.add (.add (.const (invSucc 1)) (.neg (.add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.const 0) (.var 1)))))) (.add (.const (invSucc 1)) (.neg (.add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.const 0) (.var 1))))))))
      (e2 := (.add (.const 1) (.neg (.var 0))))
      fun v => by qrpr,
   RE.eqv [(s).re, (s).im]
      (e1 := (.add (.add (.const 0) (.neg (.add (.mul (.const (invSucc 1)) (.var 1)) (.mul (.const 0) (.var 0))))) (.add (.const 0) (.neg (.add (.mul (.const (invSucc 1)) (.var 1)) (.mul (.const 0) (.var 0)))))))
      (e2 := (.add (.const 0) (.neg (.var 1))))
      fun v => by qrpr⟩

theorem hpm_alg (s : Cx) : Eqv (hf * s + -hf) (hf * (s + -ofR (R.ofQ 1))) :=
  ⟨RE.eqv [(s).re, (s).im]
      (e1 := (.add (.add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (.neg (.const (invSucc 1)))))
      (e2 := (.add (.mul (.const (invSucc 1)) (.add (.var 0) (.neg (.const 1)))) (.neg (.mul (.const 0) (.add (.var 1) (.neg (.const 0)))))))
      fun v => by qrpr,
   RE.eqv [(s).re, (s).im]
      (e1 := (.add (.add (.mul (.const (invSucc 1)) (.var 1)) (.mul (.const 0) (.var 0))) (.neg (.const 0))))
      (e2 := (.add (.mul (.const (invSucc 1)) (.add (.var 1) (.neg (.const 0)))) (.mul (.const 0) (.add (.var 0) (.neg (.const 1))))))
      fun v => by qrpr⟩

theorem hqm_alg (s : Cx) : Eqv (hf + -(hf * s) + -hf) (-(hf * s)) :=
  ⟨RE.eqv [(s).re, (s).im]
      (e1 := (.add (.add (.const (invSucc 1)) (.neg (.add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.const 0) (.var 1)))))) (.neg (.const (invSucc 1)))))
      (e2 := (.neg (.add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.const 0) (.var 1))))))
      fun v => by qrpr,
   RE.eqv [(s).re, (s).im]
      (e1 := (.add (.add (.const 0) (.neg (.add (.mul (.const (invSucc 1)) (.var 1)) (.mul (.const 0) (.var 0))))) (.neg (.const 0))))
      (e2 := (.neg (.add (.mul (.const (invSucc 1)) (.var 1)) (.mul (.const 0) (.var 0)))))
      fun v => by qrpr⟩

theorem hsh1_alg (p d : Cx) : Eqv (hf + -(p + d)) (hf + -p + -d) :=
  ⟨RE.eqv [(p).re, (p).im, (d).re, (d).im]
      (e1 := (.add (.const (invSucc 1)) (.neg (.add (.var 0) (.var 2)))))
      (e2 := (.add (.add (.const (invSucc 1)) (.neg (.var 0))) (.neg (.var 2))))
      fun v => by qrpr,
   RE.eqv [(p).re, (p).im, (d).re, (d).im]
      (e1 := (.add (.const 0) (.neg (.add (.var 1) (.var 3)))))
      (e2 := (.add (.add (.const 0) (.neg (.var 1))) (.neg (.var 3))))
      fun v => by qrpr⟩


theorem hf_re (s : Cx) : R.Eqv (hf * s).re (R.ofQ (invSucc 1) * s.re) :=
  RE.eqv [s.re, s.im] (e1 := .add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.const 0) (.var 1))))
    (e2 := .mul (.const (invSucc 1)) (.var 0)) fun v => by qrpr

theorem hf_im (s : Cx) : R.Eqv (hf * s).im (R.ofQ (invSucc 1) * s.im) :=
  RE.eqv [s.re, s.im] (e1 := .add (.mul (.const (invSucc 1)) (.var 1)) (.mul (.const 0) (.var 0)))
    (e2 := .mul (.const (invSucc 1)) (.var 1)) fun v => by qrpr

theorem norm_hf_mul (s : Cx) : R.Le (norm (hf * s)) (norm s) :=
  R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_nonneg norm_hf_le (norm_nonneg _)) (R.le_of_eqv
    (RE.eqv [norm s] (e1 := .mul (.const (mq 1)) (.var 0)) (e2 := .var 0) fun v => by qrpr)))

/-- `|Im(s/2)| ≥ 2` from `|Im s| ≥ 4`. -/
theorem hf_im_ge {s : Cx} (him : R.Le (R.ofQ (mq 4)) (R.abs s.im)) : R.Le (R.ofQ (mq 2)) (R.abs (hf * s).im) := by
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm (R.eqv_trans (R.abs_respects (hf_im s)) (R.abs_mul_eqv _ _))))
  refine R.le_trans ?_ (R.mul_le_mul_left' (R.abs_nonneg _) him)
  exact R.le_of_eqv (RE.eqv [] (e1 := .const (mq 2)) (e2 := .mul (.abs (.const (invSucc 1))) (.const (mq 4)))
    fun v => by simp only [RE.ev]; unfold Q.Eqv Q.abs mq ofInt invSucc; decide)

/-- `‖w − c‖ ≥ |Im w|` when `Im c = 0`. -/
theorem norm_sub_real_ge (w : Cx) (c : R) : R.Le (R.abs w.im) (norm (w + -ofR c)) :=
  R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [w.im] (e1 := .var 0) (e2 := .add (.var 0) (.neg (.const 0)))
    fun v => by qrpr))) (abs_im_le _)

theorem one_le_of_two {x : R} (h : R.Le (R.ofQ (mq 2)) x) : R.Le (R.ofQ (invSucc 0)) x :=
  R.le_trans (R.ofQ_le (by unfold Q.Le mq ofInt invSucc; decide)) h
theorem hq2_alg (q : Cx) : Eqv (hf + -q + -hf) (-q) :=
  ⟨RE.eqv [(q).re, (q).im]
      (e1 := (.add (.add (.const (invSucc 1)) (.neg (.var 0))) (.neg (.const (invSucc 1)))))
      (e2 := (.neg (.var 0)))
      fun v => by qrpr,
   RE.eqv [(q).re, (q).im]
      (e1 := (.add (.add (.const 0) (.neg (.var 1))) (.neg (.const 0))))
      (e2 := (.neg (.var 1)))
      fun v => by qrpr⟩


theorem half_x_eqv (X : Nat) : Q.Eqv (invSucc 1 * invSucc X) (invSucc (2 * X + 1)) := by
  unfold Q.Eqv invSucc; simp only [mul_num, mul_den]; push_cast; iring

section
variable {X S0 : Nat} (hX : 3 ≤ X) {s : Cx} (hre : R.Eqv s.re (R.ofQ (invSucc X)))
  (him : R.Le (R.ofQ (mq 4)) (R.abs s.im)) (hsS : R.Le (norm s) (R.ofQ (mq S0)))
include hre in
theorem p_re : R.Eqv (hf * s).re (R.ofQ (invSucc (2 * X + 1))) :=
  R.eqv_trans (hf_re s) (R.eqv_trans (R.mul_respects (R.eqv_refl _) hre) (R.eqv_trans
    (RE.eqv [] (e1 := .mul (.const (invSucc 1)) (.const (invSucc X))) (e2 := .const (invSucc 1 * invSucc X))
      fun v => Q.eqv_refl _) (R.ofQ_eqv (half_x_eqv X))))

include hX hre in
/-- `Re(½ − p − δ) ≥ 1/4` for `δ ≤ 1/8`. -/
theorem q_re_ge {d : Q} (hd0 : Q.Le 0 d) (hd : Q.Le d (invSucc 7)) :
    R.Le (R.ofQ (invSucc 3)) (hf + -(hf * s + ofR (R.ofQ d))).re := by
  show R.Le _ (R.ofQ (invSucc 1) + -((hf * s).re + R.ofQ d))
  have hp := R.le_trans (R.le_of_eqv (p_re hre)) (R.ofQ_le (invSucc_anti (show 7 ≤ 2 * X + 1 by omega)))
  refine R.le_trans ?_ (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.add_le_add hp (R.ofQ_le hd))))
  exact R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 3))
    (e2 := .add (.const (invSucc 1)) (.neg (.add (.const (invSucc 7)) (.const (invSucc 7))))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv invSucc; decide)

include hX hre him hsS in
/-- **The two points `p = s/2`, `½ − p` and their shifts lie in the reflection domains.** -/
theorem p_FDd {d : Q} (hd0 : Q.Le 0 d) (hd : Q.Le d (invSucc 7)) : FD (2 * X + 1) (S0 + 1) 0 (hf * s + ofR (R.ofQ d)) ∧
    FD 3 (S0 + 2) 0 (hf + -(hf * s + ofR (R.ofQ d))) := by
  have hp := hf_im_ge him
  have hpn : R.Le (norm (hf * s)) (R.ofQ (mq S0)) := R.le_trans (norm_hf_mul s) hsS
  have hδ : R.Le (norm (ofR (R.ofQ d))) (R.ofQ (mq 1)) := R.le_of_eqv_of_le (norm_ofR _) (R.le_of_eqv_of_le
    (R.abs_of_nonneg (R.ofQ_le hd0)) (R.ofQ_le (Q.le_trans hd (Q.le_trans (invSucc_le_one _) (by unfold Q.Le mq ofInt; decide)))))
  have hn1 : R.Le (norm (hf * s + ofR (R.ofQ d))) (R.ofQ (mq (S0 + 1))) := bd_add hpn hδ
  have him1 : R.Le (R.ofQ (mq 2)) (R.abs (hf * s + ofR (R.ofQ d)).im) :=
    R.le_trans hp (R.le_of_eqv (R.abs_respects (RE.eqv [(hf * s).im] (e1 := .var 0)
      (e2 := .add (.var 0) (.const 0)) fun v => by qrpr)))
  refine ⟨⟨zs_shift (R.le_of_eqv (R.eqv_symm (p_re hre))) hd0, hn1,
    one_le_of_two (R.le_trans him1 (norm_sub_real_ge _ _))⟩, ⟨q_re_ge hX hre hd0 hd, R.le_trans (bd_add norm_hf_le (R.le_of_eqv_of_le (norm_neg _) hn1)) (mq_cast_le (by omega)), ?_⟩⟩
  exact one_le_of_two (R.le_trans him1 (R.le_trans (abs_im_le _) (R.le_of_eqv (R.eqv_symm
    (R.eqv_trans (norm_respects (hq2_alg _)) (norm_neg _))))))

include hX hre him hsS in
theorem p_FD : ∀ M, 7 ≤ M → FD (2 * X + 1) (S0 + 1) 0 (hf * s + ofR (R.ofQ (invSucc M))) ∧
    FD 3 (S0 + 2) 0 (hf + -(hf * s + ofR (R.ofQ (invSucc M)))) := fun M hM =>
  p_FDd hX hre him hsS (invSucc_nonneg M) (invSucc_anti hM)

include hX hre him hsS in
theorem p_FD0 : FD (2 * X + 1) (S0 + 1) 0 (hf * s) ∧ FD 3 (S0 + 2) 0 (hf + -(hf * s)) :=
  have h := p_FDd hX hre him hsS (d := 0) (Q.le_refl _) (invSucc_nonneg 7)
  ⟨FD_respects (eqv_symm (cz_eqv _)) h.1, FD_respects (add_respects (eqv_refl _) (neg_respects (eqv_symm (cz_eqv _)))) h.2⟩

end

/-- The digamma bound of `Cx.psi_all2`. -/
abbrev PsiB (S N : Nat) : R :=
  R.ofQ (mq (2 * (1 * 2)) * mq (2 * (15 + 1)) * invSucc 0 * mq (NSt 1 + 1)) +
    (R.lnat (S + N + 2) + R.lnat (2 * 1 + 1) + R.ofQ 2 + (R.ofQ (mq 1) + R.ofQ (mq (2 * (2 * 1 + 1 + 1)))) +
      R.ofQ (mq 1)) + R.ofQ (mq (8 * N)) + R.ofQ (mq 2)

/-- The `ζ′/ζ` bound of `Cx.zlogd_near1`. -/
abbrev ZnB (a T : Nat) : R :=
  R.ofQ (mq (2 * (1 * 2)) * mq (2 * (64 * (a + 2) + 1)) * invSucc 0 * mq (MzA a + 1)) *
    R.ofQ (mq (2 * (8 * zXT T + 11 + 1)))

section
variable {j S : Nat} {x0 y0 w : Q} (hw : Q.Le 0 w) (hbox : ∀ s, Box x0 y0 w s → EDom j S s)

/-- **`G′/G` on the left edge `Re s = 1/(X+1)`.** -/
theorem left_edge_logd {X T a S0 N : Nat} (hN : Z0 + 1 ≤ N) (hX1 : 2 * a + 3 ≤ X) (hX2 : 4 * zXT T + 3 ≤ X)
    (hSN : S0 + 2 ≤ 2 ^ a - 1) (hNK : (4 * Kb1 (S0 + 2) + 1) ^ (1 + 1) ≤ 2 ^ a - 1 + 1)
    {s : Cx} (hs : Box x0 y0 w s) (hre : R.Eqv s.re (R.ofQ (invSucc X)))
    (him : R.Le (R.ofQ (mq 4)) (R.abs s.im)) (himT : R.Le (R.abs s.im) (R.ofQ (mq T)))
    (hsS : R.Le (norm s) (R.ofQ (mq S0))) (hsT : R.Le (norm s) (R.ofQ (mq (T + 1))))
    (aG : Apart0 (GT hw hbox s)) :
    R.Le (R.ofQ 2 * norm (GTD hw hbox s * inv _ aG))
      (R.ofQ 2 * R.ofQ (mq (2 * (0 + 1))) + (norm (ofR (R.ofQ 1) * ofR R.lpi) + PsiB (S0 + 1) N +
        (norm (ofR (R.ofQ 1) * ofR R.lpi) + PsiB (S0 + 2) N + R.ofQ 2 * ZnB a T))) := by
  have hX : 3 ≤ X := by omega
  have hp := p_FD0 hX hre him hsS
  have hsh := p_FD hX hre him hsS
  have aP : PDom 0 s := one_le_of_two (R.le_trans (R.le_trans (R.ofQ_le (by unfold Q.Le mq ofInt; decide)) him)
    (norm_sub_real_ge s (R.ofQ 1)))
  -- `ζ(s)` apart from `0`, from `G = (s−1)ζ`
  have aZ : Apart0 (zetaC j S s (hbox s hs).1 (hbox s hs).2 ⟨0, aP⟩) :=
    apart_div (B := S0 + 1) (bd_add hsS norm_mone_le) (aG.congr (GT_zeta hw hbox hs ⟨0, aP⟩))
  have aZp := aZ.congr (zetaC_eqv2 (eqv_symm (hp2_alg s)) _ _ _ (FD_cdom hp.1).1.1 (FD_cdom hp.1).1.2
    ⟨0, (FD_cdom hp.1).2⟩)
  have aE : Apart0 (exp (-(hf * s * ofR R.lpi))) :=
    ⟨_, exp_neg_low (bd_mul hp.1.2.1 (norm_le_cxM (ofR R.lpi)))⟩
  have aE' : Apart0 (exp (-((hf + -(hf * s)) * ofR R.lpi))) :=
    ⟨_, exp_neg_low (bd_mul hp.2.2.1 (norm_le_cxM (ofR R.lpi)))⟩
  -- `Γ(p)` apart from `0`, from `Γ(p+1) = pΓ(p)`
  have hp0 : R.Le (R.ofQ 0) (hf * s).re := R.le_trans (R.ofQ_le (invSucc_nonneg _)) hp.1.1
  have h31 : ZStrip 3 (hf * s + ofR (R.ofQ 1)) := by
    show R.Le _ ((hf * s).re + R.ofQ 1)
    exact R.le_trans (R.ofQ_le (invSucc_le_one 3)) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1)
      (e2 := .add (.const 0) (.const 1)) fun v => by simp only [RE.ev]; decide)) (R.add_le_add hp0 (R.le_refl _)))
  have hn1 : R.Le (norm (hf * s + ofR (R.ofQ 1))) (R.ofQ (mq (S0 + 1 + 1))) := bd_add hp.1.2.1 one_bd1
  have g1 := (gaA h31 hn1).congr (eqv_trans (Gam_resp (eqv_refl _) h31 hn1 (zs_one (FD_gd hp.1).1) hn1)
    (Gam_succ (FD_gd hp.1).1 (FD_gd hp.1).2 (zs_one (FD_gd hp.1).1) hn1))
  have aGp : Apart0 (Gam (2 * X + 1) (S0 + 1) (hf * s) (FD_gd hp.1).1 (FD_gd hp.1).2) := apart_div hp.1.2.1 g1
  have aGq := gaA (FD_gd hp.2).1 (FD_gd hp.2).2
  -- `ζ(1 − s)` apart from `0`
  have ez := hz1_alg s
  have hzre : R.Eqv ((hf + -(hf * s)) + (hf + -(hf * s))).re (R.ofQ 1 + -R.ofQ (invSucc X)) :=
    R.eqv_trans ez.1 (R.add_respects (R.eqv_refl _) (R.neg_respects hre))
  have hzim : R.Eqv (R.abs ((hf + -(hf * s)) + (hf + -(hf * s))).im) (R.abs s.im) :=
    R.eqv_trans (R.abs_respects (R.eqv_trans ez.2 (RE.eqv [s.im] (e1 := .add (.const 0) (.neg (.var 0)))
      (e2 := .neg (.var 0)) fun v => by qrpr))) (R.abs_neg_eqv _)
  have hzn : R.Le (norm ((hf + -(hf * s)) + (hf + -(hf * s)))) (R.ofQ (mq (1 + S0))) :=
    R.le_of_eqv_of_le (norm_respects ez) (bd_add one_bd1 (R.le_of_eqv_of_le (norm_neg _) hsS))
  have hzT : R.Le (norm ((hf + -(hf * s)) + (hf + -(hf * s)))) (R.ofQ (mq (zS T))) :=
    R.le_trans (R.le_of_eqv_of_le (norm_respects ez) (bd_add one_bd1 (R.le_of_eqv_of_le (norm_neg _) hsT)))
      (mq_cast_le (by unfold zS; omega))
  have hre1 : ∀ e, e ≤ X → R.Le (R.ofQ 1 + -R.ofQ (invSucc e)) ((hf + -(hf * s)) + (hf + -(hf * s))).re := fun e he =>
    R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.ofQ_le (invSucc_anti he)))) (R.le_of_eqv (R.eqv_symm hzre))
  have ht1 : R.Le (R.ofQ 1) (R.abs ((hf + -(hf * s)) + (hf + -(hf * s))).im) :=
    R.le_trans (R.le_trans (R.ofQ_le (by unfold Q.Le mq ofInt; decide)) him) (R.le_of_eqv (R.eqv_symm hzim))
  have hz1 : ZStrip 1 ((hf + -(hf * s)) + (hf + -(hf * s))) :=
    R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 1))
      (e2 := .add (.const 1) (.neg (.const (invSucc 1)))) fun v => by simp only [RE.ev]; unfold Q.Eqv invSucc; decide))
      (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.ofQ_le (invSucc_anti (show 1 ≤ X by omega)))))) (hre1 X (Nat.le_refl _))
  have lo := zeta_low_reg T ht1 (R.le_trans (R.le_of_eqv hzim) himT) (hre1 _ hX2) hz1 hzT
  have aZq : Apart0 (zetaC 3 (S0 + 2 + (S0 + 2)) ((hf + -(hf * s)) + (hf + -(hf * s))) (FD_cdom hp.2).1.1
      (FD_cdom hp.2).1.2 ⟨0, (FD_cdom hp.2).2⟩) :=
    ⟨8 * zXT T + 11, R.le_trans lo (R.le_of_eqv (norm_respects (zetaC_eqv2 (eqv_refl _) _ _ _ _ _ _)))⟩
  -- the three bounds
  have hpi := hf_im_ge him
  have hp1 : R.Le (R.ofQ (mq 1)) (norm (hf * s)) :=
    R.le_trans (R.ofQ_le (by unfold Q.Le mq ofInt; decide)) (R.le_trans hpi (abs_im_le _))
  have hq1 : R.Le (R.ofQ (mq 1)) (norm (hf + -(hf * s))) :=
    R.le_trans (R.ofQ_le (by unfold Q.Le mq ofInt; decide)) (R.le_trans hpi (R.le_trans (R.le_of_eqv (R.eqv_symm
      (R.eqv_trans (R.abs_respects (RE.eqv [(hf * s).im] (e1 := .add (.const 0) (.neg (.var 0))) (e2 := .neg (.var 0))
        fun v => by qrpr)) (R.abs_neg_eqv _)))) (abs_im_le _)))
  have Bp := psi_all2 (j := 2 * X + 1) (S := S0 + 1) hN (FD_gd hp.1).1 (FD_gd hp.1).2 aGp hp1
  have Bq := psi_all2 (j := 3) (S := S0 + 2) hN (FD_gd hp.2).1 (FD_gd hp.2).2 aGq hq1
  have Bz := zlogd_near1 (a := a) (S0 := 1 + S0) (T := T) (by omega) (by rw [show 1 + S0 + 1 = S0 + 2 by omega]; exact hNK)
    hzn hzT (hre1 _ hX1) (hre1 _ hX2) (R.le_trans (R.ofQ_le (by unfold Q.Le mq ofInt; decide))
      (R.le_trans him (R.le_of_eqv (R.eqv_symm hzim)))) (R.le_trans (R.le_of_eqv hzim) himT) (FD_cdom hp.2) aZq
  have G := left_logd_glue hw hbox hs aP aZ aG (hp2_alg s) hp (M0 := 7) hsh aE aGp aZp aE' aGq aZq Bp Bq Bz
  exact R.le_trans G (R.add_le_add (R.mul_le_mul_ofQ (by unfold Q.Le; decide) (inv_bdK (K := 0) _ rfl)) (R.le_refl _))

end

end Cx

end TDLean.Constructive
