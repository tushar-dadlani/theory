/-
  TDLean.Constructive.CxXiLowWide -- **`|ξ| ≥ 1/(c+1)` on the boundary of a wide Turing rectangle** (W691).

  Turing's criterion (`turing_certify_dec_num`, W690) needs `|ξ| ≥ 1/(c+1)` on the four sides of
  `r = [½ − x₂, x₂] × [y₁, y₂]` (`w = s/2`, `x₂ ≥ 48`), on the box `rLow r` below it and on the right edge from `0`
  to `y₁`. The constant `c` enters only qualitatively (the kernel of the winding integral), so any explicit `c`
  will do. Here: the right edge `Re w = x₂ ≥ 1` by `Re ζ ≥ 1/4` on `Re s ≥ 2` and the Γ lower bound
  (`xi_low`), with `‖e^{−w log π}‖ ≥ 4^{−N}` for `Re w ≤ N` (`expE_lowN`); the left edge by `ξ(½ − w̄) = ξ̄(w)`;
  the horizontal sides at a height `y > 0` from a numeric `Re ζ(σ + 2iy) ≥ 1/(e+1)` on `σ ∈ [½, 33/16]` and
  `Re ζ ≥ 1/4` beyond `σ = 2` (`top_lowW_pt`), reflected to `x < 1/4` and glued through the modulus of
  continuity of `ξ` (`top_lowW`, as `top_low_all200`); the bottom of `rLow r` by conjugation.
  All with `c = cXW k (4^N − 1) (GLA (M+M)) e` (`xi_low_wide`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxCount515
import TDLean.Constructive.CxTuringNum
import TDLean.Constructive.CxGauss
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

set_option linter.style.longLine false

/-! ## `‖e^{−w log π}‖ ≥ 4^{−N}` for `0 ≤ Re w ≤ N` -/

theorem pw_quarter_ge {y : R} (hy : R.Le (R.ofQ (invSucc 3)) y) :
    ∀ N, R.Le (R.ofQ (qinv (4 ^ N) (Nat.pow_pos (n := N) (by decide : 0 < 4)))) (R.pw y N)
  | 0 => R.ofQ_le (by decide)
  | N + 1 => by
    have ih := pw_quarter_ge hy N
    have h0 : R.Le (R.ofQ 0) (R.ofQ (qinv (4 ^ N) (Nat.pow_pos (n := N) (by decide : 0 < 4)))) :=
      R.ofQ_le (by unfold Q.Le qinv; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; omega)
    refine R.le_trans (R.le_of_eqv ?_) (rmul_le2 ih hy (R.le_trans h0 ih) (R.ofQ_le (invSucc_nonneg 3)))
    refine R.eqv_trans (R.ofQ_eqv ?_) (R.eqv_symm (ofQ_mulE _ _))
    unfold Q.Eqv qinv invSucc; simp only [mul_num, mul_den]; push_cast; iring

theorem expE_lowN {w : Cx} {N : Nat} (h0 : R.Le (R.ofQ 0) w.re) (h1 : R.Le w.re (R.ofQ (mq N))) :
    R.Le (R.ofQ (invSucc (4 ^ N - 1))) (norm (exp (-(w * ofR R.lpi)))) := by
  have hq : Q.Eqv (invSucc (4 ^ N - 1)) (qinv (4 ^ N) (Nat.pow_pos (n := N) (by decide : 0 < 4))) := by
    have : 4 ^ N - 1 + 1 = 4 ^ N := Nat.sub_add_cancel (Nat.pow_pos (n := N) (by decide : 0 < 4))
    unfold Q.Eqv qinv invSucc; simp only [this]
  have hb : R.Le (R.ofQ (invSucc 3)) (R.exp (-R.ofQ lpiB)) :=
    R.le_trans (R.ofQ_le (by decide +kernel)) (negLo_spec (by decide +kernel))
  have hp := R.le_trans (pw_quarter_ge hb N) (R.le_of_eqv (R.eqv_symm (R.exp_neg_mq_mul (R.ofQ lpiB) N)))
  have hre : R.Eqv (-(w * ofR R.lpi)).re (-(w.re * R.lpi)) :=
    RE.eqv [w.re, w.im, R.lpi] (e1 := .neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0)))))
      (e2 := .neg (.mul (.var 0) (.var 2))) fun v => by qringc
  have hm : R.Le (w.re * R.lpi) (R.ofQ (mq N) * R.ofQ lpiB) :=
    rmul_le2 h1 lpi_le_B (R.le_trans h0 h1) R.lpi_nonneg
  exact R.le_trans (R.le_of_eqv (R.ofQ_eqv hq)) (R.le_trans hp (R.le_trans (R.exp_mono (R.neg_le_neg hm))
    (R.le_trans (R.le_of_eqv (R.exp_respects (R.eqv_symm hre))) (exp_re_le_norm _))))

/-! ## The constant -/

/-- `16·4·(k+1)(m+1)(G+1)(e+1)`. -/
abbrev cXW (k m G e : Nat) : Nat := 16 * (4 * ((k + 1) * ((m + 1) * ((G + 1) * (e + 1)))))

/-- `xi_low` with the constants `k ≤ K`, `e₃ ≤ E` enlarged. -/
theorem xi_low_W {S e3 S3 k m K E : Nat} {w : Cx} (hw : FD 3 S k w)
    (hζ : LD e3 S3 (zetaC 3 (S + S) (w + w) (FD_cdom hw).1.1 (FD_cdom hw).1.2 ⟨k, (FD_cdom hw).2⟩))
    (hE : R.Le (R.ofQ (invSucc m)) (norm (exp (-(w * ofR R.lpi))))) (hk : k ≤ K) (he : e3 ≤ E) :
    R.Le (R.ofQ (invSucc (cXW K m (GLA S) E))) (norm (Xi w)) := by
  refine R.le_trans (R.ofQ_le (invSucc_prod_le ?_)) (xi_low hw hζ hE)
  have h1 : (k + 1) * ((m + 1) * ((GLA S + 1) * (e3 + 1))) ≤ (K + 1) * ((m + 1) * ((GLA S + 1) * (E + 1))) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))
  have h2 := Nat.mul_le_mul_left 16 (Nat.mul_le_mul_left 4 h1)
  calc (15 + 1) * ((3 + 1) * ((k + 1) * ((m + 1) * ((GLA S + 1) * (e3 + 1)))))
      = 16 * (4 * ((k + 1) * ((m + 1) * ((GLA S + 1) * (e3 + 1))))) := rfl
    _ ≤ _ := h2
    _ ≤ _ := Nat.le_succ _

/-! ## The right and left edges -/

theorem half_sub_x1 {x1 x2 : Q} (hx : Q.Eqv (x1 + x2) (invSucc 1)) : Q.Eqv (invSucc 1 + -x1) x2 := by
  unfold Q.Eqv at *; simp only [add_num, add_den, neg_num, neg_den, invSucc] at *; push_cast at *
  have h := hx; iring_nf at h ⊢; rw [← h]; iring

/-- **`|ξ| ≥ 1/(c+1)` on the right edge** `Re w = x₂ ≥ 1`. -/
theorem right_lowW {r : Rct} {M N k e : Nat} (hM : r.Bd M) (h1 : Q.Le 1 r.x2) (hN : Q.Le r.x2 (mq N))
    (hk : Q.Le (invSucc k) (r.x2 + -invSucc 1)) (he : 3 ≤ e) (t : R) :
    R.Le (R.ofQ (invSucc (cXW k (4 ^ N - 1) (GLA (M + M)) e))) (norm (Xi (vp r.x2 r.y1 r.y2 t))) := by
  have h14 : Q.Le (invSucc 3) r.x2 := Q.le_trans (by decide) h1
  have fd := vpc_FD hM hM.x2 h14 hk t
  have C := FD_cdom fd
  have h2 : R.Le (R.ofQ (mq 2)) (vp r.x2 r.y1 r.y2 t + vp r.x2 r.y1 r.y2 t).re :=
    R.le_trans (R.le_trans (R.ofQ_le (by decide : Q.Le (mq 2) (1 + 1))) (R.ofQ_le (Q.add_le_add h1 h1)))
      (R.le_of_eqv (R.eqv_symm R.ofQ_add))
  exact xi_low_W fd ⟨zeta_re_ge2 C h2, zetaC_norm_le C⟩
    (expE_lowN (w := vp r.x2 r.y1 r.y2 t) (R.ofQ_le (Q.le_trans (by decide) h1)) (R.ofQ_le hN)) (Nat.le_refl _) he

theorem left_reflW {r : Rct} (hx : Q.Eqv (r.x1 + r.x2) (invSucc 1)) (t : R) :
    Eqv (hf + -vp r.x1 r.y1 r.y2 t) (conj (vp r.x2 r.y1 r.y2 t)) :=
  ⟨RE.eqv [] (e1 := .add (.const (invSucc 1)) (.neg (.const r.x1))) (e2 := .const r.x2)
    fun v => by simp only [RE.ev]; exact half_sub_x1 hx,
   RE.eqv [R.clampQ r.y1 r.y2 t] (e1 := .add (.const 0) (.neg (.var 0))) (e2 := .neg (.var 0)) fun v => by qringc⟩

/-- **The left edge**, by `|ξ(½ − w̄)| = |ξ(w)|`. -/
theorem left_lowW {r : Rct} {M N k e : Nat} (hM : r.Bd M) (hx : Q.Eqv (r.x1 + r.x2) (invSucc 1)) (h1 : Q.Le 1 r.x2)
    (hN : Q.Le r.x2 (mq N)) (hk : Q.Le (invSucc k) (r.x2 + -invSucc 1)) (he : 3 ≤ e) (t : R) :
    R.Le (R.ofQ (invSucc (cXW k (4 ^ N - 1) (GLA (M + M)) e))) (norm (Xi (vp r.x1 r.y1 r.y2 t))) :=
  R.le_of_le_of_eqv (right_lowW hM h1 hN hk he t) (R.eqv_trans (R.eqv_symm (norm_conj _)) (R.eqv_trans
    (norm_respects (cj_Xi _)) (R.eqv_trans (norm_respects (Xi_respects (eqv_symm (left_reflW hx t))))
      (norm_respects (Xi_symm _)))))

/-! ## A horizontal side at height `y > 0` -/

/-- The numeric input at height `2y`: `Re ζ(σ + 2iy) ≥ 1/(e+1)` for `σ ∈ [½, 33/16]`, in the form of
  `re_zeta_seg_200`. -/
abbrev ZReNum (y : Q) (e : Nat) : Prop :=
  ∀ {x : R}, R.Le (R.ofQ (invSucc 1)) x → R.Le x (R.ofQ ⟨33, 16, by decide⟩) → ∀ {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (y + y)⟩) (hS : R.Le (norm ⟨x, R.ofQ (y + y)⟩) (R.ofQ (mq S)))
    (a : Apart ⟨x, R.ofQ (y + y)⟩ (ofR (R.ofQ 1))), R.Le (R.ofQ (invSucc e)) (zetaC j S ⟨x, R.ofQ (y + y)⟩ hs hS a).re

/-- `|ξ(x + iy)| ≥ 1/(c+1)` for `1/4 ≤ x ≤ x₂`: numerically below `Re 2w = 33/16`, by `Re ζ ≥ 1/4` above `2`. -/
theorem top_lowW_pt {r : Rct} {M N k e : Nat} (hM : r.Bd M) (h1 : Q.Le 1 r.x2) (hN : Q.Le r.x2 (mq N))
    {y : Q} (hyM : Q.Le (Q.abs y) (mq M)) (hky : Q.Le (invSucc k) (Q.abs y)) (he : 3 ≤ e) (hZ : ZReNum y e)
    {x : R} (hx1 : R.Le (R.ofQ (invSucc 3)) x) (hx2 : R.Le x (R.ofQ r.x2)) :
    R.Le (R.ofQ (invSucc (cXW k (4 ^ N - 1) (GLA (M + M)) e))) (norm (Xi ⟨x, R.ofQ y⟩)) := by
  have h14 : Q.Le (invSucc 3) r.x2 := Q.le_trans (by decide) h1
  have hc : Q.Le (Q.abs (invSucc 3)) (mq M) := Q.le_trans (by decide) (Q.le_trans h14 (Q.le_trans (Q.le_abs_self _) hM.x2))
  have fd := hpc_FD hM hyM hky hc h14 x
  have C := FD_cdom fd
  have hcl : R.Eqv (R.clampQ (invSucc 3) r.x2 x) x := R.clampQ_eqv hx1 hx2
  have hE := expE_lowN (w := hp y (invSucc 3) r.x2 x) (N := N) (R.le_trans (R.ofQ_le (by decide)) (R.clampQ_lo _ _ _))
    (R.le_trans (R.clampQ_hi h14 _) (R.ofQ_le hN))
  have hζ : R.Le (R.ofQ (invSucc e))
      (zetaC (2 * 1 + 1) (M + M + (M + M)) (hp y (invSucc 3) r.x2 x + hp y (invSucc 3) r.x2 x) C.1.1 C.1.2 ⟨k, C.2⟩).re := by
    rcases (ltQ (a := 1) (b := ⟨33, 32, by decide⟩) 127 (by decide)).cotrans x with hA | hB
    · have h2 : R.Le (R.ofQ (mq 2)) (hp y (invSucc 3) r.x2 x + hp y (invSucc 3) r.x2 x).re :=
        R.le_trans (R.le_of_eqv (R.eqv_symm (R.eqv_trans R.ofQ_add (R.ofQ_eqv (by decide)))))
          (R.le_trans (R.add_le_add (R.le_of_lt hA) (R.le_of_lt hA)) (R.le_of_eqv (R.add_respects (R.eqv_symm hcl) (R.eqv_symm hcl))))
      exact R.le_trans (R.ofQ_le (Q.le_of_eqv_of_le (Q.eqv_refl _) (by unfold Q.Le invSucc; push_cast; omega))) (zeta_re_ge2 C h2)
    · have ee : Eqv (hp y (invSucc 3) r.x2 x + hp y (invSucc 3) r.x2 x)
          ⟨R.clampQ (invSucc 3) r.x2 x + R.clampQ (invSucc 3) r.x2 x, R.ofQ (y + y)⟩ :=
        ⟨R.eqv_refl _, R.eqv_symm R.ofQ_add⟩
      have C' := CDom_respects ee C
      have hs1 : R.Le (R.ofQ (invSucc 1)) (R.clampQ (invSucc 3) r.x2 x + R.clampQ (invSucc 3) r.x2 x) :=
        R.le_trans (R.le_of_eqv (R.eqv_symm (R.eqv_trans R.ofQ_add (R.ofQ_eqv (by decide)))))
          (R.add_le_add (R.clampQ_lo _ _ _) (R.clampQ_lo _ _ _))
      have hs2 : R.Le (R.clampQ (invSucc 3) r.x2 x + R.clampQ (invSucc 3) r.x2 x) (R.ofQ ⟨33, 16, by decide⟩) :=
        R.le_trans (R.add_le_add (R.le_of_eqv hcl) (R.le_of_eqv hcl)) (R.le_trans (R.add_le_add (R.le_of_lt hB)
          (R.le_of_lt hB)) (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (by decide)))))
      exact R.le_of_le_of_eqv (hZ hs1 hs2 C'.1.1 C'.1.2 ⟨k, C'.2⟩) (zetaC_eqv2 (eqv_symm ee) _ _ _ _ _ _).1
  exact R.le_of_le_of_eqv (xi_low_W fd ⟨hζ, zetaC_norm_le C⟩ hE (Nat.le_refl _) (Nat.le_refl _))
    (norm_respects (Xi_respects ⟨hcl, R.eqv_refl _⟩))

theorem ballW {r : Rct} {M : Nat} (hM : r.Bd M) {y : Q} (hyM : Q.Le (Q.abs y) (mq M)) {x : R}
    (h1 : R.Le (R.ofQ r.x1) x) (h2 : R.Le x (R.ofQ r.x2)) : Ball (M + M) (⟨x, R.ofQ y⟩ : Cx) := by
  change R.Le (R.abs x + R.abs (R.ofQ y)) (R.ofQ (mq (M + M)))
  have hx : R.Le (R.abs x) (R.ofQ (mq M)) := R.abs_le_of_both (R.le_trans h2 (R.ofQ_le (Q.le_trans (Q.le_abs_self _) hM.x2)))
    (R.le_trans (R.neg_le_neg h1) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const r.x1))
      (e2 := .const (-r.x1)) fun v => by simp only [RE.ev]; exact Q.eqv_refl _))
      (R.ofQ_le (Q.le_trans (Q.le_abs_self _) (Q.le_of_eqv_of_le (Q.eqv_symm (Q.abs_neg r.x1)) hM.x1)))))
  exact R.le_trans (R.add_le_add hx (R.le_trans (R.le_of_eqv (R.abs_ofQ_eqv _)) (R.ofQ_le hyM)))
    (R.le_of_eqv (mq_addR _ _))

/-- **`|ξ| ≥ 1/(c+1)` on a whole horizontal side** `[½ − x₂, x₂] + iy`: directly on `[1/4, x₂]`, by reflection on
  `[½ − x₂, 1/4]`, glued through the modulus of continuity of `ξ` (as `top_low_all200`). -/
theorem top_lowW {r : Rct} {M N k e : Nat} (hM : r.Bd M) (hx : Q.Eqv (r.x1 + r.x2) (invSucc 1))
    (hx1 : Q.Lt r.x1 (invSucc 3)) (h1x : Q.Le 1 r.x2) (hN : Q.Le r.x2 (mq N))
    {y : Q} (hyM : Q.Le (Q.abs y) (mq M)) (hky : Q.Le (invSucc k) (Q.abs y)) (he : 3 ≤ e) (hZ : ZReNum y e)
    {x : R} (h1 : R.Le (R.ofQ r.x1) x) (h2 : R.Le x (R.ofQ r.x2)) :
    R.Le (R.ofQ (invSucc (cXW k (4 ^ N - 1) (GLA (M + M)) e))) (norm (Xi ⟨x, R.ofQ y⟩)) := by
  have h14 : Q.Le (invSucc 3) r.x2 := Q.le_trans (by decide) h1x
  refine R.le_of_le_add_small (c := 1) fun n => ?_
  obtain ⟨w, hw⟩ : ∃ w : Nat, ∀ z z' : Cx, Ball (M + M) z → Ball (M + M) z' → R.Le (norm (z + -z')) (R.ofQ (invSucc w)) →
      R.Le (norm (Xi z + -Xi z')) (R.ofQ (invSucc n)) := ⟨_, Xi_ucs (M + M) n⟩
  -- the gap: `a = 1/4 − δ`, `δ = 1/(2w+2)`, `2δ = 1/(w+1)`
  have hlt : Q.Lt ((invSucc 3 + -invSucc (2 * w + 1)) + (invSucc (4 * w + 4) + invSucc (4 * w + 4))) (invSucc 3) :=
    Q.lt_of_lt_of_le (Q.add_lt_add_of_lt_of_le (two_invSucc_lt w) (Q.le_refl (invSucc 3 + -invSucc (2 * w + 1))) |>
      fun h => Q.lt_of_le_of_lt (Q.le_of_eqv_of_le (by
        unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring) (Q.le_refl _)) h)
      (Q.le_of_eqv_of_le (by unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring :
        Q.Eqv (invSucc 3) (invSucc (2 * w + 1) + (invSucc 3 + -invSucc (2 * w + 1)))) (Q.le_refl _))
  rcases (ltQ (a := invSucc 3 + -invSucc (2 * w + 1)) (b := invSucc 3) (4 * w + 4) hlt).cotrans x with hA | hB
  · -- `x > 1/4 − δ`: compare with `x' = clamp x ∈ [1/4, 1]`, `|x − x'| ≤ 2δ = 1/(w+1)`
    have hx' : R.Eqv (R.clampQ (invSucc 3) r.x2 x) (R.clampLo (invSucc 3) x) := R.clampLo_respects (R.clampHi_eqv h2)
    have hxd : R.Le (R.ofQ (invSucc 3)) (x + R.ofQ (invSucc (2 * w + 1))) :=
      R.le_trans (R.le_of_eqv (R.eqv_trans (R.ofQ_eqv (by
        unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring :
        Q.Eqv (invSucc 3) ((invSucc 3 + -invSucc (2 * w + 1)) + invSucc (2 * w + 1)))) (R.eqv_symm R.ofQ_add)))
        (R.add_le_add (R.le_of_lt hA) (R.le_refl _))
    have hcl := R.clamp_eqv hxd
    have hlip := R.clampLo_lip (invSucc 3) x (x + R.ofQ (invSucc (2 * w + 1)))
    have hδ : R.Eqv (R.abs (x + -(x + R.ofQ (invSucc (2 * w + 1))))) (R.ofQ (invSucc (2 * w + 1))) :=
      R.eqv_trans (R.abs_respects (RE.eqv [x, R.ofQ (invSucc (2 * w + 1))] (e1 := .add (.var 0) (.neg (.add (.var 0) (.var 1))))
        (e2 := .neg (.var 1)) fun v => by qringc)) (R.eqv_trans (R.abs_neg_eqv _) (R.eqv_trans (R.abs_ofQ_eqv _)
        (R.ofQ_eqv (Q.abs_of_nonneg (invSucc_nonneg _)))))
    have hdist : R.Le (R.abs (x + -R.clampQ (invSucc 3) r.x2 x)) (R.ofQ (invSucc w)) := by
      refine R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [x, R.clampQ (invSucc 3) r.x2 x, x + R.ofQ (invSucc (2 * w + 1))]
        (e1 := .add (.var 0) (.neg (.var 1))) (e2 := .add (.add (.var 0) (.neg (.var 2))) (.add (.var 2) (.neg (.var 1))))
        fun v => by qringc))) (R.le_trans (R.abs_add_le _ _) ?_)
      refine R.le_trans (R.add_le_add (R.le_of_eqv hδ) (R.le_trans (R.le_of_eqv (R.abs_respects (R.add_respects
        (R.eqv_symm hcl) (R.neg_respects hx')))) (R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv
        [R.clampLo (invSucc 3) (x + R.ofQ (invSucc (2 * w + 1))), R.clampLo (invSucc 3) x]
        (e1 := .add (.var 0) (.neg (.var 1))) (e2 := .neg (.add (.var 1) (.neg (.var 0)))) fun v => by qringc)))
        (R.le_trans (R.le_of_eqv (R.abs_neg_eqv _)) (R.le_trans hlip (R.le_of_eqv hδ)))))) ?_
      exact R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (invSucc_double w)))
    have hz' := top_lowW_pt hM h1x hN hyM hky he hZ (R.clampQ_lo _ _ x) (R.clampQ_hi h14 x)
    have hnear : R.Le (norm ((⟨x, R.ofQ y⟩ : Cx) + -⟨R.clampQ (invSucc 3) r.x2 x, R.ofQ y⟩))
        (R.ofQ (invSucc w)) := by
      change R.Le (R.abs (x + -R.clampQ (invSucc 3) r.x2 x) + R.abs (R.ofQ y + -R.ofQ y)) _
      refine R.le_trans (R.add_le_add hdist (R.le_of_eqv (R.eqv_trans (R.abs_respects (RE.eqv [R.ofQ y]
        (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0) fun v => by qringc)) (R.eqv_trans (R.abs_ofQ_eqv _)
        (R.ofQ_eqv (by decide : Q.Eqv (Q.abs 0) 0)))))) (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (by
          unfold Q.Eqv; simp only [add_num, add_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]
          push_cast; iring : Q.Eqv (invSucc w + 0) (invSucc w)))))
    have hU := hw _ _ (ballW hM hyM h1 h2) (ballW hM hyM (R.le_trans (R.ofQ_le (Q.le_of_lt hx1)) (R.clampQ_lo _ _ x))
      (R.clampQ_hi h14 x)) hnear
    -- `|ξ(x')| ≤ |ξ(x)| + |ξ(x) − ξ(x')|`
    refine R.le_trans hz' (R.le_trans (R.le_of_eqv (norm_respects (subback_alg _ (Xi ⟨x, R.ofQ y⟩))))
      (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_refl _) (R.le_trans (R.le_of_eqv (norm_sub_comm _ _))
        (R.le_trans hU (R.ofQ_le (Q.le_of_eqv_of_le (by
          unfold Q.Eqv ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring :
          Q.Eqv (ofInt 1 * invSucc n) (invSucc n)) (Q.le_refl _))))))))
  · -- `x < 1/4`: reflect to `½ − x ∈ [1/4, 1]`
    have h1' : R.Le (R.ofQ (invSucc 3)) (R.ofQ (invSucc 1) + -x) :=
      R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 3)) (e2 := .add (.const (invSucc 1)) (.neg (.const (invSucc 3))))
        fun v => by simp only [RE.ev]; decide)) (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.le_of_lt hB)))
    have h2' : R.Le (R.ofQ (invSucc 1) + -x) (R.ofQ r.x2) :=
      R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg h1)) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const (invSucc 1)) (.neg (.const r.x1))) (e2 := .const r.x2) fun v => by simp only [RE.ev]; exact half_sub_x1 hx))
    exact R.le_trans (R.le_of_le_of_eqv (top_lowW_pt hM h1x hN hyM hky he hZ h1' h2') (R.eqv_symm (xi_refl_norm x (R.ofQ y))))
      (R.le_trans (R.le_of_eqv (RE.eqv [norm (Xi ⟨x, R.ofQ y⟩)] (e1 := .var 0) (e2 := .add (.var 0) (.const 0))
        fun v => by qringc)) (R.add_le_add (R.le_refl _) (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)))))


/-! ## The three boundary hypotheses of Turing's criterion -/

theorem rLow_bdW {r : Rct} {M : Nat} (hM : r.Bd M) (hy0 : Q.Lt 0 r.y1) : (rLow r hy0).Bd M :=
  ⟨hM.x1, hM.x2, Q.le_of_eqv_of_le (Q.eqv_symm (Q.abs_neg r.y1)) hM.y1, hM.y1⟩

/-- The right edge below the rectangle, `Re w = x₂`, `0 ≤ Im w ≤ y₁`. -/
abbrev rRgt0 (r : Rct) (hy0 : Q.Lt 0 r.y1) : Rct := ⟨r.x1, r.x2, 0, r.y1, r.hx, hy0⟩

theorem rRgt0_bd {r : Rct} {M : Nat} (hM : r.Bd M) (hy0 : Q.Lt 0 r.y1) : (rRgt0 r hy0).Bd M :=
  ⟨hM.x1, hM.x2, Q.le_trans (by decide : Q.Le (Q.abs 0) 0) (Q.le_trans (Q.abs_nonneg r.y1) hM.y1), hM.y1⟩

/-- **`|ξ| ≥ 1/(c+1)` on `∂r`, on `∂(rLow r)` and on the right edge from `0` to `y₁`**, for
  `r = [½ − x₂, x₂] × [y₁, y₂]` with `1 ≤ x₂ ≤ N`, from the numeric `Re ζ(σ + 2iyᵢ) ≥ 1/(e+1)` on
  `σ ∈ [½, 33/16]` at the two heights. These are `hlow`, `hlowl`, `hlowR` of `turing_certify_dec_num`. -/
theorem xi_low_wide {r : Rct} {M N k e : Nat} (hM : r.Bd M) (hx : Q.Eqv (r.x1 + r.x2) (invSucc 1))
    (hx1 : Q.Lt r.x1 (invSucc 3)) (h1x : Q.Le 1 r.x2) (hN : Q.Le r.x2 (mq N)) (hy0 : Q.Lt 0 r.y1)
    (hky : Q.Le (invSucc k) r.y1) (hkx : Q.Le (invSucc k) (r.x2 + -invSucc 1)) (he : 3 ≤ e)
    (hZ1 : ZReNum r.y1 e) (hZ2 : ZReNum r.y2 e) :
    BdLowF r Xi (cXW k (4 ^ N - 1) (GLA (M + M)) e) ∧ BdLowF (rLow r hy0) Xi (cXW k (4 ^ N - 1) (GLA (M + M)) e) ∧
      ∀ t, R.Le (R.ofQ (invSucc (cXW k (4 ^ N - 1) (GLA (M + M)) e))) (norm (Xi (vp r.x2 0 r.y1 t))) := by
  have hk1 : Q.Le (invSucc k) (Q.abs r.y1) := Q.le_trans hky (Q.le_abs_self _)
  have hk2 : Q.Le (invSucc k) (Q.abs r.y2) := Q.le_trans hky (Q.le_trans (Q.le_of_lt r.hy) (Q.le_abs_self _))
  have T1 : ∀ t, R.Le (R.ofQ (invSucc (cXW k (4 ^ N - 1) (GLA (M + M)) e))) (norm (Xi (hp r.y1 r.x1 r.x2 t))) :=
    fun t => top_lowW hM hx hx1 h1x hN hM.y1 hk1 he hZ1 (R.clampQ_lo _ _ t) (R.clampQ_hi (Q.le_of_lt r.hx) t)
  have T2 : ∀ t, R.Le (R.ofQ (invSucc (cXW k (4 ^ N - 1) (GLA (M + M)) e))) (norm (Xi (hp r.y2 r.x1 r.x2 t))) :=
    fun t => top_lowW hM hx hx1 h1x hN hM.y2 hk2 he hZ2 (R.clampQ_lo _ _ t) (R.clampQ_hi (Q.le_of_lt r.hx) t)
  have hL := rLow_bdW hM hy0
  refine ⟨fun t => ⟨T1 t, T2 t, left_lowW hM hx h1x hN hkx he t, right_lowW hM h1x hN hkx he t⟩,
    fun t => ⟨?_, T1 t, left_lowW hL hx h1x hN hkx he t, right_lowW hL h1x hN hkx he t⟩,
    fun t => right_lowW (rRgt0_bd hM hy0) h1x hN hkx he t⟩
  exact R.le_of_le_of_eqv (T1 t) (R.eqv_symm (R.eqv_trans (norm_respects (Xi_respects (hp_conj r.y1 r.x1 r.x2 t)))
    (R.eqv_trans (norm_respects (eqv_symm (cj_Xi _))) (norm_conj _))))

/-- **Turing's criterion on a wide rectangle with every boundary lower bound discharged**: `turing_certify_dec_num`
  with `hlow`, `hlowl`, `hlowR` from `xi_low_wide`, so the remaining inputs at the two heights are numeric
  (`Re ζ(σ + 2iyᵢ) ≥ 1/(e+1)` on `σ ∈ [½, 33/16]`, the near sides, the zeros, `hcrit`). -/
theorem turing_certify_wide {σB : Q} {H1 cL1 : Nat} (hh11 : Q.Le 1 σB) (hhH1 : Q.Le (Q.abs σB) (mq H1))
    (hl1 : ∀ x, R.Le (R.ofQ (invSucc cL1)) (norm (zseg σB H1 hh11 hhH1 x))) {BnB : R}
    (hNB : ∀ {h : R → R} {M : Nat} {ωh : Nat → Nat} (hh : R.UCOn h M ωh) (h1 : Q.Le (Q.abs (invSucc 3)) (mq M))
      (h2 : Q.Le (Q.abs (qr 17 19)) (mq M)),
      (∀ q, Q.Le (invSucc 3) q → Q.Le q (qr 17 19) →
        R.Eqv (h (R.ofQ q)) (logAbsU (zseg σB H1 hh11 hhH1) cL1 (R.ofQ (qr 2 0) * R.ofQ q))) →
      R.Le (R.abs (R.integral hh h1 h2)) BnB)
    {σT : Q} {H2 cL2 : Nat} (hh12 : Q.Le 1 σT) (hhH2 : Q.Le (Q.abs σT) (mq H2))
    (hl2 : ∀ x, R.Le (R.ofQ (invSucc cL2)) (norm (zseg σT H2 hh12 hhH2 x))) {BnT : R}
    (hNT : ∀ {h : R → R} {M : Nat} {ωh : Nat → Nat} (hh : R.UCOn h M ωh) (h1 : Q.Le (Q.abs (invSucc 3)) (mq M))
      (h2 : Q.Le (Q.abs (qr 17 19)) (mq M)),
      (∀ q, Q.Le (invSucc 3) q → Q.Le q (qr 17 19) →
        R.Eqv (h (R.ofQ q)) (logAbsU (zseg σT H2 hh12 hhH2) cL2 (R.ofQ (qr 2 0) * R.ofQ q))) →
      R.Le (R.abs (R.integral hh h1 h2)) BnT) :
    ∀ {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M)
    (hx : Q.Eqv (r.x1 + r.x2) (invSucc 1)) (hx1 : Q.Lt r.x1 (invSucc 3)) (hx2 : Q.Lt (invSucc 3) r.x2)
    (h4M : Q.Le (Q.abs (invSucc 3)) (mq M)) (hy0 : Q.Lt 0 r.y1)
    {k : Nat} (h14 : Q.Le (invSucc 3) r.x2) (hk : Q.Le (invSucc k) (r.x2 + -invSucc 1))
    {Nx e : Nat} (hN : Q.Le r.x2 (mq Nx)) (h1x : Q.Le 1 r.x2) (hky : Q.Le (invSucc k) r.y1) (he3 : 3 ≤ e)
    (hZ1 : ZReNum r.y1 e) (hZ2 : ZReNum r.y2 e)
    (he : Q.Le (invSucc 1) (r.x2 + -invSucc 1)) (hZx : Q.Le (mq Z0) r.x2) (hσ : Q.Le (mq sig0) (r.x2 + r.x2))
    {n : Nat} (hn : 2 ≤ n) (hσn : Q.Le (mq (2 + n)) (r.x2 + r.x2))
    {Ba Bb Bc : Nat} (ha0 : Q.Le (Q.abs (invSucc 3)) (mq Ba)) (hb0 : Q.Le (Q.abs r.y2) (mq Bb))
    (hc : R.Le (norm (ctr (invSucc 3) r.y2)) (R.ofQ (mq Bc)))
    {K : Nat}
    (hxK : Q.Le r.x2 (mq K)) (hy2 : Q.Le (mq 2) r.y1)
    {kG eG : Nat} (hkG : Q.Le (invSucc kG) r.y1) (heG : Q.Le (invSucc eG) r.y1) (hZy : Q.Le (mq Z0) r.y1)
    (h17 : Q.Lt (qr 17 19) r.x2) (h17M : Q.Le (Q.abs (qr 17 19)) (mq M)) {Bb2 : Nat}
    (hb2 : Q.Le s17 (qr 2 0 * r.x2)) (hbB2 : Q.Le (Q.abs (qr 2 0 * r.x2)) (mq Bb2)) (hyS1 : Q.Eqv (r.y1 + r.y1) σB) (hyS2 : Q.Eqv (r.y2 + r.y2) σT)
    {x0 y0 : Q} {Kq A MB B0 : Nat} (hxq : Q.Le (Q.abs x0) (mq B0)) (hyq : Q.Le (Q.abs y0) (mq B0))
    (hin : ∀ z, r.In z → R.Le (norm (z + -ctr x0 y0)) (R.ofQ (mq (Kq + 1) * invSucc 7)))
    (nz : Nat) (hMB : (bigSq x0 y0 (4 * pw32 nz Kq - 1)).Bd MB) (zs : Nat → ZPt r M)
    (h0s : ∀ i, i < nz → Eqv (Xi (zs i).z) (ofR (R.ofQ 0)))
    (hap : ∀ i j, i < nz → j < nz → i ≠ j → R.Le (R.ofQ (invSucc A)) (norm ((zs i).z + -(zs j).z)))
    {nt : Nat} (hnz : Eqv (windI (xiHolo hM) (2 * (2 * (cXW k (4 ^ Nx - 1) (GLA (M + M)) e) + 1) + 1 + 1) hM) (c2pi * ofR (R.ofQ (mq nt))))
    (Nf : Int)
    (hcrit : R.Lt ((((((BnT + R.ofQ (qr 179 9 + invSucc 7999 * Q.abs (r.x2 - mq 8))) + (BnT + R.ofQ (qr 179 9 + invSucc 7999 * Q.abs (r.x2 - mq 8)))) + ((BnB + R.ofQ (qr 179 9 + invSucc 7999 * Q.abs (r.x2 - mq 8))) + (BnB + R.ofQ (qr 179 9 + invSucc 7999 * Q.abs (r.x2 - mq 8))))) +
          (R.ofQ r.y2 + -R.ofQ r.y1) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)) + R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)))) +
          (((R.abs (R.ofQ r.y2 + -R.ofQ r.y2) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) + R.abs (R.ofQ r.y1 + -R.ofQ r.y2) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)))) +
              (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) * R.ofQ (Q.abs (r.y2 - r.y1))) +
            ((R.abs (R.ofQ r.y2 + -R.ofQ r.y2) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) + R.abs (R.ofQ r.y1 + -R.ofQ r.y2) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)))) +
              (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) * R.ofQ (Q.abs (r.y2 - r.y1))))) + (R.integral (lftTheta_uc (rHalf_bd hM h4M hx2) q5_le_q3 hkG heG hZy M) hM.y1 hM.y2 + R.integral (lftTheta_uc (rHalf_bd hM h4M hx2) q5_le_q3 hkG heG hZy M) hM.y1 hM.y2) + (R.ofQ r.y2 + -R.ofQ r.y1) * (R.piHalf + R.piHalf) + -(R.ofQ 2 * R.pi * sumH (R.ofQ r.y2) zs nz))
      (R.ofQ (ofInt (Nf + 1)) * ((R.ofQ r.y2 + -R.ofQ r.y1) * R.pi))),
    ∃ N : Int, Eqv (xiCount (rLow_bd hM hy0) (cXW k (4 ^ Nx - 1) (GLA (M + M)) e)) (c2pi * ofR (R.ofQ (ofInt N))) ∧ N ≤ Nf := by
  intro r M hM hM1 hx hx1 hx2 h4M hy0 k h14 hk Nx e hN h1x hky he3 hZ1 hZ2 he hZx hσ n hn hσn Ba Bb Bc ha0 hb0 hc K hxK hy2 kG eG hkG heG hZy h17 h17M Bb2 hb2 hbB2 hyS1 hyS2 x0 y0 Kq A MB B0 hxq hyq hin nz hMB zs h0s hap nt hnz Nf hcrit
  obtain ⟨l1, l2, l3⟩ := xi_low_wide hM hx hx1 h1x hN hy0 hky hk he3 hZ1 hZ2
  exact turing_certify_dec_num hh11 hhH1 hl1 hNB hh12 hhH2 hl2 hNT hM hM1 hx hx1 hx2 h4M hy0 l1 l2 l3 h14 hk he hZx hσ hn hσn
    ha0 hb0 hc hxK hy2 hkG heG hZy h17 h17M hb2 hbB2 hyS1 hyS2 hxq hyq hin (A := A) nz hMB zs h0s hap hnz Nf hcrit

end Cx

end TDLean.Constructive
