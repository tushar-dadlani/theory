/-
  TDLean.PureReal.CXiLowWide308 -- **H336: `|ξ| ≥ 1/(c+1)` on the boundary of a wide Turing rectangle, with no axioms at all** (the parts of `TDLean.Constructive.CxXiLowWide` the
  height-308 chain uses).

  Guards: `TDLean/Audit/PureRealWave436.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CCount515308
import TDLean.PureReal.CCountLog308
import TDLean.PureReal.CTuringNum308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

set_option linter.unusedSimpArgs false

namespace C


/-! ## `‖e^{−w log π}‖ ≥ 4^{−N}` for `0 ≤ Re w ≤ N` -/

theorem qinvN_nonneg (n : Nat) (h : 0 < n) : Q.Le 0 (qinvN n h) := by
  show Z.Le (0 * Z.ofNat n) (1 * 1)
  exact Z.le_respects (show Z.Eqv 0 (0 * Z.ofNat n) by pring) (show Z.Eqv 1 (1 * 1) by pring) (by decide)

/-- `exp (Re w) ≤ ‖e^w‖` (from `TDLean.Constructive.CxLogF2`). -/
theorem exp_re_le_norm (w : C) : R.Le (R.exp w.re) (n1 (cexp w)) := by
  have hc : R.Le (R.cos w.im * R.cos w.im) (R.abs (R.cos w.im)) :=
    R.le_trans (R.le_abs_self' _) (R.le_of_eqv_of_le (R.abs_mul_eqv (R.cos w.im) (R.cos w.im))
      (R.le_trans (R.mul_le_mul_left (R.abs_nonneg (R.cos w.im)) (R.abs_cos_le_one w.im))
        (R.le_of_eqv (RE.eqvQ [R.abs (R.cos w.im)] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) (by decide +kernel)))))
  have hs : R.Le (R.sin w.im * R.sin w.im) (R.abs (R.sin w.im)) :=
    R.le_trans (R.le_abs_self' _) (R.le_of_eqv_of_le (R.abs_mul_eqv (R.sin w.im) (R.sin w.im))
      (R.le_trans (R.mul_le_mul_left (R.abs_nonneg (R.sin w.im)) (R.abs_sin_le_one w.im))
        (R.le_of_eqv (RE.eqvQ [R.abs (R.sin w.im)] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) (by decide +kernel)))))
  have h1 : R.Le (R.ofQ 1) (R.abs (R.cos w.im) + R.abs (R.sin w.im)) :=
    R.le_of_eqv_of_le (R.eqv_symm (R.cos_sq_add_sin_sq w.im)) (R.add_le_add hc hs)
  have hr : R.Eqv (n1 (rot w.im)) (R.abs (R.cos w.im) + R.abs (R.sin w.im)) := R.eqv_refl _
  have e : R.Eqv (n1 (cexp w)) (R.abs (R.exp w.re) * n1 (rot w.im)) := norm_ofR_mulE (R.exp w.re) (rot w.im)
  have e1 : R.Eqv (R.exp w.re) (R.exp w.re * R.ofQ 1) :=
    RE.eqvQ [R.exp w.re] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) (by decide +kernel)
  exact R.le_trans (R.le_of_eqv e1) (R.le_trans (R.mul_le_mul_left (R.exp_nonneg w.re) h1)
    (R.le_of_eqv (R.eqv_symm (R.eqv_trans e (R.mul_respects (R.abs_of_nonneg' (R.exp_nonneg w.re)) hr)))))

/-- `a < b` with an explicit margin (local copy of `ltQ`). -/
def ltQX {a b : Q} (n : Nat) (h : Q.Lt (a + (invSucc n + invSucc n)) b) : R.Lt (R.ofQ a) (R.ofQ b) := ⟨n, h⟩

theorem pw_quarter_ge {y : R} (hy : R.Le (R.ofQ (invSucc 3)) y) :
    ∀ N, R.Le (R.ofQ (qinvN (4 ^ N) (Nat.pow_pos (n := N) (by decide : 0 < 4)))) (R.pw y N)
  | 0 => R.ofQ_le (by decide)
  | N + 1 => by
    have ih := pw_quarter_ge hy N
    have h0 : R.Le (R.ofQ 0) (R.ofQ (qinvN (4 ^ N) (Nat.pow_pos (n := N) (by decide : 0 < 4)))) :=
      R.ofQ_le (qinvN_nonneg _ _)
    refine R.le_trans (R.le_of_eqv ?_) (rmul_le2 ih hy (R.le_trans h0 ih) (R.ofQ_le (Q.invSucc_nonneg 3)))
    refine R.eqv_trans (R.ofQ_eqv ?_) (R.eqv_symm (R.ofQ_mulE _ _))
    show Z.Eqv ((1 * 1) * Z.ofNat (4 ^ N * 4)) (1 * (Z.ofNat (4 ^ N) * Z.ofNat (3 + 1)))
    generalize 4 ^ N = a; pring

theorem expE_lowN {w : C} {N : Nat} (h0 : R.Le (R.ofQ 0) w.re) (h1 : R.Le w.re (R.ofQ (qn N))) :
    R.Le (R.ofQ (invSucc (4 ^ N - 1))) (n1 (cexp (-(w * ofR R.lpi)))) := by
  have hq : Q.Eqv (invSucc (4 ^ N - 1)) (qinvN (4 ^ N) (Nat.pow_pos (n := N) (by decide : 0 < 4))) := by
    have : 4 ^ N - 1 + 1 = 4 ^ N := gfl_sub_add (Nat.pow_pos (n := N) (by decide : 0 < 4))
    show Z.Eqv (1 * Z.ofNat (4 ^ N)) (1 * Z.ofNat (4 ^ N - 1 + 1))
    rw [this]; exact Z.eqv_refl _
  have hb : R.Le (R.ofQ (invSucc 3)) (R.exp (-R.ofQ lpiB)) :=
    R.le_trans (R.ofQ_le (by decide +kernel)) (negLo_spec (by decide +kernel))
  have hp := R.le_trans (pw_quarter_ge hb N) (R.le_of_eqv (R.eqv_symm (R.exp_neg_mq_mul (R.ofQ lpiB) N)))
  have hre : R.Eqv (-(w * ofR R.lpi)).re (-(w.re * R.lpi)) :=
    RE.eqvQ [w.re, w.im, R.lpi] (e1 := .neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0)))))
      (e2 := .neg (.mul (.var 0) (.var 2))) (by decide +kernel)
  have hm : R.Le (w.re * R.lpi) (R.ofQ (qn N) * R.ofQ lpiB) :=
    rmul_le2 h1 lpi_le_B (R.le_trans h0 h1) R.lpi_nonneg
  exact R.le_trans (R.le_of_eqv (R.ofQ_eqv hq)) (R.le_trans hp (R.le_trans (R.exp_mono (R.neg_le_neg hm))
    (R.le_trans (R.le_of_eqv (R.exp_respects (R.eqv_symm hre))) (exp_re_le_norm _))))

/-! ## The constant -/

/-- `16·4·(k+1)(m+1)(G+1)(e+1)`. -/
abbrev cXW (k m G e : Nat) : Nat := 16 * (4 * ((k + 1) * ((m + 1) * ((G + 1) * (e + 1)))))

/-- `xi_low` with the constants `k ≤ K`, `e₃ ≤ E` enlarged. -/
theorem xi_low_W {S e3 S3 k m K E : Nat} {w : C} (hw : FD 3 S k w)
    (hζ : LD e3 S3 (zetaC 3 (S + S) (w + w) (FD_cdom hw).1.1 (FD_cdom hw).1.2 ⟨k, (FD_cdom hw).2⟩))
    (hE : R.Le (R.ofQ (invSucc m)) (n1 (cexp (-(w * ofR R.lpi))))) (hk : k ≤ K) (he : e3 ≤ E) :
    R.Le (R.ofQ (invSucc (cXW K m (GLA S) E))) (n1 (Xi w)) := by
  have hEq : Q.Eqv (invSucc 15 * (invSucc 3 * (invSucc k * (invSucc m * (invSucc (GLA S) * invSucc e3)))))
      (xiLowC k m (GLA S) e3) := by
    show Q.Eqv (invSucc 15 * (invSucc 3 * (invSucc k * (invSucc m * (invSucc (GLA S) * invSucc e3)))))
      (invSucc 1 * ((invSucc 1 * (2 * (invSucc 1 * (invSucc 3 * invSucc k)))) *
        (invSucc 1 * ((invSucc 1 * (invSucc m * invSucc (GLA S))) * invSucc e3))))
    generalize invSucc k = a; generalize invSucc m = b; generalize invSucc (GLA S) = c; generalize invSucc e3 = d; pring
  refine R.le_trans (R.ofQ_le (Q.le_trans (invSucc_prod_le ?_) (Q.le_of_eqv hEq))) (xi_low hw hζ hE)
  have h1 : (k + 1) * ((m + 1) * ((GLA S + 1) * (e3 + 1))) ≤ (K + 1) * ((m + 1) * ((GLA S + 1) * (E + 1))) :=
    Nat.mul_le_mul (Nat.succ_le_succ hk) (Nat.mul_le_mul_left (m + 1) (Nat.mul_le_mul_left (GLA S + 1) (Nat.succ_le_succ he)))
  have h2 := Nat.mul_le_mul_left 16 (Nat.mul_le_mul_left 4 h1)
  exact Nat.le_trans h2 (Nat.le_succ _)

/-! ## The right and left edges -/

theorem half_sub_x1 {x1 x2 : Q} (hx : Q.Eqv (x1 + x2) (invSucc 1)) : Q.Eqv (invSucc 1 + -x1) x2 :=
  Q.eqv_trans' (Q.add_respects (Q.eqv_symm' hx) (Q.eqv_refl' _)) (by generalize x1 = a; generalize x2 = b; pring)

/-- **`|ξ| ≥ 1/(c+1)` on the right edge** `Re w = x₂ ≥ 1`. -/
theorem right_lowW {r : Rct} {M N k e : Nat} (hM : r.Bd M) (h1 : Q.Le 1 r.x2) (hN : Q.Le r.x2 (qn N))
    (hk : Q.Le (invSucc k) (r.x2 + -invSucc 1)) (he : 3 ≤ e) (t : R) :
    R.Le (R.ofQ (invSucc (cXW k (4 ^ N - 1) (GLA (M + M)) e))) (n1 (Xi (vp r.x2 r.y1 r.y2 t))) := by
  have h14 : Q.Le (invSucc 3) r.x2 := Q.le_trans (by decide) h1
  have fd := vpc_FD hM hM.x2 h14 hk t
  have C := FD_cdom fd
  have h2 : R.Le (R.ofQ (qn 2)) (vp r.x2 r.y1 r.y2 t + vp r.x2 r.y1 r.y2 t).re :=
    R.le_trans (R.le_trans (R.ofQ_le (by decide : Q.Le (qn 2) (1 + 1))) (R.ofQ_le (Q.add_le_add h1 h1)))
      (R.le_of_eqv (R.eqv_symm R.ofQ_add))
  exact xi_low_W fd ⟨zeta_re_ge2 C h2, zetaC_n1_le C⟩
    (expE_lowN (w := vp r.x2 r.y1 r.y2 t) (R.ofQ_le (Q.le_trans (by decide) h1)) (R.ofQ_le hN)) (Nat.le_refl _) he

theorem left_reflW {r : Rct} (hx : Q.Eqv (r.x1 + r.x2) (invSucc 1)) (t : R) :
    Eqv (hf + -vp r.x1 r.y1 r.y2 t) (conj (vp r.x2 r.y1 r.y2 t)) :=
  ⟨RE.eqv [] (e1 := .add (.const (invSucc 1)) (.neg (.const r.x1))) (e2 := .const r.x2)
    fun v => half_sub_x1 hx,
   RE.eqvQ [R.clampQ r.y1 r.y2 t] (e1 := .add (.const 0) (.neg (.var 0))) (e2 := .neg (.var 0)) (by decide +kernel)⟩

/-- **The left edge**, by `|ξ(½ − w̄)| = |ξ(w)|`. -/
theorem left_lowW {r : Rct} {M N k e : Nat} (hM : r.Bd M) (hx : Q.Eqv (r.x1 + r.x2) (invSucc 1)) (h1 : Q.Le 1 r.x2)
    (hN : Q.Le r.x2 (qn N)) (hk : Q.Le (invSucc k) (r.x2 + -invSucc 1)) (he : 3 ≤ e) (t : R) :
    R.Le (R.ofQ (invSucc (cXW k (4 ^ N - 1) (GLA (M + M)) e))) (n1 (Xi (vp r.x1 r.y1 r.y2 t))) :=
  R.le_of_le_of_eqv (right_lowW hM h1 hN hk he t) (R.eqv_trans (R.eqv_symm (n1_conj _)) (R.eqv_trans
    (n1_respects (cj_Xi _)) (R.eqv_trans (n1_respects (Xi_respects (eqv_symm (left_reflW hx t))))
      (n1_respects (Xi_symm _)))))

/-! ## A horizontal side at height `y > 0` -/

/-- The numeric input at height `2y`: `Re ζ(σ + 2iy) ≥ 1/(e+1)` for `σ ∈ [½, 33/16]`, in the form of
  `re_zeta_seg_200`. -/
abbrev ZReNum (y : Q) (e : Nat) : Prop :=
  ∀ {x : R}, R.Le (R.ofQ (invSucc 1)) x → R.Le x (R.ofQ (Q.frac 33 15)) → ∀ {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (y + y)⟩) (hS : R.Le (n1 ⟨x, R.ofQ (y + y)⟩) (R.ofQ (qn S)))
    (a : Apart ⟨x, R.ofQ (y + y)⟩ (ofR (R.ofQ 1))), R.Le (R.ofQ (invSucc e)) (zetaC j S ⟨x, R.ofQ (y + y)⟩ hs hS a).re

/-- `|ξ(x + iy)| ≥ 1/(c+1)` for `1/4 ≤ x ≤ x₂`: numerically below `Re 2w = 33/16`, by `Re ζ ≥ 1/4` above `2`. -/
theorem top_lowW_pt {r : Rct} {M N k e : Nat} (hM : r.Bd M) (h1 : Q.Le 1 r.x2) (hN : Q.Le r.x2 (qn N))
    {y : Q} (hyM : Q.Le (Q.abs y) (qn M)) (hky : Q.Le (invSucc k) (Q.abs y)) (he : 3 ≤ e) (hZ : ZReNum y e)
    {x : R} (hx1 : R.Le (R.ofQ (invSucc 3)) x) (hx2 : R.Le x (R.ofQ r.x2)) :
    R.Le (R.ofQ (invSucc (cXW k (4 ^ N - 1) (GLA (M + M)) e))) (n1 (Xi ⟨x, R.ofQ y⟩)) := by
  have h14 : Q.Le (invSucc 3) r.x2 := Q.le_trans (by decide) h1
  have hc : Q.Le (Q.abs (invSucc 3)) (qn M) := Q.le_trans (by decide) (Q.le_trans h14 (Q.le_trans (Q.le_abs_self _) hM.x2))
  have fd := hpc_FD hM hyM hky hc h14 x
  have C := FD_cdom fd
  have hcl : R.Eqv (R.clampQ (invSucc 3) r.x2 x) x := R.clampQ_eqv hx1 hx2
  have hE := expE_lowN (w := hp y (invSucc 3) r.x2 x) (N := N) (R.le_trans (R.ofQ_le (by decide)) (R.clampQ_lo _ _ _))
    (R.le_trans (R.clampQ_hi h14 _) (R.ofQ_le hN))
  have hζ : R.Le (R.ofQ (invSucc e))
      (zetaC (2 * 1 + 1) (M + M + (M + M)) (hp y (invSucc 3) r.x2 x + hp y (invSucc 3) r.x2 x) C.1.1 C.1.2 ⟨k, C.2⟩).re := by
    rcases (ltQX (a := 1) (b := Q.frac 33 31) 127 (by decide)).cotrans x with hA | hB
    · have h2 : R.Le (R.ofQ (qn 2)) (hp y (invSucc 3) r.x2 x + hp y (invSucc 3) r.x2 x).re :=
        R.le_trans (R.le_of_eqv (R.eqv_symm (R.eqv_trans R.ofQ_add (R.ofQ_eqv (by decide)))))
          (R.le_trans (R.add_le_add (R.le_of_lt hA) (R.le_of_lt hA)) (R.le_of_eqv (R.add_respects (R.eqv_symm hcl) (R.eqv_symm hcl))))
      exact R.le_trans (R.ofQ_le (Q.invSucc_anti he)) (zeta_re_ge2 C h2)
    · have ee : Eqv (hp y (invSucc 3) r.x2 x + hp y (invSucc 3) r.x2 x)
          ⟨R.clampQ (invSucc 3) r.x2 x + R.clampQ (invSucc 3) r.x2 x, R.ofQ (y + y)⟩ :=
        ⟨R.eqv_refl _, R.eqv_symm R.ofQ_add⟩
      have C' := CDom_respects ee C
      have hs1 : R.Le (R.ofQ (invSucc 1)) (R.clampQ (invSucc 3) r.x2 x + R.clampQ (invSucc 3) r.x2 x) :=
        R.le_trans (R.le_of_eqv (R.eqv_symm (R.eqv_trans R.ofQ_add (R.ofQ_eqv (by decide)))))
          (R.add_le_add (R.clampQ_lo _ _ _) (R.clampQ_lo _ _ _))
      have hs2 : R.Le (R.clampQ (invSucc 3) r.x2 x + R.clampQ (invSucc 3) r.x2 x) (R.ofQ (Q.frac 33 15)) :=
        R.le_trans (R.add_le_add (R.le_of_eqv hcl) (R.le_of_eqv hcl)) (R.le_trans (R.add_le_add (R.le_of_lt hB)
          (R.le_of_lt hB)) (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (by decide)))))
      exact R.le_of_le_of_eqv (hZ hs1 hs2 C'.1.1 C'.1.2 ⟨k, C'.2⟩) (zetaC_strip _ _ _ _ _ _ (eqv_symm ee)).1
  exact R.le_of_le_of_eqv (xi_low_W fd ⟨hζ, zetaC_n1_le C⟩ hE (Nat.le_refl _) (Nat.le_refl _))
    (n1_respects (Xi_respects ⟨hcl, R.eqv_refl _⟩))

theorem ballW {r : Rct} {M : Nat} (hM : r.Bd M) {y : Q} (hyM : Q.Le (Q.abs y) (qn M)) {x : R}
    (h1 : R.Le (R.ofQ r.x1) x) (h2 : R.Le x (R.ofQ r.x2)) : Ball (M + M) (⟨x, R.ofQ y⟩ : C) := by
  change R.Le (R.abs x + R.abs (R.ofQ y)) (R.ofQ (qn (M + M)))
  have hx : R.Le (R.abs x) (R.ofQ (qn M)) := R.abs_le_of_both' (R.le_trans h2 (R.ofQ_le (Q.le_trans (Q.le_abs_self _) hM.x2)))
    (R.le_trans (R.neg_le_neg h1) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const r.x1))
      (e2 := .const (-r.x1)) fun v => Q.eqv_refl' _))
      (R.ofQ_le (Q.le_trans (Q.le_abs_self _) (Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_neg r.x1)) hM.x1)))))
  exact R.le_trans (R.add_le_add hx (R.le_trans (R.le_of_eqv (R.abs_ofQ_eqv _)) (R.ofQ_le hyM)))
    (R.le_of_eqv (mq_addR _ _))

/-- **`|ξ| ≥ 1/(c+1)` on a whole horizontal side** `[½ − x₂, x₂] + iy`: directly on `[1/4, x₂]`, by reflection on
  `[½ − x₂, 1/4]`, glued through the modulus of continuity of `ξ` (as `top_low_all200`). -/
theorem top_lowW {r : Rct} {M N k e : Nat} (hM : r.Bd M) (hx : Q.Eqv (r.x1 + r.x2) (invSucc 1))
    (hx1 : Q.Lt r.x1 (invSucc 3)) (h1x : Q.Le 1 r.x2) (hN : Q.Le r.x2 (qn N))
    {y : Q} (hyM : Q.Le (Q.abs y) (qn M)) (hky : Q.Le (invSucc k) (Q.abs y)) (he : 3 ≤ e) (hZ : ZReNum y e)
    {x : R} (h1 : R.Le (R.ofQ r.x1) x) (h2 : R.Le x (R.ofQ r.x2)) :
    R.Le (R.ofQ (invSucc (cXW k (4 ^ N - 1) (GLA (M + M)) e))) (n1 (Xi ⟨x, R.ofQ y⟩)) := by
  have h14 : Q.Le (invSucc 3) r.x2 := Q.le_trans (by decide) h1x
  refine R.le_of_le_add_small (c := 1) fun n => ?_
  obtain ⟨w, hw⟩ : ∃ w : Nat, ∀ z z' : C, Ball (M + M) z → Ball (M + M) z' → R.Le (n1 (z + -z')) (R.ofQ (invSucc w)) →
      R.Le (n1 (Xi z + -Xi z')) (R.ofQ (invSucc n)) := ⟨_, Xi_ucs (M + M) n⟩
  -- the gap: `a = 1/4 − δ`, `δ = 1/(2w+2)`, `2δ = 1/(w+1)`
  have hlt : Q.Lt ((invSucc 3 + -invSucc (2 * w + 1)) + (invSucc (4 * w + 4) + invSucc (4 * w + 4))) (invSucc 3) :=
    Q.lt_of_lt_of_le (Q.lt_of_le_of_lt (Q.le_of_eqv (show Q.Eqv ((invSucc 3 + -invSucc (2 * w + 1)) +
        (invSucc (4 * w + 4) + invSucc (4 * w + 4))) ((invSucc (4 * w + 4) + invSucc (4 * w + 4)) +
        (invSucc 3 + -invSucc (2 * w + 1))) by
          generalize invSucc (4 * w + 4) = a; generalize invSucc (2 * w + 1) = b; pring))
        (Q.add_lt_add_of_lt_of_le (two_invSucc_lt w) (Q.le_refl (invSucc 3 + -invSucc (2 * w + 1)))))
      (Q.le_of_eqv (show Q.Eqv (invSucc (2 * w + 1) + (invSucc 3 + -invSucc (2 * w + 1))) (invSucc 3) by
        generalize invSucc (2 * w + 1) = b; pring))
  rcases (ltQX (a := invSucc 3 + -invSucc (2 * w + 1)) (b := invSucc 3) (4 * w + 4) hlt).cotrans x with hA | hB
  · -- `x > 1/4 − δ`: compare with `x' = clamp x ∈ [1/4, 1]`, `|x − x'| ≤ 2δ = 1/(w+1)`
    have hx' : R.Eqv (R.clampQ (invSucc 3) r.x2 x) (R.clampLo (invSucc 3) x) := R.clampLo_respects _ (R.clampHi_eqv h2)
    have hxd : R.Le (R.ofQ (invSucc 3)) (x + R.ofQ (invSucc (2 * w + 1))) :=
      R.le_trans (R.le_of_eqv (R.eqv_trans (R.ofQ_eqv (show
        Q.Eqv (invSucc 3) ((invSucc 3 + -invSucc (2 * w + 1)) + invSucc (2 * w + 1)) by generalize invSucc (2 * w + 1) = b; pring))
          (R.eqv_symm R.ofQ_add)))
        (R.add_le_add (R.le_of_lt hA) (R.le_refl _))
    have hcl := R.clamp_eqv hxd
    have hlip := R.clampLo_lip (invSucc 3) x (x + R.ofQ (invSucc (2 * w + 1)))
    have hδ : R.Eqv (R.abs (x + -(x + R.ofQ (invSucc (2 * w + 1))))) (R.ofQ (invSucc (2 * w + 1))) :=
      R.eqv_trans (R.abs_respects (RE.eqvQ [x, R.ofQ (invSucc (2 * w + 1))] (e1 := .add (.var 0) (.neg (.add (.var 0) (.var 1))))
        (e2 := .neg (.var 1)) (by decide +kernel))) (R.eqv_trans (R.abs_neg_eqv _) (R.eqv_trans (R.abs_ofQ_eqv _)
        (R.ofQ_eqv (Q.abs_of_nonneg (Q.invSucc_nonneg _)))))
    have hdist : R.Le (R.abs (x + -R.clampQ (invSucc 3) r.x2 x)) (R.ofQ (invSucc w)) := by
      refine R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqvQ [x, R.clampQ (invSucc 3) r.x2 x, x + R.ofQ (invSucc (2 * w + 1))]
        (e1 := .add (.var 0) (.neg (.var 1))) (e2 := .add (.add (.var 0) (.neg (.var 2))) (.add (.var 2) (.neg (.var 1))))
        (by decide +kernel)))) (R.le_trans (R.abs_add_le _ _) ?_)
      refine R.le_trans (R.add_le_add (R.le_of_eqv hδ) (R.le_trans (R.le_of_eqv (R.abs_respects (R.add_respects
        (R.eqv_symm hcl) (R.neg_respects hx')))) (R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv
        [R.clampLo (invSucc 3) (x + R.ofQ (invSucc (2 * w + 1))), R.clampLo (invSucc 3) x]
        (e1 := .add (.var 0) (.neg (.var 1))) (e2 := .neg (.add (.var 1) (.neg (.var 0)))) fun v => by
          show Q.Eqv (v 0 + -v 1) (-(v 1 + -v 0)); generalize v 0 = a; generalize v 1 = b; pring)))
        (R.le_trans (R.le_of_eqv (R.abs_neg_eqv _)) (R.le_trans hlip (R.le_of_eqv hδ)))))) ?_
      exact R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (Q.invSucc_double w)))
    have hz' := top_lowW_pt hM h1x hN hyM hky he hZ (R.clampQ_lo _ _ x) (R.clampQ_hi h14 x)
    have hnear : R.Le (n1 ((⟨x, R.ofQ y⟩ : C) + -⟨R.clampQ (invSucc 3) r.x2 x, R.ofQ y⟩))
        (R.ofQ (invSucc w)) := by
      change R.Le (R.abs (x + -R.clampQ (invSucc 3) r.x2 x) + R.abs (R.ofQ y + -R.ofQ y)) _
      refine R.le_trans (R.add_le_add hdist (R.le_of_eqv (R.eqv_trans (R.abs_respects (RE.eqvQ [R.ofQ y]
        (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0) (by decide +kernel))) (R.eqv_trans (R.abs_ofQ_eqv _)
        (R.ofQ_eqv (by decide : Q.Eqv (Q.abs 0) 0)))))) (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (show Q.Eqv (invSucc w + 0) (invSucc w) by generalize invSucc w = a; pring))))
    have hU := hw _ _ (ballW hM hyM h1 h2) (ballW hM hyM (R.le_trans (R.ofQ_le (C.Q.le_of_lt' hx1)) (R.clampQ_lo _ _ x))
      (R.clampQ_hi h14 x)) hnear
    -- `|ξ(x')| ≤ |ξ(x)| + |ξ(x) − ξ(x')|`
    refine R.le_trans hz' (R.le_trans (R.le_of_eqv (n1_respects (subback_alg _ (Xi ⟨x, R.ofQ y⟩))))
      (R.le_trans (n1_add_le _ _) (R.add_le_add (R.le_refl _) (R.le_trans (R.le_of_eqv (n1_sub_comm _ _))
        (R.le_trans hU (R.ofQ_le (Q.le_of_eqv (show Q.Eqv (invSucc n) (qn 1 * invSucc n) by
          generalize invSucc n = a; pring))))))))
  · -- `x < 1/4`: reflect to `½ − x ∈ [1/4, 1]`
    have h1' : R.Le (R.ofQ (invSucc 3)) (R.ofQ (invSucc 1) + -x) :=
      R.le_trans (R.le_of_eqv (RE.eqvQ [] (e1 := .const (invSucc 3)) (e2 := .add (.const (invSucc 1)) (.neg (.const (invSucc 3))))
        (by decide +kernel))) (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.le_of_lt hB)))
    have h2' : R.Le (R.ofQ (invSucc 1) + -x) (R.ofQ r.x2) :=
      R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg h1)) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const (invSucc 1)) (.neg (.const r.x1))) (e2 := .const r.x2) fun v => half_sub_x1 hx))
    exact R.le_trans (R.le_of_le_of_eqv (top_lowW_pt hM h1x hN hyM hky he hZ h1' h2') (R.eqv_symm (xi_refl_norm x (R.ofQ y))))
      (R.le_trans (R.le_of_eqv (RE.eqvQ [n1 (Xi ⟨x, R.ofQ y⟩)] (e1 := .var 0) (e2 := .add (.var 0) (.const 0))
        (by decide +kernel))) (R.add_le_add (R.le_refl _) (R.ofQ_le (Q.mul_nonneg (Q.ofNat_nonneg _) (Q.invSucc_nonneg _)))))


/-! ## The three boundary hypotheses of Turing's criterion -/

theorem rLow_bdW {r : Rct} {M : Nat} (hM : r.Bd M) (hy0 : Q.Lt 0 r.y1) : (rLow r hy0).Bd M :=
  ⟨hM.x1, hM.x2, Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_neg r.y1)) hM.y1, hM.y1⟩

/-- The right edge below the rectangle, `Re w = x₂`, `0 ≤ Im w ≤ y₁`. -/
abbrev rRgt0 (r : Rct) (hy0 : Q.Lt 0 r.y1) : Rct := ⟨r.x1, r.x2, 0, r.y1, r.hx, hy0⟩

theorem rRgt0_bd {r : Rct} {M : Nat} (hM : r.Bd M) (hy0 : Q.Lt 0 r.y1) : (rRgt0 r hy0).Bd M :=
  ⟨hM.x1, hM.x2, Q.le_trans (by decide : Q.Le (Q.abs 0) 0) (Q.le_trans (Q.abs_nonneg r.y1) hM.y1), hM.y1⟩

/-- **`|ξ| ≥ 1/(c+1)` on `∂r`, on `∂(rLow r)` and on the right edge from `0` to `y₁`**, for
  `r = [½ − x₂, x₂] × [y₁, y₂]` with `1 ≤ x₂ ≤ N`, from the numeric `Re ζ(σ + 2iyᵢ) ≥ 1/(e+1)` on
  `σ ∈ [½, 33/16]` at the two heights. These are `hlow`, `hlowl`, `hlowR` of `turing_certify_dec_num`. -/
theorem xi_low_wide {r : Rct} {M N k e : Nat} (hM : r.Bd M) (hx : Q.Eqv (r.x1 + r.x2) (invSucc 1))
    (hx1 : Q.Lt r.x1 (invSucc 3)) (h1x : Q.Le 1 r.x2) (hN : Q.Le r.x2 (qn N)) (hy0 : Q.Lt 0 r.y1)
    (hky : Q.Le (invSucc k) r.y1) (hkx : Q.Le (invSucc k) (r.x2 + -invSucc 1)) (he : 3 ≤ e)
    (hZ1 : ZReNum r.y1 e) (hZ2 : ZReNum r.y2 e) :
    BdLowF r Xi (cXW k (4 ^ N - 1) (GLA (M + M)) e) ∧ BdLowF (rLow r hy0) Xi (cXW k (4 ^ N - 1) (GLA (M + M)) e) ∧
      ∀ t, R.Le (R.ofQ (invSucc (cXW k (4 ^ N - 1) (GLA (M + M)) e))) (n1 (Xi (vp r.x2 0 r.y1 t))) := by
  have hk1 : Q.Le (invSucc k) (Q.abs r.y1) := Q.le_trans hky (Q.le_abs_self _)
  have hk2 : Q.Le (invSucc k) (Q.abs r.y2) := Q.le_trans hky (Q.le_trans (Q.le_of_lt' r.hy) (Q.le_abs_self _))
  have T1 : ∀ t, R.Le (R.ofQ (invSucc (cXW k (4 ^ N - 1) (GLA (M + M)) e))) (n1 (Xi (hp r.y1 r.x1 r.x2 t))) :=
    fun t => top_lowW hM hx hx1 h1x hN hM.y1 hk1 he hZ1 (R.clampQ_lo _ _ t) (R.clampQ_hi (Q.le_of_lt' r.hx) t)
  have T2 : ∀ t, R.Le (R.ofQ (invSucc (cXW k (4 ^ N - 1) (GLA (M + M)) e))) (n1 (Xi (hp r.y2 r.x1 r.x2 t))) :=
    fun t => top_lowW hM hx hx1 h1x hN hM.y2 hk2 he hZ2 (R.clampQ_lo _ _ t) (R.clampQ_hi (Q.le_of_lt' r.hx) t)
  have hL := rLow_bdW hM hy0
  refine ⟨fun t => ⟨T1 t, T2 t, left_lowW hM hx h1x hN hkx he t, right_lowW hM h1x hN hkx he t⟩,
    fun t => ⟨?_, T1 t, left_lowW hL hx h1x hN hkx he t, right_lowW hL h1x hN hkx he t⟩,
    fun t => right_lowW (rRgt0_bd hM hy0) h1x hN hkx he t⟩
  exact R.le_of_le_of_eqv (T1 t) (R.eqv_symm (R.eqv_trans (n1_respects (Xi_respects (hp_conj r.y1 r.x1 r.x2 t)))
    (R.eqv_trans (n1_respects (eqv_symm (cj_Xi _))) (n1_conj _))))

end C

end TDLean.PureReal
