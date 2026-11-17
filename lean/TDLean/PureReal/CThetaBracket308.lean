/-
  TDLean.PureReal.CThetaBracket308 -- **H388: a two-sided bracket for the truncated supremum `Θ_T`, with no axioms at all** (the parts of `TDLean.Constructive.CxThetaBracket` the
  height-308 chain uses).

  Guards: `TDLean/Audit/PureRealWaveW488.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CHardyZ
import TDLean.PureReal.CXi15Zero
import TDLean.PureReal.CPoly
import TDLean.PureReal.CXiData
import TDLean.PureReal.CGamAll308
import TDLean.PureReal.CGamLow
import TDLean.PureReal.CStripH
import TDLean.PureReal.CFE3
import TDLean.PureReal.CZetaApart308

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)


namespace C

/-- **The truncated lower cut**: some zero of `ξ` with `|Im w| ≤ T` (`|Im s| ≤ 2T`) lies to the right of `q`. -/
def ZCutT (T : Nat) (q : Q) : Prop :=
  ∃ w : C, Eqv (Xi w) (ofR (R.ofQ 0)) ∧ R.Le (R.abs w.im) (R.ofQ (qn T)) ∧ ∃ k : Nat, R.Le (R.ofQ (q + invSucc k)) w.re

/-! ## Local helpers (re-proved here: the pure modules holding them cannot be imported together with `CRH15`) -/

theorem tb_le_of_sq_le_pos {x y : R} (hy : R.PosBound y) (hx : R.Le (R.ofQ 0) x) (h : R.Le (x * x) (y * y)) : R.Le x y :=
  R.le_of_le_imp fun hyx => by
    have h1 : R.Le (y * x) (y * y) := R.le_trans (R.mul_le_mul_right_r hyx hx) h
    have hi := R.inv_nonneg hy
    have h2 := R.mul_le_mul_left hi h1
    have hm := R.mul_inv y hy
    have e1 : R.Eqv x (R.inv y hy * (y * x)) :=
      R.eqv_trans (RE.eqvQ [x] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0)) (by decide +kernel))
        (R.eqv_trans (R.mul_respects (R.eqv_symm hm) (R.eqv_refl _))
          (RE.eqvQ [y, R.inv y hy, x] (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 1) (.mul (.var 0) (.var 2)))
            (by decide +kernel)))
    have e2 : R.Eqv (R.inv y hy * (y * y)) y :=
      R.eqv_trans (RE.eqvQ [y, R.inv y hy] (e1 := .mul (.var 1) (.mul (.var 0) (.var 0))) (e2 := .mul (.mul (.var 0) (.var 1)) (.var 0))
        (by decide +kernel))
        (R.eqv_trans (R.mul_respects hm (R.eqv_refl _)) (RE.eqvQ [y] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) (by decide +kernel)))
    exact R.le_of_eqv_of_le e1 (R.le_of_le_of_eqv h2 e2)

theorem tb_le_of_sq_le_nn {x y : R} (hx : R.Le (R.ofQ 0) x) (hy : R.Le (R.ofQ 0) y) (h : R.Le (y * y) (x * x)) : R.Le y x := by
  refine R.le_of_le_add_small (c := 1) fun n => ?_
  have hε : R.Le (R.ofQ 0) (R.ofQ (qn 1 * invSucc n)) := R.ofQ_le (Q.mul_nonneg (Q.ofNat_nonneg 1) (Q.invSucc_nonneg n))
  have hpos : R.Le (R.ofQ (invSucc n)) (x + R.ofQ (qn 1 * invSucc n)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc n)) (e2 := .add (.const 0) (.const (qn 1 * invSucc n)))
      fun _ => show Q.Eqv (invSucc n) (0 + qn 1 * invSucc n) by generalize invSucc n = i; pring)) (R.add_le_add hx (R.le_refl _))
  refine tb_le_of_sq_le_pos (R.posBound_of_ge n hpos) hy (R.le_trans h ?_)
  generalize R.ofQ (qn 1 * invSucc n) = e at hε ⊢
  have e1 : R.Eqv (x * x) (x * x + R.ofQ 0) := RE.eqvQ [x * x] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) (by decide +kernel)
  have e2 : R.Eqv (x * x + (R.ofQ (qn 2) * x * e + e * e)) ((x + e) * (x + e)) :=
    RE.eqvQ [x, e] (e1 := .add (.mul (.var 0) (.var 0)) (.add (.mul (.mul (.const (qn 2)) (.var 0)) (.var 1)) (.mul (.var 1) (.var 1))))
      (e2 := .mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1))) (by decide +kernel)
  exact R.le_trans (R.le_of_eqv e1) (R.le_trans (R.add_le_add (R.le_refl _) (R.add_nonneg' (R.mul_nonneg (R.mul_nonneg
    (R.ofQ_le (Q.ofNat_nonneg 2)) hx) hε) (R.mul_nonneg hε hε))) (R.le_of_eqv e2))

theorem tb_normSq_nn (z : C) : R.Le (R.ofQ 0) (normSq z) :=
  R.le_trans (R.le_of_eqv (RE.eqvQ [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) (by decide +kernel)))
    (R.add_le_add (R.mul_self_nonneg _) (R.mul_self_nonneg _))

/-- **`‖ab‖ ≥ ½‖a‖‖b‖`** in the `ℓ¹` norm. -/
theorem tb_norm_mul_ge (a b : C) : R.Le (R.ofQ (invSucc 1) * (n1 a * n1 b)) (n1 (a * b)) := by
  refine tb_le_of_sq_le_nn (n1_nonneg _) (R.mul_nonneg (R.ofQ_le (Q.invSucc_nonneg 1)) (R.mul_nonneg (n1_nonneg _) (n1_nonneg _))) ?_
  refine R.le_trans ?_ (normSq_le_norm_sq _)
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm (normSq_mul a b)))
  have ha := norm_sq_le_two a
  have hb := norm_sq_le_two b
  have h2 := rmul_le2 ha hb (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg 2)) (tb_normSq_nn _)) (R.mul_nonneg (n1_nonneg _) (n1_nonneg _))
  have e1 : R.Eqv (R.ofQ (invSucc 1) * (n1 a * n1 b) * (R.ofQ (invSucc 1) * (n1 a * n1 b)))
      (R.ofQ (invSucc 3 * invSucc 0) * ((n1 a * n1 a) * (n1 b * n1 b))) :=
    RE.eqvQ [n1 a, n1 b] (e1 := .mul (.mul (.const (invSucc 1)) (.mul (.var 0) (.var 1))) (.mul (.const (invSucc 1)) (.mul (.var 0) (.var 1))))
      (e2 := .mul (.const (invSucc 3 * invSucc 0)) (.mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))) (by decide +kernel)
  have e2 : R.Eqv (R.ofQ (invSucc 3 * invSucc 0) * ((R.ofQ (qn 2) * normSq a) * (R.ofQ (qn 2) * normSq b))) (normSq a * normSq b) :=
    RE.eqvQ [normSq a, normSq b] (e1 := .mul (.const (invSucc 3 * invSucc 0)) (.mul (.mul (.const (qn 2)) (.var 0)) (.mul (.const (qn 2)) (.var 1))))
      (e2 := .mul (.var 0) (.var 1)) (by decide +kernel)
  exact R.le_trans (R.le_of_eqv e1) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.mul_nonneg (Q.invSucc_nonneg 3) (Q.invSucc_nonneg 0))) h2)
    (R.le_of_eqv e2))

theorem normSq_ge_half (z : C) : R.Le (R.ofQ (invSucc 1) * (n1 z * n1 z)) (normSq z) :=
  R.le_of_le_of_eqv (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg 1)) (norm_sq_le_two z))
    (RE.eqvQ [normSq z] (e1 := .mul (.const (invSucc 1)) (.mul (.const (qn 2)) (.var 0))) (e2 := .var 0) (by decide +kernel))

theorem le_norm_re {z : C} {q : Q} (h : R.Le (R.ofQ q) z.re) : R.Le (R.ofQ q) (n1 z) :=
  R.le_trans h (R.le_trans (R.le_abs_self' _) (abs_re_le z))

theorem tb_ofQ_mul2 (a b : Q) : R.Eqv (R.ofQ (a * b)) (R.ofQ a * R.ofQ b) := R.eqv_symm (R.ofQ_mulE a b)

theorem tb_invSucc_lt_half (ω : Nat) : Q.Lt (invSucc (4 * ω + 3)) (invSucc (2 * ω + 1)) :=
  invSucc_lt (Nat.lt_succ_of_le (Nat.le_trans (Nat.le_succ _)
    (Nat.add_le_add_right (Nat.mul_le_mul_right ω (by decide : 2 ≤ 4)) 2)))

/-- A strict rational inequality with room `2/(n+1)` gives `R.Lt` with the witness `n`. -/
def tb_ltQw {a b : Q} (n : Nat) (h : Q.Lt (a + (invSucc n + invSucc n)) b) : R.Lt (R.ofQ a) (R.ofQ b) := ⟨n, h⟩

theorem tb_dbl (n : Nat) : Q.Eqv (invSucc (2 * n + 1) + invSucc (2 * n + 1)) (invSucc n) := by pring

/-- `1/(2ω+2) < 1/(ω+1)` as reals, with the explicit witness. -/
def tb_ltQ_margin (ω : Nat) : R.Lt (R.ofQ (invSucc (2 * ω + 1))) (R.ofQ (invSucc ω)) :=
  tb_ltQw (2 * (4 * ω + 3) + 1) (Q.lt_of_le_of_lt (Q.le_of_eqv (Q.add_respects (Q.eqv_refl' _) (tb_dbl (4 * ω + 3))))
    (Q.lt_of_lt_of_le (Q.lt_of_le_of_lt (Q.le_of_eqv (Q.add_comm _ _))
      (Q.add_lt_add_of_lt_of_le (tb_invSucc_lt_half ω) (Q.le_refl (invSucc (2 * ω + 1)))))
      (Q.le_of_eqv (tb_dbl ω))))

/-! ## The lower side -/

/-- The first zero `ρ₁ = ¼ + i t₁/2` (in `w = s/2`), `t₁ = zeta15 ∈ [0, 15]`. -/
abbrev tbRho1 : C := wLine zeta15

/-- `ξ(ρ₁) = 0`, from `ζ(½ + i t₁) = 0` (`C.zeta_zero_15`) and `ξ = 2w(w − ½)·π^{−w}Γ(w)·ζ(2w)` (`C.Xi_strip`). -/
theorem tbRho1_zero : Eqv (Xi tbRho1) (ofR (R.ofQ 0)) :=
  eqv_trans (Xi_strip (wFD zeta15)) (eqv_trans (mul_respects (eqv_refl _) (eqv_trans
    (mul_respects (eqv_refl _) zeta_zero_15.1) (mul_zero_eqv _))) (mul_zero_eqv _))

theorem ctheta_re1  :
    Q.Eqv ((invSucc 1) * (qn 15)) (invSucc 1 * qn 15) := Q.eqv_refl' _

theorem tb_zc_lt (q : Q) (k : Nat) : Q.Lt q (q + invSucc k) :=
  Q.lt_of_le_of_lt (Q.le_of_eqv (show Q.Eqv q (0 + q) by generalize q = x; pring))
    (Q.lt_of_lt_of_le (Q.add_lt_add_of_lt_of_le (Q.invSucc_pos k) (Q.le_refl q))
      (Q.le_of_eqv (show Q.Eqv (invSucc k + q) (q + invSucc k) by generalize invSucc k = i; generalize q = x; pring)))

theorem rho15_im_le {T : Nat} (hT : 8 ≤ T) : R.Le (R.abs tbRho1.im) (R.ofQ (qn T)) := by
  have h0 := zeta_zero_15.2.2.1
  have h1 := zeta_zero_15.2.2.2
  have hn : R.Le (R.ofQ 0) (R.ofQ (invSucc 1) * zeta15) := R.mul_nonneg (R.ofQ_le (Q.invSucc_nonneg 1)) h0
  refine R.le_trans (R.le_of_eqv (R.abs_of_nonneg' hn)) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg 1)) h1) ?_)
  refine R.le_trans (R.le_of_eqv (R.ofQ_mulE _ _)) (R.ofQ_le ?_)
  exact Q.le_trans (by decide : Q.Le (invSucc 1 * qn 15) (qn 8)) (Q.ofZ_le (Z.ofNat_le hT))

/-- **The lower side**: `1/4 − 1/(k+1)` is in the truncated cut for `T ≥ 8`, by `ρ₁`. -/
theorem zcutT_quarter {T : Nat} (hT : 8 ≤ T) (k : Nat) : ZCutT T (invSucc 3 + -invSucc k) :=
  ⟨tbRho1, tbRho1_zero, rho15_im_le hT, k, R.ofQ_le (Q.le_of_eqv (show Q.Eqv ((invSucc 3 + -invSucc k) + invSucc k) (invSucc 3) by
    generalize invSucc k = i; pring))⟩

/-! ## The upper side -/

/-- `(s − 1)ζ(s) = 1 + (s − 1)η(s)`. -/
theorem tb_dzeta {j S : Nat} {s : C} (hs : ZStrip j s) (hS : R.Le (n1 s) (R.ofQ (qn S))) (a : Apart s (ofR (R.ofQ 1))) :
    Eqv ((s + -ofR (R.ofQ 1)) * zetaC j S s hs hS a) (ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) * eta j S s hs hS) :=
  eqv_trans (ldist_alg _ _ _) (add_respects (mul_invA _ a) (eqv_refl _))

/-- `2w(w − ½)·Z = w·((2w − 1)Z)`. -/
theorem tb_PZ (w Z : C) : Eqv ((ofR (R.ofQ 2) * (w * (w + -hf))) * Z) (w * (((w + w) + -ofR (R.ofQ 1)) * Z)) :=
  CE.eqvQ (e1 := .mul (.mul (.ofQ 2) (.mul (.var 0) (.add (.var 0) (.neg (.ofQ (invSucc 1)))))) (.var 1))
    (e2 := .mul (.var 0) (.mul (.add (.add (.var 0) (.var 0)) (.neg (.ofQ 1))) (.var 1))) [w, Z]
    (by decide +kernel) (by decide +kernel)

/-- `P((EG)Z) = (PZ)(EG)`. -/
theorem tb_rearr (P E G Z : C) : Eqv (P * ((E * G) * Z)) ((P * Z) * (E * G)) :=
  CE.eqvQ (e1 := .mul (.var 0) (.mul (.mul (.var 1) (.var 2)) (.var 3)))
    (e2 := .mul (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) [P, E, G, Z]
    (by decide +kernel) (by decide +kernel)

theorem tb_q_re (d : Q) : Q.Eqv (-d) ((invSucc 1 + -(invSucc 1 * d)) + (invSucc 1 + -(invSucc 1 * d)) + -1) := by
  generalize d = x; pring

theorem tb_quarter (T : Nat) : Q.Le (invSucc 3) (invSucc 1 + -(invSucc 1 * nδ T)) :=
  Q.le_trans (by decide : Q.Le (invSucc 3) (invSucc 1 + -(invSucc 1 * invSucc 7)))
    (Q.add_le_add (Q.le_refl _) (Q.neg_le_neg' (Q.mul_le_mul_left' (Q.invSucc_nonneg 1) (nδ_le_eighth T))))

/-- **A zero apart from `½` with `Re w ≥ ½ − ½δ(2T)` and `|Im w| ≤ T` is impossible.** -/
theorem tb_far {T S kk : Nat} {w : C} (hw : FD 3 S kk w)
    (hre : R.Le (R.ofQ (invSucc 1 + -(invSucc 1 * nδ (2 * T)))) w.re) (him : R.Le (R.abs w.im) (R.ofQ (qn T)))
    (h0 : Eqv (Xi w) (ofR (R.ofQ 0))) : False := by
  -- the point `ρ = 2w` of the zero-free rectangle
  have hW : WRect (2 * T) (R.bound w.re + R.bound w.re) (w + w) := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.ofQ_eqv (tb_q_re (nδ (2 * T)))) (R.eqv_symm (R.eqv_trans
        (R.add_respects R.ofQ_add (R.eqv_refl _)) R.ofQ_add)))) (R.add_le_add (R.add_le_add hre hre) (R.le_refl _))
    · have hb := le_bound_mq w.re
      refine R.le_trans (R.add_le_add hb hb) (R.le_trans (R.le_of_eqv R.ofQ_add) (R.ofQ_le ?_))
      generalize R.bound w.re = A
      exact Q.le_trans (Q.le_of_eqv (show Q.Eqv (qn A + qn A) (qn (A + A)) by pring)) (Q.ofZ_le (Z.ofNat_le (Nat.le_succ _)))
    · refine R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add him him) (R.le_trans (R.le_of_eqv R.ofQ_add) (R.ofQ_le ?_)))
      exact Q.le_of_eqv (by pring)
  have hden := wden_apart (2 * T) _ (w + w) hW
  have hC := FD_cdom hw
  have hY : R.Le (R.ofQ (invSucc (wKr (2 * T))))
      (n1 (((w + w) + -ofR (R.ofQ 1)) * zetaC 3 (S + S) (w + w) hC.1.1 hC.1.2 ⟨kk, hC.2⟩)) :=
    R.le_trans hden (R.le_of_eqv (n1_respects (eqv_symm (eqv_trans (tb_dzeta hC.1.1 hC.1.2 ⟨kk, hC.2⟩)
      (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (eta_eqv _ _ _ _ (eqv_refl _))))))))
  have st := eqv_trans (Xi_strip hw) (eqv_trans (tb_rearr _ _ _ _) (mul_respects (tb_PZ _ _) (eqv_refl _)))
  have hE := exp_lpi_low (R.le_trans (R.ofQ_le (Q.invSucc_nonneg 3)) hw.1) (le_bound_mq w.re)
  have hG := gam_low_all hw.1 hw.2.1
  have hwn : R.Le (R.ofQ (invSucc 3)) (n1 w) := le_norm_re hw.1
  generalize zetaC 3 (S + S) (w + w) hC.1.1 hC.1.2 ⟨kk, hC.2⟩ = Z at hY st
  generalize cexp (-(w * ofR R.lpi)) = E at hE st
  generalize Gam 3 S w hw.1 hw.2.1 = G at hG st
  generalize ((w + w) + -ofR (R.ofQ 1)) * Z = Y at hY st
  -- `‖wY‖ ≥ ½ · ¼ · 1/(K+1)`
  have i1 : R.Le (R.ofQ 0) (R.ofQ (invSucc 1)) := R.ofQ_le (Q.invSucc_nonneg 1)
  have hwY : R.Le (R.ofQ (invSucc 1 * (invSucc 3 * invSucc (wKr (2 * T))))) (n1 (w * Y)) :=
    R.le_trans (R.le_of_eqv (R.eqv_trans (tb_ofQ_mul2 _ _) (R.mul_respects (R.eqv_refl _) (tb_ofQ_mul2 _ _))))
      (R.le_trans (R.mul_le_mul_left i1 (rmul_le2 hwn hY (n1_nonneg _) (R.ofQ_le (Q.invSucc_nonneg _)))) (tb_norm_mul_ge w Y))
  have hc1 : Q.Lt 0 (invSucc 1 * (invSucc 3 * invSucc (wKr (2 * T)))) :=
    Q.mul_pos (Q.invSucc_pos 1) (Q.mul_pos (Q.invSucc_pos 3) (Q.invSucc_pos _))
  generalize invSucc 1 * (invSucc 3 * invSucc (wKr (2 * T))) = c1 at hwY hc1
  have hc1' : R.Le (R.ofQ 0) (R.ofQ c1) := R.ofQ_le (Q.le_of_lt hc1)
  have hsq : R.Le (R.ofQ (invSucc 1) * (R.ofQ c1 * R.ofQ c1)) (normSq (w * Y)) :=
    R.le_trans (R.mul_le_mul_left i1 (rmul_le2 hwY hwY (n1_nonneg _) hc1')) (normSq_ge_half _)
  have hEG := rmul_le2 hE hG (tb_normSq_nn E) (R.ofQ_le (Q.invSucc_nonneg _))
  have hall := rmul_le2 hsq hEG (tb_normSq_nn _) (R.mul_nonneg (R.ofQ_le (Q.invSucc_nonneg _)) (R.ofQ_le (Q.invSucc_nonneg _)))
  have eN : R.Eqv (normSq (w * Y) * (normSq E * normSq G)) (R.ofQ 0) :=
    R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_symm (normSq_mul E G))) (R.eqv_trans (R.eqv_symm (normSq_mul _ _))
      (R.eqv_trans (normSq_respects (eqv_trans (eqv_symm st) h0))
        (RE.eqvQ [] (e1 := .add (.mul (.const 0) (.const 0)) (.mul (.const 0) (.const 0))) (e2 := .const 0)
          (by decide +kernel))))
  have eL : R.Eqv (R.ofQ (invSucc 1) * (R.ofQ c1 * R.ofQ c1) *
        (R.ofQ (invSucc (E1 ^ (8 * R.bound w.re) - 1)) * R.ofQ (invSucc (GLA S))))
      (R.ofQ (invSucc 1 * (c1 * c1) * (invSucc (E1 ^ (8 * R.bound w.re) - 1) * invSucc (GLA S)))) :=
    RE.eqv [] (e1 := .mul (.mul (.const (invSucc 1)) (.mul (.const c1) (.const c1)))
        (.mul (.const (invSucc (E1 ^ (8 * R.bound w.re) - 1))) (.const (invSucc (GLA S)))))
      (e2 := .const (invSucc 1 * (c1 * c1) * (invSucc (E1 ^ (8 * R.bound w.re) - 1) * invSucc (GLA S)))) fun vv => by show Q.Eqv (((invSucc 1) * ((c1) * (c1))) * ((invSucc (E1 ^ (8 * R.bound w.re) - 1)) * (invSucc (GLA S)))) (invSucc 1 * (c1 * c1) * (invSucc (E1 ^ (8 * R.bound w.re) - 1) * invSucc (GLA S))); pring
  have hpos : Q.Lt 0 (invSucc 1 * (c1 * c1) * (invSucc (E1 ^ (8 * R.bound w.re) - 1) * invSucc (GLA S))) :=
    Q.mul_pos (Q.mul_pos (Q.invSucc_pos 1) (Q.mul_pos hc1 hc1))
      (Q.mul_pos (Q.invSucc_pos _) (Q.invSucc_pos _))
  exact Q.not_lt_of_le (R.le_of_ofQ_le (R.le_trans (R.le_of_eqv (R.eqv_symm eL)) (R.le_trans hall (R.le_of_eqv eN)))) hpos

theorem tb_Xi_zero : Eqv (Xi (ofR (R.ofQ 0))) hf := by
  show Eqv ((ofR (R.ofQ 2) * (ofR (R.ofQ 0) * (ofR (R.ofQ 0) + -hf))) * Lz (ofR (R.ofQ 0)) + hf) hf
  have e : Eqv ((CE.add (.mul (.mul (.ofQ 2) (.mul (.ofQ 0) (.add (.ofQ 0) (.neg (.ofQ (invSucc 1)))))) (.var 0))
      (.ofQ (invSucc 1))).toC [Lz (ofR (R.ofQ 0))]) ((CE.ofQ (invSucc 1)).toC [Lz (ofR (R.ofQ 0))]) :=
    CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

/-- `ξ(½) = ½`. -/
theorem Xi_half : Eqv (Xi hf) hf :=
  eqv_trans (Xi_respects (show Eqv hf (hf + -ofR (R.ofQ 0)) from ⟨RE.eqvQ [] (e1 := .const (invSucc 1))
      (e2 := .add (.const (invSucc 1)) (.neg (.const 0))) (by decide +kernel),
    RE.eqvQ [] (e1 := .const 0) (e2 := .add (.const 0) (.neg (.const 0))) (by decide +kernel)⟩))
    (eqv_trans (Xi_symm _) tb_Xi_zero)

/-- **No zero of `ξ` within `1/(ω+1)` of `½`**, `ω` the modulus of `ξ` on `‖w‖ ≤ S` at `1/4`. -/
theorem ctheta_re2  :
    Q.Eqv ((Q.abs ((0) + (-(invSucc 1)))) + (Q.abs ((0) + (-(0))))) (invSucc 1) := by decide

theorem tb_near {S : Nat} (hS1 : 1 ≤ S) {w : C} (hw : Ball S w)
    (hn : R.Le (n1 (w + -hf)) (R.ofQ (invSucc ((Xi_hasDeriv S).1 0 + (XB' S + 1) * (3 + 1)))))
    (h0 : Eqv (Xi w) (ofR (R.ofQ 0))) : False := by
  have hhf : Ball S hf := R.le_trans norm_hf_le (R.ofQ_le (Q.ofZ_le (Z.ofNat_le hS1)))
  have hX := Xi_ucs S 3 w hf hw hhf hn
  have e : Eqv (Xi w + -Xi hf) (ofR (R.ofQ 0) + -hf) := add_respects h0 (neg_respects Xi_half)
  have e2 : R.Eqv (n1 (ofR (R.ofQ 0) + -hf)) (R.ofQ (invSucc 1)) :=
    RE.eqv [] (e1 := .add (.abs (.add (.const 0) (.neg (.const (invSucc 1))))) (.abs (.add (.const 0) (.neg (.const 0)))))
      (e2 := .const (invSucc 1)) fun v => ctheta_re2 
  have h := R.le_of_ofQ_le (R.le_trans (R.le_of_eqv (R.eqv_symm e2)) (R.le_trans (R.le_of_eqv (n1_respects (eqv_symm e))) hX))
  exact absurd h (by decide)

/-- **The upper side**: no zero of `ξ` with `|Im w| ≤ T` has `Re w ≥ ½ − ½δ(2T)`; in `s`, `Θ_{2T} ≤ 1 − δ(2T)`. -/
theorem zcutT_upper (T : Nat) {q : Q} (hq : Q.Le (invSucc 1 + -(invSucc 1 * nδ (2 * T))) q) : ¬ ZCutT T q := by
  rintro ⟨w, h0, him, k, hk⟩
  have hre : R.Le (R.ofQ (invSucc 1 + -(invSucc 1 * nδ (2 * T)))) w.re :=
    R.le_trans (R.ofQ_le (Q.le_trans hq (Q.le_of_lt (tb_zc_lt q k)))) hk
  have hSw : R.Le (n1 w) (R.ofQ (qn (R.bound (n1 w) + 1))) :=
    R.le_trans (le_bound_mq _) (R.ofQ_le (Q.ofZ_le (Z.ofNat_le (Nat.le_succ _))))
  rcases (tb_ltQ_margin ((Xi_hasDeriv (R.bound (n1 w) + 1)).1 0 + (XB' (R.bound (n1 w) + 1) + 1) * (3 + 1))).cotrans
      (n1 (w + -hf)) with h | h
  · exact tb_far ⟨R.le_trans (R.ofQ_le (tb_quarter _)) hre, hSw, R.le_of_lt h⟩ hre him h0
  · exact tb_near (Nat.le_add_left 1 _) hSw (R.le_of_lt h) h0

/-- **The bracket**: for `T ≥ 8`, `1/4 − 1/(k+1)` is in the truncated cut and nothing from `½ − ½δ(2T)` on is; in `s`,
  `½ ≤ Θ_{2T} ≤ 1 − δ(2T)`. -/
theorem theta_bracket (T : Nat) (hT : 8 ≤ T) :
    (∀ k : Nat, ZCutT T (invSucc 3 + -invSucc k)) ∧
      ∀ q : Q, Q.Le (invSucc 1 + -(invSucc 1 * nδ (2 * T))) q → ¬ ZCutT T q :=
  ⟨zcutT_quarter hT, fun _ hq => zcutT_upper T hq⟩

end C

end TDLean.PureReal
