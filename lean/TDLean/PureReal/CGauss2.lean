/-
  TDLean.PureReal.CGauss2 -- **H84: Gauss's formula for `Γ` with a rate, with no axioms at all** (the parts of
  `TDLean.Constructive.CxGauss` and `CxIntDom` the RH chain uses that need the line integrals; the rest is H50, H51).

  * Domination of half-line integrals (`C.HInt_dom`): `n1 h ≤ Re g` on `u ≥ 0` gives `n1 (∫_0^∞ h) ≤ Re ∫_0^∞ g`.
  * With `N = n + 1` and `L = log N`: `e^{wu − Ne^u} = N^{−w} g_w(u + L)` (`C.ga_shift`), a line integral with
    explicit moduli (`C.gaU`, `C.gaT`), and **`n1 (∫_ℝ e^{wu − Ne^u} du − B_N(w)) ≤ Re ∫_ℝ 2N e^{(σ+2)u − Ne^u} du`**
    (`C.ga_bound`, from the pointwise comparisons `C.gauss_right`, `C.gauss_left`), the right side being at most
    `2N N^{−(σ+2)} n1 Γ(σ+2)` (`C.ga_dom`, by `C.Gam_scale`).
  * **Gauss's formula with a rate** (`C.gauss_rate`): `n1 (Γ(w) − Nʷ N!/(w(w+1)⋯(w+N))) ≤ 4 n1 Γ(σ+2)/N`, from
    `B_N(w) = N!/(w⋯(w+N))` (`C.Bt_closed`).

  Guards: `TDLean/Audit/PureRealWave124.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CBeta2
import TDLean.PureReal.CGauss

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-- **Domination of half-line integrals.** -/
theorem HInt_dom {h g : R → C} {ω ω' : Nat → Nat → Nat} {K K' : Nat} (hU : LocUC h ω)
    (hD : RDecay h K) (hU' : LocUC g ω') (hD' : RDecay g K')
    (hB : ∀ u, R.Le (R.ofQ 0) u → R.Le (n1 (h u)) (g u).re) :
    R.Le (n1 (HInt h hU hD)) (HInt g hU' hD').re :=
  dLim_dom _ _ (dsum_dom fun n => intI_dom (pc_uc hU (argR_abs n)) (pc_uc hU' (argR_abs n)) q_abs0 q_abs1
    (show Q.Le 0 1 by decide) fun τ _ => hB _ (R.le_trans (R.ofQ_le (Q.ofNat_nonneg n)) (argR_ge n τ)))

theorem ga_shift (s : C) (L u : R) : Eqv (gaG s L u) (cexp (-(s * ofR L)) * gu s (u + L)) := by
  refine eqv_symm (eqv_trans (mul_respects (eqv_refl _) (gu_shift_eqv s L u)) ?_)
  exact eqv_trans (eqv_symm (mul_assoc _ _ _)) (eqv_trans (mul_respects (eqv_trans (mul_comm' _ _)
    (exp_mul_exp_neg' _)) (eqv_refl _)) (one_mul_eqv' _))

def gaU (s : C) (n : Nat) :=
  locuc_congr (fun u => eqv_symm (ga_shift s (R.lnat n) u))
    (locuc_cmul (cexp (-(s * ofR (R.lnat n)))) (gu_locuc s (lnat_abs n)))

theorem gaT {j S : Nat} {s : C} (hs : ZStrip j s) (hS : R.Le (n1 s) (R.ofQ (qn S))) (n : Nat) :
    TDecay (gaG s (R.lnat n)) (cxM (cexp (-(s * ofR (R.lnat n)))) * gK j S (2 ^ n)) :=
  decay_congr (fun u => eqv_symm (ga_shift s _ u)) (decay_cmul _ (gu_tdecay hs hS (R.lnat_nonneg n) (lnat_le_pow n)))

def gaB3L : CE := .add (.add (.var 0) (.var 1)) (.neg (.var 2))
def gaB3R : CE := .add (.var 0) (.add (.var 1) (.neg (.var 2)))

theorem ga_b3 (A B D : C) : Eqv (A + B + -D) (A + (B + -D)) := by
  have e : Eqv (gaB3L.toC [A, B, D]) (gaB3R.toC [A, B, D]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

/-- **The comparison**: `n1 (∫_ℝ e^{wu − Ne^u} du − B_N(w)) ≤ Re ∫_ℝ 2N e^{(σ+2)u − Ne^u} du` for `N = n + 1`. -/
theorem ga_bound {j S : Nat} {w : C} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hS : R.Le (n1 w) (R.ofQ (qn S))) (n : Nat) :
    R.Le (n1 (LInt (gaG w (R.lnat n)) (gaU w n) (gaT hd hS n) + -Bt w hd hS (n + 1)))
      (LInt (gaD w (R.lnat n) (n + 1)) (locuc_cmul _ (gaU _ n)) (decay_cmul _ (gaT (zs2 hd) (ns2 hS) n))).re := by
  have hL := R.exp_lnat n
  have hUB := bI_locuc (re_nonneg_of hd) (n + 1)
  have hDB := bI_rdecay hd hS (n + 1)
  have hUD : LocUC (gaD w (R.lnat n) (n + 1)) _ :=
    locuc_cmul (ofR (R.ofQ (qn 2) * R.ofQ (qn (n + 1)))) (gaU (ofR (w.re + R.ofQ (qn 2))) n)
  have hDD : TDecay (gaD w (R.lnat n) (n + 1)) _ :=
    decay_cmul (ofR (R.ofQ (qn 2) * R.ofQ (qn (n + 1)))) (gaT (zs2 hd) (ns2 hS) n)
  have hG1 := HInt_dom (gaU w n) (rdecay_of (gaT hd hS n)) hUD (rdecay_of hDD)
    fun u hu => gauss_right w (R.lnat n) (M := n + 1) (Nat.le_add_left 1 n) hu
  have hUF : LocUC (fun t => gaG w (R.lnat n) (-t) + -bI w (n + 1) t) _ := locuc_add (locuc_neg (gaU w n)) (locuc_negf hUB)
  have hDF : RDecay (fun t => gaG w (R.lnat n) (-t) + -bI w (n + 1) t) _ := rdecay_add (rdecay_neg (gaT hd hS n)) (rdecay_negf hDB)
  have hUDn : LocUC (fun t => gaD w (R.lnat n) (n + 1) (-t)) _ := locuc_neg hUD
  have hDDn : RDecay (fun t => gaD w (R.lnat n) (n + 1) (-t)) _ := rdecay_neg hDD
  have hB2 : ∀ t, R.Le (R.ofQ 0) t → R.Le (n1 (gaG w (R.lnat n) (-t) + -bI w (n + 1) t))
      (gaD w (R.lnat n) (n + 1) (-t)).re := fun t ht => gauss_left w hL ht
  have hG2 := HInt_dom hUF hDF hUDn hDDn hB2
  have eF := eqv_trans (HInt_add (locuc_neg (gaU w n)) (rdecay_neg (gaT hd hS n)) (locuc_negf hUB) (rdecay_negf hDB) hUF hDF)
    (add_respects (eqv_refl _) (HInt_neg hUB hDB (locuc_negf hUB) (rdecay_negf hDB)))
  unfold LInt Bt
  generalize HInt (fun t => gaG w (R.lnat n) (-t) + -bI w (n + 1) t) hUF hDF = F at hG2 eF
  generalize HInt (gaG w (R.lnat n)) (gaU w n) (rdecay_of (gaT hd hS n)) = A at hG1 ⊢
  generalize HInt (fun u => gaG w (R.lnat n) (-u)) (locuc_neg (gaU w n)) (rdecay_neg (gaT hd hS n)) = B at eF ⊢
  generalize HInt (bI w (n + 1)) hUB hDB = D at eF ⊢
  exact R.le_trans (R.le_of_eqv (n1_respects (eqv_trans (ga_b3 A B D) (add_respects (eqv_refl _) (eqv_symm eF)))))
    (R.le_trans (n1_add_le _ _) (R.add_le_add hG1 hG2))

/-- **The dominating integral**: `Re ∫_ℝ 2N e^{(σ+2)u − Ne^u} du ≤ 2N e^{−(σ+2)L} n1 Γ(σ+2)`. -/
theorem ga_dom {j S : Nat} {w : C} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hS : R.Le (n1 w) (R.ofQ (qn S))) (n : Nat) :
    R.Le (LInt (gaD w (R.lnat n) (n + 1)) (locuc_cmul _ (gaU _ n)) (decay_cmul _ (gaT (zs2 hd) (ns2 hS) n))).re
      ((R.ofQ (qn 2) * R.ofQ (qn (n + 1))) * (R.exp (-((w.re + R.ofQ (qn 2)) * R.lnat n)) *
        n1 (Gam (2 * j + 1) (S + 2) (ofR (w.re + R.ofQ (qn 2))) (zs2 hd) (ns2 hS)))) := by
  have eC := LInt_cmul (ofR (R.ofQ (qn 2) * R.ofQ (qn (n + 1)))) (gaU (ofR (w.re + R.ofQ (qn 2))) n)
    (gaT (zs2 hd) (ns2 hS) n) (locuc_cmul _ (gaU _ n)) (decay_cmul _ (gaT (zs2 hd) (ns2 hS) n))
  have eS := Gam_scale (zs2 hd) (ns2 hS) (R.lnat_nonneg n) (lnat_le_pow n)
    (gaU (ofR (w.re + R.ofQ (qn 2))) n) (gaT (zs2 hd) (ns2 hS) n)
  have eY := eqv_trans (ga_solve _ _ _ eS) (mul_respects (eqv_trans (cexp_respects (ga_negr _ _)) (cexp_ofR _)) (eqv_refl _))
  have c0 : R.Le (R.ofQ 0) (R.ofQ (qn 2) * R.ofQ (qn (n + 1))) :=
    R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg 2)) (R.ofQ_le (Q.ofNat_nonneg _))
  refine R.le_of_eqv_of_le (eqv_trans eC (mul_respects (eqv_refl _) eY)).1 ?_
  generalize Gam (2 * j + 1) (S + 2) (ofR (w.re + R.ofQ (qn 2))) (zs2 hd) (ns2 hS) = G
  refine R.le_trans (re_ofR_mul_le c0 _) (R.mul_le_mul_left c0 ?_)
  exact R.le_trans (n1_mul_le _ _) (R.mul_le_mul_right_r
    (R.le_of_eqv (R.eqv_trans (n1_ofR _) (R.abs_of_nonneg' (R.exp_nonneg _)))) (n1_nonneg _))

/-- **Gauss's formula with a rate**: `n1 (Γ(w) − Nʷ N!/(w(w+1)⋯(w+N))) ≤ 4 n1 Γ(σ+2)/N` for `N = n + 1`,
`Nʷ = e^{w log N}`, on `Re w ≥ 1/(2j+2)`. -/
theorem gauss_rate {j S : Nat} {w : C} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hS : R.Le (n1 w) (R.ofQ (qn S))) (n : Nat) :
    R.Le (n1 (Gam (2 * j + 1) S w hd hS + -(cexp (w * ofR (R.lnat n)) * Pc w hd (n + 1))))
      (R.ofQ (qn 4) * n1 (Gam (2 * j + 1) (S + 2) (ofR (w.re + R.ofQ (qn 2))) (zs2 hd) (ns2 hS)) * R.ofQ (invSucc n)) := by
  have eG := Gam_scale hd hS (R.lnat_nonneg n) (lnat_le_pow n) (gaU w n) (gaT hd hS n)
  have eB := Bt_closed (n + 1) hd hS
  have hb := ga_bound hd hS n
  have hdm := ga_dom hd hS n
  have hX : R.Le (n1 (cexp (w * ofR (R.lnat n)))) (R.ofQ (qn 2) * R.exp (w.re * R.lnat n)) :=
    R.le_trans (norm_exp_le2 _) (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.exp_respects
      (RE.eqv [w.re, w.im, R.lnat n] (e1 := .add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0))))
        (e2 := .mul (.var 0) (.var 2)) fun v => by
          show Q.Eqv (v 0 * v 2 + -(v 1 * 0)) (v 0 * v 2)
          generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; pring))))
  have hr := ga_real w n (n1 (Gam (2 * j + 1) (S + 2) (ofR (w.re + R.ofQ (qn 2))) (zs2 hd) (ns2 hS)))
  generalize n1 (Gam (2 * j + 1) (S + 2) (ofR (w.re + R.ofQ (qn 2))) (zs2 hd) (ns2 hS)) = G at hdm hr ⊢
  generalize LInt (gaG w (R.lnat n)) (gaU w n) (gaT hd hS n) = A at eG hb
  generalize Bt w hd hS (n + 1) = B at eB hb
  generalize LInt (gaD w (R.lnat n) (n + 1)) _ _ = Dv at hb hdm
  generalize Gam (2 * j + 1) S w hd hS = Γ1 at eG ⊢
  generalize cexp (w * ofR (R.lnat n)) = X at eG hX ⊢
  refine R.le_of_eqv_of_le (n1_respects (add_respects (eqv_symm eG) (neg_respects (mul_respects
    (eqv_refl _) (eqv_symm eB))))) (R.le_of_eqv_of_le (n1_respects (ip_ps_alg _ _ _))
      (R.le_trans (n1_mul_le _ _) (R.le_trans (R.mul_le_mul_right_r hX (n1_nonneg _))
        (R.le_trans (R.mul_le_mul_left (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg 2)) (R.exp_nonneg _))
          (R.le_trans hb hdm)) (R.le_of_eqv hr)))))

end C

end TDLean.PureReal
