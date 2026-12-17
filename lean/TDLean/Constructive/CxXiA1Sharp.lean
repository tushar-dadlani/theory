/-
  TDLean.Constructive.CxXiA1Sharp -- **the sharp `Γ`-factor in A1 for `ξ`: growth `e^{π t}·(T+1)^{1/2}` above height 47.**

  W742 and `Cx.xi_A1fullRH` carry the crude `Γ` lower bound `GLA` of W618, whose exponent grows faster than linearly
  in the height. Here Stirling is used in absolute form off the critical line, as W716 did on it:
  `π^{−w}Γ(w) = C·e^{E(w)}` (`Cx.stirling_all`, `Cx.stirC_real`), `C ≥ 2.5064` (`Cx.stir_bracket`), and on
  `1/4 ≤ Re w ≤ 1`, `Im w ≥ 47`, `|w| ≤ N + 1`:
  `2 Re E ≥ −(½ log(N+1) + π |Im w|) − (10 + 2ρ₄₆)` from `Re φ(w) ≥ (Re w − ½) Re log w − (π/2)|Im w| − Re w`
  (`Cx.phk_re_lb`), `0 ≤ Re log w ≤ log(N+1)`, `|Re ρ(w)| ≤ ρ₄₆` (`Cx.rhoA_re_bd`) and `Re(w log π) ≤ 4`. Hence
  **`|π^{−w}Γ(w)|² ≥ (1/4000)·(N+1)^{−1/2}·e^{−π|Im w|}`** (`Cx.gam_band_nsq`), and with `|2w(w − ½)|² ≥ 1` and
  L2 (`Cx.zeta_epsD`):

  **`1 ≤ 4000·C_ε(n)·2^{log₂(2T+7)/(n+1)} · (N+1)^{1/2}·e^{π |Im w|} · |ξ(w)|²`** (`Cx.xi_sharpD`, `Cx.xi_sharpRH`)

  on the band above height 47 (in `s = 2w`: `|ξ(s)|^{−2} ≪ |s|^{1/2} e^{π|t|/2} (|t|+7)^{1/(n+1)}`, the order of
  `|Γ(s/2)|^{−2}`). Under RH the constant is computable relative to RH only (L1, W740).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxXiA1
import TDLean.Constructive.CxGamSharp
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

namespace Cx

/-! ## `Re log w` -/

theorem lzk_re_le {w : Cx} (hd : R.Le (R.ofQ (invSucc (2 * 1 + 1))) w.re) {N : Nat}
    (hN : R.Le ((wk w 0).re * (wk w 0).re + (wk w 0).im * (wk w 0).im) (R.ofQ (mq (N + 1)) * R.ofQ (mq (N + 1)))) :
    R.Le (lzk w hd 0).re (R.lnat N) := by
  refine R.le_of_exp_le (R.le_of_sq_le_pos (R.expPosBound _) (R.exp_nonneg _) ?_)
  have h1 := R.exp_half_log_sq ((R.posBound_of_ge (2 * 1 + 1) (re_shift hd 0)).sumSq (wk w 0).im)
  exact R.le_trans (R.le_of_eqv h1) (R.le_trans hN (R.le_of_eqv (R.eqv_symm (R.mul_respects (R.exp_lnat N) (R.exp_lnat N)))))

theorem lzk_re_nonneg {w : Cx} (hd : R.Le (R.ofQ (invSucc (2 * 1 + 1))) w.re)
    (h1 : R.Le (R.ofQ 1) ((wk w 0).re * (wk w 0).re + (wk w 0).im * (wk w 0).im)) :
    R.Le (R.ofQ 0) (lzk w hd 0).re := by
  refine R.le_of_exp_le (R.le_of_sq_le_pos (R.expPosBound _) (R.exp_nonneg _) ?_)
  have h2 := R.exp_half_log_sq ((R.posBound_of_ge (2 * 1 + 1) (re_shift hd 0)).sumSq (wk w 0).im)
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.mul_respects R.exp_zero R.exp_zero) (RE.eqv []
    (e1 := .mul (.const 1) (.const 1)) (e2 := .const 1) fun _ => by simp only [RE.ev]; unfold Q.Eqv; decide)))
    (R.le_trans h1 (R.le_of_eqv (R.eqv_symm h2)))

/-! ## The exponent -/

/-- `10 + 2ρ₄₆`. -/
abbrev qGB : Q := mq 10 + (rhoBd 46 + rhoBd 46)

set_option maxRecDepth 100000 in
/-- **`e^{10 + 2ρ₄₆} ≤ 22300`.** -/
theorem exp_qGB_le : R.Le (R.exp (R.ofQ qGB)) (R.ofQ (mq (22299 + 1))) :=
  R.le_trans (R.exp_ofQ_le _ (K := 90) (by decide)) (R.ofQ_le (by decide +kernel))

/-- **`1/4000 ≤ C²·e^{−(10 + 2ρ₄₆)}`.** -/
theorem stir_c4000 : R.Le (R.ofQ (invSucc 3999)) (cStir * cStir * R.exp (-R.ofQ qGB)) := by
  have h1 := stir_bracket.1
  generalize cStir = c at h1 ⊢
  have hc1 : R.Le (R.ofQ 0) (R.ofQ ⟨25064, 10000, by decide⟩) := R.ofQ_le (by decide)
  have hcc : R.Le (R.ofQ ⟨25064, 10000, by decide⟩ * R.ofQ ⟨25064, 10000, by decide⟩) (c * c) :=
    rmul_le2 h1 h1 (R.le_trans hc1 h1) hc1
  have he := exp_neg_ge_inv exp_qGB_le
  have hcc0 : R.Le (R.ofQ 0) (R.ofQ ⟨25064, 10000, by decide⟩ * R.ofQ ⟨25064, 10000, by decide⟩) := R.mul_nonneg hc1 hc1
  refine R.le_trans ?_ (rmul_le2 hcc he (R.le_trans hcc0 hcc) (R.ofQ_le (invSucc_nonneg _)))
  refine R.le_trans (R.ofQ_le ?_) (R.le_of_eqv (R.eqv_symm (R.eqv_trans (R.mul_respects (ofQ_mulE _ _) (R.eqv_refl _))
    (ofQ_mulE _ _))))
  decide

/-- The exponent bookkeeping, generic. -/
theorem gb_arith {L P a b c : R}
    (p1 : R.Le (-R.ofQ (mq 8)) (a + a))
    (p2 : R.Le (-(R.ofQ (invSucc 3) * L) + -(R.ofQ (invSucc 1) * P) + -R.ofQ (mq 1)) b)
    (p3 : R.Le (-R.ofQ (rhoBd 46)) c) :
    R.Le (-(R.ofQ (invSucc 1) * L + P) + -R.ofQ qGB) ((a + (b + c)) + (a + (b + c))) := by
  have hs := R.add_le_add p1 (R.add_le_add (R.add_le_add p2 p3) (R.add_le_add p2 p3))
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans hs (R.le_of_eqv ?_))
  · exact RE.eqv [L, P]
      (e1 := .add (.neg (.add (.mul (.const (invSucc 1)) (.var 0)) (.var 1))) (.neg (.const qGB)))
      (e2 := .add (.neg (.const (mq 8))) (.add
        (.add (.add (.add (.neg (.mul (.const (invSucc 3)) (.var 0))) (.neg (.mul (.const (invSucc 1)) (.var 1))))
          (.neg (.const (mq 1)))) (.neg (.const (rhoBd 46))))
        (.add (.add (.add (.neg (.mul (.const (invSucc 3)) (.var 0))) (.neg (.mul (.const (invSucc 1)) (.var 1))))
          (.neg (.const (mq 1)))) (.neg (.const (rhoBd 46))))))
      fun _ => by
        simp only [RE.ev]; unfold Q.Eqv qGB rhoBd; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt,
          invSucc]; push_cast; iring
  · exact RE.eqv [a, b, c]
      (e1 := .add (.add (.var 0) (.var 0)) (.add (.add (.var 1) (.var 2)) (.add (.var 1) (.var 2))))
      (e2 := .add (.add (.var 0) (.add (.var 1) (.var 2))) (.add (.var 0) (.add (.var 1) (.var 2)))) fun _ => by qringc

/-- The final product, generic. -/
theorem gb_final {c Y Z : R} {q : Q} (hc : R.Le (R.ofQ (invSucc 3999)) (c * c * R.exp (-R.ofQ q)))
    (hE : R.Le (R.exp (Y + -R.ofQ q)) (R.exp Z)) : R.Le (R.ofQ (invSucc 3999) * R.exp Y) (c * c * R.exp Z) := by
  have hc0 : R.Le (R.ofQ 0) (c * c) := R.mul_self_nonneg _
  refine R.le_trans (R.mul_le_mul_nonneg hc (R.exp_nonneg _)) (R.le_trans (R.le_of_eqv ?_) (R.mul_le_mul_left' hc0 hE))
  refine R.eqv_trans ?_ (R.mul_respects (R.eqv_refl _) (R.eqv_symm (R.exp_add _ _)))
  exact RE.eqv [c * c, R.exp (-R.ofQ q), R.exp Y]
    (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 0) (.mul (.var 2) (.var 1))) fun _ => by qringc

/-! ## The `Γ`-factor off the line -/

/-- `π^{−w}Γ(w) = C·e^{E(w)}` for every `w` with `Re w ≥ 1/4`. -/
abbrev phEw (w : Cx) (hd : R.Le (R.ofQ (invSucc (2 * 1 + 1))) w.re) : Cx :=
  -(w * ofR R.lpi) + (phk w hd 0 + rhoA hd)

theorem gam_phase_w {S : Nat} {w : Cx} (hd : R.Le (R.ofQ (invSucc (2 * 1 + 1))) w.re) (hS : R.Le (norm w) (R.ofQ (mq S))) :
    Eqv (exp (-(w * ofR R.lpi)) * Gam (2 * 1 + 1) S w hd hS) (ofR cStir * exp (phEw w hd)) := by
  have hs := stirling_all (j := 1) hd hS
  refine eqv_trans (mul_respects (eqv_refl (exp (-(w * ofR R.lpi)))) (eqv_trans hs (mul_respects stirC_real (eqv_refl _)))) ?_
  exact eqv_trans (stir_lcomm_alg _ _ _) (mul_respects (eqv_refl _) (eqv_trans (mul_comm' _ _) (eqv_symm (exp_add _ _))))

/-- **`|π^{−w}Γ(w)|² ≥ (1/4000)·(N+1)^{−1/2}·e^{−π|Im w|}`** on `1/4 ≤ Re w ≤ 1`, `Im w ≥ 47`, `|w|² ≤ (N+1)²`. -/
theorem gam_band_nsq {S N : Nat} {w : Cx} (hd : R.Le (R.ofQ (invSucc (2 * 1 + 1))) w.re) (hS : R.Le (norm w) (R.ofQ (mq S)))
    (hre1 : R.Le w.re (R.ofQ (mq 1))) (hIm : R.Le (R.ofQ (mq 47)) w.im)
    (hN : R.Le ((wk w 0).re * (wk w 0).re + (wk w 0).im * (wk w 0).im) (R.ofQ (mq (N + 1)) * R.ofQ (mq (N + 1)))) :
    R.Le (R.ofQ (invSucc 3999) * R.exp (-(R.ofQ (invSucc 1) * R.lnat N + (R.abs w.im * R.piHalf + R.abs w.im * R.piHalf))))
      (normSq (exp (-(w * ofR R.lpi)) * Gam (2 * 1 + 1) S w hd hS)) := by
  have h0 : R.Le (R.ofQ 0) w.re := R.le_trans (R.ofQ_le (invSucc_nonneg _)) hd
  -- `|w + 0|² ≥ 1`
  have him0 : R.Le (R.ofQ (mq 47)) (wk w 0).im := R.le_trans hIm (R.le_of_eqv (R.eqv_symm (wk_zero w).2))
  have hsq1 : R.Le (R.ofQ 1) ((wk w 0).re * (wk w 0).re + (wk w 0).im * (wk w 0).im) := by
    have hi : R.Le (R.ofQ (mq 47) * R.ofQ (mq 47)) ((wk w 0).im * (wk w 0).im) :=
      rmul_le2 him0 him0 (R.le_trans (R.ofQ_le (ofInt_nonneg 47)) him0) (R.ofQ_le (ofInt_nonneg 47))
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1) (e2 := .add (.const 0) (.const 1)) fun _ => by
      simp only [RE.ev]; unfold Q.Eqv; decide)) (R.add_le_add (R.mul_self_nonneg _) (R.le_trans ?_ hi))
    exact R.le_trans (R.ofQ_le (by decide : Q.Le 1 (mq 47 * mq 47))) (R.le_of_eqv (R.eqv_symm (ofQ_mulE _ _)))
  have hx0 := lzk_re_nonneg hd hsq1
  have hxL := lzk_re_le hd hN
  -- `p1`: `2 Re(−w log π) ≥ −8`
  have p1 : R.Le (-R.ofQ (mq 8)) ((-(w * ofR R.lpi)).re + (-(w * ofR R.lpi)).re) := by
    have e : R.Eqv (-(w * ofR R.lpi)).re (-(w.re * R.lpi)) :=
      RE.eqv [w.re, w.im, R.lpi] (e1 := .neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0)))))
        (e2 := .neg (.mul (.var 0) (.var 2))) fun _ => by qrh
    have hp : R.Le (w.re * R.lpi) (R.ofQ (mq 1) * R.ofQ (mq 4)) :=
      rmul_le2 hre1 R.lpi_le4 (R.ofQ_le (ofInt_nonneg 1)) R.lpi_nonneg
    have h4 : R.Le (-R.ofQ (mq 4)) (-(w * ofR R.lpi)).re :=
      R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (mq 4)))
        (e2 := .neg (.mul (.const (mq 1)) (.const (mq 4)))) fun _ => by simp only [RE.ev]; decide)) (R.neg_le_neg hp)) (R.le_of_eqv (R.eqv_symm e))
    exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (mq 8)))
      (e2 := .add (.neg (.const (mq 4))) (.neg (.const (mq 4)))) fun _ => by simp only [RE.ev]; decide)) (R.add_le_add h4 h4)
  -- `p2`: `Re φ(w) ≥ −¼L − ½P − 1`
  have hy : R.Le (R.ofQ 0) ((wk w 0).re + -R.ofQ (invSucc 3)) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const (invSucc 3)) (.neg (.const (invSucc 3))))
      fun _ => by simp only [RE.ev]; decide)) (R.add_le_add (R.le_trans hd (R.le_of_eqv (R.eqv_symm (wk_zero w).1))) (R.le_refl _))
  have pA : R.Le (-(R.ofQ (invSucc 3) * R.lnat N)) (((wk w 0).re + -R.ofQ qhalf) * (lzk w hd 0).re) := by
    have t1 := R.mul_nonneg hy hx0
    have t2 : R.Le (-(R.ofQ (invSucc 3) * R.lnat N)) (-(R.ofQ (invSucc 3) * (lzk w hd 0).re)) :=
      R.neg_le_neg (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 3)) hxL)
    refine R.le_trans t2 (R.le_trans (R.le_of_eqv (RE.eqv [(lzk w hd 0).re]
      (e1 := .neg (.mul (.const (invSucc 3)) (.var 0))) (e2 := .add (.const 0) (.neg (.mul (.const (invSucc 3)) (.var 0))))
      fun _ => by qrh)) (R.le_trans (R.add_le_add t1 (R.le_refl _)) (R.le_of_eqv ?_)))
    exact RE.eqv [(wk w 0).re, (lzk w hd 0).re]
      (e1 := .add (.mul (.add (.var 0) (.neg (.const (invSucc 3)))) (.var 1)) (.neg (.mul (.const (invSucc 3)) (.var 1))))
      (e2 := .mul (.add (.var 0) (.neg (.const qhalf))) (.var 1)) fun _ => by
        simp only [RE.ev]; unfold Q.Eqv qhalf; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, invSucc];
          push_cast; iring
  have hiw : R.Eqv (R.abs (wk w 0).im) (R.abs w.im) := R.abs_respects (wk_zero w).2
  have pB : R.Le (-(R.ofQ (invSucc 1) * (R.abs w.im * R.piHalf + R.abs w.im * R.piHalf)))
      (-(R.abs (wk w 0).im * R.piHalf)) := by
    refine R.neg_le_neg (R.le_of_eqv ?_)
    refine R.eqv_trans (R.mul_respects hiw (R.eqv_refl _)) ?_
    exact RE.eqv [R.abs w.im * R.piHalf] (e1 := .var 0) (e2 := .mul (.const (invSucc 1)) (.add (.var 0) (.var 0)))
      fun _ => by qrh
  have pC : R.Le (-R.ofQ (mq 1)) (-(wk w 0).re) :=
    R.neg_le_neg (R.le_trans (R.le_of_eqv (wk_zero w).1) hre1)
  have p2 : R.Le (-(R.ofQ (invSucc 3) * R.lnat N) + -(R.ofQ (invSucc 1) * (R.abs w.im * R.piHalf + R.abs w.im * R.piHalf))
      + -R.ofQ (mq 1)) (phk w hd 0).re :=
    R.le_trans (R.add_le_add (R.add_le_add pA pB) pC) (phk_re_lb hd)
  have p3 : R.Le (-R.ofQ (rhoBd 46)) (rhoA hd).re :=
    R.le_trans (R.neg_le_neg (rhoA_re_bd hd hIm)) (R.neg_abs_le_self' _)
  have hX := gb_arith p1 p2 p3
  have eZ : R.Eqv (normSq (exp (-(w * ofR R.lpi)) * Gam (2 * 1 + 1) S w hd hS))
      (cStir * cStir * R.exp ((phEw w hd).re + (phEw w hd).re)) :=
    R.eqv_trans (normSq_respects (gam_phase_w hd hS)) (R.eqv_trans (normSq_ofR_mul _ _)
      (R.mul_respects (R.eqv_refl _) (normSq_exp _)))
  exact R.le_trans (gb_final stir_c4000 (R.exp_mono hX)) (R.le_of_eqv (R.eqv_symm eZ))

/-! ## A1 for `ξ` with the sharp growth -/

/-- `1 ≤ (c+1)·e^X·y` from `e^{−X}/(c+1) ≤ y`. -/
theorem one_le_of_exp {X y : R} {c : Nat} (h : R.Le (R.ofQ (invSucc c) * R.exp (-X)) y) :
    R.Le (R.ofQ 1) (R.ofQ (mq (c + 1)) * (R.exp X * y)) := by
  have hm : R.Le (R.ofQ 0) (R.ofQ (mq (c + 1)) * R.exp X) := R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _)
  have t := R.mul_le_mul_left' hm h
  have e1 : R.Eqv (R.exp X * R.exp (-X)) (R.ofQ 1) :=
    R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects (RE.eqv [X] (e1 := .add (.var 0) (.neg (.var 0)))
      (e2 := .const 0) fun _ => by qrh)) R.exp_zero)
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans t (R.le_of_eqv ?_))
  · refine R.eqv_trans ?_ (R.eqv_symm (R.eqv_trans (RE.eqv [R.exp X, R.exp (-X)]
      (e1 := .mul (.mul (.const (mq (c + 1))) (.var 0)) (.mul (.const (invSucc c)) (.var 1)))
      (e2 := .mul (.mul (.const (mq (c + 1))) (.const (invSucc c))) (.mul (.var 0) (.var 1))) fun _ => by qrh)
      (R.mul_respects (R.eqv_refl _) e1)))
    exact RE.eqv [] (e1 := .const 1) (e2 := .mul (.mul (.const (mq (c + 1))) (.const (invSucc c))) (.const 1)) fun _ => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc
      simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring
  · exact RE.eqv [R.exp X, y] (e1 := .mul (.mul (.const (mq (c + 1))) (.var 0)) (.var 1))
      (e2 := .mul (.const (mq (c + 1))) (.mul (.var 0) (.var 1))) fun _ => by qrh

/-- The sharp exponent `½ log(N+1) + π |Im w|`. -/
abbrev xSh (N : Nat) (w : Cx) : R := R.ofQ (invSucc 1) * R.lnat N + (R.abs w.im * R.piHalf + R.abs w.im * R.piHalf)

/-- **A1 for `ξ` with the sharp growth, from the rate data.** On `1/4 ≤ Re w ≤ 1`, `47 ≤ Im w ≤ T`,
`|w|² ≤ (N+1)²`, `sLo₃ ≤ Re 2w ≤ 2`: **`1 ≤ 4000·C_ε·2^{log₂(2T+7)/(n+1)} · (N+1)^{1/2} e^{π Im w} · |ξ(w)|²`**. -/
theorem xi_sharpD {σ0 : Q} (hD : ZeroFreeHalfPlaneUD (R.ofQ σ0)) {m0 j m : Nat}
    (hj : Q.Le (invSucc j) (σ0 + invSucc m0)) (h0 : Q.Le 0 (σ0 + invSucc m0)) (h1 : Q.Le (σ0 + invSucc m0) 1)
    (hm : Q.Le (mq 4 * rho m) 1) (n : Nat) {N T : Nat} {w : Cx}
    (hd : R.Le (R.ofQ (invSucc 3)) w.re) (hre1 : R.Le w.re (R.ofQ (mq 1)))
    (hIm : R.Le (R.ofQ (mq 47)) w.im) (hT : R.Le w.im (R.ofQ (mq T)))
    (hN : R.Le ((wk w 0).re * (wk w 0).re + (wk w 0).im * (wk w 0).im) (R.ofQ (mq (N + 1)) * R.ofQ (mq (N + 1))))
    (hre : R.Le (R.ofQ (sLo3 σ0 m0 m)) (w + w).re) (hre2 : R.Le (w + w).re (R.ofQ 2)) :
    R.Le (R.ofQ 1) (R.ofQ (mq (4000 * (epsCD hD m0 j m n * 2 ^ (Nat.log2 ((T + T) + 7) / (n + 1)))))
      * (R.exp (xSh N w) * normSq (Xi w))) := by
  have him2 : R.Le (R.ofQ (mq 2)) w.im := R.le_trans (R.ofQ_le (by unfold Q.Le mq ofInt; decide)) hIm
  have hfd : FD 3 (1 + T) 0 w := fd_of_box hd hre1 him2 hT
  have hc := FD_cdom hfd
  have hz := zeta_epsD hD hj h0 h1 hm n (T + T) hc.1.1 hc.1.2 hre hre2 (abs_im2_le him2 hT)
  have hX : Eqv (Xi w) ((ofR (R.ofQ 2) * (w * (w + -hf))) * (exp (-(w * ofR R.lpi)) * Gam 3 (1 + T) w hd hfd.2.1) *
      zetaC 3 ((1 + T) + (1 + T)) (w + w) hc.1.1 hc.1.2 ⟨0, hc.2⟩) :=
    eqv_trans (Xi_strip hfd) (eqv_symm (mul_assoc _ _ _))
  have hXn := R.eqv_trans (normSq_respects hX) (R.eqv_trans (normSq_mul _ _) (R.mul_respects (normSq_mul _ _) (R.eqv_refl _)))
  have e1 := zeta1_eq hc.1.1 hc.1.2 ⟨0, hc.2⟩
  have eN := R.eqv_trans (normSq_respects (eqv_symm e1)) (normSq_mul _ _)
  have hP : R.Le (R.ofQ 1) (normSq (ofR (R.ofQ 2) * (w * (w + -hf)))) :=
    poly_low2 (le_norm_im him2) (le_norm_im (im_sub_hf_ge him2))
  have hG := one_le_of_exp (gam_band_nsq (S := 1 + T) hd hfd.2.1 hre1 hIm hN)
  have hA1 := one_le_nsq (k := 0) (R.le_trans (R.ofQ_le (by decide : Q.Le (invSucc 0) 1)) (im_one (two_im_ge3 him2)))
  generalize zetaC 3 ((1 + T) + (1 + T)) (w + w) hc.1.1 hc.1.2 ⟨0, hc.2⟩ = Z at hXn eN
  generalize exp (-(w * ofR R.lpi)) * Gam 3 (1 + T) w hd hfd.2.1 = G at hXn hG
  generalize epsCD hD m0 j m n * 2 ^ (Nat.log2 ((T + T) + 7) / (n + 1)) = M at hz ⊢
  generalize R.exp (xSh N w) = Ex at hG ⊢
  generalize normSq ((w + w) + -ofR (R.ofQ 1)) = A at hz eN hA1
  generalize normSq (zeta1 3 ((1 + T) + (1 + T)) (w + w) hc.1.1 hc.1.2) = Y at hz eN
  generalize normSq Z = Zn at hXn eN
  generalize normSq G = nG at hXn hG
  generalize normSq (ofR (R.ofQ 2) * (w * (w + -hf))) = nP at hXn hP
  generalize 2 * (0 + 1) * (0 + 1) + 1 = k0 at hA1
  -- `1 ≤ M·Zn` by cancelling `A`, as in `Cx.xi_epsD`
  have hz' : R.Le A (R.ofQ (mq M) * (A * Zn)) := R.le_trans hz (R.le_of_eqv (R.mul_respects (R.eqv_refl _) eN))
  have hc3 := R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg k0)) hz'
  have hcan : R.Le ((R.ofQ (mq k0) * A) * R.ofQ 1) ((R.ofQ (mq k0) * A) * (R.ofQ (mq M) * Zn)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [A] (e1 := .mul (.mul (.const (mq k0)) (.var 0)) (.const 1))
        (e2 := .mul (.const (mq k0)) (.var 0)) fun v => by qrp))
      (R.le_trans hc3 (R.le_of_eqv (RE.eqv [A, Zn]
        (e1 := .mul (.const (mq k0)) (.mul (.const (mq M)) (.mul (.var 0) (.var 1))))
        (e2 := .mul (.mul (.const (mq k0)) (.var 0)) (.mul (.const (mq M)) (.var 1))) fun v => by qrp)))
  have hB : R.Le (R.ofQ (invSucc 0)) (R.ofQ (mq k0) * A) :=
    R.le_trans (R.ofQ_le (by decide : Q.Le (invSucc 0) 1)) hA1
  have hZ1 := R.le_of_mul_le_mul_pos (R.posBound_of_ge 0 hB) hcan
  have hP' : R.Le (R.ofQ 1) (R.ofQ (mq 1) * nP) :=
    R.le_trans hP (R.le_of_eqv (RE.eqv [nP] (e1 := .var 0) (e2 := .mul (.const (mq 1)) (.var 0)) fun _ => by qrp))
  have hall := one_le_mul2 (one_le_mul2 hP' hG) hZ1
  refine R.le_trans hall (R.le_of_eqv (R.eqv_trans ?_ (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _)
    (R.eqv_symm hXn)))))
  exact RE.eqv [nP, Ex, nG, Zn]
    (e1 := .mul (.const (mq (1 * (3999 + 1) * M))) (.mul (.mul (.var 0) (.mul (.var 1) (.var 2))) (.var 3)))
    (e2 := .mul (.const (mq (4000 * M))) (.mul (.var 1) (.mul (.mul (.var 0) (.var 2)) (.var 3)))) fun _ => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring

/-- The sharp constant under RH (computable relative to RH). -/
def xiShRH (hRH : RiemannHypothesis) (m0 j m n T : Nat) : Nat :=
  4000 * (epsCRH hRH m0 j m n * 2 ^ (Nat.log2 ((T + T) + 7) / (n + 1)))

/-- **A1 for `ξ` with the sharp growth, under RH.** For `1/4 ≤ Re w ≤ 1`, `47 ≤ Im w ≤ T`, `|w| ≤ N + 1` and
`sLo₃(½) ≤ Re 2w ≤ 2`: **`|ξ(w)|^{−2} ≤ xiShRH(n, T)·(N+1)^{1/2}·e^{π Im w}`**, `xiShRH = 4000·C_ε(n)·2^{log₂(2T+7)/(n+1)}`
with `C_ε` a function of finitely many rates of `rh_zfhpUD hRH`, computable relative to RH only. -/
theorem xi_sharpRH (hRH : RiemannHypothesis) {m0 j m : Nat}
    (hj : Q.Le (invSucc j) (invSucc 1 + invSucc m0)) (h0 : Q.Le 0 (invSucc 1 + invSucc m0))
    (h1 : Q.Le (invSucc 1 + invSucc m0) 1) (hm : Q.Le (mq 4 * rho m) 1) (n : Nat) {N T : Nat} {w : Cx}
    (hd : R.Le (R.ofQ (invSucc 3)) w.re) (hre1 : R.Le w.re (R.ofQ (mq 1)))
    (hIm : R.Le (R.ofQ (mq 47)) w.im) (hT : R.Le w.im (R.ofQ (mq T)))
    (hN : R.Le ((wk w 0).re * (wk w 0).re + (wk w 0).im * (wk w 0).im) (R.ofQ (mq (N + 1)) * R.ofQ (mq (N + 1))))
    (hre : R.Le (R.ofQ (sLo3 (invSucc 1) m0 m)) (w + w).re) (hre2 : R.Le (w + w).re (R.ofQ 2)) :
    R.Le (R.ofQ 1) (R.ofQ (mq (xiShRH hRH m0 j m n T)) * (R.exp (xSh N w) * normSq (Xi w))) :=
  xi_sharpD (rh_zfhpUD hRH) hj h0 h1 hm n hd hre1 hIm hT hN hre hre2

end Cx

end TDLean.Constructive
