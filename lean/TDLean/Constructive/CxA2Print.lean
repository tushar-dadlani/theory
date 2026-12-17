/-
  TDLean.Constructive.CxA2Print -- **A2 at finite height with a printable constant.**

  `Cx.xi_A2fin515` (W745) bounds `|ξ(w)| ≥ a2fC(c)·δ` below height 50 with `c = c₅₁₅ = 2048·(GLA 52 + 1)`, which is
  closed but astronomically large. Here the boundary lower bound on `∂r₅₁₅` is redone with the sharp Stirling
  formula: on `¼ ≤ Re w ≤ 1` with `|w| ≥ 1`, `|π^{−w}Γ(w)|² ≥ (1/6000)·(N+1)^{−1/2}·e^{−π|Im w|}` (`Cx.a2p_gam`, the
  remainder bounded by `|Re ρ(w)| ≤ ¼` from `|w + k| ≥ 1`), and `e^{π·103/4} ≤ 8010⁹` is checked by the kernel.
  This gives `|ξ| ≥ 1/(cP+1)` on the whole boundary with an explicit `cP` of 23 digits (`Cx.a2p_low`), the count is moved
  to the new index (`Cx.a2p_count`), and `Cx.xi_A2fin_gen` gives **`Cx.xi_A2print`**: `|ξ(w)| ≥ δ/10⁸⁹` off the line
  below height 50, with no hypothesis.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxA2Fin
import TDLean.Constructive.CxXiA1Sharp
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

namespace Cx

/-! ## The sharp `Γ`-factor bound with `|Re ρ| ≤ ¼` -/

/-- `10 + 2ρ₀`. -/
abbrev a2p_q : Q := mq 10 + (rhoBd 0 + rhoBd 0)

set_option maxRecDepth 100000 in
/-- **`e^{10 + 2ρ₀} ≤ 36400`.** -/
theorem a2p_exp_q : R.Le (R.exp (R.ofQ a2p_q)) (R.ofQ (mq (36399 + 1))) :=
  R.le_trans (R.exp_ofQ_le _ (K := 90) (by decide)) (R.ofQ_le (by decide +kernel))

/-- **`1/6000 ≤ C²·e^{−(10 + 2ρ₀)}`.** -/
theorem a2p_stir : R.Le (R.ofQ (invSucc 5999)) (cStir * cStir * R.exp (-R.ofQ a2p_q)) := by
  have h1 := stir_bracket.1
  generalize cStir = c at h1 ⊢
  have hc1 : R.Le (R.ofQ 0) (R.ofQ ⟨25064, 10000, by decide⟩) := R.ofQ_le (by decide)
  have hcc : R.Le (R.ofQ ⟨25064, 10000, by decide⟩ * R.ofQ ⟨25064, 10000, by decide⟩) (c * c) :=
    rmul_le2 h1 h1 (R.le_trans hc1 h1) hc1
  have he := exp_neg_ge_inv a2p_exp_q
  have hcc0 : R.Le (R.ofQ 0) (R.ofQ ⟨25064, 10000, by decide⟩ * R.ofQ ⟨25064, 10000, by decide⟩) := R.mul_nonneg hc1 hc1
  refine R.le_trans ?_ (rmul_le2 hcc he (R.le_trans hcc0 hcc) (R.ofQ_le (invSucc_nonneg _)))
  refine R.le_trans (R.ofQ_le ?_) (R.le_of_eqv (R.eqv_symm (R.eqv_trans (R.mul_respects (ofQ_mulE _ _) (R.eqv_refl _))
    (ofQ_mulE _ _))))
  decide

/-- The exponent bookkeeping with `ρ₀`. -/
theorem a2p_arith {L P a b c : R}
    (p1 : R.Le (-R.ofQ (mq 8)) (a + a))
    (p2 : R.Le (-(R.ofQ (invSucc 3) * L) + -(R.ofQ (invSucc 1) * P) + -R.ofQ (mq 1)) b)
    (p3 : R.Le (-R.ofQ (rhoBd 0)) c) :
    R.Le (-(R.ofQ (invSucc 1) * L + P) + -R.ofQ a2p_q) ((a + (b + c)) + (a + (b + c))) := by
  have hs := R.add_le_add p1 (R.add_le_add (R.add_le_add p2 p3) (R.add_le_add p2 p3))
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans hs (R.le_of_eqv ?_))
  · exact RE.eqv [L, P]
      (e1 := .add (.neg (.add (.mul (.const (invSucc 1)) (.var 0)) (.var 1))) (.neg (.const a2p_q)))
      (e2 := .add (.neg (.const (mq 8))) (.add
        (.add (.add (.add (.neg (.mul (.const (invSucc 3)) (.var 0))) (.neg (.mul (.const (invSucc 1)) (.var 1))))
          (.neg (.const (mq 1)))) (.neg (.const (rhoBd 0))))
        (.add (.add (.add (.neg (.mul (.const (invSucc 3)) (.var 0))) (.neg (.mul (.const (invSucc 1)) (.var 1))))
          (.neg (.const (mq 1)))) (.neg (.const (rhoBd 0))))))
      fun _ => by
        simp only [RE.ev]; unfold Q.Eqv a2p_q rhoBd; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt,
          invSucc]; push_cast; iring
  · exact RE.eqv [a, b, c]
      (e1 := .add (.add (.var 0) (.var 0)) (.add (.add (.var 1) (.var 2)) (.add (.var 1) (.var 2))))
      (e2 := .add (.add (.var 0) (.add (.var 1) (.var 2))) (.add (.var 0) (.add (.var 1) (.var 2)))) fun _ => by qringc

/-- The final product with `1/6000`. -/
theorem a2p_final {c Y Z : R} {q : Q} (hc : R.Le (R.ofQ (invSucc 5999)) (c * c * R.exp (-R.ofQ q)))
    (hE : R.Le (R.exp (Y + -R.ofQ q)) (R.exp Z)) : R.Le (R.ofQ (invSucc 5999) * R.exp Y) (c * c * R.exp Z) := by
  have hc0 : R.Le (R.ofQ 0) (c * c) := R.mul_self_nonneg _
  refine R.le_trans (R.mul_le_mul_nonneg hc (R.exp_nonneg _)) (R.le_trans (R.le_of_eqv ?_) (R.mul_le_mul_left' hc0 hE))
  refine R.eqv_trans ?_ (R.mul_respects (R.eqv_refl _) (R.eqv_symm (R.exp_add _ _)))
  exact RE.eqv [c * c, R.exp (-R.ofQ q), R.exp Y]
    (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 0) (.mul (.var 2) (.var 1))) fun _ => by qringc

/-- **`|π^{−w}Γ(w)|² ≥ (1/6000)·e^{−(½ log(N+1) + π|Im w|)}`** on `¼ ≤ Re w ≤ 1`, `|w|² ≥ 1`, `|w|² ≤ (N+1)²`, given
  `|Re ρ(w)| ≤ ¼` (which holds when `Im w ≥ 1` or `Re w ≥ 1`). -/
theorem a2p_gam {S N : Nat} {w : Cx} (hd : R.Le (R.ofQ (invSucc (2 * 1 + 1))) w.re) (hS : R.Le (norm w) (R.ofQ (mq S)))
    (hre1 : R.Le w.re (R.ofQ (mq 1)))
    (hsq1 : R.Le (R.ofQ 1) ((wk w 0).re * (wk w 0).re + (wk w 0).im * (wk w 0).im))
    (hρ : R.Le (R.abs (rhoA hd).re) (R.ofQ (rhoBd 0)))
    (hN : R.Le ((wk w 0).re * (wk w 0).re + (wk w 0).im * (wk w 0).im) (R.ofQ (mq (N + 1)) * R.ofQ (mq (N + 1)))) :
    R.Le (R.ofQ (invSucc 5999) * R.exp (-(R.ofQ (invSucc 1) * R.lnat N + (R.abs w.im * R.piHalf + R.abs w.im * R.piHalf))))
      (normSq (exp (-(w * ofR R.lpi)) * Gam (2 * 1 + 1) S w hd hS)) := by
  have hx0 := lzk_re_nonneg hd hsq1
  have hxL := lzk_re_le hd hN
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
  have p3 : R.Le (-R.ofQ (rhoBd 0)) (rhoA hd).re :=
    R.le_trans (R.neg_le_neg hρ) (R.neg_abs_le_self' _)
  have hX := a2p_arith p1 p2 p3
  have eZ : R.Eqv (normSq (exp (-(w * ofR R.lpi)) * Gam (2 * 1 + 1) S w hd hS))
      (cStir * cStir * R.exp ((phEw w hd).re + (phEw w hd).re)) :=
    R.eqv_trans (normSq_respects (gam_phase_w hd hS)) (R.eqv_trans (normSq_ofR_mul _ _)
      (R.mul_respects (R.eqv_refl _) (normSq_exp _)))
  exact R.le_trans (a2p_final a2p_stir (R.exp_mono hX)) (R.le_of_eqv (R.eqv_symm eZ))

/-! ## The exponent at height `103/4` -/

/-- `e^{3x} ≤ B³` from `e^x ≤ B`. -/
theorem a2p_exp3 {x : R} {B : Nat} (h : R.Le (R.exp x) (R.ofQ (mq B))) :
    R.Le (R.exp (x + x + x)) (R.ofQ (mq (B * B * B))) := by
  have e0 := R.exp_nonneg x
  have hB0 : R.Le (R.ofQ 0) (R.ofQ (mq B)) := R.ofQ_le (ofInt_nonneg _)
  have h2 : R.Le (R.exp x * R.exp x) (R.ofQ (mq B) * R.ofQ (mq B)) := rmul_le2 h h hB0 e0
  have h3 : R.Le (R.exp x * R.exp x * R.exp x) (R.ofQ (mq B) * R.ofQ (mq B) * R.ofQ (mq B)) :=
    rmul_le2 h2 h (R.mul_nonneg hB0 hB0) e0
  have ex : R.Eqv (R.exp (x + x + x)) (R.exp x * R.exp x * R.exp x) :=
    R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.exp_add _ _) (R.eqv_refl _))
  refine R.le_of_eqv_of_le ex (R.le_trans h3 (R.le_of_eqv ?_))
  refine R.eqv_trans (R.mul_respects (ofQ_mulE _ _) (R.eqv_refl _)) (R.eqv_trans (ofQ_mulE _ _) (R.ofQ_eqv ?_))
  unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring

/-- `r = (103/2)·qpiU/9`. -/
abbrev a2p_r : Q := ⟨1617920216604, 180000000000, by decide⟩

set_option maxRecDepth 100000 in
/-- **`e^r ≤ 8010`.** -/
theorem a2p_exp_r : R.Le (R.exp (R.ofQ a2p_r)) (R.ofQ (mq 8010)) :=
  R.le_trans (R.exp_ofQ_le _ (K := 40) (by decide)) (R.ofQ_le (by decide +kernel))

/-- `(103/4)·qpiU + (103/4)·qpiU`. -/
abbrev a2p_qa : Q := ⟨103, 4, by decide⟩ * qpiU + ⟨103, 4, by decide⟩ * qpiU

/-- **`e^{(103/2)·qpiU} ≤ 8010⁹`.** -/
theorem a2p_exp_qa : R.Le (R.exp (R.ofQ a2p_qa)) (R.ofQ (mq (8010 * 8010 * 8010 * (8010 * 8010 * 8010) * (8010 * 8010 * 8010)))) := by
  have h1 := a2p_exp3 a2p_exp_r
  have h2 := a2p_exp3 h1
  refine R.le_of_eqv_of_le (R.exp_respects ?_) h2
  exact RE.eqv [] (e1 := .const a2p_qa)
    (e2 := .add (.add (.add (.add (.const a2p_r) (.const a2p_r)) (.const a2p_r))
      (.add (.add (.const a2p_r) (.const a2p_r)) (.const a2p_r))) (.add (.add (.const a2p_r) (.const a2p_r)) (.const a2p_r)))
    fun _ => by simp only [RE.ev]; decide

set_option maxRecDepth 100000 in
/-- The exponent `½ log 27 + π|y|` for `|y| ≤ 103/4`: `e^X ≤ 27·8010⁹`. -/
theorem a2p_expX {y : R} (hy : R.Le (R.abs y) (R.ofQ ⟨103, 4, by decide⟩)) :
    R.Le (R.exp (R.ofQ (invSucc 1) * R.lnat 26 + (R.abs y * R.piHalf + R.abs y * R.piHalf)))
      (R.ofQ (mq 27) * R.ofQ (mq (8010 * 8010 * 8010 * (8010 * 8010 * 8010) * (8010 * 8010 * 8010)))) := by
  have hL := R.lnat_nonneg 26
  have hhalf : R.Le (R.ofQ (invSucc 1) * R.lnat 26) (R.lnat 26) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.lnat 26] (e1 := .mul (.const (invSucc 1)) (.var 0))
      (e2 := .add (.mul (.const (invSucc 1)) (.var 0)) (.const 0)) fun _ => by qrh))
      (R.le_trans (R.add_le_add (R.le_refl _) (R.mul_nonneg (R.ofQ_le (invSucc_nonneg 1)) hL)) (R.le_of_eqv ?_))
    exact RE.eqv [R.lnat 26] (e1 := .add (.mul (.const (invSucc 1)) (.var 0)) (.mul (.const (invSucc 1)) (.var 0)))
      (e2 := .var 0) fun _ => by qrh
  have hp : R.Le (R.abs y * R.piHalf) (R.ofQ ⟨103, 4, by decide⟩ * R.ofQ qpiU) :=
    rmul_le2 hy piHalf_le_cert (R.ofQ_le (by decide : Q.Le 0 ⟨103, 4, by decide⟩))
      (R.le_trans (R.ofQ_le (by decide : Q.Le 0 1)) R.one_le_piHalf)
  have hb1 := R.add_le_add hp hp
  have hq : R.Eqv (R.ofQ ⟨103, 4, by decide⟩ * R.ofQ qpiU + R.ofQ ⟨103, 4, by decide⟩ * R.ofQ qpiU) (R.ofQ a2p_qa) :=
    R.eqv_trans (R.add_respects (ofQ_mulE _ _) (ofQ_mulE _ _)) R.ofQ_add
  have hb := R.le_trans hb1 (R.le_of_eqv hq)
  have e1 : R.Le (R.exp (R.ofQ (invSucc 1) * R.lnat 26)) (R.ofQ (mq 27)) :=
    R.le_trans (R.exp_mono hhalf) (R.le_of_eqv (R.exp_lnat 26))
  have e2 : R.Le (R.exp (R.abs y * R.piHalf + R.abs y * R.piHalf)) (R.ofQ (mq (8010 * 8010 * 8010 * (8010 * 8010 * 8010) * (8010 * 8010 * 8010)))) :=
    R.le_trans (R.exp_mono hb) a2p_exp_qa
  exact R.le_of_eqv_of_le (R.exp_add _ _) (rmul_le2 e1 e2 (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _))

/-- `1/(c+1) ≤ e^{−X}` from `e^X ≤ c + 1`. -/
theorem a2p_exp_neg {X : R} {c : Nat} (h : R.Le (R.exp X) (R.ofQ (mq (c + 1)))) :
    R.Le (R.ofQ (invSucc c)) (R.exp (-X)) := by
  have hm := R.exp_mul_exp_neg X
  refine R.le_cancel (c := 0) (X := R.ofQ (mq (c + 1))) (R.ofQ_le ?_) (R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.le_of_eqv
    (R.eqv_symm hm)) (R.mul_le_mul_nonneg h (R.exp_nonneg _))))
  · unfold Q.Le invSucc mq ofInt; simp only; push_cast; omega
  · refine R.eqv_trans (ofQ_mulE _ _) (R.ofQ_eqv ?_)
    unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; push_cast; iring

/-- The `Γ`-factor index: `gP = 2·10²⁰`. -/
abbrev a2p_g : Nat := 200000000000000000000

/-- `M = 27·8010⁹ − 1`. -/
abbrev a2p_M : Nat := 3664851729713153981038274426999999999

/-- **`‖π^{−w}Γ(w)‖ ≥ 1/(2·10²⁰ + 1)`** on `¼ ≤ Re w ≤ 1`, `1 ≤ |w|² ≤ 27²`, `|Im w| ≤ 103/4`, `|Re ρ(w)| ≤ ¼`. -/
theorem a2p_EG {S : Nat} {w : Cx} (hd : R.Le (R.ofQ (invSucc (2 * 1 + 1))) w.re) (hS : R.Le (norm w) (R.ofQ (mq S)))
    (hre1 : R.Le w.re (R.ofQ (mq 1)))
    (hsq1 : R.Le (R.ofQ 1) ((wk w 0).re * (wk w 0).re + (wk w 0).im * (wk w 0).im))
    (hρ : R.Le (R.abs (rhoA hd).re) (R.ofQ (rhoBd 0)))
    (hN : R.Le ((wk w 0).re * (wk w 0).re + (wk w 0).im * (wk w 0).im) (R.ofQ (mq (26 + 1)) * R.ofQ (mq (26 + 1))))
    (him : R.Le (R.abs w.im) (R.ofQ ⟨103, 4, by decide⟩)) :
    R.Le (R.ofQ (invSucc a2p_g)) (norm (exp (-(w * ofR R.lpi)) * Gam (2 * 1 + 1) S w hd hS)) := by
  have hG := a2p_gam hd hS hre1 hsq1 hρ hN
  have hX := a2p_expX him
  have hX' : R.Le (R.exp (R.ofQ (invSucc 1) * R.lnat 26 + (R.abs w.im * R.piHalf + R.abs w.im * R.piHalf)))
      (R.ofQ (mq (a2p_M + 1))) :=
    R.le_trans hX (R.le_of_eqv (R.eqv_trans (ofQ_mulE _ _) (R.ofQ_eqv (by decide))))
  have hn := a2p_exp_neg hX'
  have hsq : R.Le (R.ofQ (invSucc a2p_g) * R.ofQ (invSucc a2p_g)) (norm (exp (-(w * ofR R.lpi)) * Gam (2 * 1 + 1) S w hd hS) *
      norm (exp (-(w * ofR R.lpi)) * Gam (2 * 1 + 1) S w hd hS)) := by
    refine R.le_trans ?_ (R.le_trans hG (normSq_le_norm_sq _))
    refine R.le_trans ?_ (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg _)) hn)
    exact R.le_trans (R.le_of_eqv (ofQ_mulE _ _)) (R.le_trans (R.ofQ_le (by decide)) (R.le_of_eqv (R.eqv_symm (ofQ_mulE _ _))))
  exact le_of_sq_le_nn (norm_nonneg _) (R.ofQ_le (invSucc_nonneg _)) hsq

/-! ## `|ξ|` on the boundary of `r₅₁₅` -/

/-- **`|ξ(w)| ≥ (1/32)·(1/(k+1))·(1/(g+1))·(1/(e₃+1))`** from a bound on `‖π^{−w}Γ(w)‖` and `Re ζ(2w)`. -/
theorem a2p_xi_low {S e3 S3 k g : Nat} {w : Cx} (hw : FD 3 S k w)
    (hζ : LD e3 S3 (zetaC 3 (S + S) (w + w) (FD_cdom hw).1.1 (FD_cdom hw).1.2 ⟨k, (FD_cdom hw).2⟩))
    (hEG : R.Le (R.ofQ (invSucc g)) (norm (exp (-(w * ofR R.lpi)) * Gam 3 S w (FD_gd hw).1 (FD_gd hw).2))) :
    R.Le (R.ofQ (invSucc 31 * (invSucc k * (invSucc g * invSucc e3)))) (norm (Xi w)) := by
  have hx := Xi_strip hw
  have hwn : R.Le (R.ofQ (invSucc 3)) (norm w) := R.le_trans hw.1 (re_le_norm w)
  have hζn : R.Le (R.ofQ (invSucc e3)) (norm (zetaC 3 (S + S) (w + w) (FD_cdom hw).1.1 (FD_cdom hw).1.2
    ⟨k, (FD_cdom hw).2⟩)) := R.le_trans hζ.1 (re_le_norm _)
  have hk : R.Le (R.ofQ (invSucc k)) (norm (w + -hf)) := hw.2.2
  have h2n : R.Le (R.ofQ 2) (norm (ofR (R.ofQ 2))) :=
    R.le_of_eqv (R.eqv_symm (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (ofInt_nonneg 2)))))
  have nn : ∀ q : Q, Q.Le 0 q → R.Le (R.ofQ 0) (R.ofQ q) := fun q hq => R.ofQ_le hq
  have q3 := invSucc_nonneg 3
  have qk := invSucc_nonneg k
  have qg := invSucc_nonneg g
  have qe := invSucc_nonneg e3
  have q1 := invSucc_nonneg 1
  have L1 := rmul_le2 hwn hk (norm_nonneg _) (nn _ qk)
  have L2 := R.le_trans (R.mul_le_mul_left' (nn _ q1) L1) (norm_mul_ge w (w + -hf))
  have L3 := rmul_le2 h2n L2 (norm_nonneg _) (nn _ (Q.mul_nonneg q1 (Q.mul_nonneg q3 qk)))
  have L4 := R.le_trans (R.mul_le_mul_left' (nn _ q1) L3) (norm_mul_ge _ _)
  have R3 := rmul_le2 hEG hζn (norm_nonneg _) (nn _ qe)
  have R4 := R.le_trans (R.mul_le_mul_left' (nn _ q1) R3) (norm_mul_ge _ _)
  have F := rmul_le2 L4 R4 (norm_nonneg _) (nn _ (Q.mul_nonneg q1 (Q.mul_nonneg qg qe)))
  have hfin := R.le_trans (R.mul_le_mul_left' (nn _ q1) F) (R.le_of_le_of_eqv (norm_mul_ge _ _)
    (norm_respects (eqv_symm hx)))
  refine R.le_trans (R.le_of_eqv ?_) hfin
  exact RE.eqv [] (e1 := .const (invSucc 31 * (invSucc k * (invSucc g * invSucc e3))))
    (e2 := .mul (.const (invSucc 1)) (.mul (.mul (.const (invSucc 1)) (.mul (.const 2) (.mul (.const (invSucc 1))
      (.mul (.const (invSucc 3)) (.const (invSucc k)))))) (.mul (.const (invSucc 1)) (.mul (.const (invSucc g))
      (.const (invSucc e3))))))
    fun v => by qrpr

/-- `|w|² ≥ 1` from `Re w ≥ 1`. -/
theorem a2p_sq1_re {w : Cx} (h : R.Le (R.ofQ 1) w.re) :
    R.Le (R.ofQ 1) ((wk w 0).re * (wk w 0).re + (wk w 0).im * (wk w 0).im) := by
  have h' : R.Le (R.ofQ 1) (wk w 0).re := R.le_trans h (R.le_of_eqv (R.eqv_symm (wk_zero w).1))
  have h1 : R.Le (R.ofQ 1 * R.ofQ 1) ((wk w 0).re * (wk w 0).re) :=
    rmul_le2 h' h' (R.le_trans (R.ofQ_le (by decide)) h') (R.ofQ_le (by decide))
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1) (e2 := .add (.mul (.const 1) (.const 1)) (.const 0))
    fun _ => by simp only [RE.ev]; decide)) (R.add_le_add h1 (R.mul_self_nonneg _))

/-- `|w|² ≥ 1` from `Im w ≥ 1`. -/
theorem a2p_sq1_im {w : Cx} (h : R.Le (R.ofQ 1) w.im) :
    R.Le (R.ofQ 1) ((wk w 0).re * (wk w 0).re + (wk w 0).im * (wk w 0).im) := by
  have h' : R.Le (R.ofQ 1) (wk w 0).im := R.le_trans h (R.le_of_eqv (R.eqv_symm (wk_zero w).2))
  have h1 : R.Le (R.ofQ 1 * R.ofQ 1) ((wk w 0).im * (wk w 0).im) :=
    rmul_le2 h' h' (R.le_trans (R.ofQ_le (by decide)) h') (R.ofQ_le (by decide))
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1) (e2 := .add (.const 0) (.mul (.const 1) (.const 1)))
    fun _ => by simp only [RE.ev]; decide)) (R.add_le_add (R.mul_self_nonneg _) h1)

/-- `|w|² ≤ 27²` from `|Re w| ≤ 1`, `|Im w| ≤ 103/4`. -/
theorem a2p_sqN {w : Cx} (hre : R.Le (R.abs w.re) (R.ofQ 1)) (him : R.Le (R.abs w.im) (R.ofQ ⟨103, 4, by decide⟩)) :
    R.Le ((wk w 0).re * (wk w 0).re + (wk w 0).im * (wk w 0).im) (R.ofQ (mq (26 + 1)) * R.ofQ (mq (26 + 1))) := by
  have hre' : R.Le (R.abs (wk w 0).re) (R.ofQ 1) := R.le_trans (R.le_of_eqv (R.abs_respects (wk_zero w).1)) hre
  have him' : R.Le (R.abs (wk w 0).im) (R.ofQ ⟨103, 4, by decide⟩) :=
    R.le_trans (R.le_of_eqv (R.abs_respects (wk_zero w).2)) him
  have a1 : R.Le ((wk w 0).re * (wk w 0).re) (R.ofQ 1 * R.ofQ 1) :=
    R.le_trans (R.le_of_eqv (R.eqv_symm (st_abs_sq _))) (rmul_le2 hre' hre' (R.ofQ_le (by decide)) (R.abs_nonneg _))
  have a2 : R.Le ((wk w 0).im * (wk w 0).im) (R.ofQ ⟨103, 4, by decide⟩ * R.ofQ ⟨103, 4, by decide⟩) :=
    R.le_trans (R.le_of_eqv (R.eqv_symm (st_abs_sq _)))
      (rmul_le2 him' him' (R.ofQ_le (by decide : Q.Le 0 ⟨103, 4, by decide⟩)) (R.abs_nonneg _))
  refine R.le_trans (R.add_le_add a1 a2) (R.le_trans (R.le_of_eqv (R.add_respects (ofQ_mulE _ _) (ofQ_mulE _ _)))
    (R.le_trans (R.le_of_eqv R.ofQ_add) (R.le_trans (R.ofQ_le (by decide +kernel)) (R.le_of_eqv (R.eqv_symm (ofQ_mulE _ _))))))

/-- The boundary constant `cP = 256·(2·10²⁰ + 1)`. -/
abbrev a2p_c : Nat := 51200000000000000000256

theorem a2p_vp_re (t : R) : R.Eqv (vp r515.x2 r515.y1 r515.y2 t).re (R.ofQ 1) := R.ofQ_eqv (by decide)

theorem a2p_vp_im (t : R) : R.Le (R.abs (vp r515.x2 r515.y1 r515.y2 t).im) (R.ofQ ⟨103, 4, by decide⟩) :=
  R.abs_le_of_both (R.le_trans (R.clampQ_hi (by decide) t) (R.le_of_eqv (R.ofQ_eqv (by decide))))
    (R.le_trans (R.neg_le_neg (R.clampQ_lo _ _ t)) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const r515.y1))
      (e2 := .const ⟨103, 4, by decide⟩) fun _ => by simp only [RE.ev]; decide)))

/-- **`|ξ| ≥ 1/(cP+1)` on the right side `Re w = 1`.** -/
theorem a2p_right_low (t : R) : R.Le (R.ofQ (invSucc a2p_c)) (norm (Xi (vp r515.x2 r515.y1 r515.y2 t))) := by
  have hw := vpc_FD r515_bd r515_bd.x2 (by decide) (k := 1) (by decide) t
  have hre : R.Le (R.ofQ 1) (vp r515.x2 r515.y1 r515.y2 t).re := R.le_of_eqv (R.eqv_symm (a2p_vp_re t))
  have hEG := a2p_EG (FD_gd hw).1 (FD_gd hw).2 (R.le_trans (R.le_of_eqv (a2p_vp_re t)) (R.ofQ_le (by decide)))
    (a2p_sq1_re hre) (rhoA_re_bd' (FD_gd hw).1 (Y' := 0) (R.le_trans (R.ofQ_le (by decide)) hre))
    (a2p_sqN (R.le_of_eqv (R.eqv_trans (R.abs_respects (a2p_vp_re t)) (R.eqv_trans (R.abs_ofQ_eqv _)
      (R.ofQ_eqv (by decide))))) (a2p_vp_im t)) (a2p_vp_im t)
  exact R.le_trans (R.ofQ_le (by decide +kernel)) (a2p_xi_low hw (hζR515 t) hEG)

/-- **`|ξ| ≥ 1/(cP+1)` on the left side**, by symmetry. -/
theorem a2p_left_low (t : R) : R.Le (R.ofQ (invSucc a2p_c)) (norm (Xi (vp r515.x1 r515.y1 r515.y2 t))) :=
  R.le_of_le_of_eqv (a2p_right_low t) (R.eqv_trans (R.eqv_symm (norm_conj _)) (R.eqv_trans
    (norm_respects (cj_Xi _)) (R.eqv_trans (norm_respects (Xi_respects (eqv_symm (left_refl515 t))))
      (norm_respects (Xi_symm _)))))

theorem a2p_hp_im (t : R) : R.Eqv (hp r515.y2 (invSucc 3) r515.x2 t).im (R.ofQ ⟨103, 4, by decide⟩) := R.ofQ_eqv (by decide)

/-- **`|ξ| ≥ 1/(cP+1)` on the top side over `[1/4, 1]`.** -/
theorem a2p_top_low_hp (t : R) : R.Le (R.ofQ (invSucc a2p_c)) (norm (Xi (hp r515.y2 (invSucc 3) r515.x2 t))) := by
  have hw := hpc_FD r515_bd r515_bd.y2 (k := 1) (by decide) (by decide) (by decide) t
  have him1 : R.Le (R.ofQ 1) (hp r515.y2 (invSucc 3) r515.x2 t).im :=
    R.le_trans (R.ofQ_le (by decide)) (R.le_of_eqv (R.eqv_symm (a2p_hp_im t)))
  have hre1 : R.Le (hp r515.y2 (invSucc 3) r515.x2 t).re (R.ofQ (mq 1)) :=
    R.le_trans (R.clampQ_hi (by decide) t) (R.ofQ_le (by decide))
  have hreA : R.Le (R.abs (hp r515.y2 (invSucc 3) r515.x2 t).re) (R.ofQ 1) :=
    R.abs_le_of_both (R.le_trans (R.clampQ_hi (by decide) t) (R.ofQ_le (by decide)))
      (R.le_trans (R.neg_le_neg (R.clampQ_lo _ _ t)) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (invSucc 3)))
        (e2 := .const (-invSucc 3)) fun _ => by simp only [RE.ev]; decide)) (R.ofQ_le (by decide))))
  have himA : R.Le (R.abs (hp r515.y2 (invSucc 3) r515.x2 t).im) (R.ofQ ⟨103, 4, by decide⟩) :=
    R.le_of_eqv (R.eqv_trans (R.abs_respects (a2p_hp_im t)) (R.eqv_trans (R.abs_ofQ_eqv _) (R.ofQ_eqv (by decide))))
  have hEG := a2p_EG (FD_gd hw).1 (FD_gd hw).2 hre1 (a2p_sq1_im him1)
    (rhoA_re_bd (FD_gd hw).1 (Y' := 0) (R.le_trans (R.ofQ_le (by decide)) him1)) (a2p_sqN hreA himA) himA
  exact R.le_trans (R.ofQ_le (by decide +kernel)) (a2p_xi_low hw (hζT515 t) hEG)

/-- `|ξ(x + i·103/4)| ≥ 1/(cP+1)` for `1/4 ≤ x ≤ 1`. -/
theorem a2p_top_low_pt {x : R} (h1 : R.Le (R.ofQ (invSucc 3)) x) (h2 : R.Le x (R.ofQ r515.x2)) :
    R.Le (R.ofQ (invSucc a2p_c)) (norm (Xi ⟨x, R.ofQ r515.y2⟩)) :=
  R.le_of_le_of_eqv (a2p_top_low_hp x) (norm_respects (Xi_respects ⟨R.clampQ_eqv h1 h2, R.eqv_refl _⟩))

theorem a2p_top_low_all {x : R} (h1 : R.Le (R.ofQ r515.x1) x) (h2 : R.Le x (R.ofQ r515.x2)) :
    R.Le (R.ofQ (invSucc a2p_c)) (norm (Xi ⟨x, R.ofQ r515.y2⟩)) := by
  refine R.le_of_le_add_small (c := 1) fun n => ?_
  obtain ⟨w, hw⟩ : ∃ w : Nat, ∀ z z' : Cx, Ball 27 z → Ball 27 z' → R.Le (norm (z + -z')) (R.ofQ (invSucc w)) →
      R.Le (norm (Xi z + -Xi z')) (R.ofQ (invSucc n)) := ⟨_, Xi_ucs 27 n⟩
  -- the gap: `a = 1/4 − δ`, `δ = 1/(2w+2)`, `2δ = 1/(w+1)`
  have hlt : Q.Lt ((invSucc 3 + -invSucc (2 * w + 1)) + (invSucc (4 * w + 4) + invSucc (4 * w + 4))) (invSucc 3) :=
    Q.lt_of_lt_of_le (Q.add_lt_add_of_lt_of_le (two_invSucc_lt w) (Q.le_refl (invSucc 3 + -invSucc (2 * w + 1))) |>
      fun h => Q.lt_of_le_of_lt (Q.le_of_eqv_of_le (by
        unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring) (Q.le_refl _)) h)
      (Q.le_of_eqv_of_le (by unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring :
        Q.Eqv (invSucc 3) (invSucc (2 * w + 1) + (invSucc 3 + -invSucc (2 * w + 1)))) (Q.le_refl _))
  rcases (ltQ (a := invSucc 3 + -invSucc (2 * w + 1)) (b := invSucc 3) (4 * w + 4) hlt).cotrans x with hA | hB
  · -- `x > 1/4 − δ`: compare with `x' = clamp x ∈ [1/4, 1]`, `|x − x'| ≤ 2δ = 1/(w+1)`
    have hx' : R.Eqv (R.clampQ (invSucc 3) r515.x2 x) (R.clampLo (invSucc 3) x) := R.clampLo_respects (R.clampHi_eqv h2)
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
    have hdist : R.Le (R.abs (x + -R.clampQ (invSucc 3) r515.x2 x)) (R.ofQ (invSucc w)) := by
      refine R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [x, R.clampQ (invSucc 3) r515.x2 x, x + R.ofQ (invSucc (2 * w + 1))]
        (e1 := .add (.var 0) (.neg (.var 1))) (e2 := .add (.add (.var 0) (.neg (.var 2))) (.add (.var 2) (.neg (.var 1))))
        fun v => by qringc))) (R.le_trans (R.abs_add_le _ _) ?_)
      refine R.le_trans (R.add_le_add (R.le_of_eqv hδ) (R.le_trans (R.le_of_eqv (R.abs_respects (R.add_respects
        (R.eqv_symm hcl) (R.neg_respects hx')))) (R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv
        [R.clampLo (invSucc 3) (x + R.ofQ (invSucc (2 * w + 1))), R.clampLo (invSucc 3) x]
        (e1 := .add (.var 0) (.neg (.var 1))) (e2 := .neg (.add (.var 1) (.neg (.var 0)))) fun v => by qringc)))
        (R.le_trans (R.le_of_eqv (R.abs_neg_eqv _)) (R.le_trans hlip (R.le_of_eqv hδ)))))) ?_
      exact R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (invSucc_double w)))
    have hz' := a2p_top_low_pt (R.clampQ_lo _ _ x) (R.clampQ_hi (by decide) x)
    have hnear : R.Le (norm ((⟨x, R.ofQ r515.y2⟩ : Cx) + -⟨R.clampQ (invSucc 3) r515.x2 x, R.ofQ r515.y2⟩))
        (R.ofQ (invSucc w)) := by
      change R.Le (R.abs (x + -R.clampQ (invSucc 3) r515.x2 x) + R.abs (R.ofQ r515.y2 + -R.ofQ r515.y2)) _
      refine R.le_trans (R.add_le_add hdist (R.le_of_eqv (R.eqv_trans (R.abs_respects (RE.eqv [R.ofQ r515.y2]
        (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0) fun v => by qringc)) (R.eqv_trans (R.abs_ofQ_eqv _)
        (R.ofQ_eqv (by decide : Q.Eqv (Q.abs 0) 0)))))) (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (by
          unfold Q.Eqv; simp only [add_num, add_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]
          push_cast; iring : Q.Eqv (invSucc w + 0) (invSucc w)))))
    have hU := hw _ _ (ball27 h1 h2) (ball27 (R.le_trans (R.ofQ_le (by decide)) (R.clampQ_lo _ _ x))
      (R.clampQ_hi (by decide) x)) hnear
    -- `|ξ(x')| ≤ |ξ(x)| + |ξ(x) − ξ(x')|`
    refine R.le_trans hz' (R.le_trans (R.le_of_eqv (norm_respects (subback_alg _ (Xi ⟨x, R.ofQ r515.y2⟩))))
      (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_refl _) (R.le_trans (R.le_of_eqv (norm_sub_comm _ _))
        (R.le_trans hU (R.ofQ_le (Q.le_of_eqv_of_le (by
          unfold Q.Eqv ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring :
          Q.Eqv (ofInt 1 * invSucc n) (invSucc n)) (Q.le_refl _))))))))
  · -- `x < 1/4`: reflect to `½ − x ∈ [1/4, 1]`
    have h1' : R.Le (R.ofQ (invSucc 3)) (R.ofQ (invSucc 1) + -x) :=
      R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 3)) (e2 := .add (.const (invSucc 1)) (.neg (.const (invSucc 3))))
        fun v => by simp only [RE.ev]; decide)) (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.le_of_lt hB)))
    have h2' : R.Le (R.ofQ (invSucc 1) + -x) (R.ofQ r515.x2) :=
      R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg h1)) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const (invSucc 1)) (.neg (.const ⟨-1, 2, by decide⟩))) (e2 := .const 1) fun v => by simp only [RE.ev]; decide))
    exact R.le_trans (R.le_of_le_of_eqv (a2p_top_low_pt h1' h2') (R.eqv_symm (xi_refl_norm x (R.ofQ r515.y2))))
      (R.le_trans (R.le_of_eqv (RE.eqv [norm (Xi ⟨x, R.ofQ r515.y2⟩)] (e1 := .var 0) (e2 := .add (.var 0) (.const 0))
        fun v => by qringc)) (R.add_le_add (R.le_refl _) (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)))))


/-- **`|ξ| ≥ 1/(cP+1)` on `∂r₅₁₅`**, `cP = 256·(2·10²⁰ + 1)`. -/
theorem a2p_low : BdLowF r515 Xi a2p_c := fun t =>
  ⟨R.le_of_le_of_eqv (a2p_top_low_all (R.clampQ_lo _ _ t) (R.clampQ_hi (by decide) t))
      (R.eqv_symm (R.eqv_trans (norm_respects (Xi_respects (bot_conj t)))
        (R.eqv_trans (norm_respects (eqv_symm (cj_Xi _))) (norm_conj _)))),
   a2p_top_low_all (R.clampQ_lo _ _ t) (R.clampQ_hi (by decide) t), a2p_left_low t, a2p_right_low t⟩

/-! ## The count at the new index, and the theorem -/

/-- **The count of `ξ` in `r₅₁₅` at the index `cP`**: 20 zeros (W581), moved from `c₅₁₅` through `max`. -/
theorem a2p_count : Eqv (windI (xiHolo r515_bd) (2 * (2 * a2p_c + 1) + 1 + 1) r515_bd) (c2pi * ofR (R.ofQ (mq 20))) := by
  have e1 := windI_mod (xiHolo r515_bd) (Nat.le_refl _) (a2f_idx' a2p_c (2048 * (GLA (26 + 26) + 1))) r515_bd low515
  have e2 := windI_mod (xiHolo r515_bd) (Nat.le_refl _) (a2f_idx a2p_c (2048 * (GLA (26 + 26) + 1))) r515_bd a2p_low
  exact eqv_trans e2 (eqv_trans (eqv_symm e1) count_515)

/-- `|ξ(w)| ≥ a2fC(cP)·δ` below height 50. -/
theorem xi_A2print_c {δ : Q} (hδ0 : Q.Le 0 δ) (hδ1 : Q.Le δ (invSucc 15)) {w : Cx}
    (hre : R.Le (R.ofQ δ) (R.abs (w.re + -R.ofQ (invSucc 3))))
    (hlo : R.Le (R.ofQ (-invSucc 3)) w.re) (hhi : R.Le w.re (R.ofQ (mq 3 * invSucc 3)))
    (him1 : R.Le (R.ofQ (-mq 25)) w.im) (him2 : R.Le w.im (R.ofQ (mq 25))) :
    R.Le (R.ofQ (a2fC a2p_c * δ)) (norm (Xi w)) :=
  xi_A2fin_gen a2p_low a2p_count hδ0 hδ1 hre hlo hhi him1 him2

/-- `10⁻⁸⁹`. -/
abbrev a2p_qA : Q := ⟨1, 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, by decide⟩

set_option maxRecDepth 100000 in
/-- **`a2fC(cP) ≥ 10⁻⁸⁹`** (it is `≈ 6.3·10⁻⁸⁹`). -/
theorem a2p_C_ge : Q.Le a2p_qA (a2fC a2p_c) := by decide +kernel

/-- **A2 at finite height with a printable constant**: for every rational `0 ≤ δ ≤ 1/16` and every `w` with
  `δ ≤ |Re w − ¼|`, `−¼ ≤ Re w ≤ ¾`, `|Im w| ≤ 25` (in `s = 2w`: `|Im s| ≤ 50`, `−½ ≤ Re s ≤ 3/2`),
  `|ξ(w)| ≥ δ/10⁸⁹`. No hypothesis. -/
theorem xi_A2print {δ : Q} (hδ0 : Q.Le 0 δ) (hδ1 : Q.Le δ (invSucc 15)) {w : Cx}
    (hre : R.Le (R.ofQ δ) (R.abs (w.re + -R.ofQ (invSucc 3))))
    (hlo : R.Le (R.ofQ (-invSucc 3)) w.re) (hhi : R.Le w.re (R.ofQ (mq 3 * invSucc 3)))
    (him1 : R.Le (R.ofQ (-mq 25)) w.im) (him2 : R.Le w.im (R.ofQ (mq 25))) :
    R.Le (R.ofQ (a2p_qA * δ)) (norm (Xi w)) := by
  refine R.le_trans ?_ (xi_A2print_c hδ0 hδ1 hre hlo hhi him1 him2)
  exact R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mulE _ _))) (R.le_trans
    (R.mul_le_mul_nonneg (R.ofQ_le a2p_C_ge) (R.ofQ_le hδ0)) (R.le_of_eqv (ofQ_mulE _ _)))

end Cx

end TDLean.Constructive
