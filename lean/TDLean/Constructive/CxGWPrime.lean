/-
  TDLean.Constructive.CxGWPrime -- **W912: the prime terms of the explicit formula for an admissible weight**
  (move 10, family certificates).

  For an admissible weight `A` (`Cx.AdmW`, W909) and its weight in `w`, `Cx.adW A` (W911), on the right edge
  `rE t = 3/4 + it`:
  * `Cx.adW_rE`: `adW A (rE t) = A.H(−2t + i)`; **`Cx.adW_rE_bd`**: `‖adW A (rE t)‖ ≤ C_H/(n+1)²` for `|t| ≥ n`
    (from `A.dec`, the strip `|Im z| ≤ 1`);
  * `Cx.gwpF A m t = Λ(m+1)·adW A (rE t)·(m+1)^{−2 rE t}`, the product bound `Cx.gwpF_tpb`, line data `Cx.gwpF_loc`
    (`adW A · e^{cw}` is entire), `Cx.gwpF_sum` (the sum is `adW A·L(2w)`, `L = −ζ′/ζ`);
  * **`Cx.gwPrimeT A m`** `= ∫ gwpF A m` (named); **`Cx.gwPrimeT_line`**: it equals
    `Λ(n)·e^{−log n/2}·½·∫ A.H(x+i) e^{i log n (x+i)} dx` for any line data (the form in which the spline transform
    of W910 evaluates it);
  * **`Cx.gprime_sum`**: `∫ adW A (rE t)·L(2 rE t) dt = Σ_{m ≤ M} gwPrimeT A m` when the terms beyond `M` vanish.

  The W861/W862 statements for `tfW`, made generic. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxGWSym
import TDLean.Constructive.CxWeilPsi
import TDLean.Constructive.CxPsiResA
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The weight on the right edge -/

theorem adW_rE (A : AdmW) (t : R) : Eqv (adW A (rE t)) (A.H ⟨R.ofQ (qr 2 0) * -t, R.ofQ (mq 1)⟩) := by
  have e : Eqv (wC * rE t + wD) (-(⟨R.ofQ (qr 2 0) * -t, R.ofQ (mq 1)⟩ : Cx)) :=
    ⟨RE.eqv [t] (e1 := .add (.add (.mul (.const 0) (.const (invSucc 3 + invSucc 1))) (.neg (.mul (.const (-mq 2)) (.var 0))))
        (.const 0)) (e2 := .neg (.mul (.const (qr 2 0)) (.neg (.var 0)))) fun v => by qrc,
      RE.eqv [t] (e1 := .add (.add (.mul (.const 0) (.var 0)) (.mul (.const (-mq 2)) (.const (invSucc 3 + invSucc 1))))
        (.const (invSucc 1))) (e2 := .neg (.const (mq 1))) fun v => by qrc⟩
  exact eqv_trans (A.ent.eF e) (A.even _)

theorem gw_im1 : R.Le (R.abs (R.ofQ (mq 1))) (R.ofQ (mq 1)) :=
  R.le_of_eqv (R.abs_ofQ_eqv _)

/-- **`‖adW A (3/4 + it)‖ ≤ C_H/(n+1)²`** for `|t| ≥ n`. -/
theorem adW_rE_bd (A : AdmW) {t : R} {n : Nat} (hn : R.Le (R.ofQ (mq n)) (R.abs t)) :
    R.Le (norm (adW A (rE t))) (R.ofQ (mq A.CH * (invSucc n * invSucc n))) := by
  refine R.le_trans (R.le_of_eqv (norm_respects (adW_rE A t))) ?_
  generalize hz : (⟨R.ofQ (qr 2 0) * -t, R.ofQ (mq 1)⟩ : Cx) = z
  have hzre : R.Eqv z.re (R.ofQ (qr 2 0) * -t) := by rw [← hz]; exact R.eqv_refl _
  have hzim : R.Eqv z.im (R.ofQ (mq 1)) := by rw [← hz]; exact R.eqv_refl _
  have hd := A.dec z (R.le_trans (R.le_of_eqv (R.abs_respects hzim)) gw_im1)
  have hx2 : R.Le (R.ofQ (mq n * mq n)) (z.re * z.re) := by
    have e1 : R.Eqv (R.abs z.re) (R.ofQ (mq 2) * R.abs t) :=
      R.eqv_trans (R.abs_respects hzre) (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.eqv_trans (R.abs_ofQ_eqv _)
        (R.ofQ_eqv (show Q.Eqv (Q.abs (qr 2 0)) (mq 2) by decide))) (R.abs_neg_eqv t)))
    have e2 : R.Le (R.abs t) (R.ofQ (mq 2) * R.abs t) := R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [R.abs t] (e1 := .var 0)
      (e2 := .add (.var 0) (.const 0)) fun v => by qrc)) (R.add_le_add (R.le_refl _) (R.abs_nonneg t))) (R.le_of_eqv
        (RE.eqv [R.abs t] (e1 := .add (.var 0) (.var 0)) (e2 := .mul (.const (mq 2)) (.var 0)) fun v => by qrc))
    exact sq_ge (ofInt_nonneg _) (R.le_trans hn (R.le_trans e2 (R.le_of_eqv (R.eqv_symm e1))))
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

theorem adW_rE_bd0 (A : AdmW) (t : R) : R.Le (norm (adW A (rE t))) (R.ofQ (mq A.CH)) :=
  R.le_trans (adW_rE_bd A (n := 0) (R.le_trans (R.ofQ_le (ofInt_nonneg 0)) (R.abs_nonneg t)))
    (R.le_of_eqv (RE.eqv [] (e1 := .const (mq A.CH * (invSucc 0 * invSucc 0))) (e2 := .const (mq A.CH)) fun v => by
      simp only [RE.ev]; generalize A.CH = c; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring))

/-! ## The pointwise identity -/

/-- **The prime term, pointwise**: `adW A (3/4 + it)·n^{−2w} = e^{−log n/2}·A.H(z)e^{i log n·z}`, `z = −2t + i`. -/
theorem gwP_point (A : AdmW) (t : R) (d : Nat) :
    Eqv (adW A (rE t) * npow (rE t + rE t) d)
      (ofR (R.exp (-(R.lnat d * R.ofQ (invSucc 1)))) * (A.H ⟨R.ofQ (qr 2 0) * -t, R.ofQ (mq 1)⟩ *
        eIm (R.lnat d) ⟨R.ofQ (qr 2 0) * -t, R.ofQ (mq 1)⟩)) := by
  refine eqv_trans (mul_respects (adW_rE A t) (npow_rE t d)) ?_
  generalize A.H ⟨R.ofQ (qr 2 0) * -t, R.ofQ (mq 1)⟩ = X
  generalize eIm (R.lnat d) ⟨R.ofQ (qr 2 0) * -t, R.ofQ (mq 1)⟩ = B
  generalize ofR (R.exp (-(R.lnat d * R.ofQ (invSucc 1)))) = E
  exact CE.eqv [X, B, E] (e1 := .mul (.var 0) (.mul (.var 2) (.var 1))) (e2 := .mul (.var 2) (.mul (.var 0) (.var 1)))
    (fun v => by cering) (fun v => by cering)

/-! ## The terms -/

/-- `Λ(m+1)·adW A (3/4 + it)·(m+1)^{−2w}`. -/
abbrev gwpF (A : AdmW) (m : Nat) (t : R) : Cx := ofR (R.vonM (m + 1)) * (adW A (rE t) * npow (rE t + rE t) m)

theorem gwpF_lam (A : AdmW) (m : Nat) (t : R) : Eqv (gwpF A m t) (adW A (rE t) * lamT (rE t + rE t) m) :=
  CE.eqv [ofR (R.vonM (m + 1)), adW A (rE t), npow (rE t + rE t) m] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
    (e2 := .mul (.var 1) (.mul (.var 0) (.var 2))) (fun v => by cering) (fun v => by cering)

/-- **The product bound** for the prime terms. -/
theorem gwpF_tpb (A : AdmW) : TPB (gwpF A) (A.CH * (2 * (8 * 1 + 8))) (2 * 1 + 1) := by
  intro m n t hn
  refine R.le_trans (R.le_of_eqv (norm_respects (gwpF_lam A m t))) (R.le_trans (norm_mul_le _ _) ?_)
  have a := adW_rE_bd A hn
  have b := lamT_bound (zh_rE t) m
  refine R.le_trans (rmul_le2 a b (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg (invSucc_nonneg _)
    (invSucc_nonneg _)))) (norm_nonneg _)) (R.le_of_eqv ?_)
  generalize R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc (2 * 1 + 1))) m = P
  refine R.eqv_trans ?_ (R.mul_respects (R.eqv_refl _) (R.eqv_symm (r2_eqv n)))
  generalize A.CH = c
  exact RE.eqv [P] (e1 := .mul (.const (mq c * (invSucc n * invSucc n))) (.mul (.const (mq (2 * (8 * 1 + 8)))) (.var 0)))
    (e2 := .mul (.mul (.const (mq (c * (2 * (8 * 1 + 8))))) (.var 0)) (.const (invSucc n * invSucc n))) fun v => by
      simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv mq ofInt
      simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring

/-- The exponent `−2 log n` of `n^{−2w} = e^{cw}`. -/
abbrev gwc (d : Nat) : Cx := ofR (R.ofQ (-mq 2)) * ofR (R.lnat d)

theorem gw_npow_alg (w L : Cx) : Eqv (-((w + w) * L)) (ofR (R.ofQ (-mq 2)) * L * w) :=
  CE.eqv [w, L] (e1 := .neg (.mul (.add (.var 0) (.var 0)) (.var 1))) (e2 := .mul (.mul (.const (-mq 2)) (.var 1)) (.var 0))
    (fun v => by cering) (fun v => by cering)

theorem gw_npow_paE (w : Cx) (d : Nat) : Eqv (npow (w + w) d) (paE (gwc d) w) :=
  eqv_trans (exp_respects (gw_npow_alg w _)) (paE_eqv _ _)

/-- The entire function `adW A (w)·n^{−2w}`. -/
def gwpEnt (A : AdmW) (d : Nat) :=
  Ent.mul (adWEnt A) (paEEnt (gwc d) (norm_le_cxM (gwc d)))

/-- Line data of one term. -/
def gwpF_loc (A : AdmW) (m : Nat) : (ω : Nat → Nat → Nat) ×' LocUC (gwpF A m) ω :=
  have U := locuc_cmul (ofR (R.vonM (m + 1))) (locuc_rE_ent (gwpEnt A m))
  ⟨_, locuc_congr (fun t => mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (eqv_symm (gw_npow_paE _ m)))) U⟩

/-- **`Σ_m Λ(m+1)·adW A·(m+1)^{−2w} = adW A·L(2w)`** pointwise. -/
theorem gwpF_sum (A : AdmW) (t : R) : Eqv (tsumF (gwpF A) (gwpF_tpb A) t) (adW A (rE t) * Lam 1 (rE t + rE t) (zh_rE t)) := by
  refine eqv_trans (dLim_congr _ (lamT_bound (zh_rE t) |> fun hb => dbound_cmul hb) fun m => gwpF_lam A m t) ?_
  exact dLim_cmul _ (lamT_bound (zh_rE t)) _
where
  dbound_cmul {t : R} (hb : DBound (lamT (rE t + rE t)) (2 * (8 * 1 + 8)) (2 * 1 + 1)) :
      DBound (fun m => adW A (rE t) * lamT (rE t + rE t) m) (cxM (adW A (rE t)) * (2 * (8 * 1 + 8))) (2 * 1 + 1) :=
    fun m => R.le_trans (norm_mul_le_of (norm_le_cxM _)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (hb m))
      (R.le_of_eqv (RE.eqv [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc (2 * 1 + 1))) m]
        (e1 := .mul (.const (mq (cxM (adW A (rE t))))) (.mul (.const (mq (2 * (8 * 1 + 8)))) (.var 0)))
        (e2 := .mul (.const (mq (cxM (adW A (rE t)) * (2 * (8 * 1 + 8))))) (.var 0)) fun v => by
          simp only [RE.ev]; generalize cxM (adW A (rE t)) = c; generalize v 0 = x; unfold Q.Eqv mq ofInt
          simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring)))

/-! ## The named prime terms -/

/-- **The prime term** `∫_ℝ Λ(m+1)·adW A (3/4 + it)·(m+1)^{−2(3/4+it)} dt`. -/
def gwPrimeT (A : AdmW) (m : Nat) : Cx := LInt (gwpF A m) (gwpF_loc A m).2 (tdecay_m (gwpF_tpb A) m)

/-- The line function `w ↦ A.H(w + i) e^{iu(w+i)}`. -/
abbrev hLineA (A : AdmW) (u : R) (w : R) : Cx := A.H ⟨w, R.ofQ (mq 1)⟩ * eIm u ⟨w, R.ofQ (mq 1)⟩

theorem gw_half (X : Cx) : Eqv (ofR (R.ofQ (invSucc 1)) * (ofR (R.ofQ (qr 2 0)) * X)) X :=
  ⟨RE.eqv [X.re, X.im] (e1 := .add (.mul (.const (invSucc 1)) (.add (.mul (.const (qr 2 0)) (.var 0))
      (.neg (.mul (.const 0) (.var 1))))) (.neg (.mul (.const 0) (.add (.mul (.const (qr 2 0)) (.var 1))
        (.mul (.const 0) (.var 0)))))) (e2 := .var 0) fun v => by qrc,
    RE.eqv [X.re, X.im] (e1 := .add (.mul (.const (invSucc 1)) (.add (.mul (.const (qr 2 0)) (.var 1))
      (.mul (.const 0) (.var 0)))) (.mul (.const 0) (.add (.mul (.const (qr 2 0)) (.var 0))
        (.neg (.mul (.const 0) (.var 1)))))) (e2 := .var 1) fun v => by qrc⟩

/-- **The prime term as a line integral of the weight**: `gwPrimeT A m = Λ(n)·e^{−log n/2}·½·∫ A.H(x+i)e^{iu(x+i)} dx`,
  `n = m + 1`, `u = log n`, for any line data of the integrand. -/
theorem gwPrimeT_line (A : AdmW) (m : Nat) {ω : Nat → Nat → Nat} {K : Nat}
    (hU : LocUC (hLineA A (R.lnat m)) ω) (hD : TDecay (hLineA A (R.lnat m)) K) :
    Eqv (gwPrimeT A m) (ofR (R.vonM (m + 1)) * (ofR (R.exp (-(R.lnat m * R.ofQ (invSucc 1)))) *
      (ofR (R.ofQ (invSucc 1)) * LInt (hLineA A (R.lnat m)) hU hD))) := by
  have U2 := locuc_sc2 hU
  have D2 := decay_sc2 hD
  have U2n := locuc_neg U2
  have D2n := decay_neg D2
  have Uc := locuc_cmul (ofR (R.exp (-(R.lnat m * R.ofQ (invSucc 1))))) U2n
  have Dc := decay_cmul (ofR (R.exp (-(R.lnat m * R.ofQ (invSucc 1))))) D2n
  have Up := locuc_congr (fun t => eqv_symm (gwP_point A t m)) Uc
  have Dp := decay_congr (fun t => eqv_symm (gwP_point A t m)) Dc
  have k1 := LInt_cmul (ofR (R.vonM (m + 1))) Up Dp (gwpF_loc A m).2 (tdecay_m (gwpF_tpb A) m)
  have c1 := LInt_congr Up Dp Uc Dc (fun t => gwP_point A t m)
  have c2 := LInt_cmul (ofR (R.exp (-(R.lnat m * R.ofQ (invSucc 1))))) U2n D2n Uc Dc
  have c3 := LInt_neg U2 D2 U2n D2n
  have c4 := LInt_scale (p := 2) (q := 0) (by decide) hU hD U2 D2
  refine eqv_trans k1 (mul_respects (eqv_refl _) (eqv_trans c1 (eqv_trans c2 (mul_respects (eqv_refl _) ?_))))
  refine eqv_trans c3 (eqv_trans (eqv_symm (gw_half _)) (mul_respects (eqv_refl _) c4))

/-- **The prime sum on the right edge** for an admissible weight: if the terms beyond `M` vanish,
  `∫_ℝ adW A (3/4 + it)·L(3/2 + 2it) dt = Σ_{m ≤ M} gwPrimeT A m`. -/
theorem gprime_sum (A : AdmW) {M : Nat} (hz : ∀ m, M < m → Eqv (gwPrimeT A m) (ofR (R.ofQ 0)))
    {ω : Nat → Nat → Nat} {K : Nat}
    (hU : LocUC (fun t => adW A (rE t) * Lam 1 (rE t + rE t) (zh_rE t)) ω)
    (hD : TDecay (fun t => adW A (rE t) * Lam 1 (rE t + rE t) (zh_rE t)) K) :
    Eqv (LInt _ hU hD) (dsum (gwPrimeT A) M) := by
  have hUm : ∀ m, LocUC (gwpF A m) (gwpF_loc A m).1 := fun m => (gwpF_loc A m).2
  have c1 := LInt_congr hU hD (locuc_tsum hUm (gwpF_tpb A)) (tdecay_tsum (gwpF_tpb A)) (fun t => eqv_symm (gwpF_sum A t))
  have c2 := LInt_tsum hUm (gwpF_tpb A)
  exact eqv_trans c1 (eqv_trans c2 (dLim_fin _ hz))

end Cx

end TDLean.Constructive
