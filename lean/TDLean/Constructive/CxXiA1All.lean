/-
  TDLean.Constructive.CxXiA1All -- **A1 for `ξ` with the sharp growth, assembled on the whole band.**

  `Cx.xi_sharpD` (W743) gives `|ξ(w)|^{−2} ≪ (N+1)^{1/2}·e^{π Im w}·(T+7)^{1/(n+1)}` in the upper right quadrant above
  height 47, with `|w| ≤ N + 1` a hypothesis. Here: `|w| ≤ T + 2` is derived from the band and `|Im w| ≤ T`
  (`Cx.nsq_le_T`); the lower right quadrant comes from `ξ(w̄) = conj ξ(w)`; the strip `|Im w| ≤ 48` from the full A1 of
  W743 at height 48 (`e^{X} ≥ 1`, `Cx.one_le_expmul`); the left half from `ξ(½ − w) = ξ(w)`. So, from the rate data,
  **`1 ≤ C·e^{½ log(T+2) + π|Im v|}·|ξ(v)|²`** for every `v` with `|Im v| ≤ T` in the band or its mirror
  (`Cx.xi_sharpAllD`), and under RH with `C` as data (**`Cx.xi_sharpAllRH`**), in the δ-form (**`Cx.xi_sharpDeltaRH`**),
  and uniformly in `v`: **`|ξ(v)|^{−2} ≤ C(T)·(T+2)^{1/2}·e^{πT}`** (**`Cx.xi_sharpUnifRH`**), where
  `C(T) = 4000·C_ε(n)·2^{log₂(2T+7)/(n+1)} + C₄₈`. In `s = 2v`: `|ξ(s)|^{−2} ≪ |t|^{1/2+ε} e^{π|t|/2}` on
  `δ ≤ |Re s − ½|`, `Re s ∈ [−1, 2]`, the order of `|Γ(s/2)|^{−2}`.

  The constants are computable relative to RH only: they are explicit formulas in finitely many rates of
  `Cx.rh_zfhpUD hRH`, each found by a search that halts because RH holds (W740).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxXiA1Sharp
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

namespace Cx

/-! ## Tools -/

theorem piHalf_nonneg' : R.Le (R.ofQ 0) R.piHalf :=
  R.le_trans (R.ofQ_le (by decide : Q.Le 0 qpiL)) piHalf_ge_cert

theorem xSh_nonneg (N : Nat) (w : Cx) : R.Le (R.ofQ 0) (xSh N w) := by
  have ha := R.mul_nonneg (R.abs_nonneg w.im) piHalf_nonneg'
  have hl := R.mul_nonneg (R.ofQ_le (invSucc_nonneg 1)) (R.lnat_nonneg N)
  refine R.le_trans (R.le_of_eqv ?_) (R.add_le_add hl (R.add_le_add ha ha))
  exact RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.add (.const 0) (.const 0))) fun _ => by first | qr2 | (simp only [RE.ev]) | qrh

/-- `1 ≤ a·(e^X·y)` from `1 ≤ a·y`, `X ≥ 0`, `y ≥ 0`. -/
theorem one_le_expmul {X y : R} {a : Nat} (hX : R.Le (R.ofQ 0) X) (hy : R.Le (R.ofQ 0) y)
    (h : R.Le (R.ofQ 1) (R.ofQ (mq a) * y)) : R.Le (R.ofQ 1) (R.ofQ (mq a) * (R.exp X * y)) := by
  have t : R.Le y (R.exp X * y) :=
    R.le_trans (R.le_of_eqv (R.eqv_symm (one_mulR _))) (R.mul_le_mul_nonneg (R.one_le_exp hX) hy)
  exact R.le_trans h (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg a)) t)

/-- `|w|² ≤ (T+2)²` for `0 ≤ Re w ≤ 1`, `0 ≤ Im w ≤ T`, in the form `Cx.xi_sharpD` takes. -/
theorem nsq_le_T {w : Cx} {T : Nat} (h0 : R.Le (R.ofQ 0) w.re) (h1 : R.Le w.re (R.ofQ (mq 1)))
    (hi0 : R.Le (R.ofQ 0) w.im) (hiT : R.Le w.im (R.ofQ (mq T))) :
    R.Le ((wk w 0).re * (wk w 0).re + (wk w 0).im * (wk w 0).im)
      (R.ofQ (mq (T + 1 + 1)) * R.ofQ (mq (T + 1 + 1))) := by
  have hr := rmul_le2 h1 h1 (R.ofQ_le (ofInt_nonneg 1)) h0
  have hi := rmul_le2 hiT hiT (R.ofQ_le (ofInt_nonneg T)) hi0
  have e : R.Eqv ((wk w 0).re * (wk w 0).re + (wk w 0).im * (wk w 0).im) (w.re * w.re + w.im * w.im) :=
    R.add_respects (R.mul_respects (wk_zero w).1 (wk_zero w).1) (R.mul_respects (wk_zero w).2 (wk_zero w).2)
  have hq : Q.Le (mq 1 * mq 1 + mq T * mq T) (mq (T + 1 + 1) * mq (T + 1 + 1)) := by
    unfold Q.Le mq ofInt; simp only [add_num, add_den, mul_num, mul_den]; push_cast
    calc (1 + (T : Int) * (T : Int) * 1) * 1 = (T : Int) * (T : Int) + 1 := by iring
      _ ≤ (T : Int) * (T : Int) + (4 * (T : Int) + 4) := Int.add_le_add_left (by omega) _
      _ = ((T : Int) + 1 + 1) * ((T : Int) + 1 + 1) * 1 := by iring
  refine R.le_trans (R.le_of_eqv e) (R.le_trans (R.add_le_add hr hi) ?_)
  refine R.le_trans (R.le_of_eqv (R.add_respects (ofQ_mulE _ _) (ofQ_mulE _ _))) ?_
  exact R.le_trans (R.le_of_eqv R.ofQ_add) (R.le_trans (R.ofQ_le hq) (R.le_of_eqv (ofQ_mulE' _ _)))

theorem xSh_conj (N : Nat) (v : Cx) : R.Eqv (xSh N (conj v)) (xSh N v) :=
  R.add_respects (R.eqv_refl _) (R.add_respects (R.mul_respects (R.abs_neg_eqv _) (R.eqv_refl _))
    (R.mul_respects (R.abs_neg_eqv _) (R.eqv_refl _)))

theorem xSh_mirror (N : Nat) (v : Cx) : R.Eqv (xSh N (hf + -v)) (xSh N v) :=
  R.add_respects (R.eqv_refl _) (R.add_respects (R.mul_respects (abs_im_mirror v) (R.eqv_refl _))
    (R.mul_respects (abs_im_mirror v) (R.eqv_refl _)))

theorem gap4748 : Q.Lt (mq 47 + (invSucc 4 + invSucc 4)) (mq 48) := by decide
theorem gapm4847 : Q.Lt (-(mq 48) + (invSucc 4 + invSucc 4)) (-(mq 47)) := by decide

/-! ## The sharp A1 on the band -/

/-- The constant: the sharp one at height `T` plus the full A1 constant at height 48. -/
def xiAllC {σ0 : Q} (hD : ZeroFreeHalfPlaneUD (R.ofQ σ0)) (m0 j m n T : Nat) : Nat :=
  4000 * (epsCD hD m0 j m n * 2 ^ (Nat.log2 ((T + T) + 7) / (n + 1))) + xiFullC hD m0 j m n 48

/-- **Sharp A1 to the right of the critical line, `|Im v| ≤ T`, from the rate data.** -/
theorem xi_sharpRightD {σ0 : Q} (hD : ZeroFreeHalfPlaneUD (R.ofQ σ0)) {m0 j m : Nat}
    (hj : Q.Le (invSucc j) (σ0 + invSucc m0)) (h0 : Q.Le 0 (σ0 + invSucc m0)) (h1 : Q.Le (σ0 + invSucc m0) 1)
    (hm : Q.Le (mq 4 * rho m) 1) (n : Nat) {T : Nat} {v : Cx} (hq : R.Le (R.ofQ (invSucc 3)) v.re)
    (hb : XiBand σ0 m0 m v) (hT : R.Le (R.abs v.im) (R.ofQ (mq T))) :
    R.Le (R.ofQ 1) (R.ofQ (mq (xiAllC hD m0 j m n T)) * (R.exp (xSh (T + 1) v) * normSq (Xi v))) := by
  obtain ⟨hre, hre2⟩ := hb
  have hre1 := re_le_one hre2
  have h0r : R.Le (R.ofQ 0) v.re := R.le_trans (R.ofQ_le (invSucc_nonneg _)) hq
  have hnn : R.Le (R.ofQ 0) (R.exp (xSh (T + 1) v) * normSq (Xi v)) :=
    R.mul_nonneg (R.exp_nonneg _) (normSq_nonneg' _)
  match R.Lt.cotrans (ltQa 4 gap4748) v.im with
  | .inl h =>
    have hI := R.le_of_lt h
    have hiT := R.le_trans (R.le_abs_self' _) hT
    have hi0 : R.Le (R.ofQ 0) v.im := R.le_trans (R.ofQ_le (ofInt_nonneg 47)) hI
    exact one_le_mono (Nat.le_add_right _ _) hnn
      (xi_sharpD hD hj h0 h1 hm n hq hre1 hI hiT (nsq_le_T h0r hre1 hi0 hiT) hre hre2)
  | .inr h =>
    match R.Lt.cotrans (ltQa 4 gapm4847) v.im with
    | .inl h' =>
      have him : R.Le (R.abs v.im) (R.ofQ (mq 48)) := R.abs_le_of_both (R.le_of_lt h) (le_neg_q (R.le_of_lt h'))
      exact one_le_mono (Nat.le_add_left _ _) hnn
        (one_le_expmul (xSh_nonneg _ _) (normSq_nonneg' _) (xi_A1rightD hD hj h0 h1 hm n hq ⟨hre, hre2⟩ him))
    | .inr h' =>
      have hc47 : R.Le (R.ofQ (mq 47)) (conj v).im := neg_q_le (R.le_of_lt h')
      have hcT : R.Le (conj v).im (R.ofQ (mq T)) :=
        R.le_trans (R.le_abs_self' _) (R.le_of_eqv_of_le (R.abs_neg_eqv _) hT)
      have hc0 : R.Le (R.ofQ 0) (conj v).im := R.le_trans (R.ofQ_le (ofInt_nonneg 47)) hc47
      have hs := xi_sharpD hD hj h0 h1 hm n (w := conj v) hq hre1 hc47 hcT (nsq_le_T h0r hre1 hc0 hcT) hre hre2
      have ex : R.Eqv (R.exp (xSh (T + 1) (conj v)) * normSq (Xi (conj v))) (R.exp (xSh (T + 1) v) * normSq (Xi v)) :=
        R.mul_respects (R.exp_respects (xSh_conj _ _)) (nsq_Xi_conj v)
      exact one_le_mono (Nat.le_add_right _ _) hnn (R.le_trans hs (R.le_of_eqv (R.mul_respects (R.eqv_refl _) ex)))

/-- **Sharp A1 to the left of the critical line**, through `ξ(½ − w) = ξ(w)`. -/
theorem xi_sharpLeftD {σ0 : Q} (hD : ZeroFreeHalfPlaneUD (R.ofQ σ0)) {m0 j m : Nat}
    (hj : Q.Le (invSucc j) (σ0 + invSucc m0)) (h0 : Q.Le 0 (σ0 + invSucc m0)) (h1 : Q.Le (σ0 + invSucc m0) 1)
    (hm : Q.Le (mq 4 * rho m) 1) (n : Nat) {T : Nat} {v : Cx} (hq : R.Le (R.ofQ (invSucc 3)) (hf + -v).re)
    (hb : XiBand σ0 m0 m (hf + -v)) (hT : R.Le (R.abs v.im) (R.ofQ (mq T))) :
    R.Le (R.ofQ 1) (R.ofQ (mq (xiAllC hD m0 j m n T)) * (R.exp (xSh (T + 1) v) * normSq (Xi v))) :=
  R.le_trans (xi_sharpRightD hD hj h0 h1 hm n hq hb (R.le_of_eqv_of_le (abs_im_mirror v) hT))
    (R.le_of_eqv (R.mul_respects (R.eqv_refl _)
      (R.mul_respects (R.exp_respects (xSh_mirror _ _)) (normSq_respects (Xi_symm v)))))

/-- **Sharp A1 on the band and its mirror, from the rate data.** -/
theorem xi_sharpAllD {σ0 : Q} (hD : ZeroFreeHalfPlaneUD (R.ofQ σ0)) {m0 j m : Nat}
    (hj : Q.Le (invSucc j) (σ0 + invSucc m0)) (h0 : Q.Le 0 (σ0 + invSucc m0)) (h1 : Q.Le (σ0 + invSucc m0) 1)
    (hm : Q.Le (mq 4 * rho m) 1) (n : Nat) {T : Nat} {v : Cx}
    (hv : (R.Le (R.ofQ (invSucc 3)) v.re ∧ XiBand σ0 m0 m v) ∨
      (R.Le (R.ofQ (invSucc 3)) (hf + -v).re ∧ XiBand σ0 m0 m (hf + -v)))
    (hT : R.Le (R.abs v.im) (R.ofQ (mq T))) :
    R.Le (R.ofQ 1) (R.ofQ (mq (xiAllC hD m0 j m n T)) * (R.exp (xSh (T + 1) v) * normSq (Xi v))) := by
  rcases hv with ⟨hq, hb⟩ | ⟨hq, hb⟩
  · exact xi_sharpRightD hD hj h0 h1 hm n hq hb hT
  · exact xi_sharpLeftD hD hj h0 h1 hm n hq hb hT

/-- The sharp constant under RH (computable relative to RH). -/
def xiAllRH (hRH : RiemannHypothesis) (m0 j m n T : Nat) : Nat := xiAllC (rh_zfhpUD hRH) m0 j m n T

/-- **Sharp A1 for `ξ` under RH.** For every `v` with `|Im v| ≤ T` and `sLo₃(½) ≤ Re 2v ≤ 2` (or the same for
`½ − v`): **`1 ≤ xiAllRH(n, T)·e^{½ log(T+2) + π|Im v|}·|ξ(v)|²`**. -/
theorem xi_sharpAllRH (hRH : RiemannHypothesis) {m0 j m : Nat}
    (hj : Q.Le (invSucc j) (invSucc 1 + invSucc m0)) (h0 : Q.Le 0 (invSucc 1 + invSucc m0))
    (h1 : Q.Le (invSucc 1 + invSucc m0) 1) (hm : Q.Le (mq 4 * rho m) 1) (n : Nat) {T : Nat} {v : Cx}
    (hv : XiBand (invSucc 1) m0 m v ∨ XiBand (invSucc 1) m0 m (hf + -v))
    (hT : R.Le (R.abs v.im) (R.ofQ (mq T))) :
    R.Le (R.ofQ 1) (R.ofQ (mq (xiAllRH hRH m0 j m n T)) * (R.exp (xSh (T + 1) v) * normSq (Xi v))) := by
  rcases hv with hb | hb
  · exact xi_sharpAllD (rh_zfhpUD hRH) hj h0 h1 hm n (Or.inl ⟨quarter_of_band hb, hb⟩) hT
  · exact xi_sharpAllD (rh_zfhpUD hRH) hj h0 h1 hm n (Or.inr ⟨quarter_of_band hb, hb⟩) hT

/-- The sharp constant of the δ-form under RH: `δ = 1/(d+1)`. -/
def xiSharpDeltaRH (hRH : RiemannHypothesis) (d n T : Nat) : Nat :=
  xiAllRH hRH (12 * d + 11) 1 (12 * d + 11) n T

/-- **Sharp A1 for `ξ` under RH, δ-form.** For every `v` with `|Im v| ≤ T` and `½ + 1/(d+1) ≤ Re 2v ≤ 2` (or the
same for `½ − v`): `1 ≤ xiSharpDeltaRH(d, n, T)·e^{½ log(T+2) + π|Im v|}·|ξ(v)|²`. -/
theorem xi_sharpDeltaRH (hRH : RiemannHypothesis) (d n : Nat) {T : Nat} {v : Cx}
    (hv : XiBandD d v ∨ XiBandD d (hf + -v)) (hT : R.Le (R.abs v.im) (R.ofQ (mq T))) :
    R.Le (R.ofQ 1) (R.ofQ (mq (xiSharpDeltaRH hRH d n T)) * (R.exp (xSh (T + 1) v) * normSq (Xi v))) := by
  have hj : Q.Le (invSucc 1) (invSucc 1 + invSucc (12 * d + 11)) := le_add_of_nonneg_right (invSucc_nonneg _)
  have h0 : Q.Le 0 (invSucc 1 + invSucc (12 * d + 11)) := Q.add_nonneg (invSucc_nonneg _) (invSucc_nonneg _)
  have h1 : Q.Le (invSucc 1 + invSucc (12 * d + 11)) 1 := by
    unfold Q.Le invSucc; simp only [add_num, add_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
    push_cast; omega
  have hm : Q.Le (mq 4 * rho (12 * d + 11)) 1 := by
    unfold Q.Le mq ofInt rho invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; push_cast; omega
  rcases hv with hb | hb
  · exact xi_sharpAllRH hRH hj h0 h1 hm n (Or.inl (band_of_bandD hb)) hT
  · exact xi_sharpAllRH hRH hj h0 h1 hm n (Or.inr (band_of_bandD hb)) hT

/-! ## Uniform in `v` -/

/-- The uniform exponent `½ log(T+2) + πT`. -/
abbrev xShT (T : Nat) : R := R.ofQ (invSucc 1) * R.lnat (T + 1) + (R.ofQ (mq T) * R.piHalf + R.ofQ (mq T) * R.piHalf)

theorem xSh_le_T {T : Nat} {v : Cx} (hT : R.Le (R.abs v.im) (R.ofQ (mq T))) : R.Le (xSh (T + 1) v) (xShT T) := by
  have hp := R.mul_le_mul_nonneg hT piHalf_nonneg'
  exact R.add_le_add (R.le_refl _) (R.add_le_add hp hp)

/-- **Sharp A1 for `ξ` under RH, uniform on the region.** For every `v` with `|Im v| ≤ T` and
`½ + 1/(d+1) ≤ Re 2v ≤ 2` (or the same for `½ − v`):
**`|ξ(v)|^{−2} ≤ xiSharpDeltaRH(d, n, T)·(T+2)^{1/2}·e^{πT}`**, i.e. `1 ≤ C·e^{½ log(T+2) + πT}·|ξ(v)|²`, with
`C = 4000·C_ε(n)·2^{log₂(2T+7)/(n+1)} + C₄₈` computable relative to RH. -/
theorem xi_sharpUnifRH (hRH : RiemannHypothesis) (d n : Nat) {T : Nat} {v : Cx}
    (hv : XiBandD d v ∨ XiBandD d (hf + -v)) (hT : R.Le (R.abs v.im) (R.ofQ (mq T))) :
    R.Le (R.ofQ 1) (R.ofQ (mq (xiSharpDeltaRH hRH d n T)) * (R.exp (xShT T) * normSq (Xi v))) := by
  have h := xi_sharpDeltaRH hRH d n hv hT
  have hm : R.Le (R.exp (xSh (T + 1) v) * normSq (Xi v)) (R.exp (xShT T) * normSq (Xi v)) :=
    R.mul_le_mul_nonneg (R.exp_mono (xSh_le_T hT)) (normSq_nonneg' _)
  exact R.le_trans h (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hm)

end Cx

end TDLean.Constructive
