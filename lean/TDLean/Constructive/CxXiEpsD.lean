/-
  TDLean.Constructive.CxXiEpsD -- **A1 for `ξ`, uniform in the height, on the four quadrants off the line.**

  W741 (`Cx.xi_epsD`) bounds `1/ξ(w)` on the strip domain `FD jw Sw kw`, with a constant that depends on the bound `Sw`
  on `‖w‖`. Here the domain is built from the height alone: for `1/4 ≤ Re w ≤ K` and `2 ≤ Im w ≤ T` the point lies in
  `FD 3 (K + T) 0` (`Cx.fd_of_box`), so

  **`1 ≤ xiCT(K, T, n) · |ξ(w)|²`** (`Cx.xi_epsT`, `Cx.xi_epsRHT`) for every `T`, with
  `xiCT = (2(g+1)²+1) · epsCD · 2^{log₂(2T+7)/(n+1)}` and `g = gfLowC (K + T) K` the explicit `Γ`-factor constant of
  W618 at the bound `K + T`. The functional equation `ξ(½ − w) = ξ(w)` (`Cx.Xi_symm`) and `ξ(w̄) = conj ξ(w)`
  (`Cx.cj_Xi`) carry the bound to the other three quadrants (`Cx.xi_epsT_conj`, `Cx.xi_epsT_mirror`,
  `Cx.xi_epsT_mirror_conj`), and **`Cx.xi_A1RH`** states the assembled form under RH on the region `Cx.XiA1Region`:
  `2 ≤ |Im w| ≤ T` and `Re w` in the band of W741 (`sLo₃ ≤ Re 2w ≤ 2`) or its mirror image in the critical line.

  Honest scope. (1) The constants are computable **relative to RH** only: they inherit the searches of L1 (W740) through
  `epsCD (rh_zfhpUD hRH)`. (2) `xiCT` is an explicit function of `T`, but its growth is not the sharp `e^{πT/4}·poly(T)`:
  `g` goes through the crude `Γ` lower bound `GLA` of W618, whose exponent involves `lgCL`. (3) The low region
  `|Im w| < 2` is not covered (see `Cx.XiA1Region`): `Cx.GFd_low` needs `Im w ≥ 2` for `|2w(w − ½)| ≥ 1`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZetaEpsD
import TDLean.Constructive.CxXiConj
import TDLean.Constructive.CxRadPig
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

namespace Cx

/-- `|x| ≤ c` from `−c ≤ x ≤ c` (local copy). -/
theorem xe_abs_le {x : R} {c : Q} (h1 : R.Le (R.ofQ (-c)) x) (h2 : R.Le x (R.ofQ c)) : R.Le (R.abs x) (R.ofQ c) :=
  R.abs_le_of_both h2 (R.le_trans (R.neg_le_neg h1) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (-c))) (e2 := .const c)
    fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [neg_num, neg_den]; iring)))

theorem xe_neg_le (n : Nat) : Q.Le (-(mq n)) 0 := by
  unfold Q.Le mq ofInt; simp only [neg_num, neg_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega

/-- `|x| ≤ M` for `0 ≤ x ≤ M`. -/
theorem xe_abs_of {x : R} {M : Nat} (h0 : R.Le (R.ofQ 0) x) (h : R.Le x (R.ofQ (mq M))) : R.Le (R.abs x) (R.ofQ (mq M)) :=
  xe_abs_le (R.le_trans (R.ofQ_le (xe_neg_le M)) h0) h

theorem xe_add_mq (a b : Nat) : R.Eqv (R.ofQ (mq a) + R.ofQ (mq b)) (R.ofQ (mq (a + b))) :=
  RE.eqv [] (e1 := .add (.const (mq a)) (.const (mq b))) (e2 := .const (mq (a + b))) fun v => by qr2

/-- **The box `1/4 ≤ Re w ≤ K`, `2 ≤ Im w ≤ T` lies in the strip domain `FD 3 (K + T) 0`.** -/
theorem fd_of_box {K T : Nat} {w : Cx} (hq : R.Le (R.ofQ (invSucc 3)) w.re) (hK : R.Le w.re (R.ofQ (mq K)))
    (him : R.Le (R.ofQ (mq 2)) w.im) (hT : R.Le w.im (R.ofQ (mq T))) : FD 3 (K + T) 0 w := by
  have h0r : R.Le (R.ofQ 0) w.re := R.le_trans (R.ofQ_le (invSucc_nonneg 3)) hq
  have h0i : R.Le (R.ofQ 0) w.im := R.le_trans (R.ofQ_le (by decide : Q.Le 0 (mq 2))) him
  refine ⟨hq, ?_, ?_⟩
  · exact R.le_trans (R.add_le_add (xe_abs_of h0r hK) (xe_abs_of h0i hT)) (R.le_of_eqv (xe_add_mq K T))
  · exact R.le_trans (R.ofQ_le (by decide : Q.Le (invSucc 0) (mq 2))) (le_norm_im (im_sub_hf_ge him))

/-- `|Im 2w| ≤ 2T` for `2 ≤ Im w ≤ T`. -/
theorem abs_im2_le {T : Nat} {w : Cx} (him : R.Le (R.ofQ (mq 2)) w.im) (hT : R.Le w.im (R.ofQ (mq T))) :
    R.Le (R.abs (w + w).im) (R.ofQ (mq (T + T))) := by
  have h0i : R.Le (R.ofQ 0) w.im := R.le_trans (R.ofQ_le (by decide : Q.Le 0 (mq 2))) him
  have h00 : R.Le (R.ofQ 0) (w.im + w.im) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun v => by qr2))
      (R.add_le_add h0i h0i)
  exact xe_abs_of h00 (R.le_trans (R.add_le_add hT hT) (R.le_of_eqv (xe_add_mq T T)))

/-- The constant of A1 for `ξ` at height `T`: `(2(g+1)²+1)·epsCD·2^{log₂(2T+7)/(n+1)}`, `g = gfLowC (K+T) K`. -/
def xiCT {σ0 : Q} (hD : ZeroFreeHalfPlaneUD (R.ofQ σ0)) (m0 j m n K T : Nat) : Nat :=
  (2 * (gfLowC (K + T) K + 1) * (gfLowC (K + T) K + 1) + 1) *
    (epsCD hD m0 j m n * 2 ^ (Nat.log2 ((T + T) + 7) / (n + 1)))

/-- The hypotheses of A1 for `ξ` at a point `u` of the right upper quadrant. -/
abbrev XiBox (σ0 : Q) (m0 m K T : Nat) (u : Cx) : Prop :=
  R.Le (R.ofQ (invSucc 3)) u.re ∧ R.Le u.re (R.ofQ (mq K)) ∧ R.Le (R.ofQ (mq 2)) u.im ∧ R.Le u.im (R.ofQ (mq T)) ∧
    R.Le (R.ofQ (sLo3 σ0 m0 m)) (u + u).re ∧ R.Le (u + u).re (R.ofQ 2)

/-- **A1 for `ξ`, uniform in `T`.** For `1/4 ≤ Re w ≤ K`, `2 ≤ Im w ≤ T` and `sLo₃ ≤ Re 2w ≤ 2`:
`1 ≤ xiCT · |ξ(w)|²`, the constant an explicit function of `K`, `T`, `n` and the rate data. -/
theorem xi_epsT {σ0 : Q} (hD : ZeroFreeHalfPlaneUD (R.ofQ σ0)) {m0 j m : Nat}
    (hj : Q.Le (invSucc j) (σ0 + invSucc m0)) (h0 : Q.Le 0 (σ0 + invSucc m0)) (h1 : Q.Le (σ0 + invSucc m0) 1)
    (hm : Q.Le (mq 4 * rho m) 1) (n : Nat) {K T : Nat} {w : Cx} (hb : XiBox σ0 m0 m K T w) :
    R.Le (R.ofQ 1) (R.ofQ (mq (xiCT hD m0 j m n K T)) * normSq (Xi w)) := by
  obtain ⟨hq, hK, him, hT, hre, hre2⟩ := hb
  unfold xiCT
  exact xi_epsD hD hj h0 h1 hm n (T + T) (fd_of_box hq hK him hT) hre hre2 (abs_im2_le him hT) hq hK him

/-- `|ξ(w̄)|² = |ξ(w)|²`. -/
theorem nsq_Xi_conj (v : Cx) : R.Eqv (normSq (Xi (conj v))) (normSq (Xi v)) :=
  R.eqv_trans (normSq_respects (eqv_symm (cj_Xi v))) (normSq_conj _)

/-- **The lower right quadrant**, through `ξ(w̄) = conj ξ(w)`. -/
theorem xi_epsT_conj {σ0 : Q} (hD : ZeroFreeHalfPlaneUD (R.ofQ σ0)) {m0 j m : Nat}
    (hj : Q.Le (invSucc j) (σ0 + invSucc m0)) (h0 : Q.Le 0 (σ0 + invSucc m0)) (h1 : Q.Le (σ0 + invSucc m0) 1)
    (hm : Q.Le (mq 4 * rho m) 1) (n : Nat) {K T : Nat} {v : Cx} (hb : XiBox σ0 m0 m K T (conj v)) :
    R.Le (R.ofQ 1) (R.ofQ (mq (xiCT hD m0 j m n K T)) * normSq (Xi v)) :=
  R.le_trans (xi_epsT hD hj h0 h1 hm n hb) (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (nsq_Xi_conj v)))

/-- **The upper left quadrant**, through `ξ(½ − w) = ξ(w)`... -/
theorem xi_epsT_mirror {σ0 : Q} (hD : ZeroFreeHalfPlaneUD (R.ofQ σ0)) {m0 j m : Nat}
    (hj : Q.Le (invSucc j) (σ0 + invSucc m0)) (h0 : Q.Le 0 (σ0 + invSucc m0)) (h1 : Q.Le (σ0 + invSucc m0) 1)
    (hm : Q.Le (mq 4 * rho m) 1) (n : Nat) {K T : Nat} {v : Cx} (hb : XiBox σ0 m0 m K T (hf + -v)) :
    R.Le (R.ofQ 1) (R.ofQ (mq (xiCT hD m0 j m n K T)) * normSq (Xi v)) :=
  R.le_trans (xi_epsT hD hj h0 h1 hm n hb) (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (normSq_respects (Xi_symm v))))

/-- **The lower left quadrant**, through both symmetries. -/
theorem xi_epsT_mirror_conj {σ0 : Q} (hD : ZeroFreeHalfPlaneUD (R.ofQ σ0)) {m0 j m : Nat}
    (hj : Q.Le (invSucc j) (σ0 + invSucc m0)) (h0 : Q.Le 0 (σ0 + invSucc m0)) (h1 : Q.Le (σ0 + invSucc m0) 1)
    (hm : Q.Le (mq 4 * rho m) 1) (n : Nat) {K T : Nat} {v : Cx} (hb : XiBox σ0 m0 m K T (hf + -conj v)) :
    R.Le (R.ofQ 1) (R.ofQ (mq (xiCT hD m0 j m n K T)) * normSq (Xi v)) :=
  R.le_trans (xi_epsT hD hj h0 h1 hm n hb) (R.le_of_eqv (R.mul_respects (R.eqv_refl _)
    (R.eqv_trans (normSq_respects (Xi_symm (conj v))) (nsq_Xi_conj v))))

/-- **The region of A1 for `ξ`**: `v` itself, `v̄`, `½ − v` or `½ − v̄` satisfies `Cx.XiBox`. That is `2 ≤ |Im v| ≤ T` and
`Re v` in the band `sLo₃ ≤ Re 2v ≤ 2`, `1/4 ≤ Re v ≤ K`, or its mirror image in the critical line `Re v = 1/4`.
The low region `|Im v| < 2` is not included. -/
abbrev XiA1Region (σ0 : Q) (m0 m K T : Nat) (v : Cx) : Prop :=
  XiBox σ0 m0 m K T v ∨ XiBox σ0 m0 m K T (conj v) ∨ XiBox σ0 m0 m K T (hf + -v) ∨ XiBox σ0 m0 m K T (hf + -conj v)

/-- **A1 for `ξ` from the rate data**, on the four quadrants. -/
theorem xi_A1D {σ0 : Q} (hD : ZeroFreeHalfPlaneUD (R.ofQ σ0)) {m0 j m : Nat}
    (hj : Q.Le (invSucc j) (σ0 + invSucc m0)) (h0 : Q.Le 0 (σ0 + invSucc m0)) (h1 : Q.Le (σ0 + invSucc m0) 1)
    (hm : Q.Le (mq 4 * rho m) 1) (n : Nat) {K T : Nat} {v : Cx} (hv : XiA1Region σ0 m0 m K T v) :
    R.Le (R.ofQ 1) (R.ofQ (mq (xiCT hD m0 j m n K T)) * normSq (Xi v)) := by
  rcases hv with h | h | h | h
  · exact xi_epsT hD hj h0 h1 hm n h
  · exact xi_epsT_conj hD hj h0 h1 hm n h
  · exact xi_epsT_mirror hD hj h0 h1 hm n h
  · exact xi_epsT_mirror_conj hD hj h0 h1 hm n h

/-- The constant of A1 for `ξ` under RH (computable relative to RH). -/
def xiCRH (hRH : RiemannHypothesis) (m0 j m n K T : Nat) : Nat := xiCT (rh_zfhpUD hRH) m0 j m n K T

/-- **A1 for `ξ` under RH, uniform in `T`.** If RH holds then, for every `n`, `K`, `T` and every `v` with
`2 ≤ |Im v| ≤ T` in the band `sLo₃(½) ≤ Re 2v ≤ 2` or its mirror image (`Cx.XiA1Region`):
**`|ξ(v)|² ≥ 1/xiCRH(n, K, T)`**, with `xiCRH` an explicit function of `T` and of finitely many rates of
`rh_zfhpUD hRH`. The constant is computable relative to RH only. -/
theorem xi_A1RH (hRH : RiemannHypothesis) {m0 j m : Nat}
    (hj : Q.Le (invSucc j) (invSucc 1 + invSucc m0)) (h0 : Q.Le 0 (invSucc 1 + invSucc m0))
    (h1 : Q.Le (invSucc 1 + invSucc m0) 1) (hm : Q.Le (mq 4 * rho m) 1) (n : Nat) {K T : Nat} {v : Cx}
    (hv : XiA1Region (invSucc 1) m0 m K T v) :
    R.Le (R.ofQ 1) (R.ofQ (mq (xiCRH hRH m0 j m n K T)) * normSq (Xi v)) :=
  xi_A1D (rh_zfhpUD hRH) hj h0 h1 hm n hv

/-- **`xi_epsT` under RH.** -/
theorem xi_epsRHT (hRH : RiemannHypothesis) {m0 j m : Nat}
    (hj : Q.Le (invSucc j) (invSucc 1 + invSucc m0)) (h0 : Q.Le 0 (invSucc 1 + invSucc m0))
    (h1 : Q.Le (invSucc 1 + invSucc m0) 1) (hm : Q.Le (mq 4 * rho m) 1) (n : Nat) {K T : Nat} {w : Cx}
    (hb : XiBox (invSucc 1) m0 m K T w) :
    R.Le (R.ofQ 1) (R.ofQ (mq (xiCRH hRH m0 j m n K T)) * normSq (Xi w)) :=
  xi_epsT (rh_zfhpUD hRH) hj h0 h1 hm n hb

end Cx

end TDLean.Constructive
