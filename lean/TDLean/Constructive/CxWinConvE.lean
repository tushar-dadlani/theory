/-
  TDLean.Constructive.CxWinConvE -- **W1186: the contour shift of the Weil functional into a zero-free half-plane:
  `|gWArith(cos(u·)ĝ)| ≤ B·e^{(2a−1/2)u}`** (move 18 / Θ link, converse, step 5; a consequence of a hypothesis;
  RH stays open).

  Fix `u ≥ 0`, the weight `A = qAdm u = cos(u·)·ĝ` of `qSh u`, a precision `n`, a good height `G : WSide k Kg` with
  `k = gkW A n` (`Cx.zside_exists`), `y = G.y ∈ [k+1, k+2)`, and the rectangle `R_r = [a, 3/4] × [−y, y]` (`Cx.wcR`)
  of the `w = s/2` plane, inside the zero-free half-plane `Re 2w ≥ θ + 1/(M+1)`.
  * `R_r` carries a lower bound of `|ξ|` (`Cx.wc_xi_low`, W1184), so the kernel integrand `adW A·ξ′·kern(ξ)` is
    holomorphic there (`Cx.wcH`, as `Cx.qyH`) and **`∮_{∂R_r} = 0`** (`Cx.rect_cauchy`):
    right edge = left edge (`Re w = a`) + top − bottom (`Cx.wc_rint_alg`).
  * The right edge is the right edge of the explicit formula (`Cx.grightW_k`; the two kernel indices both give `1/ξ`
    there, `Cx.wc_right_eq`), whose integral tends to `gWArith A` (`Cx.edge_trunc`, `Cx.gedgeF_int`).
  * Top and bottom: `‖·‖ ≤ A.CH·Kg/(k+1)²` pointwise (`Cx.wc_bot_pt` as `Cx.gbotW_pt`; the top through the oddness
    of the integrand about `w = 1/4`, `Cx.gwFh_odd`, `Cx.wc_top_pt`).
  * The left edge `Re w = a`: `‖adW A(w)·ξ′/ξ(w)‖ ≤ 40·L·CH₀·e^{(2a−1/2)u}/(n+1)²` for `|Im w| ≥ n`
    (`Cx.wc_left_pt`: W1183 for `ξ′/ξ ≤ L(T+1)`, W1185 for the weight), so `‖∫‖ ≤ 480·L·CH₀·e^{(2a−1/2)u}` uniformly in
    `y` (`Cx.wc_line_int`).
  * **`Cx.wc_arith_bd`**: one constant `B` (independent of `u`) with `‖gWArith (qAdm u)‖ ≤ B·e^{(2a−1/2)u}` for every
    `u ≥ 0` — the right edge is matched up to `O(1/(n+1))` for every `n`.

  Nothing here is progress on RH. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWinConvD
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace Cx

/-! ## The rectangle -/

/-- The rectangle `R_r = [a, 3/4] × [−y, y]` at a good height. -/
def wcR {k Kg : Nat} (G : WSide k Kg) {a : Q} (ha : Q.Lt a (invSucc 3 + invSucc 1)) : Rct :=
  ⟨a, invSucc 3 + invSucc 1, -G.y, G.y, ha, ylt_k G⟩

theorem wcR_bd {k Kg : Nat} (G : WSide k Kg) {a : Q} (ha : Q.Lt a (invSucc 3 + invSucc 1)) (ha0 : Q.Le 0 a) :
    (wcR G ha).Bd (k + 2) :=
  ⟨Q.le_trans (qabs_le_of (M := 1) (Q.le_trans (by unfold Q.Le mq ofInt; decide) ha0)
      (Q.le_trans (Q.le_of_lt ha) (by unfold Q.Le invSucc mq ofInt; decide))) (mq_le_of (by omega)),
   (rWk_bd G).x2, (rWk_bd G).y1, (rWk_bd G).y2⟩

/-- **The kernel integrand is holomorphic on `R_r`** (kernel index of a lower bound `1/(c+1)` of `ξ` there). -/
def wcH (A : AdmW) {k Kg : Nat} (G : WSide k Kg) {a : Q} (ha : Q.Lt a (invSucc 3 + invSucc 1)) (ha0 : Q.Le 0 a)
    {c : Nat} (hl : ∀ z, (wcR G ha).In z → R.Le (R.ofQ (invSucc c)) (norm (Xi z))) :
    (G' : Cx → Cx) ×' HoloR (wcR G ha) (wFh (adW A) Xi Xid (2 * (2 * c + 1) + 1 + 1)) G' :=
  ⟨_, ((adWEnt A).holo (wcR_bd G ha ha0)).mul ((xidHolo (wcR_bd G ha ha0)).mul
    ((xiHolo (wcR_bd G ha ha0)).qykinv (Nat.le_refl _) hl))⟩

theorem wc_rint_alg (Bt Rt Tt Lt : Cx) (h : Eqv (Bt + Rt + -Tt + -Lt) (ofR (R.ofQ 0))) :
    Eqv Rt (Lt + Tt + -Bt) := by
  have e : Eqv Rt ((Bt + Rt + -Tt + -Lt) + (Lt + Tt + -Bt)) :=
    CE.eqv [Bt, Rt, Tt, Lt] (e1 := .var 1)
      (e2 := .add (.add (.add (.add (.var 0) (.var 1)) (.neg (.var 2))) (.neg (.var 3)))
        (.add (.add (.var 3) (.var 2)) (.neg (.var 0)))) (fun v => by cering) (fun v => by cering)
  refine eqv_trans e (eqv_trans (add_respects h (eqv_refl _)) ?_)
  exact CE.eqv [Lt + Tt + -Bt] (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) (fun v => by cering) (fun v => by cering)

/-! ## The horizontal sides -/

/-- **The bottom side at index `m(c)`, `c ≥ cWk G`**: `‖wFh‖ ≤ A.CH·Kg/(k+1)²` on `[−1/4, 3/4] − iy`. -/
theorem wc_bot_pt (A : AdmW) {k Kg : Nat} (G : WSide k Kg) {c : Nat} (hc : cWk G ≤ c) {x : R}
    (hre1 : R.Le (R.ofQ (-invSucc 3)) x) (hre2 : R.Le x (R.ofQ (invSucc 3 + invSucc 1))) :
    R.Le (norm (wFh (adW A) Xi Xid (2 * (2 * c + 1) + 1 + 1) ⟨x, R.ofQ (-G.y)⟩))
      (R.ofQ (mq (A.CH * Kg) * (invSucc k * invSucc k))) := by
  have him : R.Le (R.ofQ (mq (k + 1))) (R.abs (R.ofQ (-G.y))) :=
    R.le_trans (R.ofQ_le (G.ylo)) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (G.y))
      (e2 := .neg (.const (-G.y))) fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [neg_num, neg_den]; iring))
      (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.abs_neg_eqv _))))
  have hW := gW_hz4 A (z := ⟨x, R.ofQ (-G.y)⟩) (N := k) hre1 hre2 him
  have hl := G.low _ hre1 hre2
  have hcl : R.Le (R.ofQ (invSucc c)) (norm (Xi ⟨x, R.ofQ (-G.y)⟩)) :=
    R.le_trans (R.ofQ_le (invSucc_anti (Nat.le_trans (Nat.le_add_left _ _) hc))) hl
  have hk := kern0_inv (Nat.le_refl (2 * (2 * c + 1) + 1)) hcl
  have hd := G.ld _ hre1 hre2 ⟨c, hcl⟩
  show R.Le (norm ((adW A) ⟨x, R.ofQ (-G.y)⟩ * (Xid ⟨x, R.ofQ (-G.y)⟩ *
      kern 0 0 (2 * (2 * c + 1) + 1 + 1) (Xi ⟨x, R.ofQ (-G.y)⟩)))) _
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 hW (R.le_of_eqv_of_le (norm_respects
    (mul_respects (eqv_refl _) hk)) hd) (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg (Q.mul_nonneg
      (invSucc_nonneg _) (invSucc_nonneg _)) (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _))))) (norm_nonneg _))
    (R.le_of_eqv ?_))
  generalize A.CH = cc
  generalize Kg = K
  exact RE.eqv [] (e1 := .mul (.const (mq cc * (invSucc k * invSucc k * (invSucc k * invSucc k)))) (.const (mq (K * (k + 1) * (k + 1)))))
    (e2 := .const (mq (cc * K) * (invSucc k * invSucc k))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring

/-- **The top side**, through `wFh(½ − w) = −wFh(w)`. -/
theorem wc_top_pt (A : AdmW) {k Kg : Nat} (G : WSide k Kg) {c : Nat} (hc : cWk G ≤ c) {x : R}
    (hre1 : R.Le (R.ofQ (-invSucc 3)) x) (hre2 : R.Le x (R.ofQ (invSucc 3 + invSucc 1))) :
    R.Le (norm (wFh (adW A) Xi Xid (2 * (2 * c + 1) + 1 + 1) ⟨x, R.ofQ (G.y)⟩))
      (R.ofQ (mq (A.CH * Kg) * (invSucc k * invSucc k))) := by
  have e : Eqv (hf + -(⟨x, R.ofQ (G.y)⟩ : Cx)) ⟨R.ofQ (invSucc 1) + -x, R.ofQ (-G.y)⟩ :=
    ⟨R.eqv_refl _, RE.eqv [] (e1 := .add (.const 0) (.neg (.const (G.y)))) (e2 := .const (-G.y)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring⟩
  have h1 : R.Le (R.ofQ (-invSucc 3)) (R.ofQ (invSucc 1) + -x) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-invSucc 3)) (e2 := .add (.const (invSucc 1)) (.neg (.const (invSucc 3 + invSucc 1))))
      fun v => by simp only [RE.ev]; decide)) (R.add_le_add (R.le_refl _) (R.neg_le_neg hre2))
  have h2 : R.Le (R.ofQ (invSucc 1) + -x) (R.ofQ (invSucc 3 + invSucc 1)) :=
    R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg hre1)) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (invSucc 1)) (.neg (.const (-invSucc 3)))) (e2 := .const (invSucc 3 + invSucc 1))
      fun v => by simp only [RE.ev]; decide))
  have hb := wc_bot_pt A G hc h1 h2
  have o := gwFh_odd A (2 * (2 * c + 1) + 1 + 1) ⟨x, R.ofQ (G.y)⟩
  refine R.le_trans (R.le_of_eqv (R.eqv_symm (norm_neg _))) (R.le_of_eqv_of_le (norm_respects (eqv_symm o)) ?_)
  exact R.le_of_eqv_of_le (norm_respects (gwFh_resp A _ e)) hb

/-! ## The right edge -/

theorem wc_wfh_inv (A : AdmW) {c : Nat} {z : Cx} (h : R.Le (R.ofQ (invSucc c)) (norm (Xi z))) :
    Eqv (wFh (adW A) Xi Xid (2 * (2 * c + 1) + 1 + 1) z) ((adW A) z * (Xid z * inv (Xi z) ⟨c, h⟩)) :=
  mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (kern0_inv (Nat.le_refl _) h))

/-- On the right edge both kernel indices give `1/ξ`. -/
theorem wc_right_eq (A : AdmW) {k Kg : Nat} (G : WSide k Kg) {c : Nat} {z : Cx}
    (h1 : R.Le (R.ofQ (invSucc c)) (norm (Xi z))) (h2 : R.Le (R.ofQ (invSucc (cWk G))) (norm (Xi z))) :
    Eqv (wFh (adW A) Xi Xid (2 * (2 * c + 1) + 1 + 1) z * cI) (wFh (adW A) Xi Xid (mWk G) z * cI) :=
  mul_respects (eqv_trans (wc_wfh_inv A h1) (eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _)
    (inv_resp (eqv_refl _) _ _))) (eqv_symm (wc_wfh_inv A h2)))) (eqv_refl _)

/-! ## The left edge -/

theorem wc_L5 (L : Nat) (X : R) (h0 : R.Le (R.ofQ 0) X) {T : Nat} (hT : R.Le (R.ofQ (mq T)) (X + R.ofQ (mq 4))) :
    R.Le (R.ofQ (mq (L * (T + 1)))) (R.ofQ (mq (5 * L)) * (R.ofQ 1 + X)) := by
  have hL : R.Le (R.ofQ 0) (R.ofQ (mq L)) := R.ofQ_le (ofInt_nonneg _)
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq (L * (T + 1)))) (e2 := .mul (.const (mq L)) (.add (.const (mq T)) (.const 1)))
    fun v => by simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, add_num, add_den,
      show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring))
    (R.le_trans (R.mul_le_mul_left' hL (R.add_le_add hT (R.le_refl _))) ?_)
  refine R.le_trans (R.le_of_eqv (RE.eqv [X] (e1 := .mul (.const (mq L)) (.add (.add (.var 0) (.const (mq 4))) (.const 1)))
    (e2 := .add (.mul (.const (mq (5 * L))) (.add (.const 1) (.var 0))) (.neg (.mul (.const (mq (4 * L))) (.var 0))))
    fun v => by simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, add_num, add_den, neg_num, neg_den,
      show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring)) ?_
  have h4 : R.Le (R.ofQ 0) (R.ofQ (mq (4 * L)) * X) := R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) h0
  refine R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg h4)) (R.le_of_eqv ?_)
  exact RE.eqv [R.ofQ (mq (5 * L)) * (R.ofQ 1 + X)] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by qrc

/-- **The left edge, pointwise**: `‖adW (qAdm u)·ξ′·kern(ξ)‖ ≤ 40·L·CH₀·e^{(2a−1/2)u}/(n+1)²` on `Re w = a`, `|Im w| ≥ n`. -/
theorem wc_left_pt {a : Q} {L : Nat}
    (hL : ∀ (T : Nat) (w : Cx) (aX : Apart0 (Xi w)), R.Le (R.ofQ a) w.re → R.Le w.re (R.ofQ a) →
      R.Le (R.abs w.im) (R.ofQ (mq T)) → R.Le (norm (Xid w * inv (Xi w) aX)) (R.ofQ (mq (L * (T + 1)))))
    (ha4 : Q.Le (invSucc 3) a) (ha2 : Q.Le a (invSucc 3 + invSucc 1)) {u : R} (hu : R.Le (R.ofQ 0) u)
    {c : Nat} {z : Cx} (hre : R.Eqv z.re (R.ofQ a)) (hlow : R.Le (R.ofQ (invSucc c)) (norm (Xi z))) {n : Nat}
    (hn : R.Le (R.ofQ (mq n)) (R.abs z.im)) :
    R.Le (norm (wFh (adW (qAdm u)) Xi Xid (2 * (2 * c + 1) + 1 + 1) z))
      ((R.ofQ (mq (40 * L * S0.adm.CH)) * R.exp (R.ofQ (a + a + -invSucc 1) * u)) * R.ofQ (invSucc n * invSucc n)) := by
  have hX := hL (R.bound z.im) z ⟨c, hlow⟩ (R.le_of_eqv (R.eqv_symm hre)) (R.le_of_eqv hre) (R.abs_le_bound _)
  have h5 := wc_L5 L (R.abs z.im) (R.abs_nonneg _) (R.bound_le_abs z.im)
  have hA := wc_qadm_line hu ha2 (R.le_trans (R.ofQ_le ha4) (R.le_of_eqv (R.eqv_symm hre))) (R.le_of_eqv hre) hn
  have h1a0 : R.Le (R.ofQ 0) (R.ofQ 1 + R.abs z.im) := R.le_trans (R.ofQ_le (by decide)) (wp_le_add _ (R.abs_nonneg _))
  refine R.le_of_eqv_of_le (norm_respects (wc_wfh_inv (qAdm u) hlow)) (R.le_trans (norm_mul_le _ _) ?_)
  refine R.le_trans (R.mul_le_mul_left' (norm_nonneg _) (R.le_trans hX h5)) ?_
  refine R.le_trans (R.le_of_eqv (RE.eqv [norm ((adW (qAdm u)) z), R.ofQ 1 + R.abs z.im]
    (e1 := .mul (.var 0) (.mul (.const (mq (5 * L))) (.var 1))) (e2 := .mul (.const (mq (5 * L))) (.mul (.var 0) (.var 1)))
    fun v => by qrc)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hA) (R.le_of_eqv ?_))
  generalize R.exp (R.ofQ (a + a + -invSucc 1) * u) = E
  generalize S0.adm.CH = C0
  exact RE.eqv [E] (e1 := .mul (.const (mq (5 * L))) (.mul (.mul (.const (mq 2)) (.var 0)) (.const (mq (4 * C0) * (invSucc n * invSucc n)))))
    (e2 := .mul (.mul (.const (mq (40 * L * C0))) (.var 0)) (.const (invSucc n * invSucc n))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring

/-- **The left edge `Re w = a`**: `‖∫_{−y}^{y}‖ ≤ 12·40·L·CH₀·e^{(2a−1/2)u}`, uniformly in the height. -/
theorem wc_left_int {a : Q} {L : Nat}
    (hL : ∀ (T : Nat) (w : Cx) (aX : Apart0 (Xi w)), R.Le (R.ofQ a) w.re → R.Le w.re (R.ofQ a) →
      R.Le (R.abs w.im) (R.ofQ (mq T)) → R.Le (norm (Xid w * inv (Xi w) aX)) (R.ofQ (mq (L * (T + 1)))))
    (ha4 : Q.Le (invSucc 3) a) (ha2 : Q.Le a (invSucc 3 + invSucc 1)) {u : R} (hu : R.Le (R.ofQ 0) u)
    {k Kg : Nat} (G : WSide k Kg) (hlt : Q.Lt a (invSucc 3 + invSucc 1)) (ha0 : Q.Le 0 a) {c : Nat}
    (hl : ∀ z, (wcR G hlt).In z → R.Le (R.ofQ (invSucc c)) (norm (Xi z))) {ω : Nat → Nat}
    (hU : UCS (wcR G hlt).In (wFh (adW (qAdm u)) Xi Xid (2 * (2 * c + 1) + 1 + 1)) ω) (hk1 : 1 ≤ k) :
    R.Le (norm (intI (fun t => wFh (adW (qAdm u)) Xi Xid (2 * (2 * c + 1) + 1 + 1) (vp a (-G.y) (G.y) t) * cI)
        (vp_uci hU (Q.le_refl _) (Q.le_of_lt (wcR G hlt).hx) (k + 2)) (wqabs_ny G) (wqabs_y G)))
      ((R.ofQ (mq (40 * L * S0.adm.CH)) * R.exp (R.ofQ (a + a + -invSucc 1) * u)) * R.ofQ (mq 12)) := by
  have hB0 : R.Le (R.ofQ 0) (R.ofQ (mq (40 * L * S0.adm.CH)) * R.exp (R.ofQ (a + a + -invSucc 1) * u)) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _)
  have h1k : Q.Lt 1 (mq (k + 1)) := by
    unfold Q.Lt mq ofInt; simp only [show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega
  have hy1 : Q.Lt 1 G.y := Q.lt_of_lt_of_le h1k G.ylo
  refine wc_line_int _ (fun x x' e => mul_respects (gwFh_resp (qAdm u) _ (vp_respects _ _ _ e)) (eqv_refl _)) hB0 hy1
    (wqabs_y G) (wqabs_ny G) fun m t hm ht => ?_
  have hin : (wcR G hlt).In (vp a (-G.y) (G.y) t) := vp_in (wcR G hlt) (Q.le_refl _) (Q.le_of_lt (wcR G hlt).hx) t
  have t1 : R.Le (R.ofQ (-G.y)) t := R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-G.y)) (e2 := .neg (.const (G.y)))
    fun v => Q.eqv_refl _)) (R.le_trans (R.neg_le_neg ht) (negabs_le t))
  have t2 : R.Le t (R.ofQ (G.y)) := R.le_trans (R.le_abs_self' t) ht
  have ec : R.Eqv (R.clampQ (-G.y) (G.y) t) t := R.clampQ_eqv t1 t2
  have hm' : R.Le (R.ofQ (mq m)) (R.abs (vp a (-G.y) (G.y) t).im) :=
    R.le_trans hm (R.le_of_eqv (R.abs_respects (R.eqv_symm ec)))
  exact R.le_trans (norm_mul_cI _) (wc_left_pt hL ha4 ha2 hu (z := vp a (-G.y) (G.y) t) (R.eqv_refl _) (hl _ hin) hm')

/-! ## Assembly -/

theorem wc_cI_norm (z : Cx) : R.Le (norm z) (norm (cI * z)) := by
  have e : Eqv ((cI * z) * cI) (-z) :=
    ⟨RE.eqv [z.re, z.im] (e1 := .add (.mul (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.var 1)))) (.const 0))
        (.neg (.mul (.add (.mul (.const 0) (.var 1)) (.mul (.const 1) (.var 0))) (.const 1))))
        (e2 := .neg (.var 0)) fun v => by qrc,
      RE.eqv [z.re, z.im] (e1 := .add (.mul (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.var 1)))) (.const 1))
        (.mul (.add (.mul (.const 0) (.var 1)) (.mul (.const 1) (.var 0))) (.const 0)))
        (e2 := .neg (.var 1)) fun v => by qrc⟩
  exact R.le_trans (R.le_of_eqv (R.eqv_symm (norm_neg z))) (R.le_of_eqv_of_le (norm_respects (eqv_symm e)) (norm_mul_cI _))

theorem wc_fin_alg (X I L T B : Cx) (hI : Eqv (cI * I) (L + T + -B)) :
    R.Le (norm X) (norm (X + -I) + (norm L + norm T + norm B)) := by
  have e : Eqv X ((X + -I) + I) := CE.eqv [X, I] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1))
    (fun v => by cering) (fun v => by cering)
  refine R.le_trans (R.le_of_eqv (norm_respects e)) (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_refl _) ?_))
  refine R.le_trans (wc_cI_norm I) (R.le_trans (R.le_of_eqv (norm_respects hI)) (R.le_trans (norm_add_le _ _)
    (R.add_le_add (norm_add_le _ _) (R.le_of_eqv (norm_neg _)))))

theorem wc_hab {a : Q} (ha0 : Q.Le 0 a) (ha2 : Q.Le a (invSucc 3 + invSucc 1)) :
    Q.Le (Q.abs ((invSucc 3 + invSucc 1) - a)) 1 := by
  have e : Q.Eqv ((invSucc 3 + invSucc 1) - a) ((invSucc 3 + invSucc 1) + -a) := by
    unfold Q.Eqv; simp only [Q.sub_def, add_num, add_den, neg_num, neg_den]
  have hd : Q.Le 0 ((invSucc 3 + invSucc 1) - a) :=
    Q.le_trans (Q.le_of_eqv (by unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
      show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring))
      (Q.le_trans (Q.add_le_add ha2 (Q.le_refl (-a))) (Q.le_of_eqv (Q.eqv_symm e)))
  have h1 : Q.Le ((invSucc 3 + invSucc 1) - a) 1 :=
    Q.le_trans (Q.le_of_eqv e) (Q.le_trans (Q.add_le_add (Q.le_refl _) (Q.neg_le_neg' ha0)) (by unfold Q.Le invSucc; decide))
  exact Q.le_of_eqv_of_le (Q.eqv_symm (Q.abs_of_nonneg hd)) h1

/-- A side of length `≤ 1` with a pointwise bound `D/(k+1)²`, `k ≥ n`. -/
theorem wc_horiz_bd {g : R → Cx} {M : Nat} {ω : Nat → Nat} (hg : UCI g M ω) {a b : Q} (ha : Q.Le (Q.abs a) (mq M))
    (hb : Q.Le (Q.abs b) (mq M)) (hab : Q.Le (Q.abs (b - a)) 1) {D k n : Nat}
    (hkn : Q.Le (invSucc k * invSucc k) (invSucc n))
    (hpt : ∀ y, R.Le (norm (g y)) (R.ofQ (mq D * (invSucc k * invSucc k)))) :
    R.Le (norm (intI g hg ha hb)) (R.ofQ (mq (2 * D) * invSucc n)) := by
  have hC : R.Le (R.ofQ 0) (R.ofQ (mq D * (invSucc k * invSucc k))) :=
    R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _)))
  refine R.le_trans (intI_bound_R hg ha hb hC fun y _ => hpt y) ?_
  have h1 := R.mul_le_mul_left' hC (R.ofQ_le hab)
  refine R.le_trans (R.add_le_add h1 h1) (R.le_trans (R.le_of_eqv (RE.eqv []
    (e1 := .add (.mul (.const (mq D * (invSucc k * invSucc k))) (.const 1)) (.mul (.const (mq D * (invSucc k * invSucc k))) (.const 1)))
    (e2 := .const (mq D * (invSucc k * invSucc k) + mq D * (invSucc k * invSucc k))) fun v => by qrc)) (R.ofQ_le ?_))
  have h2 := Q.mul_le_mul_left' (ofInt_nonneg D) hkn
  refine Q.le_trans (Q.add_le_add h2 h2) (Q.le_of_eqv ?_)
  unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, add_num, add_den]; push_cast; iring

/-- **The arithmetic side of the explicit formula at `cos(u·)ĝ` grows at most like `e^{(2a−1/2)u}`**, under
  `ZeroFreeHalfPlaneU θ`, for a line `Re w = a` with `sLo(θ, M, M) ≤ 2a`, `1/4 ≤ a`, `a + 1/(k₀+1) ≤ 1/2`. -/
theorem wc_arith_bd {θ : Q} (hz : ZeroFreeHalfPlaneU (R.ofQ θ)) {M : Nat}
    (hj : Q.Le (invSucc 2) (θ + invSucc M)) (h0 : Q.Le 0 (θ + invSucc M)) (h1 : Q.Le (θ + invSucc M) 1)
    (hm : Q.Le (mq 4 * rho M) 1) {a : Q} {k0 : Nat}
    (ha : Q.Le (sLo θ M M) (a + a)) (ha4 : Q.Le (invSucc 3) a) (ha' : Q.Le (a + invSucc k0) (invSucc 1)) :
    ∃ B : Nat, ∀ u : R, R.Le (R.ofQ 0) u →
      R.Le (norm (gWArith (qAdm u))) (R.ofQ (mq B) * R.exp (R.ofQ (a + a + -invSucc 1) * u)) := by
  obtain ⟨L, hL⟩ := wc_xi_ld hz hj h0 h1 hm ha ha4 ha'
  obtain ⟨KZ, hZ⟩ := zside_exists
  refine ⟨480 * L * S0.adm.CH, fun u hu => ?_⟩
  have ha0 : Q.Le 0 a := Q.le_trans (invSucc_nonneg 3) ha4
  have ha2 : Q.Le a (invSucc 3 + invSucc 1) :=
    Q.le_trans (le_add_of_nonneg_right (invSucc_nonneg k0)) (Q.le_trans ha' (by unfold Q.Le invSucc; decide))
  have hlt : Q.Lt a (invSucc 3 + invSucc 1) :=
    Q.lt_of_lt_of_le (Q.lt_of_le_of_lt (le_add_of_nonneg_right (invSucc_nonneg k0))
      (Q.lt_of_le_of_lt ha' (by unfold Q.Lt invSucc; decide))) (Q.le_refl _)
  have haθ : Q.Le (θ + invSucc M) (a + a) := Q.le_trans (wc_sLo_ge θ M) ha
  have hE0 : R.Le (R.ofQ 0) (R.exp (R.ofQ (a + a + -invSucc 1) * u)) := R.exp_nonneg _
  generalize hBt : R.ofQ (mq (40 * L * S0.adm.CH)) * R.exp (R.ofQ (a + a + -invSucc 1) * u) = Bt
  have hBt0 : R.Le (R.ofQ 0) Bt := hBt ▸ R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) hE0
  -- the error constant
  refine R.le_trans (R.le_of_le_add_small (Y := Bt * R.ofQ (mq 12))
    (c := 4 + 8 * (gedgeF_dec (qAdm u)).1 + 4 * ((qAdm u).CH * KZw KZ)) fun n => ?_) (R.le_of_eqv ?_)
  rotate_left
  · rw [← hBt]
    exact RE.eqv [R.exp (R.ofQ (a + a + -invSucc 1) * u)] (e1 := .mul (.mul (.const (mq (40 * L * S0.adm.CH))) (.var 0)) (.const (mq 12)))
      (e2 := .mul (.const (mq (480 * L * S0.adm.CH))) (.var 0)) fun v => by
        simp only [RE.ev]; generalize S0.adm.CH = C0; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring
  -- precision `n`
  have hk1 := gkW_pos (qAdm u) n
  obtain ⟨Z⟩ := hZ ((gkW (qAdm u)) n) hk1
  generalize hk : (gkW (qAdm u)) n = k at hk1 Z
  have G := wside_of_zside Z
  have hkn0 : n ≤ k := by rw [← hk]; unfold gkW; omega
  have hkn : Q.Le (invSucc k * invSucc k) (invSucc n) :=
    Q.le_trans (Q.le_trans (Q.mul_le_mul_left' (invSucc_nonneg k) (invSucc_le_one k))
      (Q.le_of_eqv (by unfold Q.Eqv; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; iring))) (invSucc_anti hkn0)
  have hBd := wcR_bd G hlt ha0
  obtain ⟨c0, hc0⟩ := wc_xi_low hz ha4 haθ (k + 2)
  have hl : ∀ z, (wcR G hlt).In z → R.Le (R.ofQ (invSucc (c0 + cWk G))) (norm (Xi z)) := fun z hz' => by
    have him : R.Le (R.abs z.im) (R.ofQ (mq (k + 2))) :=
      R.abs_le_of_both (R.le_trans hz'.2.2 (R.ofQ_le (Q.le_of_lt G.yhi)))
        (R.le_trans (R.neg_le_neg hz'.2.1) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (-G.y)))
          (e2 := .const (G.y)) fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [neg_num, neg_den]; iring))
          (R.ofQ_le (Q.le_of_lt G.yhi))))
    exact R.le_trans (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _))) (hc0 z hz'.1.1 hz'.1.2 him)
  have H := wcH (qAdm u) G hlt ha0 hl
  have cau := rect_cauchy H.2.eF H.2.uF H.2.der (M := k + 2) (by omega) (wcR G hlt) (fun _ h => h) hBd
  unfold rint at cau
  have hR := wc_rint_alg _ _ _ _ cau
  -- the right edge is that of the explicit formula
  have hcg := intI_congr_on (vp_uci (H.2.uF.mono (fun _ h => h)) (Q.le_of_lt (wcR G hlt).hx) (Q.le_refl _) (k + 2))
    (vp_uci (ucs_wFh ((adWEnt (qAdm u)).holo (rWk_bd G)) (xiHolo (rWk_bd G)) (mWk G)).2 (Q.le_of_lt (rWk G).hx)
      (Q.le_refl _) (k + 2)) hBd.y1 hBd.y2 (rWk_bd G).y1 (rWk_bd G).y2 (Q.le_of_lt (ylt_k G)) fun q q0 q1 => by
    have hin := vp_in (wcR G hlt) (Q.le_of_lt (wcR G hlt).hx) (Q.le_refl _) (R.ofQ q)
    have ev : Eqv (vp (rWk G).x2 (rWk G).y1 (rWk G).y2 (R.ofQ q)) (rE (R.ofQ q)) := ⟨R.eqv_refl _, clamp_self q0 q1⟩
    have hq : R.Le (R.abs (R.ofQ q)) (R.ofQ (mq (k + 2))) := R.abs_ofQ_le (Q.abs_le_between (wqabs_ny G) (wqabs_y G) q0 q1)
    have hX : R.Le (R.ofQ (invSucc (cWk G))) (norm (Xi (rE (R.ofQ q)))) :=
      R.le_trans (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _))) (xiE_low hq)
    exact wc_right_eq (qAdm u) G (hl _ hin) (R.le_trans hX (R.le_of_eqv (norm_respects (Xi_respects (eqv_symm ev)))))
  have hI := eqv_trans (eqv_symm ((grightW_k (qAdm u)) G)) (eqv_trans (eqv_symm hcg) hR)
  have fin := wc_fin_alg (gWArith (qAdm u)) _ _ _ _ hI
  -- the edge
  have tr := edge_trunc (gedgeF_loc (qAdm u)).2 (gedgeF_dec (qAdm u)).2 G (n := n) (by rw [← hk])
  have hE1 := R.le_of_eqv_of_le (norm_respects (add_respects (eqv_symm (gedgeF_int (qAdm u))) (eqv_refl _))) tr
  -- the left edge
  have h1k : Q.Lt 1 (mq (k + 1)) := by
    unfold Q.Lt mq ofInt; simp only [show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega
  have hy1 : Q.Lt 1 G.y := Q.lt_of_lt_of_le h1k G.ylo
  have hLe := wc_left_int hL ha4 ha2 hu G hlt ha0 hl (H.2.uF.mono (fun _ h => h)) hk1
  rw [hBt] at hLe
  -- top and bottom
  have hab := wc_hab ha0 ha2
  have hcl : ∀ y : R, R.Le (R.ofQ (-invSucc 3)) (R.clampQ a (invSucc 3 + invSucc 1) y) ∧
      R.Le (R.clampQ a (invSucc 3 + invSucc 1) y) (R.ofQ (invSucc 3 + invSucc 1)) := fun y =>
    ⟨R.le_trans (R.ofQ_le (Q.le_trans (by unfold Q.Le invSucc; decide) ha0)) (R.clampQ_lo _ _ y),
     R.clampQ_hi (Q.le_of_lt hlt) y⟩
  have hTop := wc_horiz_bd (hp_uci (H.2.uF.mono (fun _ h => h)) (Q.le_of_lt (wcR G hlt).hy) (Q.le_refl _) (k + 2))
    hBd.x1 hBd.x2 hab hkn (fun y => wc_top_pt (qAdm u) G (Nat.le_add_left _ _) (hcl y).1 (hcl y).2)
  have hBot := wc_horiz_bd (hp_uci (H.2.uF.mono (fun _ h => h)) (Q.le_refl _) (Q.le_of_lt (wcR G hlt).hy) (k + 2))
    hBd.x1 hBd.x2 hab hkn (fun y => wc_bot_pt (qAdm u) G (Nat.le_add_left _ _) (hcl y).1 (hcl y).2)
  refine R.le_trans fin (R.le_trans (R.add_le_add hE1 (R.add_le_add (R.add_le_add hLe hTop) hBot)) (R.le_of_eqv ?_))
  generalize (gedgeF_dec (qAdm u)).1 = KF
  generalize (qAdm u).CH * KZw KZ = D
  exact RE.eqv [Bt] (e1 := .add (.const (mq (4 + 8 * KF) * invSucc n)) (.add (.add (.mul (.var 0) (.const (mq 12)))
      (.const (mq (2 * D) * invSucc n))) (.const (mq (2 * D) * invSucc n))))
    (e2 := .add (.mul (.var 0) (.const (mq 12))) (.const (ofInt ((4 + 8 * KF + 4 * D : Nat) : Int) * invSucc n)))
    fun v => by simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, add_num, add_den]; push_cast; iring

end Cx

end TDLean.Constructive
