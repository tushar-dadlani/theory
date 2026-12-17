/-
  TDLean.Constructive.CxLiXiSer -- **W1044: `ξ(1 + u) = Σ_j a_j u^j`, the Taylor series of ξ at s = 1** (move 14, L1(a)).

  The coefficients `Cx.xiA j` of W1031 were *defined* from the theta moments. Here they are shown to be the
  Taylor coefficients of the tower's `ξ` at `s = 1` (`w = 1/2`), with a geometric remainder on every disc:

  * `Cx.lx_mom_real`: for real `v` the moments `m_k(v)` are real (`G_v` is real, `Cx.Gv_conj`, `Cx.HInt_conj`), so
    `m_k(1/2) = Cx.liMomH k`, `m_k(0) = Cx.liMom0 k`;
  * `Cx.lx_coef`: `(h⁺)ᵏ/k!·m_k(1/2) + (h⁻)ᵏ/k!·m_k(0) = L_k uᵏ` for `h^± = ±u/2` (`L_k = Cx.xiL k`);
  * `Cx.lx_lz_ser`: `Λ(u) = I(1/2 + u/2) + I(−u/2) = Σ_k L_k uᵏ` with remainder `4·G_U·2^{−(K+1)}` on `‖u‖ ≤ U`;
  * **`Cx.li_xi_ser`**: for `‖u‖ ≤ U`,

        ‖Xi(1/2 + u/2) − Σ_{j ≤ N+2} a_j u^j‖ ≤ lxC U · 2^{−(N+1)},

    i.e. **`ξ(1 + u) = Σ_j a_j u^j` on every disc** (`Xi w = ξ(2w)`), with `a_j = Cx.xiA j`.

  So the `λ_n` of W1031 (`Cx.liL`, positive for `n ≤ 100` by `Cx.li_pos_100`) are built from the Taylor
  coefficients of the tower's `ξ` at `s = 1`, as in Li's definition.

  RH is open; nothing here bears on it. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLiSer
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Real moments -/

theorem lx_im_zero {z : Cx} (h : Eqv (conj z) z) : Eqv z (ofR z.re) := by
  refine ⟨R.eqv_refl _, ?_⟩
  show R.Eqv z.im (R.ofQ 0)
  refine R.eqv_trans (RE.eqv [z.im] (e1 := .var 0) (e2 := .mul (.const (invSucc 1)) (.add (.var 0) (.var 0)))
    fun v => by qrc) (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.add_respects (R.eqv_refl _)
      (R.eqv_symm h.2))) ?_)
  exact RE.eqv [z.im] (e1 := .mul (.const (invSucc 1)) (.add (.var 0) (.neg (.var 0)))) (e2 := .const 0)
    fun v => by qrc

theorem lx_GV_real (a : R) (x : R) : Eqv (conj (GV (ofR a) x)) (GV (ofR a) x) :=
  eqv_trans (eqv_symm (Gv_conj (ofR a) (norm_le_cxM _) (norm_le_cxM (conj (ofR a))) x))
    (Gv_congr (conj_ofR' a) _ _ x)

theorem lx_momF_real (a : R) (k : Nat) (x : R) : Eqv (conj (liMomF (ofR a) k x)) (liMomF (ofR a) k x) :=
  eqv_trans (conj_mul' _ _) (mul_respects (conj_ofR' _) (lx_GV_real a x))

theorem lx_mom_conj (a : R) (k : Nat) : Eqv (conj (liMom (ofR a) k)) (liMom (ofR a) k) :=
  eqv_trans (eqv_symm (HInt_conj (momF_locuc (ofR a) k) (momF_rdecay (ofR a) k)
    (locuc_conj (momF_locuc (ofR a) k)) (rdecay_conj (momF_rdecay (ofR a) k))))
    (HInt_congr _ _ _ _ fun x => lx_momF_real a k x)

/-- **The moments at real `v` are real.** -/
theorem lx_mom_real (a : R) (k : Nat) : Eqv (liMom (ofR a) k) (ofR (liMom (ofR a) k).re) :=
  lx_im_zero (lx_mom_conj a k)

/-! ## The coefficients -/

theorem lx_powQ (q : Q) (k : Nat) : Eqv (pow (ofR (R.ofQ q)) k) (ofR (R.ofQ (liPq q k))) :=
  eqv_trans (ls_pow_ofR _ k) (ofR_respects' (li_pw_ofQ q k))

theorem lx_pq2 : ∀ k, Q.Eqv (liPq (mq 2) k) (mq (2 ^ k))
  | 0 => by decide
  | k + 1 => by
    have ih := lx_pq2 k
    show Q.Eqv (liPq (mq 2) k * mq 2) (mq (2 ^ (k + 1)))
    refine Q.eqv_trans (Q.mul_respects ih (Q.eqv_refl _)) ?_
    unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Nat.pow_succ]; push_cast; iring

theorem lx_cancel {a b c : Q} (hA : Q.Eqv (a * c) 1) (hB : Q.Eqv (b * c) 1) : Q.Eqv a b := by
  have e1 : Q.Eqv a (a * (b * c)) := Q.eqv_trans (by unfold Q.Eqv; simp only [mul_num, mul_den,
    show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring : Q.Eqv a (a * 1))
    (Q.mul_respects (Q.eqv_refl a) (Q.eqv_symm hB))
  have e2 : Q.Eqv (a * (b * c)) (b * (a * c)) := by
    unfold Q.Eqv; simp only [mul_num, mul_den, Int.natCast_mul]; iring
  have e3 : Q.Eqv (b * (a * c)) b := Q.eqv_trans (Q.mul_respects (Q.eqv_refl b) hA)
    (by unfold Q.Eqv; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; push_cast; iring)
  exact Q.eqv_trans e1 (Q.eqv_trans e2 e3)

/-- **`1/(k!·2ᵏ) = (1/k!)·(1/2)ᵏ`.** -/
theorem lx_liD (k : Nat) : Q.Eqv (⟨1, liD k, liD_pos k⟩ : Q) (tm (mq 1) k * liPq (invSucc 1) k) := by
  refine lx_cancel (c := mq (fact k) * liPq (mq 2) k) ?_ ?_
  · refine Q.eqv_trans (Q.mul_respects (Q.eqv_refl _) (Q.mul_respects (Q.eqv_refl _) (lx_pq2 k))) ?_
    unfold Q.Eqv mq ofInt liD; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; push_cast; iring
  · refine Q.eqv_trans (by unfold Q.Eqv; simp only [mul_num, mul_den, Int.natCast_mul]; iring :
      Q.Eqv (tm (mq 1) k * liPq (invSucc 1) k * (mq (fact k) * liPq (mq 2) k))
        ((mq (fact k) * tm (mq 1) k) * (liPq (invSucc 1) k * liPq (mq 2) k)))
      (Q.eqv_trans (Q.mul_respects (tm_fact k) (ls_pq_inv2 k)) (by decide))

theorem lx_sg_resp (k : Nat) {x y : R} (h : R.Eqv x y) : R.Eqv (liSg k x) (liSg k y) := by
  unfold liSg; split
  · exact h
  · exact R.neg_respects h

theorem lx_sg_mul (k : Nat) (x c : R) : R.Eqv (liSg k x * c) (liSg k (x * c)) := by
  unfold liSg; split
  · exact R.eqv_refl _
  · exact RE.eqv [x, c] (e1 := .mul (.neg (.var 0)) (.var 1)) (e2 := .neg (.mul (.var 0) (.var 1)))
      fun v => by qring

/-- `(−1/2)ᵏ x = (−1)ᵏ (1/2)ᵏ x`. -/
theorem lx_sg_pq : ∀ k (x : R), R.Eqv (R.ofQ (liPq (-invSucc 1) k) * x) (liSg k (R.ofQ (liPq (invSucc 1) k) * x))
  | 0, x => by
    show R.Eqv (R.ofQ 1 * x) (if 0 % 2 = 0 then R.ofQ 1 * x else -(R.ofQ 1 * x))
    rw [if_pos rfl]; exact R.eqv_refl _
  | k + 1, x => by
    have ih := lx_sg_pq k (R.ofQ (-invSucc 1) * x)
    have e0 : R.Eqv (R.ofQ (liPq (-invSucc 1) (k + 1)) * x)
        (R.ofQ (liPq (-invSucc 1) k) * (R.ofQ (-invSucc 1) * x)) :=
      RE.eqv [x] (e1 := .mul (.const (liPq (-invSucc 1) k * -invSucc 1)) (.var 0))
        (e2 := .mul (.const (liPq (-invSucc 1) k)) (.mul (.const (-invSucc 1)) (.var 0))) fun v => by qrc
    refine R.eqv_trans e0 (R.eqv_trans ih ?_)
    show R.Eqv (if k % 2 = 0 then _ else _) (if (k + 1) % 2 = 0 then _ else _)
    by_cases hk : k % 2 = 0
    · rw [if_pos hk, if_neg (by omega)]
      exact RE.eqv [x] (e1 := .mul (.const (liPq (invSucc 1) k)) (.mul (.const (-invSucc 1)) (.var 0)))
        (e2 := .neg (.mul (.const (liPq (invSucc 1) k * invSucc 1)) (.var 0))) fun v => by qrc
    · rw [if_neg hk, if_pos (by omega)]
      exact RE.eqv [x] (e1 := .neg (.mul (.const (liPq (invSucc 1) k)) (.mul (.const (-invSucc 1)) (.var 0))))
        (e2 := .mul (.const (liPq (invSucc 1) k * invSucc 1)) (.var 0)) fun v => by qrc

/-- The real identity behind the coefficients. -/
theorem lx_coefR (k : Nat) (MH M0 : R) :
    R.Eqv (R.ofQ (tm (mq 1) k) * R.ofQ (liPq (invSucc 1) k) * MH + R.ofQ (tm (mq 1) k) * R.ofQ (liPq (-invSucc 1) k) * M0)
      ((MH + liSg k M0) * R.ofQ ⟨1, liD k, liD_pos k⟩) := by
  have hD := R.ofQ_eqv (lx_liD k)
  have e1 : R.Eqv (R.ofQ (tm (mq 1) k) * R.ofQ (liPq (invSucc 1) k) * MH) (MH * R.ofQ ⟨1, liD k, liD_pos k⟩) :=
    R.eqv_trans (RE.eqv [MH] (e1 := .mul (.mul (.const (tm (mq 1) k)) (.const (liPq (invSucc 1) k))) (.var 0))
      (e2 := .mul (.var 0) (.const (tm (mq 1) k * liPq (invSucc 1) k))) fun v => by qrc)
      (R.mul_respects (R.eqv_refl _) (R.eqv_symm hD))
  have e2 : R.Eqv (R.ofQ (tm (mq 1) k) * R.ofQ (liPq (-invSucc 1) k) * M0)
      (liSg k M0 * R.ofQ ⟨1, liD k, liD_pos k⟩) := by
    refine R.eqv_trans (RE.eqv [M0] (e1 := .mul (.mul (.const (tm (mq 1) k)) (.const (liPq (-invSucc 1) k))) (.var 0))
      (e2 := .mul (.const (liPq (-invSucc 1) k)) (.mul (.const (tm (mq 1) k)) (.var 0))) fun v => by qrc)
      (R.eqv_trans (lx_sg_pq k _) (R.eqv_trans (lx_sg_resp k ?_) (R.eqv_symm (lx_sg_mul k _ _))))
    exact R.eqv_trans (RE.eqv [M0] (e1 := .mul (.const (liPq (invSucc 1) k)) (.mul (.const (tm (mq 1) k)) (.var 0)))
      (e2 := .mul (.var 0) (.const (tm (mq 1) k * liPq (invSucc 1) k))) fun v => by qrc)
      (R.mul_respects (R.eqv_refl _) (R.eqv_symm hD))
  refine R.eqv_trans (R.add_respects e1 e2) ?_
  exact RE.eqv [MH, liSg k M0, R.ofQ ⟨1, liD k, liD_pos k⟩]
    (e1 := .add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 2))) (e2 := .mul (.add (.var 0) (.var 1)) (.var 2))
    fun v => by qring

/-- `u/2` and `−u/2`. -/
abbrev lxP (u : Cx) : Cx := ofR (R.ofQ (invSucc 1)) * u
abbrev lxM (u : Cx) : Cx := ofR (R.ofQ (-invSucc 1)) * u

theorem lx_alg6 (E Pp Pm U A B : Cx) :
    Eqv ((E * (Pp * U)) * A + (E * (Pm * U)) * B) (((E * Pp) * A + (E * Pm) * B) * U) :=
  CE.eqv [E, Pp, Pm, U, A, B]
    (e1 := .add (.mul (.mul (.var 0) (.mul (.var 1) (.var 3))) (.var 4))
      (.mul (.mul (.var 0) (.mul (.var 2) (.var 3))) (.var 5)))
    (e2 := .mul (.add (.mul (.mul (.var 0) (.var 1)) (.var 4)) (.mul (.mul (.var 0) (.var 2)) (.var 5))) (.var 3))
    (fun v => by cering) (fun v => by cering)

theorem lx_ofR3 (a b c : R) : Eqv (ofR (a * b * c)) ((ofR a * ofR b) * ofR c) :=
  eqv_trans (ofR_mul' _ _) (mul_respects (ofR_mul' _ _) (eqv_refl _))

/-- **The `k`-th coefficient**: `(u/2)ᵏ/k!·m_k(1/2) + (−u/2)ᵏ/k!·m_k(0) = L_k uᵏ`. -/
theorem lx_coef (u : Cx) (k : Nat) :
    Eqv (lsC (lxP u) k * liMom hf k + lsC (lxM u) k * liMom (ofR (R.ofQ 0)) k) (ofR (xiL k) * pow u k) := by
  have pP := eqv_trans (pow_mul (ofR (R.ofQ (invSucc 1))) u k) (mul_respects (lx_powQ _ k) (eqv_refl _))
  have pM := eqv_trans (pow_mul (ofR (R.ofQ (-invSucc 1))) u k) (mul_respects (lx_powQ _ k) (eqv_refl _))
  have mH := lx_mom_real (R.ofQ (invSucc 1)) k
  have m0 := lx_mom_real (R.ofQ 0) k
  refine eqv_trans (add_respects (mul_respects (mul_respects (eqv_refl _) pP) mH)
    (mul_respects (mul_respects (eqv_refl _) pM) m0)) (eqv_trans (lx_alg6 _ _ _ _ _ _) ?_)
  refine mul_respects (eqv_trans (eqv_symm (add_respects (lx_ofR3 _ _ _) (lx_ofR3 _ _ _)))
    (eqv_trans (eqv_symm (ofR_add _ _)) (ofR_respects' ?_))) (eqv_refl _)
  exact lx_coefR k _ _

/-! ## The series of `Λ` -/

theorem lx_half_le (q : Q) (hq : Q.Le (Q.abs q) 1) (z : Cx) : R.Le (norm (ofR (R.ofQ q) * z)) (norm z) :=
  R.le_trans (norm_mul_le_of (R.le_of_eqv_of_le (norm_ofR _) (R.abs_ofQ_le hq)))
    (R.le_of_eqv (RE.eqv [norm z] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qrc))

/-- The decay constant of the two moment families on `‖h‖ ≤ U`. -/
abbrev lxG (U : Nat) : Nat := gvK (cxM hf) (3 * U) + gvK (cxM (ofR (R.ofQ 0))) (3 * U)

theorem lx_split_alg (A B SA SB : Cx) : Eqv ((A + B) + -(SA + SB)) ((A + -SA) + (B + -SB)) :=
  CE.eqv [A, B, SA, SB] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.add (.var 2) (.var 3))))
    (e2 := .add (.add (.var 0) (.neg (.var 2))) (.add (.var 1) (.neg (.var 3))))
    (fun v => by cering) (fun v => by cering)

theorem lx_arg_alg (u : Cx) : Eqv (hf + -(hf + lxP u)) (ofR (R.ofQ 0) + lxM u) :=
  CE.eqv [u] (e1 := .add (.const (invSucc 1)) (.neg (.add (.const (invSucc 1)) (.mul (.const (invSucc 1)) (.var 0)))))
    (e2 := .add (.const 0) (.mul (.const (-invSucc 1)) (.var 0))) (fun v => by cering) (fun v => by cering)

/-- **`Λ(u) = I(1/2 + u/2) + I(−u/2) = Σ_k L_k uᵏ`**, remainder `4·G_U·2^{−(K+1)}` on `‖u‖ ≤ U`. -/
theorem lx_lz_ser (u : Cx) {U : Nat} (hU : R.Le (norm u) (R.ofQ (mq U))) (K : Nat) :
    R.Le (norm (Lz (hf + lxP u) + -dsum (fun k => ofR (xiL k) * pow u k) K))
      (R.ofQ (liPq (invSucc 1) (K + 1) * mq (lxG U)) * R.ofQ (mq 4)) := by
  have hP : R.Le (norm (lxP u)) (R.ofQ (mq U)) := R.le_trans (lx_half_le _ (by decide) u) hU
  have hM : R.Le (norm (lxM u)) (R.ofQ (mq U)) := R.le_trans (lx_half_le _ (by decide) u) hU
  have s1 := ls_iw_ser hf (lxP u) hP K
  have s2 := ls_iw_ser (ofR (R.ofQ 0)) (lxM u) hM K
  have eL : Eqv (Lz (hf + lxP u)) (Iw (hf + lxP u) + Iw (ofR (R.ofQ 0) + lxM u)) :=
    add_respects (eqv_refl _) (Iw_respects (lx_arg_alg u))
  have eS : Eqv (dsum (fun k => ofR (xiL k) * pow u k) K)
      (dsum (fun m => lsC (lxP u) m * liMom hf m) K + dsum (fun m => lsC (lxM u) m * liMom (ofR (R.ofQ 0)) m) K) :=
    eqv_trans (dsum_respects (fun k => eqv_symm (lx_coef u k)) K) (dsum_add' _ _ K)
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects eL (neg_respects eS)) (lx_split_alg _ _ _ _)))
    (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add s1 s2) (R.le_of_eqv ?_)))
  refine RE.eqv [] (e1 := .add (.mul (.const (liPq (invSucc 1) (K + 1) * mq (gvK (cxM hf) (3 * U)))) (.const (mq 4)))
      (.mul (.const (liPq (invSucc 1) (K + 1) * mq (gvK (cxM (ofR (R.ofQ 0))) (3 * U)))) (.const (mq 4))))
    (e2 := .mul (.const (liPq (invSucc 1) (K + 1) * mq (gvK (cxM hf) (3 * U) + gvK (cxM (ofR (R.ofQ 0))) (3 * U))))
      (.const (mq 4))) fun v => ?_
  simp only [RE.ev]; generalize liPq (invSucc 1) (K + 1) = p
  generalize gvK (cxM hf) (3 * U) = a; generalize gvK (cxM (ofR (R.ofQ 0))) (3 * U) = b
  unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul, Int.natCast_add]
  push_cast; iring

/-! ## The series of `ξ` -/

theorem lx_xiA1 : Eqv (ofR (xiA 1)) (ofR (xiL 0) * hf) := ofR_mul' _ _

theorem lx_xiA2 (j : Nat) : Eqv (ofR (xiA (j + 2))) ((ofR (xiL (j + 1)) + ofR (xiL j)) * hf) :=
  eqv_trans (ofR_mul' _ _) (mul_respects (ofR_add _ _) (eqv_refl _))

/-- **The partial sums of `ξ` from those of `Λ`**:
`Σ_{j ≤ N+2} a_j u^j = 1/2 + (1/2)(u + u²)·Σ_{k ≤ N} L_k uᵏ + (u/2)·L_{N+1} u^{N+1}`. -/
theorem lx_part (u : Cx) : ∀ N, Eqv (dsum (fun j => ofR (xiA j) * pow u j) (N + 2))
    (hf + (hf * (u + u * u)) * dsum (fun k => ofR (xiL k) * pow u k) N + (hf * u) * (ofR (xiL (N + 1)) * pow u (N + 1)))
  | 0 => by
    show Eqv (ofR (xiA 0) * pow u 0 + ofR (xiA 1) * (pow u 0 * u) + ofR (xiA 2) * ((pow u 0 * u) * u))
      (hf + (hf * (u + u * u)) * (ofR (xiL 0) * pow u 0) + (hf * u) * (ofR (xiL 1) * (pow u 0 * u)))
    refine eqv_trans (add_respects (add_respects (eqv_refl _) (mul_respects lx_xiA1 (eqv_refl _)))
      (mul_respects (lx_xiA2 0) (eqv_refl _))) ?_
    exact CE.eqv [ofR (xiL 0), ofR (xiL 1), u]
      (e1 := .add (.add (.mul (.const (invSucc 1)) (.const 1)) (.mul (.mul (.var 0) (.const (invSucc 1)))
        (.mul (.const 1) (.var 2)))) (.mul (.mul (.add (.var 1) (.var 0)) (.const (invSucc 1)))
          (.mul (.mul (.const 1) (.var 2)) (.var 2))))
      (e2 := .add (.add (.const (invSucc 1)) (.mul (.mul (.const (invSucc 1)) (.add (.var 2) (.mul (.var 2) (.var 2))))
        (.mul (.var 0) (.const 1)))) (.mul (.mul (.const (invSucc 1)) (.var 2)) (.mul (.var 1) (.mul (.const 1) (.var 2)))))
      (fun v => by cering) (fun v => by cering)
  | N + 1 => by
    have ih := lx_part u N
    show Eqv (dsum (fun j => ofR (xiA j) * pow u j) (N + 2) + ofR (xiA (N + 1 + 2)) * ((pow u (N + 1) * u) * u))
      (hf + (hf * (u + u * u)) * (dsum (fun k => ofR (xiL k) * pow u k) N + ofR (xiL (N + 1)) * pow u (N + 1))
        + (hf * u) * (ofR (xiL (N + 2)) * (pow u (N + 1) * u)))
    refine eqv_trans (add_respects ih (mul_respects (lx_xiA2 (N + 1)) (eqv_refl _))) ?_
    exact CE.eqv [dsum (fun k => ofR (xiL k) * pow u k) N, pow u (N + 1), ofR (xiL (N + 1)), ofR (xiL (N + 2)), u]
      (e1 := .add (.add (.add (.const (invSucc 1)) (.mul (.mul (.const (invSucc 1)) (.add (.var 4) (.mul (.var 4) (.var 4))))
        (.var 0))) (.mul (.mul (.const (invSucc 1)) (.var 4)) (.mul (.var 2) (.var 1))))
        (.mul (.mul (.add (.var 3) (.var 2)) (.const (invSucc 1))) (.mul (.mul (.var 1) (.var 4)) (.var 4))))
      (e2 := .add (.add (.const (invSucc 1)) (.mul (.mul (.const (invSucc 1)) (.add (.var 4) (.mul (.var 4) (.var 4))))
        (.add (.var 0) (.mul (.var 2) (.var 1))))) (.mul (.mul (.const (invSucc 1)) (.var 4))
          (.mul (.var 3) (.mul (.var 1) (.var 4)))))
      (fun v => by cering) (fun v => by cering)

theorem lx_xi_alg (u L D T : Cx) :
    Eqv ((ofR (R.ofQ 2) * ((hf + lxP u) * ((hf + lxP u) + -hf))) * L + hf +
        -(hf + (hf * (u + u * u)) * D + (hf * u) * T))
      ((hf * (u + u * u)) * (L + -D) + -((hf * u) * ((L + -D) + -(L + -(D + T))))) :=
  CE.eqv [u, L, D, T]
    (e1 := .add (.add (.mul (.mul (.const 2) (.mul (.add (.const (invSucc 1)) (.mul (.const (invSucc 1)) (.var 0)))
      (.add (.add (.const (invSucc 1)) (.mul (.const (invSucc 1)) (.var 0))) (.neg (.const (invSucc 1)))))) (.var 1))
        (.const (invSucc 1)))
      (.neg (.add (.add (.const (invSucc 1)) (.mul (.mul (.const (invSucc 1)) (.add (.var 0) (.mul (.var 0) (.var 0))))
        (.var 2))) (.mul (.mul (.const (invSucc 1)) (.var 0)) (.var 3)))))
    (e2 := .add (.mul (.mul (.const (invSucc 1)) (.add (.var 0) (.mul (.var 0) (.var 0)))) (.add (.var 1) (.neg (.var 2))))
      (.neg (.mul (.mul (.const (invSucc 1)) (.var 0)) (.add (.add (.var 1) (.neg (.var 2)))
        (.neg (.add (.var 1) (.neg (.add (.var 2) (.var 3)))))))))
    (fun v => by cering) (fun v => by cering)

/-- The constant of the `ξ` series on `‖u‖ ≤ U`. -/
abbrev lxC (U : Nat) : Q := mq (4 * (3 * U + U * U) * lxG U)

/-- **`ξ(1 + u) = Σ_j a_j u^j` on every disc** (`Xi w = ξ(2w)`, `w = 1/2 + u/2`, `a_j = Cx.xiA j`):
`‖Xi(1/2 + u/2) − Σ_{j ≤ N+2} a_j u^j‖ ≤ lxC U · 2^{−(N+1)}` for `‖u‖ ≤ U`. -/
theorem li_xi_ser (u : Cx) {U : Nat} (hU : R.Le (norm u) (R.ofQ (mq U))) (N : Nat) :
    R.Le (norm (Xi (hf + lxP u) + -dsum (fun j => ofR (xiA j) * pow u j) (N + 2)))
      (R.ofQ (lxC U * liPq (invSucc 1) (N + 1))) := by
  have e := eqv_trans (add_respects (eqv_refl _) (neg_respects (lx_part u N)))
    (lx_xi_alg u (Lz (hf + lxP u)) (dsum (fun k => ofR (xiL k) * pow u k) N) (ofR (xiL (N + 1)) * pow u (N + 1)))
  have hu0 := norm_nonneg u
  have hUU : R.Le (norm (u + u * u)) (R.ofQ (mq U) + R.ofQ (mq U) * R.ofQ (mq U)) :=
    R.le_trans (norm_add_le _ _) (R.add_le_add hU (R.le_trans (norm_mul_le _ _)
      (rmul_le2 hU hU (R.ofQ_le (ofInt_nonneg _)) hu0)))
  have hA : R.Le (norm (hf * (u + u * u))) (R.ofQ (mq U) + R.ofQ (mq U) * R.ofQ (mq U)) :=
    R.le_trans (lx_half_le _ (by decide) _) hUU
  have hB : R.Le (norm (hf * u)) (R.ofQ (mq U)) := R.le_trans (lx_half_le _ (by decide) _) hU
  have s0 := lx_lz_ser u hU N
  have s1 := lx_lz_ser u hU (N + 1)
  have hP0 : Q.Le 0 (liPq (invSucc 1) (N + 1) * mq (lxG U)) :=
    Q.mul_nonneg (ls_pq_nonneg (invSucc_nonneg 1) _) (ofInt_nonneg _)
  have h10 : R.Le (R.ofQ (liPq (invSucc 1) (N + 1 + 1) * mq (lxG U)) * R.ofQ (mq 4))
      (R.ofQ (liPq (invSucc 1) (N + 1) * mq (lxG U)) * R.ofQ (mq 4)) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (liPq (invSucc 1) (N + 1) * invSucc 1 * mq (lxG U)))
      (.const (mq 4))) (e2 := .mul (.mul (.const (liPq (invSucc 1) (N + 1) * mq (lxG U))) (.const (mq 4)))
        (.const (invSucc 1))) fun v => by qrc)) ?_
    refine R.le_trans (R.mul_le_mul_left' (R.mul_nonneg (R.ofQ_le hP0) (R.ofQ_le (ofInt_nonneg 4)))
      (R.ofQ_le (by decide : Q.Le (invSucc 1) 1))) (R.le_of_eqv ?_)
    exact RE.eqv [] (e1 := .mul (.mul (.const (liPq (invSucc 1) (N + 1) * mq (lxG U))) (.const (mq 4))) (.const 1))
      (e2 := .mul (.const (liPq (invSucc 1) (N + 1) * mq (lxG U))) (.const (mq 4))) fun v => by qrc
  refine R.le_of_eqv_of_le (norm_respects e) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add
    (R.le_trans (norm_mul_le _ _) (rmul_le2 hA s0 (R.le_trans (norm_nonneg _) hA) (norm_nonneg _)))
    (R.le_of_eqv_of_le (norm_neg _) (R.le_trans (norm_mul_le _ _) (rmul_le2 hB (R.le_trans (norm_add_le _ _)
      (R.add_le_add s0 (R.le_of_eqv_of_le (norm_neg _) (R.le_trans s1 h10)))) (R.le_trans (norm_nonneg _) hB)
      (norm_nonneg _))))) (R.le_of_eqv ?_)))
  refine RE.eqv [] (e1 := .add (.mul (.add (.const (mq U)) (.mul (.const (mq U)) (.const (mq U))))
      (.mul (.const (liPq (invSucc 1) (N + 1) * mq (lxG U))) (.const (mq 4))))
      (.mul (.const (mq U)) (.add (.mul (.const (liPq (invSucc 1) (N + 1) * mq (lxG U))) (.const (mq 4)))
        (.mul (.const (liPq (invSucc 1) (N + 1) * mq (lxG U))) (.const (mq 4))))))
    (e2 := .const (mq (4 * (3 * U + U * U) * lxG U) * liPq (invSucc 1) (N + 1))) fun v => ?_
  simp only [RE.ev]; generalize liPq (invSucc 1) (N + 1) = p; generalize lxG U = g
  unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul, Int.natCast_add]
  push_cast; iring

end Cx

end TDLean.Constructive
