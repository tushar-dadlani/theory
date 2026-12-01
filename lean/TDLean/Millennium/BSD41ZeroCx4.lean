/-
  TDLean.Millennium.BSD41ZeroCx4 -- **`L(y² = x³ − 1681x, 1) = 0`, choice-free: the Gauss sum of `χ₄₁` and
  the twist identity**.

  * `gauss41Z41d`: `G(m) = Σ_{r<41} χ₄₁(r) e(mr/41) = χ₄₁(m) τ` (`Cx.gauss_table`, fibres by `decide +kernel`);
  * **`tau41_sq`**: `τ² = 41` (`τ² = Σ_s N(s) e(s/41)` with `N(0) = 40`, `N(s) = −1` otherwise, and
    `Cx.sum_fconst41`);
  * **`twistZ41`**: `Σ_{a<41} χ₄₁(a) R(t − 4ai/41) = τ · e^{lB − log 41} · P(u)` for `t = 4eᵘ/√53792`, where `R` is
    the Eichler integral of `32a2` in the rotated coordinate (`RZ41`) and `P = PZ41 c41 (log 41)`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSD41ZeroCx1
import TDLean.Millennium.BSD41ZeroCx4a
import TDLean.Constructive.CxBSD41Four1
import TDLean.Constructive.CxThChi1

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false

/-! ## The Gauss sum of `χ₄₁` -/

/-- **`G(m) = χ₄₁(m) τ`.** -/
theorem gauss41Z41d (m : Nat) : Eqv (gaussG 40 chi41v m) (ofZ (chi41v (m % 41)) * tauGc 40 chi41v) :=
  gauss_table 40 chi41v chi41_fibZ41d m

/-! ## `τ² = 41` -/

theorem tau_pair_algZ41d (x y : Int) (X Y : Cx) : Eqv ((ofZ x * X) * (ofZ y * Y)) (ofZ (x * y) * (X * Y)) :=
  eqv_trans (CE.eqv [ofZ x, X, ofZ y, Y] (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
    (e2 := .mul (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))) (fun v => by cering) (fun v => by cering))
    (mul_respects (eqv_symm (ofZ_mul x y)) (eqv_refl _))

/-- **`τ(χ₄₁)² = 41`.** -/
theorem tau41_sq : Eqv (tauGc 40 chi41v * tauGc 40 chi41v) (ofR (R.ofQ (mq 41))) := by
  have e1 := esum_mul_esum (fun t => ofZ (chi41v t) * eQ 40 t) (fun t => ofZ (chi41v t) * eQ 40 t) (40 + 1) (40 + 1)
  have e2 : Eqv (esum (fun j => esum (fun l => (ofZ (chi41v j) * eQ 40 j) * (ofZ (chi41v l) * eQ 40 l)) (40 + 1)) (40 + 1))
      (esum (fun j => esum (fun l => (fun i => ofZ (vpZ41d i) * eQ 40 (spZ41d i)) (41 * j + l)) 41) 41) :=
    esum_respects' fun j _ => esum_respects' fun l hl => by
      refine eqv_trans (tau_pair_algZ41d _ _ _ _) ?_
      show Eqv _ (ofZ (chi41v ((41 * j + l) / 41) * chi41v ((41 * j + l) % 41)) * eQ 40 (((41 * j + l) / 41 + (41 * j + l) % 41) % 41))
      rw [show (41 * j + l) / 41 = j by omega, show (41 * j + l) % 41 = l by omega]
      exact mul_respects (eqv_refl _) (eQ_mulm41 40 j l)
  have e3 := esum_blk41 (fun i => ofZ (vpZ41d i) * eQ 40 (spZ41d i)) 41 41
  have e4 := esum_fiber vpZ41d spZ41d (eQ 40) 41 (41 * 41) (fun r _ => Nat.mod_lt _ (by decide))
  have e5 := sum_fconst41 (fun t => fibZ vpZ41d spZ41d (41 * 41) t) fibp_constZ41d
  rw [fibp_valZ41d] at e5
  exact eqv_trans e1 (eqv_trans e2 (eqv_trans e3 (eqv_trans e4 e5)))

/-! ## The twist identity -/

/-- `t(u) = 4eᵘ/√53792 = e^{u − log 41 − (1/2) log 2}`. -/
abbrev tZ41d (u : R) : R := R.exp (u + -R.lnat 40 + -(R.ofQ (invSucc 1) * R.lnat 1))

/-- `w_a = t − 4ai/41` (`w = −iz`, `z = 4a/41 + it`). -/
abbrev waZ41d (u : R) (a : Nat) : Cx := ⟨tZ41d u, R.ofQ (-(mq (4 * a) * invSucc 40))⟩

/-- `β = e^{lB} = π · (1/2) · 2^{−1/2}`. -/
theorem explB_Z41d : R.Eqv (R.exp lB) (R.pi * (R.ofQ (invSucc 1) * R.exp (-(R.ofQ (invSucc 1) * R.lnat 1)))) := by
  have e : R.Eqv lB (R.lpi + (-R.lnat 1 + -(R.ofQ (invSucc 1) * R.lnat 1))) := by
    unfold lB
    exact RE.eqv [R.lpi, R.lnat 1] (e1 := .add (.var 0) (.neg (.mul (.const (mq 3 * invSucc 1)) (.var 1))))
      (e2 := .add (.var 0) (.add (.neg (.var 1)) (.neg (.mul (.const (invSucc 1)) (.var 1))))) fun v => by qrc
  exact R.eqv_trans (R.exp_respects e) (R.eqv_trans (R.exp_add _ _) (R.mul_respects R.exp_lpi
    (R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.exp_neg_lnat 1) (R.eqv_refl _)))))

/-- `Λₘ t(u) = e^{Lb m} e^{u − log 41}`. -/
theorem lamT_Z41d (m : Nat) (u : R) :
    R.Eqv (LamZ41 m * tZ41d u) (R.exp (Lb m) * R.exp (u + -R.lnat 40)) := by
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.exp_add _ _)) (R.eqv_symm (R.eqv_trans
    (R.mul_respects (R.eqv_trans (expLb m) (R.mul_respects explB_Z41d (R.eqv_refl _))) (R.eqv_refl _)) ?_))
  exact RE.eqv [R.pi, R.exp (-(R.ofQ (invSucc 1) * R.lnat 1)), R.exp (u + -R.lnat 40)]
    (e1 := .mul (.mul (.mul (.var 0) (.mul (.const (invSucc 1)) (.var 1))) (.const (mq (m + 1)))) (.var 2))
    (e2 := .mul (.mul (.var 0) (.const (mq (m + 1) * invSucc 1))) (.mul (.var 2) (.var 1))) fun v => by qrc

/-- `e^{lB − log 41} e^{log 41 − Lb m} = 1/(m+1)`. -/
theorem coefZ41d (m : Nat) :
    R.Eqv (R.exp (lB + -R.lnat 40) * R.exp (R.lnat 40 + -Lb m)) (R.ofQ (invSucc m)) :=
  R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects (RE.eqv [lB, R.lnat 40, R.lnat m]
    (e1 := .add (.add (.var 0) (.neg (.var 1))) (.add (.var 1) (.neg (.add (.var 0) (.var 2)))))
    (e2 := .neg (.var 2)) fun v => by qrc)) (R.exp_neg_lnat m))

/-- The exponent: `−Λₘ (t − iθ) = −Λₘ t + 2πi (m+1)a/41`. -/
theorem expo_Z41d (m a : Nat) (t : R) :
    Eqv (-(ofR (LamZ41 m)) * (⟨t, R.ofQ (-(mq (4 * a) * invSucc 40))⟩ : Cx))
      (-(ofR (LamZ41 m)) * ofR t + c2pi * ofR (R.ofQ (mq ((m + 1) * a) * invSucc 40))) :=
  ⟨RE.eqv [R.pi, t]
      (e1 := .add (.mul (.neg (.mul (.var 0) (.const (mq (m + 1) * invSucc 1)))) (.var 1))
        (.neg (.mul (.neg (.const 0)) (.const (-(mq (4 * a) * invSucc 40))))))
      (e2 := .add (.add (.mul (.neg (.mul (.var 0) (.const (mq (m + 1) * invSucc 1)))) (.var 1))
        (.neg (.mul (.neg (.const 0)) (.const 0))))
        (.add (.mul (.const 0) (.const (mq ((m + 1) * a) * invSucc 40)))
          (.neg (.mul (.mul (.const 2) (.var 0)) (.const 0))))) fun v => by qrc,
   RE.eqv [R.pi, t]
      (e1 := .add (.mul (.neg (.mul (.var 0) (.const (mq (m + 1) * invSucc 1)))) (.const (-(mq (4 * a) * invSucc 40))))
        (.mul (.neg (.const 0)) (.var 1)))
      (e2 := .add (.add (.mul (.neg (.mul (.var 0) (.const (mq (m + 1) * invSucc 1)))) (.const 0))
        (.mul (.neg (.const 0)) (.var 1)))
        (.add (.mul (.const 0) (.const 0))
          (.mul (.mul (.const 2) (.var 0)) (.const (mq ((m + 1) * a) * invSucc 40))))) fun v => by
        simp only [RE.ev]; generalize v 0 = x; generalize v 1 = y; unfold Q.Eqv mq ofInt invSucc
        simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, Int.natCast_mul,
          show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
          show (0 : Q).den = 1 from rfl]; push_cast; ring⟩

theorem negmul_Z41d (L t : R) : Eqv (-(ofR L) * ofR t) (-ofR (L * t)) :=
  ⟨RE.eqv [L, t] (e1 := .add (.mul (.neg (.var 0)) (.var 1)) (.neg (.mul (.neg (.const 0)) (.const 0))))
      (e2 := .neg (.mul (.var 0) (.var 1))) fun v => by qrc,
   RE.eqv [L, t] (e1 := .add (.mul (.neg (.var 0)) (.const 0)) (.mul (.neg (.const 0)) (.var 1)))
      (e2 := .neg (.const 0)) fun v => by qrc⟩

/-- `e^{−Λₘ w_a} = e^{−e^{Lb m} e^{u − log 41}} e((m+1)a/41)`. -/
theorem expw_Z41d (m a : Nat) (u : R) :
    Eqv (exp (-(ofR (LamZ41 m)) * waZ41d u a))
      (exp (-ofR (R.exp (Lb m) * R.exp (u + -R.lnat 40))) * eQ 40 ((m + 1) * a)) :=
  eqv_trans (exp_respects (expo_Z41d m a (tZ41d u))) (eqv_trans (exp_add _ _) (mul_respects
    (exp_respects (eqv_trans (negmul_Z41d _ _) (neg_respects (ofR_respects' (lamT_Z41d m u))))) (eqv_refl _)))

theorem term_algZ41d (A V E X G : Cx) : Eqv (X * (A * V * (E * G))) ((A * V * E) * (X * G)) :=
  CE.eqv [A, V, E, X, G] (e1 := .mul (.var 3) (.mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 4))))
    (e2 := .mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.mul (.var 3) (.var 4))) (fun v => by cering) (fun v => by cering)

theorem fin_algZ41d (A V E X T C W : Cx) (h : Eqv (C * W) V) :
    Eqv ((A * V * E) * (X * T)) (T * (C * (W * ((X * A) * E)))) := by
  refine eqv_trans ?_ (eqv_symm (CE.eqv [A, E, X, T, C, W]
    (e1 := .mul (.var 3) (.mul (.var 4) (.mul (.var 5) (.mul (.mul (.var 2) (.var 0)) (.var 1)))))
    (e2 := .mul (.mul (.mul (.var 0) (.mul (.var 4) (.var 5))) (.var 1)) (.mul (.var 2) (.var 3)))
    (fun v => by cering) (fun v => by cering)))
  exact mul_respects (mul_respects (mul_respects (eqv_refl _) (eqv_symm h)) (eqv_refl _)) (eqv_refl _)

theorem chi41_bdZ41d (r : Nat) : -1 ≤ chi41v r ∧ chi41v r ≤ 1 := by
  unfold chi41v
  by_cases h1 : r % 41 = 0
  · rw [if_pos h1]; exact ⟨by decide, by decide⟩
  · rw [if_neg h1]
    by_cases h2 : (1870503675702 / 2 ^ (r % 41)) % 2 = 1
    · rw [if_pos h2]; exact ⟨by decide, by decide⟩
    · rw [if_neg h2]; exact ⟨by decide, by decide⟩

/-- **One term of the twist**: `Σ_a χ(a) · (m-th term of R at w_a) = τ · e^{lB − log 41} · (m-th term of P)`. -/
theorem twist_termZ41d (m : Nat) (u : R) :
    Eqv (esum (fun a => ofZ (chi41v a) * rtZ41 (CF.aN CF.W32) m (waZ41d u a)) 41)
      (tauGc 40 chi41v * (ofR (R.exp (lB + -R.lnat 40)) * (wPZ41 (R.lnat 40) m * qB c41 (u + -R.lnat 40) m))) := by
  have e1 : Eqv (esum (fun a => ofZ (chi41v a) * rtZ41 (CF.aN CF.W32) m (waZ41d u a)) 41)
      (esum (fun a => (ofZ (CF.aN CF.W32 (m + 1)) * ofR (R.ofQ (invSucc m)) *
        exp (-ofR (R.exp (Lb m) * R.exp (u + -R.lnat 40)))) * (ofZ (chi41v a) * eQ 40 ((m + 1) * a))) 41) :=
    esum_respects' fun a _ => eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (expw_Z41d m a u)))
      (term_algZ41d _ _ _ _ _)
  refine eqv_trans e1 (eqv_trans (eqv_symm (mul_esum' _ _ 41)) ?_)
  refine eqv_trans (mul_respects (eqv_refl _) (gauss41Z41d (m + 1))) ?_
  have hc : Eqv (ofR (R.exp (lB + -R.lnat 40)) * wPZ41 (R.lnat 40) m) (ofR (R.ofQ (invSucc m))) :=
    eqv_trans (eqv_symm (ofR_mul' _ _)) (ofR_respects' (coefZ41d m))
  refine eqv_trans (fin_algZ41d _ _ _ _ _ _ _ hc) (mul_respects (eqv_refl _) (mul_respects (eqv_refl _)
    (mul_respects (eqv_refl _) ?_)))
  show Eqv _ (ofZ (chi41v ((m + 1) % 41) * CF.aN CF.W32 (m + 1)) * _)
  exact mul_respects (eqv_symm (ofZ_mul _ _)) (eqv_refl _)

/-- **The twist identity**: for `t = 4eᵘ/√53792 ≥ 1/(k+1)`,
  `Σ_{a<41} χ₄₁(a) R(t − 4ai/41) = τ(χ₄₁) · e^{lB − log 41} · P(u)`, `P = PZ41 c41 (log 41)`. -/
theorem twistZ41 (u : R) (k : Nat) (ht : R.Le (R.ofQ (invSucc k)) (tZ41d u)) :
    Eqv (esum (fun a => ofZ (chi41v a) * RZ41 (CF.aN CF.W32) aN_W32_bd k (waZ41d u a)) 41)
      (tauGc 40 chi41v * (ofR (R.exp (lB + -R.lnat 40)) * PZ41 c41 c41_bd (R.lnat 40) u)) := by
  have hf : ∀ a, DBound (fun m => ofZ (chi41v a) * rtZ41 (CF.aN CF.W32) m (clZ41 k (waZ41d u a)))
      (KZ41 256 k) 0 := fun a =>
    dbound_ofZ_mul (z := fun _ => chi41v a) (fun _ => chi41_bdZ41d a) (rtZ41_dbound aN_W32_bd k _)
  have e1 : Eqv (esum (fun a => ofZ (chi41v a) * RZ41 (CF.aN CF.W32) aN_W32_bd k (waZ41d u a)) 41)
      (esum (fun a => dLim _ (hf a)) 41) :=
    esum_respects' fun a _ => eqv_symm (dLim_cmul _ (rtZ41_dbound aN_W32_bd k _) (hf a))
  have hP := PZ41_dbound c41_bd (R.lnat 40) u
  have hCP := DBound_cmul (ofR (R.exp (lB + -R.lnat 40))) hP
  have hTCP := DBound_cmul (tauGc 40 chi41v) hCP
  have e3 : Eqv (tauGc 40 chi41v * (ofR (R.exp (lB + -R.lnat 40)) * PZ41 c41 c41_bd (R.lnat 40) u))
      (dLim _ hTCP) :=
    eqv_symm (eqv_trans (dLim_cmul _ hCP hTCP) (mul_respects (eqv_refl _) (dLim_cmul _ hP hCP)))
  refine eqv_trans e1 (eqv_trans (esum_dLim hf 41) (eqv_trans (dLim_congr _ hTCP fun m => ?_) (eqv_symm e3)))
  have hw : ∀ a, Eqv (clZ41 k (waZ41d u a)) (waZ41d u a) := fun a => clZ41_fix ht
  exact eqv_trans (esum_respects' fun a _ => mul_respects (eqv_refl _) (rtZ41_respects _ m (hw a)))
    (twist_termZ41d m u)

end TDLean.Millennium.BSD.MCx
