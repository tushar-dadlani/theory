/-
  TDLean.Constructive.CxLiBox -- **W1054: the pole of the Li weight at `s = 1`, as a rectangle integral**
  (move 14, L4 step 2, the residue box).

  In `w = s/2` the Li weight `W_n(s) = G_n(1 − s) = 1 − (s/(s−1))^n = −Σ_{j=1}^n C(n,j)(s−1)^{−j}` is
  `Cx.lbW n E₀ w = −Σ_{j<n} C(n,j+1)·2^{−(j+1)}·K(w)^{j+1}` with the (clamped) kernel `K = 1/(w − 1/2)` of
  `Cx.roK` (exact on the boundary of a box around `1/2`).

  * `Cx.lb_lin`: linearity of `∮` over finite sums whose terms have known integrals;
  * **`Cx.lb_res`**: on every rectangle `r` around `w = 1/2` inside the disc of `Cx.lxd_hconv`
    (`‖w − 1/2‖ ≤ 1/(Eb+1)`), for `n = m + 1`,

        ∮_{∂r} W_n(w)·(ξ′/ξ)(w) dw = −2πi·λ_n

    (`(ξ′/ξ)(w)` is the tower's `Cx.wF Xi Xid (E′+1)`, i.e. `Xid/Xi` there). From `Cx.ro_resid` (W1051) with the
    Taylor coefficients `f_j = 2^{j+1} e_j` of W1053 and `Cx.lxd_li` (`Σ C(n,j+1) e_j = λ_n`, W1052).

  RH is open; nothing here bears on it. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLiXid

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The weight -/

/-- `C(n,j+1)·2^{−(j+1)}`. -/
abbrev lbC (n j : Nat) : Cx := ofR (R.ofQ (mq (bin n (j + 1)) * liPq (invSucc 1) (j + 1)))

/-- The kernel `1/(w − 1/2)` (clamped near `1/2`). -/
abbrev lbK (E0 : Nat) (z : Cx) : Cx := roK (invSucc 1) 0 E0 z

/-- **The Li weight** `W_n(s) = 1 − (s/(s−1))^n` in `w = s/2`. -/
def lbW (n E0 : Nat) (z : Cx) : Cx := -esum (fun j => lbC n j * pow (lbK E0 z) (j + 1)) n

/-! ## Linearity over finite sums -/

section Lin
variable {r : Rct} {M : Nat} (hM : r.Bd M) {T : Nat → Cx → Cx} (c : Nat → Cx)
  (hT : ∀ j, ∃ ω, UCS r.In (T j) ω)

include hT in
theorem lb_ucs_sum : ∀ N, ∃ ω, UCS r.In (fun z => esum (fun j => c j * T j z) N) ω
  | 0 => ⟨_, ro_ucs_const r.In _⟩
  | N + 1 => match lb_ucs_sum N, hT N with
    | ⟨_, h1⟩, ⟨_, h2⟩ => ⟨_, ucs_add h1 (ucs_cmulC (c N) h2)⟩

include hT in
theorem lb_lin {v : Nat → Cx} (hres : ∀ j {ω : Nat → Nat} (h : UCS r.In (T j) ω), Eqv (rint (T j) r h hM) (v j)) :
    ∀ N {ω : Nat → Nat} (hU : UCS r.In (fun z => esum (fun j => c j * T j z) N) ω),
      Eqv (rint (fun z => esum (fun j => c j * T j z) N) r hU hM) (esum (fun j => c j * v j) N)
  | 0, _, hU => rint_zero hU hM
  | N + 1, _, hU => by
    obtain ⟨_, hS⟩ := lb_ucs_sum c hT N
    obtain ⟨_, hTN⟩ := hT N
    have hcT := ucs_cmulC (c N) hTN
    refine eqv_trans (rint_add hS hcT hU hM) (add_respects (lb_lin hres N hS) ?_)
    exact eqv_trans (rint_cmul (c N) hTN hcT hM) (mul_respects (eqv_refl _) (hres N hTN))

end Lin

/-! ## The residue box -/

theorem lb_alg (n : Nat) (F : Cx) (K : Cx) :
    Eqv (-esum (fun j => lbC n j * pow K (j + 1)) n * F) (-esum (fun j => lbC n j * (F * pow K (j + 1))) n) := by
  refine eqv_trans (CE.eqv [esum (fun j => lbC n j * pow K (j + 1)) n, F] (e1 := .mul (.neg (.var 0)) (.var 1))
    (e2 := .neg (.mul (.var 1) (.var 0))) (fun v => by cering) (fun v => by cering)) (neg_respects ?_)
  refine eqv_trans (eqv_symm (lp_esum_mul F _ n)) (lp_esum_congr n (fun j _ => ?_))
  exact CE.eqv [F, lbC n j, pow K (j + 1)] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
    (e2 := .mul (.var 1) (.mul (.var 0) (.var 2))) (fun v => by cering) (fun v => by cering)

theorem lb_coef (n j : Nat) :
    Eqv (lbC n j * (c2pi * lxdF j)) (c2pi * ofR (R.ofQ (mq (bin n (j + 1))) * lxdE j)) := by
  have e := lxd_pqh (j + 1)
  have E : Eqv (lbC n j * lxdF j) (ofR (R.ofQ (mq (bin n (j + 1))) * lxdE j)) := by
    refine eqv_trans (eqv_symm (ofR_mul' _ _)) (ofR_respects ?_)
    generalize liPq (invSucc 1) (j + 1) = P at *
    generalize mq (2 ^ (j + 1)) = T at *
    generalize mq (bin n (j + 1)) = B
    have E1 : R.Eqv (R.ofQ P * R.ofQ T) (R.ofQ 1) := R.eqv_trans (R.eqv_symm (ofQ_mul2 _ _)) (R.ofQ_eqv e)
    refine R.eqv_trans (RE.eqv [lxdE j] (e1 := .mul (.const (B * P)) (.mul (.const T) (.var 0)))
      (e2 := .mul (.mul (.const B) (.var 0)) (.mul (.const P) (.const T))) fun v => by qrc) ?_
    refine R.eqv_trans (R.mul_respects (R.eqv_refl _) E1) ?_
    exact RE.eqv [lxdE j] (e1 := .mul (.mul (.const B) (.var 0)) (.const 1)) (e2 := .mul (.const B) (.var 0))
      fun v => by qrc
  refine eqv_trans (CE.eqv [lbC n j, c2pi, lxdF j] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
    (e2 := .mul (.var 1) (.mul (.var 0) (.var 2))) (fun v => by cering) (fun v => by cering)) ?_
  exact mul_respects (eqv_refl _) E

theorem lb_sum (m : Nat) :
    Eqv (esum (fun j => lbC (m + 1) j * (c2pi * lxdF j)) (m + 1)) (c2pi * ofR (liL (m + 1))) := by
  refine eqv_trans (lp_esum_congr (m + 1) (fun j _ => lb_coef (m + 1) j)) (eqv_trans (lp_esum_mul _ _ _) ?_)
  refine mul_respects (eqv_refl _) (eqv_trans (eqv_symm (lp_ofR_liSum _ (m + 1))) (ofR_respects (lxd_li m)))

section Box
variable {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {C E0 : Nat}
  (hpx : Q.Le (Q.abs (invSucc 1)) (mq C)) (hpy : Q.Le (Q.abs 0) (mq C))
  (hx1 : Q.Lt r.x1 (invSucc 1 + -invSucc E0)) (hx2 : Q.Lt (invSucc 1 + invSucc E0) r.x2)
  (hy1 : Q.Lt r.y1 (0 + -invSucc E0)) (hy2 : Q.Lt (0 + invSucc E0) r.y2)

include hM hpx hpy in
theorem lb_T_ucs (E' : Nat) (j : Nat) :
    ∃ ω, UCS r.In (fun z => wF Xi Xid (E' + 1) z * pow (lbK E0 z) (j + 1)) ω := by
  have h := xiHolo hM
  have hK : UCS r.In (lbK E0) (fun k => kL (E0 + 1) (roBB M C) * (k + 1)) := fun k z w hz hw hzw =>
    roK_ucs _ _ E0 (roBB M C) k z w (ro_in_box hM hpx hpy hz) (ro_in_box hM hpx hpy hw) hzw
  have hKb : ∀ z, r.In z → R.Le (norm (lbK E0 z)) (R.ofQ (mq (rxBK E0 (roBB M C)))) := fun z hz =>
    roK_bd (ro_in_box hM hpx hpy hz)
  obtain ⟨_, hP⟩ := ro_pow_ucs hK hKb (j + 1)
  exact ⟨_, ucs_mul (h.ucs (E' + 1)).2 hP (fun z hz => bd_mul (h.bF' z hz) (kern_bd_box (pbox_of_norm (h.bF z hz))))
    (ro_pow_bd hKb (j + 1))⟩

include hM hM1 hpx hpy hx1 hx2 hy1 hy2 in
/-- **The residue box**: `∮_{∂r} W_n·ξ′/ξ = −2πi·λ_n` (`n = m + 1`) on every rectangle around `w = 1/2`
  inside `‖w − 1/2‖ ≤ 1/(Eb+1)`. -/
theorem lb_res {A Eb E' : Nat} (hA : ∀ i, R.Le (R.ofQ (mq (i + 1)) * R.abs (xiA (i + 1))) (R.ofQ (mq A)))
    (hEb : 8 * (2 * A + 1) + ωh 1 ≤ Eb) (hE' : 2 * (2 * 3 + 1) + 1 ≤ E')
    (hin : ∀ z, r.In z → R.Le (norm (z + -hf)) (R.ofQ (invSucc Eb))) (m : Nat) {ω : Nat → Nat}
    (hU : UCS r.In (fun z => lbW (m + 1) E0 z * wF Xi Xid (E' + 1) z) ω) :
    Eqv (rint (fun z => lbW (m + 1) E0 z * wF Xi Xid (E' + 1) z) r hU hM) (-(c2pi * ofR (liL (m + 1)))) := by
  have hT : ∀ j, ∃ ω, UCS r.In (fun z => wF Xi Xid (E' + 1) z * pow (lbK E0 z) (j + 1)) ω :=
    lb_T_ucs hM hpx hpy E'
  have hres : ∀ j {ω : Nat → Nat} (h : UCS r.In (fun z => wF Xi Xid (E' + 1) z * pow (lbK E0 z) (j + 1)) ω),
      Eqv (rint _ r h hM) (c2pi * lxdF j) := fun j {_} h =>
    ro_resid hM hM1 hpx hpy hx1 hx2 hy1 hy2 lxdF j (fun n => match lxd_hconv hA hEb hE' j n with
      | ⟨N, hN, hb⟩ => ⟨N, hN, fun z hz => hb z (hin z hz)⟩) h
  obtain ⟨_, hS⟩ := lb_ucs_sum (lbC (m + 1)) hT (m + 1)
  have hN := ucs_neg hS
  refine eqv_trans (rint_congr hU hN hM hM (fun z _ => lb_alg (m + 1) _ _)) ?_
  refine eqv_trans (rint_neg hS hN hM) (neg_respects ?_)
  exact eqv_trans (lb_lin hM (lbC (m + 1)) hT hres (m + 1) hS) (lb_sum m)

end Box

end Cx

end TDLean.Constructive
