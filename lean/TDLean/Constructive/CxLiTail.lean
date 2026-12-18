/-
  TDLean.Constructive.CxLiTail -- **W1037: the moments from a certified run, tails included** (move 14, L2).

  `m_k(v) = ∫₀^∞ uᵏ G_v(u) du` (`Cx.liMom`) splits as

      ∫₀³ uᵏ g_v(u) du  +  ∫₀³ uᵏ (G_v − g_v)(u) du  +  Σ_{n ≥ 3} ∫_n^{n+1} uᵏ G_v(u) du,

  `g_v` the first two theta terms. The first is a certified run (`Cx.li_run_ball`); the second is bounded with
  `Cx.gv_splitQ` on `[0, 1/4]`, `[1/4, 1/2]`, `[1/2, 1]`, `[1, 3]` (`Cx.li_mom_gt`, theta terms `m ≥ 3` below
  `4e^{−(28+27q)}` on `u ≥ q`); the third uses `uᵏ ≤ k! 4⁻ᵏ e^{4u}` and the theta exponent for `Re w ≤ 9/2` on
  `u ≥ 3 + i` (`Cx.li_tail_exp`: `≤ −45 − 2 log(i+1) − 2 log(m+1)`, from `π ≥ 3.12`, `e³ ≥ 20`), so that it is at
  most `16·k!·4⁻ᵏ·e^{−45}` (`Cx.li_mom_far`). **`Cx.li_mom_ball`**: for a checked run covering `[0, 3]`,

      m_k(v₀) ∈ ball(liAcc·2⁻¹²⁰, radius + liTailQ k),   v₀ ∈ [0, 1/2].

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLiRun

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The theta exponent for `Re w ≤ 9/2` -/

theorem li_e3_ge20 : R.Le (R.ofQ (mq 20)) (R.exp (R.ofQ (mq 3))) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (expEnc_spec (x := mq 3) (K := 40) (by decide +kernel)).1

theorem li_re_th {v : Cx} (hv : R.Le v.re (R.ofQ ⟨9, 2, by decide⟩)) {x : R} (hx0 : R.Le (R.ofQ 0) x) (m : Nat) :
    R.Le (v * ofR x + -ofR (R.exp (R.Lm m) * R.exp x)).re
      (R.ofQ ⟨9, 2, by decide⟩ * x + -(R.pi * (R.ofQ (mq (m + 1)) * R.ofQ (mq (m + 1))) * R.exp x)) := by
  show R.Le (v.re * x + -(v.im * R.ofQ 0) + -(R.exp (R.Lm m) * R.exp x)) _
  refine R.le_trans (R.add_le_add (R.add_le_add (R.mul_le_mul_nonneg hv hx0) (R.le_refl _))
    (R.le_of_eqv (R.neg_respects (R.mul_respects (R.exp_Lm m) (R.eqv_refl _))))) (R.le_of_eqv ?_)
  exact RE.eqv [x, v.im, R.pi * (R.ofQ (mq (m + 1)) * R.ofQ (mq (m + 1))) * R.exp x]
    (e1 := .add (.add (.mul (.const ⟨9, 2, by decide⟩) (.var 0)) (.neg (.mul (.var 1) (.const 0)))) (.neg (.var 2)))
    (e2 := .add (.mul (.const ⟨9, 2, by decide⟩) (.var 0)) (.neg (.var 2))) fun v => by qrh2

/-- **The exponent on `u ≥ 3 + i`** for `Re w ≤ 9/2`: `≤ −45 − 2 log(i+1) − 2 log(m+1)`. -/
theorem li_tail_exp {x : R} {i : Nat} (hx : R.Le (R.ofQ (mq (3 + i))) x) (m : Nat) :
    R.Le (R.ofQ ⟨9, 2, by decide⟩ * x + -(R.pi * (R.ofQ (mq (m + 1)) * R.ofQ (mq (m + 1))) * R.exp x))
      (-R.ofQ (mq 45) + (-(R.ofQ 2 * R.lnat i) + -(R.ofQ 2 * R.lnat m))) := by
  have hpi : R.Le (R.ofQ ⟨78, 25, by decide⟩) R.pi := pi_ge_312
  have hpi0 : R.Le (R.ofQ 0) R.pi := R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) hpi
  have hm : R.Le (R.ofQ (1 + mq 2 * mq m)) (R.ofQ (mq (m + 1)) * R.ofQ (mq (m + 1))) :=
    R.le_trans (R.ofQ_le (q12m_le m)) (R.le_of_eqv (RE.eqv [] (e1 := .const (mq (m + 1) * mq (m + 1)))
      (e2 := .mul (.const (mq (m + 1))) (.const (mq (m + 1)))) fun _ => Q.eqv_refl _))
  have hq0 : R.Le (R.ofQ 0) (R.ofQ (1 + mq 2 * mq m)) := R.ofQ_le (q12m_nonneg m)
  have hM0 := R.le_trans hq0 hm
  have hx3 : R.Le (R.ofQ 0) (x + -R.ofQ (mq 3)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const (mq 3)) (.neg (.const (mq 3))))
      fun v => by qr2)) (R.add_le_add (R.le_trans (R.ofQ_le (ofInt_le (Int.ofNat_le.2 (Nat.le_add_right 3 i)))) hx)
        (R.le_refl _))
  have h1x : R.Le (R.ofQ 0) (R.ofQ 1 + (x + -R.ofQ (mq 3))) := R.le_trans (R.le_of_eqv (RE.eqv []
    (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun v => by qr2)) (R.add_le_add (R.ofQ_le (by unfold Q.Le; decide)) hx3)
  have hex : R.Le (R.ofQ (mq 20) * (R.ofQ 1 + (x + -R.ofQ (mq 3)))) (R.exp x) := by
    have e : R.Eqv (R.exp x) (R.exp (R.ofQ (mq 3)) * R.exp (x + -R.ofQ (mq 3))) :=
      R.eqv_trans (R.exp_respects (RE.eqv [x] (e1 := .var 0) (e2 := .add (.const (mq 3)) (.add (.var 0)
        (.neg (.const (mq 3))))) fun v => by qr2)) (R.exp_add _ _)
    exact R.le_trans (R.mul_le_mul_nonneg li_e3_ge20 h1x) (R.le_trans (R.mul_le_mul_left' (R.exp_nonneg _)
      (R.one_add_le_exp hx3)) (R.le_of_eqv (R.eqv_symm e)))
  have hy0 : R.Le (R.ofQ 0) (R.ofQ (mq 20) * (R.ofQ 1 + (x + -R.ofQ (mq 3)))) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg 20)) h1x
  have hP : R.Le ((R.ofQ ⟨78, 25, by decide⟩ * R.ofQ (1 + mq 2 * mq m)) * (R.ofQ (mq 20) * (R.ofQ 1 + (x + -R.ofQ (mq 3)))))
      (R.pi * (R.ofQ (mq (m + 1)) * R.ofQ (mq (m + 1))) * R.exp x) :=
    R.le_trans (R.mul_le_mul_nonneg (R.mul_le_mul_nonneg hpi hq0) hy0) (R.le_trans (R.mul_le_mul_nonneg
      (R.mul_le_mul_left' hpi0 hm) hy0) (R.mul_le_mul_left' (R.mul_nonneg hpi0 hM0) hex))
  refine R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg hP)) ?_
  have hli := R.lnat_le_nat i
  have hlm := R.lnat_le_nat m
  have hmx : R.Le (R.ofQ 0) (R.ofQ (mq m) * (x + -R.ofQ (mq 3))) := R.mul_nonneg (R.ofQ_le (ofInt_nonneg m)) hx3
  have hxi : R.Le (R.ofQ (mq i)) (x + -R.ofQ (mq 3)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq i)) (e2 := .add (.const (mq (3 + i))) (.neg (.const (mq 3))))
      fun v => by qr2)) (R.add_le_add hx (R.le_refl _))
  refine R.le_trans (R.le_of_eqv (RE.eqv [x]
    (e1 := .add (.mul (.const ⟨9, 2, by decide⟩) (.var 0)) (.neg (.mul (.mul (.const ⟨78, 25, by decide⟩) (.const (1 + mq 2 * mq m)))
      (.mul (.const (mq 20)) (.add (.const 1) (.add (.var 0) (.neg (.const (mq 3)))))))))
    (e2 := .add (.add (.neg (.const (mq 45))) (.add (.neg (.mul (.const 2) (.add (.var 0) (.neg (.const (mq 3))))))
        (.neg (.mul (.const 2) (.const (mq m))))))
      (.add (.add (.neg (.const ⟨39, 10, by decide⟩))
        (.neg (.mul (.const ⟨559, 10, by decide⟩) (.add (.var 0) (.neg (.const (mq 3)))))))
        (.add (.neg (.mul (.const ⟨614, 5, by decide⟩) (.const (mq m))))
          (.neg (.mul (.const ⟨624, 5, by decide⟩) (.mul (.const (mq m)) (.add (.var 0) (.neg (.const (mq 3)))))))))) fun v => by
      simp only [RE.ev]; generalize v 0 = y; unfold Q.Eqv mq ofInt
      simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; push_cast; iring)) ?_
  have z0 : ∀ {a : R}, R.Le (R.ofQ 0) a → R.Le (-a) (R.ofQ 0) := fun h =>
    R.le_trans (R.neg_le_neg h) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by qr2))
  have A : R.Le (-(R.ofQ 2 * (x + -R.ofQ (mq 3)))) (-(R.ofQ 2 * R.lnat i)) :=
    R.neg_le_neg (R.mul_le_mul_left' (R.ofQ_le (by unfold Q.Le; decide)) (R.le_trans hli hxi))
  have B : R.Le (-(R.ofQ 2 * R.ofQ (mq m))) (-(R.ofQ 2 * R.lnat m)) :=
    R.neg_le_neg (R.mul_le_mul_left' (R.ofQ_le (by unfold Q.Le; decide)) hlm)
  have C1 := z0 (R.ofQ_le (show Q.Le 0 ⟨39, 10, by decide⟩ by unfold Q.Le; decide))
  have C2 := z0 (R.mul_nonneg (R.ofQ_le (show Q.Le 0 ⟨559, 10, by decide⟩ by unfold Q.Le; decide)) hx3)
  have C3 := z0 (R.mul_nonneg (R.ofQ_le (show Q.Le 0 ⟨614, 5, by decide⟩ by unfold Q.Le; decide)) (R.ofQ_le (ofInt_nonneg m)))
  have C4 := z0 (R.mul_nonneg (R.ofQ_le (show Q.Le 0 ⟨624, 5, by decide⟩ by unfold Q.Le; decide)) hmx)
  refine R.le_trans (R.add_le_add (R.add_le_add (R.le_refl _) (R.add_le_add A B))
    (R.add_le_add (R.add_le_add C1 C2) (R.add_le_add C3 C4))) (R.le_of_eqv ?_)
  exact RE.eqv [R.ofQ 2 * R.lnat i, R.ofQ 2 * R.lnat m]
    (e1 := .add (.add (.neg (.const (mq 45))) (.add (.neg (.var 0)) (.neg (.var 1))))
      (.add (.add (.const 0) (.const 0)) (.add (.const 0) (.const 0))))
    (e2 := .add (.neg (.const (mq 45))) (.add (.neg (.var 0)) (.neg (.var 1)))) fun v => by qr2

/-- `e^{−45}` bounded by a rational. -/
abbrev liU45 : Q := liNegHi (mq 45)

theorem li_e45 : R.Le (R.exp (-R.ofQ (mq 45))) (R.ofQ liU45) := liNegHi_spec (by decide +kernel)

theorem li_term_far {v : Cx} (hv : R.Le v.re (R.ofQ ⟨9, 2, by decide⟩)) {x : R} {i : Nat}
    (hx : R.Le (R.ofQ (mq (3 + i))) x) (m : Nat) :
    R.Le (norm (thT v m x)) (((R.ofQ (mq 2) * R.ofQ liU45) * r2 i) * r2 m) := by
  have hx0 : R.Le (R.ofQ 0) x := R.le_trans (R.ofQ_le (ofInt_nonneg _)) hx
  have h1 := norm_exp_le2 (v * ofR x + -ofR (R.exp (R.Lm m) * R.exp x))
  have h2 : R.Le (R.exp (v * ofR x + -ofR (R.exp (R.Lm m) * R.exp x)).re)
      (R.exp (-R.ofQ (mq 45)) * (r2 i * r2 m)) := by
    refine R.le_trans (R.exp_mono (R.le_trans (li_re_th hv hx0 m) (li_tail_exp hx m))) (R.le_of_eqv ?_)
    refine R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.exp_add _ _)
      (R.mul_respects (R.exp_respects ?_) (R.exp_respects ?_))))
    · exact RE.eqv [R.lnat i] (e1 := .neg (.mul (.const 2) (.var 0)))
        (e2 := .neg (.mul (.add (.const 1) (.const (invSucc 0))) (.var 0))) fun v => by qrh2
    · exact RE.eqv [R.lnat m] (e1 := .neg (.mul (.const 2) (.var 0)))
        (e2 := .neg (.mul (.add (.const 1) (.const (invSucc 0))) (.var 0))) fun v => by qrh2
  have hr0 : R.Le (R.ofQ 0) (r2 i * r2 m) := R.mul_nonneg (R.exp_nonneg _) (R.exp_nonneg _)
  refine R.le_trans h1 (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2))
    (R.le_trans h2 (R.mul_le_mul_nonneg li_e45 hr0))) (R.le_of_eqv ?_))
  exact RE.eqv [r2 i, r2 m] (e1 := .mul (.const (mq 2)) (.mul (.const liU45) (.mul (.var 0) (.var 1))))
    (e2 := .mul (.mul (.mul (.const (mq 2)) (.const liU45)) (.var 0)) (.var 1)) fun v => by qrh2

/-- **`|G_w(u)| ≤ 4e^{−45}(i+1)^{−2}` on `u ≥ 3 + i`** for `Re w ≤ 9/2`. -/
theorem li_GV_far {w : Cx} (hw : R.Le w.re (R.ofQ ⟨9, 2, by decide⟩)) {S : Nat} (hS : R.Le (norm w) (R.ofQ (mq S)))
    (i : Nat) (u : R) (hu : R.Le (R.ofQ (mq (3 + i))) u) :
    R.Le (norm (Gv w hS u)) (R.ofQ (mq 4 * liU45) * r2 i) := by
  have hx : R.Le (R.ofQ (mq (3 + i))) (R.rpos u) := R.le_trans hu (R.le_rpos u)
  have hc : R.Le (R.ofQ 0) ((R.ofQ (mq 2) * R.ofQ liU45) * r2 i) :=
    R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 2)) (R.le_trans (R.exp_nonneg _) li_e45)) (R.exp_nonneg _)
  have h := dLim_norm_real (rpb_dbound (thTc_rpb hS) u) hc (fun m => li_term_far hw hx m)
  refine R.le_trans h (R.le_of_eqv ?_)
  exact RE.eqv [r2 i] (e1 := .mul (.mul (.mul (.const (mq 2)) (.const liU45)) (.var 0)) (.const (mq (0 + 2))))
    (e2 := .mul (.const (mq 4 * liU45)) (.var 0)) fun v => by qrh2

/-! ## The far tail of the moments -/

theorem li_pw_mul4 (u : R) : ∀ k, R.Eqv (R.pw (R.ofQ (mq 4) * u) k) (R.ofQ (liPq (mq 4) k) * R.pw u k)
  | 0 => RE.eqv [] (e1 := .const 1) (e2 := .mul (.const 1) (.const 1)) fun v => by qr2
  | k + 1 => by
    refine R.eqv_trans (R.mul_respects (li_pw_mul4 u k) (R.eqv_refl _)) ?_
    show R.Eqv (R.ofQ (liPq (mq 4) k) * R.pw u k * (R.ofQ (mq 4) * u)) (R.ofQ (liPq (mq 4) k * mq 4) * (R.pw u k * u))
    exact RE.eqv [R.pw u k, u] (e1 := .mul (.mul (.const (liPq (mq 4) k)) (.var 0)) (.mul (.const (mq 4)) (.var 1)))
      (e2 := .mul (.const (liPq (mq 4) k * mq 4)) (.mul (.var 0) (.var 1))) fun v => by qrc

theorem li_pq_inv4 : ∀ k, Q.Eqv (liPq (invSucc 3) k * liPq (mq 4) k) 1
  | 0 => by decide
  | k + 1 => by
    have ih := li_pq_inv4 k
    show Q.Eqv (liPq (invSucc 3) k * invSucc 3 * (liPq (mq 4) k * mq 4)) 1
    refine Q.eqv_trans ?_ (Q.eqv_trans (Q.mul_respects ih (Q.eqv_refl (invSucc 3 * mq 4))) ?_)
    · unfold Q.Eqv; simp only [mul_num, mul_den, Int.natCast_mul]; iring
    · unfold Q.Eqv invSucc mq ofInt; decide

/-- `uᵏ ≤ k! 4⁻ᵏ e^{4u}` for `u ≥ 0`. -/
theorem li_pw_fact4 {u : R} (hu : R.Le (R.ofQ 0) u) (k : Nat) :
    R.Le (R.pw u k) (R.ofQ (mq (fact k) * liPq (invSucc 3) k) * R.exp (R.ofQ (mq 4) * u)) := by
  have h4 : R.Le (R.ofQ 0) (R.ofQ (mq 4) * u) := R.mul_nonneg (R.ofQ_le (ofInt_nonneg 4)) hu
  have hf := pw_le_fact_exp h4 k
  have e : R.Eqv (R.pw u k) (R.ofQ (liPq (invSucc 3) k) * R.pw (R.ofQ (mq 4) * u) k) :=
    R.eqv_symm (R.eqv_trans (R.mul_respects (R.eqv_refl _) (li_pw_mul4 u k)) (R.eqv_trans (RE.eqv [R.pw u k]
      (e1 := .mul (.const (liPq (invSucc 3) k)) (.mul (.const (liPq (mq 4) k)) (.var 0)))
      (e2 := .mul (.const (liPq (invSucc 3) k * liPq (mq 4) k)) (.var 0)) fun v => by qrc)
      (R.eqv_trans (R.mul_respects (R.ofQ_eqv (li_pq_inv4 k)) (R.eqv_refl _)) (RE.eqv [R.pw u k]
        (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qrc))))
  have hq0 : Q.Le 0 (liPq (invSucc 3) k) := R.ofQ_le_reflect (R.le_trans (R.pw_nonneg (R.ofQ_le (invSucc_nonneg 3)) k)
    (R.le_of_eqv (li_pw_ofQ _ k)))
  refine R.le_of_eqv_of_le e (R.le_trans (R.mul_le_mul_left' (R.ofQ_le hq0) hf) (R.le_of_eqv ?_))
  exact RE.eqv [R.exp (R.ofQ (mq 4) * u)] (e1 := .mul (.const (liPq (invSucc 3) k)) (.mul (.const (mq (fact k))) (.var 0)))
    (e2 := .mul (.const (mq (fact k) * liPq (invSucc 3) k)) (.var 0)) fun v => by qrc

/-- The far bound `16·k!·4⁻ᵏ·e^{−45}`. -/
abbrev liFarQ (k : Nat) : Q := mq 16 * (mq (fact k) * liPq (invSucc 3) k) * liU45

theorem li_piece_far {v0 : Q} (hv0 : Q.Le 0 v0) (hv1 : Q.Le v0 (invSucc 1)) (k i : Nat) :
    R.Le (norm (hpiece (liMomF (ofR (R.ofQ v0)) k) (momF_locuc _ k) (3 + i)))
      (R.ofQ (mq 8 * (mq (fact k) * liPq (invSucc 3) k) * liU45) * r2 i) := by
  have hq0 : Q.Le 0 (mq (fact k) * liPq (invSucc 3) k) := Q.mul_nonneg (ofInt_nonneg _)
    (R.ofQ_le_reflect (R.le_trans (R.pw_nonneg (R.ofQ_le (invSucc_nonneg 3)) k) (R.le_of_eqv (li_pw_ofQ _ k))))
  have hU0 : Q.Le 0 liU45 := R.ofQ_le_reflect (R.le_trans (R.exp_nonneg _) li_e45)
  have hC : R.Le (R.ofQ 0) (R.ofQ ((mq (fact k) * liPq (invSucc 3) k) * (mq 4 * liU45)) * r2 i) :=
    R.mul_nonneg (R.ofQ_le (Q.mul_nonneg hq0 (Q.mul_nonneg (ofInt_nonneg 4) hU0))) (R.exp_nonneg _)
  refine R.le_trans (intI_bound_R _ q_abs0 q_abs1 hC fun τ _ => ?_) (R.le_of_eqv ?_)
  · have hu := argR_ge (3 + i) τ
    generalize R.ofQ (mq (3 + i)) + R.clampQ 0 1 τ = u at hu ⊢
    have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le (ofInt_nonneg _)) hu
    have hw : R.Le (ofR (R.ofQ v0) + ofR (R.ofQ (mq 4))).re (R.ofQ ⟨9, 2, by decide⟩) :=
      R.le_trans (R.add_le_add (R.ofQ_le hv1) (R.le_refl _)) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const (invSucc 1)) (.const (mq 4))) (e2 := .const ⟨9, 2, by decide⟩) fun v => by
          simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; decide))
    have gw := Gv_weight (norm_le_cxM (ofR (R.ofQ v0))) 4 hu0
    have far := li_GV_far hw (bd_add (norm_le_cxM (ofR (R.ofQ v0))) (norm_ofQ_le 4)) i u hu
    have hp : R.Le (norm (ofR (R.pw u k))) (R.ofQ (mq (fact k) * liPq (invSucc 3) k) * R.exp (R.ofQ (mq 4) * u)) :=
      R.le_of_eqv_of_le (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.pw_nonneg hu0 k))) (li_pw_fact4 hu0 k)
    refine R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_nonneg hp (norm_nonneg _)) ?_)
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.exp (R.ofQ (mq 4) * u), norm (GV (ofR (R.ofQ v0)) u)]
      (e1 := .mul (.mul (.const (mq (fact k) * liPq (invSucc 3) k)) (.var 0)) (.var 1))
      (e2 := .mul (.const (mq (fact k) * liPq (invSucc 3) k)) (.mul (.var 0) (.var 1))) fun v => by qrc)) ?_
    refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le hq0) (R.le_of_eqv_of_le gw far)) (R.le_of_eqv ?_)
    exact RE.eqv [r2 i] (e1 := .mul (.const (mq (fact k) * liPq (invSucc 3) k)) (.mul (.const (mq 4 * liU45)) (.var 0)))
      (e2 := .mul (.const ((mq (fact k) * liPq (invSucc 3) k) * (mq 4 * liU45))) (.var 0)) fun v => by qrc
  · exact RE.eqv [r2 i] (e1 := .add (.mul (.mul (.const ((mq (fact k) * liPq (invSucc 3) k) * (mq 4 * liU45))) (.var 0))
        (.const (Q.abs (1 - 0)))) (.mul (.mul (.const ((mq (fact k) * liPq (invSucc 3) k) * (mq 4 * liU45))) (.var 0))
        (.const (Q.abs (1 - 0)))))
      (e2 := .mul (.const (mq 8 * (mq (fact k) * liPq (invSucc 3) k) * liU45)) (.var 0)) fun v => by
        simp only [RE.ev]; generalize v 0 = x; generalize mq (fact k) * liPq (invSucc 3) k = F; generalize liU45 = U
        unfold Q.Eqv Q.abs mq ofInt; simp only [add_num, add_den, mul_num, mul_den, show (1 - 0 : Q) = ⟨1, 1, by decide⟩ from rfl,
          Int.natCast_mul, show Int.natAbs 1 = 1 from rfl]; iring

/-- **The far tail**: `‖Σ_{n ≥ 3} ∫_n^{n+1} uᵏ G_v‖ ≤ 16·k!·4⁻ᵏ·e^{−45}`. -/
theorem li_mom_far {v0 : Q} (hv0 : Q.Le 0 v0) (hv1 : Q.Le v0 (invSucc 1)) (k : Nat) :
    R.Le (norm (dLim (fun i => hpiece (liMomF (ofR (R.ofQ v0)) k) (momF_locuc _ k) (3 + i))
      (DBound_shift (hpiece_bound (momF_locuc _ k) (momF_rdecay _ k)) 3))) (R.ofQ (liFarQ k)) := by
  have hq0 : Q.Le 0 (mq (fact k) * liPq (invSucc 3) k) := Q.mul_nonneg (ofInt_nonneg _)
    (R.ofQ_le_reflect (R.le_trans (R.pw_nonneg (R.ofQ_le (invSucc_nonneg 3)) k) (R.le_of_eqv (li_pw_ofQ _ k))))
  have hU0 : Q.Le 0 liU45 := R.ofQ_le_reflect (R.le_trans (R.exp_nonneg _) li_e45)
  have hc : R.Le (R.ofQ 0) (R.ofQ (mq 8 * (mq (fact k) * liPq (invSucc 3) k) * liU45)) :=
    R.ofQ_le (Q.mul_nonneg (Q.mul_nonneg (ofInt_nonneg 8) hq0) hU0)
  refine R.le_trans (dLim_norm_real _ hc (fun i => li_piece_far hv0 hv1 k i)) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .mul (.const (mq 8 * (mq (fact k) * liPq (invSucc 3) k) * liU45)) (.const (mq (0 + 2))))
    (e2 := .const (mq 16 * (mq (fact k) * liPq (invSucc 3) k) * liU45)) fun v => by
      simp only [RE.ev]; generalize mq (fact k) * liPq (invSucc 3) k = F; generalize liU45 = U
      unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; iring

/-! ## The theta terms `m ≥ 3` on `[0, 3]` -/

abbrev liU55 : Q := liNegHi (mq 55)

theorem li_e55 : R.Le (R.exp (-R.ofQ (mq 28 + mq 27 * 1))) (R.ofQ liU55) :=
  R.le_of_eqv_of_le (R.exp_respects (R.neg_respects (R.ofQ_eqv (by decide +kernel)))) (liNegHi_spec (by decide +kernel))

theorem li_e41 : R.Le (R.exp (-R.ofQ (mq 28 + mq 27 * invSucc 1))) (R.ofQ U40) :=
  R.le_trans (R.exp_mono (R.neg_le_neg (R.ofQ_le (by decide +kernel)))) exp_m40_le

/-- The bound for `∫₀³ uᵏ (G_v − g_v)`. -/
abbrev liGtQ (k : Nat) : Q :=
  liPq (invSucc 3) k * (mq 4 * U28) * invSucc 3 * mq 2 + liPq (invSucc 1) k * (mq 4 * U34) * invSucc 3 * mq 2 +
    liPq 1 k * (mq 4 * U40) * invSucc 1 * mq 2 + liPq (mq 3) k * (mq 4 * liU55) * mq 2 * mq 2

theorem li_gtw {X a b w : Q} (h : Q.Eqv (Q.abs (b - a)) w) :
    Q.Eqv (X * Q.abs (b - a) + X * Q.abs (b - a)) (X * w * mq 2) := by
  refine Q.eqv_trans (Q.add_respects (Q.mul_respects (Q.eqv_refl X) h) (Q.mul_respects (Q.eqv_refl X) h)) ?_
  unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul, show (mq 2).num = 2 from rfl,
    show (mq 2).den = 1 from rfl]; iring

theorem li_gtpiece {v : Cx} (hv : R.Le v.re (R.ofQ (invSucc 1))) (k : Nat) {a b q U : Q} (hq0 : Q.Le 0 q)
    (hqa : Q.Le q a) (hab : Q.Le a b) (hU0 : Q.Le 0 U) (hU : R.Le (R.exp (-R.ofQ (mq 28 + mq 27 * q))) (R.ofQ U))
    {ω : Nat → Nat} (hd : UCI (fun x => ofR (R.pw x k) * (GV v x + -gT v x)) 3 ω)
    (hde : ∀ x y, R.Eqv x y → Eqv (ofR (R.pw x k) * (GV v x + -gT v x)) (ofR (R.pw y k) * (GV v y + -gT v y)))
    (ha : Q.Le (Q.abs a) (mq 3)) (hb : Q.Le (Q.abs b) (mq 3)) :
    R.Le (norm (intI _ hd ha hb)) (R.ofQ (liPq b k * (mq 4 * U) * Q.abs (b - a) + liPq b k * (mq 4 * U) * Q.abs (b - a))) := by
  have hb0 : Q.Le 0 b := Q.le_trans hq0 (Q.le_trans hqa hab)
  have hC0 : Q.Le 0 (liPq b k * (mq 4 * U)) := Q.mul_nonneg (R.ofQ_le_reflect (R.le_trans (R.pw_nonneg (R.ofQ_le hb0) k)
    (R.le_of_eqv (li_pw_ofQ b k)))) (Q.mul_nonneg (ofInt_nonneg 4) hU0)
  refine R.le_trans (intI_pieceT hd hde hab ha hb (R.ofQ_le hC0) fun t h1 h2 => ?_) (R.le_of_eqv ?_)
  · have ht0 : R.Le (R.ofQ 0) t := R.le_trans (R.ofQ_le (Q.le_trans hq0 hqa)) h1
    have hp : R.Le (norm (ofR (R.pw t k))) (R.ofQ (liPq b k)) :=
      R.le_of_eqv_of_le (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.pw_nonneg ht0 k))) (li_pw_le ht0 h2 k)
    have hg := gv_splitQ hv hq0 hU0 hU (R.le_trans (R.ofQ_le hqa) h1)
    exact R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 hp hg (R.ofQ_le (R.ofQ_le_reflect (R.le_trans
      (norm_nonneg _) hp))) (norm_nonneg _)) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (liPq b k)) (.const (mq 4 * U)))
        (e2 := .const (liPq b k * (mq 4 * U))) fun _ => Q.eqv_refl _)))
  · exact RE.eqv [] (e1 := .add (.mul (.const (liPq b k * (mq 4 * U))) (.const (Q.abs (b - a))))
      (.mul (.const (liPq b k * (mq 4 * U))) (.const (Q.abs (b - a)))))
      (e2 := .const (liPq b k * (mq 4 * U) * Q.abs (b - a) + liPq b k * (mq 4 * U) * Q.abs (b - a))) fun _ => Q.eqv_refl _

/-- **`‖∫₀³ uᵏ (G_v − g_v)‖ ≤ liGtQ k`.** -/
theorem li_mom_gt {v : Cx} (hv : R.Le v.re (R.ofQ (invSucc 1))) (k : Nat) {ω : Nat → Nat}
    (hd : UCI (fun x => ofR (R.pw x k) * (GV v x + -gT v x)) 3 ω) :
    R.Le (norm (intI _ hd (zero_abs_le 3) (mq_abs_le 3))) (R.ofQ (liGtQ k)) := by
  have hde : ∀ x y, R.Eqv x y → Eqv (ofR (R.pw x k) * (GV v x + -gT v x)) (ofR (R.pw y k) * (GV v y + -gT v y)) :=
    fun x y h => mul_respects (ofR_respects' (R.pw_respects h k)) (add_respects (GV_resp_u v h) (neg_respects (gT_respT v h)))
  have q4 : Q.Le (Q.abs (invSucc 3)) (mq 3) := by decide
  have q2 : Q.Le (Q.abs (invSucc 1)) (mq 3) := by decide
  have q1 : Q.Le (Q.abs 1) (mq 3) := by decide
  have s1 := intI_split hd hde (zero_abs_le 3) q4 (mq_abs_le 3) (by decide) (by decide)
  have s2 := intI_split hd hde q4 q2 (mq_abs_le 3) (by decide) (by decide)
  have s3 := intI_split hd hde q2 q1 (mq_abs_le 3) (by decide) (by decide)
  have b1 := li_gtpiece hv k (q := 0) (by decide) (Q.le_refl _) (by decide) (by unfold Q.Le; decide) e28_q0 hd hde (zero_abs_le 3) q4
  have b2 := li_gtpiece hv k (q := invSucc 3) (by decide) (Q.le_refl _) (by decide) (by unfold Q.Le; decide) e34_q4 hd hde q4 q2
  have b3 := li_gtpiece hv k (q := invSucc 1) (by decide) (Q.le_refl _) (by decide) (by unfold Q.Le; decide) li_e41 hd hde q2 q1
  have b4 := li_gtpiece hv k (q := 1) (by decide) (Q.le_refl _) (by decide)
    (R.ofQ_le_reflect (R.le_trans (R.exp_nonneg _) li_e55)) li_e55 hd hde q1 (mq_abs_le 3)
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans s1 (add_respects (eqv_refl _) (eqv_trans s2
    (add_respects (eqv_refl _) s3))))) (R.le_trans (normAddB b1 (normAddB b2 (normAddB b3 b4))) (R.ofQ_le (Q.le_of_eqv ?_)))
  refine Q.eqv_trans (Q.add_respects (li_gtw (w := invSucc 3) (by decide)) (Q.add_respects (li_gtw (w := invSucc 3) (by decide))
    (Q.add_respects (li_gtw (w := invSucc 1) (by decide)) (li_gtw (w := mq 2) (by decide))))) ?_
  unfold Q.Eqv; simp only [add_num, add_den, Int.natCast_mul]; iring

/-! ## The assembly -/

theorem li_split_alg (P G T : Cx) : Eqv (P * G) (P * T + P * (G + -T)) :=
  CE.eqv [P, G, T] (e1 := .mul (.var 0) (.var 1)) (e2 := .add (.mul (.var 0) (.var 2)) (.mul (.var 0) (.add (.var 1) (.neg (.var 2)))))
    (fun v => by cering) (fun v => by cering)

theorem li_three_alg (A B C : Cx) : Eqv ((A + B) + C + -A) (B + C) :=
  CE.eqv [A, B, C] (e1 := .add (.add (.add (.var 0) (.var 1)) (.var 2)) (.neg (.var 0))) (e2 := .add (.var 1) (.var 2))
    (fun v => by cering) (fun v => by cering)

/-- **The certified moment `m_k(v₀)`** from a checked run `p :: ps` covering `[0, 3]`. -/
theorem li_mom_ball {v0 : Q} (hv0 : Q.Le 0 v0) (hv1 : Q.Le v0 (invSucc 1)) (p : LP) (ps : List LP)
    (h : liRun v0 (p :: ps) 0 = true) (he : liEnd (p :: ps) 0 = 3 * 4096) (k : Nat) :
    InB (liMom (ofR (R.ofQ v0)) k) (liSc (liAcc (p :: ps) k).1) 0
      (liSc (liAcc (p :: ps) k).2 + (liGtQ k + liFarQ k)) := by
  have hv : R.Le (ofR (R.ofQ v0)).re (R.ofQ (invSucc 1)) := R.ofQ_le hv1
  have hU := momF_locuc (ofR (R.ofQ v0)) k
  have hb := hpiece_bound hU (momF_rdecay (ofR (R.ofQ v0)) k)
  have e1 := dLim_shiftM hb 3
  have e2 : Eqv (esum (hpiece (liMomF (ofR (R.ofQ v0)) k) hU) 3)
      (intI (liMomF (ofR (R.ofQ v0)) k) (hU 3) (zero_abs_le 3) (mq_abs_le 3)) :=
    eqv_trans (eqv_symm (dsum_esum _ 2)) (hpiece_dsum hU 2)
  -- the integrand on [0, 3]
  have hT := li_uci_kgT hv k
  have hD := li_uci_mul (li_pw_locuc k 3) (uci_add (hUV (ofR (R.ofQ v0)) 3) (uci_neg (gT_uci (ofR (R.ofQ v0)))))
    (fun u hu => li_pw_bd k u hu) (B2 := gvK (cxM (ofR (R.ofQ v0))) 0 + 20)
    (fun u hu => R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (li_GV_bd _ u)
      (R.le_of_eqv_of_le (norm_neg _) (li_gT_bd hv u hu))) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const (mq (gvK (cxM (ofR (R.ofQ v0))) 0))) (.const (mq 20)))
        (e2 := .const (mq (gvK (cxM (ofR (R.ofQ v0))) 0 + 20))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den]; push_cast; iring))))
  have e3 : Eqv (intI (liMomF (ofR (R.ofQ v0)) k) (hU 3) (zero_abs_le 3) (mq_abs_le 3))
      (intI _ hT (zero_abs_le 3) (mq_abs_le 3) + intI _ hD (zero_abs_le 3) (mq_abs_le 3)) :=
    eqv_trans (intI_congr (hU 3) (uci_add hT hD) _ _ _ _ fun x => li_split_alg _ _ _) (intI_add hT hD _ _ _)
  -- the run
  have ha0 : Q.Le (Q.abs ⟨((0 : Nat) : Int), 4096, by decide⟩) (mq 3) := li_abs_lp (by decide)
  have hb3 : Q.Le (Q.abs ⟨((liEnd (p :: ps) 0 : Nat) : Int), 4096, by decide⟩) (mq 3) := li_abs_lp (by rw [he])
  have run := li_run_ball hv0 hv1 p ps 0 h ha0 hb3 k
  have eE := intI_endpoints hT hT (fun x y hxy => mul_respects (ofR_respects' (R.pw_respects hxy k)) (gT_respT _ hxy))
    (a' := 0) (b' := mq 3) (by unfold Q.Eqv; decide) (by rw [he]; unfold Q.Eqv mq ofInt; decide) ha0 hb3
    (zero_abs_le 3) (mq_abs_le 3)
  have run' := li_InB_congr eE run
  -- the two error terms
  have gt := li_mom_gt hv k hD
  have far := li_mom_far hv0 hv1 k
  have tot : R.Le (norm ((intI _ hT (zero_abs_le 3) (mq_abs_le 3) + intI _ hD (zero_abs_le 3) (mq_abs_le 3)) +
      dLim (fun i => hpiece (liMomF (ofR (R.ofQ v0)) k) hU (3 + i)) (DBound_shift hb 3) +
      -intI _ hT (zero_abs_le 3) (mq_abs_le 3))) (R.ofQ (liGtQ k + liFarQ k)) :=
    R.le_of_eqv_of_le (norm_respects (li_three_alg _ _ _)) (normAddB gt far)
  have fin := li_InB_near tot run'
  refine li_InB_congr ?_ fin
  exact eqv_symm (eqv_trans e1 (add_respects (eqv_trans e2 e3) (eqv_refl _)))

end Cx

end TDLean.Constructive
