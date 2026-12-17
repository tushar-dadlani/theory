/-
  TDLean.Constructive.CxWeilRHBox -- **W877: the residue formula for `ξ` on a rectangle, zeros as model roots**
  (Move 7, stage 4, route M steps 4–5).

  For a rectangle `r` (`r.Bd M`) with `|ξ| ≥ 1/(k+1)` on `∂r`, a target `1/(E+1)` and an accuracy `1/(A₀+1)`, there is
  a list `L` of rational points (readings of the roots of the global model `Cx.xi_modelW` of `ξ`, kept when inside `r`)
  such that (**`Cx.box_xi`**):
  * every `q ∈ L` lies in `r` and within `1/(E+1)` of a point `z` with `|ξ(z)| ≤ 1/(A₀+1)`;
  * for **every** weight `F` holomorphic on a rectangle containing `r`,
    `‖∮_{∂r} F·ξ′/ξ − 2πi Σ_{q ∈ L} F(q)‖ ≤ 4·B_F·(2/(E+1))·(|Δx| + |Δy|)`.
  The same list serves all weights (`F = tfW` and `F = 1` in the positivity argument). This is `Cx.box_logd_c` for
  `G = ξ` with the model of `Cx.xi_modelW` centred at `0`, root separation `Cx.root_far_c`, the root sum bound
  `Cx.wsum_pt` and the Cauchy estimate `Cx.deriv_err_pt`, with the parameters chosen as in `Cx.box_zeta_E`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWeilRHModel
import TDLean.Constructive.CxEFParam
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Rational conditions, in variables -/

theorem epsW_le {A N : Nat} (hA : 4 * (2 * (0 + 1)) * (2 * N + 1 + 1) ≤ A + 1) :
    Q.Le (mq (2 * (1 * 2)) * mq (2 * (0 + 1)) * invSucc A) (invSucc (2 * N + 1)) := by
  have h' : ((4 * (2 * (0 + 1)) * (2 * N + 1 + 1) : Nat) : Int) ≤ ((A + 1 : Nat) : Int) := Int.ofNat_le.2 hA
  simp only [Q.Le, mq, ofInt, invSucc, mul_num, mul_den]; push_cast at h' ⊢; iring_nf at h' ⊢; omega

theorem qW_le {A N k BD : Nat} (hA : 4 * (2 * (0 + 1)) * (2 * N + 1 + 1) ≤ A + 1)
    (hB : (BD + 1) * (2 * (2 * k + 1 + 1)) * (2 * N + 1 + 1) ≤ A + 1) :
    Q.Le ((mq BD + mq (2 * (1 * 2)) * mq (2 * (0 + 1)) * invSucc A) * mq (2 * (2 * k + 1 + 1)) * invSucc A)
      (invSucc (2 * N + 1)) := by
  have hε := epsW_le hA
  have hε0 : Q.Le 0 (mq (2 * (1 * 2)) * mq (2 * (0 + 1)) * invSucc A) :=
    Q.mul_nonneg (Q.mul_nonneg (ofInt_nonneg _) (ofInt_nonneg _)) (invSucc_nonneg _)
  have hx0 : Q.Le 0 (mq BD + mq (2 * (1 * 2)) * mq (2 * (0 + 1)) * invSucc A) :=
    Q.le_of_eqv_of_le (by unfold Q.Eqv; decide) (Q.add_le_add (ofInt_nonneg BD) hε0)
  have h1 : Q.Le (mq BD + mq (2 * (1 * 2)) * mq (2 * (0 + 1)) * invSucc A) (mq (BD + 1)) :=
    Q.le_trans (Q.add_le_add (Q.le_refl _) (Q.le_trans hε (invSucc_le_one _))) (by
      simp only [Q.Le, mq, ofInt, add_num, add_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
      push_cast; omega)
  have h2 := Q.mul_le_mul hx0 h1 (ofInt_nonneg _) (Q.le_refl (mq (2 * (2 * k + 1 + 1))))
  have h3 := Q.mul_le_mul (Q.mul_nonneg hx0 (ofInt_nonneg _)) h2 (invSucc_nonneg _) (Q.le_refl (invSucc A))
  exact Q.le_trans h3 (Q.le_of_eqv_of_le (Q.mul_respects (Q.eqv_symm (TDLean.Constructive.mq_mul _ _)) (Q.eqv_refl _))
    (qmi_le hB))

/-- The model accuracy index. -/
abbrev AW (kg E B' A0 : Nat) : Nat :=
  (2 * (2 * (kg + 1) * (E + 1)) + 2) * (8 + (B' + 1) * (4 * kg + 4)) + (4 * kg + 3) + A0

theorem AW_ge (kg E B' A0 : Nat) :
    4 * (2 * (0 + 1)) * (2 * (2 * (kg + 1) * (E + 1)) + 1 + 1) ≤ AW kg E B' A0 + 1 ∧
    (B' + 1) * (2 * (2 * kg + 1 + 1)) * (2 * (2 * (kg + 1) * (E + 1)) + 1 + 1) ≤ AW kg E B' A0 + 1 ∧
    4 * kg + 3 ≤ AW kg E B' A0 ∧ A0 ≤ AW kg E B' A0 := by
  have e1 : 4 * (2 * (0 + 1)) * (2 * (2 * (kg + 1) * (E + 1)) + 1 + 1) = (2 * (2 * (kg + 1) * (E + 1)) + 2) * 8 := by iring
  have e2 : (B' + 1) * (2 * (2 * kg + 1 + 1)) * (2 * (2 * (kg + 1) * (E + 1)) + 1 + 1) =
      (2 * (2 * (kg + 1) * (E + 1)) + 2) * ((B' + 1) * (4 * kg + 4)) := by iring
  have m1 : (2 * (2 * (kg + 1) * (E + 1)) + 2) * 8 ≤ (2 * (2 * (kg + 1) * (E + 1)) + 2) * (8 + (B' + 1) * (4 * kg + 4)) :=
    Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  have m2 : (2 * (2 * (kg + 1) * (E + 1)) + 2) * ((B' + 1) * (4 * kg + 4)) ≤
      (2 * (2 * (kg + 1) * (E + 1)) + 2) * (8 + (B' + 1) * (4 * kg + 4)) :=
    Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  unfold AW
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e1]; omega
  · rw [e2]; omega
  · omega
  · omega

/-- The separation index. -/
abbrev m0W (w0 B' kg : Nat) : Nat := w0 + (B' + 1) * (4 * kg + 4)

theorem m0W_q (w0 B' kg : Nat) : Q.Le (mq (B' + 1) * invSucc (m0W w0 B' kg)) (invSucc (4 * kg + 3)) :=
  qmi_le (by rw [show 4 * kg + 3 + 1 = 4 * kg + 4 by omega]; unfold m0W; omega)

/-! ## `ξ` on a ball -/

theorem ball_rin {r : Rct} {M : Nat} (hM : r.Bd M) {x : Cx} (hx : r.In x) : Ball (2 * M) x :=
  norm_le_parts (in_abs hM hx).1 (in_abs hM hx).2

theorem ball_near {S : Nat} {x v : Cx} (hx : Ball S x) {c : Nat} (hv : R.Le (norm (v + -x)) (R.ofQ (mq c))) :
    Ball (S + c) v :=
  ball_of_near hx hv

theorem rho0_q : Q.Le (mq 8 * rho 0) (mq 8) := by unfold Q.Le mq ofInt rho invSucc; decide

theorem ball_sub0 {S : Nat} {w : Cx} (h : Ball S w) : R.Le (norm (w + -ctr 0 0)) (R.ofQ (mq S)) :=
  R.le_trans (R.le_of_eqv (norm_respects (wsub0 w))) h

theorem kap_le (K : Nat) : R.Le (norm (ofR (R.ofQ (invSucc K)))) (R.ofQ (mq 1)) :=
  R.le_trans (norm_ofR_inv K) (R.ofQ_le (Q.le_trans (invSucc_le_one K) (by unfold Q.Le mq ofInt; decide)))

/-- **The model's derivative at a point**, for `ξ` on a ball. -/
theorem xi_deriv_pt {S : Nat} {x : Cx} (hxD : ∀ v, R.Le (norm (v + -x)) (R.ofQ (mq 8 * rho 0)) → Ball S v)
    {K : Nat} (p : List Cx) {A : Nat}
    (hmod : ∀ w, Ball S w → R.Le (norm (Xi w + -Hp (ctr 0 0) (ofR (R.ofQ (invSucc K))) p w)) (R.ofQ (invSucc A))) :
    R.Le (norm (Xid x + -Hp' (ctr 0 0) (ofR (R.ofQ (invSucc K))) p x))
      (R.ofQ (mq (2 * (1 * 2)) * mq (2 * (0 + 1)) * invSucc A)) := by
  have hq := norm_qa (32 * 0 + 31) x
  have hsub : ∀ v, DB (ctr (rqa (32 * 0 + 31) x).1 (rqa (32 * 0 + 31) x).2) 0 v → Ball S v := fun v hv =>
    hxD v (R.le_trans (R.le_of_eqv (norm_respects (eftri_alg v (ctr (rqa (32 * 0 + 31) x).1 (rqa (32 * 0 + 31) x).2) x)))
      (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add hv (R.le_trans (R.le_of_eqv (norm_sub_comm _ _)) hq))
        (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq 4 * rho 0))
          (.const (invSucc (32 * 0 + 31) + invSucc (32 * 0 + 31))))
          (e2 := .const (mq 4 * rho 0 + (invSucc (32 * 0 + 31) + invSucc (32 * 0 + 31)))) fun _ => Q.eqv_refl _))
          (R.ofQ_le (near_q 0))))))
  have hG := hasDerivOnD_mono (D := Ball S) (F := fun s _ => Xi s) (F' := fun s _ => Xid s) hsub (xiEnt.der S)
  exact deriv_err_pt hG (fun h => Xi_respects h) (fun h => Xid_respects h)
    (fun v hv => xiEnt.bF S v (hsub v hv)) (fun v hv => xiEnt.bF' S v (hsub v hv))
    (ctr 0 0) (Rc := S) (fun v hv => ball_sub0 (hsub v hv)) (kap_le K) p
    (fun v hv => hmod v (hsub v (DS_sub _ 0 hv)))

/-! ## The residue formula -/

theorem inM_in {r : Rct} {E : Nat} {q : Q × Q} (h : InM r E q) : r.In (ctr q.1 q.2) :=
  ⟨⟨R.ofQ_le (Q.le_of_lt (Q.lt_of_lt_of_le h.x1 (Q.sub_le_nn (invSucc_nonneg E)))),
    R.ofQ_le (Q.le_of_lt (Q.lt_of_le_of_lt (Q.le_add_of_nonneg_right (invSucc_nonneg E)) h.x2))⟩,
   ⟨R.ofQ_le (Q.le_of_lt (Q.lt_of_lt_of_le h.y1 (Q.sub_le_nn (invSucc_nonneg E)))),
    R.ofQ_le (Q.le_of_lt (Q.lt_of_le_of_lt (Q.le_add_of_nonneg_right (invSucc_nonneg E)) h.y2))⟩⟩

theorem inv_le8 (n : Nat) : Q.Le (invSucc n) (mq 8) :=
  Q.le_trans (invSucc_le_one n) (by unfold Q.Le mq ofInt; decide)

theorem inv2_le8 (n : Nat) : Q.Le (invSucc n + invSucc n) (mq 8) :=
  Q.le_trans (Q.add_le_add (invSucc_le_one n) (invSucc_le_one n)) (by unfold Q.Le mq ofInt; decide)

/-- The reading index. -/
abbrev nWr (m0 deg K E : Nat) : Nat := 8 * m0 + 7 + deg * (K * 2) * (E + 1) + (2 * E + 1)

theorem nWr_q (m0 deg K E : Nat) : Q.Le (invSucc (nWr m0 deg K E) + invSucc (nWr m0 deg K E)) (invSucc E) :=
  halves_le (a := 2 * E + 1) (Nat.le_refl _) (invSucc_anti (Nat.le_add_left _ _)) (invSucc_anti (Nat.le_add_left _ _))

theorem nWr_read (m0 deg K E : Nat) : deg * (K * 2) * (E + 1) ≤ nWr m0 deg K E + 1 := by unfold nWr; omega

theorem hp0_alg (κ : Cx) (p : List Cx) (a : Cx) (ha : Eqv (peval p a) (ofR (R.ofQ 0))) :
    Eqv (Hp (ctr 0 0) κ p (ctr 0 0 + a)) (ofR (R.ofQ 0)) :=
  eqv_trans (mul_respects (eqv_refl κ) (eqv_trans (peval_respects_arg p (efca_alg _ a)) ha)) (mulz_alg κ)

theorem subz_of {X Y : Cx} (h : Eqv Y (ofR (R.ofQ 0))) : Eqv (X + -Y) X :=
  eqv_trans (add_respects (eqv_refl _) (neg_respects h))
    (CE.eqv [X] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) (fun v => by cering) (fun v => by cering))

set_option maxHeartbeats 400000 in
/-- **The residue formula for `ξ` on a rectangle**, the zeros as readings of model roots; one list for all weights. -/
theorem box_xi {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {kg : Nat} (hlow : BdLowF r Xi kg) (E A0 : Nat) :
    ∃ L : List (Q × Q),
      (∀ q ∈ L, r.In (ctr q.1 q.2) ∧ ∃ z : Cx, R.Le (norm (Xi z)) (R.ofQ (invSucc A0)) ∧
        R.Le (norm (z + -ctr q.1 q.2)) (R.ofQ (invSucc E))) ∧
      ∀ {r0 : Rct} {F F' : Cx → Cx} (H : HoloR r0 F F') (_sub : ∀ z, r.In z → r0.In z) {ω : Nat → Nat}
        (hH : UCS r.In (fun z => F z * wF Xi Xid (2 * kg + 2) z) ω),
        R.Le (norm (rint (fun z => F z * wF Xi Xid (2 * kg + 2) z) r hH hM + -(c2pi * fSum F L)))
          (R.ofQ 4 * ((R.ofQ (mq H.B) * R.ofQ (invSucc E + invSucc E)) *
            (R.ofQ (Q.abs (r.x2 - r.x1)) + R.ofQ (Q.abs (r.y2 - r.y1))))) := by
  obtain ⟨deg, K, p, hlen, hlead, hmodel⟩ :=
    xi_modelW (ctr 0 0) (norm_le_cxM _) (2 * M + 8) (AW kg E (xiEnt.B' (2 * M + 8)) A0)
  have hA := AW_ge kg E (xiEnt.B' (2 * M + 8)) A0
  have hmodB : ∀ w, Ball (2 * M + 8) w → R.Le (norm (Xi w + -Hp (ctr 0 0) (ofR (R.ofQ (invSucc K))) p w))
      (R.ofQ (invSucc (AW kg E (xiEnt.B' (2 * M + 8)) A0))) :=
    fun w hw => hmodel w (R.le_trans (ball_sub0 hw) (R.ofQ_le (mqw_mono (Nat.le_succ _))))
  have hin8 : ∀ x, r.In x → ∀ v, R.Le (norm (v + -x)) (R.ofQ (mq 8)) → Ball (2 * M + 8) v :=
    fun x hx v hv => ball_near (ball_rin hM hx) hv
  have hnb : OnBd r (fun x => Ball (2 * M + 8) x ∧ ∀ w, R.Le (norm (w + -x))
      (R.ofQ (invSucc (m0W (xiEnt.ω (2 * M + 8) 0) (xiEnt.B' (2 * M + 8)) kg))) → Ball (2 * M + 8) w) :=
    OnBd_of_in1 fun x hx => ⟨hin8 x hx x (self_near (ofInt_nonneg 8)),
      fun w hw => hin8 x hx w (R.le_trans hw (R.ofQ_le (inv_le8 _)))⟩
  have hρω : Q.Le (invSucc (m0W (xiEnt.ω (2 * M + 8) 0) (xiEnt.B' (2 * M + 8)) kg)) (invSucc (xiEnt.ω (2 * M + 8) 0)) :=
    invSucc_anti (Nat.le_add_right _ _)
  have hc : Q.Lt (mq (xiEnt.B' (2 * M + 8) + 1) * invSucc (m0W (xiEnt.ω (2 * M + 8) 0) (xiEnt.B' (2 * M + 8)) kg) +
      invSucc (AW kg E (xiEnt.B' (2 * M + 8)) A0)) (invSucc kg) :=
    Q.lt_of_le_of_lt (halves_le (two_4 kg) (m0W_q _ _ kg) (invSucc_anti hA.2.2.1)) (inv_lt_succ kg)
  have hfar : OnBd r (fun x => ∀ a ∈ (pfactor deg p hlen hlead).1,
      R.Le (R.ofQ (invSucc (m0W (xiEnt.ω (2 * M + 8) 0) (xiEnt.B' (2 * M + 8)) kg))) (norm (x + -(ctr 0 0 + a)))) := by
    have h1 : ∀ a ∈ (pfactor deg p hlen hlead).1, OnBd r (fun x =>
        R.Le (R.ofQ (invSucc (m0W (xiEnt.ω (2 * M + 8) 0) (xiEnt.B' (2 * M + 8)) kg))) (norm (x + -(ctr 0 0 + a)))) :=
      fun a ha => root_far_c (D := Ball (2 * M + 8)) (fun e h => Ball_respects _ e h) (xiEnt.der (2 * M + 8))
        (fun z hz => xiEnt.bF' (2 * M + 8) z hz) (fun h => Xi_respects h) hmodB hnb hlow hρω hc (pfactor_root hlen hlead ha)
    exact fun t => ⟨fun a ha => (h1 a ha t).1, fun a ha => (h1 a ha t).2.1, fun a ha => (h1 a ha t).2.2.1,
      fun a ha => (h1 a ha t).2.2.2⟩
  have hε : Q.Le (invSucc (AW kg E (xiEnt.B' (2 * M + 8)) A0) + invSucc (2 * kg + 1)) (invSucc kg) :=
    halves_le (a := 2 * kg + 1) (Nat.le_refl _) (invSucc_anti (by have := hA.2.2.1; omega)) (Q.le_refl _)
  have hmod : OnBd r (fun x => R.Le (norm (Xi x + -Hp (ctr 0 0) (ofR (R.ofQ (invSucc K))) p x))
        (R.ofQ (invSucc (AW kg E (xiEnt.B' (2 * M + 8)) A0))) ∧
      R.Le (norm (Xid x + -Hp' (ctr 0 0) (ofR (R.ofQ (invSucc K))) p x))
        (R.ofQ (mq (2 * (1 * 2)) * mq (2 * (0 + 1)) * invSucc (AW kg E (xiEnt.B' (2 * M + 8)) A0))) ∧
      R.Le (R.ofQ (invSucc kg)) (norm (Xi x)) ∧
      R.Le (norm (wsumL (pfactor deg p hlen hlead).1 (4 * m0W (xiEnt.ω (2 * M + 8) 0) (xiEnt.B' (2 * M + 8)) kg + 3 + 1)
        (x + -ctr 0 0)))
        (R.ofQ ((mq (xiEnt.B' (2 * M + 8)) + mq (2 * (1 * 2)) * mq (2 * (0 + 1)) * invSucc (AW kg E (xiEnt.B' (2 * M + 8)) A0)) *
          mq (2 * (2 * kg + 1 + 1))))) :=
    OnBd_of_in hlow hfar fun x hx hg hf =>
      have hxB : Ball (2 * M + 8) x := hin8 x hx x (self_near (ofInt_nonneg 8))
      have h1 := hmodB x hxB
      have h2 := xi_deriv_pt (fun v hv => hin8 x hx v (R.le_trans hv (R.ofQ_le rho0_q))) p hmodB
      ⟨h1, h2, hg, wsum_pt hlen hlead h1 h2 hg (xiEnt.bF' (2 * M + 8) x hxB) hε hf⟩
  have hzC : ∀ a ∈ (pfactor deg p hlen hlead).1, R.Le (norm (ctr 0 0 + a)) (R.ofQ (mq (cxM (ctr 0 0) + 4 * (pBd p + 1)))) :=
    fun a ha => bd_add (norm_le_cxM _) (pfactor_le hlen hlead a ha)
  have hw := halves_le (a := 2 * (2 * (kg + 1) * (E + 1)) + 1) (c := 2 * (kg + 1) * (E + 1)) (Nat.le_refl _)
    (epsW_le hA.1) (qW_le hA.1 hA.2.1)
  have hε0 : Q.Le 0 (mq (2 * (1 * 2)) * mq (2 * (0 + 1)) * invSucc (AW kg E (xiEnt.B' (2 * M + 8)) A0)) :=
    Q.mul_nonneg (Q.mul_nonneg (ofInt_nonneg _) (ofInt_nonneg _)) (invSucc_nonneg _)
  have hw0 := wsum_nonneg hε0 (ofInt_nonneg (xiEnt.B' (2 * M + 8))) (ofInt_nonneg (2 * (2 * kg + 1 + 1)))
    (Q.le_refl 0) (invSucc_nonneg (AW kg E (xiEnt.B' (2 * M + 8)) A0))
  have hcond := Q.le_trans (Q.mul_le_mul (ofInt_nonneg 4) (Q.le_refl _) (Q.mul_nonneg hw0 hw0)
    (Q.mul_le_mul hw0 hw hw0 hw)) (cond_fin kg E)
  refine ⟨(((pfactor deg p hlen hlead).1.map (fun a => ctr 0 0 + a)).map
      (rqa (nWr (m0W (xiEnt.ω (2 * M + 8) 0) (xiEnt.B' (2 * M + 8)) kg) deg
        (kL (4 * m0W (xiEnt.ω (2 * M + 8) 0) (xiEnt.B' (2 * M + 8)) kg + 3 + 1) (M + (cxM (ctr 0 0) + 4 * (pBd p + 1) + 1))) E))).filter
      (inB r (4 * m0W (xiEnt.ω (2 * M + 8) 0) (xiEnt.B' (2 * M + 8)) kg + 3)), ?_, ?_⟩
  · intro q hq
    obtain ⟨hm, hb⟩ := List.mem_filter.mp hq
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hm
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
    have hqin := inM_in (inB_spec hb)
    have hzq := norm_qa (nWr (m0W (xiEnt.ω (2 * M + 8) 0) (xiEnt.B' (2 * M + 8)) kg) deg
        (kL (4 * m0W (xiEnt.ω (2 * M + 8) 0) (xiEnt.B' (2 * M + 8)) kg + 3 + 1) (M + (cxM (ctr 0 0) + 4 * (pBd p + 1) + 1))) E)
      (ctr 0 0 + a)
    refine ⟨hqin, ctr 0 0 + a, ?_, R.le_trans hzq (R.ofQ_le (nWr_q _ _ _ E))⟩
    have hzB : Ball (2 * M + 8) (ctr 0 0 + a) :=
      hin8 _ hqin _ (R.le_trans hzq (R.ofQ_le (inv2_le8 _)))
    have hm := hmodB _ hzB
    refine R.le_trans (R.le_of_eqv (norm_respects (eqv_symm (subz_of
      (hp0_alg _ p a (pfactor_root hlen hlead ha)))))) (R.le_trans hm (R.ofQ_le (invSucc_anti hA.2.2.2)))
  · intro r0 F F' H sub ω hH
    have h := box_logd_c H hM1 r sub hM (xiHolo hM) (ctr 0 0) hlen hlead hzC hfar hmod (hmG_q kg) (invSucc_nonneg E)
      (he_q kg E) hcond (n := nWr (m0W (xiEnt.ω (2 * M + 8) 0) (xiEnt.B' (2 * M + 8)) kg) deg
        (kL (4 * m0W (xiEnt.ω (2 * M + 8) 0) (xiEnt.B' (2 * M + 8)) kg + 3 + 1) (M + (cxM (ctr 0 0) + 4 * (pBd p + 1) + 1))) E)
      (by unfold nWr; omega) hH
    refine R.le_trans h ?_
    have hlen' : ((pfactor deg p hlen hlead).1.map (fun a => ctr 0 0 + a)).length = deg := by
      rw [List.length_map]; exact (pfactor deg p hlen hlead).2.1
    have hY : Q.Le (mq ((pfactor deg p hlen hlead).1.map (fun a => ctr 0 0 + a)).length *
        (mq (kL (4 * m0W (xiEnt.ω (2 * M + 8) 0) (xiEnt.B' (2 * M + 8)) kg + 3 + 1) (M + (cxM (ctr 0 0) + 4 * (pBd p + 1) + 1))) *
        (invSucc (nWr (m0W (xiEnt.ω (2 * M + 8) 0) (xiEnt.B' (2 * M + 8)) kg) deg
          (kL (4 * m0W (xiEnt.ω (2 * M + 8) 0) (xiEnt.B' (2 * M + 8)) kg + 3 + 1) (M + (cxM (ctr 0 0) + 4 * (pBd p + 1) + 1))) E) +
         invSucc (nWr (m0W (xiEnt.ω (2 * M + 8) 0) (xiEnt.B' (2 * M + 8)) kg) deg
          (kL (4 * m0W (xiEnt.ω (2 * M + 8) 0) (xiEnt.B' (2 * M + 8)) kg + 3 + 1) (M + (cxM (ctr 0 0) + 4 * (pBd p + 1) + 1))) E))))
        (invSucc E) := by
      rw [hlen']; exact read_q (nWr_read _ _ _ _)
    have hΔ : R.Le (R.ofQ 0) (R.ofQ (Q.abs (r.x2 - r.x1)) + R.ofQ (Q.abs (r.y2 - r.y1))) :=
      R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun _ => by
        show Q.Eqv 0 (0 + 0); decide)) (R.add_le_add (R.ofQ_le (Q.abs_nonneg _)) (R.ofQ_le (Q.abs_nonneg _)))
    refine R.mul_le_mul_left' (R.ofQ_le (by unfold Q.Le; decide)) (R.mul_le_mul_nonneg
      (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) ?_) hΔ)
    exact R.le_trans (R.add_le_add (R.le_refl _) (R.ofQ_le hY)) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (invSucc E)) (.const (invSucc E))) (e2 := .const (invSucc E + invSucc E)) fun _ => Q.eqv_refl _))

end Cx

end TDLean.Constructive
