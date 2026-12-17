/-
  TDLean.Constructive.CxWinL2E -- **W1274: RH ⇔ the weighted mean-square bound `∫₀^{N+1} qSh(u)²e^{−εu} du ≤ C`**
  (move 20 axis C, the L² form of P_½, weighted version; a reformulation; **RH stays open**).

  * `Cx.q2Ew ε u = Q(u)²·e^{−εu}` (`Re = qSh(u)²e^{−εu}`, `Cx.q2Ew_re`), `Cx.L2wInt ε N = Re ∫₀^{N+1} q2Ew ε`,
    **`Cx.L2wBd ε : ∃ C, ∀ N, L2wInt ε N ≤ C`** (the Laplace-weighted mean square of the window error is bounded);
  * `Cx.wl_eint`: `Re ∫₀^{N+1} e^{−εu} du ≤ ‖1/ε‖` (`Cx.HInt_eL`, partial integrals of a nonnegative function);
  * **`Cx.wl_qsl`**: from `L2wBd ε` (`0 < ε ≤ 1`) the data `Cx.QsL` with `δ = ε`, `C = 0` (the majorant bound `hL`
    from `(1 + q²)e^{−σu} ≤ (1 + q²)e^{−εu}` for `σ ≥ ε`);
  * **`Cx.L2w_rh`**: `(∀ ε > 0, L2wBd ε) → RH` (through `Cx.wlgr_nozero` with `δ = 1/(2m+8)` and `Cx.rh_of_nozero`);
  * **`Cx.rh_L2w`**: `RH → L2wBd ε` (`qSh² ≤ qSh(0)²`, `Cx.rh_qsq_le`);
  * **`Cx.rh_iff_window_L2w`**: `RH ↔ ∀ ε > 0 (rational), ∃ C, ∀ N, ∫₀^{N+1} qSh(u)²e^{−εu} du ≤ C`.

  Nothing here is progress on RH: an equivalence between unproved statements. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWinL2D
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace Cx

/-! ## The weighted mean square -/

/-- `Q(u)²·e^{−εu}`. -/
abbrev q2Ew (ε : Q) (u : R) : Cx := q2W u * qmF (ofR (R.ofQ ε)) 0 u

def q2Ew_loc {K : Nat} (hG : TDecay (gedgeF S0.adm) K) (ε : Q) : (ω : Nat → Nat → Nat) ×' LocUC (q2Ew ε) ω :=
  ⟨_, li_locuc_mul (B1 := fun A => 16 * K * spEB A * (16 * K * spEB A))
      (B2 := fun A => A ^ 0 * cxB (eMF (-(ofR (R.ofQ ε))) (-(ofR (R.ofQ 0))) A))
      (q2W_loc hG).2 (qj_locuc (-(ofR (R.ofQ ε))) (R.ofQ 0) 0) (fun A u hu => wl_q2W_bd hG A u hu)
      (fun A u hu => qo_F_bd (ofR (R.ofQ ε)) A u hu)⟩

theorem q2Ew_re (ε : Q) (u : R) : R.Eqv (q2Ew ε u).re ((qSh u * qSh u) * (R.pw u 0 * R.exp (-(R.ofQ ε * u)))) :=
  R.eqv_trans (mul_respects (q2W_eqv u) (qo_mF_real (R.ofQ ε) 0 u)).1 (RE.eqv [qSh u * qSh u, R.pw u 0 * R.exp (-(R.ofQ ε * u))]
    (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.const 0)))) (e2 := .mul (.var 0) (.var 1)) fun v => by qrc)

/-- **`∫₀^{N+1} qSh(u)²e^{−εu} du`** (canonical data). -/
def L2wInt (ε : Q) (N : Nat) : R :=
  (intI (q2Ew ε) ((q2Ew_loc (gedgeF_dec S0.adm).2 ε).2 (N + 1)) (zero_abs_le (N + 1)) (mq_abs_le (N + 1))).re

/-- **The weighted mean-square P_½ at `ε`**: `∫₀^{N+1} qSh²e^{−εu} ≤ C` for every `N`. -/
def L2wBd (ε : Q) : Prop := ∃ C : R, ∀ N : Nat, R.Le (L2wInt ε N) C

/-! ## `∫₀^{N+1} e^{−εu}` -/

theorem wl_mF_nonneg (σ : Q) {u : R} (hu : R.Le (R.ofQ 0) u) : R.Le (R.ofQ 0) (qmF (ofR (R.ofQ σ)) 0 u).re :=
  R.le_trans (R.mul_nonneg (R.pw_nonneg hu 0) (R.exp_nonneg _)) (R.le_of_eqv (R.eqv_symm (qo_mF_real (R.ofQ σ) 0 u).1))

theorem wl_mF_rdecay {c : Cx} {j S : Nat} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) c.re) (hS : R.Le (norm c) (R.ofQ (mq S))) :
    RDecay (qmF c 0) (2 * (eB S * gKL j)) := fun n u hu =>
  R.le_trans (R.le_of_eqv (norm_respects (qm_pt0 c u))) (eL_rdecay hd hS n u hu)

/-- **`Re ∫₀^{N+1} e^{−εu} ≤ ‖1/ε‖`** for `ε ≥ 1/(2j+2)`. -/
theorem wl_eint {ε : Q} {j : Nat} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) (ofR (R.ofQ ε)).re) (N : Nat) :
    R.Le (intI (qmF (ofR (R.ofQ ε)) 0) ((qj_locuc (-(ofR (R.ofQ ε))) (R.ofQ 0) 0) (N + 1)) (zero_abs_le (N + 1))
      (mq_abs_le (N + 1))).re (norm (inv (ofR (R.ofQ ε)) (apart_of_re hd))) := by
  have hS := norm_le_cxM (ofR (R.ofQ ε))
  have h1 := qt_hint_ge (qj_locuc (-(ofR (R.ofQ ε))) (R.ofQ 0) 0) (wl_mF_rdecay hd hS) (fun u hu => wl_mF_nonneg ε hu) N
  have e := HInt_congr (qj_locuc (-(ofR (R.ofQ ε))) (R.ofQ 0) 0) (wl_mF_rdecay hd hS) (eL_locuc _) (eL_rdecay hd hS)
    (fun u => qm_pt0 _ u)
  refine R.le_trans h1 (R.le_trans (R.le_of_eqv (eqv_trans e (HInt_eL hd hS)).1)
    (R.le_trans (R.le_abs_self' _) (abs_re_le _)))

/-! ## The majorant bound from the weighted mean square -/

theorem wl_exp_anti {σ ε : Q} (h : Q.Le ε σ) {u : R} (hu : R.Le (R.ofQ 0) u) :
    R.Le (R.exp (-(R.ofQ σ * u))) (R.exp (-(R.ofQ ε * u))) :=
  R.exp_mono (R.neg_le_neg (R.mul_le_mul_nonneg (R.ofQ_le h) hu))

/-- `Re ∫ A e^{−σu} ≤ Re ∫ A e^{−εu}` for `ε ≤ σ`. -/
theorem wl_A_mono {K : Nat} (hG : TDecay (gedgeF S0.adm) K) {σ ε : Q} (h : Q.Le ε σ) (N : Nat) :
    R.Le (intI (wlA σ) ((wlA_loc hG σ).2 (N + 1)) (zero_abs_le (N + 1)) (mq_abs_le (N + 1))).re
      (intI (wlA ε) ((wlA_loc hG ε).2 (N + 1)) (zero_abs_le (N + 1)) (mq_abs_le (N + 1))).re :=
  intI_re_mono' _ _ (by omega) _ _ (ofInt_nonneg _) fun y hy _ => by
    have hy0 : R.Le (R.ofQ 0) y := hy
    refine R.le_trans (R.le_of_eqv (wlA_re σ y)) (R.le_trans ?_ (R.le_of_eqv (R.eqv_symm (wlA_re ε y))))
    exact R.mul_le_mul_left' (wl_A_nonneg y) (R.mul_le_mul_left' (R.pw_nonneg hy0 0) (wl_exp_anti h hy0))

/-- `Re ∫ A e^{−εu} = Re ∫ e^{−εu} + Re ∫ Q²e^{−εu}`. -/
theorem wl_A_split {K : Nat} (hG : TDecay (gedgeF S0.adm) K) (ε : Q) (N : Nat) :
    R.Eqv (intI (wlA ε) ((wlA_loc hG ε).2 (N + 1)) (zero_abs_le (N + 1)) (mq_abs_le (N + 1))).re
      ((intI (qmF (ofR (R.ofQ ε)) 0) ((qj_locuc (-(ofR (R.ofQ ε))) (R.ofQ 0) 0) (N + 1)) (zero_abs_le (N + 1))
        (mq_abs_le (N + 1))).re +
       (intI (q2Ew ε) ((q2Ew_loc hG ε).2 (N + 1)) (zero_abs_le (N + 1)) (mq_abs_le (N + 1))).re) :=
  (intI_add ((qj_locuc (-(ofR (R.ofQ ε))) (R.ofQ 0) 0) (N + 1)) ((q2Ew_loc hG ε).2 (N + 1)) ((wlA_loc hG ε).2 (N + 1))
    (zero_abs_le (N + 1)) (mq_abs_le (N + 1))).1

theorem wl_mq_mono (a b : Nat) {x : Q} (hx : Q.Le 0 x) : Q.Le (mq a * x) (mq (a + b) * x) := by
  have h := Q.mul_le_mul_left' hx (show Q.Le (mq a) (mq (a + b)) by unfold Q.Le mq ofInt; push_cast; omega)
  refine Q.le_trans (Q.le_of_eqv ?_) (Q.le_trans h (Q.le_of_eqv ?_)) <;>
    (unfold Q.Eqv; simp only [mul_num, mul_den]; push_cast; iring)

/-- **The data `QsL` from the weighted mean-square bound** (`δ = ε`, `0 < ε ≤ 1`, `C = 0`). -/
theorem wl_qsl {ε : Q} (hε : Q.Lt 0 ε) (hε1 : Q.Le ε 1) (h : L2wBd ε) : ∃ H : QsL, H.δ = ε := by
  obtain ⟨C2, hC2⟩ := h
  obtain ⟨Ma, hMa⟩ := qa_bd (gedgeF_dec S0.adm).2
  have hεn : 0 < ε.num := by
    unfold Q.Lt at hε; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at hε; omega
  have hd : R.Le (R.ofQ (invSucc (2 * ε.den + 1))) (ofR (R.ofQ ε)).re :=
    R.ofQ_le (Q.le_trans (invSucc_anti (by omega)) (q_inv_den_le ε hεn))
  -- the bound `B = 3(‖1/ε‖ + |C₂|)`
  generalize hKe : norm (inv (ofR (R.ofQ ε)) (apart_of_re hd)) = Ke
  have hKe0 : R.Le (R.ofQ 0) Ke := hKe ▸ norm_nonneg _
  have hB0 : R.Le (R.ofQ 0) (Ke + R.abs C2) := R.add_nn hKe0 (R.abs_nonneg _)
  refine ⟨⟨(gedgeF_dec S0.adm).1, (gedgeF_dec S0.adm).2, Ma + R.bound (R.ofQ (mq 3) * (Ke + R.abs C2)),
    fun k => R.le_trans (hMa k) (R.ofQ_le (wl_mq_mono _ _ (qzB_nonneg k))), ε, Q.le_of_lt hε, hε1,
    R.ofQ 0, R.le_refl _, R.le_refl _, fun σ hσ hσ3 N => ?_⟩, rfl⟩
  have h1 := wl_A_mono (gedgeF_dec S0.adm).2 hσ N
  have h2 := wl_A_split (gedgeF_dec S0.adm).2 ε N
  have h3 := wl_eint hd N
  rw [hKe] at h3
  have h4 : R.Le (intI (q2Ew ε) ((q2Ew_loc (gedgeF_dec S0.adm).2 ε).2 (N + 1)) (zero_abs_le (N + 1)) (mq_abs_le (N + 1))).re
      (R.abs C2) := R.le_trans (hC2 N) (R.le_abs_self' _)
  have hX : R.Le (intI (wlA σ) ((wlA_loc (gedgeF_dec S0.adm).2 σ).2 (N + 1)) (zero_abs_le (N + 1)) (mq_abs_le (N + 1))).re
      (Ke + R.abs C2) := R.le_trans h1 (R.le_trans (R.le_of_eqv h2) (R.add_le_add h3 h4))
  have hs0 : Q.Le 0 (σ + -ε) :=
    Q.le_trans (Q.le_of_eqv (by unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, show (0 : Q).num = 0 from rfl,
      show (0 : Q).den = 1 from rfl]; push_cast; iring :
      Q.Eqv 0 (ε + -ε))) (Q.add_le_add hσ (Q.le_refl _))
  have hneg : Q.Le (-ε) 0 := by
    unfold Q.Le; simp only [neg_num, neg_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; omega
  have hs3 : Q.Le (σ + -ε) (mq 3) :=
    Q.le_trans (Q.add_le_add hσ3 hneg) (Q.le_of_eqv (by unfold Q.Eqv mq ofInt; decide))
  show R.Le (R.ofQ (σ + -ε) * _) (R.ofQ 0 + R.ofQ (mq (Ma + R.bound (R.ofQ (mq 3) * (Ke + R.abs C2)))))
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le hs0) hX) (R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le hs3) hB0)
    (R.le_trans (R.le_trans (R.le_abs_self' _) (R.abs_le_bound _)) (R.le_trans (R.ofQ_le (show Q.Le
      (mq (R.bound (R.ofQ (mq 3) * (Ke + R.abs C2)))) (mq (Ma + R.bound (R.ofQ (mq 3) * (Ke + R.abs C2)))) by
        unfold Q.Le mq ofInt; push_cast; omega)) (R.le_of_eqv (RE.eqv [] (e1 := .const (mq (Ma + R.bound (R.ofQ (mq 3) * (Ke + R.abs C2)))))
          (e2 := .add (.const 0) (.const (mq (Ma + R.bound (R.ofQ (mq 3) * (Ke + R.abs C2)))))) fun v => by
            simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, show (0 : Q).num = 0 from rfl,
              show (0 : Q).den = 1 from rfl]; push_cast; iring)))))

/-! ## The equivalence -/

theorem wl_dq (m : Nat) : Q.Le ((invSucc 1 + invSucc (2 * m + 7)) + invSucc (2 * m + 1)) (invSucc 1 + invSucc m) := by
  refine Q.le_trans (Q.add_le_add (Q.add_le_add (Q.le_refl _) (invSucc_anti (by omega : 2 * m + 1 ≤ 2 * m + 7)))
    (Q.le_refl _)) (Q.le_of_eqv ?_)
  refine Q.eqv_trans ?_ (Q.add_respects (Q.eqv_refl _) (Q.eqv_symm (wc_half_inv m)))
  generalize invSucc (2 * m + 1) = i; unfold Q.Eqv invSucc; simp only [add_num, add_den]; push_cast; iring

/-- **The weighted mean-square bound for every `ε > 0` gives RH** (the hypothesis is not proved; RH stays open). -/
theorem L2w_rh (h : ∀ ε : Q, Q.Lt 0 ε → L2wBd ε) : RiemannHypothesis := by
  refine rh_of_nozero fun j S s hs hS m hre h0 => ?_
  have hδ : Q.Lt 0 (invSucc (2 * m + 7)) := invSucc_pos' _
  have hδ1 : Q.Le (invSucc (2 * m + 7)) 1 := invSucc_le_one _
  obtain ⟨H, hH⟩ := wl_qsl hδ hδ1 (h _ hδ)
  have hq : Q.Le (H.δ + invSucc 7) (invSucc 3) := by
    rw [hH]; unfold Q.Le invSucc; simp only [add_num, add_den]; push_cast; omega
  have hre' : R.Le (R.ofQ ((invSucc 1 + H.δ) + invSucc (2 * m + 1))) s.re := by
    rw [hH]; exact R.le_trans (R.ofQ_le (wl_dq m)) hre
  exact wlgr_nozero H hq j S s hs hS (2 * m + 1) hre' h0

/-- **Under RH, `∫₀^{N+1} qSh²e^{−εu} ≤ qSh(0)²·‖1/ε‖`** (RH assumed, not proved). -/
theorem rh_L2w (hRH : RiemannHypothesis) {ε : Q} (hε : Q.Lt 0 ε) : L2wBd ε := by
  have hεn : 0 < ε.num := by
    unfold Q.Lt at hε; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at hε; omega
  have hd : R.Le (R.ofQ (invSucc (2 * ε.den + 1))) (ofR (R.ofQ ε)).re :=
    R.ofQ_le (Q.le_trans (invSucc_anti (by omega)) (q_inv_den_le ε hεn))
  refine ⟨qSh (R.ofQ 0) * qSh (R.ofQ 0) * norm (inv (ofR (R.ofQ ε)) (apart_of_re hd)), fun N => ?_⟩
  have hq0 := R.mul_self_nonneg (qSh (R.ofQ 0))
  have hU := (qj_locuc (-(ofR (R.ofQ ε))) (R.ofQ 0) 0) (N + 1)
  have hU' := (locuc_cmul (ofR (qSh (R.ofQ 0) * qSh (R.ofQ 0))) (qj_locuc (-(ofR (R.ofQ ε))) (R.ofQ 0) 0)) (N + 1)
  have h1 := intI_re_mono' ((q2Ew_loc (gedgeF_dec S0.adm).2 ε).2 (N + 1)) hU' (by omega) (zero_abs_le (N + 1))
    (mq_abs_le (N + 1)) (ofInt_nonneg _) fun y hy _ => by
      have hy0 : R.Le (R.ofQ 0) y := hy
      refine R.le_trans (R.le_of_eqv (q2Ew_re ε y)) (R.le_trans ?_ (R.le_of_eqv (R.eqv_symm
        (R.eqv_trans (qe_re_cmul _ _) (R.mul_respects (R.eqv_refl _) (qo_mF_real (R.ofQ ε) 0 y).1)))))
      exact R.mul_le_mul_nonneg (rh_qsq_le hRH y) (R.mul_nonneg (R.pw_nonneg hy0 0) (R.exp_nonneg _))
  have e := (intI_cmul (ofR (qSh (R.ofQ 0) * qSh (R.ofQ 0))) hU hU' (zero_abs_le (N + 1)) (mq_abs_le (N + 1))).1
  refine R.le_trans h1 (R.le_trans (R.le_of_eqv (R.eqv_trans e (qe_re_cmul _ _)))
    (R.mul_le_mul_left' hq0 (wl_eint hd N)))

/-- **RH ⇔ the weighted mean-square P_½**: `RH ↔ ∀ ε > 0, ∃ C, ∀ N, ∫₀^{N+1} qSh(u)²e^{−εu} du ≤ C`.
  A reformulation; RH stays open. -/
theorem rh_iff_window_L2w : RiemannHypothesis ↔ ∀ ε : Q, Q.Lt 0 ε → ∃ C : R, ∀ N : Nat, R.Le (L2wInt ε N) C :=
  ⟨fun hRH _ hε => rh_L2w hRH hε, L2w_rh⟩

end Cx

end TDLean.Constructive
