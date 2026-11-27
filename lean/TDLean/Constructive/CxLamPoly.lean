/-
  TDLean.Constructive.CxLamPoly -- **W1401b: `Λ(s, χ₅)` as one explicit polynomial on each disc, and half-plane
  tiles** (move 21, explicit formula, step E7c-ii-5).

  UNCONDITIONAL. The analogue of `Cx.CxXiPoly` (W282b) for `Λ(w) = I(w) + I(½ − w)`:
  * `P_b(h)` as a coefficient list (`Cx.pratCoefK`, `Cx.prat_polyK`) and a rounded table `T` with
    `B_ρ(P_b − T) ≤ tol` checked by the kernel (`Cx.tabOKL`), so `‖I(w₀ + h) − T(h)‖ ≤ E₁ + tol` (`Cx.I_tabL`), for
    `ρ = 5/2`, degree `60`;
  * with `Re w₀ = 1/4`, `conj(½ − w) = w₀ − ū`, so `I(½ − w) = conj I(w₀ − ū)` is the conjugate table at `−u`
    (`Cx.I2_tabL`), and **`Cx.lam_model`**: `‖Λ(w₀ + u) − Q̂(u)‖ ≤ 2(E₁ + tol)` with `Q̂ = T + T̄(−·)`. Unlike `ξ`,
    no polynomial factor and no constant: `ε = 1` for `χ₅`;
  * **a half-plane tile** (`Cx.htileOK`, **`Cx.lam_half`**): for a rational direction `(p, q)` with `|p| + |q| ≤ 1`
    and the Taylor shift of `Q̂` at `u₀`, `Re((p + iq)·Λ(w₀ + u)) ≥ Re((p + iq) c₀) − r B_r(Q̂'_{u₀}) − 2E` and
    `‖Λ(w₀ + u)‖ ≤ ‖c₀‖ + r B_r + 2E` on `‖u − u₀‖ ≤ r`: the input of the winding count by half-plane pieces.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLamModel
import TDLean.Constructive.CxXiPoly

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## `P_b` as a coefficient list -/

/-- The stored moments of degree `k` as complex rationals. -/
abbrev mqK0 (k : Nat) (ps : List PD) : CQ := (momQK k (momSK k (fun p => p.2.1.1) ps), momQK k (momSK k (fun p => p.2.1.2) ps))
abbrev mqK1 (k : Nat) (ps : List PD) : CQ :=
  (momQK k (momSK k (fun p => p.2.2.1.1) ps), momQK k (momSK k (fun p => p.2.2.1.2) ps))
abbrev mqK2 (k : Nat) (ps : List PD) : CQ :=
  (momQK k (momSK k (fun p => p.2.2.2.1) ps), momQK k (momSK k (fun p => p.2.2.2.2) ps))

abbrev termPK (k : Nat) (ps : List PD) : List CQ :=
  zerosP k (cx3 (tm (mq 1) k) kW2 kW3 (mqK0 k ps) (mqK1 k ps) (mqK2 k ps))

/-- **The coefficient list of `P_b`.** -/
def pratCoefK (ps : List PD) : Nat → List CQ
  | 0 => termPK 0 ps
  | K + 1 => addP (pratCoefK ps K) (termPK (K + 1) ps)

theorem term_specK (k : Nat) (ps : List PD) (h : Cx) :
    Eqv (cfL (ecoef k) (pow h k) h (cqc (mqK0 k ps)) (cqc (mqK1 k ps)) (cqc (mqK2 k ps))) (evalP (termPK k ps) h) :=
  eqv_trans (cf3_alg _ _ _ _ _ _ _ _) (eqv_trans (mul_respects (eqv_refl _) (eqv_symm (cx3_spec _ _ _ _ _ _ h)))
    (eqv_symm (evalP_zeros _ h k)))

/-- **`P_b(h)` is the Horner value of its coefficient list.** -/
theorem prat_polyK (h : Cx) (ps : List PD) : ∀ K, Eqv (PratK h K ps) (evalP (pratCoefK ps K) h)
  | 0 => term_specK 0 ps h
  | K + 1 => eqv_trans (add_respects (prat_polyK h ps K) (term_specK (K + 1) ps h)) (eqv_symm (evalP_add _ _ h))

/-! ## The table -/

/-- The disc radius `5/2`, the degree `60`, and `e^{5ρ} ≤ eRL`. -/
abbrev rhoL : Q := ⟨5, 2, by decide⟩
abbrev eRL : Q := expHi (rhoL * 5) 60

/-- **The table check**: `B_ρ(P_b − T) ≤ tol`. -/
def tabOKL (ps : List PD) (tab : List CQ) (tol : Q) : Bool :=
  decide (Q.Le (bndP rhoL (addP (pratCoefK ps 60) (negP tab))) tol)

theorem tab_closeL {ps : List PD} {tab : List CQ} {tol : Q} (ht : tabOKL ps tab tol = true) {h : Cx}
    (hρ : R.Le (norm h) (R.ofQ rhoL)) : R.Le (norm (PratK h 60 ps + -evalP tab h)) (R.ofQ tol) := by
  have ht' : Q.Le (bndP rhoL (addP (pratCoefK ps 60) (negP tab))) tol := by
    unfold tabOKL at ht; simpa only [decide_eq_true_eq] using ht
  have e : Eqv (PratK h 60 ps + -evalP tab h) (evalP (addP (pratCoefK ps 60) (negP tab)) h) :=
    eqv_trans (add_respects (prat_polyK h ps 60) (eqv_symm (evalP_neg tab h))) (eqv_symm (evalP_add _ _ h))
  exact R.le_of_eqv_of_le (norm_respects e) (R.le_trans (evalP_bound hρ _) (R.ofQ_le ht'))

/-- **The model error `E₁`** of an error run and a value run. -/
abbrev E1L (psE : List (Nat × Int)) (ps : List PD) : Q :=
  ((mq 16 * U28 + mq 40 * U28) + qS (sumE psE)) + (TBk rhoL eRL 60 * XBsumL rhoL ps + MomErrK rhoL 60)

set_option maxRecDepth 20000 in
/-- **`‖I(w₀ + h) − T(h)‖ ≤ E₁ + tol`.** -/
theorem I_tabL {b : Q} {ps : List PD} (hr : runK b ps 0 = true) (hl : ps.length = 1000)
    {psE : List (Nat × Int)} (hE : runEk psE 0 = true) (hlE : psE.length = 1000) {tab : List CQ} {tol : Q}
    (ht : tabOKL ps tab tol = true) (heR : expOK (rhoL * 5) 60 = true) {h : Cx}
    (hρ : R.Le (norm h) (R.ofQ rhoL)) (hv : R.Le (vB b + h).re (R.ofQ 1)) (hN : R.Le (norm (vB b + h)) (R.ofQ wNk)) :
    R.Le (norm (IvC ch5 hc5 4 (vB b + h) + -evalP tab h)) (R.ofQ (E1L psE ps + tol)) := by
  have hT : Q.Le 0 (TBk rhoL eRL 60) :=
    Q.mul_nonneg (tm_nonneg 1 _) (Q.mul_nonneg (qpw_nonneg (by decide) _)
      (R.ofQ_le_reflect (R.le_trans (R.exp_nonneg _) (expEnc_spec heR).2)))
  have m := I_modelK hr hl psE hE hlE hρ (expEnc_spec heR).2 hv hN 60 hT
  have t := tab_closeL ht hρ
  exact R.le_of_eqv_of_le (norm_respects (tri_alg _ _ (PratK h 60 ps))) (normAddB m t)

/-- **The reflected term**: `‖I(½ − (w₀ + u)) − T̄(−u)‖ ≤ E₁ + tol`. -/
theorem I2_tabL {b : Q} {ps : List PD} (hr : runK b ps 0 = true) (hl : ps.length = 1000)
    {psE : List (Nat × Int)} (hE : runEk psE 0 = true) (hlE : psE.length = 1000) {tab : List CQ} {tol : Q}
    (ht : tabOKL ps tab tol = true) (heR : expOK (rhoL * 5) 60 = true) {u : Cx}
    (hρ : R.Le (norm (-conj u)) (R.ofQ rhoL)) (hv : R.Le (vB b + -conj u).re (R.ofQ 1))
    (hN : R.Le (norm (vB b + -conj u)) (R.ofQ wNk)) :
    R.Le (norm (IvC ch5 hc5 4 (hf + -(vB b + u)) + -evalP (tabR tab) u)) (R.ofQ (E1L psE ps + tol)) := by
  have m := I_tabL hr hl hE hlE ht heR hρ hv hN
  have eI : Eqv (IvC ch5 hc5 4 (hf + -(vB b + u))) (conj (IvC ch5 hc5 4 (vB b + -conj u))) :=
    eqv_trans (eqv_symm (cjcj_alg _)) (conj_resp (eqv_trans (cj_IvC ch5 hc5 4 _) (IvC_respects ch5 hc5 4 (cjw_alg b u))))
  have eP : Eqv (evalP (tabR tab) u) (conj (evalP tab (-conj u))) :=
    eqv_trans (eqv_symm (evalP_negArg _ u)) (eqv_trans (evalP_respects _ (eqv_symm (cjneg_alg u)))
      (eqv_symm (evalP_conj tab (-conj u))))
  exact R.le_of_eqv_of_le (R.eqv_trans (norm_respects (eqv_trans (add_respects eI (neg_respects eP)) (cjsub_alg _ _)))
    (norm_conj _)) m

/-! ## `Λ` on the disc -/

/-- `Q̂ = T + T̄(−·)`. -/
abbrev QhL (tab : List CQ) : List CQ := addP tab (tabR tab)

/-- `Λ(w) = I(w) + I(½ − w)` for `χ₅` (`ε = 1`). -/
theorem lamE_split (w : Cx) : Eqv (LamE 4 chi5v chi5_bd w) (IvC ch5 hc5 4 w + IvC ch5 hc5 4 (hf + -w)) :=
  add_respects (eqv_refl _) (eqv_trans (mul_respects eps_one_chi5' (eqv_refl _)) (one_mul_eqv _))

/-- **The model of `Λ` on a disc**: `‖Λ(w₀ + u) − Q̂(u)‖ ≤ 2(E₁ + tol)`. -/
theorem lam_model {b : Q} {ps : List PD} (hr : runK b ps 0 = true) (hl : ps.length = 1000)
    {psE : List (Nat × Int)} (hE : runEk psE 0 = true) (hlE : psE.length = 1000) {tab : List CQ} {tol : Q}
    (ht : tabOKL ps tab tol = true) (heR : expOK (rhoL * 5) 60 = true) {u : Cx}
    (hρ1 : R.Le (norm u) (R.ofQ rhoL)) (hv1 : R.Le (vB b + u).re (R.ofQ 1)) (hN1 : R.Le (norm (vB b + u)) (R.ofQ wNk))
    (hρ2 : R.Le (norm (-conj u)) (R.ofQ rhoL)) (hv2 : R.Le (vB b + -conj u).re (R.ofQ 1))
    (hN2 : R.Le (norm (vB b + -conj u)) (R.ofQ wNk)) :
    R.Le (norm (LamE 4 chi5v chi5_bd (vB b + u) + -evalP (QhL tab) u))
      (R.ofQ ((E1L psE ps + tol) + (E1L psE ps + tol))) := by
  have t1 := I_tabL hr hl hE hlE ht heR hρ1 hv1 hN1
  have t2 := I2_tabL hr hl hE hlE ht heR hρ2 hv2 hN2
  have e : Eqv (LamE 4 chi5v chi5_bd (vB b + u) + -evalP (QhL tab) u)
      ((IvC ch5 hc5 4 (vB b + u) + -evalP tab u) + (IvC ch5 hc5 4 (hf + -(vB b + u)) + -evalP (tabR tab) u)) :=
    eqv_trans (add_respects (lamE_split _) (neg_respects (evalP_add _ _ u))) (lzerr_alg _ _ _ _)
  exact R.le_of_eqv_of_le (norm_respects e) (normAddB t1 t2)

/-! ## Half-plane tiles -/

/-- The value and the tail bound of a shifted polynomial. -/
def cHead : List CQ → CQ
  | [] => qc0
  | c :: _ => c

def tailB (r : Q) : List CQ → Q
  | [] => 0
  | _ :: cs => r * bndP r cs

theorem near_head {r : Q} {v : Cx} (hv : R.Le (norm v) (R.ofQ r)) (hr : Q.Le 0 r) :
    ∀ p : List CQ, R.Le (norm (evalP p v + -cqc (cHead p))) (R.ofQ (tailB r p))
  | [] => by
    show R.Le (norm (ofR (R.ofQ 0) + -cq 0 0)) (R.ofQ 0)
    exact R.le_of_eqv_of_le (norm_respects (sub_self_zero _))
      (R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.le_refl _))))
  | c :: cs => by
    show R.Le (norm ((cqc c + v * evalP cs v) + -cqc c)) (R.ofQ (r * bndP r cs))
    exact R.le_of_eqv_of_le (norm_respects (spt_alg _ _)) (normMulB hv (evalP_bound hv cs))

theorem rotL_alg (P z C : Cx) : Eqv (P * z) (P * C + P * (z + -C)) :=
  CE.eqv [P, z, C] (e1 := .mul (.var 0) (.var 1))
    (e2 := .add (.mul (.var 0) (.var 2)) (.mul (.var 0) (.add (.var 1) (.neg (.var 2)))))
    (fun v => by cering) (fun v => by cering)

/-- **`Re((p + iq) z) ≥ Re((p + iq) c) − X`** when `‖z − c‖ ≤ X`, `|p| + |q| ≤ 1`. -/
theorem re_rot_low {p q : Q} (hpq : Q.Le (Q.abs p + Q.abs q) 1) {z : Cx} {c : CQ} {X : Q}
    (hX : R.Le (norm (z + -cqc c)) (R.ofQ X)) :
    R.Le (R.ofQ ((p * c.1 + -(q * c.2)) + -X)) (cq p q * z).re := by
  have hX0 : Q.Le 0 X := R.ofQ_le_reflect (R.le_trans (norm_nonneg _) hX)
  have hn : R.Le (norm (cq p q * (z + -cqc c))) (R.ofQ X) :=
    R.le_trans (normMulB (norm_cq p q) hX) (R.ofQ_le (Q.le_trans
      (Q.mul_le_mul (Q.add_nonneg (Q.abs_nonneg _) (Q.abs_nonneg _)) hpq hX0 (Q.le_refl X))
      (Q.le_of_eqv (by unfold Q.Eqv; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; ring))))
  have hre : R.Le (-R.ofQ X) (cq p q * (z + -cqc c)).re := by
    have h1 : R.Le (R.abs (cq p q * (z + -cqc c)).re) (R.ofQ X) := R.le_trans (abs_re_le _) hn
    generalize (cq p q * (z + -cqc c)).re = y at h1 ⊢
    exact R.le_trans (R.neg_le_neg h1) (R.le_trans (R.neg_le_neg (R.le_trans (R.le_abs_self' (-y))
      (R.le_of_eqv (R.abs_neg_eqv y)))) (R.le_of_eqv (RE.eqv [y] (e1 := .neg (.neg (.var 0))) (e2 := .var 0)
        fun v => by qrc)))
  have e := (rotL_alg (cq p q) z (cqc c)).1
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm e))
  show R.Le _ (R.ofQ p * R.ofQ c.1 + -(R.ofQ q * R.ofQ c.2) + (cq p q * (z + -cqc c)).re)
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const ((p * c.1 + -(q * c.2)) + -X))
    (e2 := .add (.add (.mul (.const p) (.const c.1)) (.neg (.mul (.const q) (.const c.2)))) (.neg (.const X)))
    fun _ => by qrc)) (R.add_le_add (R.le_refl _) hre)

/-- The side conditions of a tile `‖u − u₀‖ ≤ r` around the centre `w₀ = 1/4 + ib`. -/
def tileCtr (b : Q) (u0 : CQ) (r : Q) : Bool :=
  decide (Q.Le 0 r) && decide (Q.Le (qcNrm u0 + r) rhoL) && decide (Q.Le (Q.abs u0.1 + r) (invSucc 3 + invSucc 1)) &&
    decide (Q.Le (Q.abs (invSucc 3) + Q.abs b + (qcNrm u0 + r)) wNk)

/-- The tile's distance to the shifted value: `r B_r(Q̂'_{u₀}) + 2E`. -/
abbrev tileD (tab : List CQ) (u0 : CQ) (r Eb : Q) : Q := tailB r (shiftP u0 (QhL tab)) + (Eb + Eb)
abbrev tileC (tab : List CQ) (u0 : CQ) : CQ := cHead (shiftP u0 (QhL tab))

theorem abs_re_sub_le (u : Cx) (c : CQ) : R.Le (R.abs (u.re + -R.ofQ c.1)) (norm (u + -cqc c)) := abs_re_le _

/-- **The tile**: `‖Λ(w₀ + u) − c₀‖ ≤ r B_r(Q̂'_{u₀}) + 2E` on `‖u − u₀‖ ≤ r`. -/
theorem lam_tile {b : Q} {ps : List PD} (hr : runK b ps 0 = true) (hl : ps.length = 1000)
    {psE : List (Nat × Int)} (hE : runEk psE 0 = true) (hlE : psE.length = 1000) {tab : List CQ} {tol Eb : Q}
    (ht : tabOKL ps tab tol = true) (heR : expOK (rhoL * 5) 60 = true) (hEb : Q.Le (E1L psE ps + tol) Eb)
    {u0 : CQ} {r : Q} (hc : tileCtr b u0 r = true) {u : Cx} (hu : R.Le (norm (u + -cqc u0)) (R.ofQ r)) :
    R.Le (norm (LamE 4 chi5v chi5_bd (vB b + u) + -cqc (tileC tab u0))) (R.ofQ (tileD tab u0 r Eb)) := by
  unfold tileCtr at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hr0, hρ⟩, hre⟩, hw⟩ := hc
  have hU : R.Le (norm u) (R.ofQ (qcNrm u0 + r)) :=
    R.le_of_eqv_of_le (norm_respects (udec_alg u u0)) (normAddB (norm_cq _ _) hu)
  have hρ1 : R.Le (norm u) (R.ofQ rhoL) := R.le_trans hU (R.ofQ_le hρ)
  have hρ2 : R.Le (norm (-conj u)) (R.ofQ rhoL) := R.le_of_eqv_of_le (R.eqv_trans (norm_neg _) (norm_conj _)) hρ1
  have hure : R.Le (R.abs u.re) (R.ofQ (Q.abs u0.1 + r)) := by
    have a1 := R.le_trans (abs_re_sub_le u u0) hu
    have e : R.Eqv u.re (R.ofQ u0.1 + (u.re + -R.ofQ u0.1)) :=
      RE.eqv [u.re] (e1 := .var 0) (e2 := .add (.const u0.1) (.add (.var 0) (.neg (.const u0.1)))) fun v => by qrc
    exact R.le_trans (R.le_of_eqv (R.abs_respects e)) (R.le_trans (R.abs_add_le _ _)
      (R.le_trans (R.add_le_add (R.le_of_eqv (R.abs_ofQ_eqv _)) a1) (R.le_of_eqv (R.eqv_symm (ofQ_add' _ _)))))
  have hre' : R.Le (R.abs u.re) (R.ofQ (invSucc 3 + invSucc 1)) := R.le_trans hure (R.ofQ_le hre)
  have hv1 : R.Le (vB b + u).re (R.ofQ 1) := by
    show R.Le (R.ofQ (invSucc 3) + u.re) _
    refine R.le_trans (R.add_le_add (R.le_refl _) (R.le_trans (R.le_abs_self' _) hre')) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (invSucc 3)) (.const (invSucc 3 + invSucc 1))) (e2 := .const 1)
      fun _ => show Q.Eqv (invSucc 3 + (invSucc 3 + invSucc 1)) 1 by decide))
  have hv2 : R.Le (vB b + -conj u).re (R.ofQ 1) := by
    show R.Le (R.ofQ (invSucc 3) + -u.re) _
    refine R.le_trans (R.add_le_add (R.le_refl _) (R.le_trans (R.le_trans (R.le_abs_self' _)
      (R.le_of_eqv (R.abs_neg_eqv _))) hre')) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (invSucc 3)) (.const (invSucc 3 + invSucc 1))) (e2 := .const 1)
      fun _ => show Q.Eqv (invSucc 3 + (invSucc 3 + invSucc 1)) 1 by decide))
  have hVb : R.Le (norm (vB b)) (R.ofQ (Q.abs (invSucc 3) + Q.abs b)) := norm_cq _ _
  have hN1 : R.Le (norm (vB b + u)) (R.ofQ wNk) := R.le_trans (normAddB hVb hU) (R.ofQ_le hw)
  have hN2 : R.Le (norm (vB b + -conj u)) (R.ofQ wNk) :=
    R.le_trans (normAddB hVb (R.le_of_eqv_of_le (R.eqv_trans (norm_neg _) (norm_conj _)) hU)) (R.ofQ_le hw)
  have hm := lam_model hr hl hE hlE ht heR hρ1 hv1 hN1 hρ2 hv2 hN2
  have eQs : Eqv (evalP (QhL tab) u) (evalP (shiftP u0 (QhL tab)) (u + -cqc u0)) :=
    eqv_trans (evalP_respects _ (udec_alg u u0)) (eqv_symm (evalP_shift u0 _ _))
  have hn := near_head hu hr0 (shiftP u0 (QhL tab))
  have e : Eqv (LamE 4 chi5v chi5_bd (vB b + u) + -cqc (tileC tab u0))
      ((LamE 4 chi5v chi5_bd (vB b + u) + -evalP (QhL tab) u) +
        (evalP (shiftP u0 (QhL tab)) (u + -cqc u0) + -cqc (tileC tab u0))) :=
    eqv_trans (tri_alg _ _ (evalP (QhL tab) u)) (add_respects (eqv_refl _) (add_respects eQs (eqv_refl _)))
  refine R.le_of_eqv_of_le (norm_respects e) (R.le_trans (normAddB hm hn) (R.ofQ_le ?_))
  exact Q.le_of_le_of_eqv (Q.add_le_add (Q.add_le_add hEb hEb) (Q.le_refl _)) (Q.add_comm _ _)

/-- **The half-plane check** of a tile in the direction `p + iq`: `Re((p + iq) c₀) − D > 0`. -/
def htileOK (b : Q) (tab : List CQ) (Eb : Q) (pq : CQ) (u0 : CQ) (r : Q) : Bool :=
  tileCtr b u0 r && decide (Q.Le (Q.abs pq.1 + Q.abs pq.2) 1) &&
    decide (Q.Lt 0 ((pq.1 * (tileC tab u0).1 + -(pq.2 * (tileC tab u0).2)) + -tileD tab u0 r Eb))

/-- **A half-plane tile**: `Re((p + iq) Λ(w₀ + u)) ≥ Re((p + iq) c₀) − D` and `‖Λ(w₀ + u)‖ ≤ ‖c₀‖ + D` on
  `‖u − u₀‖ ≤ r`. -/
theorem lam_half {b : Q} {ps : List PD} (hr : runK b ps 0 = true) (hl : ps.length = 1000)
    {psE : List (Nat × Int)} (hE : runEk psE 0 = true) (hlE : psE.length = 1000) {tab : List CQ} {tol Eb : Q}
    (ht : tabOKL ps tab tol = true) (heR : expOK (rhoL * 5) 60 = true) (hEb : Q.Le (E1L psE ps + tol) Eb)
    {pq u0 : CQ} {r : Q} (hc : htileOK b tab Eb pq u0 r = true) {u : Cx} (hu : R.Le (norm (u + -cqc u0)) (R.ofQ r)) :
    R.Le (R.ofQ ((pq.1 * (tileC tab u0).1 + -(pq.2 * (tileC tab u0).2)) + -tileD tab u0 r Eb))
        (cq pq.1 pq.2 * LamE 4 chi5v chi5_bd (vB b + u)).re ∧
      R.Le (norm (LamE 4 chi5v chi5_bd (vB b + u))) (R.ofQ (qcNrm (tileC tab u0) + tileD tab u0 r Eb)) ∧
      Q.Lt 0 ((pq.1 * (tileC tab u0).1 + -(pq.2 * (tileC tab u0).2)) + -tileD tab u0 r Eb) := by
  unfold htileOK at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hc1, hpq⟩, hpos⟩ := hc
  have t := lam_tile hr hl hE hlE ht heR hEb hc1 hu
  refine ⟨re_rot_low hpq t, ?_, hpos⟩
  exact R.le_of_eqv_of_le (norm_respects (decomp_alg _ (tileC tab u0).1 (tileC tab u0).2))
    (R.le_trans (normAddB t (norm_cq _ _)) (R.le_of_eqv (R.ofQ_eqv (Q.add_comm _ _))))

end Cx

end TDLean.Constructive
