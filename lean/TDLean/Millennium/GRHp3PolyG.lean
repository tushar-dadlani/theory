/-
  TDLean.Millennium.GRHp3PolyG -- **GRH for `E_3`, counting, step 4: `Λ_3` as one explicit polynomial on a disc, and
  half-plane tiles** (choice-free).

  The analogue of `Cx.CxLamPoly` and `Cx.CxLamMom` (W1401, W1403) for `Λ_3(w) = I(w) + I(2 − w)` around a centre
  `w₀ = 1 + ib`, with the disc radius `ρ` and the degree `K` as parameters:
  * `P_b(h)` as a coefficient list (`pratCoefG`), read from stored rows of moment sums (`pratCoefTG`,
    `tabOK_of_rowsG`), and a rounded table `T` with `B_ρ(P_b − T) ≤ tol` (`tabOKG`), so
    `‖I(w₀ + h) − T(h)‖ ≤ E₁ + tol` (`I_tabG`);
  * `2 − (w₀ + u) = conj(w₀ − ū)` on the line, so `I(2 − w) = conj I(w₀ − ū)` is the conjugate table at `−u`
    (`I2_tabG`), and **`lam_modelG`**: `‖Λ_3(w₀ + u) − Q̂(u)‖ ≤ 2(E₁ + tol)` with `Q̂ = T + T̄(−·)`;
  * **`lam_halfG`**: half-plane tiles `Re((p + iq)Λ_3) ≥ m > 0` on `‖u − u₀‖ ≤ r`, `|Re u| ≤ 3/4`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.GRHp3ModelG

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false

/-! ## `P_b` as a coefficient list -/

/-- The stored moments of degree `k` as complex rationals. -/
abbrev mqG0 (k : Nat) (ps : List PD) : CQ := (momQG k (momSK k (fun p => p.2.1.1) ps), momQG k (momSK k (fun p => p.2.1.2) ps))
abbrev mqG1 (k : Nat) (ps : List PD) : CQ :=
  (momQG k (momSK k (fun p => p.2.2.1.1) ps), momQG k (momSK k (fun p => p.2.2.1.2) ps))
abbrev mqG2 (k : Nat) (ps : List PD) : CQ :=
  (momQG k (momSK k (fun p => p.2.2.2.1) ps), momQG k (momSK k (fun p => p.2.2.2.2) ps))

abbrev termPG (k : Nat) (ps : List PD) : List CQ :=
  zerosP k (cx3 (tm (mq 1) k) gW2 gW3 (mqG0 k ps) (mqG1 k ps) (mqG2 k ps))

/-- **The coefficient list of `P_b`.** -/
def pratCoefG (ps : List PD) : Nat → List CQ
  | 0 => termPG 0 ps
  | K + 1 => addP (pratCoefG ps K) (termPG (K + 1) ps)

theorem term_specG (k : Nat) (ps : List PD) (h : Cx) :
    Eqv (cfG (ecoef k) (pow h k) h (cqc (mqG0 k ps)) (cqc (mqG1 k ps)) (cqc (mqG2 k ps))) (evalP (termPG k ps) h) :=
  eqv_trans (cf3_alg _ _ _ _ _ _ _ _) (eqv_trans (mul_respects (eqv_refl _) (eqv_symm (cx3_spec _ _ _ _ _ _ h)))
    (eqv_symm (evalP_zeros _ h k)))

/-- **`P_b(h)` is the Horner value of its coefficient list.** -/
theorem prat_polyG (h : Cx) (ps : List PD) : ∀ K, Eqv (PratG h K ps) (evalP (pratCoefG ps K) h)
  | 0 => term_specG 0 ps h
  | K + 1 => eqv_trans (add_respects (prat_polyG h ps K) (term_specG (K + 1) ps h)) (eqv_symm (evalP_add _ _ h))

/-! ## The table, from stored rows of moment sums -/

/-- **The table check**: `B_ρ(P_b − T) ≤ tol`. -/
def tabOKG (ρ : Q) (K : Nat) (ps : List PD) (tab : List CQ) (tol : Q) : Bool :=
  decide (Q.Le (bndP ρ (addP (pratCoefG ps K) (negP tab))) tol)

theorem tab_closeG {ρ : Q} {K : Nat} {ps : List PD} {tab : List CQ} {tol : Q} (ht : tabOKG ρ K ps tab tol = true)
    {h : Cx} (hρ : R.Le (norm h) (R.ofQ ρ)) : R.Le (norm (PratG h K ps + -evalP tab h)) (R.ofQ tol) := by
  have ht' : Q.Le (bndP ρ (addP (pratCoefG ps K) (negP tab))) tol := by
    unfold tabOKG at ht; simpa only [decide_eq_true_eq] using ht
  have e : Eqv (PratG h K ps + -evalP tab h) (evalP (addP (pratCoefG ps K) (negP tab)) h) :=
    eqv_trans (add_respects (prat_polyG h ps K) (eqv_symm (evalP_neg tab h))) (eqv_symm (evalP_add _ _ h))
  exact R.le_of_eqv_of_le (norm_respects e) (R.le_trans (evalP_bound hρ _) (R.ofQ_le ht'))

abbrev mqTG0 (MT : List (List Int)) (k : Nat) : CQ := (momQG k (lmGR MT k 0), momQG k (lmGR MT k 1))
abbrev mqTG1 (MT : List (List Int)) (k : Nat) : CQ := (momQG k (lmGR MT k 2), momQG k (lmGR MT k 3))
abbrev mqTG2 (MT : List (List Int)) (k : Nat) : CQ := (momQG k (lmGR MT k 4), momQG k (lmGR MT k 5))

abbrev termPTG (k : Nat) (MT : List (List Int)) : List CQ :=
  zerosP k (cx3 (tm (mq 1) k) gW2 gW3 (mqTG0 MT k) (mqTG1 MT k) (mqTG2 MT k))

/-- **The coefficient list of `P_b` from a stored table.** -/
def pratCoefTG (MT : List (List Int)) : Nat → List CQ
  | 0 => termPTG 0 MT
  | K + 1 => addP (pratCoefTG MT K) (termPTG (K + 1) MT)

theorem termP_eqTG {ps : List PD} {MT : List (List Int)} {K : Nat} (h : lmRows ps 0 (K + 1) = MT) {k : Nat}
    (hk : k ≤ K) : termPG k ps = termPTG k MT := by
  have e : lmGet MT k = lmRow ps k := by rw [← h, lmRows_get ps (K + 1) 0 k (by omega), Nat.zero_add]
  simp only [termPG, termPTG, mqG0, mqG1, mqG2, mqTG0, mqTG1, mqTG2, lmGR, e, lmRow, lmGetI]

theorem pratCoef_eqTG {ps : List PD} {MT : List (List Int)} {K : Nat} (h : lmRows ps 0 (K + 1) = MT) :
    ∀ J, J ≤ K → pratCoefG ps J = pratCoefTG MT J
  | 0, _ => by simp only [pratCoefG, pratCoefTG, termP_eqTG h (Nat.zero_le _)]
  | J + 1, hJ => by
    simp only [pratCoefG, pratCoefTG, pratCoef_eqTG h J (by omega), termP_eqTG h hJ]

/-- The table check against a stored table of moment sums. -/
def tabOKTG (ρ : Q) (K : Nat) (MT : List (List Int)) (tab : List CQ) (tol : Q) : Bool :=
  decide (Q.Le (bndP ρ (addP (pratCoefTG MT K) (negP tab))) tol)

/-- **The table check of a run from its stored moment sums.** -/
theorem tabOK_of_rowsG {ρ : Q} {K : Nat} {ps : List PD} {MT : List (List Int)} {tab : List CQ} {tol : Q}
    (h : lmRows ps 0 (K + 1) = MT) (ht : tabOKTG ρ K MT tab tol = true) : tabOKG ρ K ps tab tol = true := by
  unfold tabOKG
  unfold tabOKTG at ht
  rw [pratCoef_eqTG h K (Nat.le_refl _)]
  exact ht

/-! ## The model of `Λ_3` on a disc -/

/-- `e^{5ρ} ≤ eRG ρ`. -/
abbrev eRG (ρ : Q) : Q := expHi (ρ * 5) 60

/-- **The model error `E₁`** of an error run and a value run. -/
abbrev EmG1G (psE : List (Nat × Int)) (ps : List PD) (ρ : Q) (K : Nat) : Q := EmG psE ps ρ (eRG ρ) K

theorem cjwG (b : Q) (u : Cx) : Eqv (conj (two + -(vG b + u))) (vG b + -conj u) :=
  ⟨RE.eqv [(u).re, (u).im]
      (e1 := (.add (.const (mq 2)) (.neg (.add (.const 1) (.var 0)))))
      (e2 := (.add (.const 1) (.neg (.var 0))))
      fun v => by qrcG,
    RE.eqv [(u).re, (u).im]
      (e1 := (.neg (.add (.const 0) (.neg (.add (.const b) (.var 1))))))
      (e2 := (.add (.const b) (.neg (.neg (.var 1)))))
      fun v => by qrcG⟩

section Tab

variable (c : Nat → Int) (hc : CBd c 6) (hct : ∀ k, k ≤ 95 → c (k + 1) = ct3 k)

include hct in
set_option maxRecDepth 20000 in
/-- **`‖I(w₀ + h) − T(h)‖ ≤ E₁ + tol`.** -/
theorem I_tabG {N b ρ : Q} {K : Nat} {ps : List PD} (hr : runKG b ps 0 = true) (hl : ps.length = 500)
    {psE : List (Nat × Int)} (hE : runE2G N psE 0 = true) (hlE : psE.length = 500) {tab : List CQ} {tol : Q}
    (ht : tabOKG ρ K ps tab tol = true) (heR : expOK (ρ * 5) 60 = true) {h : Cx}
    (hρ : R.Le (norm h) (R.ofQ ρ)) (hv : R.Le (vG b + h).re (R.ofQ 2)) (hN : R.Le (norm (vG b + h)) (R.ofQ N)) :
    R.Le (norm (IvCP 3 c hc (vG b + h) + -evalP tab h)) (R.ofQ (EmG1G psE ps ρ K + tol)) := by
  have hρ0 : Q.Le 0 ρ := R.ofQ_le_reflect (R.le_trans (norm_nonneg _) hρ)
  have hT : Q.Le 0 (TBk ρ (eRG ρ) K) :=
    Q.mul_nonneg (tm_nonneg 1 _) (Q.mul_nonneg (qpw_nonneg (Q.mul_nonneg hρ0 (by decide)) _)
      (R.ofQ_le_reflect (R.le_trans (R.exp_nonneg _) (expEnc_spec heR).2)))
  have m := I_modelG c hc hct hr hl psE hE hlE hρ (expEnc_spec heR).2 hv hN K hT
  have t := tab_closeG ht hρ
  exact R.le_of_eqv_of_le (norm_respects (tri_alg _ _ (PratG h K ps))) (normAddB m t)

include hct in
/-- **The reflected term**: `‖I(2 − (w₀ + u)) − T̄(−u)‖ ≤ E₁ + tol`. -/
theorem I2_tabG {N b ρ : Q} {K : Nat} {ps : List PD} (hr : runKG b ps 0 = true) (hl : ps.length = 500)
    {psE : List (Nat × Int)} (hE : runE2G N psE 0 = true) (hlE : psE.length = 500) {tab : List CQ} {tol : Q}
    (ht : tabOKG ρ K ps tab tol = true) (heR : expOK (ρ * 5) 60 = true) {u : Cx}
    (hρ : R.Le (norm (-conj u)) (R.ofQ ρ)) (hv : R.Le (vG b + -conj u).re (R.ofQ 2))
    (hN : R.Le (norm (vG b + -conj u)) (R.ofQ N)) :
    R.Le (norm (IvCP 3 c hc (two + -(vG b + u)) + -evalP (tabR tab) u)) (R.ofQ (EmG1G psE ps ρ K + tol)) := by
  have m := I_tabG c hc hct hr hl hE hlE ht heR hρ hv hN
  have eI : Eqv (IvCP 3 c hc (two + -(vG b + u))) (conj (IvCP 3 c hc (vG b + -conj u))) :=
    eqv_trans (eqv_symm (cjcj_alg _)) (conj_resp (eqv_trans (cj_IvCPG 3 c hc _) (IvCP_respects 3 c hc (cjwG b u))))
  have eP : Eqv (evalP (tabR tab) u) (conj (evalP tab (-conj u))) :=
    eqv_trans (eqv_symm (evalP_negArg _ u)) (eqv_trans (evalP_respects _ (eqv_symm (cjneg_alg u)))
      (eqv_symm (evalP_conj tab (-conj u))))
  exact R.le_of_eqv_of_le (R.eqv_trans (norm_respects (eqv_trans (add_respects eI (neg_respects eP)) (cjsub_alg _ _)))
    (norm_conj _)) m

/-- `Q̂ = T + T̄(−·)`. -/
abbrev QhG (tab : List CQ) : List CQ := addP tab (tabR tab)

/-- `Λ(w) = I(w) + I(2 − w)` (`ε = 1`). -/
theorem lamP_splitG (w : Cx) : Eqv (LamP 3 1 c hc w) (IvCP 3 c hc w + IvCP 3 c hc (two + -w)) :=
  add_respects (eqv_refl _) (one_mul_eqv _)

include hct in
/-- **The model of `Λ_3` on a disc**: `‖Λ(w₀ + u) − Q̂(u)‖ ≤ 2(E₁ + tol)`. -/
theorem lam_modelG {N b ρ : Q} {K : Nat} {ps : List PD} (hr : runKG b ps 0 = true) (hl : ps.length = 500)
    {psE : List (Nat × Int)} (hE : runE2G N psE 0 = true) (hlE : psE.length = 500) {tab : List CQ} {tol : Q}
    (ht : tabOKG ρ K ps tab tol = true) (heR : expOK (ρ * 5) 60 = true) {u : Cx}
    (hρ1 : R.Le (norm u) (R.ofQ ρ)) (hv1 : R.Le (vG b + u).re (R.ofQ 2)) (hN1 : R.Le (norm (vG b + u)) (R.ofQ N))
    (hρ2 : R.Le (norm (-conj u)) (R.ofQ ρ)) (hv2 : R.Le (vG b + -conj u).re (R.ofQ 2))
    (hN2 : R.Le (norm (vG b + -conj u)) (R.ofQ N)) :
    R.Le (norm (LamP 3 1 c hc (vG b + u) + -evalP (QhG tab) u))
      (R.ofQ ((EmG1G psE ps ρ K + tol) + (EmG1G psE ps ρ K + tol))) := by
  have t1 := I_tabG c hc hct hr hl hE hlE ht heR hρ1 hv1 hN1
  have t2 := I2_tabG c hc hct hr hl hE hlE ht heR hρ2 hv2 hN2
  have e : Eqv (LamP 3 1 c hc (vG b + u) + -evalP (QhG tab) u)
      ((IvCP 3 c hc (vG b + u) + -evalP tab u) + (IvCP 3 c hc (two + -(vG b + u)) + -evalP (tabR tab) u)) :=
    eqv_trans (add_respects (lamP_splitG c hc _) (neg_respects (evalP_add _ _ u))) (lzerr_alg _ _ _ _)
  exact R.le_of_eqv_of_le (norm_respects e) (normAddB t1 t2)

end Tab

/-! ## Half-plane tiles -/

/-- The side conditions of a tile `‖u − u₀‖ ≤ r` around the centre `w₀ = 1 + ib`. -/
def tileCtrG (N b ρ : Q) (u0 : CQ) (r : Q) : Bool :=
  decide (Q.Le 0 r) && decide (Q.Le (qcNrm u0 + r) ρ) && decide (Q.Le (Q.abs 1 + Q.abs b + (qcNrm u0 + r)) N)

/-- The tile's distance to the shifted value: `r B_r(Q̂'_{u₀}) + 2E`. -/
abbrev tileDG (tab : List CQ) (u0 : CQ) (r Eb : Q) : Q := tailB r (shiftP u0 (QhG tab)) + (Eb + Eb)
abbrev tileCG (tab : List CQ) (u0 : CQ) : CQ := cHead (shiftP u0 (QhG tab))

section Tiles

variable (c : Nat → Int) (hc : CBd c 6) (hct : ∀ k, k ≤ 95 → c (k + 1) = ct3 k)

include hct in
/-- **The tile**: `‖Λ(w₀ + u) − c₀‖ ≤ r B_r(Q̂'_{u₀}) + 2E` on `‖u − u₀‖ ≤ r`, `|Re u| ≤ 3/4`. -/
theorem lam_tileG {N b ρ : Q} {K : Nat} {ps : List PD} (hr : runKG b ps 0 = true) (hl : ps.length = 500)
    {psE : List (Nat × Int)} (hE : runE2G N psE 0 = true) (hlE : psE.length = 500) {tab : List CQ} {tol Eb : Q}
    (ht : tabOKG ρ K ps tab tol = true) (heR : expOK (ρ * 5) 60 = true) (hEb : Q.Le (EmG1G psE ps ρ K + tol) Eb)
    {u0 : CQ} {r : Q} (hc' : tileCtrG N b ρ u0 r = true) {u : Cx} (hu : R.Le (norm (u + -cqc u0)) (R.ofQ r))
    (hre' : R.Le (R.abs u.re) (R.ofQ (invSucc 3 + invSucc 1))) :
    R.Le (norm (LamP 3 1 c hc (vG b + u) + -cqc (tileCG tab u0))) (R.ofQ (tileDG tab u0 r Eb)) := by
  unfold tileCtrG at hc'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc'
  obtain ⟨⟨hr0, hρ⟩, hw⟩ := hc'
  have hU : R.Le (norm u) (R.ofQ (qcNrm u0 + r)) :=
    R.le_of_eqv_of_le (norm_respects (udec_alg u u0)) (normAddB (norm_cq _ _) hu)
  have hρ1 : R.Le (norm u) (R.ofQ ρ) := R.le_trans hU (R.ofQ_le hρ)
  have hρ2 : R.Le (norm (-conj u)) (R.ofQ ρ) := R.le_of_eqv_of_le (R.eqv_trans (norm_neg _) (norm_conj _)) hρ1
  have hv1 : R.Le (vG b + u).re (R.ofQ 2) := by
    show R.Le (R.ofQ 1 + u.re) _
    refine R.le_trans (R.add_le_add (R.le_refl _) (R.le_trans (R.le_abs_self' _) hre')) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const 1) (.const (invSucc 3 + invSucc 1))) (e2 := .const (1 + (invSucc 3 + invSucc 1)))
      fun _ => Q.eqv_refl _)) (R.ofQ_le (by decide)))
  have hv2 : R.Le (vG b + -conj u).re (R.ofQ 2) := by
    show R.Le (R.ofQ 1 + -u.re) _
    refine R.le_trans (R.add_le_add (R.le_refl _) (R.le_trans (R.le_trans (R.le_abs_self' _)
      (R.le_of_eqv (Constructive.R.abs_neg_eqv _))) hre')) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const 1) (.const (invSucc 3 + invSucc 1))) (e2 := .const (1 + (invSucc 3 + invSucc 1)))
      fun _ => Q.eqv_refl _)) (R.ofQ_le (by decide)))
  have hVb : R.Le (norm (vG b)) (R.ofQ (Q.abs 1 + Q.abs b)) := norm_cq _ _
  have hN1 : R.Le (norm (vG b + u)) (R.ofQ N) := R.le_trans (normAddB hVb hU) (R.ofQ_le hw)
  have hN2 : R.Le (norm (vG b + -conj u)) (R.ofQ N) :=
    R.le_trans (normAddB hVb (R.le_of_eqv_of_le (R.eqv_trans (norm_neg _) (norm_conj _)) hU)) (R.ofQ_le hw)
  have hm := lam_modelG c hc hct hr hl hE hlE ht heR hρ1 hv1 hN1 hρ2 hv2 hN2
  have eQs : Eqv (evalP (QhG tab) u) (evalP (shiftP u0 (QhG tab)) (u + -cqc u0)) :=
    eqv_trans (evalP_respects _ (udec_alg u u0)) (eqv_symm (evalP_shift u0 _ _))
  have hn := near_head hu hr0 (shiftP u0 (QhG tab))
  have e : Eqv (LamP 3 1 c hc (vG b + u) + -cqc (tileCG tab u0))
      ((LamP 3 1 c hc (vG b + u) + -evalP (QhG tab) u) +
        (evalP (shiftP u0 (QhG tab)) (u + -cqc u0) + -cqc (tileCG tab u0))) :=
    eqv_trans (tri_alg _ _ (evalP (QhG tab) u)) (add_respects (eqv_refl _) (add_respects eQs (eqv_refl _)))
  refine R.le_of_eqv_of_le (norm_respects e) (R.le_trans (normAddB hm hn) (R.ofQ_le ?_))
  exact Q.le_of_le_of_eqv (Q.add_le_add (Q.add_le_add hEb hEb) (Q.le_refl _)) (Q.add_comm _ _)

/-- **The half-plane check** of a tile in the direction `p + iq`: `Re((p + iq) c₀) − D > 0`. -/
def htileOKG (N b ρ : Q) (tab : List CQ) (Eb : Q) (pq : CQ) (u0 : CQ) (r : Q) : Bool :=
  tileCtrG N b ρ u0 r && decide (Q.Le (Q.abs pq.1 + Q.abs pq.2) 1) &&
    decide (Q.Lt 0 ((pq.1 * (tileCG tab u0).1 + -(pq.2 * (tileCG tab u0).2)) + -tileDG tab u0 r Eb))

include hct in
/-- **A half-plane tile**: `Re((p + iq) Λ(w₀ + u)) ≥ Re((p + iq) c₀) − D` and `‖Λ(w₀ + u)‖ ≤ ‖c₀‖ + D` on
  `‖u − u₀‖ ≤ r`. -/
theorem lam_halfG {N b ρ : Q} {K : Nat} {ps : List PD} (hr : runKG b ps 0 = true) (hl : ps.length = 500)
    {psE : List (Nat × Int)} (hE : runE2G N psE 0 = true) (hlE : psE.length = 500) {tab : List CQ} {tol Eb : Q}
    (ht : tabOKG ρ K ps tab tol = true) (heR : expOK (ρ * 5) 60 = true) (hEb : Q.Le (EmG1G psE ps ρ K + tol) Eb)
    {pq u0 : CQ} {r : Q} (hc' : htileOKG N b ρ tab Eb pq u0 r = true) {u : Cx}
    (hu : R.Le (norm (u + -cqc u0)) (R.ofQ r)) (hre : R.Le (R.abs u.re) (R.ofQ (invSucc 3 + invSucc 1))) :
    R.Le (R.ofQ ((pq.1 * (tileCG tab u0).1 + -(pq.2 * (tileCG tab u0).2)) + -tileDG tab u0 r Eb))
        (cq pq.1 pq.2 * LamP 3 1 c hc (vG b + u)).re ∧
      R.Le (norm (LamP 3 1 c hc (vG b + u))) (R.ofQ (qcNrm (tileCG tab u0) + tileDG tab u0 r Eb)) ∧
      Q.Lt 0 ((pq.1 * (tileCG tab u0).1 + -(pq.2 * (tileCG tab u0).2)) + -tileDG tab u0 r Eb) := by
  unfold htileOKG at hc'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc'
  obtain ⟨⟨hc1, hpq⟩, hpos⟩ := hc'
  have t := lam_tileG c hc hct hr hl hE hlE ht heR hEb hc1 hu hre
  refine ⟨re_rot_low hpq t, ?_, hpos⟩
  exact R.le_of_eqv_of_le (norm_respects (decomp_alg _ (tileCG tab u0).1 (tileCG tab u0).2))
    (R.le_trans (normAddB t (norm_cq _ _)) (R.le_of_eqv (R.ofQ_eqv (Q.add_comm _ _))))

end Tiles

end TDLean.Millennium.BSD.MCx
