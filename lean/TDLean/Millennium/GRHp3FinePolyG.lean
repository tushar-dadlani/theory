/-
  TDLean.Millennium.GRHp3FinePolyG -- **GRH for `E_3`, counting to height 9.4: the model of `Λ_3` on a disc and half-plane tiles** (choice-free).

  The construction of `GRHp3PolyG` on the 1000-piece grid of half-width `1/400` (`Cx.kMid`, `Cx.kEnd`), whose
  quadrature error is about 16 times smaller; every name carries the suffix `F` in place of `G`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.GRHp3FineModelG
import TDLean.Millennium.GRHp3PolyG

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false


/-! ## `P_b` as a coefficient list -/

/-- The stored moments of degree `k` as complex rationals. -/
abbrev mqG0F (k : Nat) (ps : List PD) : CQ := (momQF k (momSK k (fun p => p.2.1.1) ps), momQF k (momSK k (fun p => p.2.1.2) ps))
abbrev mqG1F (k : Nat) (ps : List PD) : CQ :=
  (momQF k (momSK k (fun p => p.2.2.1.1) ps), momQF k (momSK k (fun p => p.2.2.1.2) ps))
abbrev mqG2F (k : Nat) (ps : List PD) : CQ :=
  (momQF k (momSK k (fun p => p.2.2.2.1) ps), momQF k (momSK k (fun p => p.2.2.2.2) ps))

abbrev termPF (k : Nat) (ps : List PD) : List CQ :=
  zerosP k (cx3 (tm (mq 1) k) gW2F gW3F (mqG0F k ps) (mqG1F k ps) (mqG2F k ps))

/-- **The coefficient list of `P_b`.** -/
def pratCoefF (ps : List PD) : Nat → List CQ
  | 0 => termPF 0 ps
  | K + 1 => addP (pratCoefF ps K) (termPF (K + 1) ps)

theorem term_specF (k : Nat) (ps : List PD) (h : Cx) :
    Eqv (cfF (ecoef k) (pow h k) h (cqc (mqG0F k ps)) (cqc (mqG1F k ps)) (cqc (mqG2F k ps))) (evalP (termPF k ps) h) :=
  eqv_trans (cf3_alg _ _ _ _ _ _ _ _) (eqv_trans (mul_respects (eqv_refl _) (eqv_symm (cx3_spec _ _ _ _ _ _ h)))
    (eqv_symm (evalP_zeros _ h k)))

/-- **`P_b(h)` is the Horner value of its coefficient list.** -/
theorem prat_polyF (h : Cx) (ps : List PD) : ∀ K, Eqv (PratF h K ps) (evalP (pratCoefF ps K) h)
  | 0 => term_specF 0 ps h
  | K + 1 => eqv_trans (add_respects (prat_polyF h ps K) (term_specF (K + 1) ps h)) (eqv_symm (evalP_add _ _ h))

/-! ## The table, from stored rows of moment sums -/

/-- **The table check**: `B_ρ(P_b − T) ≤ tol`. -/
def tabOKF (ρ : Q) (K : Nat) (ps : List PD) (tab : List CQ) (tol : Q) : Bool :=
  decide (Q.Le (bndP ρ (addP (pratCoefF ps K) (negP tab))) tol)

theorem tab_closeF {ρ : Q} {K : Nat} {ps : List PD} {tab : List CQ} {tol : Q} (ht : tabOKF ρ K ps tab tol = true)
    {h : Cx} (hρ : R.Le (norm h) (R.ofQ ρ)) : R.Le (norm (PratF h K ps + -evalP tab h)) (R.ofQ tol) := by
  have ht' : Q.Le (bndP ρ (addP (pratCoefF ps K) (negP tab))) tol := by
    unfold tabOKF at ht; simpa only [decide_eq_true_eq] using ht
  have e : Eqv (PratF h K ps + -evalP tab h) (evalP (addP (pratCoefF ps K) (negP tab)) h) :=
    eqv_trans (add_respects (prat_polyF h ps K) (eqv_symm (evalP_neg tab h))) (eqv_symm (evalP_add _ _ h))
  exact R.le_of_eqv_of_le (norm_respects e) (R.le_trans (evalP_bound hρ _) (R.ofQ_le ht'))

abbrev mqTG0F (MT : List (List Int)) (k : Nat) : CQ := (momQF k (lmGR MT k 0), momQF k (lmGR MT k 1))
abbrev mqTG1F (MT : List (List Int)) (k : Nat) : CQ := (momQF k (lmGR MT k 2), momQF k (lmGR MT k 3))
abbrev mqTG2F (MT : List (List Int)) (k : Nat) : CQ := (momQF k (lmGR MT k 4), momQF k (lmGR MT k 5))

abbrev termPTF (k : Nat) (MT : List (List Int)) : List CQ :=
  zerosP k (cx3 (tm (mq 1) k) gW2F gW3F (mqTG0F MT k) (mqTG1F MT k) (mqTG2F MT k))

/-- **The coefficient list of `P_b` from a stored table.** -/
def pratCoefTF (MT : List (List Int)) : Nat → List CQ
  | 0 => termPTF 0 MT
  | K + 1 => addP (pratCoefTF MT K) (termPTF (K + 1) MT)

theorem termP_eqTF {ps : List PD} {MT : List (List Int)} {K : Nat} (h : lmRows ps 0 (K + 1) = MT) {k : Nat}
    (hk : k ≤ K) : termPF k ps = termPTF k MT := by
  have e : lmGet MT k = lmRow ps k := by rw [← h, lmRows_get ps (K + 1) 0 k (by omega), Nat.zero_add]
  simp only [termPF, termPTF, mqG0F, mqG1F, mqG2F, mqTG0F, mqTG1F, mqTG2F, lmGR, e, lmRow, lmGetI]

theorem pratCoef_eqTF {ps : List PD} {MT : List (List Int)} {K : Nat} (h : lmRows ps 0 (K + 1) = MT) :
    ∀ J, J ≤ K → pratCoefF ps J = pratCoefTF MT J
  | 0, _ => by simp only [pratCoefF, pratCoefTF, termP_eqTF h (Nat.zero_le _)]
  | J + 1, hJ => by
    simp only [pratCoefF, pratCoefTF, pratCoef_eqTF h J (by omega), termP_eqTF h hJ]

/-- The table check against a stored table of moment sums. -/
def tabOKTF (ρ : Q) (K : Nat) (MT : List (List Int)) (tab : List CQ) (tol : Q) : Bool :=
  decide (Q.Le (bndP ρ (addP (pratCoefTF MT K) (negP tab))) tol)

/-- **The table check of a run from its stored moment sums.** -/
theorem tabOK_of_rowsF {ρ : Q} {K : Nat} {ps : List PD} {MT : List (List Int)} {tab : List CQ} {tol : Q}
    (h : lmRows ps 0 (K + 1) = MT) (ht : tabOKTF ρ K MT tab tol = true) : tabOKF ρ K ps tab tol = true := by
  unfold tabOKF
  unfold tabOKTF at ht
  rw [pratCoef_eqTF h K (Nat.le_refl _)]
  exact ht

/-! ## The model of `Λ_3` on a disc -/

/-- `e^{5ρ} ≤ eRF ρ`. -/
abbrev eRF (ρ : Q) : Q := expHi (ρ * 5) 60

/-- **The model error `E₁`** of an error run and a value run. -/
abbrev EmG1F (psE : List (Nat × Int)) (ps : List PD) (ρ : Q) (K : Nat) : Q := EmF psE ps ρ (eRF ρ) K

theorem cjwF (b : Q) (u : Cx) : Eqv (conj (two + -(vG b + u))) (vG b + -conj u) :=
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
theorem I_tabF {N b ρ : Q} {K : Nat} {ps : List PD} (hr : runKF b ps 0 = true) (hl : ps.length = 1000)
    {psE : List (Nat × Int)} (hE : runE2F N psE 0 = true) (hlE : psE.length = 1000) {tab : List CQ} {tol : Q}
    (ht : tabOKF ρ K ps tab tol = true) (heR : expOK (ρ * 5) 60 = true) {h : Cx}
    (hρ : R.Le (norm h) (R.ofQ ρ)) (hv : R.Le (vG b + h).re (R.ofQ 2)) (hN : R.Le (norm (vG b + h)) (R.ofQ N)) :
    R.Le (norm (IvCP 3 c hc (vG b + h) + -evalP tab h)) (R.ofQ (EmG1F psE ps ρ K + tol)) := by
  have hρ0 : Q.Le 0 ρ := R.ofQ_le_reflect (R.le_trans (norm_nonneg _) hρ)
  have hT : Q.Le 0 (TBk ρ (eRF ρ) K) :=
    Q.mul_nonneg (tm_nonneg 1 _) (Q.mul_nonneg (qpw_nonneg (Q.mul_nonneg hρ0 (by decide)) _)
      (R.ofQ_le_reflect (R.le_trans (R.exp_nonneg _) (expEnc_spec heR).2)))
  have m := I_modelF c hc hct hr hl psE hE hlE hρ (expEnc_spec heR).2 hv hN K hT
  have t := tab_closeF ht hρ
  exact R.le_of_eqv_of_le (norm_respects (tri_alg _ _ (PratF h K ps))) (normAddB m t)

include hct in
/-- **The reflected term**: `‖I(2 − (w₀ + u)) − T̄(−u)‖ ≤ E₁ + tol`. -/
theorem I2_tabF {N b ρ : Q} {K : Nat} {ps : List PD} (hr : runKF b ps 0 = true) (hl : ps.length = 1000)
    {psE : List (Nat × Int)} (hE : runE2F N psE 0 = true) (hlE : psE.length = 1000) {tab : List CQ} {tol : Q}
    (ht : tabOKF ρ K ps tab tol = true) (heR : expOK (ρ * 5) 60 = true) {u : Cx}
    (hρ : R.Le (norm (-conj u)) (R.ofQ ρ)) (hv : R.Le (vG b + -conj u).re (R.ofQ 2))
    (hN : R.Le (norm (vG b + -conj u)) (R.ofQ N)) :
    R.Le (norm (IvCP 3 c hc (two + -(vG b + u)) + -evalP (tabR tab) u)) (R.ofQ (EmG1F psE ps ρ K + tol)) := by
  have m := I_tabF c hc hct hr hl hE hlE ht heR hρ hv hN
  have eI : Eqv (IvCP 3 c hc (two + -(vG b + u))) (conj (IvCP 3 c hc (vG b + -conj u))) :=
    eqv_trans (eqv_symm (cjcj_alg _)) (conj_resp (eqv_trans (cj_IvCPG 3 c hc _) (IvCP_respects 3 c hc (cjwF b u))))
  have eP : Eqv (evalP (tabR tab) u) (conj (evalP tab (-conj u))) :=
    eqv_trans (eqv_symm (evalP_negArg _ u)) (eqv_trans (evalP_respects _ (eqv_symm (cjneg_alg u)))
      (eqv_symm (evalP_conj tab (-conj u))))
  exact R.le_of_eqv_of_le (R.eqv_trans (norm_respects (eqv_trans (add_respects eI (neg_respects eP)) (cjsub_alg _ _)))
    (norm_conj _)) m

/-- `Q̂ = T + T̄(−·)`. -/
abbrev QhF (tab : List CQ) : List CQ := addP tab (tabR tab)

/-- `Λ(w) = I(w) + I(2 − w)` (`ε = 1`). -/
theorem lamP_splitF (w : Cx) : Eqv (LamP 3 1 c hc w) (IvCP 3 c hc w + IvCP 3 c hc (two + -w)) :=
  add_respects (eqv_refl _) (one_mul_eqv _)

include hct in
/-- **The model of `Λ_3` on a disc**: `‖Λ(w₀ + u) − Q̂(u)‖ ≤ 2(E₁ + tol)`. -/
theorem lam_modelF {N b ρ : Q} {K : Nat} {ps : List PD} (hr : runKF b ps 0 = true) (hl : ps.length = 1000)
    {psE : List (Nat × Int)} (hE : runE2F N psE 0 = true) (hlE : psE.length = 1000) {tab : List CQ} {tol : Q}
    (ht : tabOKF ρ K ps tab tol = true) (heR : expOK (ρ * 5) 60 = true) {u : Cx}
    (hρ1 : R.Le (norm u) (R.ofQ ρ)) (hv1 : R.Le (vG b + u).re (R.ofQ 2)) (hN1 : R.Le (norm (vG b + u)) (R.ofQ N))
    (hρ2 : R.Le (norm (-conj u)) (R.ofQ ρ)) (hv2 : R.Le (vG b + -conj u).re (R.ofQ 2))
    (hN2 : R.Le (norm (vG b + -conj u)) (R.ofQ N)) :
    R.Le (norm (LamP 3 1 c hc (vG b + u) + -evalP (QhF tab) u))
      (R.ofQ ((EmG1F psE ps ρ K + tol) + (EmG1F psE ps ρ K + tol))) := by
  have t1 := I_tabF c hc hct hr hl hE hlE ht heR hρ1 hv1 hN1
  have t2 := I2_tabF c hc hct hr hl hE hlE ht heR hρ2 hv2 hN2
  have e : Eqv (LamP 3 1 c hc (vG b + u) + -evalP (QhF tab) u)
      ((IvCP 3 c hc (vG b + u) + -evalP tab u) + (IvCP 3 c hc (two + -(vG b + u)) + -evalP (tabR tab) u)) :=
    eqv_trans (add_respects (lamP_splitF c hc _) (neg_respects (evalP_add _ _ u))) (lzerr_alg _ _ _ _)
  exact R.le_of_eqv_of_le (norm_respects e) (normAddB t1 t2)

end Tab

/-! ## Half-plane tiles -/

/-- The side conditions of a tile `‖u − u₀‖ ≤ r` around the centre `w₀ = 1 + ib`. -/
def tileCtrF (N b ρ : Q) (u0 : CQ) (r : Q) : Bool :=
  decide (Q.Le 0 r) && decide (Q.Le (qcNrm u0 + r) ρ) && decide (Q.Le (Q.abs 1 + Q.abs b + (qcNrm u0 + r)) N)

/-- The tile's distance to the shifted value: `r B_r(Q̂'_{u₀}) + 2E`. -/
abbrev tileDF (tab : List CQ) (u0 : CQ) (r Eb : Q) : Q := tailB r (shiftP u0 (QhF tab)) + (Eb + Eb)
abbrev tileCF (tab : List CQ) (u0 : CQ) : CQ := cHead (shiftP u0 (QhF tab))

section Tiles

variable (c : Nat → Int) (hc : CBd c 6) (hct : ∀ k, k ≤ 95 → c (k + 1) = ct3 k)

include hct in
/-- **The tile**: `‖Λ(w₀ + u) − c₀‖ ≤ r B_r(Q̂'_{u₀}) + 2E` on `‖u − u₀‖ ≤ r`, `|Re u| ≤ 3/4`. -/
theorem lam_tileF {N b ρ : Q} {K : Nat} {ps : List PD} (hr : runKF b ps 0 = true) (hl : ps.length = 1000)
    {psE : List (Nat × Int)} (hE : runE2F N psE 0 = true) (hlE : psE.length = 1000) {tab : List CQ} {tol Eb : Q}
    (ht : tabOKF ρ K ps tab tol = true) (heR : expOK (ρ * 5) 60 = true) (hEb : Q.Le (EmG1F psE ps ρ K + tol) Eb)
    {u0 : CQ} {r : Q} (hc' : tileCtrF N b ρ u0 r = true) {u : Cx} (hu : R.Le (norm (u + -cqc u0)) (R.ofQ r))
    (hre' : R.Le (R.abs u.re) (R.ofQ (invSucc 3 + invSucc 1))) :
    R.Le (norm (LamP 3 1 c hc (vG b + u) + -cqc (tileCF tab u0))) (R.ofQ (tileDF tab u0 r Eb)) := by
  unfold tileCtrF at hc'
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
  have hm := lam_modelF c hc hct hr hl hE hlE ht heR hρ1 hv1 hN1 hρ2 hv2 hN2
  have eQs : Eqv (evalP (QhF tab) u) (evalP (shiftP u0 (QhF tab)) (u + -cqc u0)) :=
    eqv_trans (evalP_respects _ (udec_alg u u0)) (eqv_symm (evalP_shift u0 _ _))
  have hn := near_head hu hr0 (shiftP u0 (QhF tab))
  have e : Eqv (LamP 3 1 c hc (vG b + u) + -cqc (tileCF tab u0))
      ((LamP 3 1 c hc (vG b + u) + -evalP (QhF tab) u) +
        (evalP (shiftP u0 (QhF tab)) (u + -cqc u0) + -cqc (tileCF tab u0))) :=
    eqv_trans (tri_alg _ _ (evalP (QhF tab) u)) (add_respects (eqv_refl _) (add_respects eQs (eqv_refl _)))
  refine R.le_of_eqv_of_le (norm_respects e) (R.le_trans (normAddB hm hn) (R.ofQ_le ?_))
  exact Q.le_of_le_of_eqv (Q.add_le_add (Q.add_le_add hEb hEb) (Q.le_refl _)) (Q.add_comm _ _)

/-- **The half-plane check** of a tile in the direction `p + iq`: `Re((p + iq) c₀) − D > 0`. -/
def htileOKF (N b ρ : Q) (tab : List CQ) (Eb : Q) (pq : CQ) (u0 : CQ) (r : Q) : Bool :=
  tileCtrF N b ρ u0 r && decide (Q.Le (Q.abs pq.1 + Q.abs pq.2) 1) &&
    decide (Q.Lt 0 ((pq.1 * (tileCF tab u0).1 + -(pq.2 * (tileCF tab u0).2)) + -tileDF tab u0 r Eb))

include hct in
/-- **A half-plane tile**: `Re((p + iq) Λ(w₀ + u)) ≥ Re((p + iq) c₀) − D` and `‖Λ(w₀ + u)‖ ≤ ‖c₀‖ + D` on
  `‖u − u₀‖ ≤ r`. -/
theorem lam_halfF {N b ρ : Q} {K : Nat} {ps : List PD} (hr : runKF b ps 0 = true) (hl : ps.length = 1000)
    {psE : List (Nat × Int)} (hE : runE2F N psE 0 = true) (hlE : psE.length = 1000) {tab : List CQ} {tol Eb : Q}
    (ht : tabOKF ρ K ps tab tol = true) (heR : expOK (ρ * 5) 60 = true) (hEb : Q.Le (EmG1F psE ps ρ K + tol) Eb)
    {pq u0 : CQ} {r : Q} (hc' : htileOKF N b ρ tab Eb pq u0 r = true) {u : Cx}
    (hu : R.Le (norm (u + -cqc u0)) (R.ofQ r)) (hre : R.Le (R.abs u.re) (R.ofQ (invSucc 3 + invSucc 1))) :
    R.Le (R.ofQ ((pq.1 * (tileCF tab u0).1 + -(pq.2 * (tileCF tab u0).2)) + -tileDF tab u0 r Eb))
        (cq pq.1 pq.2 * LamP 3 1 c hc (vG b + u)).re ∧
      R.Le (norm (LamP 3 1 c hc (vG b + u))) (R.ofQ (qcNrm (tileCF tab u0) + tileDF tab u0 r Eb)) ∧
      Q.Lt 0 ((pq.1 * (tileCF tab u0).1 + -(pq.2 * (tileCF tab u0).2)) + -tileDF tab u0 r Eb) := by
  unfold htileOKF at hc'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc'
  obtain ⟨⟨hc1, hpq⟩, hpos⟩ := hc'
  have t := lam_tileF c hc hct hr hl hE hlE ht heR hEb hc1 hu hre
  refine ⟨re_rot_low hpq t, ?_, hpos⟩
  exact R.le_of_eqv_of_le (norm_respects (decomp_alg _ (tileCF tab u0).1 (tileCF tab u0).2))
    (R.le_trans (normAddB t (norm_cq _ _)) (R.le_of_eqv (R.ofQ_eqv (Q.add_comm _ _))))

end Tiles

end TDLean.Millennium.BSD.MCx
