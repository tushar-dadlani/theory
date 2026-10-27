/-
  TDLean.Constructive.CxWire2 -- **F5 (Selberg): the window sums against Plancherel**.

  If the window integrals are the averaged transforms at the grid points, `J_i = ∫k(u)e^{iut_i/2}du`, then grid sum, sub-interval
  and `Cx.planch_simple` give **`δ·Σ_i|J_i|² ≤ 2e(408e^{1/4}+1)(∫|k|² + ε) + 4Aε² + (K′+1)δ/(κ+1)`** (`Cx.P_bound`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPlanchS

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem IkP_resp (k : R → Cx) {M : Nat} {ωk : Nat → Nat} (hk : UCI k M ωk) {Bk : Nat}
    (hBk : ∀ u, R.Le (norm (k u)) (R.ofQ (mq Bk))) (S : Nat) (hS : S ≤ M) {t t' : R} (h : R.Eqv t t') :
    Eqv (IkP k hk hBk S hS t) (IkP k hk hBk S hS t') :=
  intI_congr _ _ _ _ _ _ fun u => mul_respects (eqv_refl _) (phH_resp2 u (R.clampQ_respects _ _ h))

/-- **The window sums against Plancherel.** -/
theorem P_bound (k : R → Cx) {M : Nat} {ωk : Nat → Nat} (hk : UCI k M ωk) {Bk : Nat}
    (hBk : ∀ u, R.Le (norm (k u)) (R.ofQ (mq Bk))) {A S q P Nn : Nat} (hA : 1 ≤ A) (hS : 1 ≤ S) (hP : 1 ≤ P) (hSM : S ≤ M)
    (hq1 : 1 ≤ q) (hAq : A ≤ q + 1) (hq : 512 * E1 * S ≤ (q + 1) * (q + 1)) (hNn : Nn + 1 = S * A * P) (hNM : q * A + A ≤ M)
    (Kq : Nat) (hmesh : Q.Le (Q.abs (R.step (-mq S) (mq S) Nn)) (invSucc (ωFkP M Bk ωk (2 * Kq + 1))))
    (hmesh2 : Q.Le (Q.abs (R.step (-mq S) (mq S) Nn)) (invSucc ((fun m => ωk (Bk * (2 * m + 1 + 1)) + ωk (Bk * (2 * m + 1 + 1))) (2 * Kq + 1))))
    {T0 δ : Q} (hδ : Q.Lt 0 δ) {K' Jm : Nat} (hK : K' ≤ Jm) (hT0 : Q.Lt (-mq A) T0) (hT1 : Q.Lt (T0 + mq (K' + 1) * δ) (mq A))
    (kk : Nat) (hmt : Q.Le δ (invSucc ((fun m => (fun m' => ωFkP M Bk ωk (4 * (M + 1) * (m' + 1))) (8 * Bk * S * (2 * m + 1 + 1)) +
        (fun m' => ωFkP M Bk ωk (4 * (M + 1) * (m' + 1))) (8 * Bk * S * (2 * m + 1 + 1))) (2 * kk + 1))))
    (J : Nat → Cx) (hJ : ∀ i, i ≤ K' → Eqv (J i) (IkP k hk hBk S hSM (R.ofQ (tgc T0 δ Jm i)))) :
    R.Le (R.sumR (fun i => (J i * conj (J i)).re) K' * R.ofQ δ)
      ((R.ofQ (mq 2) * R.exp (R.ofQ 1)) * ((R.ofQ (mq 408) * R.exp (R.ofQ (invSucc 3)) + R.ofQ 1) *
        ((intI (fun u => k u * conj (k u)) (kk_uci k hk hBk) (negmq_abs_le' hSM) (mq_abs_le' hSM)).re + epsRS S Kq)) +
        (R.ofQ (mq 2) * (epsRS S Kq * epsRS S Kq)) * R.ofQ (mq A + -(-mq A)) + R.ofQ (invSucc kk * (mq (K' + 1) * δ))) := by
  have hAM : A ≤ M := by have := Nat.mul_le_mul_right A hq1; omega
  have hf := I2_uci k hk hBk S hSM A hAM
  have hfe : ∀ x y, R.Eqv x y → Eqv (IkP k hk hBk S hSM x * conj (IkP k hk hBk S hSM x))
      (IkP k hk hBk S hSM y * conj (IkP k hk hBk S hSM y)) := fun x y h => mulconj_resp (IkP_resp k hk hBk S hSM h)
  have hδ0 := Q.le_of_lt hδ
  have hstep : Q.Le 0 (mq (K' + 1) * δ) := Q.mul_nonneg (ofInt_nonneg _) hδ0
  have hm0 : Q.Lt 0 (mq (K' + 1)) := by
    unfold Q.Lt mq ofInt; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega
  have hT1' : Q.Lt T0 (T0 + mq (K' + 1) * δ) := Q.lt_add_of_pos (qmul_posL hm0 hδ)
  have hnA : Q.Le (Q.abs (-mq A)) (mq A) := negmq_abs_le A
  have hpA : Q.Le (Q.abs (mq A)) (mq A) := mq_abs_le A
  have ha : Q.Le (Q.abs T0) (mq A) := Q.abs_le_between hnA hpA (Q.le_of_lt hT0) (Q.le_trans (Q.le_of_lt hT1') (Q.le_of_lt hT1))
  have hb : Q.Le (Q.abs (T0 + mq (K' + 1) * δ)) (mq A) := Q.abs_le_between hnA hpA (Q.le_trans (Q.le_of_lt hT0) (Q.le_of_lt hT1'))
    (Q.le_of_lt hT1)
  have rs := rs_grid hf hfe hδ0 hK ha hb kk hmt
  have hsub := intI_sub_le hf hfe hA hnA ha hb hpA hT0 hT1' hT1 (fun y _ _ => mulconj_nonneg _)
  have pl := planch_simple k hk hBk hA hS hP hSM hq1 hAq hq hNn hNM Kq hmesh hmesh2
  refine R.le_trans (R.mul_le_mul_nonneg (R.le_of_eqv (R.sumR_congr fun i hi => (mulconj_resp (hJ i hi)).1)) (R.ofQ_le hδ0))
    (R.le_trans rs (R.add_le_add (R.le_trans hsub pl) (R.le_refl _)))

/-- **The second moment of `g` against Plancherel**, when `g` is the transform of `k` on `[p, q] ⊂ (−A, A)`. -/
theorem Q2_bound (k : R → Cx) {M : Nat} {ωk : Nat → Nat} (hk : UCI k M ωk) {Bk : Nat}
    (hBk : ∀ u, R.Le (norm (k u)) (R.ofQ (mq Bk))) {A S q P Nn : Nat} (hA : 1 ≤ A) (hS : 1 ≤ S) (hP : 1 ≤ P) (hSM : S ≤ M)
    (hq1 : 1 ≤ q) (hAq : A ≤ q + 1) (hq : 512 * E1 * S ≤ (q + 1) * (q + 1)) (hNn : Nn + 1 = S * A * P) (hNM : q * A + A ≤ M)
    (Kq : Nat) (hmesh : Q.Le (Q.abs (R.step (-mq S) (mq S) Nn)) (invSucc (ωFkP M Bk ωk (2 * Kq + 1))))
    (hmesh2 : Q.Le (Q.abs (R.step (-mq S) (mq S) Nn)) (invSucc ((fun m => ωk (Bk * (2 * m + 1 + 1)) + ωk (Bk * (2 * m + 1 + 1))) (2 * Kq + 1))))
    (g : R → Cx) {M' : Nat} {ω2 : Nat → Nat} (h2 : UCI (fun t => g t * conj (g t)) M' ω2) {a b : Q}
    (ha : Q.Le (Q.abs a) (mq M')) (hb : Q.Le (Q.abs b) (mq M')) (hab : Q.Le a b) (hlo : Q.Lt (-mq A) a) (hhi : Q.Lt b (mq A))
    (hab' : Q.Lt a b) (hg : ∀ x : Q, Q.Le a x → Q.Le x b → Eqv (g (R.ofQ x)) (IkP k hk hBk S hSM (R.ofQ x))) :
    R.Le (intI _ h2 ha hb).re
      ((R.ofQ (mq 2) * R.exp (R.ofQ 1)) * ((R.ofQ (mq 408) * R.exp (R.ofQ (invSucc 3)) + R.ofQ 1) *
        ((intI (fun u => k u * conj (k u)) (kk_uci k hk hBk) (negmq_abs_le' hSM) (mq_abs_le' hSM)).re + epsRS S Kq)) +
        (R.ofQ (mq 2) * (epsRS S Kq * epsRS S Kq)) * R.ofQ (mq A + -(-mq A))) := by
  have hAM : A ≤ M := by have := Nat.mul_le_mul_right A hq1; omega
  have hf := I2_uci k hk hBk S hSM A hAM
  have hfe : ∀ x y, R.Eqv x y → Eqv (IkP k hk hBk S hSM x * conj (IkP k hk hBk S hSM x))
      (IkP k hk hBk S hSM y * conj (IkP k hk hBk S hSM y)) := fun x y h => mulconj_resp (IkP_resp k hk hBk S hSM h)
  have hnA : Q.Le (Q.abs (-mq A)) (mq A) := negmq_abs_le A
  have hpA : Q.Le (Q.abs (mq A)) (mq A) := mq_abs_le A
  have ha' : Q.Le (Q.abs a) (mq A) := Q.abs_le_between hnA hpA (Q.le_of_lt hlo) (Q.le_trans hab (Q.le_of_lt hhi))
  have hb' : Q.Le (Q.abs b) (mq A) := Q.abs_le_between hnA hpA (Q.le_trans (Q.le_of_lt hlo) hab) (Q.le_of_lt hhi)
  have ec := intI_congr_on h2 hf ha hb ha' hb' hab fun x h1 h3 => mulconj_resp (hg x h1 h3)
  have hsub := intI_sub_le hf hfe hA hnA ha' hb' hpA hlo hab' hhi (fun y _ _ => mulconj_nonneg _)
  exact R.le_trans (R.le_of_eqv ec.1) (R.le_trans hsub (planch_simple k hk hBk hA hS hP hSM hq1 hAq hq hNn hNM Kq hmesh hmesh2))

/-- Shifts with clamped indices. -/
abbrev θN (θ : Nat → Nat → R) (N a b : Nat) : R := θ (min a N) (min b N)

theorem θN_bd {θ : Nat → Nat → R} {N Rb : Nat} (hθ : ∀ a b, a ≤ N → b ≤ N → R.Le (R.abs (θ a b)) (R.ofQ (mq Rb))) :
    ∀ a b, R.Le (R.abs (θN θ N a b)) (R.ofQ (mq Rb)) := fun a b => hθ _ _ (Nat.min_le_right a N) (Nat.min_le_right b N)

theorem θN_eq (θ : Nat → Nat → R) {N a b : Nat} (ha : a ≤ N) (hb : b ≤ N) : θN θ N a b = θ a b := by
  simp only [θN, Nat.min_eq_left ha, Nat.min_eq_left hb]

section SumR
variable (A : Nat) {C0 : Nat} {y0 : Q} (hy0 : Q.Le 0 y0)
  (hcos : ∀ y : R, R.Le (R.ofQ (-y0)) y → R.Le y (R.ofQ y0) → R.Le (R.ofQ (invSucc C0)) (R.cos y))
  (hy : Q.Le y0 2) {ωH : Nat → Nat}
  (hH : HasDerivOnD (sBox A y0) (fun u _ => HT A hy0 hcos u) (fun u _ => HT' A hy0 hcos u) ωH)
  {A' m : Nat} {y1 : Q} (hm : 3 ≤ m) (hA : A' + 1 ≤ A) (hy1 : Q.Le (y1 + mq 4 * rho m) y0)
  (yq : Q) (hyq : Q.Le (Q.abs yq) y1) (c θ : Nat → Nat → R) (N : Nat)

include hy hH hm hA hy1 hyq in
/-- **`sum_id` with the shifts bounded only for `a, b ≤ N`.** -/
theorem sum_id_r {Rb : Nat} (hθ : ∀ a b, a ≤ N → b ≤ N → R.Le (R.abs (θ a b)) (R.ofQ (mq Rb))) (t : R) {T : Nat}
    (hT : R.Le (R.abs t) (R.ofQ (mq T)))
    {U D : Nat} (hD1 : 1 ≤ D) (hSR : 2 * Rb + 1 < U + 1 + D) (hSA : (U + 1 + D) + Rb + 1 + Rb ≤ A')
    {M' : Nat} {ω1 : Nat → Nat} (h1 : UCI (Kf A hy0 hcos U yq t) M' ω1)
    (ha : Q.Le (Q.abs (-(mq (U + 1)))) (mq M')) (hb : Q.Le (Q.abs (mq (U + 1))) (mq M')) :
    R.Le (norm (dsum (fun a => dsum (fun b => ofR (c a b) * (phH t (θ a b) * intI (Kf A hy0 hcos U yq t) h1 ha hb)) N) N +
      -intI (Fsum A hy0 hcos yq c θ N t) (Fsum_uci_r A hy0 hcos hy hH hm hA hy1 yq hyq c θ N hθ (show U + 1 + D + Rb ≤ A' by omega) t hT)
        (negmq_abs_le (U + 1 + D)) (mq_abs_le (U + 1 + D))))
      (epsSum A C0 U D Rb c N) := by
  have h := sum_id A hy0 hcos hy hH hm hA hy1 yq hyq c (θN θ N) N (θN_bd hθ) t hT hD1 hSR hSA h1 ha hb
  have e1 : Eqv (dsum (fun a => dsum (fun b => ofR (c a b) * (phH t (θN θ N a b) * intI (Kf A hy0 hcos U yq t) h1 ha hb)) N) N)
      (dsum (fun a => dsum (fun b => ofR (c a b) * (phH t (θ a b) * intI (Kf A hy0 hcos U yq t) h1 ha hb)) N) N) :=
    dsum_congr_le N fun a ha' => dsum_congr_le N fun b hb' => by rw [θN_eq θ ha' hb']; exact eqv_refl _
  have e2 : Eqv (intI (Fsum A hy0 hcos yq c (θN θ N) N t) (Fsum_uci A hy0 hcos hy hH hm hA hy1 yq hyq c (θN θ N) N (θN_bd hθ)
        (show U + 1 + D + Rb ≤ A' by omega) t hT) (negmq_abs_le (U + 1 + D)) (mq_abs_le (U + 1 + D)))
      (intI (Fsum A hy0 hcos yq c θ N t) (Fsum_uci_r A hy0 hcos hy hH hm hA hy1 yq hyq c θ N hθ (show U + 1 + D + Rb ≤ A' by omega) t hT)
        (negmq_abs_le (U + 1 + D)) (mq_abs_le (U + 1 + D))) :=
    intI_congr _ _ _ _ _ _ fun x => dsum_congr_le N fun a ha' => dsum_congr_le N fun b hb' => by
      rw [θN_eq θ ha' hb']; exact eqv_refl _
  exact R.le_of_eqv_of_le (norm_respects (add_respects (eqv_symm e1) (neg_respects (eqv_symm e2)))) h

end SumR

end Cx

end TDLean.Constructive
