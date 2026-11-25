/-
  TDLean.Constructive.CxLExpl18 -- **W1386: the arithmetic part of the right edge as a series of integrals**
  (move 21, explicit formula, step E5g).

  UNCONDITIONAL. On the right edge `w = x₂ + it`, `y₁ ≤ t ≤ y₂`, of the explicit-formula contour, with `s(w) = 2w`
  (even `χ`) or `2w − 1` (odd `χ`):
  * `Cx.dRtG`, `Cx.tRt`: the arithmetic integrand `h(w)·2Σ a(n)Λ(n)n^{−s}·i` and its `d`-th term
    `h(w)·2a(d)Λ(d+1)(d+1)^{−s}·i`, each term uniformly continuous on the edge (`Cx.tRtU`, entire in `w`);
  * **`Cx.rt_interG`**: **the series and the integral interchanged with an explicit tail**: for `N ≥ dμ(k)`,
    `‖∫ dRtG − Σ_{d ≤ N} ∫ tRt d‖ ≤ 2·C_k·|y₂ − y₁|`, `C_k = B_h·(4/(k+1))·‖2i‖` with `B_h` the bound of `h` on the
    rectangle (`Cx.intI_dsum` for the finite sum, the uniform tail of `Cx.dLim_spec` pointwise, `Cx.intI_sub_bd`);
  * **`Cx.rt_arith`**, **`Cx.rt_arithO`**: with W1385, for every `k` and `N ≥ dμ(k)`,
    **`‖∫_right h Λ′/Λ − (∫ h(log(N/π) + ψ) i dt − Σ_{d ≤ N} ∫ h·2χ(d+1)Λ(d+1)(d+1)^{−s} i dt)‖ ≤ 2·C_k·|y₂ − y₁|`**.
  So the right edge is the `Γ` integral minus the prime sum, as a limit with a rate; the explicit formula
  (W1384) now reads: zeros = 2·(bounded bottom edge) + 2·(`Γ` integral − prime sum).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLExpl17
import TDLean.Constructive.CxDirPoly
import TDLean.Constructive.CxDiagB
import TDLean.Constructive.CxLine
import TDLean.Constructive.CxFubini

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

section
variable {a : Nat → Cx} (ha : ∀ n, R.Le (norm (a n)) (R.ofQ (mq 1))) {h h' : Cx → Cx} (E : Ent h h') (r : Rct)
  {j : Nat} (sw : Cx → Cx) (hz : ∀ t, ZHalf j (sw (vp r.x2 r.y1 r.y2 t)))

/-- The arithmetic part of the right-edge integrand, for a general `s(w)`. -/
abbrev dRtG (t : R) : Cx :=
  h (vp r.x2 r.y1 r.y2 t) * (dLim (lamTa a (sw (vp r.x2 r.y1 r.y2 t))) (lamTa_bound ha (hz t)) * ofR (R.ofQ 2)) * cI

/-- Its `d`-th term: `h(w)·2 a(d)Λ(d+1)(d+1)^{−s(w)}·i`. -/
abbrev tRt (a : Nat → Cx) (h : Cx → Cx) (r : Rct) (sw : Cx → Cx) (d : Nat) (t : R) : Cx :=
  h (vp r.x2 r.y1 r.y2 t) * (lamTa a (sw (vp r.x2 r.y1 r.y2 t)) d * ofR (R.ofQ 2)) * cI

/-- Each term is uniformly continuous along the edge (an entire function on a segment). -/
def tRtU {M : Nat} (hM : r.Bd M) (c : Nat → Cx) (hT : ∀ d w, Eqv (tE c d w) (lamTa a (sw w) d)) (d : Nat) :
    (ω : Nat → Nat) ×' UCI (tRt a h r sw d) M ω :=
  ⟨_, uci_congr (uci_mulc (uci_mulB (uci_vpEnt E (vpB hM) M)
    (uci_mulc (uci_vpEnt (tEnt c d) (vpB hM) M) (ofR (R.ofQ 2)))) cI)
    fun t => mul_respects (mul_respects (eqv_refl _) (mul_respects (hT d _) (eqv_refl _))) (eqv_refl _)⟩

theorem rtsum_alg (H S c : Cx) (f : Nat → Cx) (N : Nat) :
    Eqv (dsum (fun d => H * (f d * c) * cI) N) (H * (dsum f N * c) * cI) :=
  eqv_trans (dsum_mulr _ cI N) (mul_respects (eqv_trans (dsum_cmul H _ N)
    (mul_respects (eqv_refl _) (dsum_mulr f c N))) (eqv_refl _))

/-- `ofR 2 · (−i)`. -/
abbrev k2 : Cx := ofR (R.ofQ 2) * -cI

theorem rtdiff_alg (H D S : Cx) :
    Eqv (H * (D * ofR (R.ofQ 2)) * cI + -(H * (S * ofR (R.ofQ 2)) * cI)) (H * ((S + -D) * k2)) :=
  CE.eqv [H, D, S] (e1 := .add (.mul (.mul (.var 0) (.mul (.var 1) (.const 2))) .ci)
      (.neg (.mul (.mul (.var 0) (.mul (.var 2) (.const 2))) .ci)))
    (e2 := .mul (.var 0) (.mul (.add (.var 2) (.neg (.var 1))) (.mul (.const 2) (.neg .ci))))
    (fun v => by cering) (fun v => by cering)

/-- The constant of the tail bound: `|h| ≤ B`, tail `≤ 2/(k+1)`, `‖2·(−i)‖ ≤ cxM`. -/
abbrev rtC (B k : Nat) : Q := mq B * ((invSucc k + invSucc k) * mq (cxM k2))

include ha in
/-- **E5g: the series and the integral interchanged**, with an explicit tail: past `dμ`,
`‖∫ h·2Σ a(n)Λ(n)n^{−s}·i dt − Σ_{d ≤ N} ∫ h·2a(d)Λ(d+1)(d+1)^{−s}·i dt‖ ≤ 2·C·|y₂ − y₁|`, `C = B_h·(4/(k+1))·‖2i‖`. -/
theorem rt_interG {M : Nat} (hM : r.Bd M) (c : Nat → Cx) (hT : ∀ d w, Eqv (tE c d w) (lamTa a (sw w) d))
    {ω : Nat → Nat} (ud : UCI (dRtG ha r sw hz (h := h)) M ω) (k N : Nat)
    (hN : dμ (2 * (8 * j + 8)) (2 * j + 1) k ≤ N) :
    R.Le (norm (intI _ ud hM.y1 hM.y2 + -dsum (fun d => intI _ (tRtU E r sw hM c hT d).2 hM.y1 hM.y2) N))
      (R.ofQ (rtC (E.B (M + M)) k) * R.ofQ (Q.abs (r.y2 - r.y1)) +
        R.ofQ (rtC (E.B (M + M)) k) * R.ofQ (Q.abs (r.y2 - r.y1))) := by
  have hF : ∀ d, UCI (tRt a h r sw d) M ((tRtU E r sw hM c hT d).1) := fun d => (tRtU E r sw hM c hT d).2
  have eS := intI_dsum hF hM.y1 hM.y2 N
  refine R.le_of_eqv_of_le (norm_respects (add_respects (eqv_refl _) (neg_respects (eqv_symm eS)))) ?_
  refine intI_sub_bd ud (uci_dsum hF N) hM.y1 hM.y2 (Q.le_of_lt r.hy)
    (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg (add_nonneg (invSucc_nonneg _) (invSucc_nonneg _))
      (ofInt_nonneg _)))) (fun y _ _ => ?_)
  have e1 := rtsum_alg (h (vp r.x2 r.y1 r.y2 y)) (ofR (R.ofQ 0)) (ofR (R.ofQ 2))
    (lamTa a (sw (vp r.x2 r.y1 r.y2 y))) N
  have e2 := rtdiff_alg (h (vp r.x2 r.y1 r.y2 y)) (dLim (lamTa a (sw (vp r.x2 r.y1 r.y2 y))) (lamTa_bound ha (hz y)))
    (dsum (lamTa a (sw (vp r.x2 r.y1 r.y2 y))) N)
  have hd := dLim_spec (lamTa_bound ha (hz y)) k N hN
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects (eqv_refl _) (neg_respects e1)) e2))
    (R.le_trans (norm_mul_le_of (E.bF (M + M) _ (vpB hM y))) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
      (R.le_trans (norm_mul_le _ _) (rmul_le2 hd (norm_le_cxM k2)
        (R.ofQ_le (add_nonneg (invSucc_nonneg _) (invSucc_nonneg _))) (norm_nonneg _)))) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .mul (.const (mq (E.B (M + M)))) (.mul (.const (invSucc k + invSucc k)) (.const (mq (cxM k2)))))
    (e2 := .const (rtC (E.B (M + M)) k)) fun _ => Q.eqv_refl _

end

theorem rtcomb_alg (X G D T : Cx) (e : Eqv X (G + -D)) : Eqv (X + -(G + -T)) (-(D + -T)) :=
  eqv_trans (add_respects e (eqv_refl _)) (CE.eqv [G, D, T]
    (e1 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.add (.var 0) (.neg (.var 2)))))
    (e2 := .neg (.add (.var 1) (.neg (.var 2)))) (fun v => by cering) (fun v => by cering))

section Even

variable (P : Nat) (v : Nat → Int) (hb : ∀ r, r < P + 1 → -1 ≤ v r ∧ v r ≤ 1)
  (h0 : v 0 = 0) (hz : chIsum (fun r => vN P v (r + 1)) P = 0)
  (hev : ∀ r, r < P → v (P - r) = v (r + 1))
  (hfib : ∀ m, m < P + 1 → ∀ t, t < P + 1 → fibZ v (fun r => (m * r) % (P + 1)) (P + 1) t = v m * v t)
  (hneg : ∀ m, m < P + 1 → v ((P * m) % (P + 1)) = v m)
  (hcm : LchCM (aN P v)) (h1 : Eqv (aN P v 0) (ofR (R.ofQ 1)))

include h0 hz hev hfib hneg hcm h1 in
/-- **The right edge in arithmetic form, with an explicit tail** (even `χ`): for every `k` and `N ≥ dμ`,
`‖∫_right h Λ′/Λ − (∫ h(log(N/π) + ψ) i dt − Σ_{d ≤ N} ∫ h·2χ(d+1)Λ(d+1)(d+1)^{−2w} i dt)‖ ≤ 2·C_k·|y₂ − y₁|`. -/
theorem rt_arith {h h' : Cx → Cx} (E : Ent h h') {r : Rct} {M j c : Nat} (hM : r.Bd M)
    (hx2 : Q.Le (sigP j + invSucc (2 * j + 1)) r.x2) (hc : lamKu P j (cxM hf + (M + M)) ≤ c)
    (k N : Nat) (hN : dμ (2 * (8 * j + 8)) (2 * j + 1) k ≤ N) :
    ∃ ω, ∃ ug : UCI (gRt P h hM hx2) M ω,
      R.Le (norm (edgeRt E (lamEnt P v hb) hM (2 * (2 * c + 1) + 1 + 1) +
          -(intI _ ug hM.y1 hM.y2 + -dsum (fun d => intI _ (tRtU (a := aN P v) E r (fun w => w + w) hM (cEv (aN P v))
            (fun d w => tE_lam (aN P v) w d) d).2 hM.y1 hM.y2) N)))
        (R.ofQ (rtC (E.B (M + M)) k) * R.ofQ (Q.abs (r.y2 - r.y1)) +
          R.ofQ (rtC (E.B (M + M)) k) * R.ofQ (Q.abs (r.y2 - r.y1))) := by
  obtain ⟨_, ug⟩ := gRt_uci P v hb h0 hz hev hfib hneg hcm h1 E hM hx2 hc
  obtain ⟨_, ud⟩ := dRt_uci (aN_bd P v hb) E hM hx2
  refine ⟨_, ug, ?_⟩
  have es := rt_split P v hb h0 hz hev hfib hneg hcm h1 E hM hx2 hc ug ud
  have hi := rt_interG (aN_bd P v hb) E r (fun w => w + w) (fun t => zhalf_of (w := vp r.x2 r.y1 r.y2 t) (R.ofQ_le hx2))
    hM (cEv (aN P v)) (fun d w => tE_lam (aN P v) w d) ud k N hN
  exact R.le_of_eqv_of_le (R.eqv_trans (norm_respects (rtcomb_alg _ _ _ _ es)) (norm_neg _)) hi

end Even

section Odd

variable (P : Nat) (v : Nat → Int) (hb : ∀ r, r < P + 1 → -1 ≤ v r ∧ v r ≤ 1)
  (h0 : v 0 = 0) (hodd : ∀ r, r < P → v (P - r) = -v (r + 1))
  (hfib : ∀ m, m < P + 1 → ∀ t, t < P + 1 → fibZ v (fun r => (m * r) % (P + 1)) (P + 1) t = v m * v t)
  (hnegO : ∀ m, m < P + 1 → v ((P * m) % (P + 1)) = -v m)
  (hcm : LchCM (aN P v)) (h1 : Eqv (aN P v 0) (ofR (R.ofQ 1)))

include h0 hodd hfib hnegO hcm h1 in
/-- **The right edge in arithmetic form, with an explicit tail** (odd `χ`, `s = 2w − 1`). -/
theorem rt_arithO {h h' : Cx → Cx} (E : Ent h h') {r : Rct} {M j c : Nat} (hM : r.Bd M)
    (hx2 : Q.Le (SigO j) r.x2) (hc : lamKu P j (cxM hf3 + (M + M)) ≤ c)
    (k N : Nat) (hN : dμ (2 * (8 * j + 8)) (2 * j + 1) k ≤ N) :
    ∃ ω, ∃ ug : UCI (gRtO P h hM hx2) M ω,
      R.Le (norm (edgeRt E (lamOEnt P v hb) hM (2 * (2 * c + 1) + 1 + 1) +
          -(intI _ ug hM.y1 hM.y2 + -dsum (fun d => intI _ (tRtU (a := aN P v) E r (fun w => w + w + m1c) hM
            (cOd (aN P v)) (fun d w => tEo_lam (aN P v) w d) d).2 hM.y1 hM.y2) N)))
        (R.ofQ (rtC (E.B (M + M)) k) * R.ofQ (Q.abs (r.y2 - r.y1)) +
          R.ofQ (rtC (E.B (M + M)) k) * R.ofQ (Q.abs (r.y2 - r.y1))) := by
  obtain ⟨_, ug⟩ := gRtO_uci P v hb h0 hodd hfib hnegO hcm h1 E hM hx2 hc
  obtain ⟨_, ud⟩ := dRtO_uci (aN_bd P v hb) E hM hx2
  refine ⟨_, ug, ?_⟩
  have es := rt_splitO P v hb h0 hodd hfib hnegO hcm h1 E hM hx2 hc ug ud
  have hi := rt_interG (aN_bd P v hb) E r (fun w => w + w + m1c)
    (fun t => zhalf_odd (w := vp r.x2 r.y1 r.y2 t) (R.ofQ_le hx2))
    hM (cOd (aN P v)) (fun d w => tEo_lam (aN P v) w d) ud k N hN
  exact R.le_of_eqv_of_le (R.eqv_trans (norm_respects (rtcomb_alg _ _ _ _ es)) (norm_neg _)) hi

end Odd

end Cx

end TDLean.Constructive
