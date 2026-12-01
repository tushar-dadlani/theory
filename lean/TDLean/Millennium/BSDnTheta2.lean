/-
  TDLean.Millennium.BSDnTheta2 -- **the theta functional equation for a general character table mod `M`**,
  conditional on the lattice Poisson identity (the `BSDpThetaQ2`/`BSDpThetaGlue` argument with `χ_p` replaced by
  any `χ : ℕ → ℤ`, `|χ| ≤ 1`, `χ(2n) = χ(2)χ(n)`), choice-free.

  * `TGN_bd`, `TqGN_bd`: the tables are bounded by `1`;
  * **`LatRotN`**: `LatP M (TqGN M χ) t = 4 χ(2) · LatP M (TGN M χ) (t + log 2)` (at `t = tU41 v`);
  * **`Phi_latN`**: for `c(m+1) = cUP (4M) (TGN M χ) (m+1)`, `Phi c hc v = LatP M (TGN M χ) (tU41 v)`;
  * **`PhiN_feq`**: from the lattice Poisson identity `LatPoissonN M χ s`, `ThetaFEP M (s χ(2)) c hc`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDnTheta1

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false

theorem TGN_bd (M : Nat) (χ : Nat → Int) (hχ : ∀ x, (χ x).natAbs ≤ 1) (r s : Nat) : (TGN M χ r s).natAbs ≤ 1 := by
  unfold TGN CGN
  rw [Int.natAbs_mul]
  exact Nat.le_trans (Nat.mul_le_mul (P41_abs _ _) (hχ _)) (by decide)

theorem TqGN_bd (M : Nat) (χ : Nat → Int) (hχ : ∀ x, (χ x).natAbs ≤ 1) (r s : Nat) : (TqGN M χ r s).natAbs ≤ 1 := by
  unfold TqGN
  rw [Int.natAbs_mul]
  exact Nat.le_trans (Nat.mul_le_mul (gq41_abs _ _) (hχ _)) (by decide)

/-- **The rotation**: `LatP M (TqGN M χ) t = 4 χ_p(2) · LatP M (TGN M χ) (t + log 2)`, for every odd prime `p`. -/
theorem LatRotN {M : Nat} {χ : Nat → Int} (hp0 : 0 < M) (hχ : ∀ x, (χ x).natAbs ≤ 1) (h2 : ChiMul2N M χ)
    (v : R) :
    Eqv (LatP M (TqGN M χ) (tU41 v)) (ofZ (4 * χ 2) * LatP M (TGN M χ) (tU41 (v + R.lnat 1))) := by
  have hN : 0 < 4 * M := by omega
  have bT : ∀ r, r < 4 * M → ∀ s, s < 4 * M → (TGN M χ r s).natAbs ≤ 1 := fun r _ s _ => TGN_bd M χ hχ r s
  have bTq : ∀ r, r < 4 * M → ∀ s, s < 4 * M → (TqGN M χ r s).natAbs ≤ 1 := fun r _ s _ => TqGN_bd M χ hχ r s
  rw [LatP_N, LatP_N]
  refine eqv_trans (Lat_qP hN (TqGN M χ) bTq v (dUP hN (TqGN M χ) bTq v)) ?_
  refine eqv_trans ?_ (mul_respects (eqv_refl _) (eqv_symm (Lat_qP hN (TGN M χ) bT (v + R.lnat 1)
    (dUP hN (TGN M χ) bT (v + R.lnat 1)))))
  have hT := dUP hN (TGN M χ) bT (v + R.lnat 1)
  have hT1 : DBound (fun m => g41 (cUP (4 * M) (TGN M χ)) (lamU (v + R.lnat 1)) (m + 1)) _ 0 := dbound_succ hT
  have e1 : Eqv (dLim _ hT) (dLim _ hT1) := by
    refine eqv_trans (dLim_succ hT hT1) (eqv_trans (add_respects ?_ (eqv_refl _)) (zero_add' _))
    show Eqv (ofZ (cUP (4 * M) (TGN M χ) 0) * _) _
    rw [cUP_zero]; exact CF.ofZ_zero_mul _
  have h4 := DBound_cmul (ofZ (4 * χ 2)) hT1
  have hg : DBound (fun m => ofZ ((4 * χ 2) * cUP (4 * M) (TGN M χ) (m + 1)) * CF.qe (lamU v) (2 * (m + 1))) _ 0 :=
    dbound_of_eqv h4 fun m => eqv_trans (mul_respects (ofZ_mul _ _) (qe_two41 v m)) (Cx.mul_assoc _ _ _)
  have hσ : ∀ m, 2 * (m + 1) < 2 * (m + 1 + 1) := fun m => by omega
  have sp := dLim_sparse (σ := fun m => 2 * (m + 1)) hσ (dUP hN (TqGN M χ) bTq v) hg (fun m => by
      show Eqv _ (ofZ (cUP (4 * M) (TqGN M χ) (2 * (m + 1))) * _)
      rw [rotN_even hp0 h2]; exact eqv_refl _) (fun n hn => by
      show Eqv (ofZ (cUP (4 * M) (TqGN M χ) n) * _) _
      have : cUP (4 * M) (TqGN M χ) n = 0 := by
        rcases Nat.mod_two_eq_zero_or_one n with h | h
        · have hk : n = 2 * (n / 2) := by omega
          generalize n / 2 = k at hk
          rcases k with _ | k
          · rw [hk]; exact cUP_zero _ _
          · exact absurd hk.symm (hn k)
        · have hk : n = 2 * (n / 2) + 1 := by omega
          rw [hk]; exact rotN_odd hp0 _
      rw [this]; exact CF.ofZ_zero_mul _)
  refine eqv_trans (eqv_symm sp) ?_
  refine eqv_trans (dLim_congr hg h4 fun m => eqv_trans (mul_respects (ofZ_mul _ _) (qe_two41 v m))
    (Cx.mul_assoc _ _ _)) ?_
  exact eqv_trans (dLim_cmul _ hT1 h4) (mul_respects (eqv_refl _) (eqv_symm e1))

/-- **The Mellin-side theta function is the lattice sum**: `Phi c hc v = LatP M (TGN M χ) (v − (3/2) log 2)`. -/
theorem Phi_latN {M : Nat} {χ : Nat → Int} (hp0 : 0 < M) (hχ : ∀ x, (χ x).natAbs ≤ 1) {c : Nat → Int}
    (hcc : ∀ m, c (m + 1) = cUP (4 * M) (TGN M χ) (m + 1)) {B : Nat}
    (hc : CBd c B) (v : R) : Eqv (Phi c hc v) (LatP M (TGN M χ) (tU41 v)) := by
  have hN : 0 < 4 * M := by omega
  have bT : ∀ r, r < 4 * M → ∀ s, s < 4 * M → (TGN M χ r s).natAbs ≤ 1 := fun r _ s _ => TGN_bd M χ hχ r s
  have hT := dUP hN (TGN M χ) bT v
  have hT1 : DBound (fun m => g41 (cUP (4 * M) (TGN M χ)) (lamU v) (m + 1)) _ 0 := dbound_succ hT
  rw [LatP_N]
  refine eqv_trans ?_ (eqv_symm (Lat_qP hN (TGN M χ) bT v hT))
  refine eqv_trans (dLim_congr _ hT1 fun m => ?_) ?_
  · show Eqv (ofZ (c (m + 1)) * exp (-ofR (R.exp (Lb m) * R.exp v)))
      (ofZ (cUP (4 * M) (TGN M χ) (m + 1)) * ofR (R.exp (-(R.ofQ (mq (m + 1)) * lamU v))))
    rw [hcc]
    refine mul_respects (eqv_refl _) (eqv_trans (exp_respects (neg_ofR_eqv _)) (eqv_trans (exp_ofR _)
      (ofR_respects' (R.exp_respects (R.neg_respects ?_)))))
    refine R.eqv_trans (R.mul_respects (expLb m) (R.eqv_refl _)) ?_
    exact RE.eqv [R.exp lB, R.exp v] (e1 := .mul (.mul (.var 0) (.const (mq (m + 1)))) (.var 1))
      (e2 := .mul (.const (mq (m + 1))) (.mul (.var 0) (.var 1))) fun v => by qring
  · refine eqv_symm (eqv_trans (dLim_succ hT hT1) (eqv_trans (add_respects ?_ (eqv_refl _)) (zero_add' _)))
    show Eqv (ofZ (cUP (4 * M) (TGN M χ) 0) * _) _
    rw [cUP_zero]; exact CF.ofZ_zero_mul _

/-- **The lattice Poisson identity** for the table `TGN M χ` (a hypothesis here), sign `s`. -/
abbrev LatPoissonN (M : Nat) (χ : Nat → Int) (s : Int) : Prop :=
  ∀ u : R, Eqv (LatP M (TGN M χ) (-u + -R.lnat (4 * M - 1)))
    ((ofR (R.exp (R.ofQ (mq 3 * invSucc 1) * (u + -R.lnat (4 * M - 1)))) *
      ofR (R.exp (R.ofQ (invSucc 1) * (u + -R.lnat (4 * M - 1))))) * ofZ (s * (8 * M * M)) *
      LatP M (TqGN M χ) (u + -R.lnat (4 * M - 1)))

/-- **The theta functional equation of `y² = x³ − p²x`, root number `ε = s χ_p(2)`**, from the lattice Poisson
  identity: `Φ(−u − log p) = ε e^{2u} Φ(u − log p)` for every real `u`, `Φ(v) = Σ c(n) e^{−βn eᵛ}`, for every
  `c` with `c(m+1) = cPL p (m+1)`. -/
theorem PhiN_feq {M : Nat} {χ : Nat → Int} (h3 : 3 ≤ M) (hχ : ∀ x, (χ x).natAbs ≤ 1) (h2 : ChiMul2N M χ)
    {s : Int} (hF : LatPoissonN M χ s) {c : Nat → Int}
    (hcc : ∀ m, c (m + 1) = cUP (4 * M) (TGN M χ) (m + 1)) {B : Nat} (hc : CBd c B) :
    ThetaFEP M (s * χ 2) c hc := fun u => by
  have hp1 : 1 ≤ M := by omega
  have hp0 : 0 < M := by omega
  have L4 := l4pP hp1
  have a1 : R.Eqv (tU41 (-u + -R.lnat (M - 1))) (-(u + -(R.ofQ (invSucc 1) * R.lnat 1)) + -R.lnat (4 * M - 1)) := by
    refine R.eqv_trans ?_ (R.add_respects (R.eqv_refl _) (R.neg_respects (R.eqv_symm L4)))
    exact RE.eqv [u, R.lnat 1, R.lnat (M - 1)]
      (e1 := .add (.add (.add (.neg (.var 0)) (.neg (.var 2))) (.neg (.mul (.const (mq 5 * invSucc 1)) (.var 1)))) (.var 1))
      (e2 := .add (.neg (.add (.var 0) (.neg (.mul (.const (invSucc 1)) (.var 1))))) (.neg (.add (.add (.var 1) (.var 1)) (.var 2))))
      fun v => by qrc
  have a2 : R.Eqv (u + -(R.ofQ (invSucc 1) * R.lnat 1) + -R.lnat (4 * M - 1)) (tU41 (u + -R.lnat 1 + -R.lnat (M - 1))) := by
    refine R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects L4)) ?_
    exact RE.eqv [u, R.lnat 1, R.lnat (M - 1)]
      (e1 := .add (.add (.var 0) (.neg (.mul (.const (invSucc 1)) (.var 1)))) (.neg (.add (.add (.var 1) (.var 1)) (.var 2))))
      (e2 := .add (.add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.var 2))) (.neg (.mul (.const (mq 5 * invSucc 1)) (.var 1)))) (.var 1))
      fun v => by qrc
  have a3 : R.Eqv (tU41 (u + -R.lnat 1 + -R.lnat (M - 1) + R.lnat 1)) (tU41 (u + -R.lnat (M - 1))) :=
    RE.eqv [u, R.lnat 1, R.lnat (M - 1)]
      (e1 := .add (.add (.add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.var 2))) (.var 1)) (.neg (.mul (.const (mq 5 * invSucc 1)) (.var 1)))) (.var 1))
      (e2 := .add (.add (.add (.var 0) (.neg (.var 2))) (.neg (.mul (.const (mq 5 * invSucc 1)) (.var 1)))) (.var 1))
      fun v => by qrc
  refine eqv_trans (Phi_latN hp0 hχ hcc hc _) (eqv_trans (LatP_resp M (TGN M χ) a1) ?_)
  refine eqv_trans (hF _) ?_
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans (LatP_resp M (TqGN M χ) a2) (LatRotN hp0 hχ h2 _))) ?_
  refine eqv_trans (feq_constP hp1 s (χ 2) u _) (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) ?_))
  exact eqv_trans (LatP_resp M (TGN M χ) a3) (eqv_symm (Phi_latN hp0 hχ hcc hc _))

end TDLean.Millennium.BSD.MCx
