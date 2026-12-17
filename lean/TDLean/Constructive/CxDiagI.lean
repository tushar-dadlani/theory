/-
  TDLean.Constructive.CxDiagI -- **D4 (Selberg): tools for the diagonal integrals**.

  * `(eE c a)′ = c·eE c a + a·eE (c+1) a` (`Cx.eE_deriv_gen`), so the derivative is uniformly continuous
    (`Cx.eEd_uci`); real exponentials `e^{qx}` as `eE q 0` (`Cx.eE_rexp`, `Cx.rexp_uci`).
  * Derivatives survive real shifts (`Cx.hasDerivRM_shift`), giving the FTC for `x ↦ P_ε(x + ℓ)`:
    **`∫ₐᵇ P_ε(x+ℓ)dx = −(1/ε)(e^{−ε(b+ℓ)/2}e^{−e^{b+ℓ}} − e^{−ε(a+ℓ)/2}e^{−e^{a+ℓ}})`** (`Cx.PE_shift_int`).
  * The box versions `G_L`, `R_ε` of the profile are uniformly continuous (`Cx.gLp_uci`, `Cx.Rpl_uci`) and agree
    with the real-series versions on the box (`Cx.Rpl_eqv`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxProfE
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Generic `eE` tools -/

theorem eKf_shift1 (c a w : Cx) : Eqv (eKf c a w + w) (eKf (c + ofR (R.ofQ 1)) a w) :=
  ⟨RE.eqv [c.re, c.im, w.re, w.im, (a * exp w).re]
    (e1 := .add (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 4)) (.var 2))
    (e2 := .add (.add (.mul (.add (.var 0) (.const 1)) (.var 2)) (.neg (.mul (.add (.var 1) (.const 0)) (.var 3)))) (.var 4))
    fun _ => by simp only [RE.ev]; qeqA,
   RE.eqv [c.re, c.im, w.re, w.im, (a * exp w).im]
    (e1 := .add (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 4)) (.var 3))
    (e2 := .add (.add (.mul (.add (.var 0) (.const 1)) (.var 3)) (.mul (.add (.var 1) (.const 0)) (.var 2))) (.var 4))
    fun _ => by simp only [RE.ev]; qeqA⟩

/-- **`(eE c a)′ = c·eE c a + a·eE (c+1) a`.** -/
theorem eE_deriv_gen (c a : Cx) (x : R) :
    Eqv (eE c a x * eKdv c a (ofR x)) (c * eE c a x + a * eE (c + ofR (R.ofQ 1)) a x) :=
  eqv_trans (eKd_alg _ _ _ _) (add_respects (eqv_refl _) (mul_respects (eqv_refl _)
    (eqv_trans (eqv_symm (exp_add _ _)) (exp_respects (eKf_shift1 c a (ofR x))))))

theorem eEd_uci (c a : Cx) {M : Nat} (hM : 1 ≤ M) : ∃ ω, UCI (fun x => eE c a x * eKdv c a (ofR x)) M ω := by
  obtain ⟨ω0, h0⟩ := eE_uci c a hM
  obtain ⟨ω1, h1⟩ := eE_uci (c + ofR (R.ofQ 1)) a hM
  exact ⟨_, uci_congr (uci_add (uci_cmul c h0) (uci_cmul a h1)) (fun x => eqv_symm (eE_deriv_gen c a x))⟩

theorem eE_bd (c a : Cx) {M : Nat} {x : R} (hx : R.Le (R.abs x) (R.ofQ (mq M))) :
    R.Le (norm (eE c a x)) (R.ofQ (mq (cxB (eMF c a M)))) :=
  Cx.norm_exp_le (eKf_bd c a (nofR_le hx))

theorem eKdv_bd' (c a : Cx) {M : Nat} {x : R} (hx : R.Le (R.abs x) (R.ofQ (mq M))) :
    R.Le (norm (eKdv c a (ofR x))) (R.ofQ (mq (eBd c a M))) := eKd_bd c a (nofR_le hx)

/-- `e^{qx}` as `eE q 0`. -/
theorem eE_rexp (q : Q) (x : R) : Eqv (eE (ofR (R.ofQ q)) (ofR (R.ofQ 0)) x) (ofR (R.exp (R.ofQ q * x))) := by
  refine eqv_trans (exp_respects ?_) (exp_ofR _)
  exact ⟨RE.eqv [x, (exp (ofR x)).re, (exp (ofR x)).im]
      (e1 := .add (.add (.mul (.const q) (.var 0)) (.neg (.mul (.const 0) (.const 0))))
        (.add (.mul (.const 0) (.var 1)) (.neg (.mul (.const 0) (.var 2)))))
      (e2 := .mul (.const q) (.var 0)) fun _ => by simp only [RE.ev]; qeqA,
    RE.eqv [x, (exp (ofR x)).re, (exp (ofR x)).im]
      (e1 := .add (.add (.mul (.const q) (.const 0)) (.mul (.const 0) (.var 0)))
        (.add (.mul (.const 0) (.var 2)) (.mul (.const 0) (.var 1))))
      (e2 := .const 0) fun _ => by simp only [RE.ev]; qeqA⟩

theorem rexp_uci (q : Q) {M : Nat} (hM : 1 ≤ M) : ∃ ω, UCI (fun x => ofR (R.exp (R.ofQ q * x))) M ω := by
  obtain ⟨ω, h⟩ := eE_uci (ofR (R.ofQ q)) (ofR (R.ofQ 0)) hM
  exact ⟨ω, uci_congr h (eE_rexp q)⟩

theorem rexp_bd (q : Q) {M : Nat} {x : R} (hx : R.Le (R.abs x) (R.ofQ (mq M))) :
    R.Le (norm (ofR (R.exp (R.ofQ q * x)))) (R.ofQ (mq (cxB (eMF (ofR (R.ofQ q)) (ofR (R.ofQ 0)) M)))) :=
  R.le_of_eqv_of_le (norm_respects (eqv_symm (eE_rexp q x))) (eE_bd _ _ hx)

/-! ## Shifts of derivatives -/

theorem abs_shift_le {x ℓ : R} {M Rb M' : Nat} (hx : R.Le (R.abs x) (R.ofQ (mq M))) (hℓ : R.Le (R.abs ℓ) (R.ofQ (mq Rb)))
    (hM : M + Rb ≤ M') : R.Le (R.abs (x + ℓ)) (R.ofQ (mq M')) :=
  R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add hx hℓ) (R.le_of_eqv_of_le R.ofQ_add
    (R.ofQ_le (by unfold Q.Le mq ofInt; simp only [add_num, add_den]; push_cast; omega))))

/-- **A derivative survives a real shift.** -/
theorem hasDerivRM_shift {G g : R → Cx} {M' : Nat} {ω : Nat → Nat} (hG : HasDerivRM G g M' ω)
    (hGe : ∀ x y, R.Eqv x y → Eqv (G x) (G y)) {ℓ : R} {Rb M : Nat} (hℓ : R.Le (R.abs ℓ) (R.ofQ (mq Rb)))
    (hM : M + Rb ≤ M') : HasDerivRM (fun x => G (x + ℓ)) (fun x => g (x + ℓ)) M ω := by
  intro k x h hx hh hs
  have hh' : R.Le (R.abs h) (R.ofQ (mq M')) := R.le_trans hh (mqle (by omega))
  have D := hG k (x + ℓ) h (abs_shift_le hx hℓ hM) hh' hs
  refine R.le_of_eqv_of_le (norm_respects (add_respects (add_respects (hGe _ _ ?_) (eqv_refl _)) (eqv_refl _))) D
  exact RE.eqv [x, h, ℓ] (e1 := .add (.add (.var 0) (.var 1)) (.var 2)) (e2 := .add (.add (.var 0) (.var 2)) (.var 1))
    fun _ => by simp only [RE.ev]; qeqA

/-- **FTC for a shifted `eE`**: `∫ₐᵇ (eE)′(x+ℓ)dx = eE(b+ℓ) − eE(a+ℓ)`. -/
theorem eE_shift_ftc (c a : Cx) {ℓ : R} {Rb M : Nat} (hℓ : R.Le (R.abs ℓ) (R.ofQ (mq Rb))) (hM : 1 ≤ M)
    {ω : Nat → Nat} (hg : UCI (fun x => eE c a (x + ℓ) * eKdv c a (ofR (x + ℓ))) M ω)
    {p q : Q} (hp : Q.Le (Q.abs p) (mq M)) (hq : Q.Le (Q.abs q) (mq M)) :
    Eqv (intI _ hg hp hq) (eE c a (R.ofQ q + ℓ) + -eE c a (R.ofQ p + ℓ)) := by
  obtain ⟨ωD, hD⟩ := eE_hasDerivRM c a (M + Rb)
  exact intI_ftc hg (hasDerivRM_shift hD (eE_resp c a) hℓ (Nat.le_refl _))
    (fun x y h => eE_resp c a _ _ (R.add_respects h (R.eqv_refl _))) hM hp hq

/-! ## The explicit part, shifted -/

theorem PE_shift_uci (e : Nat) {ℓ : R} {Rb M : Nat} (hℓ : R.Le (R.abs ℓ) (R.ofQ (mq Rb))) (hM : 1 ≤ M) :
    ∃ ω, UCI (fun x => PE e (x + ℓ)) M ω := by
  obtain ⟨ω, h⟩ := eEd_uci (cEp e) cmOne (show 1 ≤ M + Rb by omega)
  exact ⟨_, uci_cmul _ (uci_rshift h ℓ hℓ (Nat.le_refl _))⟩

/-- **`∫ₐᵇ P_ε(x+ℓ)dx = −(1/ε)(e^{−ε(b+ℓ)/2}e^{−e^{b+ℓ}} − e^{−ε(a+ℓ)/2}e^{−e^{a+ℓ}})`.** -/
theorem PE_shift_int (e : Nat) {ℓ : R} {Rb M : Nat} (hℓ : R.Le (R.abs ℓ) (R.ofQ (mq Rb))) (hM : 1 ≤ M)
    {ω : Nat → Nat} (hP : UCI (fun x => PE e (x + ℓ)) M ω) {p q : Q} (hp : Q.Le (Q.abs p) (mq M)) (hq : Q.Le (Q.abs q) (mq M)) :
    Eqv (intI _ hP hp hq) (ofR (R.ofQ (-(mq (e + 1)))) *
      (ofR (wv e (R.ofQ q + ℓ) * tauE (R.ofQ q + ℓ)) + -ofR (wv e (R.ofQ p + ℓ) * tauE (R.ofQ p + ℓ)))) := by
  obtain ⟨ω0, h0⟩ := eEd_uci (cEp e) cmOne (show 1 ≤ M + Rb by omega)
  have hs := uci_rshift h0 ℓ hℓ (Nat.le_refl _)
  have F := eE_shift_ftc (cEp e) cmOne hℓ hM hs hp hq
  refine eqv_trans (intI_cmul _ hs hP hp hq) (mul_respects (eqv_refl _) (eqv_trans F
    (add_respects (eE_cE_eqv e _) (neg_respects (eE_cE_eqv e _)))))

/-! ## The remainder on the edges -/

/-- **`|R_ε(u)| ≤ K_ε e^{−c/4}` when `|u| ≥ c ≥ 2`** (approximate dichotomy; the middle `|u| ≤ 1` is empty). -/
theorem Rpf_edge {A : Nat} (e : Nat) (he : 1 ≤ e) {c : Nat} (hc : 2 ≤ c) {u : R} (hu : R.Le (R.abs u) (R.ofQ (mq A)))
    (hcu : R.Le (R.ofQ (mq c)) (R.abs u)) :
    R.Le (norm (Rpf A e u)) (R.ofQ (mq (Kpf e)) * R.exp (-(R.ofQ (invSucc 3) * R.ofQ (mq c)))) := by
  have hc0 : R.Le (R.ofQ 0) (R.ofQ (mq c)) := mq_nn c
  have hK := mq_nn (Kpf e)
  rcases R.dichQ u 0 1 with hle | hge
  · rcases R.dichQ u (-1) 1 with hle2 | hge2
    · have hu0 : R.Le u (R.ofQ 0) := R.le_trans hle2 (R.ofQ_le (by decide))
      have hneg : R.Le (R.ofQ (mq c)) (-u) := R.le_trans hcu (R.le_of_eqv (abs_of_nonpos' hu0))
      refine R.le_trans (Rpf_neg e hu hu0) (R.mul_le_mul_left' hK (R.exp_mono ?_))
      -- `(1−ε)/2·u ≤ −c/4`
      have hq : Q.Le (invSucc 3) ((1 + -invSucc e) * invSucc 1) := by
        unfold Q.Le invSucc; simp only [mul_num, mul_den, add_num, add_den, neg_num, neg_den,
          show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega
      have hun : R.Le u (-R.ofQ (mq c)) := R.le_trans (R.le_of_eqv (RE.eqv [u] (e1 := .var 0) (e2 := .neg (.neg (.var 0)))
        fun _ => by simp only [RE.ev]; qeqA)) (R.neg_le_neg hneg)
      have hq0 : Q.Le 0 ((1 + -invSucc e) * invSucc 1) := Q.le_trans (invSucc_nonneg 3) hq
      refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le hq0) hun) (R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (mq c)]
        (e1 := .mul (.const ((1 + -invSucc e) * invSucc 1)) (.neg (.var 0)))
        (e2 := .neg (.mul (.const ((1 + -invSucc e) * invSucc 1)) (.var 0))) fun _ => by simp only [RE.ev]; qeqA))
        (R.neg_le_neg (R.mul_le_mul_nonneg (R.ofQ_le hq) hc0)))
    · -- `−1 ≤ u ≤ 1` contradicts `|u| ≥ 2`
      have h1 : R.Le (R.abs u) (R.ofQ 1) := R.abs_le_of_both (R.le_trans hle (R.ofQ_le (by decide)))
        (R.le_trans (R.neg_le_neg hge2) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (-1))) (e2 := .const 1) fun _ => by
          simp only [RE.ev]; first | decide | (unfold Q.Eqv; decide) | qeqA)))
      have := R.ofQ_le_reflect (R.le_trans (R.le_trans (mqle hc) hcu) h1)
      exact absurd this (by unfold Q.Le mq ofInt; decide)
  · have hpos : R.Le (R.ofQ (mq c)) u := R.le_trans hcu (R.le_of_eqv (R.abs_of_nonneg hge))
    refine R.le_trans (Rpf_pos e hu hge) (R.mul_le_mul_left' hK (R.exp_mono (R.neg_le_neg ?_)))
    refine R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le (invSucc_le_one 3)) hc0) (R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (mq c)]
      (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun _ => by simp only [RE.ev]; qeqA)) hpos)

/-! ## Box versions -/

section Box
variable (A : Nat) {C0 : Nat} {y0 : Q} (hy0 : Q.Le 0 y0)
  (hcos : ∀ y : R, R.Le (R.ofQ (-y0)) y → R.Le y (R.ofQ y0) → R.Le (R.ofQ (invSucc C0)) (R.cos y))

theorem gLp_bd {M : Nat} {z : R} (hz : R.Le (R.abs z) (R.ofQ (mq M))) :
    R.Le (norm (gLp A hy0 hcos z)) (R.ofQ (mq (cxB (eMF (ofR (R.ofQ (invSucc 1))) (ofR (R.ofQ 0)) M) * bPs A C0))) :=
  R.le_trans (norm_mul_le_of (rexp_bd _ hz)) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) (psiT_bd A hy0 hcos _))
    (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (cxB (eMF (ofR (R.ofQ (invSucc 1))) (ofR (R.ofQ 0)) M)))) (.const (mq (bPs A C0))))
      (e2 := .const (mq (cxB (eMF (ofR (R.ofQ (invSucc 1))) (ofR (R.ofQ 0)) M) * bPs A C0))) fun _ => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring)))

include hy0 hcos in
theorem gLp_uci {M : Nat} (hM : 1 ≤ M) (hMA : M ≤ A) : ∃ ω, UCI (gLp A hy0 hcos) M ω := by
  obtain ⟨ω1, h1⟩ := rexp_uci (invSucc 1) hM
  exact ⟨_, uci_mul_loc h1 (psL_uci A hy0 hcos hMA) (fun t ht => rexp_bd (invSucc 1) ht) (fun t _ => psiT_bd A hy0 hcos _)⟩

/-- **`R_ε` on the box**: `e^{−εz/2}G_L(z) − P_ε(z)`. -/
abbrev Rpl (e : Nat) (z : R) : Cx := ofR (wv e z) * gLp A hy0 hcos z + -PE e z

include hy0 hcos in
theorem Rpl_uci (e : Nat) {M : Nat} (hM : 1 ≤ M) (hMA : M ≤ A) : ∃ ω, UCI (Rpl A hy0 hcos e) M ω := by
  obtain ⟨ω1, h1⟩ := rexp_uci (-(hqe e)) hM
  obtain ⟨ω2, h2⟩ := gLp_uci A hy0 hcos hM hMA
  obtain ⟨ω3, h3⟩ := eEd_uci (cEp e) cmOne hM
  exact ⟨_, uci_add (uci_mul_loc h1 h2 (fun t ht => rexp_bd _ ht) (fun t ht => gLp_bd A hy0 hcos ht))
    (uci_neg (uci_cmul _ h3))⟩

include hy0 hcos in
theorem Rpl_eqv (e : Nat) {z : R} (hz : R.Le (R.abs z) (R.ofQ (mq A))) : Eqv (Rpl A hy0 hcos e z) (Rpf A e z) :=
  add_respects (mul_respects (eqv_refl _) (gL_eq A hy0 hcos hz)) (neg_respects (PE_eqv e z))

theorem Rpl_resp (e : Nat) (x y : R) (h : R.Eqv x y) : Eqv (Rpl A hy0 hcos e x) (Rpl A hy0 hcos e y) :=
  add_respects (mul_respects (ofR_respects' (R.exp_respects (R.mul_respects (R.eqv_refl _) h)))
    (mul_respects (ofR_respects' (R.exp_respects (R.mul_respects (R.eqv_refl _) h))) (psiT_resp A hy0 hcos (ofR_respects' h))))
    (neg_respects (mul_respects (eqv_refl _) (mul_respects (eE_resp _ _ _ _ h)
      (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (exp_respects (ofR_respects' h)))))))

end Box

end Cx

end TDLean.Constructive
