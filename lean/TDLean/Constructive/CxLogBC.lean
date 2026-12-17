/-
  TDLean.Constructive.CxLogBC -- **W386: `|log G| ≪ log A` on a disk where `G` is apart from `0` and `|G| ≤ A`**.

  The segment logarithm `L` of W383–384 needs a proof that its argument lies in the disk; to feed it to the Taylor
  expansion and Borel–Carathéodory (W385) it is made total by clamping onto a rational square inside the disk
  (`Cx.sqP`, `Cx.LogHyp.lgT`): the clamp is `1`-Lipschitz, the identity on the square, and keeps `L` holomorphic there.
  * `Cx.LogHyp.lgT_eq`, `Cx.LogHyp.lgT_hasDeriv`: on the inner disk `L_T = L` and `L_T′ = G′/G`;
  * `Cx.LogHyp.lgT_re_le`: `Re L_T ≤ log(2(K+1)A)` when `‖G‖ ≤ A`;
  * **`Cx.LogHyp.log_bc`**: **`‖L(x)‖ ≤ 4(log(2(K+1)A) + ε)(n+1) + ε`** on `‖x − c₀‖ ≤ θR₀` — the logarithm is bounded by
    the logarithm of the bound of `G`, whatever the (possibly tiny) apartness rate `K` contributes only inside a log.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLogF2
import TDLean.Constructive.CxBorelHolo
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

/-! ### Clamps are `1`-Lipschitz -/

theorem R.clampLo_lip (q : Q) (x y : R) : R.Le (R.abs (R.clampLo q x + -R.clampLo q y)) (R.abs (x + -y)) := fun n =>
  Q.le_trans (Q.abs_max_sub_le _ _ _) (Q.le_add_of_nonneg_right (add_nonneg (invSucc_nonneg n) (invSucc_nonneg n)))

theorem R.clampHi_lip (q : Q) (x y : R) : R.Le (R.abs (R.clampHi q x + -R.clampHi q y)) (R.abs (x + -y)) := fun n =>
  Q.le_trans (Q.abs_min_sub_le _ _ _) (Q.le_add_of_nonneg_right (add_nonneg (invSucc_nonneg n) (invSucc_nonneg n)))

theorem R.clampQ_lip (a b : Q) (x y : R) : R.Le (R.abs (R.clampQ a b x + -R.clampQ a b y)) (R.abs (x + -y)) :=
  R.le_trans (R.clampLo_lip a _ _) (R.clampHi_lip b _ _)

namespace Cx

/-! ### The projection onto a rational square -/

/-- **Clamp onto the square** `|Re − x₀| ≤ a`, `|Im − y₀| ≤ a`. -/
def sqP (x0 y0 a : Q) (w : Cx) : Cx :=
  ⟨R.clampQ (x0 + -a) (x0 + a) w.re, R.clampQ (y0 + -a) (y0 + a) w.im⟩

theorem sqP_respects (x0 y0 a : Q) {w w' : Cx} (h : Eqv w w') : Eqv (sqP x0 y0 a w) (sqP x0 y0 a w') :=
  ⟨R.clampQ_respects _ _ h.1, R.clampQ_respects _ _ h.2⟩

theorem sqP_lip (x0 y0 a : Q) (w w' : Cx) : R.Le (norm (sqP x0 y0 a w + -sqP x0 y0 a w')) (norm (w + -w')) :=
  R.add_le_add (R.clampQ_lip _ _ _ _) (R.clampQ_lip _ _ _ _)

theorem q_lohi2 (x0 a : Q) (ha : Q.Le 0 a) : Q.Le (x0 + -a) (x0 + a) := by
  have hn : Q.Le (-a) 0 := by
    unfold Q.Le at *; simp only [neg_num, neg_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at *
    omega
  exact Q.add_le_add (Q.le_refl x0) (Q.le_trans hn ha)

theorem sq_clamp_near {x0 a : Q} (ha : Q.Le 0 a) (x : R) :
    R.Le (R.abs (R.clampQ (x0 + -a) (x0 + a) x + -R.ofQ x0)) (R.ofQ a) := by
  have lo := R.clampQ_lo (x0 + -a) (x0 + a) x
  have hi := R.clampQ_hi (q_lohi2 x0 a ha) x
  refine R.abs_le_of_both (R.le_trans (R.add_le_add hi (R.le_refl _)) (R.le_of_eqv (RE.eqv []
    (e1 := .add (.const (x0 + a)) (.neg (.const x0))) (e2 := .const a) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; first | iring | (push_cast; iring))))
    (R.le_trans (R.neg_le_neg (R.add_le_add lo (R.le_refl _))) (R.le_of_eqv (RE.eqv []
      (e1 := .neg (.add (.const (x0 + -a)) (.neg (.const x0)))) (e2 := .const a) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; first | iring | (push_cast; iring))))

/-- The square lies in the `L¹`-ball of radius `2a`. -/
theorem sqP_near (x0 y0 a : Q) (ha : Q.Le 0 a) (w : Cx) :
    R.Le (norm (sqP x0 y0 a w + -ctr x0 y0)) (R.ofQ (a + a)) :=
  R.le_trans (R.add_le_add (sq_clamp_near ha w.re) (sq_clamp_near ha w.im)) (R.le_of_eqv (RE.eqv []
    (e1 := .add (.const a) (.const a)) (e2 := .const (a + a)) fun _ => Q.eqv_refl _))

theorem clamp_fix {x0 a : Q} (ha : Q.Le 0 a) {x : R} (h : R.Le (R.abs (x + -R.ofQ x0)) (R.ofQ a)) :
    R.Eqv (R.clampQ (x0 + -a) (x0 + a) x) x := by
  refine R.clampQ_eqv ?_ ?_
  · refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (x0 + -a)) (e2 := .add (.const x0) (.neg (.const a)))
      fun _ => Q.eqv_refl _)) (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.le_trans (R.le_trans
        (R.le_abs_self' (-(x + -R.ofQ x0))) (R.le_of_eqv (R.abs_neg_eqv _))) h))) (R.le_of_eqv (RE.eqv [x]
          (e1 := .add (.const x0) (.neg (.neg (.add (.var 0) (.neg (.const x0)))))) (e2 := .var 0) fun v => by qr2)))
  · refine R.le_trans (R.le_of_eqv (RE.eqv [x] (e1 := .var 0) (e2 := .add (.const x0) (.add (.var 0) (.neg (.const x0))))
      fun v => by qr2)) (R.le_trans (R.add_le_add (R.le_refl _) (R.le_trans (R.le_abs_self' _) h)) (R.le_of_eqv
        (RE.eqv [] (e1 := .add (.const x0) (.const a)) (e2 := .const (x0 + a)) fun _ => Q.eqv_refl _)))

/-- **On the square the clamp is the identity.** -/
theorem sqP_fix {x0 y0 a : Q} (ha : Q.Le 0 a) {w : Cx} (h : R.Le (norm (w + -ctr x0 y0)) (R.ofQ a)) :
    Eqv (sqP x0 y0 a w) w :=
  ⟨clamp_fix ha (R.le_trans (abs_re_le (w + -ctr x0 y0)) h), clamp_fix ha (R.le_trans (abs_im_le (w + -ctr x0 y0)) h)⟩

namespace LogHyp

variable (H : LogHyp)

theorem lgS_resp {z z' : Cx} (hz : DB H.c0 H.m z) (hz' : DB H.c0 H.m z') (h : Eqv z z') :
    Eqv (H.lgS hz) (H.lgS hz') :=
  eqv_symm (eqv_of_norm_sub (R.le_trans (H.lgS_lip hz' hz) (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _)
    (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (norm_zero_eqv (sub_zero_of (eqv_symm h))))))
    (RE.eqv [] (e1 := .mul (.const (mq (H.N + 1))) (.mul (.const (mq (lgK 1 2))) (.mul (.const (mq (6 * (H.K + 1) * H.B)))
      (.const 0)))) (e2 := .const 0) fun v => by qrlf)))))

/-- The Lipschitz constant of `L`. -/
abbrev LamL : Nat := (H.N + 1) * (lgK 1 2 * (6 * (H.K + 1) * H.B))

theorem lgS_lip' {z z' : Cx} (hz : DB H.c0 H.m z) (hz' : DB H.c0 H.m z') :
    R.Le (norm (H.lgS hz + -H.lgS hz')) (R.ofQ (mq H.LamL) * norm (z + -z')) :=
  R.le_trans (H.lgS_lip hz hz') (R.le_of_eqv (RE.eqv [norm (z + -z')]
    (e1 := .mul (.const (mq (H.N + 1))) (.mul (.const (mq (lgK 1 2))) (.mul (.const (mq (6 * (H.K + 1) * H.B))) (.var 0))))
    (e2 := .mul (.const (mq H.LamL)) (.var 0)) fun v => by qrlf))

section
variable {x0 y0 a : Q} (hD : ∀ w, DB H.c0 H.m (sqP x0 y0 a w))

/-- **The total logarithm**: `L` at the clamped point. -/
def lgT (w : Cx) : Cx := H.lgS (hD w)

theorem lgT_resp {w w' : Cx} (h : Eqv w w') : Eqv (H.lgT hD w) (H.lgT hD w') :=
  H.lgS_resp _ _ (sqP_respects _ _ _ h)

theorem lgT_lip (w w' : Cx) : R.Le (norm (H.lgT hD w + -H.lgT hD w')) (R.ofQ (mq H.LamL) * norm (w + -w')) :=
  R.le_trans (H.lgS_lip' _ _) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (sqP_lip _ _ _ _ _))

theorem rho_le_one (m : Nat) : Q.Le (mq 4 * rho m) (mq 4) := by
  unfold Q.Le mq ofInt rho invSucc; simp only [mul_num, mul_den]; push_cast; omega

theorem lgT_bd (w : Cx) : R.Le (norm (H.lgT hD w)) (R.ofQ (mq (H.LamL * 4))) := by
  have l := H.lgS_lip' (hD w) H.c0_D
  refine R.le_of_eqv_of_le (norm_respects (eqv_symm (eqv_trans (add_respects (eqv_refl _) (neg_respects (H.lgS_c0)))
    (eqv_symm (cz_eqv' _))))) (R.le_trans l (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
      (R.le_trans (hD w) (R.ofQ_le (rho_le_one _)))) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq H.LamL)) (.const (mq 4)))
        (e2 := .const (mq (H.LamL * 4))) fun v => by qrlf))))
where
  cz_eqv' (c : Cx) : Eqv c (c + -ofR (R.ofQ 0)) :=
    ⟨RE.eqv [c.re] (e1 := .var 0) (e2 := .add (.var 0) (.neg (.const 0))) fun v => by qr2,
     RE.eqv [c.im] (e1 := .var 0) (e2 := .add (.var 0) (.neg (.const 0))) fun v => by qr2⟩

/-- `L_T′ = G′/G` at the clamped point. -/
def lgTD (G' : Cx → Cx) (w : Cx) : Cx := G' (sqP x0 y0 a w) * inv (H.F (sqP x0 y0 a w)) (H.apF (hD w))

theorem lgTD_resp {G' : Cx → Cx} (hG'e : ∀ {a b : Cx}, Eqv a b → Eqv (G' a) (G' b)) {w w' : Cx} (h : Eqv w w') :
    Eqv (H.lgTD hD G' w) (H.lgTD hD G' w') :=
  mul_respects (hG'e (sqP_respects _ _ _ h)) (inv_resp (H.hFe (sqP_respects _ _ _ h)) _ _)

theorem lgTD_bd {G' : Cx → Cx} {BG : Nat} (hG' : ∀ w, DB H.c0 H.m w → R.Le (norm (G' w)) (R.ofQ (mq BG))) (w : Cx) :
    R.Le (norm (H.lgTD hD G' w)) (R.ofQ (mq (BG * (2 * (H.K + 1))))) :=
  R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (hG' _ (hD w)) (norm_inv_le _ _) (R.ofQ_le (ofInt_nonneg _))
    (norm_nonneg _)) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq BG)) (.const (mq (2 * (H.K + 1)))))
      (e2 := .const (mq (BG * (2 * (H.K + 1))))) fun v => by qrlf)))

/-- **On the inner disk `L_T = L`.** -/
theorem lgT_eq (hc : H.c0 = ctr x0 y0) (ha : Q.Le 0 a) {w : Cx} (hw : DB H.c0 H.m w)
    (hsq : R.Le (norm (w + -ctr x0 y0)) (R.ofQ a)) : Eqv (H.lgT hD w) (H.lgS hw) :=
  H.lgS_resp _ _ (sqP_fix ha hsq)

/-- **`L_T′ = G′/G` on the inner disk.** -/
theorem lgT_hasDeriv (hc : H.c0 = ctr x0 y0) (ha : Q.Le 0 a) {mT : Nat}
    (hin : ∀ w, DB H.c0 mT w → DB H.c0 H.m w ∧ R.Le (norm (w + -ctr x0 y0)) (R.ofQ a))
    (G' : Cx → Cx) (hG'e : ∀ {a b : Cx}, Eqv a b → Eqv (G' a) (G' b)) {ωF : Nat → Nat}
    (hder : HasDerivOnD (DB H.c0 H.m) (fun z _ => H.F z) (fun z _ => G' z) ωF) :
    HasDerivOnD (DB H.c0 mT) (fun w _ => H.lgT hD w) (fun w _ => H.lgTD hD G' w)
      (fun k => ωF (H.kkL k) + (lgW 1 2 (H.kkL k) + 1) * (2 * (H.K + 1) * (H.B + 1)) + H.Mloc) := by
  intro k z h hz hzh hh
  have d := H.lgS_hasDeriv G' hder k z h (hin z hz).1 (hin _ hzh).1 hh
  have e1 := H.lgT_eq hD hc ha (hin _ hzh).1 (hin _ hzh).2
  have e0 := H.lgT_eq hD hc ha (hin z hz).1 (hin z hz).2
  have eD : Eqv (H.lgTD hD G' z) (G' z * inv (H.F z) (H.apF (hin z hz).1)) :=
    mul_respects (hG'e (sqP_fix ha (hin z hz).2)) (inv_resp (H.hFe (sqP_fix ha (hin z hz).2)) _ _)
  exact R.le_of_eqv_of_le (norm_respects (add_respects (add_respects e1 (neg_respects e0))
    (neg_respects (mul_respects eD (eqv_refl _))))) d

/-- **`Re L_T ≤ log(2(K+1)A)`** when `‖G‖ ≤ A` (`A ≥ 1`) on the disk. -/
theorem lgT_re_le {A : Nat} (hA1 : 1 ≤ A) (hA : ∀ w, DB H.c0 H.m w → R.Le (norm (H.F w)) (R.ofQ (mq A))) (w : Cx) :
    R.Le (H.lgT hD w).re (R.lnat (A * (2 * (H.K + 1)) - 1)) := by
  refine R.le_of_exp_le (R.le_trans (H.lgS_re_le (hD w) (hA _ (hD w))) (R.le_of_eqv (R.eqv_symm (R.eqv_trans (R.exp_lnat _)
    (R.ofQ_eqv ?_)))))
  rw [show A * (2 * (H.K + 1)) - 1 + 1 = A * (2 * (H.K + 1)) by
    have : 1 ≤ A * (2 * (H.K + 1)) := Nat.le_trans hA1 (Nat.le_mul_of_pos_right _ (by omega))
    omega]
  exact Q.eqv_refl _

theorem q_lipk (c k : Nat) : Q.Le (mq c * invSucc (c * (k + 1))) (invSucc k) := by
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring_nf; omega

/-- **The logarithm is bounded by the logarithm of the bound** (Borel–Carathéodory for `L_T`): with `‖G‖ ≤ A` and
  `‖G′‖ ≤ B_G` on the disk, `‖L(x)‖ ≤ 4(log(2(K+1)A) + ε)(n+1) + ε` on `‖x − c₀‖ ≤ θR₀`, `2R₀ ≤ 1/(4m_T+4)`,
  `ε = 4c_R(m_T, 4Λ, K_t+1)` (`Λ` the Lipschitz constant of `L`). -/
theorem log_bc {x0 y0 a : Q} (hD : ∀ w, DB H.c0 H.m (sqP x0 y0 a w)) (hc : H.c0 = ctr x0 y0) (ha : Q.Le 0 a)
    {mT mB Kt n A BG : Nat}
    (hin : ∀ w, DB H.c0 mT w → DB H.c0 H.m w ∧ R.Le (norm (w + -ctr x0 y0)) (R.ofQ a))
    (G' : Cx → Cx) (hG'e : ∀ {a b : Cx}, Eqv a b → Eqv (G' a) (G' b)) {ωF : Nat → Nat}
    (hder : HasDerivOnD (DB H.c0 H.m) (fun z _ => H.F z) (fun z _ => G' z) ωF)
    (hG' : ∀ w, DB H.c0 H.m w → R.Le (norm (G' w)) (R.ofQ (mq BG)))
    (hA1 : 1 ≤ A) (hA : ∀ w, DB H.c0 H.m w → R.Le (norm (H.F w)) (R.ofQ (mq A)))
    {R0 θ : Q} (hR00 : Q.Le 0 R0) (hR0 : Q.Le (mq 2 * R0) (invSucc (4 * mT + 3))) (hθ0 : Q.Le 0 θ)
    (hθ : R.Le (R.ofQ θ + R.ofQ (invSucc n)) (R.ofQ 1)) (hθ1 : Q.Le θ 1) (hK : 2 * Kt < 2 ^ mB)
    {x : Cx} (hx : R.Le (norm (x + -H.c0)) (R.ofQ θ * R.ofQ R0)) :
    R.Le (norm (H.lgT hD x))
      (R.ofQ (mq 4) * (R.lnat (A * (2 * (H.K + 1)) - 1) + R.ofQ ((cR mT (H.LamL * 4) (Kt + 1) + cR mT (H.LamL * 4) (Kt + 1)) +
        (cR mT (H.LamL * 4) (Kt + 1) + cR mT (H.LamL * 4) (Kt + 1)))) * R.ofQ (mq (n + 1)) +
        R.ofQ ((cR mT (H.LamL * 4) (Kt + 1) + cR mT (H.LamL * 4) (Kt + 1)) +
          (cR mT (H.LamL * 4) (Kt + 1) + cR mT (H.LamL * 4) (Kt + 1)))) := by
  have h0 : Eqv (H.lgT hD H.c0) (ofR (R.ofQ 0)) := by
    have hcc : R.Le (norm (H.c0 + -ctr x0 y0)) (R.ofQ a) := by
      rw [hc]; exact R.le_trans (R.le_of_eqv (norm_zero_eqv (sub_self_zero _))) (R.ofQ_le ha)
    exact eqv_trans (H.lgT_eq hD hc ha H.c0_D hcc) H.lgS_c0
  exact holo_bc (m := mT) (mB := mB) (K := Kt) (n := n) (z0 := H.c0) (F := H.lgT hD) (F' := H.lgTD hD G')
    (BF := H.LamL * 4) (BF' := BG * (2 * (H.K + 1))) (BS := H.LamL * 4) (ωu := fun k => H.LamL * (k + 1))
    (H.lgT_hasDeriv hD hc ha hin G' hG'e hder) (fun h => H.lgT_resp hD h) (fun h => H.lgTD_resp hD hG'e h)
    (fun w _ => H.lgT_bd hD w) (fun w _ => H.lgTD_bd hD hG' w)
    (fun k z w _ _ hzw => R.le_trans (H.lgT_lip hD z w) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hzw)
      (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq H.LamL)) (.const (invSucc (H.LamL * (k + 1)))))
        (e2 := .const (mq H.LamL * invSucc (H.LamL * (k + 1)))) fun _ => Q.eqv_refl _)) (R.ofQ_le (q_lipk _ _)))))
    (fun w _ => H.lgT_bd hD w) h0 hR00 hR0 hθ0 hθ hθ1 (R.lnat_nonneg _) (fun w _ => H.lgT_re_le hD hA1 hA w) hK hx

end

end LogHyp

end Cx

end TDLean.Constructive
