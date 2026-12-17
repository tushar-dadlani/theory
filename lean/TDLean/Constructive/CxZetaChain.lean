/-
  TDLean.Constructive.CxZetaChain -- **W389: the chain for `G = (s−1)ζ` in a zero-free half-plane**.

  Under `Cx.ZeroFreeHalfPlaneU σ₀` (uniform apartness with an unknown rate), for the strip piece
  `Reg = {σ_L ≤ Re ≤ 3, |Im − y₀| ≤ 1}`, `σ_L = σ₀ + 1/(m₀+1)`:
  * `Cx.clR`, `Cx.Gz`, `Cx.Gz'`: `G` and `G′ = η + (s−1)η′` made total by clamping onto the strip piece;
  * `Cx.zeta1_hasDerivE`: the derivative of `G`, by the product rule;
  * `Cx.zeta1_start`: `|G(2 + iy₀)| ≥ 1/12` (`Cx.G_right`);
  * **`Cx.zeta_chain_low`**: at every point `s` of the strip piece within `θR₀` of the `J`-th centre `2 − Jθ R₀ + iy₀` (the
    disks staying in the strip),

      **`|(s−1)ζ(s)| ≥ 1/(stepK (iterK 11 A J) A 1 + 1)`**, `A = 1 + (S+5)·η_B` (`S ≥ |y₀|`),

    a bound polynomial in `A`, with an exponent depending only on the number of steps `J` (i.e. on the distance to
    `σ_L`), and **not** on the unknown apartness rate.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRegLip
import TDLean.Constructive.CxMertensG
import TDLean.Constructive.CxPsiHolo
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ### The clamp onto the strip piece -/

/-- Clamp onto `σ_L ≤ Re ≤ 3`, `y₀ − 1 ≤ Im ≤ y₀ + 1`. -/
def clR (σL y0 : Q) (w : Cx) : Cx := ⟨R.clampQ σL 3 w.re, R.clampQ (y0 + -1) (y0 + 1) w.im⟩

theorem clR_resp (σL y0 : Q) {w w' : Cx} (h : Eqv w w') : Eqv (clR σL y0 w) (clR σL y0 w') :=
  ⟨R.clampQ_respects _ _ h.1, R.clampQ_respects _ _ h.2⟩

theorem q_ylo (y0 : Q) : Q.Le (y0 + -1) (y0 + 1) := Q.add_le_add (Q.le_refl y0) (by decide)

theorem abs_clamp_le {a b B : Q} (hab : Q.Le a b) (hb : Q.Le b B) (ha : Q.Le (-a) B) (x : R) :
    R.Le (R.abs (R.clampQ a b x)) (R.ofQ B) :=
  R.abs_le_of_both (R.le_trans (R.clampQ_hi hab x) (R.ofQ_le hb))
    (R.le_trans (R.neg_le_neg (R.clampQ_lo a b x)) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const a))
      (e2 := .const (-a)) fun _ => Q.eqv_refl _)) (R.ofQ_le ha)))

theorem q_im_hi {y0 : Q} {Sy : Nat} (hy : Q.Le (Q.abs y0) (mq Sy)) : Q.Le (y0 + 1) (mq (Sy + 1)) ∧ Q.Le (-(y0 + -1)) (mq (Sy + 1)) := by
  have e1 : Q.Eqv (mq Sy + 1) (mq (Sy + 1)) := by unfold Q.Eqv mq ofInt; simp only [add_num, add_den,
    show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring
  have e2 : Q.Eqv (-(y0 + -1)) (-y0 + 1) := by unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring
  refine ⟨Q.le_trans (Q.add_le_add (Q.le_trans (Q.le_abs_self y0) hy) (Q.le_refl 1)) (Q.le_of_eqv e1), ?_⟩
  exact Q.le_trans (Q.le_of_eqv e2) (Q.le_trans (Q.add_le_add (Q.le_trans (Q.le_abs_self (-y0))
    (Q.le_trans (Q.le_of_eqv (Q.abs_neg y0)) hy)) (Q.le_refl 1)) (Q.le_of_eqv e1))

theorem clR_norm {σL y0 : Q} {Sy : Nat} (h0 : Q.Le 0 σL) (h3 : Q.Le σL 3) (hy : Q.Le (Q.abs y0) (mq Sy)) (w : Cx) :
    R.Le (norm (clR σL y0 w)) (R.ofQ (mq (Sy + 4))) := by
  have hre : R.Le (R.abs (R.clampQ σL 3 w.re)) (R.ofQ 3) :=
    abs_clamp_le h3 (Q.le_refl _) (Q.le_trans (by unfold Q.Le at *; simp only [neg_num, neg_den,
      show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at *; omega) (show Q.Le 0 3 by decide)) w.re
  have him := abs_clamp_le (q_ylo y0) (q_im_hi hy).1 (q_im_hi hy).2 w.im
  exact R.le_trans (R.add_le_add hre him) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 3) (.const (mq (Sy + 1))))
    (e2 := .const (mq (Sy + 4))) fun v => by simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den,
      show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]; push_cast; iring))

theorem clR_strip {σL y0 : Q} {j : Nat} (hj : Q.Le (invSucc j) σL) (w : Cx) : ZStrip j (clR σL y0 w) :=
  R.le_trans (R.ofQ_le hj) (R.clampQ_lo σL 3 w.re)

theorem im_band {y0 : Q} {y : R} (h : R.Le (R.abs (y + -R.ofQ y0)) (R.ofQ 1)) :
    R.Le (R.ofQ (y0 + -1)) y ∧ R.Le y (R.ofQ (y0 + 1)) := by
  constructor
  · refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (y0 + -1)) (e2 := .add (.const y0) (.neg (.const 1)))
      fun _ => Q.eqv_refl _)) (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.le_trans (R.le_trans
        (R.le_abs_self' (-(y + -R.ofQ y0))) (R.le_of_eqv (R.abs_neg_eqv _))) h))) (R.le_of_eqv (RE.eqv [y]
          (e1 := .add (.const y0) (.neg (.neg (.add (.var 0) (.neg (.const y0)))))) (e2 := .var 0) fun v => by qr2)))
  · refine R.le_trans (R.le_of_eqv (RE.eqv [y] (e1 := .var 0) (e2 := .add (.const y0) (.add (.var 0) (.neg (.const y0))))
      fun v => by qr2)) (R.le_trans (R.add_le_add (R.le_refl _) (R.le_trans (R.le_abs_self' _) h)) (R.le_of_eqv
        (RE.eqv [] (e1 := .add (.const y0) (.const 1)) (e2 := .const (y0 + 1)) fun _ => Q.eqv_refl _)))

theorem clR_fix {σL y0 : Q} {w : Cx} (hw : Reg σL y0 w) : Eqv (clR σL y0 w) w :=
  ⟨R.clampQ_eqv hw.1 hw.2.1, R.clampQ_eqv (im_band hw.2.2).1 (im_band hw.2.2).2⟩

/-! ### `G` and `G′`, total -/

section
variable {σL y0 : Q} {j Sy : Nat} (hj : Q.Le (invSucc j) σL) (h0 : Q.Le 0 σL) (h3 : Q.Le σL 3)
  (hy : Q.Le (Q.abs y0) (mq Sy))

/-- **`G = (s−1)ζ`, total.** -/
def Gz (w : Cx) : Cx := zeta1 j (Sy + 4) (clR σL y0 w) (clR_strip hj w) (clR_norm h0 h3 hy w)

/-- **`G′ = η + (s−1)η′`, total.** -/
def Gz' (w : Cx) : Cx :=
  ofR (R.ofQ 0) + (ofR (R.ofQ 1) * eta j (Sy + 4) (clR σL y0 w) (clR_strip hj w) (clR_norm h0 h3 hy w) +
    (clR σL y0 w + -ofR (R.ofQ 1)) * etaD j (Sy + 4) (clR σL y0 w) (clR_strip hj w) (clR_norm h0 h3 hy w))

theorem Gz_resp {w w' : Cx} (h : Eqv w w') : Eqv (Gz hj h0 h3 hy w) (Gz hj h0 h3 hy w') :=
  zeta1_resp _ _ _ _ (clR_resp _ _ h)

theorem Gz'_resp {w w' : Cx} (h : Eqv w w') : Eqv (Gz' hj h0 h3 hy w) (Gz' hj h0 h3 hy w') :=
  add_respects (eqv_refl _) (add_respects (mul_respects (eqv_refl _) (eta_eqv _ _ _ _ (clR_resp _ _ h)))
    (mul_respects (add_respects (clR_resp _ _ h) (eqv_refl _)) (etaD_eqv _ _ _ _ (clR_resp _ _ h))))

end

/-- **The derivative of `G`**, by the product rule on `1 + (s−1)η`. -/
theorem zeta1_hasDerivE (j S : Nat) : ∃ ω, HasDerivOnD (EDom j S) (fun z hz => zeta1 j S z hz.1 hz.2)
    (fun z hz => ofR (R.ofQ 0) + (ofR (R.ofQ 1) * eta j S z hz.1 hz.2 + (z + -ofR (R.ofQ 1)) * etaD j S z hz.1 hz.2)) ω :=
  ⟨_, addD (const_hasDerivOnD _ (ofR (R.ofQ 1))) (mulD (sub1_hasDerivOnD _) (eta_hasDeriv j S)
    (BF := S + 1) (BF' := 1) (BG := etaB j S) (BG' := etaDB j S)
    (fun z hz => bd_add hz.2 (bd_neg one_le_mq1)) (fun _ _ => one_le_mq1)
    (fun z hz => eta_norm_le hz.1 hz.2) (fun z hz => etaD_norm_le hz.1 hz.2))⟩

theorem reg_resp {σL y0 : Q} {a b : Cx} (h : Eqv a b) (ha : Reg σL y0 a) : Reg σL y0 b :=
  ⟨R.le_trans ha.1 (R.le_of_eqv h.1), R.le_trans (R.le_of_eqv (R.eqv_symm h.1)) ha.2.1,
    R.le_trans (R.le_of_eqv (R.abs_respects (R.add_respects (R.eqv_symm h.2) (R.eqv_refl _)))) ha.2.2⟩

section
variable {σL y0 : Q} {j Sy : Nat} (hj : Q.Le (invSucc j) σL) (h0 : Q.Le 0 σL) (h3 : Q.Le σL 3)
  (hy : Q.Le (Q.abs y0) (mq Sy))

include hj h0 h3 hy in
theorem reg_edom {w : Cx} (hw : Reg σL y0 w) : EDom j (Sy + 4) w :=
  ⟨R.le_trans (clR_strip hj w) (R.le_of_eqv (clR_fix hw).1),
    R.le_of_eqv_of_le (norm_respects (eqv_symm (clR_fix hw))) (clR_norm h0 h3 hy w)⟩

theorem Gz_eq {w : Cx} (hw : Reg σL y0 w) {j' S' : Nat} (hs : ZStrip j' w) (hS : R.Le (norm w) (R.ofQ (mq S'))) :
    Eqv (Gz hj h0 h3 hy w) (zeta1 j' S' w hs hS) :=
  zeta1_resp _ _ _ _ (clR_fix hw)

theorem Gz'_eq {w : Cx} (hw : Reg σL y0 w) :
    Eqv (Gz' hj h0 h3 hy w) (ofR (R.ofQ 0) + (ofR (R.ofQ 1) * eta j (Sy + 4) w (reg_edom hj h0 h3 hy hw).1 (reg_edom hj h0 h3 hy hw).2 +
      (w + -ofR (R.ofQ 1)) * etaD j (Sy + 4) w (reg_edom hj h0 h3 hy hw).1 (reg_edom hj h0 h3 hy hw).2)) :=
  add_respects (eqv_refl _) (add_respects (mul_respects (eqv_refl _) (eta_eqv _ _ _ _ (clR_fix hw)))
    (mul_respects (add_respects (clR_fix hw) (eqv_refl _)) (etaD_eqv _ _ _ _ (clR_fix hw))))

/-- **`G` is differentiable on the strip piece.** -/
theorem Gz_der {ω : Nat → Nat} (hd : HasDerivOnD (EDom j (Sy + 4)) (fun z hz => zeta1 j (Sy + 4) z hz.1 hz.2)
    (fun z hz => ofR (R.ofQ 0) + (ofR (R.ofQ 1) * eta j (Sy + 4) z hz.1 hz.2 + (z + -ofR (R.ofQ 1)) * etaD j (Sy + 4) z hz.1 hz.2)) ω) :
    HasDerivOnD (Reg σL y0) (fun z _ => Gz hj h0 h3 hy z) (fun z _ => Gz' hj h0 h3 hy z) ω := by
  intro k z h hz hzh hh
  have d := hd k z h (reg_edom hj h0 h3 hy hz) (reg_edom hj h0 h3 hy hzh) hh
  exact R.le_of_eqv_of_le (norm_respects (add_respects (add_respects (Gz_eq hj h0 h3 hy hzh _ _)
    (neg_respects (Gz_eq hj h0 h3 hy hz _ _))) (neg_respects (mul_respects (Gz'_eq hj h0 h3 hy hz) (eqv_refl _))))) d

theorem Gz_bd (w : Cx) : R.Le (norm (Gz hj h0 h3 hy w)) (R.ofQ (mq (1 + (Sy + 4 + 1) * etaB j (Sy + 4)))) :=
  bd_add one_le_mq1 (bd_mul (bd_add (clR_norm h0 h3 hy w) (bd_neg one_le_mq1)) (eta_norm_le _ _))

theorem norm_zero_le : R.Le (norm (ofR (R.ofQ 0))) (R.ofQ (mq 0)) :=
  R.le_trans (R.le_of_eqv (norm_zero_eqv (eqv_refl _))) (R.ofQ_le (ofInt_nonneg 0))

theorem Gz'_bd (w : Cx) :
    R.Le (norm (Gz' hj h0 h3 hy w)) (R.ofQ (mq (0 + (1 * etaB j (Sy + 4) + (Sy + 4 + 1) * etaDB j (Sy + 4))))) :=
  bd_add norm_zero_le (bd_add (bd_mul one_le_mq1 (eta_norm_le _ _)) (bd_mul (bd_add (clR_norm h0 h3 hy w)
    (bd_neg one_le_mq1)) (etaD_norm_le _ _)))

end

theorem q_twelve : Q.Le (invSucc 11) (invSucc (2 * (0 + 2) + 2 - 1) * invSucc 1) := by unfold Q.Le invSucc; decide

/-- **The start**: `|G(2 + iy₀)| ≥ 1/12`. -/
theorem zeta1_start {j S : Nat} {y0 : Q} (hs : ZStrip j (ctr 2 y0)) (hS : R.Le (norm (ctr 2 y0)) (R.ofQ (mq S))) :
    R.Le (R.ofQ (invSucc 11)) (norm (zeta1 j S (ctr 2 y0) hs hS)) := by
  have hz : ZHalf 0 (ctr 2 y0) := R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.const (invSucc 0))) (e2 := .const 2)
    fun v => by simp only [RE.ev]; unfold Q.Eqv invSucc; decide)
  have h1 : ZStrip 1 (ctr 2 y0) := R.ofQ_le (by unfold Q.Le invSucc; decide)
  have hk : R.Le (R.ofQ 1) (norm (ctr 2 y0 + -ofR (R.ofQ 1))) := by
    show R.Le _ (R.abs (R.ofQ 2 + -R.ofQ 1) + R.abs (R.ofQ y0 + -R.ofQ 0))
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1) (e2 := .add (.abs (.add (.const 2) (.neg (.const 1)))) (.const 0))
      fun v => by simp only [RE.ev]; unfold Q.Eqv Q.abs; decide)) (R.add_le_add (R.le_refl _) (R.abs_nonneg _))
  have g : R.Le (R.ofQ (invSucc (2 * (0 + 2) + 2 - 1) * invSucc 1)) (norm (zeta1 1 S (ctr 2 y0) h1 hS)) :=
    G_right (j := 0) (S := S) hz hk h1 hS
  exact R.le_trans (R.ofQ_le q_twelve) (R.le_trans g (R.le_of_eqv (norm_respects (zeta1_resp h1 hS hs hS (eqv_refl _)))))

/-- **The chain for `(s−1)ζ`**: under a uniform zero-free half-plane `Re s > σ₀`, at every point `s` of the strip piece
  `σ_L ≤ Re s ≤ 3`, `|Im s − y₀| ≤ 1` (`σ_L = σ₀ + 1/(m₀+1)`) within `θR₀` of the `J`-th centre `2 − JθR₀ + iy₀`:
  `|(s−1)ζ(s)| ≥ 1/(stepK (iterK 11 A J) A 1 + 1)`, `A = 1 + (S+5)η_B`, `S ≥ |y₀|` — independent of the apartness rate. -/
theorem zeta_chain_low {σ0 : Q} (hz : ZeroFreeHalfPlaneU (R.ofQ σ0)) {m0 j Sy m : Nat} {y0 : Q}
    (hj : Q.Le (invSucc j) (σ0 + invSucc m0)) (h0 : Q.Le 0 (σ0 + invSucc m0)) (h1 : Q.Le (σ0 + invSucc m0) 1)
    (hm : Q.Le (mq 4 * rho m) 1) (hy : Q.Le (Q.abs y0) (mq Sy)) (J : Nat)
    (hrange : ∀ i, i ≤ J → Q.Le ((σ0 + invSucc m0) + mq 4 * rho m) (2 + -(mq i * (invSucc 1 * invSucc (8 * (2 * m + 1) + 7)))) ∧
      Q.Le ((2 + -(mq i * (invSucc 1 * invSucc (8 * (2 * m + 1) + 7)))) + mq 4 * rho m) 3)
    {s : Cx} (hs : Reg (σ0 + invSucc m0) y0 s)
    (hsJ : R.Le (norm (s + -ctr (2 + -(mq J * (invSucc 1 * invSucc (8 * (2 * m + 1) + 7)))) y0))
      (R.ofQ (invSucc 1 * invSucc (8 * (2 * m + 1) + 7))))
    {j' S' : Nat} (hs' : ZStrip j' s) (hS' : R.Le (norm s) (R.ofQ (mq S'))) :
    R.Le (R.ofQ (invSucc (stepK (iterK 11 (1 + (Sy + 4 + 1) * etaB j (Sy + 4)) J) (1 + (Sy + 4 + 1) * etaB j (Sy + 4)) 1)))
      (norm (zeta1 j' S' s hs' hS')) := by
  have h3 : Q.Le (σ0 + invSucc m0) 3 := Q.le_trans h1 (by decide)
  obtain ⟨K, hK⟩ := hz m0 (Sy + 4)
  obtain ⟨ω, hd⟩ := zeta1_hasDerivE j (Sy + 4)
  have hder := Gz_der hj h0 h3 hy hd
  have low : ∀ w, Reg (σ0 + invSucc m0) y0 w → R.Le (R.ofQ (invSucc K)) (norm (Gz hj h0 h3 hy w)) := fun w _ =>
    hK j (Sy + 4) (clR (σ0 + invSucc m0) y0 w) (clR_strip hj w) (clR_norm h0 h3 hy w) (clR_norm h0 h3 hy w)
      (R.le_trans (R.le_of_eqv R.ofQ_add) (R.clampQ_lo _ _ _))
  have lip : ∀ w w', Reg (σ0 + invSucc m0) y0 w → Reg (σ0 + invSucc m0) y0 w' →
      R.Le (norm (Gz hj h0 h3 hy w + -Gz hj h0 h3 hy w'))
        (R.ofQ (mq (0 + (1 * etaB j (Sy + 4) + (Sy + 4 + 1) * etaDB j (Sy + 4)) + 1)) * norm (w + -w')) :=
    fun w w' hw hw' => reg_lip h0 (fun h => Gz_resp hj h0 h3 hy h)
      (fun a b ha hb hab => deriv_lip (fun h ha => reg_resp h ha) hder (fun z _ => Gz'_bd hj h0 h3 hy z)
        (fun h => Gz_resp hj h0 h3 hy h) ha hb hab) hw hw'
  let C : ChainHyp := ⟨Gz hj h0 h3 hy, Gz' hj h0 h3 hy, σ0 + invSucc m0, y0, m, K,
    0 + (1 * etaB j (Sy + 4) + (Sy + 4 + 1) * etaDB j (Sy + 4)) + 1, 0 + (1 * etaB j (Sy + 4) + (Sy + 4 + 1) * etaDB j (Sy + 4)),
    1 + (Sy + 4 + 1) * etaB j (Sy + 4), ω, fun h => Gz_resp hj h0 h3 hy h, fun h => Gz'_resp hj h0 h3 hy h, hm, by omega,
    low, lip, fun w _ => Gz_bd hj h0 h3 hy w, fun w _ => Gz'_bd hj h0 h3 hy w, hder⟩
  have hc2 : Reg (σ0 + invSucc m0) y0 (ctr 2 y0) :=
    ⟨R.ofQ_le (Q.le_trans h1 (by decide)), R.ofQ_le (by decide), R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects
      (RE.eqv [] (e1 := .add (.const y0) (.neg (.const y0))) (e2 := .const 0) fun v => by qr2)) (R.abs_of_nonneg (R.le_refl _))))
      (R.ofQ_le (by decide))⟩
  have hk0 : R.Le (R.ofQ (invSucc 11)) (norm (C.G (ctr 2 y0))) :=
    R.le_of_le_of_eqv (zeta1_start (reg_edom hj h0 h3 hy hc2).1 (reg_edom hj h0 h3 hy hc2).2)
      (norm_respects (eqv_symm (Gz_eq hj h0 h3 hy hc2 _ _)))
  have hcJ := C.chain_low 2 hk0 J hrange J (Nat.le_succ J)
  obtain ⟨hlo, hhi⟩ := hrange J (Nat.le_refl J)
  have fin := C.chain_step _ hlo hhi hcJ hsJ
  exact R.le_of_le_of_eqv fin (norm_respects (Gz_eq hj h0 h3 hy hs hs' hS'))

/-- **The chain for `(s−1)ζ`, with any bound `A` for `|G|` on the strip piece**: under a uniform zero-free half-plane `Re s > σ₀`, at every point `s` of the strip piece
  `σ_L ≤ Re s ≤ 3`, `|Im s − y₀| ≤ 1` (`σ_L = σ₀ + 1/(m₀+1)`) within `θR₀` of the `J`-th centre `2 − JθR₀ + iy₀`:
  `|(s−1)ζ(s)| ≥ 1/(stepK (iterK 11 A J) A 1 + 1)`, `A = 1 + (S+5)η_B`, `S ≥ |y₀|` — independent of the apartness rate. -/
theorem zeta_chain_gen {σ0 : Q} (hz : ZeroFreeHalfPlaneU (R.ofQ σ0)) {m0 j Sy m : Nat} {y0 : Q}
    (hj : Q.Le (invSucc j) (σ0 + invSucc m0)) (h0 : Q.Le 0 (σ0 + invSucc m0)) (h1 : Q.Le (σ0 + invSucc m0) 1)
    (h3 : Q.Le (σ0 + invSucc m0) 3)
    (hm : Q.Le (mq 4 * rho m) 1) (hy : Q.Le (Q.abs y0) (mq Sy)) {A : Nat} (hA1 : 1 ≤ A)
    (hA : ∀ w, Reg (σ0 + invSucc m0) y0 w → R.Le (norm (Gz hj h0 h3 hy w)) (R.ofQ (mq A))) (J : Nat)
    (hrange : ∀ i, i ≤ J → Q.Le ((σ0 + invSucc m0) + mq 4 * rho m) (2 + -(mq i * (invSucc 1 * invSucc (8 * (2 * m + 1) + 7)))) ∧
      Q.Le ((2 + -(mq i * (invSucc 1 * invSucc (8 * (2 * m + 1) + 7)))) + mq 4 * rho m) 3)
    {s : Cx} (hs : Reg (σ0 + invSucc m0) y0 s)
    (hsJ : R.Le (norm (s + -ctr (2 + -(mq J * (invSucc 1 * invSucc (8 * (2 * m + 1) + 7)))) y0))
      (R.ofQ (invSucc 1 * invSucc (8 * (2 * m + 1) + 7))))
    {j' S' : Nat} (hs' : ZStrip j' s) (hS' : R.Le (norm s) (R.ofQ (mq S'))) :
    R.Le (R.ofQ (invSucc (stepK (iterK 11 A J) A 1)))
      (norm (zeta1 j' S' s hs' hS')) := by
  obtain ⟨K, hK⟩ := hz m0 (Sy + 4)
  obtain ⟨ω, hd⟩ := zeta1_hasDerivE j (Sy + 4)
  have hder := Gz_der hj h0 h3 hy hd
  have low : ∀ w, Reg (σ0 + invSucc m0) y0 w → R.Le (R.ofQ (invSucc K)) (norm (Gz hj h0 h3 hy w)) := fun w _ =>
    hK j (Sy + 4) (clR (σ0 + invSucc m0) y0 w) (clR_strip hj w) (clR_norm h0 h3 hy w) (clR_norm h0 h3 hy w)
      (R.le_trans (R.le_of_eqv R.ofQ_add) (R.clampQ_lo _ _ _))
  have lip : ∀ w w', Reg (σ0 + invSucc m0) y0 w → Reg (σ0 + invSucc m0) y0 w' →
      R.Le (norm (Gz hj h0 h3 hy w + -Gz hj h0 h3 hy w'))
        (R.ofQ (mq (0 + (1 * etaB j (Sy + 4) + (Sy + 4 + 1) * etaDB j (Sy + 4)) + 1)) * norm (w + -w')) :=
    fun w w' hw hw' => reg_lip h0 (fun h => Gz_resp hj h0 h3 hy h)
      (fun a b ha hb hab => deriv_lip (fun h ha => reg_resp h ha) hder (fun z _ => Gz'_bd hj h0 h3 hy z)
        (fun h => Gz_resp hj h0 h3 hy h) ha hb hab) hw hw'
  let C : ChainHyp := ⟨Gz hj h0 h3 hy, Gz' hj h0 h3 hy, σ0 + invSucc m0, y0, m, K,
    0 + (1 * etaB j (Sy + 4) + (Sy + 4 + 1) * etaDB j (Sy + 4)) + 1, 0 + (1 * etaB j (Sy + 4) + (Sy + 4 + 1) * etaDB j (Sy + 4)),
    A, ω, fun h => Gz_resp hj h0 h3 hy h, fun h => Gz'_resp hj h0 h3 hy h, hm, hA1,
    low, lip, hA, fun w _ => Gz'_bd hj h0 h3 hy w, hder⟩
  have hc2 : Reg (σ0 + invSucc m0) y0 (ctr 2 y0) :=
    ⟨R.ofQ_le (Q.le_trans h1 (by decide)), R.ofQ_le (by decide), R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects
      (RE.eqv [] (e1 := .add (.const y0) (.neg (.const y0))) (e2 := .const 0) fun v => by qr2)) (R.abs_of_nonneg (R.le_refl _))))
      (R.ofQ_le (by decide))⟩
  have hk0 : R.Le (R.ofQ (invSucc 11)) (norm (C.G (ctr 2 y0))) :=
    R.le_of_le_of_eqv (zeta1_start (reg_edom hj h0 h3 hy hc2).1 (reg_edom hj h0 h3 hy hc2).2)
      (norm_respects (eqv_symm (Gz_eq hj h0 h3 hy hc2 _ _)))
  have hcJ := C.chain_low 2 hk0 J hrange J (Nat.le_succ J)
  obtain ⟨hlo, hhi⟩ := hrange J (Nat.le_refl J)
  have fin := C.chain_step _ hlo hhi hcJ hsJ
  exact R.le_of_le_of_eqv fin (norm_respects (Gz_eq hj h0 h3 hy hs hs' hS'))

/-- The degree bound of `Cx.zeta_poly_bound` at radius `S + 4`. -/
abbrev Npoly (j Sy : Nat) : Nat := (2 * Kb1 (Sy + 4) * (j + 1) + 1) ^ (j + 1) + (Sy + 4)

/-- **The polynomial bound** `|G| ≤ (S+5)(2(N+1) + 4(N+2) + 1)` on the strip piece at heights `y₀ ≥ 2`. -/
theorem Gz_poly_bd {σL y0 : Q} {j Sy : Nat} (hj : Q.Le (invSucc j) σL) (h0 : Q.Le 0 σL) (h3 : Q.Le σL 3)
    (hy : Q.Le (Q.abs y0) (mq Sy)) (hy2 : Q.Le 2 y0) {w : Cx} (hw : Reg σL y0 w) :
    R.Le (norm (Gz hj h0 h3 hy w)) (R.ofQ (mq ((Sy + 4 + 1) * (2 * (Npoly j Sy + 1) + 4 * (Npoly j Sy + 2) + 1)))) := by
  have e := reg_edom hj h0 h3 hy hw
  have ht : R.Le (R.ofQ 1) (R.abs w.im) :=
    R.le_trans (R.ofQ_le (show Q.Le 1 (y0 + -1) by
      unfold Q.Le at *; simp only [add_num, add_den, neg_num, neg_den, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl] at *; push_cast at *; omega))
      (R.le_trans (im_band hw.2.2).1 (R.le_abs_self' _))
  have zp := zeta_poly_bound e.1 e.2 (N := Npoly j Sy) (by unfold Npoly; omega) (by unfold Npoly; omega) ht
  have eG := zeta1_eq e.1 e.2 (apart1 ht)
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans (Gz_eq hj h0 h3 hy hw e.1 e.2) (eqv_symm eG)))
    (bd_mul (bd_add e.2 (bd_neg one_le_mq1)) zp)

/-- **The chain for `(s−1)ζ` with the polynomial bound**: under `ZeroFreeHalfPlaneU σ₀`, at heights `y₀ ≥ 2`,
  `|(s−1)ζ(s)| ≥ 1/(stepK (iterK 11 A J) A 1 + 1)` with `A = (S+5)(6N+11)`, `N = (2K₁(S+4)(j+1)+1)^{j+1} + S + 4`
  polynomial in the height bound `S`: a lower bound `≥ S^{−C}` with `C` depending only on the number of steps. -/
theorem zeta_chain_poly {σ0 : Q} (hz : ZeroFreeHalfPlaneU (R.ofQ σ0)) {m0 j Sy m : Nat} {y0 : Q}
    (hj : Q.Le (invSucc j) (σ0 + invSucc m0)) (h0 : Q.Le 0 (σ0 + invSucc m0)) (h1 : Q.Le (σ0 + invSucc m0) 1)
    (hm : Q.Le (mq 4 * rho m) 1) (hy : Q.Le (Q.abs y0) (mq Sy)) (hy2 : Q.Le 2 y0) (J : Nat)
    (hrange : ∀ i, i ≤ J → Q.Le ((σ0 + invSucc m0) + mq 4 * rho m) (2 + -(mq i * (invSucc 1 * invSucc (8 * (2 * m + 1) + 7)))) ∧
      Q.Le ((2 + -(mq i * (invSucc 1 * invSucc (8 * (2 * m + 1) + 7)))) + mq 4 * rho m) 3)
    {s : Cx} (hs : Reg (σ0 + invSucc m0) y0 s)
    (hsJ : R.Le (norm (s + -ctr (2 + -(mq J * (invSucc 1 * invSucc (8 * (2 * m + 1) + 7)))) y0))
      (R.ofQ (invSucc 1 * invSucc (8 * (2 * m + 1) + 7))))
    {j' S' : Nat} (hs' : ZStrip j' s) (hS' : R.Le (norm s) (R.ofQ (mq S'))) :
    R.Le (R.ofQ (invSucc (stepK (iterK 11 ((Sy + 4 + 1) * (2 * (Npoly j Sy + 1) + 4 * (Npoly j Sy + 2) + 1)) J)
      ((Sy + 4 + 1) * (2 * (Npoly j Sy + 1) + 4 * (Npoly j Sy + 2) + 1)) 1)))
      (norm (zeta1 j' S' s hs' hS')) :=
  zeta_chain_gen hz hj h0 h1 (Q.le_trans h1 (by decide)) hm hy (Nat.mul_pos (by omega) (by omega))
    (fun w hw => Gz_poly_bd hj h0 (Q.le_trans h1 (by decide)) hy hy2 hw) J hrange hs hsJ hs' hS'

end Cx

end TDLean.Constructive
