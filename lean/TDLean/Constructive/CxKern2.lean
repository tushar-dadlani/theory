/-
  TDLean.Constructive.CxKern2 -- **P3c (Selberg): one pair of the mollified kernel**.

  For a real shift `θ` (later `θ = 2 log(ν/μ)`): the shifted line function `x ↦ H(x − θ + iy)` has the explicit modulus
  from Hardy's derivative bound (`Hline_uci`) and decays like `e^{−(|x| − |θ|)/4}` (`Hline_bd`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxKern
import TDLean.Core.Ring
import TDLean.Core.SetTac

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `uci_mul` with bounds only on `[−M, M]`. -/
theorem uci_mul_loc {f g : R → Cx} {M : Nat} {ω1 ω2 : Nat → Nat} {B1 B2 : Nat}
    (h1 : UCI f M ω1) (h2 : UCI g M ω2) (hB1 : ∀ t, R.Le (R.abs t) (R.ofQ (mq M)) → R.Le (norm (f t)) (R.ofQ (mq B1)))
    (hB2 : ∀ t, R.Le (R.abs t) (R.ofQ (mq M)) → R.Le (norm (g t)) (R.ofQ (mq B2))) :
    UCI (fun t => f t * g t) M (fun k => ω1 (B2 * (2 * k + 1 + 1)) + ω2 (B1 * (2 * k + 1 + 1))) := by
  intro k s t hs ht hst
  have e1 := h1 _ s t hs ht (R.le_trans hst (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _))))
  have e2 := h2 _ s t hs ht (R.le_trans hst (R.ofQ_le (invSucc_anti (Nat.le_add_left _ _))))
  have T1 := R.le_trans (norm_mul_le_of e1) (R.le_trans (R.mul_le_mul_ofQ (invSucc_nonneg _)
    (hB2 s hs)) (R.ofQ_le (Q.le_trans (Q.le_of_eqv (Q.mul_comm _ _))
      (ofInt_mul_invSucc_le (Nat.le_succ _)))))
  have T2 := R.le_trans (norm_mul_le_of (hB1 t ht)) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _)
    e2) (R.le_of_eqv_of_le (RE.eqv [] (e1 := .mul (.const (mq B1))
      (.const (invSucc (B1 * (2 * k + 1 + 1))))) (e2 := .const (ofInt ((B1 : Nat) : Int) *
        invSucc (B1 * (2 * k + 1 + 1)))) fun _ => Q.eqv_refl _)
      (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _)))))
  exact R.le_of_eqv_of_le (norm_respects (uci_alg _ _ _ _)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add T1 T2) (R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le (Q.le_of_eqv
      (invSucc_double k))))))

theorem phH_resp2 (t : R) {x x' : R} (e : R.Eqv x x') : Eqv (phH t x) (phH t x') :=
  exp_respects (mul_respects (eqv_refl _) ⟨e, R.eqv_refl _⟩)

section Pair
variable (A : Nat) {C0 : Nat} {y0 : Q} (hy0 : Q.Le 0 y0)
  (hcos : ∀ y : R, R.Le (R.ofQ (-y0)) y → R.Le y (R.ofQ y0) → R.Le (R.ofQ (invSucc C0)) (R.cos y))
  (hy : Q.Le y0 2) {ωH : Nat → Nat}
  (hH : HasDerivOnD (sBox A y0) (fun u _ => HT A hy0 hcos u) (fun u _ => HT' A hy0 hcos u) ωH)
  {A' m : Nat} {y1 : Q} (hm : 3 ≤ m) (hA : A' + 1 ≤ A) (hy1 : Q.Le (y1 + mq 4 * rho m) y0)
  (yq : Q) (hyq : Q.Le (Q.abs yq) y1)

/-- `H(x − θ + iy)`. -/
abbrev Hline (θ : R) (x : R) : Cx := HT A hy0 hcos ⟨x + -θ, R.ofQ yq⟩

/-- The modulus of `H` from its derivative bound. -/
abbrev ωHT (A C0 : Nat) (ωH : Nat → Nat) : Nat → Nat := fun k => ωH 0 + (bHT' A C0 + 1) * (k + 1)

/-- `H` constant `(K₁ + K₂)e^{1/4}` on the line. -/
abbrev bline (A C0 : Nat) : R := R.ofQ (mq (bHD A C0)) * R.exp (R.ofQ (invSucc 3))

theorem bline_nonneg (A C0 : Nat) : R.Le (R.ofQ 0) (bline A C0) := R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _)

include hy hm hA hy1 hyq in
theorem line_box {x : R} (hx : R.Le (R.abs x) (R.ofQ (mq A'))) : sBox A y0 ⟨x, R.ofQ yq⟩ := by
  have h4 : Q.Le 0 (mq 4 * rho m) := by
    unfold Q.Le rho mq ofInt invSucc; simp only [mul_num, mul_den, show (0 : Q).num = 0 from rfl,
      show (0 : Q).den = 1 from rfl]; push_cast; omega
  have hy10 : Q.Le y1 y0 := Q.le_trans (Q.le_add_of_nonneg_right h4) hy1
  have hA' : R.Le (R.ofQ (mq A')) (R.ofQ (mq A)) := R.ofQ_le (by unfold Q.Le mq ofInt; push_cast; omega)
  have hyR : R.Le (R.abs (R.ofQ yq)) (R.ofQ y0) := R.le_of_eqv_of_le (rabs_ofQ yq) (R.ofQ_le (Q.le_trans hyq hy10))
  exact ⟨⟨R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-(mq A))) (e2 := .neg (.const (mq A))) fun _ => by
        simp only [RE.ev]; exact Q.eqv_refl _)) (rneg_le_of_abs_le (R.le_trans hx hA')),
      R.le_trans (R.le_abs_self' _) (R.le_trans hx hA')⟩,
     ⟨R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-y0)) (e2 := .neg (.const y0)) fun _ => by
        simp only [RE.ev]; exact Q.eqv_refl _)) (rneg_le_of_abs_le hyR), R.le_trans (R.le_abs_self' _) hyR⟩⟩

include hy hH hm hA hy1 hyq in
/-- **The modulus of `x ↦ H(x − θ + iy)`** on `[−M, M]` for `M + R_b ≤ A'`, `|θ| ≤ R_b`. -/
theorem Hline_uci (θ : R) {Rb M : Nat} (hθ : R.Le (R.abs θ) (R.ofQ (mq Rb))) (hM : M + Rb ≤ A') :
    UCI (Hline A hy0 hcos yq θ) M (ωHT A C0 ωH) := by
  intro k x x' hx hx' hxx
  have bx : ∀ z : R, R.Le (R.abs z) (R.ofQ (mq M)) → R.Le (R.abs (z + -θ)) (R.ofQ (mq A')) := fun z hz =>
    R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add hz (R.le_of_eqv_of_le (R.abs_neg_eqv θ) hθ))
      (R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le (by unfold Q.Le mq ofInt; simp only [add_num, add_den]; push_cast; omega))))
  refine uc_of_deriv (fun e h => sBox_resp e h) hH (fun z hz => HT'_bd A hy0 hcos hy hz) (fun e => HT_resp A hy0 hcos e) k _ _
    (line_box A hy hm hA hy1 yq hyq (bx x hx)) (line_box A hy hm hA hy1 yq hyq (bx x' hx')) ?_
  show R.Le (R.abs ((x + -θ) + -(x' + -θ)) + R.abs (R.ofQ yq + -R.ofQ yq)) _
  refine R.le_trans (R.add_le_add (R.le_of_eqv (R.abs_respects (RE.eqv [x, x', θ] (e1 := .add (.add (.var 0) (.neg (.var 2)))
    (.neg (.add (.var 1) (.neg (.var 2))))) (e2 := .add (.var 0) (.neg (.var 1))) fun _ => by simp only [RE.ev]; qeqA)))
    (R.le_of_eqv (R.eqv_trans (R.abs_respects (RE.eqv [] (e1 := .add (.const yq) (.neg (.const yq))) (e2 := .const 0) fun _ => by
      simp only [RE.ev]; qeqA)) R.abs_zero_eqv))) (R.le_trans (R.add_le_add hxx (R.le_refl _)) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .add (.const (invSucc (ωHT A C0 ωH k))) (.const 0)) (e2 := .const (invSucc (ωHT A C0 ωH k))) fun _ => by
    simp only [RE.ev]; qeqA

include hy hm hA hy1 hyq in
/-- **`|H(x − θ + iy)| ≤ b e^{−(|x| − R_b)/4}`.** -/
theorem Hline_bd (θ : R) {Rb : Nat} (hθ : R.Le (R.abs θ) (R.ofQ (mq Rb))) {x : R} (hx : R.Le (R.abs (x + -θ)) (R.ofQ (mq A')))
    {c : Nat} (hc : R.Le (R.ofQ (mq (c + Rb))) (R.abs x)) :
    R.Le (norm (Hline A hy0 hcos yq θ x)) (bline A C0 * R.exp (-(R.ofQ (invSucc 3) * R.ofQ (mq c)))) := by
  refine R.le_trans (HT_line_bd A hy0 hcos hy hm hA hy1 hx hyq) (R.mul_le_mul_left' (bline_nonneg A C0) (R.exp_mono
    (R.neg_le_neg (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 3)) ?_))))
  -- `|x − θ| ≥ |x| − |θ| ≥ c`
  have h1 : R.Le (R.abs x) (R.abs (x + -θ) + R.abs θ) :=
    R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [x, θ] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1))
      fun _ => by simp only [RE.ev]; qeqA))) (R.abs_add_le _ _)
  have h2 := R.le_trans hc (R.le_trans h1 (R.add_le_add (R.le_refl _) hθ))
  have h3 := R.add_le_add h2 (R.le_refl (-R.ofQ (mq Rb)))
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans h3 (R.le_of_eqv ?_))
  · exact RE.eqv [] (e1 := .const (mq c)) (e2 := .add (.const (mq (c + Rb))) (.neg (.const (mq Rb)))) fun _ => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring
  · exact RE.eqv [R.abs (x + -θ), R.ofQ (mq Rb)] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 1))) (e2 := .var 0) fun _ => by
      simp only [RE.ev]; qeqA

/-- The phased pair integrand `H(x − θ + iy)e^{itx/2}`. -/
abbrev Fpair (θ t : R) (x : R) : Cx := Hline A hy0 hcos yq θ x * phH t x

/-- Its modulus. -/
abbrev ωFp (A C0 : Nat) (ωH : Nat → Nat) (M T : Nat) : Nat → Nat :=
  fun k => ωHT A C0 ωH (2 * (2 * k + 1 + 1)) + ωph (M + T) (bHT A C0 * (2 * k + 1 + 1))

include hy hH hm hA hy1 hyq in
theorem Fpair_uci (θ : R) {Rb M : Nat} (hθ : R.Le (R.abs θ) (R.ofQ (mq Rb))) (hM : M + Rb ≤ A') (t : R) {T : Nat}
    (hT : R.Le (R.abs t) (R.ofQ (mq T))) : UCI (Fpair A hy0 hcos yq θ t) M (ωFp A C0 ωH M T) := by
  have hph : UCI (fun x => phH t x) M (ωph (M + T)) := uci_congr (phx_locuc t hT M) (fun x => eqv_symm (phH_comm t x))
  have h := uci_mul_loc (Hline_uci A hy0 hcos hy hH hm hA hy1 yq hyq θ hθ hM) hph (B1 := bHT A C0) (B2 := 2)
    (fun x hx => HT_bd A hy0 hcos hy (line_box A hy hm hA hy1 yq hyq (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add hx
      (R.le_of_eqv_of_le (R.abs_neg_eqv θ) hθ)) (R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le (by
        unfold Q.Le mq ofInt; simp only [add_num, add_den]; push_cast; omega)))))))
    (fun x _ => phH_norm t x)
  exact h

/-- The error of one pair. -/
abbrev epsPair (A C0 U D Rb : Nat) : R :=
  R.ofQ (mq 4) * ((R.ofQ (mq 2) * (bline A C0 * R.exp (-(R.ofQ (invSucc 3) * R.ofQ (mq (U + 1)))))) * R.ofQ (mq D)) +
    R.ofQ (mq 4) * ((R.ofQ (mq 2) * (bline A C0 * R.exp (-(R.ofQ (invSucc 3) * R.ofQ (mq (U + 1 + D - (Rb + 1) - Rb)))))) *
      R.ofQ (mq (Rb + 1)))

include hy hH hm hA hy1 hyq in
/-- **One pair**: `e^{itθ/2}·∫_{−(U+1)}^{U+1} H(s + iy)e^{its/2} ds ≈ ∫_{−S}^{S} H(x − θ + iy)e^{itx/2} dx`, `S = U+1+D`. -/
theorem pair_id (θ : R) {Rb : Nat} (hθ : R.Le (R.abs θ) (R.ofQ (mq Rb))) (t : R) {T : Nat} (hT : R.Le (R.abs t) (R.ofQ (mq T)))
    {U D : Nat} (hD1 : 1 ≤ D) (hSR : 2 * Rb + 1 < U + 1 + D) (hSA : (U + 1 + D) + Rb + 1 + Rb ≤ A')
    {M' : Nat} {ω1 : Nat → Nat} (h1 : UCI (Kf A hy0 hcos U yq t) M' ω1)
    (ha : Q.Le (Q.abs (-(mq (U + 1)))) (mq M')) (hb : Q.Le (Q.abs (mq (U + 1))) (mq M')) :
    R.Le (norm (phH t θ * intI (Kf A hy0 hcos U yq t) h1 ha hb +
      -intI (Fpair A hy0 hcos yq θ t) (Fpair_uci A hy0 hcos hy hH hm hA hy1 yq hyq θ hθ (show U + 1 + D + Rb ≤ A' by omega) t hT)
        (negmq_abs_le (U + 1 + D)) (mq_abs_le (U + 1 + D))))
      (epsPair A C0 U D Rb) := by
  iset S := U + 1 + D
  iset M := S + Rb + 1
  have hfM := Fpair_uci A hy0 hcos hy hH hm hA hy1 yq hyq θ hθ (show M + Rb ≤ A' by omega) t hT
  have hfe : ∀ x x', R.Eqv x x' → Eqv (Fpair A hy0 hcos yq θ t x) (Fpair A hy0 hcos yq θ t x') := fun x x' e =>
    mul_respects (HT_resp A hy0 hcos ⟨R.add_respects e (R.eqv_refl _), R.eqv_refl _⟩)
      (eqv_trans (phH_comm t x) (eqv_trans (phH_resp1 e t) (eqv_symm (phH_comm t x'))))
  have hsh := uci_rshift hfM θ hθ (show S + Rb ≤ M by omega)
  have hshe : ∀ x x', R.Eqv x x' → Eqv (Fpair A hy0 hcos yq θ t (x + θ)) (Fpair A hy0 hcos yq θ t (x' + θ)) := fun x x' e =>
    hfe _ _ (R.add_respects e (R.eqv_refl _))
  -- (i) the phase goes inside and the clamps disappear
  have hU1S : U + 1 ≤ S := by omega
  have e1 : Eqv (phH t θ * intI (Kf A hy0 hcos U yq t) h1 ha hb)
      (intI (fun x => Fpair A hy0 hcos yq θ t (x + θ)) hsh (negmq_abs_le' hU1S) (mq_abs_le' hU1S)) := by
    refine eqv_trans (eqv_symm (intI_cmul _ h1 (uci_cmul (phH t θ) h1) ha hb)) ?_
    have hab : Q.Le (-(mq (U + 1))) (mq (U + 1)) := by unfold Q.Le mq ofInt; simp only [neg_num, neg_den]; push_cast; omega
    refine intI_congr_on _ _ _ _ _ _ hab fun q hq1 hq2 => ?_
    have hcl : R.Eqv (R.clampQ (-(mq (U + 1))) (mq (U + 1)) (R.ofQ q)) (R.ofQ q) := R.clampQ_eqv (R.ofQ_le hq1) (R.ofQ_le hq2)
    show Eqv (phH t θ * (HT A hy0 hcos ⟨R.clampQ (-(mq (U + 1))) (mq (U + 1)) (R.ofQ q), R.ofQ yq⟩ * phH t (clU U (R.ofQ q))))
      (HT A hy0 hcos ⟨R.ofQ q + θ + -θ, R.ofQ yq⟩ * phH t (R.ofQ q + θ))
    have hH1 : Eqv (HT A hy0 hcos ⟨R.clampQ (-(mq (U + 1))) (mq (U + 1)) (R.ofQ q), R.ofQ yq⟩) (HT A hy0 hcos ⟨R.ofQ q + θ + -θ, R.ofQ yq⟩) :=
      HT_resp A hy0 hcos ⟨R.eqv_trans hcl (RE.eqv [R.ofQ q, θ] (e1 := .var 0) (e2 := .add (.add (.var 0) (.var 1)) (.neg (.var 1)))
        fun _ => by simp only [RE.ev]; qeqA), R.eqv_refl _⟩
    have hP1 : Eqv (phH t (clU U (R.ofQ q))) (phH t (R.ofQ q)) :=
      eqv_trans (phH_comm _ _) (eqv_trans (phH_resp1 hcl t) (eqv_symm (phH_comm _ _)))
    refine eqv_trans (mul_respects (eqv_refl _) (mul_respects hH1 hP1)) (eqv_trans (mul_lcomm _ _ _) (mul_respects (eqv_refl _) ?_))
    exact eqv_trans (phH_add _ _ _) (phH_resp2 t (RE.eqv [θ, R.ofQ q] (e1 := .add (.var 0) (.var 1)) (e2 := .add (.var 1) (.var 0))
      fun _ => by simp only [RE.ev]; qeqA))
  have hbl0 := bline_nonneg A C0
  -- (ii) extend `[−(U+1), U+1]` to `[−S, S]`
  have hB0 : R.Le (R.ofQ 0) (R.ofQ (mq 2) * (bline A C0 * R.exp (-(R.ofQ (invSucc 3) * R.ofQ (mq (U + 1)))))) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg 2)) (R.mul_nonneg hbl0 (R.exp_nonneg _))
  have ext := intI_ext_close hsh hshe (U := U + 1) (D := D) (by omega) hD1 (Nat.le_refl S) hB0 fun y h1 h2 => by
    have hyA : R.Le (R.abs y) (R.ofQ (mq A')) := R.le_trans h2 (R.ofQ_le (by unfold Q.Le mq ofInt; push_cast; omega))
    have hHy : Eqv (Hline A hy0 hcos yq θ (y + θ)) (HT A hy0 hcos ⟨y, R.ofQ yq⟩) :=
      HT_resp A hy0 hcos ⟨RE.eqv [y, θ] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 1))) (e2 := .var 0) fun _ => by
        simp only [RE.ev]; qeqA, R.eqv_refl _⟩
    refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (R.le_of_eqv_of_le (norm_respects hHy) (HT_line_bd A hy0 hcos hy hm hA hy1
      hyA hyq)) (phH_norm _ _) (R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _)) (R.exp_nonneg _))
      (norm_nonneg _)) ?_)
    refine R.le_trans (R.le_of_eqv (R.mul_comm _ _)) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) (R.mul_le_mul_left' hbl0
      (R.exp_mono (R.neg_le_neg (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 3)) h1)))))
  -- (iii) the real shift
  have hBe0 : R.Le (R.ofQ 0) (R.ofQ (mq 2) * (bline A C0 * R.exp (-(R.ofQ (invSucc 3) * R.ofQ (mq (U + 1 + D - (Rb + 1) - Rb)))))) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg 2)) (R.mul_nonneg hbl0 (R.exp_nonneg _))
  have shf := intI_shiftR_close hfM hfe θ hθ (S := S) (show Rb + 1 < S by omega) (Nat.le_refl _) hBe0 fun u h1 h2 => by
    have hux : R.Le (R.abs (u + -θ)) (R.ofQ (mq A')) := R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add h2
      (R.le_of_eqv_of_le (R.abs_neg_eqv θ) hθ)) (R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le (by
        unfold Q.Le mq ofInt; simp only [add_num, add_den]; push_cast; omega))))
    have hc : R.Le (R.ofQ (mq (U + 1 + D - (Rb + 1) - Rb + Rb))) (R.abs u) :=
      R.le_trans (R.ofQ_le (by unfold Q.Le mq ofInt; push_cast; omega)) h1
    refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (Hline_bd A hy0 hcos hy hm hA hy1 yq hyq θ hθ hux hc) (phH_norm _ _)
      (R.mul_nonneg hbl0 (R.exp_nonneg _)) (norm_nonneg _)) (R.le_of_eqv (R.mul_comm _ _)))
  -- combine
  have econg : Eqv (intI (Fpair A hy0 hcos yq θ t) hfM (negmq_abs_le' (show S ≤ M by omega)) (mq_abs_le' (show S ≤ M by omega)))
      (intI (Fpair A hy0 hcos yq θ t) (Fpair_uci A hy0 hcos hy hH hm hA hy1 yq hyq θ hθ (show U + 1 + D + Rb ≤ A' by omega) t hT)
        (negmq_abs_le (U + 1 + D)) (mq_abs_le (U + 1 + D))) := intI_congr _ _ _ _ _ _ fun _ => eqv_refl _
  iset X1 := intI (fun x => Fpair A hy0 hcos yq θ t (x + θ)) hsh (negmq_abs_le' hU1S) (mq_abs_le' hU1S)
  iset X2 := intI (fun x => Fpair A hy0 hcos yq θ t (x + θ)) hsh (negmq_abs_le S) (mq_abs_le S)
  iset X3 := intI (Fpair A hy0 hcos yq θ t) hfM (negmq_abs_le' (show S ≤ M by omega)) (mq_abs_le' (show S ≤ M by omega))
  have tri : R.Le (norm (X1 + -X3)) (norm (X2 + -X1) + norm (X2 + -X3)) := by
    refine R.le_of_eqv_of_le (norm_respects (show Eqv (X1 + -X3) (-(X2 + -X1) + (X2 + -X3)) from
      ⟨RE.eqv [X1.re, X2.re, X3.re] (e1 := .add (.var 0) (.neg (.var 2))) (e2 := .add (.neg (.add (.var 1) (.neg (.var 0))))
        (.add (.var 1) (.neg (.var 2)))) fun _ => by simp only [RE.ev]; qeqA,
       RE.eqv [X1.im, X2.im, X3.im] (e1 := .add (.var 0) (.neg (.var 2))) (e2 := .add (.neg (.add (.var 1) (.neg (.var 0))))
        (.add (.var 1) (.neg (.var 2)))) fun _ => by simp only [RE.ev]; qeqA⟩)) (R.le_trans (norm_add_le _ _)
          (R.add_le_add (R.le_of_eqv (norm_neg _)) (R.le_refl _)))
  refine R.le_of_eqv_of_le (norm_respects (add_respects e1 (neg_respects (eqv_symm econg)))) (R.le_trans tri (R.add_le_add ext shf))

end Pair



end Cx

end TDLean.Constructive
