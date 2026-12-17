/-
  TDLean.Constructive.CxZetaLogInt -- **`∫ log |ζ(σ + ih)| dσ` on the lines of `zC_line`** (W612, Turing's bound TB4, part 2).

  * Generic: for `g : ℝ → ℂ` uniformly continuous (modulus as data) with `1/(c+1) ≤ |g| ≤ B`, the function
    `log |g| = ½ log |g|²` (`Cx.logAbsU`, the clamped logarithm, inactive) is uniformly continuous (`Cx.logAbsU_ucOn`) and
    `|∫ log |g|| ≤ (lg B² + lg (c₂+1)) |b − a|` (`Cx.logAbsU_int_bd`) -- the bounds of W611 without a `HoloR` package.
  * **`ζ` along a segment** `σ + ih`, `σ ∈ [½, 17/10]` clamped (`Cx.zseg`, the continuation `zetaC` at `hp h ½ (17/10) σ`,
    `h ≥ 1`): uniformly continuous by `zetaC_lip` (`Cx.zseg_uc`), and `|ζ| ≤ zEB` polynomial in the height by Euler–Maclaurin
    (`zetaE_bd`, `zetaE_eqv_zetaC`; `Cx.zseg_upper`).
  * **On the lines of `zC_line`** (`T ≥ 5`, height `h = T + y_C`): `|ζ| ≥ 1/((T+7) c (T+8)^e)` there, so
    **`|∫_{½}^{17/10} log |ζ(σ + ih)| dσ| ≤ (lg zEB² + lg (c₂ + 1)) · 6/5`** (`Cx.zeta_logint`) -- `O(log T)`, unconditionally.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLogScale
import TDLean.Constructive.CxZetaSide
import TDLean.Constructive.CxEMBd
import TDLean.Constructive.CxEMAgree
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## `log |g|` for a uniformly continuous `g` bounded above and below -/

/-- `log |g(x)| = ½ log |g(x)|²` (the logarithm clamped at `1/(c₂+1)`). -/
abbrev logAbsU (g : R → Cx) (c : Nat) (x : R) : R := R.ofQ qhalf * R.logC (c2i c) (normSq (g x))

section Gen
variable {g : R → Cx} {c B : Nat} (hlow : ∀ x, R.Le (R.ofQ (invSucc c)) (norm (g x)))
  (hup : ∀ x, R.Le (norm (g x)) (R.ofQ (mq B)))

include hlow hup in
theorem logAbsU_bd (x : R) : R.Le (R.abs (logAbsU g c x)) (R.ofQ (mq (lg2N (B * B) + lg2N (c2i c + 1)))) := by
  have hK := normSq_low (hlow x)
  have hKB : R.Le (normSq (g x)) (R.ofQ (mq (B * B))) := R.le_trans (R.le_abs_self' _) (normSq_bd (hup x))
  have hq : Q.Le 0 qhalf := by unfold qhalf Q.Le; decide
  have e : R.Eqv (R.logC (c2i c) (normSq (g x))) (R.log (normSq (g x)) (R.posBound_of_ge _ hK)) :=
    R.log_respects _ _ (R.clamp_eqv hK)
  refine R.le_trans (R.abs_mul_le_of hq (R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le hq)))) ?_
  refine R.le_trans (R.mul_le_mul_ofQ hq (R.le_of_eqv_of_le (R.abs_respects e) (R.abs_log_le_lg _ hK hKB))) ?_
  refine R.le_trans (R.le_of_eqv (R.eqv_symm (Cx.ofQ_mul2 _ _))) (R.ofQ_le ?_)
  exact Q.le_trans (Q.mul_le_mul hq (by unfold qhalf Q.Le; decide : Q.Le qhalf 1) (ofInt_nonneg _) (Q.le_refl _))
    (Q.le_of_eqv (by unfold Q.Eqv; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; iring))

include hlow hup in
/-- **`log |g|` is uniformly continuous.** -/
theorem logAbsU_ucOn {ωg : Nat → Nat}
    (huc : ∀ k x y, R.Le (R.abs (x + -y)) (R.ofQ (invSucc (ωg k))) → R.Le (norm (g x + -g y)) (R.ofQ (invSucc k)))
    (M : Nat) : R.UCOn (logAbsU g c) M (fun k => ωg (lgL B c * (2 * B) * (k + 1))) := fun k x x' _ _ hxx => by
  have hK := fun t => normSq_low (hlow t)
  have hKM : ∀ t, R.Le (R.abs (normSq (g t))) (R.ofQ (mq (B * B + 1))) := fun t =>
    R.le_trans (normSq_bd (hup t)) (R.ofQ_le (ofInt_le (by omega)))
  have hL := R.log_lip (c := c2i c) (M := B * B + 1) (R.posBound_of_ge _ (hK x')) (R.posBound_of_ge _ (hK x))
    (hK x') (hK x) (hKM x') (hKM x)
  have e1 : R.Eqv (R.logC (c2i c) (normSq (g x))) (R.log (normSq (g x)) (R.posBound_of_ge _ (hK x))) :=
    R.log_respects _ _ (R.clamp_eqv (hK x))
  have e2 : R.Eqv (R.logC (c2i c) (normSq (g x'))) (R.log (normSq (g x')) (R.posBound_of_ge _ (hK x'))) :=
    R.log_respects _ _ (R.clamp_eqv (hK x'))
  have hγ := huc (lgL B c * (2 * B) * (k + 1)) x x' hxx
  have hN := normSq_lip (hup x) (hup x')
  have hq : Q.Le 0 qhalf := by unfold qhalf Q.Le; decide
  have e : R.Eqv (logAbsU g c x + -logAbsU g c x')
      (R.ofQ qhalf * (R.log (normSq (g x)) (R.posBound_of_ge _ (hK x)) + -R.log (normSq (g x')) (R.posBound_of_ge _ (hK x')))) :=
    R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) e1) (R.neg_respects (R.mul_respects (R.eqv_refl _) e2)))
      (RE.eqv [R.log (normSq (g x)) (R.posBound_of_ge _ (hK x)), R.log (normSq (g x')) (R.posBound_of_ge _ (hK x'))]
        (e1 := .add (.mul (.const qhalf) (.var 0)) (.neg (.mul (.const qhalf) (.var 1))))
        (e2 := .mul (.const qhalf) (.add (.var 0) (.neg (.var 1)))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, Int.natCast_mul]; iring)
  refine R.le_of_eqv_of_le (R.abs_respects e) (R.le_trans (R.abs_mul_le_of hq (R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le hq)))) ?_)
  refine R.le_trans (R.mul_le_mul_ofQ hq (R.le_trans hL (R.mul_le_mul_ofQ (ofInt_nonneg _) (R.le_trans hN
    (R.mul_le_mul_ofQ (ofInt_nonneg _) hγ))))) ?_
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const qhalf) (.mul (.const (mq (lgL B c)))
      (.mul (.const (mq (2 * B))) (.const (invSucc (lgL B c * (2 * B) * (k + 1)))))))
    (e2 := .const (qhalf * (mq (lgL B c) * (mq (2 * B) * invSucc (lgL B c * (2 * B) * (k + 1)))))) fun _ => Q.eqv_refl _))
    (R.ofQ_le ?_)
  have hX : Q.Le 0 (mq (lgL B c) * (mq (2 * B) * invSucc (lgL B c * (2 * B) * (k + 1)))) :=
    Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _))
  have hA : Q.Le (mq (lgL B c) * (mq (2 * B) * invSucc (lgL B c * (2 * B) * (k + 1)))) (invSucc k) := by
    refine Q.le_trans (Q.le_of_eqv ?_) (ofInt_mul_invSucc_le (S := lgL B c * (2 * B))
      (p := lgL B c * (2 * B) * (k + 1)) (m := k) (Nat.le_succ _))
    unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul]; push_cast; iring
  exact Q.le_trans (Q.le_of_le_of_eqv (Q.mul_le_mul (b := 1) hq (by unfold qhalf Q.Le; decide) hX (Q.le_refl _))
    (by unfold Q.Eqv; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; iring)) hA

include hlow hup in
/-- **`|∫ log |g|| ≤ (lg B² + lg (c₂+1)) |b − a|`.** -/
theorem logAbsU_int_bd {M : Nat} {ω : Nat → Nat} (hU : R.UCOn (logAbsU g c) M ω) {a b : Q}
    (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) :
    R.Le (R.abs (R.integral hU ha hb)) (R.ofQ (mq (lg2N (B * B) + lg2N (c2i c + 1)) * Q.abs (b - a))) :=
  R.integral_abs_le hU (fun x _ => logAbsU_bd hlow hup x) ha hb

end Gen

/-! ## `ζ` along a horizontal segment -/

theorem q_half_le_s17 : Q.Le (invSucc 1) s17 := by unfold s17 Q.Le invSucc; decide

section Seg
variable {h : Q} {H : Nat} (hh1 : Q.Le 1 h) (hhH : Q.Le (Q.abs h) (mq H))

/-- The segment point `σ + ih`, `σ` clamped to `[½, 17/10]`. -/
abbrev zsp (h : Q) (x : R) : Cx := hp h (invSucc 1) s17 x

theorem zsp_strip (h : Q) (x : R) : ZStrip 1 (zsp h x) := R.clampQ_lo _ _ x

include hhH in
theorem zsp_norm (x : R) : R.Le (norm (zsp h x)) (R.ofQ (mq (H + 2))) := by
  have hc1 := R.clampQ_lo (invSucc 1) s17 x
  have hc2 := R.clampQ_hi q_half_le_s17 x
  have habs : R.Le (R.abs (R.clampQ (invSucc 1) s17 x)) (R.ofQ (mq 2)) := by
    refine R.abs_le_of_both (R.le_trans hc2 (R.ofQ_le (by unfold s17 Q.Le mq ofInt; decide))) ?_
    exact R.le_trans (R.neg_le_neg (R.le_trans (R.ofQ_le (by unfold Q.Le invSucc; decide : Q.Le 0 (invSucc 1))) hc1))
      (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun _ => by
        simp only [RE.ev]; unfold Q.Eqv; decide)) (R.ofQ_le (ofInt_nonneg 2)))
  exact R.le_trans (R.add_le_add habs (R.abs_ofQ_le hhH)) (R.le_of_eqv (R.eqv_trans R.ofQ_add
    (R.ofQ_eqv (by unfold Q.Eqv; simp only [add_num, add_den, mq, ofInt]; push_cast; iring))))

include hh1 in
theorem zsp_far (x : R) : R.Le (R.ofQ (invSucc 0)) (norm (zsp h x + -ofR (R.ofQ 1))) := by
  refine R.le_trans ?_ (abs_im_le _)
  refine R.le_trans ?_ (R.le_abs_self' _)
  exact R.le_trans (R.ofQ_le (Q.le_trans (by unfold Q.Le invSucc; decide : Q.Le (invSucc 0) 1) hh1))
    (R.le_of_eqv (RE.eqv [] (e1 := .const h) (e2 := .add (.const h) (.neg (.const 0))) fun _ => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring))

include hh1 in
/-- The apartness of `zsp` from `1`, as data. -/
abbrev zsp_apart (x : R) : Apart (zsp h x) (ofR (R.ofQ 1)) := ⟨0, zsp_far hh1 x⟩

/-- **`ζ(σ + ih)` along the segment**, `σ` clamped to `[½, 17/10]`. -/
def zseg (h : Q) (H : Nat) (hh1 : Q.Le 1 h) (hhH : Q.Le (Q.abs h) (mq H)) (x : R) : Cx :=
  zetaC 1 (H + 2) (zsp h x) (zsp_strip h x) (zsp_norm hhH x) (zsp_apart hh1 x)

include hh1 hhH in
theorem zsp_cdom (x : R) : CDom 1 (H + 2) 0 (zsp h x) := ⟨⟨zsp_strip h x, zsp_norm hhH x⟩, zsp_far hh1 x⟩

include hh1 hhH in
/-- **`ζ` is uniformly continuous along the segment.** -/
theorem zseg_uc : ∀ k x y, R.Le (R.abs (x + -y)) (R.ofQ (invSucc (zLip 1 (H + 2) 0 * (k + 1) + 7))) →
    R.Le (norm (zseg h H hh1 hhH x + -zseg h H hh1 hhH y)) (R.ofQ (invSucc k)) := fun k x y hxy => by
  have hs := zsp_cdom hh1 hhH y
  have e : Eqv (zsp h y + (zsp h x + -zsp h y)) (zsp h x) :=
    CE.eqv [zsp h y, zsp h x] (e1 := .add (.var 0) (.add (.var 1) (.neg (.var 0)))) (e2 := .var 1)
      (fun v => by cering) (fun v => by cering)
  have hs' : CDom 1 (H + 2) 0 (zsp h y + (zsp h x + -zsp h y)) :=
    ⟨⟨R.le_of_le_of_eqv (zsp_strip h x) (R.eqv_symm e.1), R.le_of_eqv_of_le (norm_respects e) (zsp_norm hhH x)⟩,
     R.le_of_le_of_eqv (zsp_far hh1 x) (R.eqv_symm (norm_respects (add_respects e (eqv_refl _))))⟩
  have hd : R.Le (norm (zsp h x + -zsp h y)) (R.abs (x + -y)) := norm_hp_sub _ _ _ x y
  have h7 : R.Le (norm (zsp h x + -zsp h y)) (R.ofQ (invSucc (4 * 1 + 3))) :=
    R.le_trans hd (R.le_trans hxy (R.ofQ_le (invSucc_anti (Nat.le_add_left _ _))))
  have hL := zetaC_lip hs hs' h7
  have er := zetaC_resp hs' (zsp_cdom hh1 hhH x) e
  refine R.le_of_eqv_of_le (norm_respects (add_respects (eqv_symm er) (eqv_refl _))) (R.le_trans hL ?_)
  refine R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) (R.le_trans hd hxy)) ?_
  refine R.le_trans (R.le_of_eqv (R.eqv_symm (Cx.ofQ_mul2 _ _))) (R.ofQ_le ?_)
  exact Q.le_trans (Q.mul_le_mul (ofInt_nonneg _) (Q.le_refl _) (invSucc_nonneg _) (invSucc_anti (Nat.le_add_right _ _)))
    (ofInt_mul_invSucc_le (S := zLip 1 (H + 2) 0) (Nat.le_succ _))

include hh1 hhH in
/-- **`|ζ| ≤ zEB`** along the segment, polynomial in the height (Euler–Maclaurin). -/
theorem zseg_upper (x : R) : R.Le (norm (zseg h H hh1 hhH x)) (R.ofQ (mq (zEB (H + 2) 0 0 (H + 2)))) := by
  have hσ : R.Le (R.ofQ 1 + R.ofQ (invSucc 0)) ((zsp h x).re + R.ofQ (mq 4)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.const (invSucc 0))) (e2 := .const (1 + invSucc 0))
      fun _ => Q.eqv_refl _)) (R.le_trans (R.ofQ_le (by unfold Q.Le invSucc mq ofInt; decide :
        Q.Le (1 + invSucc 0) (invSucc 1 + mq 4))) (R.le_trans (R.le_of_eqv (R.eqv_symm R.ofQ_add))
          (R.add_le_add (zsp_strip h x) (R.le_refl _))))
  have hb := zetaE_bd (N0 := H + 2) (zsp_norm hhH x) (zsp_far hh1 x) hσ (Nat.le_refl _)
  have he := zetaE_eqv_zetaC (zsp_strip h x) (zsp_norm hhH x) (zsp_apart hh1 x)
    (emtail_dbound (N0 := H + 2) (zsp_norm hhH x) (zsp_far hh1 x) (Nat.le_refl _) hσ)
  exact R.le_of_eqv_of_le (norm_respects he) hb

end Seg

/-! ## On the lines of `zC_line` -/

/-- The lower index of `zC_line`. -/
abbrev zLB (T : Nat) : Nat := (T + 6 + 1) * ((bpA_polyB (zK 7)).c * (T + 8) ^ (bpA_polyB (zK 7)).e) - 1

/-- The height of the line. -/
abbrev zHt (T iy : Nat) : Q := mq T + yC y0c (2 * zKc T - 1) iy

theorem yC_frac_nonneg (T iy : Nat) : Q.Le 0 (mq iy * invSucc (2 * zKc T - 1)) :=
  Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)

theorem yC_frac_le {T iy : Nat} (hiy : iy ≤ zKc T) : Q.Le (mq iy * invSucc (2 * zKc T - 1)) (invSucc 1) := by
  have hK := zKc_pos T
  unfold Q.Le; simp only [mul_num, mul_den, mq, ofInt, invSucc]; push_cast; omega

theorem zHt_ge {T iy : Nat} (hT : 5 ≤ T) : Q.Le 1 (zHt T iy) := by
  have hA : Q.Le 1 (mq T + y0c) := by
    unfold Q.Le y0c; simp only [add_num, add_den, mq, ofInt, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; push_cast; omega
  refine Q.le_trans hA (Q.le_of_le_of_eqv (Q.add_le_add (Q.le_refl (mq T)) (Q.le_add_of_nonneg_right (yC_frac_nonneg T iy)))
    (Q.eqv_refl _))

theorem zHt_abs {T iy : Nat} (hT : 5 ≤ T) (hiy : iy ≤ zKc T) : Q.Le (Q.abs (zHt T iy)) (mq (T + 1)) := by
  have hB : Q.Le (zHt T iy) (mq (T + 1)) := by
    refine Q.le_trans (Q.add_le_add (Q.le_refl (mq T)) (Q.add_le_add (Q.le_refl y0c) (yC_frac_le hiy))) ?_
    unfold Q.Le y0c invSucc; simp only [add_num, add_den, mq, ofInt]; push_cast; omega
  have h1M : Q.Le 1 (mq (T + 1)) := by
    unfold Q.Le
    simp only [mq, ofInt, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
    push_cast; omega
  exact abs_between (zHt_ge hT) hB (Q.le_of_eqv_of_le (Q.eqv_symm (Q.abs_of_nonneg (by unfold Q.Le; decide))) h1M)
    (Q.le_of_eqv (Q.abs_of_nonneg (ofInt_nonneg _)))

/-- The upper bound of `ζ` on the line. -/
abbrev zUB (T : Nat) : Nat := zEB (T + 1 + 2) 0 0 (T + 1 + 2)

/-- **`∫ log |ζ(σ + ih)| dσ = O(log T)` on the lines of `zC_line`**: at the height `h = T + y_C` of `zC_line`,
  `|∫_{½}^{17/10} log |ζ(σ + ih)| dσ| ≤ (lg zUB² + lg (c₂(zLB) + 1)) · |17/10 − ½|`, at any uniform-continuity data. -/
theorem zeta_logint (T : Nat) (hT : 5 ≤ T) : ∃ iy, ∃ hiy : iy ≤ zKc T,
    (∀ x, R.Le (R.ofQ (invSucc (zLB T))) (norm (zseg (zHt T iy) (T + 1) (zHt_ge hT) (zHt_abs hT hiy) x))) ∧
    (∀ M, ∃ ω, R.UCOn (logAbsU (zseg (zHt T iy) (T + 1) (zHt_ge hT) (zHt_abs hT hiy)) (zLB T)) M ω) ∧
    ∀ {M : Nat} (hM1 : Q.Le (Q.abs (invSucc 1)) (mq M)) (hM2 : Q.Le (Q.abs s17) (mq M)) {ω : Nat → Nat}
      (hU : R.UCOn (logAbsU (zseg (zHt T iy) (T + 1) (zHt_ge hT) (zHt_abs hT hiy)) (zLB T)) M ω),
      R.Le (R.abs (R.integral hU hM1 hM2))
        (R.ofQ (mq (lg2N (zUB T * zUB T) + lg2N (c2i (zLB T) + 1)) * Q.abs (s17 - invSucc 1))) := by
  obtain ⟨iy, hiy, hlow⟩ := zC_line hT
  have hl : ∀ x, R.Le (R.ofQ (invSucc (zLB T))) (norm (zseg (zHt T iy) (T + 1) (zHt_ge hT) (zHt_abs hT hiy) x)) :=
    fun x => hlow (zsp (zHt T iy) x) (R.eqv_refl _) (zsp_strip _ x) (R.clampQ_hi q_half_le_s17 x)
      (zsp_strip _ x) (zsp_norm (zHt_abs hT hiy) x) (zsp_apart (zHt_ge hT) x)
  have hu := fun x => zseg_upper (zHt_ge hT) (zHt_abs hT hiy) x
  exact ⟨iy, hiy, hl, fun M => ⟨_, logAbsU_ucOn hl hu (zseg_uc (zHt_ge hT) (zHt_abs hT hiy)) M⟩,
    fun {M} hM1 hM2 {ω} hU => logAbsU_int_bd hl hu hU hM1 hM2⟩

end Cx

end TDLean.Constructive
