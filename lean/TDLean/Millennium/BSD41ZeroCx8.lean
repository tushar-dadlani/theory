/-
  TDLean.Millennium.BSD41ZeroCx8 -- **the Fricke rule for the Eichler integral of `32a2` on the whole right
  half-plane**, by the constructive identity theorem, choice-free.

  * `ivZ41_hasDeriv`: `w ↦ 1/(2w)` has the derivative `−1/(2w²)` on `Re w ≥ 1/(j+1)`;
  * `ivZ41_re`: on `Re w ≥ 1/(j+1)`, `‖w‖ ≤ M` the image has `Re ≥ 1/(2(j+1)(M+1)²)`;
  * `D(w) = R(1/(2w)) + R(w) − Φ` is holomorphic on `S = {Re w ≥ 1/(j+1), ‖w‖ ≤ M}` (`compD`, `addD`), and
    **`fricke_of_axisZ41`**: if `D` vanishes on the positive real axis, then `D = 0` on the whole right half-plane
    (`vert_zero`, climbing from the real point `Re w` up to `w`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSD41ZeroCx7
import TDLean.Constructive.CxDerivRulesD
import TDLean.Constructive.CxLogDerivHolo
import TDLean.Constructive.CxPsiHolo

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false

/-! ## The inversion -/

/-- The derivative `−½ (1/w)²`. -/
def ivDZ41 (j : Nat) (v : Cx) : Cx :=
  -(ofR (R.ofQ (invSucc 1)) * (inv (clZ41 j v) (apZ41 j v) * inv (clZ41 j v) (apZ41 j v)))

theorem ivDZ41_respects (j : Nat) {v v' : Cx} (h : Eqv v v') : Eqv (ivDZ41 j v) (ivDZ41 j v') :=
  neg_respects (mul_respects (eqv_refl _) (mul_respects (inv_respects (clZ41_respects j h) _ _)
    (inv_respects (clZ41_respects j h) _ _)))

theorem inv1_algZ41 (A B v h : Cx) :
    Eqv (B * (v * A) + -(A * ((v + h) * B)) + -((-(A * A)) * h)) ((A * h) * (A + -B)) :=
  CE.eqv [A, B, v, h]
    (e1 := .add (.add (.mul (.var 1) (.mul (.var 2) (.var 0))) (.neg (.mul (.var 0) (.mul (.add (.var 2) (.var 3)) (.var 1)))))
      (.neg (.mul (.neg (.mul (.var 0) (.var 0))) (.var 3))))
    (e2 := .mul (.mul (.var 0) (.var 3)) (.add (.var 0) (.neg (.var 1)))) (fun v => by cering) (fun v => by cering)

theorem inv2_algZ41 (A B v h : Cx) :
    Eqv (A * ((v + h) * B) + -(B * (v * A))) ((A * B) * h) :=
  CE.eqv [A, B, v, h]
    (e1 := .add (.mul (.var 0) (.mul (.add (.var 2) (.var 3)) (.var 1))) (.neg (.mul (.var 1) (.mul (.var 2) (.var 0)))))
    (e2 := .mul (.mul (.var 0) (.var 1)) (.var 3)) (fun v => by cering) (fun v => by cering)

theorem half_algZ41 (A B h : Cx) :
    Eqv (ofR (R.ofQ (invSucc 1)) * B + -(ofR (R.ofQ (invSucc 1)) * A) +
        -((-(ofR (R.ofQ (invSucc 1)) * (A * A))) * h))
      (ofR (R.ofQ (invSucc 1)) * (B + -A + -((-(A * A)) * h))) :=
  CE.eqv [ofR (R.ofQ (invSucc 1)), A, B, h]
    (e1 := .add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 0) (.var 1))))
      (.neg (.mul (.neg (.mul (.var 0) (.mul (.var 1) (.var 1)))) (.var 3))))
    (e2 := .mul (.var 0) (.add (.add (.var 2) (.neg (.var 1))) (.neg (.mul (.neg (.mul (.var 1) (.var 1))) (.var 3)))))
    (fun v => by cering) (fun v => by cering)

theorem norm_halfZ41 : R.Le (norm (ofR (R.ofQ (invSucc 1)))) (R.ofQ 1) :=
  R.le_trans (norm_ofRinv 1) (R.ofQ_le (invSucc_le_one 1))

/-- **`‖1/(2(w+h)) − 1/(2w) + h/(2w²)‖ ≤ (2(j+1))³‖h‖²`.** -/
theorem ivZ41_rem {j : Nat} {v h : Cx} (hv : DZ41 j v) (hvh : DZ41 j (v + h)) :
    R.Le (norm (ivZ41 j (v + h) + -ivZ41 j v + -(ivDZ41 j v * h))) (R.ofQ (mq (pC j)) * (norm h * norm h)) := by
  have hA : R.Le (norm (inv (clZ41 j v) (apZ41 j v))) (R.ofQ (mq (2 * (j + 1)))) := norm_inv_le _ _
  have hB : R.Le (norm (inv (clZ41 j (v + h)) (apZ41 j (v + h)))) (R.ofQ (mq (2 * (j + 1)))) := norm_inv_le _ _
  have uA : Eqv (v * inv (clZ41 j v) (apZ41 j v)) (ofR (R.ofQ 1)) :=
    eqv_trans (mul_respects (eqv_symm (clZ41_fix hv)) (eqv_refl _)) (mul_inv _ _)
  have uB : Eqv ((v + h) * inv (clZ41 j (v + h)) (apZ41 j (v + h))) (ofR (R.ofQ 1)) :=
    eqv_trans (mul_respects (eqv_symm (clZ41_fix hvh)) (eqv_refl _)) (mul_inv _ _)
  unfold ivZ41 ivDZ41
  refine R.le_of_eqv_of_le (norm_respects (half_algZ41 _ _ _)) (R.le_trans (norm_mul_le_of norm_halfZ41) ?_)
  refine R.le_trans (R.le_of_eqv (RE.eqv [norm (inv (clZ41 j (v + h)) (apZ41 j (v + h)) +
    -inv (clZ41 j v) (apZ41 j v) + -((-(inv (clZ41 j v) (apZ41 j v) * inv (clZ41 j v) (apZ41 j v))) * h))]
    (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by simp only [RE.ev]; qeq)) ?_
  generalize inv (clZ41 j v) (apZ41 j v) = A at hA uA ⊢
  generalize inv (clZ41 j (v + h)) (apZ41 j (v + h)) = B at hB uB ⊢
  have hA' : Eqv (A * ((v + h) * B)) A := eqv_trans (mul_respects (eqv_refl _) uB) (mul_one_eqv _)
  have hB' : Eqv (B * (v * A)) B := eqv_trans (mul_respects (eqv_refl _) uA) (mul_one_eqv _)
  have e : Eqv (B + -A + -((-(A * A)) * h)) ((A * h) * ((A * B) * h)) :=
    eqv_trans (add_respects (add_respects (eqv_symm hB') (neg_respects (eqv_symm hA'))) (eqv_refl _))
      (eqv_trans (inv1_algZ41 A B v h) (mul_respects (eqv_refl _)
        (eqv_trans (add_respects (eqv_symm hA') (neg_respects (eqv_symm hB'))) (inv2_algZ41 A B v h))))
  have hh0 := norm_nonneg h
  refine R.le_of_eqv_of_le (norm_respects e) (R.le_trans (norm_mul_le _ _) (R.le_trans
    (R.mul_le_mul_nonneg (norm_mul_le A h) (norm_nonneg _)) (R.le_trans (R.mul_le_mul_left'
      (R.mul_nonneg (norm_nonneg A) hh0) (R.le_trans (norm_mul_le _ _) (R.mul_le_mul_nonneg
        (norm_mul_le A B) hh0))) (cube_bound (norm_nonneg A) (norm_nonneg B) hA hB))))

/-- **`w ↦ 1/(2w)` is holomorphic on `Re w ≥ 1/(j+1)`.** -/
theorem ivZ41_hasDeriv (j : Nat) :
    HasDerivOnD (DZ41 j) (fun v _ => ivZ41 j v) (fun v _ => ivDZ41 j v) (fun m => pC j * (m + 1) + 0) :=
  fun _ _ _ hv hvh hsm => R.le_trans (ivZ41_rem hv hvh) (quad_to_lin _ (norm_nonneg _) hsm)

theorem ivDZ41_bd (j : Nat) (v : Cx) :
    R.Le (norm (ivDZ41 j v)) (R.ofQ (mq (1 * (2 * (j + 1) * (2 * (j + 1)))))) :=
  bd_neg (bd_mul (R.le_trans norm_halfZ41 (R.ofQ_le (by unfold Q.Le mq ofInt; decide)))
    (bd_mul (norm_inv_le _ _) (norm_inv_le _ _)))

/-! ## The image stays in a half-plane -/

theorem normSq_le_normZ41 (z : Cx) : R.Le (normSq z) (norm z * norm z) := by
  have hab := R.mul_nonneg (R.abs_nonneg z.re) (R.abs_nonneg z.im)
  refine R.le_trans (R.le_of_eqv (R.add_respects (R.eqv_symm (abs_sq_eqv z.re)) (R.eqv_symm (abs_sq_eqv z.im))))
    (R.le_trans (R.le_trans (R.le_of_eqv ?_) (R.add_le_add (R.le_refl (R.abs z.re * R.abs z.re + R.abs z.im * R.abs z.im)) (R.add_nn hab hab))) (R.le_of_eqv ?_))
  · exact RE.eqv [R.abs z.re, R.abs z.im] (e1 := .add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
      (e2 := .add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.const 0)) fun v => by qrc
  · exact RE.eqv [R.abs z.re, R.abs z.im] (e1 := .add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
      (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))))
      (e2 := .mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1))) fun v => by qring

/-- `x ≤ N + 1` gives `1/x ≥ 1/(N+1)`. -/
theorem inv_geZ41 {x : R} (hx : R.PosBound x) {N : Nat} (h : R.Le x (R.ofQ (mq (N + 1)))) :
    R.Le (R.ofQ (invSucc N)) (R.inv x hx) := by
  have hI := R.inv_nonneg x hx
  have e1 : R.Eqv (R.ofQ (invSucc N)) (R.ofQ (invSucc N) * (x * R.inv x hx)) :=
    R.eqv_trans (RE.eqv [] (e1 := .const (invSucc N)) (e2 := .mul (.const (invSucc N)) (.const 1)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; push_cast; ring) (R.mul_respects (R.eqv_refl _) (R.eqv_symm (R.mul_inv x hx)))
  refine R.le_trans (R.le_of_eqv e1) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg _))
    (R.mul_le_mul_nonneg h hI)) (R.le_of_eqv ?_))
  exact RE.eqv [R.inv x hx] (e1 := .mul (.const (invSucc N)) (.mul (.const (mq (N + 1))) (.var 0))) (e2 := .var 0)
    fun v => by simp only [RE.ev]; generalize v 0 = y; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt,
      invSucc]; push_cast; ring

/-- The clamp index of the image of `{Re ≥ 1/(j+1), ‖w‖ ≤ M}`. -/
abbrev kIZ41 (j M : Nat) : Nat := 2 * (j + 1) * ((M + 1) * (M + 1))

/-- **`Re(1/(2w)) ≥ 1/(2(j+1)(M+1)² + 1)`** on `Re w ≥ 1/(j+1)`, `‖w‖ ≤ M`. -/
theorem ivZ41_re {j M : Nat} {v : Cx} (hv : DZ41 j v) (hn : R.Le (norm v) (R.ofQ (mq M))) :
    DZ41 (kIZ41 j M) (ivZ41 j v) := by
  have hc := clZ41_re j v
  have hcn : R.Le (norm (clZ41 j v)) (R.ofQ (mq (M + 1))) :=
    R.le_trans (R.le_of_eqv (norm_respects (clZ41_fix hv))) (R.le_mq_up hn (Nat.le_succ M))
  have hsq : R.Le (normSq (clZ41 j v)) (R.ofQ (mq ((M + 1) * (M + 1) - 1 + 1))) := by
    refine R.le_trans (normSq_le_normZ41 _) (R.le_trans (rmul_le2 hcn hcn (R.ofQ_le (ofInt_nonneg _))
      (norm_nonneg _)) (R.le_of_eqv ?_))
    exact RE.eqv [] (e1 := .mul (.const (mq (M + 1))) (.const (mq (M + 1))))
      (e2 := .const (mq ((M + 1) * (M + 1) - 1 + 1))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]
        have : (M + 1) * (M + 1) - 1 + 1 = (M + 1) * (M + 1) := by
          have : 1 ≤ (M + 1) * (M + 1) := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (Nat.succ_ne_zero _) (Nat.succ_ne_zero _))
          omega
        rw [this]; push_cast; ring
  have hI := inv_geZ41 (normSqPB (apZ41 j v)) hsq
  have hc0 : R.Le (R.ofQ 0) (R.ofQ (invSucc j)) := R.ofQ_le (invSucc_nonneg _)
  have hp := rmul_le2 hc hI (R.le_trans hc0 hc) (R.ofQ_le (invSucc_nonneg _))
  have hre : R.Eqv (ivZ41 j v).re (R.ofQ (invSucc 1) * ((clZ41 j v).re * R.inv (normSq (clZ41 j v))
      (normSqPB (apZ41 j v)))) :=
    RE.eqv [(clZ41 j v).re * R.inv (normSq (clZ41 j v)) (normSqPB (apZ41 j v)),
        -((clZ41 j v).im * R.inv (normSq (clZ41 j v)) (normSqPB (apZ41 j v)))]
      (e1 := .add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.const 0) (.var 1))))
      (e2 := .mul (.const (invSucc 1)) (.var 0)) fun v => by qrc
  refine R.le_trans ?_ (R.le_of_le_of_eqv (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) hp) (R.eqv_symm hre))
  refine R.le_trans (R.ofQ_le ?_) (R.le_of_eqv (R.eqv_symm (R.eqv_trans (R.mul_respects (R.eqv_refl _)
    (ofQ_mulE _ _)) (ofQ_mulE _ _))))
  have : (M + 1) * (M + 1) - 1 + 1 = (M + 1) * (M + 1) := by
    have : 1 ≤ (M + 1) * (M + 1) := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (Nat.succ_ne_zero _) (Nat.succ_ne_zero _))
    omega
  unfold Q.Le invSucc kIZ41; simp only [mul_num, mul_den]
  rw [show ((M + 1) * (M + 1) - 1 : Nat) + 1 = (M + 1) * (M + 1) from this]
  push_cast
  have e : (1 : Int) * (2 * (((j : Int) + 1) * (((M : Int) + 1) * ((M : Int) + 1)))) + 1 =
      1 * (2 * ((j : Int) + 1) * (((M : Int) + 1) * ((M : Int) + 1)) + 1) := by ring
  rw [← e]; exact Int.le_add_of_nonneg_right (by decide)

/-! ## The disc geometry of the climb -/

/-- The domain `{Re w ≥ 1/(j+1), ‖w‖ ≤ M}`. -/
abbrev SZ41 (j M : Nat) (v : Cx) : Prop := DZ41 j v ∧ R.Le (norm v) (R.ofQ (mq M))

theorem SZ41_resp {j M : Nat} {u v : Cx} (h : Eqv u v) (hu : SZ41 j M u) : SZ41 j M v :=
  ⟨R.le_of_le_of_eqv hu.1 h.1, R.le_of_eqv_of_le (norm_respects (eqv_symm h)) hu.2⟩

theorem norm_zcVZ41 {a b : R} {K k : Nat} (hk : k ≤ K + 1) : R.Le (norm (zcV a b K k)) (R.abs a + R.abs b) := by
  have hq0 : Q.Le 0 (mq k * invSucc K) := Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)
  have hq1 : Q.Le (mq k * invSucc K) 1 := by
    unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; push_cast; omega
  refine R.add_le_add (R.le_refl _) (R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (R.le_trans
    (R.mul_le_mul_left' (R.abs_nonneg _) (R.le_trans (R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le hq0)))
      (R.ofQ_le hq1))) (R.le_of_eqv (RE.eqv [R.abs b] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0)
        fun v => by simp only [RE.ev]; qeq))))

/-- **The Taylor discs of the climb lie in `S`.** -/
theorem disc_subZ41 {w : Cx} {j0 M0 K k : Nat} (hw : DZ41 j0 w) (hn : R.Le (norm w) (R.ofQ (mq M0)))
    (hk : k ≤ K + 1) {v : Cx} (hv : DB (zcV w.re w.im K k) (8 * j0 + 7) v) : SZ41 (2 * j0 + 1) (M0 + 1) v := by
  have h4 : R.Le (norm (v + -zcV w.re w.im K k)) (R.ofQ (mq 4 * rho (8 * j0 + 7))) := hv
  constructor
  · have h5 : R.Le (R.abs (v.re + -w.re)) (R.ofQ (mq 4 * rho (8 * j0 + 7))) :=
      R.le_trans (abs_re_le (v + -zcV w.re w.im K k)) h4
    have hre := lo_absR h5
    refine R.le_trans ?_ hre
    refine R.le_trans (R.le_of_eqv ?_) (R.add_le_add hw (R.le_refl (-R.ofQ (mq 4 * invSucc (8 * j0 + 7)))))
    exact RE.eqv [] (e1 := .const (invSucc (2 * j0 + 1)))
      (e2 := .add (.const (invSucc j0)) (.neg (.const (mq 4 * invSucc (8 * j0 + 7))))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, neg_num, neg_den,
          mul_num, mul_den]; push_cast; ring
  · have e : Eqv v ((v + -zcV w.re w.im K k) + zcV w.re w.im K k) :=
      CE.eqv [v, zcV w.re w.im K k] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1))
        (fun v => by cering) (fun v => by cering)
    have h41 : Q.Le (mq 4 * invSucc (8 * j0 + 7)) (mq 1) := by
      unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; omega
    refine R.le_trans (R.le_of_eqv (norm_respects e)) (R.le_trans (norm_add_le _ _) (R.le_trans
      (R.add_le_add (R.le_trans h4 (R.ofQ_le h41)) (R.le_trans (norm_zcVZ41 hk) hn)) (R.le_of_eqv ?_)))
    exact RE.eqv [] (e1 := .add (.const (mq 1)) (.const (mq M0))) (e2 := .const (mq (M0 + 1))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den]; push_cast; ring

/-! ## The difference `D(w) = R(1/(2w)) + R(w) − Φ` -/

section Fricke

variable {a : Nat → Int} {B : Nat} (hc : CBd a B) (Φ : Cx)

/-- `D(w) = R(1/(2w)) + R(w) − Φ`. -/
abbrev FZ41 (j M : Nat) (v : Cx) : Cx := RZ41 a hc (kIZ41 j M) (ivZ41 j v) + RZ41 a hc j v + -Φ

/-- `D′(w) = R′(1/(2w))·(−1/(2w²)) + R′(w)`. -/
abbrev FdZ41 (j M : Nat) (v : Cx) : Cx :=
  RdZ41 a hc (kIZ41 j M) (ivZ41 j v) * ivDZ41 j v + RdZ41 a hc j v + ofR (R.ofQ 0)

abbrev BcZ41 (B j M : Nat) : Nat := (KdZ41 B (kIZ41 j M) * (0 + 2) + 2) + 1 * (2 * (j + 1) * (2 * (j + 1)))

theorem FZ41_hasDeriv (j M : Nat) :
    ∃ ω, HasDerivOnD (SZ41 j M) (fun v _ => FZ41 hc Φ j M v) (fun v _ => FdZ41 hc j M v) ω := by
  have h1 : HasDerivOnD (SZ41 j M) (fun v _ => ivZ41 j v) (fun v _ => ivDZ41 j v) (fun m => pC j * (m + 1) + 0) :=
    hasDerivOnD_mono (F := fun v _ => ivZ41 j v) (F' := fun v _ => ivDZ41 j v) (fun v (hv : SZ41 j M v) => hv.1) (ivZ41_hasDeriv j)
  have h2 := compD (D := SZ41 j M) (E := DZ41 (kIZ41 j M)) (fun h hu => R.le_of_le_of_eqv hu h.1)
    (F := fun y => RZ41 a hc (kIZ41 j M) y) (G := fun y => RdZ41 a hc (kIZ41 j M) y)
    (RZ41_hasDeriv hc _) (fun h => RZ41_respects a hc _ h) (K := fun v _ => ivZ41 j v)
    (GK := fun v _ => ivDZ41 j v) h1 (fun v (hv : SZ41 j M v) => ivZ41_re hv.1 hv.2) (B := BcZ41 B j M)
    (fun z _ => R.le_mq_up (RdZ41_bd hc _ _) (Nat.le_add_right _ _))
    (fun z _ => R.le_mq_up (ivDZ41_bd j z) (Nat.le_add_left _ _))
  have h3 : HasDerivOnD (SZ41 j M) (fun v _ => RZ41 a hc j v) (fun v _ => RdZ41 a hc j v) (ωRZ41 B j) :=
    hasDerivOnD_mono (F := fun v _ => RZ41 a hc j v) (F' := fun v _ => RdZ41 a hc j v) (fun v (hv : SZ41 j M v) => hv.1) (RZ41_hasDeriv hc j)
  exact ⟨_, addD (addD h2 h3) (constD (-Φ))⟩

theorem FZ41_respects (j M : Nat) {u v : Cx} (h : Eqv u v) : Eqv (FZ41 hc Φ j M u) (FZ41 hc Φ j M v) :=
  add_respects (add_respects (RZ41_respects a hc _ (ivZ41_respects j h)) (RZ41_respects a hc j h)) (eqv_refl _)

theorem FdZ41_respects (j M : Nat) {u v : Cx} (h : Eqv u v) : Eqv (FdZ41 hc j M u) (FdZ41 hc j M v) :=
  add_respects (add_respects (mul_respects (RdZ41_respects a hc _ (ivZ41_respects j h)) (ivDZ41_respects j h))
    (RdZ41_respects a hc j h)) (eqv_refl _)

theorem FZ41_bd (j M : Nat) (v : Cx) : R.Le (norm (FZ41 hc Φ j M v))
    (R.ofQ (mq ((KZ41 B (kIZ41 j M) * (0 + 2) + 2) + (KZ41 B j * (0 + 2) + 2) + cxM Φ))) :=
  bd_add (bd_add (RZ41_bd hc _ _) (RZ41_bd hc _ _)) (bd_neg (norm_le_cxM Φ))

theorem FdZ41_bd (j M : Nat) (v : Cx) : R.Le (norm (FdZ41 hc j M v))
    (R.ofQ (mq ((KdZ41 B (kIZ41 j M) * (0 + 2) + 2) * (1 * (2 * (j + 1) * (2 * (j + 1)))) +
      (KdZ41 B j * (0 + 2) + 2) + 0))) :=
  bd_add (bd_add (bd_mul (RdZ41_bd hc _ _) (ivDZ41_bd j v)) (RdZ41_bd hc _ _)) zero_le_mq0

/-- The axis hypothesis: `D` vanishes on the positive real axis. -/
abbrev AxisZ41 : Prop := ∀ (x : R) (j k : Nat), DZ41 j (ofR x) → DZ41 k (ivZ41 j (ofR x)) →
  Eqv (RZ41 a hc k (ivZ41 j (ofR x)) + RZ41 a hc j (ofR x)) Φ

theorem hK_Z41 {w : Cx} {M0 : Nat} (hn : R.Le (norm w) (R.ofQ (mq M0))) (m : Nat) :
    R.Le (R.abs w.im * R.ofQ (invSucc (M0 * (8 * m + 8)))) (R.ofQ (invSucc (8 * m + 7))) := by
  refine R.le_trans (R.mul_le_mul_nonneg (R.le_trans (abs_im_le w) hn) (R.ofQ_le (invSucc_nonneg _)))
    (R.le_trans (R.le_of_eqv (ofQ_mulE _ _)) (R.ofQ_le ?_))
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast
  have e : (M0 : Int) * 1 * ((8 * (m : Int) + 7) + 1) + 1 = 1 * (1 * ((M0 : Int) * (8 * (m : Int) + 8) + 1)) := by ring
  rw [← e]; exact Int.le_add_of_nonneg_right (by decide)

/-- **The identity theorem step**: under the axis hypothesis, `R(1/(2w)) + R(w) = Φ` at every `w` with
  `Re w ≥ 1/(j₀+1)`, `‖w‖ ≤ M₀` (with the clamps of the climb). -/
theorem frickeZ41_box (hax : AxisZ41 hc Φ) {w : Cx} {j0 M0 : Nat} (hw : DZ41 j0 w)
    (hn : R.Le (norm w) (R.ofQ (mq M0))) :
    Eqv (RZ41 a hc (kIZ41 (2 * j0 + 1) (M0 + 1)) (ivZ41 (2 * j0 + 1) w) + RZ41 a hc (2 * j0 + 1) w) Φ := by
  obtain ⟨ω, hD⟩ := FZ41_hasDeriv hc Φ (2 * j0 + 1) (M0 + 1)
  have hFuc := uc_of_deriv (fun h hu => SZ41_resp h hu) hD (fun z _ => FdZ41_bd hc _ _ z)
    (fun h => FZ41_respects hc Φ _ _ h)
  have hreal : ∀ M', 0 ≤ M' → Eqv (FZ41 hc Φ (2 * j0 + 1) (M0 + 1) ⟨w.re + R.ofQ (invSucc M'), R.ofQ 0⟩)
      (ofR (R.ofQ 0)) := by
    intro M' _
    have hx0 : R.Le w.re (w.re + R.ofQ (invSucc M')) :=
      R.le_trans (R.le_of_eqv (RE.eqv [w.re] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qrc))
        (R.add_le_add (R.le_refl _) (R.ofQ_le (invSucc_nonneg _)))
    have hD1 : DZ41 (2 * j0 + 1) (ofR (w.re + R.ofQ (invSucc M'))) :=
      R.le_trans (R.ofQ_le (invSucc_anti (by omega))) (R.le_trans hw hx0)
    have hN : R.Le (norm (ofR (w.re + R.ofQ (invSucc M')))) (R.ofQ (mq (M0 + 1))) := by
      refine R.le_trans (R.le_of_eqv (norm_ofR _)) (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add
        (R.le_trans (abs_re_le w) hn) (R.le_trans (R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg _))))
          (R.ofQ_le (invSucc_le_one _)))) (R.le_of_eqv ?_)))
      exact RE.eqv [] (e1 := .add (.const (mq M0)) (.const 1)) (e2 := .const (mq (M0 + 1))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, show (1 : Q).num = 1 from rfl,
          show (1 : Q).den = 1 from rfl]; push_cast; ring
    have hx := hax _ _ _ hD1 (ivZ41_re hD1 hN)
    exact eqv_trans (add_respects hx (eqv_refl _)) (add_neg Φ)
  have hz := vert_zero (S := SZ41 (2 * j0 + 1) (M0 + 1)) (m := 8 * j0 + 7) hD
    (fun h => FZ41_respects hc Φ _ _ h) (fun h => FdZ41_respects hc _ _ h) (fun z _ => FZ41_bd hc Φ _ _ z)
    (fun z _ => FdZ41_bd hc _ _ z) hFuc w.re w.im (M0 * (8 * (8 * j0 + 7) + 8)) (hK_Z41 hn _)
    (fun k hk v hv => disc_subZ41 hw hn hk hv) (M0 := 0) hreal
  exact cxe_of_sub0 hz

/-- **The Fricke rule on the whole right half-plane**, from the axis hypothesis. -/
theorem fricke_of_axisZ41 (hax : AxisZ41 hc Φ) : FrickeZ41 a hc Φ := by
  intro w j k hj hk
  have hb := frickeZ41_box hc Φ hax hj (norm_le_cxM w)
  have hj' : DZ41 (2 * j + 1) w := R.le_trans (R.ofQ_le (invSucc_anti (by omega))) hj
  have hiv := ivZ41_indep hj hj'
  have hk' : DZ41 k (ivZ41 (2 * j + 1) w) := R.le_of_le_of_eqv hk hiv.1
  have hI := ivZ41_re hj' (R.le_mq_up (norm_le_cxM w) (Nat.le_succ _))
  refine eqv_trans (add_respects (eqv_trans (RZ41_respects a hc k hiv) (RZ41_indep hc hk' hI))
    (RZ41_indep hc hj hj')) hb

end Fricke

end TDLean.Millennium.BSD.MCx
