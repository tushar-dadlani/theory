/-
  TDLean.Constructive.CxOddUp -- **W1141: the Paley–Wiener vanishing for entire integrands, and `∫ H(x)e^{ibx}/x dx = 0`
  on the mean-zero class** (move 16, H2 option A).

  * **`Cx.ou_zero`** (generic): an entire `G` with `‖G(z)‖ ≤ K₀‖K‖⁴` on the closed upper half-plane wherever `zK = 1`
    (and `‖K‖ ≤ 4`) has `∫_ℝ G = 0` (shift of the real line to `Im z = Y → ∞`, as `Cx.pw_main` of W935, but with no
    kernel: the integrand itself is entire);
  * **`Cx.odd_pw_zero`**: for `f ∈ PWL a` with `∫ f = 0` and `b ≥ 2a`, `∫_ℝ H₅(x) e^{ibx} dx = 0`, where `H = z·H₅`
    (`Cx.PWL.h5`, W1140); this is `∫_ℝ |f̂|²(x) e^{ibx}/x dx = 0`, the fifth-order vanishing that kills the new atom
    `−sin(2au)/u` of the odd/mean-zero certificate;
  * **`Cx.odd_pw_zeroN`**: the same with `e^{−ibx}` (by reflection, `H₅` odd).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxOddPWLz
import TDLean.Constructive.CxPsiCrit
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The far hypothesis on an integrand. -/
abbrev OuFar (G : Cx → Cx) (K0 : Nat) : Prop :=
  ∀ (z K : Cx) (α β : Q), R.Le (R.ofQ 0) z.im → Eqv (z * K) (ofR (R.ofQ 1)) → Q.Le 0 α → Q.Le 0 β → Q.Le β (mq 4) →
    R.Le (norm K) (R.ofQ α) → R.Le (norm K) (R.ofQ β) → R.Le (norm (G z)) (R.ofQ (mq K0 * (α * α * β * β)))

theorem ou_b4 (n : Nat) : Q.Le (mq (2 * (1 + 1)) * invSucc n) (mq 4) :=
  Q.le_trans (Q.mul_le_mul_left' (ofInt_nonneg _) (invSucc_le_one n)) (Q.le_of_eqv (qmul1 _))

section Gen
variable {G G' : Cx → Cx} (EG : Ent G G') {K0 : Nat} (hG : OuFar G K0)

include hG in
theorem ou_Y_mix (Y' : Nat) (u : R) {α β : Q} (hα : Q.Le 0 α) (hβ : Q.Le 0 β) (hβ4 : Q.Le β (mq 4))
    (ha : R.Le (norm (rxKK 1 ⟨u, R.ofQ (mq (Y' + 1))⟩)) (R.ofQ α))
    (hbK : R.Le (norm (rxKK 1 ⟨u, R.ofQ (mq (Y' + 1))⟩)) (R.ofQ β)) :
    R.Le (norm (G ⟨u, R.ofQ (mq (Y' + 1))⟩)) (R.ofQ (mq K0 * (α * α * β * β))) :=
  hG _ _ α β (pu_Y_im Y' u) (kmul_far (pu_Y_far Y' u)) hα hβ hβ4 ha hbK

include hG in
theorem ou_Y_pt (Y' : Nat) (n : Nat) (u : R) (hu : R.Le (R.ofQ (mq n)) (R.abs u)) :
    R.Le (norm (G ⟨u, R.ofQ (mq (Y' + 1))⟩)) (R.ofQ (mq (K0 * 256) * (invSucc n * invSucc n))) := by
  have hK := kern_inv_bd (kmul_far (pu_Y_far Y' u)) (pu_Y_norm Y' u hu)
  have h0 : Q.Le 0 (mq (2 * (1 + 1)) * invSucc n) := Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)
  refine R.le_trans (ou_Y_mix hG Y' u h0 h0 (ou_b4 n) hK hK) (R.ofQ_le ?_)
  have q := pu_q4 (invSucc n) (invSucc_nonneg n) (invSucc_le_one n) (mq K0) (ofInt_nonneg _)
  refine Q.le_trans (Q.le_of_eqv ?_) (Q.le_trans q (Q.le_of_eqv ?_))
  · generalize invSucc n = i; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring
  · generalize invSucc n = i; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring

include hG in
theorem ou_Y_dec (Y' : Nat) : TDecay (fun u => G ⟨u, R.ofQ (mq (Y' + 1))⟩) (K0 * 256) :=
  pu_tdec (ou_Y_pt hG Y')

theorem ou_q_mix (i y : Q) (hi0 : Q.Le 0 i) (hy0 : Q.Le 0 y) (hy1 : Q.Le y 1) (c : Q) (hc : Q.Le 0 c) :
    Q.Le (c * (mq 4 * i * (mq 4 * i) * (mq 4 * y) * (mq 4 * y))) (c * mq 256 * y * (i * i)) := by
  have e1 : Q.Eqv (c * (mq 4 * i * (mq 4 * i) * (mq 4 * y) * (mq 4 * y))) (c * mq 256 * (i * i) * y * y) := by
    unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring
  have e2 : Q.Eqv (c * mq 256 * (i * i) * y * 1) (c * mq 256 * y * (i * i)) := by
    unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; push_cast; iring
  exact Q.le_trans (Q.le_of_eqv e1) (Q.le_trans (Q.mul_le_mul_left' (Q.mul_nonneg (Q.mul_nonneg
    (Q.mul_nonneg hc (ofInt_nonneg _)) (Q.mul_nonneg hi0 hi0)) hy0) hy1) (Q.le_of_eqv e2))

include hG in
theorem ou_Y_tail (Y' : Nat) (i : Nat) (u : R) (hu : R.Le (R.ofQ (mq (0 + 1 + i))) (R.abs u)) :
    R.Le (norm (G ⟨u, R.ofQ (mq (Y' + 1))⟩)) (R.ofQ (mq (K0 * 256) * invSucc Y') * r2 i) := by
  have hu' : R.Le (R.ofQ (mq i)) (R.abs u) := R.le_trans (R.ofQ_le (mq_le_of (Nat.le_add_left i (0 + 1)))) hu
  have hKa := kern_inv_bd (kmul_far (pu_Y_far Y' u)) (pu_Y_norm Y' u hu')
  have hKb := kern_inv_bd (kmul_far (pu_Y_far Y' u)) (pu_Y_normY Y' u)
  have ha0 : Q.Le 0 (mq (2 * (1 + 1)) * invSucc i) := Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)
  have hb0 : Q.Le 0 (mq (2 * (1 + 1)) * invSucc Y') := Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)
  refine R.le_trans (ou_Y_mix hG Y' u ha0 hb0 (ou_b4 Y') hKa hKb) (R.le_trans (R.ofQ_le (ou_q_mix (invSucc i) (invSucc Y')
    (invSucc_nonneg i) (invSucc_nonneg Y') (invSucc_le_one Y') (mq K0) (ofInt_nonneg _))) (R.le_of_eqv ?_))
  refine R.eqv_trans ?_ (R.mul_respects (R.eqv_refl _) (R.eqv_symm (r2_eqv i)))
  refine R.eqv_trans (R.ofQ_eqv ?_) (ofQ_mul2 _ _)
  generalize invSucc i = a; generalize invSucc Y' = y
  unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring

include hG in
theorem ou_Y_mid (Y' : Nat) (u : R) :
    R.Le (norm (G ⟨u, R.ofQ (mq (Y' + 1))⟩)) (R.ofQ (mq (K0 * 256) * invSucc Y')) := by
  have hKb := kern_inv_bd (kmul_far (pu_Y_far Y' u)) (pu_Y_normY Y' u)
  have hb0 : Q.Le 0 (mq (2 * (1 + 1)) * invSucc Y') := Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)
  refine R.le_trans (ou_Y_mix hG Y' u hb0 hb0 (ou_b4 Y') hKb hKb) (R.le_trans (R.ofQ_le (ou_q_mix (invSucc Y') (invSucc Y')
    (invSucc_nonneg Y') (invSucc_nonneg Y') (invSucc_le_one Y') (mq K0) (ofInt_nonneg _))) (R.ofQ_le ?_))
  have hy := invSucc_nonneg Y'
  have hy1 := invSucc_le_one Y'
  have hyy : Q.Le (invSucc Y' * invSucc Y') 1 := Q.le_trans (Q.mul_le_mul_left' hy hy1) (Q.le_trans (Q.le_of_eqv (qmul1 _)) hy1)
  have e : Q.Eqv (mq K0 * mq 256 * invSucc Y' * 1) (mq (K0 * 256) * invSucc Y') := by
    generalize invSucc Y' = y
    unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; push_cast; iring
  exact Q.le_trans (Q.mul_le_mul_left' (Q.mul_nonneg (Q.mul_nonneg (ofInt_nonneg _) (ofInt_nonneg _)) hy) hyy) (Q.le_of_eqv e)

include hG in
/-- **The top line is small**: `‖∫ G(x + iY) dx‖ ≤ 12C/(Y'+1)`. -/
theorem ou_Y_int (Y' : Nat) {ω : Nat → Nat → Nat} {K : Nat}
    (hU : LocUC (fun u => G ⟨u, R.ofQ (mq (Y' + 1))⟩) ω) (hD : TDecay (fun u => G ⟨u, R.ofQ (mq (Y' + 1))⟩) K) :
    R.Le (norm (LInt _ hU hD)) (R.ofQ (mq 12 * (mq (K0 * 256) * invSucc Y'))) := by
  have hc : R.Le (R.ofQ 0) (R.ofQ (mq (K0 * 256) * invSucc Y')) := R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _))
  have tail := LInt_tail hU hD 0 hc fun i u hu => ou_Y_tail hG Y' i u hu
  have mid := intI_bound_R (hU (0 + 1)) (negmq_abs_le (0 + 1)) (mq_abs_le (0 + 1)) hc fun u _ => ou_Y_mid hG Y' u
  have hab : Q.Le (Q.abs (mq (0 + 1) - -mq (0 + 1))) (mq (1 + 1)) := qabs_sub_le (negmq_abs_le 1) (mq_abs_le 1)
  have mid2 := R.le_trans mid (R.add_le_add (R.mul_le_mul_left' hc (R.ofQ_le hab)) (R.mul_le_mul_left' hc (R.ofQ_le hab)))
  generalize LInt _ hU hD = L at tail ⊢
  generalize intI _ (hU (0 + 1)) (negmq_abs_le (0 + 1)) (mq_abs_le (0 + 1)) = I at tail mid2
  have e : Eqv L ((L + -I) + I) := CE.eqv [L, I] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1))
    (fun v => by cering) (fun v => by cering)
  exact R.le_trans (R.le_of_eqv (norm_respects e)) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add tail mid2)
    (R.le_of_eqv (pu_sum_eqv _))))

include hG in
/-- **A vertical side**: `‖G(z)‖ ≤ C/(N+1)` for `|Re z| ≥ N + 1`, `0 ≤ Im z ≤ Y`. -/
theorem ou_vside (Y : Q) (N : Nat) {x : Q} (hx : Q.Le (mq (N + 1)) (Q.abs x)) (t : R) :
    R.Le (norm (G (vp x 0 Y t))) (R.ofQ (mq (K0 * 256) * invSucc N)) := by
  have him : R.Le (R.ofQ 0) (vp x 0 Y t).im := R.clampQ_lo _ _ _
  have hre : R.Le (R.ofQ (mq (N + 1))) (R.abs (vp x 0 Y t).re) :=
    R.le_trans (R.ofQ_le hx) (R.le_of_eqv (R.eqv_symm (R.abs_ofQ_eqv x)))
  have hre1 : R.Le (R.ofQ (mq 1)) (R.abs (vp x 0 Y t).re) := R.le_trans (R.ofQ_le (mq_le_of (Nat.le_add_left 1 N))) hre
  have hfar : Far 0 0 1 (vp x 0 Y t) := Or.inl (R.le_trans (R.ofQ_le (Q.le_trans (invSucc_le_one 1)
    (show Q.Le 1 (mq 1) by decide))) (R.le_trans hre1 (R.le_of_eqv (R.abs_respects
      (RE.eqv [(vp x 0 Y t).re] (e1 := .var 0) (e2 := .add (.var 0) (.neg (.const 0))) fun v => by qrc)))))
  have hz : R.Le (R.ofQ (mq (N + 1) * invSucc 1)) (norm (vp x 0 Y t)) :=
    R.le_trans (R.ofQ_le (Q.le_trans (Q.mul_le_mul_left' (ofInt_nonneg _) (invSucc_le_one 1)) (Q.le_of_eqv (qmul1 _))))
      (R.le_trans hre (R.le_trans (R.le_of_eqv (RE.eqv [R.abs (vp x 0 Y t).re] (e1 := .var 0)
        (e2 := .add (.var 0) (.const 0)) fun v => by qrc)) (R.add_le_add (R.le_refl _) (R.abs_nonneg _))))
  have hK := kern_inv_bd (kmul_far hfar) hz
  have h0 : Q.Le 0 (mq (2 * (1 + 1)) * invSucc N) := Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)
  refine R.le_trans (hG _ _ _ _ him (kmul_far hfar) h0 h0 (ou_b4 N) hK hK) (R.ofQ_le ?_)
  have q := pu_q4 (invSucc N) (invSucc_nonneg N) (invSucc_le_one N) (mq K0) (ofInt_nonneg _)
  have hii : Q.Le (invSucc N * invSucc N) (invSucc N) :=
    Q.le_trans (Q.mul_le_mul_left' (invSucc_nonneg N) (invSucc_le_one N)) (Q.le_of_eqv (qmul1 _))
  refine Q.le_trans (Q.le_of_eqv ?_) (Q.le_trans q (Q.le_trans (Q.mul_le_mul_left' (Q.mul_nonneg (ofInt_nonneg _)
    (ofInt_nonneg _)) hii) (Q.le_of_eqv ?_)))
  · generalize invSucc N = i; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring
  · generalize invSucc N = i; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring

/-- The top-line data. -/
def ou_Y_loc (Y' : Nat) : (ω : Nat → Nat → Nat) ×' LocUC (fun u => G ⟨u, R.ofQ (mq (Y' + 1))⟩) ω :=
  ⟨_, ps_locE EG (mq (Y' + 1)) (pu_absY Y')⟩

include EG hG in
/-- **The Paley–Wiener vanishing for an entire integrand**: `∫_ℝ G = 0`. -/
theorem ou_zero {ω : Nat → Nat → Nat} {K : Nat} (hU : LocUC (fun u => G ⟨u, R.ofQ 0⟩) ω)
    (hD : TDecay (fun u => G ⟨u, R.ofQ 0⟩) K) : Eqv (LInt (fun u => G ⟨u, R.ofQ 0⟩) hU hD) (ofR (R.ofQ 0)) := by
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := 12 * (K0 * 256)) fun k => ?_)
  have sA := shift_gen (F := G) (fun h => EG.eF h) (pu_hy k) (pu_hb1 k) (pu_hb2 k)
    (fun N => ((EG.holo (sgR_bd N (pu_hy k) (pu_hb1 k) (pu_hb2 k))).uF.mono (fun _ h => h)))
    (fun N => rect_cauchy (F := G) (fun e => EG.eF e) (EG.holo (sgR_bd N (pu_hy k) (pu_hb1 k) (pu_hb2 k))).uF
      (EG.holo (sgR_bd N (pu_hy k) (pu_hb1 k) (pu_hb2 k))).der (show 1 ≤ N + 1 + (k + 1) by omega) (sgR N (pu_hy k))
      (fun _ h => h) (sgR_bd N (pu_hy k) (pu_hb1 k) (pu_hb2 k)))
    (ou_Y_loc EG k).2 (ou_Y_dec hG k) hU hD (C := K0 * 256)
    (fun N t => ou_vside hG (mq (k + 1)) N (Q.le_abs_self _) t)
    (fun N t => ou_vside hG (mq (k + 1)) N (Q.le_trans (Q.le_abs_self _) (Q.le_of_eqv (Q.eqv_symm (Q.abs_neg _)))) t)
  have far := ou_Y_int hG k (ou_Y_loc EG k).2 (ou_Y_dec hG k)
  refine R.le_trans (R.le_of_eqv (norm_respects (pu_lim_alg _ _ _ sA))) (R.le_trans far (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .const (mq 12 * (mq (K0 * 256) * invSucc k)))
    (e2 := .add (.const 0) (.const (ofInt ((12 * (K0 * 256) : Nat) : Int) * invSucc k))) fun v => by
      simp only [RE.ev]; generalize K0 * 256 = c; unfold Q.Eqv mq ofInt
      simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; push_cast; iring

end Gen

/-! ## The instance `G = H₅(z) e^{ibz}` -/

/-- `G(z) = H₅(z) e^{ibz}`. -/
abbrev ouG (L : List (Q × Q)) (b : Q) (z : Cx) : Cx := spH5 L z * paE (spFr b) z

def ouGEnt (L : List (Q × Q)) (b : Q) := (spH5E L).2.mul (paEEnt (spFr b) (spFr_bd b))

theorem ou_k5_alg (z K W : Cx) (h : Eqv (z * K) (ofR (R.ofQ 1))) :
    Eqv W ((z * z * z * z * z * W) * (K * K * K * K * K)) := by
  refine eqv_symm (eqv_trans (CE.eqv [z, K, W]
    (e1 := .mul (.mul (.mul (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.var 2))
      (.mul (.mul (.mul (.mul (.var 1) (.var 1)) (.var 1)) (.var 1)) (.var 1)))
    (e2 := .mul (.mul (.mul (.mul (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))) (.mul (.var 0) (.var 1)))
      (.mul (.var 0) (.var 1))) (.mul (.var 0) (.var 1))) (.var 2)) (fun v => by pwcer) (fun v => by pwcer)) ?_)
  refine eqv_trans (mul_respects (mul_respects (mul_respects (mul_respects (mul_respects h h) h) h) h) (eqv_refl W)) ?_
  exact CE.eqv [W] (e1 := .mul (.mul (.mul (.mul (.mul (.const 1) (.const 1)) (.const 1)) (.const 1)) (.const 1)) (.var 0))
    (e2 := .var 0) (fun v => by pwcer) (fun v => by pwcer)

/-- **The far bound of the instance.** -/
theorem ou_far {a : Q} (f : PWL a) (hz : f.MZ) {b : Q} (hb : Q.Le 0 b) (hab : Q.Le (a + a) b) :
    OuFar (ouG f.spec.L b) (puK0 f.spec.L * 4) := by
  intro z K α β hy hzK hα hβ hβ4 ha hbK
  have e : Eqv (ouG f.spec.L b z) ((z * z * z * z * z * (spH5 f.spec.L z * exp (spFr b * z))) * (K * K * K * K * K)) :=
    eqv_trans (mul_respects (eqv_refl _) (eqv_symm (paE_eqv _ _))) (ou_k5_alg z K _ hzK)
  have k5 : R.Le (norm (K * K * K * K * K)) (R.ofQ (α * α * β * β * mq 4)) :=
    qbd_mul (Q.mul_nonneg (Q.mul_nonneg (Q.mul_nonneg hα hα) hβ) hβ) (k4mix_le hα hβ ha hbK) (R.le_trans hbK (R.ofQ_le hβ4))
  refine R.le_of_eqv_of_le (norm_respects e) (R.le_trans (qbd_mul (ofInt_nonneg _) (odd_z5 f hz hb hab hy) k5) (R.le_of_eqv ?_))
  refine R.ofQ_eqv ?_
  generalize puK0 f.spec.L = c; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring

/-- The real-line data of the instance. -/
def ou_loc0 (L : List (Q × Q)) (b : Q) : (ω : Nat → Nat → Nat) ×' LocUC (fun u => ouG L b ⟨u, R.ofQ 0⟩) ω :=
  ⟨_, ps_locE (ouGEnt L b) 0 ps_abs0⟩

theorem ou_n1 (n : Nat) (hn : 1 ≤ n) : Q.Le (mq (n + 1) * invSucc 1) (mq n) := by
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; omega

/-- The decay constant on the real line. -/
abbrev ouD (L : List (Q × Q)) (b : Q) : Nat := puK0 L * 4 * 256 + (ouGEnt L b).B 2

theorem ou_dec0 {a : Q} (f : PWL a) (hz : f.MZ) {b : Q} (hb : Q.Le 0 b) (hab : Q.Le (a + a) b) :
    TDecay (fun u => ouG f.spec.L b ⟨u, R.ofQ 0⟩) (ouD f.spec.L b) := by
  have hG := ou_far f hz hb hab
  have h0 : ∀ u : R, R.Le (R.ofQ 0) (⟨u, R.ofQ 0⟩ : Cx).im := fun u => R.le_refl _
  -- the far estimate for `|u| ≥ m`, `m ≥ 1`
  have far : ∀ (m : Nat) (u : R), 1 ≤ m → R.Le (R.ofQ (mq m)) (R.abs u) →
      R.Le (norm (ouG f.spec.L b ⟨u, R.ofQ 0⟩)) (R.ofQ (mq (puK0 f.spec.L * 4 * 256) * (invSucc m * invSucc m))) := by
    intro m u hm hu
    have hre : R.Le (R.ofQ (mq m)) (R.abs (⟨u, R.ofQ 0⟩ : Cx).re) := hu
    have hF : Far 0 0 1 (⟨u, R.ofQ 0⟩ : Cx) := Or.inl (R.le_trans (R.ofQ_le (Q.le_trans (invSucc_le_one 1)
      (mq_le_of hm))) (R.le_trans hre (R.le_of_eqv (R.abs_respects (RE.eqv [u] (e1 := .var 0)
        (e2 := .add (.var 0) (.neg (.const 0))) fun v => by qrc)))))
    have hzn : R.Le (R.ofQ (mq (m + 1) * invSucc 1)) (norm (⟨u, R.ofQ 0⟩ : Cx)) :=
      R.le_trans (R.ofQ_le (ou_n1 m hm)) (R.le_trans hre (abs_re_le _))
    have hK := kern_inv_bd (kmul_far hF) hzn
    have hk0 : Q.Le 0 (mq (2 * (1 + 1)) * invSucc m) := Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)
    refine R.le_trans (hG _ _ _ _ (h0 u) (kmul_far hF) hk0 hk0 (ou_b4 m) hK hK) (R.ofQ_le ?_)
    have q := pu_q4 (invSucc m) (invSucc_nonneg m) (invSucc_le_one m) (mq (puK0 f.spec.L * 4)) (ofInt_nonneg _)
    refine Q.le_trans (Q.le_of_eqv ?_) (Q.le_trans q (Q.le_of_eqv ?_))
    · generalize invSucc m = i; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring
    · generalize invSucc m = i; generalize puK0 f.spec.L = c
      unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring
  refine pu_tdec fun n u hu => ?_
  have hD : Q.Le (mq (puK0 f.spec.L * 4 * 256)) (mq (ouD f.spec.L b)) := mq_le_of (Nat.le_add_right _ _)
  have hii : Q.Le 0 (invSucc n * invSucc n) := Q.mul_nonneg (invSucc_nonneg n) (invSucc_nonneg n)
  cases n with
  | succ n' =>
    exact R.le_trans (far (n' + 1) u (Nat.succ_le_succ (Nat.zero_le _)) hu) (R.ofQ_le (Q.mul_le_mul (ofInt_nonneg _) hD hii (Q.le_refl _)))
  | zero =>
    have e1 : Q.Eqv (mq (ouD f.spec.L b) * (invSucc 0 * invSucc 0)) (mq (ouD f.spec.L b)) := by
      unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring
    refine R.le_trans ?_ (R.ofQ_le (Q.le_of_eqv (Q.eqv_symm e1)))
    rcases shDich (R.abs u) 1 1 with h1 | h1
    · have hball : Ball 2 (⟨u, R.ofQ 0⟩ : Cx) := by
        show R.Le (R.abs u + R.abs (R.ofQ 0)) (R.ofQ (mq 2))
        refine R.le_trans (R.add_le_add h1 (R.le_of_eqv (R.abs_ofQ_eqv 0))) (R.le_of_eqv ?_)
        exact RE.eqv [] (e1 := .add (.const (1 + invSucc 1 + invSucc 1)) (.const (Q.abs 0))) (e2 := .const (mq 2)) fun v => by
          simp only [RE.ev]; decide
      refine R.le_trans ((ouGEnt f.spec.L b).bF 2 _ hball) (R.ofQ_le (mq_le_of (Nat.le_add_left _ _)))
    · have h1' : R.Le (R.ofQ (mq 1)) (R.abs u) := R.le_trans (R.ofQ_le (show Q.Le (mq 1) 1 by decide)) h1
      refine R.le_trans (far 1 u (Nat.le_refl 1) h1') (R.ofQ_le (Q.le_trans (Q.mul_le_mul_left' (ofInt_nonneg _)
        (show Q.Le (invSucc 1 * invSucc 1) 1 by decide)) (Q.le_trans (Q.le_of_eqv (qmul1 _)) hD)))

/-- **`∫_ℝ H₅(x) e^{ibx} dx = 0`** for mean-zero `f ∈ PWL a` and `b ≥ 2a`; i.e. `∫_ℝ |f̂|²(x) e^{ibx}/x dx = 0`. -/
theorem odd_pw_zero {a : Q} (f : PWL a) (hz : f.MZ) {b : Q} (hb : Q.Le 0 b) (hab : Q.Le (a + a) b) :
    Eqv (LInt (fun u => ouG f.spec.L b ⟨u, R.ofQ 0⟩) (ou_loc0 f.spec.L b).2 (ou_dec0 f hz hb hab)) (ofR (R.ofQ 0)) :=
  ou_zero (ouGEnt f.spec.L b) (ou_far f hz hb hab) _ _

/-- `H₅(x) e^{−ibx}`. -/
abbrev ouGN (L : List (Q × Q)) (b : Q) (u : R) : Cx := spH5 L ⟨u, R.ofQ 0⟩ * paE (-spFr b) ⟨u, R.ofQ 0⟩

theorem ouGN_pt (L : List (Q × Q)) (b : Q) (u : R) : Eqv (ouGN L b u) (-ouG L b ⟨-u, R.ofQ 0⟩) := by
  have e0 : Eqv (⟨-u, R.ofQ 0⟩ : Cx) (-(⟨u, R.ofQ 0⟩ : Cx)) :=
    ⟨R.eqv_refl _, RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun v => by simp only [RE.ev]; decide⟩
  have e1 : Eqv (spH5 L ⟨-u, R.ofQ 0⟩) (-spH5 L ⟨u, R.ofQ 0⟩) := eqv_trans ((spH5E L).2.eF e0) (spH5_odd L _)
  have e2 : Eqv (paE (spFr b) ⟨-u, R.ofQ 0⟩) (paE (-spFr b) ⟨u, R.ofQ 0⟩) := by
    refine eqv_trans (eqv_symm (paE_eqv _ _)) (eqv_trans (exp_respects (eqv_trans (mul_respects (eqv_refl _) e0) ?_))
      (paE_eqv _ _))
    exact CE.eqv [spFr b, ⟨u, R.ofQ 0⟩] (e1 := .mul (.var 0) (.neg (.var 1))) (e2 := .mul (.neg (.var 0)) (.var 1))
      (fun v => by pwcer) (fun v => by pwcer)
  show Eqv _ (-(spH5 L ⟨-u, R.ofQ 0⟩ * paE (spFr b) ⟨-u, R.ofQ 0⟩))
  refine eqv_symm (eqv_trans (neg_respects (mul_respects e1 e2)) ?_)
  exact CE.eqv [spH5 L ⟨u, R.ofQ 0⟩, paE (-spFr b) ⟨u, R.ofQ 0⟩] (e1 := .neg (.mul (.neg (.var 0)) (.var 1)))
    (e2 := .mul (.var 0) (.var 1)) (fun v => by pwcer) (fun v => by pwcer)

def ouGN_loc (L : List (Q × Q)) (b : Q) : (ω : Nat → Nat → Nat) ×' LocUC (ouGN L b) ω :=
  ⟨_, ps_locE ((spH5E L).2.mul (paEEnt (-spFr b) (bd_neg (spFr_bd b)))) 0 ps_abs0⟩

theorem ouGN_dec {a : Q} (f : PWL a) (hz : f.MZ) {b : Q} (hb : Q.Le 0 b) (hab : Q.Le (a + a) b) :
    TDecay (ouGN f.spec.L b) (ouD f.spec.L b) := fun n u hu => by
  refine R.le_of_eqv_of_le (norm_respects (ouGN_pt f.spec.L b u)) (R.le_of_eqv_of_le (norm_neg _) ?_)
  exact ou_dec0 f hz hb hab n (-u) (R.le_trans hu (R.le_of_eqv (R.eqv_symm (R.abs_neg_eqv u))))

/-- Reflection with a sign: `g(u) = −f(−u)` and `∫ f = 0` give `∫ g = 0`. -/
theorem ou_lint_refl {f g : R → Cx} {ω1 ω2 : Nat → Nat → Nat} {K1 K2 : Nat} (hU : LocUC f ω1) (hD : TDecay f K1)
    (hUg : LocUC g ω2) (hDg : TDecay g K2) (h : ∀ u, Eqv (g u) (-f (-u))) (h0 : Eqv (LInt f hU hD) (ofR (R.ofQ 0))) :
    Eqv (LInt g hUg hDg) (ofR (R.ofQ 0)) := by
  have hUF := locuc_cmul (ofR (R.ofQ (-1))) hU
  have hDF := decay_cmul (ofR (R.ofQ (-1))) hD
  have hUFn := locuc_neg (f := fun u => ofR (R.ofQ (-1)) * f u) hUF
  have hDFn : TDecay (fun u => (fun u => ofR (R.ofQ (-1)) * f u) (-u)) (cxM (ofR (R.ofQ (-1))) * K1) := fun n u hu =>
    hDF n (-u) (R.le_trans hu (R.le_of_eqv (R.eqv_symm (R.abs_neg_eqv u))))
  have c1 := LInt_congr hUg hDg hUFn hDFn (fun u => eqv_trans (h u)
    (CE.eqv [f (-u)] (e1 := .neg (.var 0)) (e2 := .mul (.const (-1)) (.var 0)) (fun v => by pwcer) (fun v => by pwcer)))
  have c2 := LInt_neg hUF hDF hUFn hDFn
  have c3 := LInt_cmul (ofR (R.ofQ (-1))) hU hD hUF hDF
  refine eqv_trans c1 (eqv_trans c2 (eqv_trans c3 (eqv_trans (mul_respects (eqv_refl _) h0) ?_)))
  exact CE.eqv [] (e1 := .mul (.const (-1)) (.const 0)) (e2 := .const 0) (fun v => by pwcer) (fun v => by pwcer)

/-- **`∫_ℝ H₅(x) e^{−ibx} dx = 0`.** -/
theorem odd_pw_zeroN {a : Q} (f : PWL a) (hz : f.MZ) {b : Q} (hb : Q.Le 0 b) (hab : Q.Le (a + a) b) :
    Eqv (LInt (ouGN f.spec.L b) (ouGN_loc f.spec.L b).2 (ouGN_dec f hz hb hab)) (ofR (R.ofQ 0)) :=
  ou_lint_refl (ou_loc0 f.spec.L b).2 (ou_dec0 f hz hb hab) (ouGN_loc f.spec.L b).2 (ouGN_dec f hz hb hab)
    (ouGN_pt f.spec.L b) (odd_pw_zero f hz hb hab)

end Cx

end TDLean.Constructive
