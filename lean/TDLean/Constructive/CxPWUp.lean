/-
  TDLean.Constructive.CxPWUp -- **W935: the Paley–Wiener residue lemma for spectral weights of type `≤ b`**
  (move 11, Weil positivity for all test functions of small support).

  For a spectral weight `H` (`Cx.Spec`) whose frequencies satisfy `|λ_j| ≤ b`, the function
  `G(z) = H(z) e^{ibz}` is bounded by `K₀/|z|⁴` in the closed upper half-plane: every exponential of
  `z⁴G = Σ_j c_j (e^{i(b+λ_j)z} + e^{i(b−λ_j)z}) + c₀ e^{ibz}` has a nonnegative frequency (`Cx.pu_z4`).
  Shifting the real line to `Im z = Y → ∞`:
  * **`Cx.pw_zero`**: `∫_ℝ H(x) e^{ibx} / (x − ζ) dx = 0` for `Im ζ < 0`;
  * **`Cx.pw_res`**: `∫_ℝ H(x) e^{ibx} / (x − ζ) dx = 2πi H(ζ) e^{ibζ}` for `0 < Im ζ`
  (`1/(z − ζ)` is `Cx.kern`; rational `ζ`). These evaluate the pole term of Weil's functional and kill the
  extension terms of the dual certificate (move 11).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPWLClass
import TDLean.Constructive.CxSpecFT
import TDLean.Constructive.CxRectCIF
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Exponentials in the upper half-plane -/

theorem pu_exp_le {μ : Q} (hμ : Q.Le 0 μ) {z : Cx} (hy : R.Le (R.ofQ 0) z.im) :
    R.Le (norm (exp (spFr μ * z))) (R.ofQ (mq 2)) := by
  have hre : R.Le (spFr μ * z).re (R.ofQ 0) := by
    refine R.le_trans (R.le_of_eqv (sp_re_pos μ z)) ?_
    refine R.le_trans (R.neg_le_neg (R.mul_nonneg (R.ofQ_le hμ) hy)) (R.le_of_eqv ?_)
    exact RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by simp only [RE.ev]; decide
  refine R.le_trans (norm_exp_le2 _) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2))
    (R.le_trans (R.exp_mono hre) (R.le_of_eqv R.exp_zero))) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .mul (.const (mq 2)) (.const 1)) (e2 := .const (mq 2)) fun v => by simp only [RE.ev]; decide

theorem pu_addq (a b : Q) : Eqv (ofR (R.ofQ (a + b))) (ofR (R.ofQ a) + ofR (R.ofQ b)) :=
  ⟨RE.eqv [] (e1 := .const (a + b)) (e2 := .add (.const a) (.const b)) fun v => Q.eqv_refl _,
    RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun v => by simp only [RE.ev]; decide⟩

theorem pu_arg (l b : Q) (z : Cx) : Eqv (spFr l * z + spFr b * z) (spFr (b + l) * z) := by
  refine eqv_trans ?_ (mul_respects (mul_respects (eqv_refl cI)
    (eqv_symm (pu_addq b l)))
    (eqv_refl z))
  exact CE.eqv [ofR (R.ofQ l), ofR (R.ofQ b), z] (e1 := .add (.mul (.mul .ci (.var 0)) (.var 2)) (.mul (.mul .ci (.var 1)) (.var 2)))
    (e2 := .mul (.mul .ci (.add (.var 1) (.var 0))) (.var 2)) (fun v => by pwcer) (fun v => by pwcer)

theorem pu_arg' (l b : Q) (z : Cx) : Eqv (-spFr l * z + spFr b * z) (spFr (b + -l) * z) := by
  refine eqv_trans ?_ (mul_respects (mul_respects (eqv_refl cI) (eqv_symm (pwl_sq b l))) (eqv_refl z))
  exact CE.eqv [ofR (R.ofQ l), ofR (R.ofQ b), z] (e1 := .add (.mul (.neg (.mul .ci (.var 0))) (.var 2)) (.mul (.mul .ci (.var 1)) (.var 2)))
    (e2 := .mul (.mul .ci (.add (.var 1) (.neg (.var 0)))) (.var 2)) (fun v => by pwcer) (fun v => by pwcer)

/-- **One frequency pair times `e^{ibz}`**: `‖c(e^{iλz} + e^{−iλz})e^{ibz}‖ ≤ 4|c|` for `|λ| ≤ b`, `Im z ≥ 0`. -/
theorem pu_X_bd {l c b : Q} (h1 : Q.Le 0 (b + l)) (h2 : Q.Le 0 (b + -l)) {z : Cx} (hy : R.Le (R.ofQ 0) z.im) :
    R.Le (norm (spX l c z * exp (spFr b * z))) (R.ofQ (mq (c.num.natAbs * (2 + 2)))) := by
  have e : Eqv (spX l c z * exp (spFr b * z))
      (ofR (R.ofQ c) * (exp (spFr l * z + spFr b * z) + exp (-spFr l * z + spFr b * z))) := by
    refine eqv_trans ?_ (mul_respects (eqv_refl _) (add_respects (eqv_symm (exp_add _ _)) (eqv_symm (exp_add _ _))))
    exact CE.eqv [ofR (R.ofQ c), exp (spFr l * z), exp (-spFr l * z), exp (spFr b * z)]
      (e1 := .mul (.mul (.var 0) (.add (.var 1) (.var 2))) (.var 3))
      (e2 := .mul (.var 0) (.add (.mul (.var 1) (.var 3)) (.mul (.var 2) (.var 3)))) (fun v => by pwcer) (fun v => by pwcer)
  refine R.le_of_eqv_of_le (norm_respects e) (bd_mul (spq_bd c) (bd_add ?_ ?_))
  · exact R.le_of_eqv_of_le (norm_respects (exp_respects (pu_arg l b z))) (pu_exp_le h1 hy)
  · exact R.le_of_eqv_of_le (norm_respects (exp_respects (pu_arg' l b z))) (pu_exp_le h2 hy)

/-- The bound `Σ 4|c_j|`. -/
def puXB : List (Q × Q) → Nat
  | [] => 0
  | p :: L => p.2.num.natAbs * (2 + 2) + puXB L

theorem pu_lb {l b : Q} (h : Q.Le (Q.abs l) b) : Q.Le 0 (b + l) ∧ Q.Le 0 (b + -l) := by
  have a1 := Q.le_trans (Q.le_abs_self l) h
  have a2 := Q.le_trans (Q.le_trans (Q.le_abs_self (-l)) (Q.le_of_eqv (Q.abs_neg l))) h
  constructor
  · have := Q.add_le_add a2 (Q.le_refl l)
    exact Q.le_trans (Q.le_of_eqv (by unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
      show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring)) this
  · have := Q.add_le_add a1 (Q.le_refl (-l))
    exact Q.le_trans (Q.le_of_eqv (by unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
      show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring)) this

theorem pu_Xs_bd (b : Q) {z : Cx} (hy : R.Le (R.ofQ 0) z.im) : ∀ L : List (Q × Q), (∀ q, q ∈ L → Q.Le (Q.abs q.1) b) →
    R.Le (norm (spXs L z * exp (spFr b * z))) (R.ofQ (mq (puXB L)))
  | [], _ => R.le_of_eqv_of_le (norm_respects (CE.eqv [exp (spFr b * z)] (e1 := .mul (.const 0) (.var 0)) (e2 := .const 0)
      (fun v => by pwcer) (fun v => by pwcer))) norm_ofR0
  | p :: L, h => by
    have e : Eqv (spXs (p :: L) z * exp (spFr b * z)) (spX p.1 p.2 z * exp (spFr b * z) + spXs L z * exp (spFr b * z)) :=
      CE.eqv [spX p.1 p.2 z, spXs L z, exp (spFr b * z)] (e1 := .mul (.add (.var 0) (.var 1)) (.var 2))
        (e2 := .add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 2))) (fun v => by pwcer) (fun v => by pwcer)
    have hp := pu_lb (h p (List.Mem.head _))
    exact R.le_of_eqv_of_le (norm_respects e) (bd_add (pu_X_bd hp.1 hp.2 hy)
      (pu_Xs_bd b hy L fun q hq => h q (List.Mem.tail _ hq)))

/-- The bound of `z⁴ H(z) e^{ibz}` in the upper half-plane. -/
abbrev puK0 (L : List (Q × Q)) : Nat := puXB L + spMB L * 2 * 2

/-- **`‖z⁴ H(z) e^{ibz}‖ ≤ K₀`** for `Im z ≥ 0`. -/
theorem pu_z4 (S : Spec) {b : Q} (hb : Q.Le 0 b) (hfr : ∀ q, q ∈ S.L → Q.Le (Q.abs q.1) b) {z : Cx} (hy : R.Le (R.ofQ 0) z.im) :
    R.Le (norm (z * z * z * z * (spH S.L z * exp (spFr b * z)))) (R.ofQ (mq (puK0 S.L))) := by
  have e : Eqv (z * z * z * z * (spH S.L z * exp (spFr b * z)))
      (spXs S.L z * exp (spFr b * z) + S.c0 * exp (spFr b * z)) := by
    refine eqv_trans (CE.eqv [z, spH S.L z, exp (spFr b * z)]
      (e1 := .mul (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 0)) (.mul (.var 1) (.var 2)))
      (e2 := .mul (.mul (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 0)) (.var 1)) (.var 2))
      (fun v => by pwcer) (fun v => by pwcer)) (eqv_trans (mul_respects (spec_closed S z) (eqv_refl _)) ?_)
    exact CE.eqv [spXs S.L z, S.c0, exp (spFr b * z)] (e1 := .mul (.add (.var 0) (.var 1)) (.var 2))
      (e2 := .add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 2))) (fun v => by pwcer) (fun v => by pwcer)
  refine R.le_of_eqv_of_le (norm_respects e) (bd_add (pu_Xs_bd b hy S.L hfr) ?_)
  exact bd_mul (bd_neg (bd_mul (spM0_bd S.L) spq2)) (pu_exp_le hb hy)

/-! ## `G = H e^{ibz}` as an entire function, and its bounds -/

/-- `G(z) = H(z) e^{ibz}`. -/
abbrev puG (S : Spec) (b : Q) (z : Cx) : Cx := spH S.L z * paE (spFr b) z

/-- `G` is entire. -/
def puGEnt (S : Spec) (b : Q) := (spHEnt S.L).mul (paEEnt (spFr b) (spFr_bd b))

theorem puG_exp (S : Spec) (b : Q) (z : Cx) : Eqv (puG S b z) (spH S.L z * exp (spFr b * z)) :=
  mul_respects (eqv_refl _) (eqv_symm (paE_eqv _ _))

theorem puG_resp (S : Spec) (b : Q) {z w : Cx} (h : Eqv z w) : Eqv (puG S b z) (puG S b w) := (puGEnt S b).eF h

theorem pu_k4_alg (z K W : Cx) (h : Eqv (z * K) (ofR (R.ofQ 1))) :
    Eqv W ((z * z * z * z * W) * (K * K * K * K)) := by
  refine eqv_symm (eqv_trans (CE.eqv [z, K, W]
    (e1 := .mul (.mul (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 0)) (.var 2))
      (.mul (.mul (.mul (.var 1) (.var 1)) (.var 1)) (.var 1)))
    (e2 := .mul (.mul (.mul (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))) (.mul (.var 0) (.var 1)))
      (.mul (.var 0) (.var 1))) (.var 2)) (fun v => by pwcer) (fun v => by pwcer)) ?_)
  refine eqv_trans (mul_respects (mul_respects (mul_respects (mul_respects h h) h) h) (eqv_refl W)) ?_
  exact CE.eqv [W] (e1 := .mul (.mul (.mul (.mul (.const 1) (.const 1)) (.const 1)) (.const 1)) (.var 0)) (e2 := .var 0)
    (fun v => by pwcer) (fun v => by pwcer)

/-- **The far bound**: `‖G(z)‖ ≤ K₀ ‖K‖⁴` where `zK = 1`, `Im z ≥ 0`. -/
theorem pu_far_mix (S : Spec) {b : Q} (hb : Q.Le 0 b) (hfr : ∀ q, q ∈ S.L → Q.Le (Q.abs q.1) b) {z K : Cx}
    (hy : R.Le (R.ofQ 0) z.im) (hzK : Eqv (z * K) (ofR (R.ofQ 1))) {α β : Q} (hα : Q.Le 0 α) (hβ : Q.Le 0 β)
    (ha : R.Le (norm K) (R.ofQ α)) (hbK : R.Le (norm K) (R.ofQ β)) :
    R.Le (norm (puG S b z)) (R.ofQ (mq (puK0 S.L) * (α * α * β * β))) := by
  have e := eqv_trans (puG_exp S b z) (pu_k4_alg z K _ hzK)
  exact R.le_of_eqv_of_le (norm_respects e) (qbd_mul (ofInt_nonneg _) (pu_z4 S hb hfr hy) (k4mix_le hα hβ ha hbK))

/-- **`‖H(x)‖ ≤ C_H/(n+1)²`** on the real line for `|x| ≥ n`. -/
theorem pu_H0_bd (S : Spec) {u : R} {n : Nat} (hn : R.Le (R.ofQ (mq n)) (R.abs u)) :
    R.Le (norm (spH S.L ⟨u, R.ofQ 0⟩)) (R.ofQ (mq S.CH * (invSucc n * invSucc n))) := by
  have hd := spec_decay S ⟨u, R.ofQ 0⟩ (R.le_trans (R.le_of_eqv (R.abs_ofQ_eqv 0)) (R.ofQ_le (by decide)))
  have hx2 : R.Le (R.ofQ (mq n * mq n)) (u * u) := sq_ge (ofInt_nonneg _) hn
  have hq : Q.Le (mq (n + 1)) (1 + mq n * mq n) :=
    Q.le_trans (mq_le_of (Nat.add_le_add_right (Nat.le_mul_self n) 1)) (Q.le_of_eqv (by
      unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; push_cast; iring))
  have h1 : R.Le (R.ofQ (mq (n + 1))) (R.ofQ 1 + u * u) :=
    R.le_trans (R.le_trans (R.ofQ_le hq) (R.le_of_eqv (R.eqv_symm R.ofQ_add))) (R.add_le_add (R.le_refl _) hx2)
  have hP0 : R.Le (R.ofQ 0) (R.ofQ (mq (n + 1))) := R.ofQ_le (ofInt_nonneg _)
  have hP : R.Le (R.ofQ (mq (n + 1)) * R.ofQ (mq (n + 1))) ((R.ofQ 1 + u * u) * (R.ofQ 1 + u * u)) :=
    rmul_le2 h1 h1 (R.le_trans hP0 h1) hP0
  have hN := norm_nonneg (spH S.L ⟨u, R.ofQ 0⟩)
  have h2 : R.Le (norm (spH S.L ⟨u, R.ofQ 0⟩) * (R.ofQ (mq (n + 1)) * R.ofQ (mq (n + 1)))) (R.ofQ (mq S.CH)) :=
    R.le_trans (R.mul_le_mul_left' hN hP) hd
  generalize norm (spH S.L ⟨u, R.ofQ 0⟩) = X at h2 hN ⊢
  generalize S.CH = CH at h2 ⊢
  have e : R.Eqv X (X * (R.ofQ (mq (n + 1)) * R.ofQ (mq (n + 1))) * R.ofQ (invSucc n * invSucc n)) :=
    RE.eqv [X] (e1 := .var 0) (e2 := .mul (.mul (.var 0) (.mul (.const (mq (n + 1))) (.const (mq (n + 1)))))
      (.const (invSucc n * invSucc n))) fun v => by qrc
  refine R.le_trans (R.le_of_eqv e) (R.le_trans (R.mul_le_mul_nonneg h2 (R.ofQ_le (Q.mul_nonneg (invSucc_nonneg _)
    (invSucc_nonneg _)))) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .mul (.const (mq CH)) (.const (invSucc n * invSucc n))) (e2 := .const (mq CH * (invSucc n * invSucc n)))
    fun v => by qrc

theorem pu_paE_le {b : Q} (hb : Q.Le 0 b) {z : Cx} (hy : R.Le (R.ofQ 0) z.im) : R.Le (norm (paE (spFr b) z)) (R.ofQ (mq 2)) :=
  R.le_of_eqv_of_le (norm_respects (eqv_symm (paE_eqv (spFr b) z))) (pu_exp_le hb hy)

theorem pu_kern_bd {px py : Q} {E : Nat} {z : Cx} (h : Far px py E z) :
    R.Le (norm (kern px py (E + 1) z)) (R.ofQ (mq (2 * (E + 1)))) :=
  R.le_of_eqv_of_le (norm_respects (kern_eq_inv (far_dsq (Nat.le_refl E) h) ⟨E, far_norm h⟩))
    (inv_bdK ⟨E, far_norm h⟩ rfl)

/-! ## The line functions -/

/-- The integrand `G(z)/(z − ζ)`. -/
abbrev puF (S : Spec) (b px py : Q) (E : Nat) (z : Cx) : Cx := puG S b z * kern px py (E + 1) z

theorem puF_resp (S : Spec) (b px py : Q) (E : Nat) {z w : Cx} (h : Eqv z w) : Eqv (puF S b px py E z) (puF S b px py E w) :=
  mul_respects (puG_resp S b h) (kern_respects _ _ _ h)

/-- `G` along a horizontal line is locally uniformly continuous. -/
theorem pu_locG (S : Spec) (b y0 : Q) {Yb : Nat} (hy : R.Le (R.abs (R.ofQ y0)) (R.ofQ (mq Yb))) :
    LocUC (fun u => puG S b ⟨u, R.ofQ y0⟩) (fun A k => (puGEnt S b).ωu (A + Yb) k) := by
  intro A k x y hx hy' hxy
  have bx : Ball (A + Yb) ⟨x, R.ofQ y0⟩ := R.le_trans (R.add_le_add hx hy) (R.le_of_eqv (R.eqv_trans R.ofQ_add
    (R.ofQ_eqv (by unfold Q.Eqv mq ofInt; simp only [add_num, add_den]; push_cast; iring))))
  have byy : Ball (A + Yb) ⟨y, R.ofQ y0⟩ := R.le_trans (R.add_le_add hy' hy) (R.le_of_eqv (R.eqv_trans R.ofQ_add
    (R.ofQ_eqv (by unfold Q.Eqv mq ofInt; simp only [add_num, add_den]; push_cast; iring))))
  refine (puGEnt S b).uc (A + Yb) k _ _ bx byy (R.le_trans ?_ hxy)
  show R.Le (R.abs (x + -y) + R.abs (R.ofQ y0 + -R.ofQ y0)) _
  refine R.le_of_eqv (R.eqv_trans (R.add_respects (R.eqv_refl _) (R.eqv_trans (R.abs_respects (RE.eqv []
    (e1 := .add (.const y0) (.neg (.const y0))) (e2 := .const 0) fun v => by qrc)) (R.abs_ofQ_eqv 0))) ?_)
  exact RE.eqv [R.abs (x + -y)] (e1 := .add (.var 0) (.const (Q.abs 0))) (e2 := .var 0) fun v => by
    simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, show (Q.abs 0).num = 0 from rfl,
      show (Q.abs 0).den = 1 from rfl]; push_cast; iring

/-- The kernel along a horizontal line is locally uniformly continuous. -/
theorem pu_lock (px py y0 : Q) (E : Nat) {C : Nat} (hC1 : Q.Le (Q.abs px) (mq C))
    (hC2 : R.Le (R.abs (R.ofQ y0 + -R.ofQ py)) (R.ofQ (mq C))) :
    LocUC (fun u => kern px py (E + 1) ⟨u, R.ofQ y0⟩) (fun A k => kL (E + 1) (A + C) * (k + 1)) := by
  intro A k x y hx hy hxy
  have pb : ∀ u : R, R.Le (R.abs u) (R.ofQ (mq A)) → PBox px py (A + C) ⟨u, R.ofQ y0⟩ := fun u hu =>
    ⟨R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add hu (R.le_trans (R.le_of_eqv (R.abs_neg_eqv _))
      (R.le_trans (R.le_of_eqv (R.abs_ofQ_eqv px)) (R.ofQ_le hC1)))) (R.le_of_eqv (R.eqv_trans R.ofQ_add
      (R.ofQ_eqv (by unfold Q.Eqv mq ofInt; simp only [add_num, add_den]; push_cast; iring))))),
     R.le_trans hC2 (R.ofQ_le (mq_le_of (Nat.le_add_left _ _)))⟩
  refine kern_ucs px py (E + 1) (A + C) k _ _ (pb x hx) (pb y hy) (R.le_trans ?_ hxy)
  show R.Le (R.abs (x + -y) + R.abs (R.ofQ y0 + -R.ofQ y0)) _
  refine R.le_of_eqv (R.eqv_trans (R.add_respects (R.eqv_refl _) (R.eqv_trans (R.abs_respects (RE.eqv []
    (e1 := .add (.const y0) (.neg (.const y0))) (e2 := .const 0) fun v => by qrc)) (R.abs_ofQ_eqv 0))) ?_)
  exact RE.eqv [R.abs (x + -y)] (e1 := .add (.var 0) (.const (Q.abs 0))) (e2 := .var 0) fun v => by
    simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, show (Q.abs 0).num = 0 from rfl,
      show (Q.abs 0).den = 1 from rfl]; push_cast; iring


/-- Where the kernel is bounded: the closed upper half-plane points with `|Re z| ≥ 1`, `Im z ≥ 1` or `Im z ≤ 0`. -/
def PuFar (px py : Q) (E : Nat) : Prop :=
  ∀ z : Cx, R.Le (R.ofQ 0) z.im →
    (R.Le (R.ofQ (mq 1)) (R.abs z.re) ∨ R.Le (R.ofQ (mq 1)) z.im ∨ R.Le z.im (R.ofQ 0)) → Far px py E z

theorem pu_tdec {f : R → Cx} {K : Nat}
    (h : ∀ n u, R.Le (R.ofQ (mq n)) (R.abs u) → R.Le (norm (f u)) (R.ofQ (mq K * (invSucc n * invSucc n)))) :
    TDecay f K := fun n u hu =>
  R.le_trans (h n u hu) (R.le_of_eqv (R.eqv_trans
    (RE.eqv [] (e1 := .const (mq K * (invSucc n * invSucc n))) (e2 := .mul (.const (mq K)) (.const (invSucc n * invSucc n)))
      fun v => by simp only [RE.ev]; exact Q.eqv_refl _)
    (R.mul_respects (R.eqv_refl _) (R.eqv_symm (r2_eqv n)))))

section Lines
variable (S : Spec) {b : Q} (hb : Q.Le 0 b) (hfr : ∀ q, q ∈ S.L → Q.Le (Q.abs q.1) b) {px py : Q} {E : Nat}
  (hPF : PuFar px py E)

include hb hPF in
/-- The integrand on the real line: `‖G(x)/(x − ζ)‖ ≤ C/(n+1)²`. -/
theorem pu_L0_pt (n : Nat) (u : R) (hu : R.Le (R.ofQ (mq n)) (R.abs u)) :
    R.Le (norm (puF S b px py E ⟨u, R.ofQ 0⟩)) (R.ofQ (mq (S.CH * 2 * (2 * (E + 1))) * (invSucc n * invSucc n))) := by
  have h0 : R.Le (R.ofQ 0) (⟨u, R.ofQ 0⟩ : Cx).im := R.le_refl _
  have hG := qbd_mul (Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg (invSucc_nonneg n) (invSucc_nonneg n)))
    (pu_H0_bd S hu) (pu_paE_le hb h0)
  have hK := pu_kern_bd (hPF _ h0 (Or.inr (Or.inr (R.le_refl _))))
  refine R.le_trans (qbd_mul (Q.mul_nonneg (Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg (invSucc_nonneg n)
    (invSucc_nonneg n))) (ofInt_nonneg _)) hG hK) (R.le_of_eqv (R.ofQ_eqv ?_))
  generalize invSucc n = i; generalize S.CH = c
  unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring

include hb hPF in
theorem pu_L0_dec : TDecay (fun u => puF S b px py E ⟨u, R.ofQ 0⟩) (S.CH * 2 * (2 * (E + 1))) :=
  pu_tdec (pu_L0_pt S hb hPF)

include hb in
theorem pu_G0_bd (u : R) : R.Le (norm (puG S b ⟨u, R.ofQ 0⟩)) (R.ofQ (mq (S.CH * 2))) := by
  have hG := qbd_mul (Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg (invSucc_nonneg 0) (invSucc_nonneg 0)))
    (pu_H0_bd S (n := 0) (R.le_trans (R.ofQ_le (ofInt_nonneg 0)) (R.abs_nonneg u))) (pu_paE_le hb (z := ⟨u, R.ofQ 0⟩) (R.le_refl _))
  refine R.le_trans hG (R.le_of_eqv (R.ofQ_eqv ?_))
  generalize S.CH = c
  unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring

include hb hPF in
/-- Line data on the real line. -/
def pu_L0_loc {C : Nat} (hC1 : Q.Le (Q.abs px) (mq C)) (hC2 : R.Le (R.abs (R.ofQ 0 + -R.ofQ py)) (R.ofQ (mq C))) :
    (ω : Nat → Nat → Nat) ×' LocUC (fun u => puF S b px py E ⟨u, R.ofQ 0⟩) ω :=
  ⟨_, locuc_mul (pu_locG S b 0 (Yb := 0) (R.le_trans (R.le_of_eqv (R.abs_ofQ_eqv 0)) (R.ofQ_le (by decide))))
    (pu_lock px py 0 E hC1 hC2) (pu_G0_bd S hb)
    (fun u => pu_kern_bd (hPF _ (R.le_refl _) (Or.inr (Or.inr (R.le_refl _)))))⟩

/-! ### The top line `Im z = Y' + 1` -/

theorem pu_Y_far (Y' : Nat) (u : R) : Far 0 0 1 ⟨u, R.ofQ (mq (Y' + 1))⟩ :=
  line_far (far_of_ge (absQ_ge_pos (Y' + 1))) u

theorem pu_Y_im (Y' : Nat) (u : R) : R.Le (R.ofQ 0) (⟨u, R.ofQ (mq (Y' + 1))⟩ : Cx).im := R.ofQ_le (ofInt_nonneg _)

theorem pu_Y_im1 (Y' : Nat) (u : R) : R.Le (R.ofQ (mq 1)) (⟨u, R.ofQ (mq (Y' + 1))⟩ : Cx).im :=
  R.ofQ_le (mq_le_of (Nat.le_add_left 1 Y'))

theorem pu_Y_norm (Y' : Nat) (u : R) {a : Nat} (hu : R.Le (R.ofQ (mq a)) (R.abs u)) :
    R.Le (R.ofQ (mq (a + 1) * invSucc 1)) (norm (⟨u, R.ofQ (mq (Y' + 1))⟩ : Cx)) := by
  refine R.le_trans (R.ofQ_le (q_far_n a 1)) (R.le_trans (R.le_of_eqv (R.eqv_symm R.ofQ_add)) (R.add_le_add hu ?_))
  exact far_of_ge (absQ_ge_pos (Y' + 1))

theorem pu_Y_normY (Y' : Nat) (u : R) :
    R.Le (R.ofQ (mq (Y' + 1) * invSucc 1)) (norm (⟨u, R.ofQ (mq (Y' + 1))⟩ : Cx)) := by
  refine R.le_trans (R.ofQ_le (Q.le_trans (Q.mul_le_mul_left' (ofInt_nonneg _) (invSucc_le_one 1)) (Q.le_of_eqv (qmul1 _))))
    (R.le_trans (absQ_ge_pos (Y' + 1)) ?_)
  exact R.le_trans (R.le_of_eqv (RE.eqv [R.abs (R.ofQ (mq (Y' + 1)))] (e1 := .var 0) (e2 := .add (.const 0) (.var 0))
    fun v => by qrc)) (R.add_le_add (R.abs_nonneg u) (R.le_refl _))

include hb hfr hPF in
/-- The top-line integrand with two kernel bounds. -/
theorem pu_Y_mix (Y' : Nat) (u : R) {α β : Q} (hα : Q.Le 0 α) (hβ : Q.Le 0 β)
    (ha : R.Le (norm (rxKK 1 ⟨u, R.ofQ (mq (Y' + 1))⟩)) (R.ofQ α))
    (hbK : R.Le (norm (rxKK 1 ⟨u, R.ofQ (mq (Y' + 1))⟩)) (R.ofQ β)) :
    R.Le (norm (puF S b px py E ⟨u, R.ofQ (mq (Y' + 1))⟩)) (R.ofQ (mq (puK0 S.L) * (α * α * β * β) * mq (2 * (E + 1)))) :=
  qbd_mul (Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg (Q.mul_nonneg (Q.mul_nonneg hα hα) hβ) hβ))
    (pu_far_mix S hb hfr (pu_Y_im Y' u) (kmul_far (pu_Y_far Y' u)) hα hβ ha hbK)
    (pu_kern_bd (hPF _ (pu_Y_im Y' u) (Or.inr (Or.inl (pu_Y_im1 Y' u)))))

theorem pu_q4 (i : Q) (h0 : Q.Le 0 i) (h1 : Q.Le i 1) (c : Q) (hc : Q.Le 0 c) :
    Q.Le (c * (mq 4 * i * (mq 4 * i) * (mq 4 * i) * (mq 4 * i))) (c * mq 256 * (i * i)) := by
  have hii : Q.Le (i * i) 1 := Q.le_trans (Q.mul_le_mul_left' h0 h1) (Q.le_trans (Q.le_of_eqv (qmul1 i)) h1)
  have e : Q.Eqv (c * (mq 4 * i * (mq 4 * i) * (mq 4 * i) * (mq 4 * i))) (c * mq 256 * (i * i) * (i * i)) := by
    unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring
  refine Q.le_trans (Q.le_of_eqv e) (Q.le_trans (Q.mul_le_mul_left' (Q.mul_nonneg (Q.mul_nonneg hc (ofInt_nonneg _))
    (Q.mul_nonneg h0 h0)) hii) (Q.le_of_eqv (qmul1 _)))

include hb hfr hPF in
theorem pu_Y_pt (Y' : Nat) (n : Nat) (u : R) (hu : R.Le (R.ofQ (mq n)) (R.abs u)) :
    R.Le (norm (puF S b px py E ⟨u, R.ofQ (mq (Y' + 1))⟩))
      (R.ofQ (mq (puK0 S.L * 256 * (2 * (E + 1))) * (invSucc n * invSucc n))) := by
  have hK := kern_inv_bd (kmul_far (pu_Y_far Y' u)) (pu_Y_norm Y' u hu)
  have h0 : Q.Le 0 (mq (2 * (1 + 1)) * invSucc n) := Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)
  refine R.le_trans (pu_Y_mix S hb hfr hPF Y' u h0 h0 hK hK) (R.ofQ_le ?_)
  have h0' : Q.Le 0 (mq 4 * invSucc n) := Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)
  have q := pu_q4 (invSucc n) (invSucc_nonneg n) (invSucc_le_one n) (mq (puK0 S.L)) (ofInt_nonneg _)
  have e1 : Q.Eqv (mq (puK0 S.L) * (mq (2 * (1 + 1)) * invSucc n * (mq (2 * (1 + 1)) * invSucc n) *
      (mq (2 * (1 + 1)) * invSucc n) * (mq (2 * (1 + 1)) * invSucc n)) * mq (2 * (E + 1)))
      ((mq (puK0 S.L) * (mq 4 * invSucc n * (mq 4 * invSucc n) * (mq 4 * invSucc n) * (mq 4 * invSucc n))) * mq (2 * (E + 1))) :=
    Q.eqv_refl _
  have e2 : Q.Eqv ((mq (puK0 S.L) * mq 256 * (invSucc n * invSucc n)) * mq (2 * (E + 1)))
      (mq (puK0 S.L * 256 * (2 * (E + 1))) * (invSucc n * invSucc n)) := by
    generalize invSucc n = i; generalize puK0 S.L = c
    unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring
  exact Q.le_trans (Q.le_of_eqv e1) (Q.le_trans (Q.mul_le_mul (Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg (Q.mul_nonneg (Q.mul_nonneg h0' h0') h0') h0')) q (ofInt_nonneg _) (Q.le_refl _)) (Q.le_of_eqv e2))

include hb hfr hPF in
theorem pu_Y_dec (Y' : Nat) : TDecay (fun u => puF S b px py E ⟨u, R.ofQ (mq (Y' + 1))⟩) (puK0 S.L * 256 * (2 * (E + 1))) :=
  pu_tdec (pu_Y_pt S hb hfr hPF Y')

end Lines


section Shift
variable (S : Spec) {b : Q} (hb : Q.Le 0 b) (hfr : ∀ q, q ∈ S.L → Q.Le (Q.abs q.1) b) {px py : Q} {E : Nat}
  (hPF : PuFar px py E) {C : Nat} (hC1 : Q.Le (Q.abs px) (mq C)) (hC2 : Q.Le (Q.abs py) (mq C))

include hb hfr in
theorem pu_GY_bd (Y' : Nat) (u : R) : R.Le (norm (puG S b ⟨u, R.ofQ (mq (Y' + 1))⟩)) (R.ofQ (mq (puK0 S.L * 256))) := by
  have hK := kern_inv_bd (kmul_far (pu_Y_far Y' u)) (pu_Y_norm Y' u (a := 0) (R.le_trans (R.ofQ_le (ofInt_nonneg 0)) (R.abs_nonneg u)))
  have h0 : Q.Le 0 (mq (2 * (1 + 1)) * invSucc 0) := Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)
  refine R.le_trans (pu_far_mix S hb hfr (pu_Y_im Y' u) (kmul_far (pu_Y_far Y' u)) h0 h0 hK hK) (R.le_of_eqv (R.ofQ_eqv ?_))
  generalize puK0 S.L = c
  unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring

theorem pu_absY (Y' : Nat) : R.Le (R.abs (R.ofQ (mq (Y' + 1)))) (R.ofQ (mq (Y' + 1))) := R.abs_ofQ_le (mq_abs_le _)

theorem pu_absYp (Y' : Nat) {py : Q} {C : Nat} (hC2 : Q.Le (Q.abs py) (mq C)) :
    R.Le (R.abs (R.ofQ (mq (Y' + 1)) + -R.ofQ py)) (R.ofQ (mq (Y' + 1 + C))) := by
  refine R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add (pu_absY Y') (R.le_trans (R.le_of_eqv (R.abs_neg_eqv _))
    (R.le_trans (R.le_of_eqv (R.abs_ofQ_eqv py)) (R.ofQ_le hC2)))) (R.le_of_eqv (mq_add _ _)))

include hb hfr hPF hC1 hC2 in
/-- Line data on the top line. -/
def pu_Y_loc (Y' : Nat) : (ω : Nat → Nat → Nat) ×' LocUC (fun u => puF S b px py E ⟨u, R.ofQ (mq (Y' + 1))⟩) ω :=
  ⟨_, locuc_mul (pu_locG S b (mq (Y' + 1)) (pu_absY Y')) (pu_lock px py (mq (Y' + 1)) E (C := Y' + 1 + C)
      (Q.le_trans hC1 (mq_le_of (Nat.le_add_left _ _))) (pu_absYp Y' hC2))
    (pu_GY_bd S hb hfr Y') (fun u => pu_kern_bd (hPF _ (pu_Y_im Y' u) (Or.inr (Or.inl (pu_Y_im1 Y' u)))))⟩

theorem pu_q_mix (i y : Q) (hi0 : Q.Le 0 i) (hy0 : Q.Le 0 y) (hy1 : Q.Le y 1) (c e : Q) (hc : Q.Le 0 c) (he : Q.Le 0 e) :
    Q.Le (c * (mq 4 * i * (mq 4 * i) * (mq 4 * y) * (mq 4 * y)) * e) (c * mq 256 * e * y * (i * i)) := by
  have e1 : Q.Eqv (c * (mq 4 * i * (mq 4 * i) * (mq 4 * y) * (mq 4 * y)) * e) (c * mq 256 * e * (i * i) * y * y) := by
    unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring
  have e2 : Q.Eqv (c * mq 256 * e * (i * i) * y * 1) (c * mq 256 * e * y * (i * i)) := by
    unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; push_cast; iring
  exact Q.le_trans (Q.le_of_eqv e1) (Q.le_trans (Q.mul_le_mul_left' (Q.mul_nonneg (Q.mul_nonneg (Q.mul_nonneg
    (Q.mul_nonneg hc (ofInt_nonneg _)) he) (Q.mul_nonneg hi0 hi0)) hy0) hy1) (Q.le_of_eqv e2))

/-- The constant of the top line. -/
abbrev puCY (S : Spec) (E : Nat) : Nat := puK0 S.L * 256 * (2 * (E + 1))

include hb hfr hPF in
theorem pu_Y_tail (Y' : Nat) (i : Nat) (u : R) (hu : R.Le (R.ofQ (mq (0 + 1 + i))) (R.abs u)) :
    R.Le (norm (puF S b px py E ⟨u, R.ofQ (mq (Y' + 1))⟩)) (R.ofQ (mq (puCY S E) * invSucc Y') * r2 i) := by
  have hu' : R.Le (R.ofQ (mq i)) (R.abs u) := R.le_trans (R.ofQ_le (mq_le_of (Nat.le_add_left i (0 + 1)))) hu
  have hKa := kern_inv_bd (kmul_far (pu_Y_far Y' u)) (pu_Y_norm Y' u hu')
  have hKb := kern_inv_bd (kmul_far (pu_Y_far Y' u)) (pu_Y_normY Y' u)
  have ha0 : Q.Le 0 (mq (2 * (1 + 1)) * invSucc i) := Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)
  have hb0 : Q.Le 0 (mq (2 * (1 + 1)) * invSucc Y') := Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)
  refine R.le_trans (pu_Y_mix S hb hfr hPF Y' u ha0 hb0 hKa hKb) (R.le_trans (R.ofQ_le (pu_q_mix (invSucc i) (invSucc Y')
    (invSucc_nonneg i) (invSucc_nonneg Y') (invSucc_le_one Y') (mq (puK0 S.L)) (mq (2 * (E + 1))) (ofInt_nonneg _) (ofInt_nonneg _)))
    (R.le_of_eqv ?_))
  refine R.eqv_trans ?_ (R.mul_respects (R.eqv_refl _) (R.eqv_symm (r2_eqv i)))
  refine R.eqv_trans (R.ofQ_eqv ?_) (ofQ_mul2 _ _)
  generalize invSucc i = a; generalize invSucc Y' = y; unfold puCY; generalize puK0 S.L = c
  unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring

include hb hfr hPF in
theorem pu_Y_mid (Y' : Nat) (u : R) :
    R.Le (norm (puF S b px py E ⟨u, R.ofQ (mq (Y' + 1))⟩)) (R.ofQ (mq (puCY S E) * invSucc Y')) := by
  have hKb := kern_inv_bd (kmul_far (pu_Y_far Y' u)) (pu_Y_normY Y' u)
  have hb0 : Q.Le 0 (mq (2 * (1 + 1)) * invSucc Y') := Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)
  refine R.le_trans (pu_Y_mix S hb hfr hPF Y' u hb0 hb0 hKb hKb) (R.le_trans (R.ofQ_le (pu_q_mix (invSucc Y') (invSucc Y')
    (invSucc_nonneg Y') (invSucc_nonneg Y') (invSucc_le_one Y') (mq (puK0 S.L)) (mq (2 * (E + 1))) (ofInt_nonneg _) (ofInt_nonneg _)))
    (R.ofQ_le ?_))
  have hy := invSucc_nonneg Y'
  have hy1 := invSucc_le_one Y'
  have hyy : Q.Le (invSucc Y' * invSucc Y') 1 := Q.le_trans (Q.mul_le_mul_left' hy hy1) (Q.le_trans (Q.le_of_eqv (qmul1 _)) hy1)
  have e : Q.Eqv (mq (puK0 S.L) * mq 256 * mq (2 * (E + 1)) * invSucc Y' * 1) (mq (puCY S E) * invSucc Y') := by
    unfold puCY; generalize invSucc Y' = y; generalize puK0 S.L = c
    unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; push_cast; iring
  exact Q.le_trans (Q.mul_le_mul_left' (Q.mul_nonneg (Q.mul_nonneg (Q.mul_nonneg (ofInt_nonneg _) (ofInt_nonneg _))
    (ofInt_nonneg _)) hy) hyy) (Q.le_of_eqv e)

theorem pu_sum_eqv (c : Q) : R.Eqv ((R.ofQ (mq 2) * R.ofQ c) * R.ofQ (mq (0 + 2)) +
    (R.ofQ (mq 2) * R.ofQ c) * R.ofQ (mq (0 + 2)) +
    (R.ofQ c * R.ofQ (mq (1 + 1)) + R.ofQ c * R.ofQ (mq (1 + 1)))) (R.ofQ (mq 12 * c)) :=
  RE.eqv [] (e1 := .add (.add (.mul (.mul (.const (mq 2)) (.const c)) (.const (mq (0 + 2))))
      (.mul (.mul (.const (mq 2)) (.const c)) (.const (mq (0 + 2)))))
      (.add (.mul (.const c) (.const (mq (1 + 1)))) (.mul (.const c) (.const (mq (1 + 1))))))
    (e2 := .const (mq 12 * c)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt
      simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul]; push_cast; iring

include hb hfr hPF in
/-- **The top line is small**: `‖∫ G(x + iY)/(x + iY − ζ) dx‖ ≤ 12C/(Y'+1)`. -/
theorem pu_Y_int (Y' : Nat) {ω : Nat → Nat → Nat} {K : Nat}
    (hU : LocUC (fun u => puF S b px py E ⟨u, R.ofQ (mq (Y' + 1))⟩) ω)
    (hD : TDecay (fun u => puF S b px py E ⟨u, R.ofQ (mq (Y' + 1))⟩) K) :
    R.Le (norm (LInt _ hU hD)) (R.ofQ (mq 12 * (mq (puCY S E) * invSucc Y'))) := by
  have hc : R.Le (R.ofQ 0) (R.ofQ (mq (puCY S E) * invSucc Y')) := R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _))
  have tail := LInt_tail hU hD 0 hc fun i u hu => pu_Y_tail S hb hfr hPF Y' i u hu
  have mid := intI_bound_R (hU (0 + 1)) (negmq_abs_le (0 + 1)) (mq_abs_le (0 + 1)) hc fun u _ => pu_Y_mid S hb hfr hPF Y' u
  have hab : Q.Le (Q.abs (mq (0 + 1) - -mq (0 + 1))) (mq (1 + 1)) := qabs_sub_le (negmq_abs_le 1) (mq_abs_le 1)
  have mid2 := R.le_trans mid (R.add_le_add (R.mul_le_mul_left' hc (R.ofQ_le hab)) (R.mul_le_mul_left' hc (R.ofQ_le hab)))
  generalize LInt _ hU hD = L at tail ⊢
  generalize intI _ (hU (0 + 1)) (negmq_abs_le (0 + 1)) (mq_abs_le (0 + 1)) = I at tail mid2
  have e : Eqv L ((L + -I) + I) := CE.eqv [L, I] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1))
    (fun v => by cering) (fun v => by cering)
  exact R.le_trans (R.le_of_eqv (norm_respects e)) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add tail mid2)
    (R.le_of_eqv (pu_sum_eqv _))))

include hb hfr hPF in
/-- **A vertical side**: `‖G(z)/(z − ζ)‖ ≤ C/(N+1)` for `|Re z| ≥ N + 1`, `0 ≤ Im z ≤ Y`. -/
theorem pu_vside (Y : Q) (hY : Q.Le 0 Y) (N : Nat) {x : Q} (hx : Q.Le (mq (N + 1)) (Q.abs x)) (t : R) :
    R.Le (norm (puF S b px py E (vp x 0 Y t))) (R.ofQ (mq (puCY S E) * invSucc N)) := by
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
  have hG := pu_far_mix S hb hfr him (kmul_far hfar) h0 h0 hK hK
  have hk := pu_kern_bd (hPF _ him (Or.inl hre1))
  refine R.le_trans (qbd_mul (Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg (Q.mul_nonneg (Q.mul_nonneg h0 h0) h0) h0)) hG hk)
    (R.ofQ_le ?_)
  have h0' : Q.Le 0 (mq 4 * invSucc N) := Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)
  have q := pu_q4 (invSucc N) (invSucc_nonneg N) (invSucc_le_one N) (mq (puK0 S.L)) (ofInt_nonneg _)
  have hii : Q.Le (invSucc N * invSucc N) (invSucc N) :=
    Q.le_trans (Q.mul_le_mul_left' (invSucc_nonneg N) (invSucc_le_one N)) (Q.le_of_eqv (qmul1 _))
  refine Q.le_trans (Q.mul_le_mul (Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg (Q.mul_nonneg (Q.mul_nonneg h0' h0') h0') h0'))
    q (ofInt_nonneg _) (Q.le_refl _)) (Q.le_trans (Q.mul_le_mul (Q.mul_nonneg (Q.mul_nonneg (ofInt_nonneg _) (ofInt_nonneg _))
      (Q.mul_nonneg (invSucc_nonneg N) (invSucc_nonneg N))) (Q.mul_le_mul_left' (Q.mul_nonneg (ofInt_nonneg _) (ofInt_nonneg _)) hii)
      (ofInt_nonneg _) (Q.le_refl _)) (Q.le_of_eqv ?_))
  unfold puCY; generalize invSucc N = i; generalize puK0 S.L = c
  unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring

end Shift


/-! ## The rectangles and the shift to `Im z = +∞` -/

theorem pu_hy (Y' : Nat) : Q.Lt 0 (mq (Y' + 1)) :=
  Q.lt_of_lt_of_le (show Q.Lt 0 (mq 1) by unfold Q.Lt mq ofInt; decide) (mq_le_of (Nat.le_add_left 1 Y'))

theorem pu_hb1 (Y' : Nat) : Q.Le (Q.abs 0) (mq (Y' + 1)) := zero_abs_le _

theorem pu_hb2 (Y' : Nat) : Q.Le (Q.abs (mq (Y' + 1))) (mq (Y' + 1)) := mq_abs_le _

section Rect
variable (S : Spec) (b : Q) {px py : Q} {E : Nat} {C : Nat} (hC1 : Q.Le (Q.abs px) (mq C)) (hC2 : Q.Le (Q.abs py) (mq C))

include hC1 hC2 in
theorem pu_pbox {r : Rct} {M : Nat} (hM : r.Bd M) {z : Cx} (hz : r.In z) : PBox px py (M + C) z := by
  have h1 : R.Le (R.abs z.re) (R.ofQ (mq M)) := in_lkD.rxabs_bd hz.1.1 hz.1.2 hM.x1 hM.x2
  have h2 : R.Le (R.abs z.im) (R.ofQ (mq M)) := in_lkD.rxabs_bd hz.2.1 hz.2.2 hM.y1 hM.y2
  exact ⟨R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add h1 (R.le_trans (R.le_of_eqv (R.abs_neg_eqv _))
      (R.le_trans (R.le_of_eqv (R.abs_ofQ_eqv px)) (R.ofQ_le hC1)))) (R.le_of_eqv (mq_add _ _))),
    R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add h2 (R.le_trans (R.le_of_eqv (R.abs_neg_eqv _))
      (R.le_trans (R.le_of_eqv (R.abs_ofQ_eqv py)) (R.ofQ_le hC2)))) (R.le_of_eqv (mq_add _ _)))⟩

include hC1 hC2 in
/-- Uniform continuity of the integrand on the rectangles `[−(N+1), N+1] × [0, Y'+1]`. -/
def pu_ucsR (Y' N : Nat) : {ω : Nat → Nat // UCS (sgR N (pu_hy Y')).In (puF S b px py E) ω} :=
  ⟨_, ucs_mul ((puGEnt S b).holo (sgR_bd N (pu_hy Y') (pu_hb1 Y') (pu_hb2 Y'))).uF
    ((kern_ucs px py (E + 1) (N + 1 + (Y' + 1) + C)).mono fun z hz => pu_pbox hC1 hC2 (sgR_bd N (pu_hy Y') (pu_hb1 Y') (pu_hb2 Y')) hz)
    ((puGEnt S b).holo (sgR_bd N (pu_hy Y') (pu_hb1 Y') (pu_hb2 Y'))).bF
    (fun z hz => kern_bd_box (pu_pbox hC1 hC2 (sgR_bd N (pu_hy Y') (pu_hb1 Y') (pu_hb2 Y')) hz))⟩

include hC1 hC2 in
/-- **No pole in the rectangle**: `∮ G/(z − ζ) = 0` when every point of the upper half-plane is far from `ζ`. -/
theorem pu_rint_zero (hFU : ∀ z : Cx, R.Le (R.ofQ 0) z.im → Far px py E z) (Y' N : Nat) :
    Eqv (rint (puF S b px py E) (sgR N (pu_hy Y')) (pu_ucsR S b hC1 hC2 Y' N).2 (sgR_bd N (pu_hy Y') (pu_hb1 Y') (pu_hb2 Y')))
      (ofR (R.ofQ 0)) :=
  far_zero (F := puG S b) (fun e => (puGEnt S b).eF e) ((puGEnt S b).holo (sgR_bd N (pu_hy Y') (pu_hb1 Y') (pu_hb2 Y'))).der
    ((puGEnt S b).holo (sgR_bd N (pu_hy Y') (pu_hb1 Y') (pu_hb2 Y'))).bF
    (fun z hz => ((puGEnt S b).holo (sgR_bd N (pu_hy Y') (pu_hb1 Y') (pu_hb2 Y'))).bF' z hz)
    (show 1 ≤ N + 1 + (Y' + 1) by omega)
    (Nat.le_refl E) (sgR N (pu_hy Y')) (fun _ h => h) (fun z hz => hFU z hz.2.1) _ _

theorem pu_qx1 (N E : Nat) (hE : 1 ≤ E) : Q.Lt (-mq (N + 1)) (0 + -invSucc E) := by
  refine Q.lt_of_le_of_lt (Q.neg_le_neg' (mq_le_of (Nat.le_add_left 1 N))) ?_
  unfold Q.Lt mq ofInt invSucc; simp only [add_num, add_den, neg_num, neg_den, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl]; push_cast; omega

theorem pu_qx2 (N E : Nat) (hE : 1 ≤ E) : Q.Lt (0 + invSucc E) (mq (N + 1)) := by
  refine Q.lt_of_lt_of_le ?_ (mq_le_of (Nat.le_add_left 1 N))
  unfold Q.Lt mq ofInt invSucc; simp only [add_num, add_den, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl]; push_cast; omega

include hC2 in
/-- **The pole in the rectangle**: `∮ G/(z − ζ) = 2πi G(ζ)` for `ζ = i·py`, `1/(E+1) < py < 1 − 1/(E+1)`. -/
theorem pu_rint_res (hE : 1 ≤ E) (hy1 : Q.Lt 0 (py + -invSucc E)) (hy2 : Q.Lt (py + invSucc E) 1) (Y' N : Nat) :
    Eqv (rint (puF S b 0 py E) (sgR N (pu_hy Y')) (pu_ucsR S b (zero_abs_le C) hC2 Y' N).2
        (sgR_bd N (pu_hy Y') (pu_hb1 Y') (pu_hb2 Y')))
      (c2pi * puG S b (ctr 0 py)) :=
  rect_cif (F := puG S b) (fun e => (puGEnt S b).eF e) ((puGEnt S b).holo (sgR_bd N (pu_hy Y') (pu_hb1 Y') (pu_hb2 Y'))).uF
    ((puGEnt S b).holo (sgR_bd N (pu_hy Y') (pu_hb1 Y') (pu_hb2 Y'))).der
    ((puGEnt S b).holo (sgR_bd N (pu_hy Y') (pu_hb1 Y') (pu_hb2 Y'))).bF
    (fun z hz => ((puGEnt S b).holo (sgR_bd N (pu_hy Y') (pu_hb1 Y') (pu_hb2 Y'))).bF' z hz)
    (show 1 ≤ N + 1 + (Y' + 1) by omega)
    (zero_abs_le C) hC2 (sgR N (pu_hy Y')) (fun _ h => h) (sgR_bd N (pu_hy Y') (pu_hb1 Y') (pu_hb2 Y'))
    (fun z hz => pu_pbox (zero_abs_le C) hC2 (sgR_bd N (pu_hy Y') (pu_hb1 Y') (pu_hb2 Y')) hz)
    (pu_qx1 N E hE) (pu_qx2 N E hE) hy1 (Q.lt_of_lt_of_le hy2 (mq_le_of (Nat.le_add_left 1 Y'))) _

end Rect

theorem pu_lim_alg (T B V : Cx) (h : Eqv (T + -B) (-V)) : Eqv (B + -V) T :=
  eqv_trans (add_respects (eqv_refl B) (eqv_symm h)) (CE.eqv [T, B]
    (e1 := .add (.var 1) (.add (.var 0) (.neg (.var 1)))) (e2 := .var 0) (fun v => by cering) (fun v => by cering))

/-- **The limit `Y → ∞`**: if every rectangle integral is `V`, the real-line integral is `V`. -/
theorem pw_main (S : Spec) {b : Q} (hb : Q.Le 0 b) (hfr : ∀ q, q ∈ S.L → Q.Le (Q.abs q.1) b) {px py : Q} {E : Nat}
    (hPF : PuFar px py E) {C : Nat} (hC1 : Q.Le (Q.abs px) (mq C)) (hC2 : Q.Le (Q.abs py) (mq C)) {V : Cx}
    (hR : ∀ Y' N, Eqv (rint (puF S b px py E) (sgR N (pu_hy Y')) (pu_ucsR S b hC1 hC2 Y' N).2
      (sgR_bd N (pu_hy Y') (pu_hb1 Y') (pu_hb2 Y'))) V)
    {ω : Nat → Nat → Nat} {K : Nat} (hU : LocUC (fun u => puF S b px py E ⟨u, R.ofQ 0⟩) ω)
    (hD : TDecay (fun u => puF S b px py E ⟨u, R.ofQ 0⟩) K) :
    Eqv (LInt (fun u => puF S b px py E ⟨u, R.ofQ 0⟩) hU hD) V := by
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := 12 * puCY S E) fun k => ?_)
  have sA := shift_gen (F := puF S b px py E) (fun h => puF_resp S b px py E h) (pu_hy k) (pu_hb1 k) (pu_hb2 k)
    (fun N => (pu_ucsR S b hC1 hC2 k N).2) (hR k) (pu_Y_loc S hb hfr hPF hC1 hC2 k).2 (pu_Y_dec S hb hfr hPF k) hU hD
    (C := puCY S E) (fun N t => pu_vside S hb hfr hPF (mq (k + 1)) (ofInt_nonneg _) N (Q.le_abs_self _) t)
    (fun N t => pu_vside S hb hfr hPF (mq (k + 1)) (ofInt_nonneg _) N (Q.le_trans (Q.le_abs_self _)
      (Q.le_of_eqv (Q.eqv_symm (Q.abs_neg _)))) t)
  have far := pu_Y_int S hb hfr hPF k (pu_Y_loc S hb hfr hPF hC1 hC2 k).2 (pu_Y_dec S hb hfr hPF k)
  refine R.le_trans (R.le_of_eqv (norm_respects (pu_lim_alg _ _ _ sA))) (R.le_trans far (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .const (mq 12 * (mq (puCY S E) * invSucc k)))
    (e2 := .add (.const 0) (.const (ofInt ((12 * puCY S E : Nat) : Int) * invSucc k))) fun v => by
      simp only [RE.ev]; generalize puCY S E = c; unfold Q.Eqv mq ofInt
      simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; push_cast; iring


/-! ## The two cases -/

/-- `ζ` below the real line: every point of the closed upper half-plane is far from `ζ`. -/
theorem pu_farL {px py : Q} {E : Nat} (hpy : Q.Le (invSucc E) (-py)) (z : Cx) (him : R.Le (R.ofQ 0) z.im) : Far px py E z := by
  refine Or.inr (R.le_trans (R.ofQ_le hpy) (R.le_trans ?_ (R.le_abs_self' _)))
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-py)) (e2 := .add (.const 0) (.neg (.const py))) fun v => by qrc))
    (R.add_le_add him (R.le_refl _))

/-- `ζ = i·py` inside the strip `0 < Im < 1`: the kernel is bounded where `PuFar` asks. -/
theorem pu_farU {py : Q} {E : Nat} (hy1 : Q.Lt 0 (py + -invSucc E)) (hy2 : Q.Lt (py + invSucc E) 1) : PuFar 0 py E := by
  intro z him hcase
  rcases hcase with h | h | h
  · refine Or.inl (R.le_trans (R.ofQ_le (Q.le_trans (invSucc_le_one E) (show Q.Le 1 (mq 1) by decide))) (R.le_trans h
      (R.le_of_eqv (R.abs_respects (RE.eqv [z.re] (e1 := .var 0) (e2 := .add (.var 0) (.neg (.const 0))) fun v => by qrc)))))
  · refine Or.inr (R.le_trans ?_ (R.le_abs_self' _))
    have a := R.ofQ_le (Q.le_of_lt hy2)
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc E)) (e2 := .add (.const (py + invSucc E)) (.neg (.const py)))
      fun v => by qrc)) (R.le_trans (R.add_le_add a (R.le_refl _)) (R.add_le_add (R.le_trans (R.le_of_eqv (RE.eqv []
        (e1 := .const 1) (e2 := .const (mq 1)) fun v => by simp only [RE.ev]; decide)) h) (R.le_refl _)))
  · refine Or.inr (R.le_trans ?_ (R.neg_le_abs _))
    have a := R.ofQ_le (Q.le_of_lt hy1)
    have hp : R.Le (R.ofQ (invSucc E)) (R.ofQ py) :=
      R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc E)) (e2 := .add (.const 0) (.const (invSucc E))) fun v => by qrc))
        (R.le_trans (R.add_le_add a (R.le_refl _)) (R.le_of_eqv (RE.eqv []
          (e1 := .add (.const (py + -invSucc E)) (.const (invSucc E))) (e2 := .const py) fun v => by qrc)))
    refine R.le_trans hp (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const py) (e2 := .add (.const py) (.neg (.const 0)))
      fun v => by qrc)) (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg h)) (R.le_of_eqv ?_)))
    exact RE.eqv [z.im] (e1 := .add (.const py) (.neg (.var 0))) (e2 := .neg (.add (.var 0) (.neg (.const py)))) fun v => by qrc

/-- **The Paley–Wiener vanishing**: for `Im ζ < 0`, `∫_ℝ H(x) e^{ibx}/(x − ζ) dx = 0`. -/
theorem pw_zero (S : Spec) {b : Q} (hb : Q.Le 0 b) (hfr : ∀ q, q ∈ S.L → Q.Le (Q.abs q.1) b) {px py : Q} {E : Nat}
    (hpy : Q.Le (invSucc E) (-py)) {C : Nat} (hC1 : Q.Le (Q.abs px) (mq C)) (hC2 : Q.Le (Q.abs py) (mq C))
    {ω : Nat → Nat → Nat} {K : Nat} (hU : LocUC (fun u => puF S b px py E ⟨u, R.ofQ 0⟩) ω)
    (hD : TDecay (fun u => puF S b px py E ⟨u, R.ofQ 0⟩) K) :
    Eqv (LInt (fun u => puF S b px py E ⟨u, R.ofQ 0⟩) hU hD) (ofR (R.ofQ 0)) :=
  pw_main S hb hfr (fun z h _ => pu_farL hpy z h) hC1 hC2 (fun Y' N => pu_rint_zero S b hC1 hC2 (pu_farL hpy) Y' N) hU hD

/-- **The Paley–Wiener residue**: for `ζ = i·py` with `1/(E+1) < py < 1 − 1/(E+1)`,
`∫_ℝ H(x) e^{ibx}/(x − ζ) dx = 2πi·H(ζ)e^{ibζ}`. -/
theorem pw_res (S : Spec) {b : Q} (hb : Q.Le 0 b) (hfr : ∀ q, q ∈ S.L → Q.Le (Q.abs q.1) b) {py : Q} {E : Nat}
    (hE : 1 ≤ E) (hy1 : Q.Lt 0 (py + -invSucc E)) (hy2 : Q.Lt (py + invSucc E) 1) {C : Nat} (hC2 : Q.Le (Q.abs py) (mq C))
    {ω : Nat → Nat → Nat} {K : Nat} (hU : LocUC (fun u => puF S b 0 py E ⟨u, R.ofQ 0⟩) ω)
    (hD : TDecay (fun u => puF S b 0 py E ⟨u, R.ofQ 0⟩) K) :
    Eqv (LInt (fun u => puF S b 0 py E ⟨u, R.ofQ 0⟩) hU hD) (c2pi * puG S b (ctr 0 py)) :=
  pw_main S hb hfr (pu_farU hy1 hy2) (zero_abs_le C) hC2 (fun Y' N => pu_rint_res S b hC2 hE hy1 hy2 Y' N) hU hD



end Cx

end TDLean.Constructive
