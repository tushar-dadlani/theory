/-
  TDLean.Constructive.CxZFHCont -- **W400b: the Perron contour in a zero-free half-plane**.

  `Cx.ZFC` bundles a zero-free region `σ_R ≤ Re s ≤ 3`, `|Im s| ≤ Y` for `G = (s−1)ζ` (rate `K`), the contour
  rectangle `[σ₁, c] × [−(T+2), T+2]` (`σ₁ = σ_R + 4ρ + ε`, `c = 1 + 1/(j_c+1)`) and the margin `E₁` of the pole at `1`.
  * `Cx.ZFC.gq_deriv`, `Cx.ZFC.gq_ucs`: `Q = −G′/G`, made total by clamping into the region, has one derivative
    modulus on the rectangle (a rational centre for every point, as `Cx.zcover`);
  * **`Cx.ZFC.contour_val1`**: `∮ (Q(s) + 1/(s−1)) · x^s/s ds = 2πi x`, `x = N + 3/2` (Cauchy for `Q x^s/s`, the
    Cauchy integral formula at `1` for `x^s/s · 1/(s−1)`);
  * `Cx.ZFC.edge_Lam`: on the right edge `Q + 1/(s−1) = Σ Λ(n) n^{−s}`, so its integral is the Perron integral of W398.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxGReg
import TDLean.Constructive.CxZetaCover
import TDLean.Constructive.CxPerron1Psi
import TDLean.Constructive.CxPNTCont
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The zero-free region `σ_R ≤ Re s ≤ 3`, `|Im s| ≤ Y`. -/
abbrev ZR (σR : Q) (Y : Nat) (s : Cx) : Prop :=
  (R.Le (R.ofQ σR) s.re ∧ R.Le s.re (R.ofQ 3)) ∧ R.Le (R.abs s.im) (R.ofQ (mq Y))

theorem zr_edom {σR : Q} (hh : Q.Le (invSucc 1) σR) {Y : Nat} {s : Cx} (h : ZR σR Y s) : EDom 1 (Y + 3) s := by
  refine ⟨R.le_trans (R.ofQ_le hh) h.1.1, ?_⟩
  have hre0 : R.Le (R.ofQ 0) s.re := R.le_trans (R.ofQ_le (Q.le_trans (invSucc_nonneg 1) hh)) h.1.1
  have hrb : R.Le (R.abs s.re) (R.ofQ 3) := R.le_trans (R.le_of_eqv (R.abs_of_nonneg hre0)) h.1.2
  show R.Le (R.abs s.re + R.abs s.im) _
  exact R.le_trans (R.add_le_add hrb h.2) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 3) (.const (mq Y)))
    (e2 := .const (mq (Y + 3))) fun _ => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, show (3 : Q).num = 3 from rfl,
        show (3 : Q).den = 1 from rfl]; push_cast; iring))

/-- The left edge of the rectangle: `σ₁ = σ_R + 4ρ(m_P) + 1/(32m_P+32)`. -/
abbrev σ1 (σR : Q) (mP : Nat) : Q := σR + (mq 4 * rho mP + invSucc (32 * mP + 31))

/-- **The data of the contour.** -/
structure ZFC where
  σR : Q
  hh : Q.Le (invSucc 1) σR
  h3 : Q.Le σR 3
  Y : Nat
  K : Nat
  hK : ∀ s (h : ZR σR Y s), R.Le (R.ofQ (invSucc K))
    (norm (ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) * eta 1 (Y + 3) s (zr_edom hh h).1 (zr_edom hh h).2))
  mP : Nat
  jc : Nat
  T : Nat
  E1 : Nat
  hσc : Q.Lt (σ1 σR mP) (cj jc)
  hY : T + 3 ≤ Y
  hw1 : Q.Le (mq 4 * rho mP + invSucc (32 * mP + 31)) 1
  hE1a : Q.Lt (σ1 σR mP) (1 + -invSucc E1)
  hE1b : Q.Lt (1 + invSucc E1) (cj jc)

namespace ZFC

variable (P : ZFC)

/-- The region as a `GReg`. -/
def reg : GReg := ⟨ZR P.σR P.Y, P.Y + 3, P.K, fun _ h => zr_edom P.hh h, P.hK⟩

/-- Clamping into the region. -/
def gcl (s : Cx) : Cx := ⟨R.clampQ P.σR 3 s.re, R.clampQ (-mq P.Y) (mq P.Y) s.im⟩

theorem negY_le (Y : Nat) : Q.Le (-mq Y) (mq Y) := by
  unfold Q.Le mq ofInt; simp only [neg_num, neg_den]; push_cast; omega

theorem gcl_in (s : Cx) : ZR P.σR P.Y (P.gcl s) := by
  refine ⟨⟨R.clampQ_lo _ _ s.re, R.clampQ_hi P.h3 s.re⟩, ?_⟩
  exact R.abs_le_of_both (R.clampQ_hi (negY_le P.Y) s.im)
    (R.le_trans (R.neg_le_neg (R.clampQ_lo _ _ s.im)) (R.le_of_eqv (RE.eqv []
      (e1 := .neg (.const (-mq P.Y))) (e2 := .const (mq P.Y)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [neg_num, neg_den]; iring)))

theorem gcl_respects {a b : Cx} (h : Eqv a b) : Eqv (P.gcl a) (P.gcl b) :=
  ⟨R.clampQ_respects _ _ h.1, R.clampQ_respects _ _ h.2⟩

theorem gcl_eqv {s : Cx} (h : ZR P.σR P.Y s) : Eqv (P.gcl s) s :=
  ⟨R.clampQ_eqv h.1.1 h.1.2, R.clampQ_eqv (R.neg_le_of_abs_le h.2) (R.le_trans (R.le_abs_self' _) h.2)⟩

/-- **`Q = −G′/G`, total.** -/
def gqT (s : Cx) : Cx := gQ P.reg (P.gcl s) (P.gcl_in s)

theorem gqT_respects {a b : Cx} (h : Eqv a b) : Eqv (P.gqT a) (P.gqT b) :=
  gQ_respects _ (P.gcl_respects h) _ _

theorem gqT_eq {s : Cx} (h : ZR P.σR P.Y s) : Eqv (P.gqT s) (gQ P.reg s h) :=
  gQ_respects _ (P.gcl_eqv h) _ _

/-! ### The rectangle -/

/-- **The contour rectangle** `[σ₁, c] × [−(T+2), T+2]`. -/
def rP : Rct := ⟨σ1 P.σR P.mP, cj P.jc, -mq (P.T + 2), mq (P.T + 2), P.hσc, neg_lt_mq (P.T + 1)⟩

theorem σ1_nonneg : Q.Le 0 (σ1 P.σR P.mP) :=
  Q.add_nonneg (Q.le_trans (invSucc_nonneg 1) P.hh) (Q.add_nonneg (w4_nonneg _) (invSucc_nonneg _))

theorem σ1_ge_half : Q.Le (invSucc 1) (σ1 P.σR P.mP) :=
  Q.le_trans P.hh (le_add_of_nonneg_right (Q.add_nonneg (w4_nonneg _) (invSucc_nonneg _)))

theorem rP_bd : P.rP.Bd (P.T + 4) :=
  ⟨pabsQ_le P.σ1_nonneg (Q.le_trans (Q.le_of_lt (Q.lt_trans P.hσc (Q.lt_of_le_of_lt (cj_le2 P.jc)
      (by unfold Q.Lt mq ofInt; simp only [show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl];
          push_cast; omega)))) (Q.le_refl _)),
    absc (cj_gt P.jc) (cj_le2 P.jc) _ (by omega), absnegmq _ _ (by omega), absmq _ _ (by omega)⟩

theorem rP_im {s : Cx} (hs : P.rP.In s) : R.Le (R.abs s.im) (R.ofQ (mq (P.T + 2))) :=
  R.abs_le_of_both hs.2.2 (R.le_trans (R.neg_le_neg hs.2.1) (R.le_of_eqv (RE.eqv []
    (e1 := .neg (.const (-mq (P.T + 2)))) (e2 := .const (mq (P.T + 2))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [neg_num, neg_den]; iring)))

/-! ### The cover -/

theorem q_cov_lo {σR we x e : Q} (h : Q.Le (σR + we) (x + e)) (_hwe : Q.Le e we) : Q.Le σR (x + -(we + -e)) :=
  Q.le_of_eqv_of_le (show Q.Eqv ((σR + we) + -we) σR by qcv)
    (Q.le_trans (Q.add_le_add h (Q.le_refl (-we))) (Q.le_of_eqv (by qcv)))

theorem q_cov_hi {x c e w : Q} (hx : Q.Le (x + -e) c) (hc : Q.Le c 2) (h1 : Q.Le (w + e) 1) : Q.Le (x + w) 3 :=
  Q.le_trans (Q.le_of_eqv_of_le (show Q.Eqv (((x + -e) + (w + e))) (x + w) by qcv) (Q.le_refl _))
    (Q.le_trans (Q.add_le_add hx h1) (Q.le_trans (Q.add_le_add hc (Q.le_refl 1)) (by decide)))

/-- **The cover**: every point of the rectangle has a rational centre within `1/(16m_P+16)` whose box lies in the
region. -/
theorem gcover {s : Cx} (hs : P.rP.In s) :
    (∀ z, Box (s.re.seq (32 * P.mP + 31)) (s.im.seq (32 * P.mP + 31)) (mq 4 * rho P.mP) z → ZR P.σR P.Y z) ∧
    R.Le (norm (s + -ctr (s.re.seq (32 * P.mP + 31)) (s.im.seq (32 * P.mP + 31))))
      (R.ofQ (invSucc (16 * P.mP + 15))) := by
  have ea := R.abs_sub_seq s.re (32 * P.mP + 31)
  have eb := R.abs_sub_seq s.im (32 * P.mP + 31)
  have hw0 := w4_nonneg P.mP
  have he0 := invSucc_nonneg (32 * P.mP + 31)
  refine ⟨fun z hb => ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · -- `σ_R ≤ Re z`
    have hx : Q.Le (σ1 P.σR P.mP) (s.re.seq (32 * P.mP + 31) + invSucc (32 * P.mP + 31)) :=
      R.ofQ_le_reflect (R.le_trans hs.1.1 (hi_of_absQ ea))
    have q := q_cov_lo hx (le_add_of_nonneg_right' hw0)
    refine R.le_trans (R.ofQ_le (Q.le_trans q (Q.le_of_eqv ?_))) (lo_of_absQ hb.1)
    qcv
  · -- `Re z ≤ 3`
    have hx : Q.Le (s.re.seq (32 * P.mP + 31) + -invSucc (32 * P.mP + 31)) (cj P.jc) :=
      R.ofQ_le_reflect (R.le_trans (lo_of_absQ ea) hs.1.2)
    exact R.le_trans (hi_of_absQ hb.1) (R.ofQ_le (q_cov_hi hx (cj_le2 P.jc) P.hw1))
  · -- `|Im z| ≤ Y`
    refine R.le_trans (tri3' z.im s.im _) (R.le_trans (R.add_le_add (R.add_le_add hb.2 eb) (P.rP_im hs)) ?_)
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.add (.const (mq 4 * rho P.mP)) (.const (invSucc (32 * P.mP + 31))))
      (.const (mq (P.T + 2)))) (e2 := .const ((mq 4 * rho P.mP + invSucc (32 * P.mP + 31)) + mq (P.T + 2)))
      fun _ => Q.eqv_refl _)) (R.ofQ_le (Q.le_trans (Q.add_le_add P.hw1 (Q.le_refl _)) ?_))
    have := P.hY
    unfold Q.Le mq ofInt; simp only [add_num, add_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; push_cast; omega
  · change R.Le (R.abs (s.re + -R.ofQ (s.re.seq (32 * P.mP + 31))) +
      R.abs (s.im + -R.ofQ (s.im.seq (32 * P.mP + 31)))) _
    exact R.le_trans (R.add_le_add ea eb) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (invSucc (32 * P.mP + 31))) (.const (invSucc (32 * P.mP + 31))))
      (e2 := .const (invSucc (16 * P.mP + 15))) fun v => by qrzf))
where
  le_add_of_nonneg_right' {e w : Q} (hw : Q.Le 0 w) : Q.Le e (w + e) :=
    Q.le_trans (le_add_of_nonneg_right hw) (Q.le_of_eqv (Q.add_comm _ _))

theorem rP_in {s : Cx} (hs : P.rP.In s) : ZR P.σR P.Y s :=
  (P.gcover hs).1 s (DB_box (Q.le_refl _) (R.le_trans (P.gcover hs).2 (R.ofQ_le (q16 P.mP))))
where
  q16 (m : Nat) : Q.Le (invSucc (16 * m + 15)) (mq 4 * rho m) := by
    unfold Q.Le mq ofInt rho invSucc; simp only [mul_num, mul_den]; push_cast; omega

/-! ### One modulus on the rectangle -/

def gIdx (z : Cx) (hz : P.rP.In z) : GCtr P.reg (w := mq 4 * rho P.mP) :=
  ⟨(z.re.seq (32 * P.mP + 31), z.im.seq (32 * P.mP + 31)), (P.gcover hz).1⟩

theorem gIdx_mem (z : Cx) (hz : P.rP.In z) : GDisk P.reg (m := P.mP) (P.gIdx z hz) z :=
  R.le_trans (P.gcover hz).2 (R.ofQ_le (invSucc_anti (by omega)))

theorem gIdx_mem2 (z h : Cx) (hz : P.rP.In z) (hh : R.Le (norm h) (R.ofQ (invSucc (16 * P.mP + 15)))) :
    GDisk P.reg (m := P.mP) (P.gIdx z hz) (z + h) :=
  R.le_of_eqv_of_le (norm_respects (sh_alg _ _ _)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add (P.gcover hz).2 hh) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (invSucc (16 * P.mP + 15))) (.const (invSucc (16 * P.mP + 15))))
      (e2 := .const (invSucc (8 * P.mP + 7))) fun v => by qrzf))))

/-- **One derivative modulus and bound for `Q` on the rectangle.** -/
theorem gq_deriv :
    ∃ (G : (z : Cx) → P.rP.In z → Cx) (ω : Nat → Nat) (B B' : Nat),
      HasDerivOnD P.rP.In (fun z _ => P.gqT z) G ω ∧ (∀ z (_ : P.rP.In z), R.Le (norm (P.gqT z)) (R.ofQ (mq B))) ∧
        ∀ z hz, R.Le (norm (G z hz)) (R.ofQ (mq B')) := by
  obtain ⟨Gf, ω, B, B', hf⟩ := gfam_Q P.reg (w4_nonneg P.mP) (m := P.mP) (Q.le_refl _)
  refine ⟨fun z hz => Gf (P.gIdx z hz) z (P.gIdx_mem z hz), fun k => ω k + (16 * P.mP + 15), B, B', ?_,
    fun z hz => R.le_of_eqv_of_le (norm_respects (eqv_trans (P.gqT_eq (P.rP_in hz))
      (gQ_respects _ (eqv_refl _) _ _))) ((hf (P.gIdx z hz)).2.1 z (P.gIdx_mem z hz)),
    fun z hz => (hf (P.gIdx z hz)).2.2 z (P.gIdx_mem z hz)⟩
  intro k z h hz hzh hh
  have hh1 := R.le_trans hh (R.ofQ_le (invSucc_anti (Nat.le_add_right (ω k) _)))
  have hh2 := R.le_trans hh (R.ofQ_le (invSucc_anti (Nat.le_add_left _ (ω k))))
  have r := (hf (P.gIdx z hz)).1 k z h (P.gIdx_mem z hz) (P.gIdx_mem2 z h hz hh2) hh1
  have e1 : Eqv (P.gqT (z + h)) (gQ P.reg (z + h)
      (gnd8 P.reg (Q.le_refl _) (P.gIdx z hz) (P.gIdx_mem2 z h hz hh2))) :=
    P.gqT_eq (P.rP_in hzh)
  have e0 : Eqv (P.gqT z) (gQ P.reg z (gnd8 P.reg (Q.le_refl _) (P.gIdx z hz) (P.gIdx_mem z hz))) :=
    P.gqT_eq (P.rP_in hz)
  exact R.le_of_eqv_of_le (norm_respects (add_respects (add_respects e1 (neg_respects e0))
    (eqv_refl _))) r

theorem holo_gqT : HoloOn P.rP.In (fun z _ => P.gqT z) := by
  obtain ⟨G, ω, B, B', hd, hb, hb'⟩ := P.gq_deriv
  exact ⟨G, ω, B, B', hd, hb, hb'⟩

/-! ### The kernel `x^s/s` -/

/-- `H(s) = x^s/s`, `x = N + 3/2`. -/
def Hx (N : Nat) (z : Cx) : Cx := ePow (xlog N) z * kern 0 0 (1 + 1) z

theorem Hx_respects (N : Nat) {a b : Cx} (h : Eqv a b) : Eqv (Hx N a) (Hx N b) :=
  mul_respects (ePow_respects _ h) (kern_respects _ _ _ h)

theorem far0P {z : Cx} (hz : P.rP.In z) : Far 0 0 1 z :=
  Or.inl (farLo (show Q.Le (0 + invSucc 1) (σ1 P.σR P.mP) from Q.le_trans (Q.le_of_eqv (Q.zero_add_eqv _))
    P.σ1_ge_half) hz.1.1)

theorem holo_Hx (N : Nat) : HoloOn P.rP.In (fun z _ => Hx N z) := by
  have hB : ∀ z, P.rP.In z → Ball (P.T + 4 + (P.T + 4)) z := fun z hz => in_ball P.rP_bd hz
  have h0 : HoloOn P.rP.In (fun z hz => inv (z + -ctr 0 0) ⟨1, far_norm (P.far0P hz)⟩) :=
    holo_inv (F := fun z _ => z + -ctr 0 0) (holo_add (holo_id hB) (holo_const _ (norm_le_cxM _)))
      (fun z hz => far_norm (P.far0P hz))
  have hk := holo_congr h0 (F' := fun z _ => kern 0 0 (1 + 1) z) fun z hz =>
    eqv_symm (kern_eq_inv (far_dsq (Nat.le_refl 1) (P.far0P hz)) _)
  have he := holo_mono (D := Ball (P.T + 4 + (P.T + 4))) (F := fun s _ => ePow (xlog N) s) hB (holo_ePow _ (xlog N))
  exact holo_mul he hk

theorem Hx_one (N : Nat) : Eqv (Hx N (ctr 1 0)) (ofR (R.exp (xlog N))) := by
  have a0 := kern_mul (far_dsq (Nat.le_refl 1) far1_0)
  have k0 : Eqv (kern 0 0 (1 + 1) (ctr 1 0)) (ofR (R.ofQ 1)) := by
    refine inv_unique a0 (eqv_trans (mul_respects (sub_ctr 0 0) (eqv_refl _)) (eqv_trans (cq_mul _ _) ?_))
    exact ⟨R.ofQ_eqv (by decide), R.eqv_refl _⟩
  exact eqv_trans (mul_respects (eqv_trans (exp_respects (ctr1_mul _)) (exp_ofR _)) k0) (cmul1 _)

/-! ### The contour identity -/

/-- **The contour integrand** `(Q(s) + 1/(s−1)) · x^s/s`. -/
def Fx (N : Nat) (z : Cx) : Cx := (P.gqT z + kern 1 0 (P.E1 + 1) z) * Hx N z

theorem q_y1 (P : ZFC) : Q.Lt (-mq (P.T + 2)) (0 + -invSucc P.E1) := qneg_lt_inv _ _ (by omega)
theorem q_y2 (P : ZFC) : Q.Lt (0 + invSucc P.E1) (mq (P.T + 2)) := qinv_lt_pos _ _ (by omega)

/-- **`∮ (Q + 1/(s−1)) x^s/s ds = 2πi x`.** -/
theorem contour_val1 (N : Nat) {ω : Nat → Nat} (hF : UCS P.rP.In (P.Fx N) ω) :
    Eqv (rint (P.Fx N) P.rP hF P.rP_bd) (c2pi * ofR (R.exp (xlog N))) := by
  have hDe : ∀ {a b : Cx}, Eqv a b → P.rP.In a → P.rP.In b := fun h ha => Rct.In_respects h ha
  obtain ⟨G1, ω1, B1, B1', d1, b1, b1'⟩ := holo_mul P.holo_gqT (P.holo_Hx N)
  have hP1e : ∀ {a b : Cx}, Eqv a b → Eqv (P.gqT a * Hx N a) (P.gqT b * Hx N b) :=
    fun h => mul_respects (P.gqT_respects h) (Hx_respects N h)
  have hP1 := ucs_of_deriv hDe hP1e d1 b1'
  have c1 := rect_cauchy hP1e hP1 d1 (M := P.T + 4) (by omega) P.rP (fun _ h => h) P.rP_bd
  obtain ⟨G2, ω2, B2, B2', d2, b2, b2'⟩ := P.holo_Hx N
  have hGe : ∀ {a b : Cx}, Eqv a b → Eqv (Hx N a) (Hx N b) := fun h => Hx_respects N h
  have hG := ucs_of_deriv hDe hGe d2 b2'
  have hbox : ∀ z, P.rP.In z → PBox 1 0 (P.T + 4 + 1) z := fun z hz => in_pboxP P.rP_bd hz q_abs1 q_abs0
  have hK := ucs_mul hG ((kern_ucs 1 0 (P.E1 + 1) (P.T + 4 + 1)).mono hbox) (fun z hz => b2 z hz)
    (fun z hz => kern_bd_box (hbox z hz))
  have c2 := rect_cif hGe hG d2 (fun z hz => b2 z hz) b2' (M := P.T + 4) (by omega) q_abs1 q_abs0 P.rP
    (fun _ h => h) P.rP_bd hbox P.hE1a P.hE1b P.q_y1 P.q_y2 hK
  have hS := ucs_add hP1 hK
  have e1 := rint_congr hF hS P.rP_bd P.rP_bd fun z _ => fz_alg _ _ _
  have e2 := rint_add hP1 hK hS P.rP_bd
  exact eqv_trans e1 (eqv_trans e2 (eqv_trans (add_respects c1 (eqv_trans c2 (mul_respects (eqv_refl _) (Hx_one N))))
    (zero_add' _)))

/-! ### The right edge -/

theorem farE1 (t : R) : Far 1 0 P.E1 (pz (cj P.jc) P.T t) :=
  Or.inl (farLo (Q.le_of_lt P.hE1b) (R.le_refl _))

/-- **On the right edge, `Q + 1/(s−1) = Σ Λ(n) n^{−s}`.** -/
theorem edge_Lam (t : R) :
    Eqv (P.gqT (pz (cj P.jc) P.T t) + kern 1 0 (P.E1 + 1) (pz (cj P.jc) P.T t))
      (Lam P.jc (pz (cj P.jc) P.T t) (hzj P.jc P.T t)) := by
  have hin : P.rP.In (pz (cj P.jc) P.T t) := vp_in P.rP (Q.le_of_lt P.hσc) (Q.le_refl _) t
  have hZ := P.rP_in hin
  have ek : Eqv (kern 1 0 (P.E1 + 1) (pz (cj P.jc) P.T t))
      (pinv P.jc (pz (cj P.jc) P.T t) (pdom_of_zhalf (hzj P.jc P.T t))) :=
    eqv_trans (kern_eq_inv (far_dsq (Nat.le_refl _) (P.farE1 t)) ⟨P.E1, far_norm (P.farE1 t)⟩)
      (inv_respects (eqv_refl _) _ _)
  exact eqv_trans (add_respects (P.gqT_eq hZ) ek) (gQ_Lam P.reg hZ (hzj P.jc P.T t))

end ZFC

end Cx

end TDLean.Constructive
