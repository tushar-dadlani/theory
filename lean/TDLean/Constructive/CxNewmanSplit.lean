/-
  TDLean.Constructive.CxNewmanSplit -- **splitting Newman's contour**.

  Newman's rectangle `[1−ε, T+2] × [−(T+1), T+1]` is cut at `Re s = 1` into `A` (left) and `B`
  (right); on `A` the integrand `F N = g̃ e N − tsum e N` is split, and the `tsum` part is moved
  to the far-left rectangle `W = [−T, 1] × [−(T+1), T+1]` by Cauchy's theorem on `[−T, 1−ε] × …`
  (`Cx.st_move`), where `tsum · N^{s−1}` is entire and `1/(s−1)` has no pole.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxNewmanEst
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The pieces -/

/-- The integrand `F N` on Newman's rectangle (`X = R = T + 1`). -/
abbrev Fn (T n : Nat) (s : Cx) : Cx := nF T (T + 1) n s * nkern T (nkm T) s

/-- Its `g̃` part. -/
abbrev Gt (T n : Nat) (s : Cx) : Cx := gH T (T + 1) s * eN n s * nkern T (nkm T) s

/-- Its `tsum` part. -/
abbrev St (T n : Nat) (s : Cx) : Cx := tsum s n * eN n s * nkern T (nkm T) s

theorem fgs_alg (G S E K : Cx) : Eqv ((G + -S) * E * K) (G * E * K + -(S * E * K)) :=
  ⟨RE.eqv [G.re, G.im, S.re, S.im, E.re, E.im, K.re, K.im]
    (e1 := (.add (.mul (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 4)) (.neg (.mul (.add
      (.var 1) (.neg (.var 3))) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.add (.var 0) (.neg
      (.var 2))) (.var 5)) (.mul (.add (.var 1) (.neg (.var 3))) (.var 4))) (.var 7)))))
    (e2 := (.add (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var
      6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.neg
      (.add (.mul (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))) (.var 6)) (.neg
      (.mul (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))) (.var 7)))))))
    fun v => by qring,
  RE.eqv [G.re, G.im, S.re, S.im, E.re, E.im, K.re, K.im]
    (e1 := (.add (.mul (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 4)) (.neg (.mul (.add
      (.var 1) (.neg (.var 3))) (.var 5)))) (.var 7)) (.mul (.add (.mul (.add (.var 0) (.neg (.var
      2))) (.var 5)) (.mul (.add (.var 1) (.neg (.var 3))) (.var 4))) (.var 6))))
    (e2 := (.add (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var
      7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.neg (.add
      (.mul (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))) (.var 7)) (.mul (.add
      (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))) (.var 6))))))
    fun v => by qring⟩

theorem Fn_eq (T n : Nat) (s : Cx) : Eqv (Fn T n s) (Gt T n s + -St T n s) :=
  fgs_alg _ _ _ _

theorem nkern_respects (Rp m : Nat) {a b : Cx} (h : Eqv a b) :
    Eqv (nkern Rp m a) (nkern Rp m b) :=
  add_respects (kern_respects 1 0 m h) (mul_respects (add_respects h (eqv_refl _)) (eqv_refl _))

theorem Gt_respects (T n : Nat) {a b : Cx} (h : Eqv a b) : Eqv (Gt T n a) (Gt T n b) :=
  mul_respects (mul_respects (add_respects (gTot_respects T (T + 1) h)
    (neg_respects (hd_respects h))) (eN_respects n h)) (nkern_respects T _ h)

theorem St_respects (T n : Nat) {a b : Cx} (h : Eqv a b) : Eqv (St T n a) (St T n b) :=
  mul_respects (mul_respects (tsum_respects h n) (eN_respects n h)) (nkern_respects T _ h)

theorem Fn_respects (T n : Nat) {a b : Cx} (h : Eqv a b) : Eqv (Fn T n a) (Fn T n b) :=
  mul_respects (nF_respects T (T + 1) n h) (nkern_respects T _ h)

/-! ## Uniform continuity from holomorphy -/

theorem holo_ucs {D : Cx → Prop} (hDe : ∀ {a b : Cx}, Eqv a b → D a → D b) {F : Cx → Cx}
    (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b)) (h : HoloOn D (fun z _ => F z)) :
    ∃ ω B, UCS D F ω ∧ ∀ z, D z → R.Le (norm (F z)) (R.ofQ (mq B)) := by
  obtain ⟨_, _, B, _, hd, hb, hb'⟩ := h
  exact ⟨_, B, ucs_of_deriv hDe hFe hd hb', hb⟩

theorem ucs_mul' {D : Cx → Prop} {F G : Cx → Cx}
    (hF : ∃ ω B, UCS D F ω ∧ ∀ z, D z → R.Le (norm (F z)) (R.ofQ (mq B)))
    (hG : ∃ ω B, UCS D G ω ∧ ∀ z, D z → R.Le (norm (G z)) (R.ofQ (mq B))) :
    ∃ ω B, UCS D (fun z => F z * G z) ω ∧
      ∀ z, D z → R.Le (norm (F z * G z)) (R.ofQ (mq B)) := by
  obtain ⟨ω1, B1, u1, b1⟩ := hF
  obtain ⟨ω2, B2, u2, b2⟩ := hG
  exact ⟨_, B1 * B2, ucs_mul u1 u2 b1 b2, fun z hz => bd_mul (b1 z hz) (b2 z hz)⟩

theorem npd_alg (z w q : Cx) :
    Eqv ((z + -ofR (R.ofQ 1)) * q + -((w + -ofR (R.ofQ 1)) * q)) ((z + -w) * q) :=
  ⟨RE.eqv [z.re, z.im, w.re, w.im, q.re, q.im]
    (e1 := (.add (.add (.mul (.add (.var 0) (.neg (.const 1))) (.var 4)) (.neg (.mul (.add (.var
      1) (.neg (.const 0))) (.var 5)))) (.neg (.add (.mul (.add (.var 2) (.neg (.const 1))) (.var
      4)) (.neg (.mul (.add (.var 3) (.neg (.const 0))) (.var 5)))))))
    (e2 := (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 4)) (.neg (.mul (.add (.var 1) (.neg
      (.var 3))) (.var 5)))))
    fun v => by qringc,
  RE.eqv [z.re, z.im, w.re, w.im, q.re, q.im]
    (e1 := (.add (.add (.mul (.add (.var 0) (.neg (.const 1))) (.var 5)) (.mul (.add (.var 1)
      (.neg (.const 0))) (.var 4))) (.neg (.add (.mul (.add (.var 2) (.neg (.const 1))) (.var 5))
      (.mul (.add (.var 3) (.neg (.const 0))) (.var 4))))))
    (e2 := (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 5)) (.mul (.add (.var 1) (.neg (.var
      3))) (.var 4))))
    fun v => by qringc⟩

/-- **Newman's kernel is uniformly continuous and bounded on a rectangle.** -/
theorem nkern_ucs (T : Nat) {r : Rct} {M : Nat} (hM : r.Bd M) :
    ∃ ω B, UCS r.In (nkern T (nkm T)) ω ∧
      ∀ z, r.In z → R.Le (norm (nkern T (nkm T) z)) (R.ofQ (mq B)) := by
  have hbox : ∀ z, r.In z → PBox 1 0 (M + 1) z := fun z hz => in_pbox hM hz
  have uK := (kern_ucs 1 0 (nkm T) (M + 1)).mono hbox
  have uP : UCS r.In (nP T) (fun k => k) := fun k z w _ _ h =>
    R.le_trans (R.le_of_eqv_of_le (norm_respects (npd_alg _ _ _)) (R.le_trans (norm_mul_le _ _)
      (R.le_trans (R.mul_le_mul_left' (norm_nonneg _) (ofRq_bd _)) (R.le_of_eqv (RE.eqv
        [norm (z + -w)] (e1 := .mul (.var 0) (.const (mq 1))) (e2 := .var 0) fun v => by qr2)))))
      h
  have bP : ∀ z, r.In z → R.Le (norm (nP T z)) (R.ofQ (mq (M + M + 1))) := fun z hz =>
    R.le_trans (bd_mul (bd_add (in_ball hM hz) (bd_neg one_le_mq1)) (ofRq_bd _))
      (R.le_of_eqv (RE.eqv [] (e1 := .const (mq ((M + M + 1) * 1)))
        (e2 := .const (mq (M + M + 1))) fun v => by qr2))
  exact ⟨_, _, ucs_add uK uP, fun z hz => bd_add (kern_bd_box (hbox z hz)) (bP z hz)⟩

/-! ## The rectangles -/

theorem q1_lt (T : Nat) : Q.Lt 1 (mq (T + 1 + 1)) := by
  unfold Q.Lt mq ofInt; simp only [show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
  push_cast; omega

theorem qT_lt1 (T : Nat) : Q.Lt (-mq T) 1 := by
  unfold Q.Lt mq ofInt; simp only [neg_num, neg_den, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; push_cast; omega

theorem qa_pos (T : Nat) : Q.Lt 0 (1 + -invSucc (nwE T)) := by
  unfold Q.Lt invSucc nwE; simp only [add_num, add_den, neg_num, neg_den,
    show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
    show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega

theorem qT_lta (T : Nat) : Q.Lt (-mq T) (1 + -invSucc (nwE T)) :=
  Q.lt_of_le_of_lt (by unfold Q.Le mq ofInt; simp only [neg_num, neg_den,
    show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega) (qa_pos T)

/-- The left part `[1−ε, 1] × [−(T+1), T+1]`. -/
def nA (T : Nat) : Rct := ⟨1 + -invSucc (nwE T), 1, -mq (T + 1), mq (T + 1),
  Q.lt_sub_self 1 _, neg_lt_mq T⟩

/-- The right part `[1, T+2] × [−(T+1), T+1]`. -/
def nRtB (T : Nat) : Rct := ⟨1, mq (T + 1 + 1), -mq (T + 1), mq (T + 1), q1_lt T, neg_lt_mq T⟩

/-- The far-left rectangle `[−T, 1] × [−(T+1), T+1]`. -/
def nW (T : Nat) : Rct := ⟨-mq T, 1, -mq (T + 1), mq (T + 1), qT_lt1 T, neg_lt_mq T⟩

/-- The rectangle `[−T, 1−ε] × [−(T+1), T+1]`, where `1/(s−1)` has no pole. -/
def nL (T : Nat) : Rct := ⟨-mq T, 1 + -invSucc (nwE T), -mq (T + 1), mq (T + 1), qT_lta T,
  neg_lt_mq T⟩

/-- The common corner bound. -/
abbrev nM2 (T : Nat) : Nat := T + 1 + T + 2

theorem abs_mq_le {a b : Nat} (h : a ≤ b) : Q.Le (Q.abs (mq a)) (mq b) :=
  Q.abs_le_mq_of (by unfold Q.Le mq ofInt; simp only [neg_num, neg_den]; push_cast; omega)
    (ofInt_le (Int.ofNat_le.2 h))

theorem abs_negmq_le {a b : Nat} (h : a ≤ b) : Q.Le (Q.abs (-mq a)) (mq b) :=
  Q.abs_le_mq_of (by unfold Q.Le mq ofInt; simp only [neg_num, neg_den]; push_cast; omega)
    (by unfold Q.Le mq ofInt; simp only [neg_num, neg_den]; push_cast; omega)

theorem q_abs1_le (T : Nat) : Q.Le (Q.abs 1) (mq (nM2 T)) :=
  Q.le_trans q_abs1 (ofInt_le (Int.ofNat_le.2 (by unfold nM2; omega)))

theorem abs_a_le (T : Nat) : Q.Le (Q.abs (1 + -invSucc (nwE T))) (mq (nM2 T)) :=
  (nwR_bd T (T + 1)).x1

theorem nA_bd (T : Nat) : (nA T).Bd (nM2 T) :=
  ⟨abs_a_le T, q_abs1_le T, abs_negmq_le (by unfold nM2; omega), abs_mq_le (by unfold nM2; omega)⟩

theorem nB_bd (T : Nat) : (nRtB T).Bd (nM2 T) :=
  ⟨q_abs1_le T, abs_mq_le (by unfold nM2; omega), abs_negmq_le (by unfold nM2; omega), abs_mq_le (by unfold nM2; omega)⟩

theorem nW_bd (T : Nat) : (nW T).Bd (nM2 T) :=
  ⟨abs_negmq_le (by unfold nM2; omega), q_abs1_le T, abs_negmq_le (by unfold nM2; omega), abs_mq_le (by unfold nM2; omega)⟩

theorem nL_bd (T : Nat) : (nL T).Bd (nM2 T) :=
  ⟨abs_negmq_le (by unfold nM2; omega), abs_a_le T, abs_negmq_le (by unfold nM2; omega), abs_mq_le (by unfold nM2; omega)⟩

theorem nA_sub {T : Nat} {z : Cx} (h : (nA T).In z) : (nwR T (T + 1)).In z :=
  ⟨⟨h.1.1, R.le_trans h.1.2 (R.ofQ_le (Q.le_of_lt (q1_lt T)))⟩, h.2⟩

theorem nB_sub {T : Nat} {z : Cx} (h : (nRtB T).In z) : (nwR T (T + 1)).In z :=
  ⟨⟨R.le_trans (R.ofQ_le (Q.le_of_lt (Q.lt_sub_self 1 _))) h.1.1, h.1.2⟩, h.2⟩

theorem nL_sub {T : Nat} {z : Cx} (h : (nL T).In z) : (nW T).In z :=
  ⟨⟨h.1.1, R.le_trans h.1.2 (R.ofQ_le (Q.le_of_lt (Q.lt_sub_self 1 _)))⟩, h.2⟩

theorem nA_subW {T : Nat} {z : Cx} (h : (nA T).In z) : (nW T).In z :=
  ⟨⟨R.le_trans (R.ofQ_le (Q.le_of_lt (qT_lta T))) h.1.1, h.1.2⟩, h.2⟩

/-! ## Uniform continuity of the pieces -/

theorem holo_gHE (T X n : Nat) : HoloOn (nwR T X).In (fun s _ => gH T X s * eN n s) := by
  have hH : HoloOn (nwR T X).In (fun s _ => hd s) :=
    holo_mono (D := Ball (nM T X)) (D' := (nwR T X).In) (F := fun s _ => hd s)
      (fun _ hs => nw_ball hs) (holo_hd (nM T X))
  have hE : HoloOn (nwR T X).In (fun s _ => eN n s) :=
    holo_mono (D := Ball (nM T X)) (D' := (nwR T X).In) (F := fun s _ => eN n s)
      (fun _ hs => nw_ball hs) (holo_eN (nM T X) n)
  have h1 : HoloOn (nwR T X).In (fun s _ => gTot T X s + -hd s) := holo_add (holo_gTot T X)
    (holo_neg hH)
  exact holo_mul h1 hE

theorem holo_tE (B n : Nat) : HoloOn (Ball B) (fun s _ => tsum s n * eN n s) :=
  holo_mul (holo_tsum B n) (holo_eN B n)

theorem Fn_ucs (T n : Nat) : ∃ ω B, UCS (nwR T (T + 1)).In (Fn T n) ω ∧
    ∀ z, (nwR T (T + 1)).In z → R.Le (norm (Fn T n z)) (R.ofQ (mq B)) :=
  ucs_mul' (holo_ucs (fun h ha => Rct.In_respects h ha) (fun h => nF_respects T (T + 1) n h)
    (holo_nF T (T + 1) n)) (nkern_ucs T (nwR_bd T (T + 1)))

theorem FnB_ucs (T n : Nat) : ∃ ω B, UCS (nRtB T).In (Fn T n) ω ∧
    ∀ z, (nRtB T).In z → R.Le (norm (Fn T n z)) (R.ofQ (mq B)) := by
  obtain ⟨ω, B, u, b⟩ := Fn_ucs T n
  exact ⟨ω, B, u.mono fun _ h => nB_sub h, fun z h => b z (nB_sub h)⟩

theorem Gt_ucs (T n : Nat) : ∃ ω B, UCS (nA T).In (Gt T n) ω ∧
    ∀ z, (nA T).In z → R.Le (norm (Gt T n z)) (R.ofQ (mq B)) := by
  have h := holo_mono (D := (nwR T (T + 1)).In) (D' := (nA T).In)
    (F := fun s _ => gH T (T + 1) s * eN n s) (fun _ h => nA_sub h) (holo_gHE T (T + 1) n)
  exact ucs_mul' (holo_ucs (fun h ha => Rct.In_respects h ha) (fun h => mul_respects
    (add_respects (gTot_respects T (T + 1) h) (neg_respects (hd_respects h))) (eN_respects n h))
    h) (nkern_ucs T (nA_bd T))

theorem St_ucs (T n : Nat) : ∃ ω B, UCS (nW T).In (St T n) ω ∧
    ∀ z, (nW T).In z → R.Le (norm (St T n z)) (R.ofQ (mq B)) := by
  have h := holo_mono (D := Ball (nM2 T + nM2 T)) (D' := (nW T).In)
    (F := fun s _ => tsum s n * eN n s) (fun _ h => in_ball (nW_bd T) h)
    (holo_tE (nM2 T + nM2 T) n)
  exact ucs_mul' (holo_ucs (fun h ha => Rct.In_respects h ha) (fun h => mul_respects
    (tsum_respects h n) (eN_respects n h)) h) (nkern_ucs T (nW_bd T))

/-! ## Cauchy's theorem on the far-left rectangle -/

theorem nL_gap {T : Nat} {z : Cx} (hz : (nL T).In z) :
    R.Le (R.ofQ (invSucc (nwE T))) (R.abs (z.re + -R.ofQ 1)) := by
  have h : R.Le (R.ofQ (invSucc (nwE T))) (-(z.re + -R.ofQ 1)) :=
    R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .const (invSucc (nwE T))) (e2 := .neg (.add (.const (1 + -invSucc (nwE T)))
        (.neg (.const 1)))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
            invSucc, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
            Int.natCast_mul]; first | iring | (push_cast; iring)))
      (R.neg_le_neg (R.add_le_add hz.1.2 (R.le_refl _)))
  exact R.le_trans h (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.abs_neg_eqv _)))

/-- **The `tsum` part integrates to `0` around the far-left rectangle.** -/
theorem St_cauchy (T n : Nat) {ω : Nat → Nat} (hS : UCS (nL T).In (St T n) ω) :
    Eqv (rint (St T n) (nL T) hS (nL_bd T)) (ofR (R.ofQ 0)) := by
  have hfar : ∀ z, (nL T).In z → Far 1 0 (nwE T) z := fun z hz => Or.inl (nL_gap hz)
  have ha : ∀ z, (nL T).In z → R.Le (R.ofQ (invSucc (nwE T))) (norm (z + -ofR (R.ofQ 1))) :=
    fun z hz => far_norm (hfar z hz)
  have hTE := holo_mono (D := Ball (nM2 T + nM2 T)) (D' := (nL T).In)
    (F := fun s _ => tsum s n * eN n s) (fun _ h => in_ball (nL_bd T) h)
    (holo_tE (nM2 T + nM2 T) n)
  have hsub : HoloOn (nL T).In (fun z _ => z + -ofR (R.ofQ 1)) :=
    holo_add (holo_id fun _ h => in_ball (nL_bd T) h) (holo_const _ (bd_neg one_le_mq1))
  have hI := holo_inv hsub ha
  have hP : HoloOn (nL T).In (fun z _ => nP T z) := holo_mul hsub (holo_const _ (ofRq_bd _))
  obtain ⟨G, ωd, B, B', hd, hb, hb'⟩ := holo_mul hTE (holo_add hI hP)
  have hd' : HasDerivOnD (nL T).In (fun z _ => St T n z) G ωd :=
    hasDerivOnD_congr hd fun z hz => mul_respects (eqv_refl _) (add_respects (eqv_symm
      (eqv_trans (kern_eq_inv (far_dsq (E' := nE0 T) (Nat.le_succ _) (hfar z hz))
        ⟨nwE T, far_norm (hfar z hz)⟩) (inv_respects (eqv_refl _) _ _))) (eqv_refl _))
  exact rect_cauchy (fun h => St_respects T n h) hS hd' (M := nM2 T) (by unfold nM2; omega) (nL T)
    (fun _ h => h) (nL_bd T)

/-! ## The split -/

theorem perm_alg (a b c : Cx) : Eqv ((a + -b) + c) ((c + a) + -b) :=
  ⟨RE.eqv [a.re, a.im, b.re, b.im, c.re, c.im]
    (e1 := (.add (.add (.var 0) (.neg (.var 2))) (.var 4)))
    (e2 := (.add (.add (.var 4) (.var 0)) (.neg (.var 2))))
    fun v => by qring,
  RE.eqv [a.re, a.im, b.re, b.im, c.re, c.im]
    (e1 := (.add (.add (.var 1) (.neg (.var 3))) (.var 5)))
    (e2 := (.add (.add (.var 5) (.var 1)) (.neg (.var 3))))
    fun v => by qring⟩

theorem z0_alg (B : Cx) : Eqv (ofR (R.ofQ 0) + B) B :=
  ⟨RE.eqv [B.re, B.im]
    (e1 := (.add (.const 0) (.var 0)))
    (e2 := (.var 0))
    fun v => by qringc,
  RE.eqv [B.re, B.im]
    (e1 := (.add (.const 0) (.var 1)))
    (e2 := (.var 1))
    fun v => by qringc⟩

/-- **The split**: `∮_{∂R} F N = ∮_{∂B} F N + ∮_{∂A} g̃ e N − ∮_{∂W} tsum e N`. -/
theorem split_eq (T n : Nat) {ωF ωB ωG ωS : Nat → Nat}
    (hF : UCS (nwR T (T + 1)).In (Fn T n) ωF) (hFB : UCS (nRtB T).In (Fn T n) ωB)
    (hG : UCS (nA T).In (Gt T n) ωG) (hS : UCS (nW T).In (St T n) ωS) :
    Eqv (rint (Fn T n) (nwR T (T + 1)) hF (nwR_bd T (T + 1)))
      (rint (Fn T n) (nRtB T) hFB (nB_bd T) + rint (Gt T n) (nA T) hG (nA_bd T) +
        -rint (St T n) (nW T) hS (nW_bd T)) := by
  have g1 : Eqv (rint (Fn T n) (nA T) (hF.mono fun _ h => nA_sub h) (nA_bd T) +
      rint (Fn T n) (nRtB T) (hF.mono fun _ h => nB_sub h) (nB_bd T))
      (rint (Fn T n) (nwR T (T + 1)) hF (nwR_bd T (T + 1))) :=
    glueV (fun h => Fn_respects T n h) hF (nwR_bd T (T + 1)) (Q.lt_sub_self 1 _) (q1_lt T)
      (q_abs1_le T)
  have g2 : Eqv (rint (St T n) (nL T) (hS.mono fun _ h => nL_sub h) (nL_bd T) +
      rint (St T n) (nA T) (hS.mono fun _ h => nA_subW h) (nA_bd T))
      (rint (St T n) (nW T) hS (nW_bd T)) :=
    glueV (fun h => St_respects T n h) hS (nW_bd T) (qT_lta T) (Q.lt_sub_self 1 _) (abs_a_le T)
  have c0 := St_cauchy T n (hS.mono fun _ h => nL_sub h)
  have eSA : Eqv (rint (St T n) (nA T) (hS.mono fun _ h => nA_subW h) (nA_bd T))
      (rint (St T n) (nW T) hS (nW_bd T)) :=
    eqv_trans (eqv_symm (z0_alg _)) (eqv_trans (add_respects (eqv_symm c0) (eqv_refl _)) g2)
  have hSA : UCS (nA T).In (St T n) ωS := hS.mono fun _ h => nA_subW h
  have hN := ucs_neg hSA
  have hsum := ucs_add hG hN
  have e1 := rint_congr (hF.mono fun _ h => nA_sub h) hsum (nA_bd T) (nA_bd T)
    fun z _ => Fn_eq T n z
  have e2 := rint_add hG hN hsum (nA_bd T)
  have e3 := rint_neg hSA hN (nA_bd T)
  have eB := rint_congr (hF.mono fun _ h => nB_sub h) hFB (nB_bd T) (nB_bd T)
    fun _ _ => eqv_refl _
  refine eqv_trans (eqv_symm g1) (eqv_trans (add_respects (eqv_trans e1 (eqv_trans e2
    (add_respects (eqv_refl _) (eqv_trans e3 (neg_respects eSA))))) eB) (perm_alg _ _ _))

end Cx

end TDLean.Constructive
