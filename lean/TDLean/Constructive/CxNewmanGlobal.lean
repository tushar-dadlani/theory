/-
  TDLean.Constructive.CxNewmanGlobal -- **Newman's function on Newman's rectangle, with one
  derivative modulus**.

  For heights `T` and widths `X`, the rectangle `Cx.nwR T X = [1 − ε, X+1] × [−(T+1), T+1]`
  (in `s = z + 1`) lies inside the wide zero-free rectangle `Cx.wReg (T+2) (X+1)` with margin.
  * every point has a rational centre (from its own approximations) whose box lies in the region
    (`Cx.wide_cover`), so the uniform family `Cx.rgTheta_fam` gives **one derivative modulus on
    the whole rectangle** (`Cx.gTot_deriv`);
  * `Cx.gTot` is `g_θ` made total by clamping into the region; it agrees with `g_θ` there
    (`Cx.gTot_eq`), hence with `Φ(s)/s − 1/(s−1)` on `Re s > 1`, and is bounded and uniformly
    continuous on the rectangle (`Cx.gTot_bd`, `Cx.gTot_ucs`) — the hypotheses of
    `Cx.rect_cauchy` and `Cx.rect_cif`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxNewmanW
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

theorem Q.lt_sub_self (c : Q) (E : Nat) : Q.Lt (c + -invSucc E) c :=
  Q.lt_of_lt_of_le (Q.mid_gt (Cx.Q.sq_lt c E)) (Q.le_of_eqv (Cx.mid_sym c _))

theorem Q.abs_le_mq_of {q : Q} {M : Nat} (h1 : Q.Le (-mq M) q) (h2 : Q.Le q (mq M)) :
    Q.Le (Q.abs q) (mq M) :=
  R.ofQ_le_reflect (R.abs_le_of_both (R.ofQ_le h2) (R.le_trans (R.le_of_eqv (RE.eqv []
    (e1 := .neg (.const q)) (e2 := .const (-q)) fun _ => Q.eqv_refl _)) (R.ofQ_le
      (R.ofQ_le_reflect (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-q))
        (e2 := .neg (.const q)) fun _ => Q.eqv_refl _)) (R.le_trans (R.neg_le_neg (R.ofQ_le h1))
          (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (-mq M))) (e2 := .const (mq M))
            fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [neg_num, neg_den]; iring))))))))

namespace Cx

/-! ## The rectangle -/

/-- The left margin `ε₁ = 1/(2 den δ + 2) ≤ δ/2`, `δ = δ(T+2)`. -/
abbrev nwE (T : Nat) : Nat := 2 * (nδ (T + 1 + 1)).den + 1

theorem nwE_le (T : Nat) : Q.Le (invSucc (nwE T)) (invSucc 1 * nδ (T + 1 + 1)) :=
  Q.le_trans (Q.le_of_eqv (by
    unfold Q.Eqv; simp only [mul_num, mul_den, invSucc, Int.natCast_mul]; first | iring | (push_cast; iring) :
      Q.Eqv (invSucc (2 * (nδ (T + 1 + 1)).den + 1)) (invSucc 1 * invSucc (nδ (T + 1 + 1)).den)))
    (Q.mul_le_mul (invSucc_nonneg 1) (Q.le_refl _) (invSucc_nonneg _)
      (invSucc_den_le (nδ_num (T + 2))))

theorem one_le_mq {X : Nat} : Q.Le 1 (mq (X + 1)) := by
  unfold Q.Le mq ofInt; simp only [show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
  push_cast; omega

theorem neg_lt_mq (T : Nat) : Q.Lt (-mq (T + 1)) (mq (T + 1)) := by
  unfold Q.Lt mq ofInt; simp only [neg_num, neg_den]; push_cast; omega

/-- **Newman's rectangle** `[1 − ε₁, X+1] × [−(T+1), T+1]` in `s = z + 1`. -/
def nwR (T X : Nat) : Rct :=
  ⟨1 + -invSucc (nwE T), mq (X + 1), -mq (T + 1), mq (T + 1),
    Q.lt_of_lt_of_le (Q.lt_sub_self 1 _) one_le_mq, neg_lt_mq T⟩

/-- Its corners lie in `[−M, M]`, `M = X + T + 2`. -/
theorem nwR_bd (T X : Nat) : (nwR T X).Bd (X + T + 2) := by
  have hM : Q.Le (mq (X + 1)) (mq (X + T + 2)) := ofInt_le (Int.ofNat_le.2 (by omega))
  have hT : Q.Le (mq (T + 1)) (mq (X + T + 2)) := ofInt_le (Int.ofNat_le.2 (by omega))
  have h0 : Q.Le (-mq (X + T + 2)) 0 := by
    unfold Q.Le mq ofInt; simp only [neg_num, neg_den, show (0 : Q).num = 0 from rfl,
      show (0 : Q).den = 1 from rfl]; push_cast; omega
  have hn : Q.Le (-mq (X + T + 2)) (-mq (T + 1)) := by
    unfold Q.Le mq ofInt; simp only [neg_num, neg_den]; push_cast; omega
  have hp : Q.Le (-mq (X + T + 2)) (mq (X + 1)) := by
    unfold Q.Le mq ofInt; simp only [neg_num, neg_den]; push_cast; omega
  refine ⟨Q.abs_le_mq_of (Q.le_trans h0 (Q.sub_nonneg' (invSucc_le_one _)))
    (Q.le_trans (Q.le_of_lt (Q.lt_sub_self 1 _)) (Q.le_trans one_le_mq hM)),
    Q.abs_le_mq_of hp hM, Q.abs_le_mq_of hn (Q.le_trans (Q.le_of_lt (neg_lt_mq T)) hT),
    Q.abs_le_mq_of (Q.le_trans hn (Q.le_of_lt (neg_lt_mq T))) hT⟩

/-! ## The cover -/

theorem lower_from (a x : R) (q : Q) :
    R.Le (x + -R.abs (x + -R.ofQ q) + -R.abs (a + -R.ofQ q)) a := by
  have h1 := R.le_abs_self' (x + -R.ofQ q)
  have h2 := R.le_trans (R.le_abs_self' (-(a + -R.ofQ q))) (R.le_of_eqv (R.abs_neg_eqv _))
  refine R.le_trans (R.add_le_add (R.add_le_add (R.le_refl x) (R.neg_le_neg h1))
    (R.neg_le_neg h2)) (R.le_of_eqv (RE.eqv [x, a] (e1 := .add (.add (.var 0) (.neg (.add (.var 0)
      (.neg (.const q))))) (.neg (.neg (.add (.var 1) (.neg (.const q))))))
      (e2 := .var 1) fun v => by qring))

theorem upper_from (a x : R) (q : Q) :
    R.Le a (x + R.abs (x + -R.ofQ q) + R.abs (a + -R.ofQ q)) := by
  have h1 := R.le_trans (R.le_abs_self' (-(x + -R.ofQ q))) (R.le_of_eqv (R.abs_neg_eqv _))
  have h2 := R.le_abs_self' (a + -R.ofQ q)
  refine R.le_trans (R.le_of_eqv (RE.eqv [x, a] (e1 := .var 1)
    (e2 := .add (.add (.var 0) (.neg (.add (.var 0) (.neg (.const q)))))
      (.add (.var 1) (.neg (.const q)))) fun v => by qring))
    (R.add_le_add (R.add_le_add (R.le_refl x) h1) h2)

/-- **The cover**: every point of Newman's rectangle has a rational centre within half the radius
  whose box lies in the wide zero-free rectangle. -/
theorem wide_cover (T X : Nat) {s : Cx} (hs : (nwR T X).In s) :
    (∀ z, Box (s.re.seq (32 * nmT (T + 1) + 31)) (s.im.seq (32 * nmT (T + 1) + 31))
      (mq 4 * rho (nmT (T + 1))) z → WRect (T + 1 + 1) (X + 1) z) ∧
    R.Le (norm (s + -ctr (s.re.seq (32 * nmT (T + 1) + 31)) (s.im.seq (32 * nmT (T + 1) + 31))))
      (R.ofQ (invSucc (16 * nmT (T + 1) + 15))) := by
  have hm := nmT_spec (T + 1)
  have ea := R.abs_sub_seq s.re (32 * nmT (T + 1) + 31)
  have eb := R.abs_sub_seq s.im (32 * nmT (T + 1) + 31)
  have him : R.Le (R.abs s.im) (R.ofQ (mq (T + 1))) :=
    R.abs_le_of_both hs.2.2 (R.le_trans (R.neg_le_neg hs.2.1) (R.le_of_eqv (RE.eqv []
      (e1 := .neg (.const (-mq (T + 1)))) (e2 := .const (mq (T + 1))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [neg_num, neg_den]; iring)))
  refine ⟨fun z hb => ⟨⟨?_, ?_⟩, R.le_trans (tri3' z.im s.im _) (R.le_trans (R.add_le_add
    (R.add_le_add hb.2 eb) him) (cover_im hm (nδ_le_one _)))⟩, ?_⟩
  · -- `z.re − 1 ≥ −δ`
    have hlo : R.Le (R.ofQ (1 + -(invSucc 1 * nδ (T + 1 + 1)))) s.re :=
      R.le_trans (R.ofQ_le (Q.add_neg_le (nwE_le T))) hs.1.1
    have c := cover_re (m := nmT (T + 1)) hm
    refine R.le_trans ?_ (R.add_le_add (lower_from z.re s.re (s.re.seq (32 * nmT (T + 1) + 31)))
      (R.le_refl (-R.ofQ 1)))
    refine R.le_trans ?_ (R.add_le_add (R.add_le_add (R.add_le_add hlo (R.neg_le_neg ea))
      (R.neg_le_neg hb.1)) (R.le_refl _))
    generalize mq 4 * rho (nmT (T + 1)) = w at c ⊢
    generalize invSucc (32 * nmT (T + 1) + 31) = e at c ⊢
    generalize nδ (T + 1 + 1) = d at c ⊢
    refine R.le_trans ?_ (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const 0) (.neg (.add (.add (.const w) (.const e)) (.const (invSucc 1 * d)))))
      (e2 := .add (.add (.add (.const (1 + -(invSucc 1 * d))) (.neg (.const e))) (.neg (.const w)))
        (.neg (.const 1))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
          mul_den, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
          show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
          show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)))
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-d))
      (e2 := .add (.const 0) (.neg (.const d))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
          show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring))
      (R.add_le_add (R.le_refl _) (R.neg_le_neg c))
  · -- `z.re ≤ X + 2`
    refine R.le_trans (upper_from z.re s.re (s.re.seq (32 * nmT (T + 1) + 31))) (R.le_trans
      (R.add_le_add (R.add_le_add hs.1.2 ea)
      hb.1) ?_)
    have c := cover_im (T := X + 1) hm (nδ_le_one _)
    exact R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .add (.add (.const (mq (X + 1))) (.const (invSucc (32 * nmT (T + 1) + 31))))
        (.const (mq 4 * rho (nmT (T + 1)))))
      (e2 := .add (.add (.const (mq 4 * rho (nmT (T + 1))))
        (.const (invSucc (32 * nmT (T + 1) + 31)))) (.const (mq (X + 1)))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, Int.natCast_mul]; iring)) c
  · change R.Le (R.abs (s.re + -R.ofQ (s.re.seq (32 * nmT (T + 1) + 31))) +
      R.abs (s.im + -R.ofQ (s.im.seq (32 * nmT (T + 1) + 31)))) _
    exact R.le_trans (R.add_le_add ea eb) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (invSucc (32 * nmT (T + 1) + 31)))
        (.const (invSucc (32 * nmT (T + 1) + 31))))
      (e2 := .const (invSucc (16 * nmT (T + 1) + 15))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, invSucc, Int.natCast_mul]
        first | iring | (push_cast; iring)))

/-! ## `g` made total -/

theorem lo_le_hi (T X : Nat) : Q.Le (1 + -nδ (T + 1 + 1)) (mq (X + 1 + 1)) :=
  Q.le_trans (Q.le_of_le_of_eqv (Q.add_neg_le (c := 1) (Q.le_trans (Q.le_of_eqv (Q.eqv_refl 0))
    (Q.le_trans (Q.mul_nonneg (invSucc_nonneg _) (nearRho_nonneg _ _)) (Q.le_refl _))))
    (by unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
      show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
      show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; decide))
    (one_le_mq (X := X + 1))

/-- Clamp into the wide rectangle. -/
def clampW (T X : Nat) (s : Cx) : Cx :=
  ⟨R.clampQ (1 + -nδ (T + 1 + 1)) (mq (X + 1 + 1)) s.re,
    R.clampQ (-mq (T + 1 + 1)) (mq (T + 1 + 1)) s.im⟩

theorem clampW_in (T X : Nat) (s : Cx) : WRect (T + 1 + 1) (X + 1) (clampW T X s) := by
  have hlo := R.clampQ_lo (1 + -nδ (T + 1 + 1)) (mq (X + 1 + 1)) s.re
  refine ⟨⟨R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-nδ (T + 1 + 1)))
    (e2 := .add (.const (1 + -nδ (T + 1 + 1))) (.neg (.const 1))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        Int.natCast_mul]; iring)) (R.add_le_add hlo (R.le_refl _)),
    R.clampQ_hi (lo_le_hi T X) s.re⟩, ?_⟩
  exact R.abs_le_of_both (R.clampQ_hi (Q.le_of_lt (neg_lt_mq (T + 1))) s.im)
    (R.le_trans (R.neg_le_neg (R.clampQ_lo _ _ s.im)) (R.le_of_eqv (RE.eqv []
      (e1 := .neg (.const (-mq (T + 1 + 1)))) (e2 := .const (mq (T + 1 + 1))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [neg_num, neg_den]; iring)))

theorem clampW_respects (T X : Nat) {a b : Cx} (h : Eqv a b) : Eqv (clampW T X a) (clampW T X b) :=
  ⟨R.clampQ_respects _ _ h.1, R.clampQ_respects _ _ h.2⟩

theorem R.neg_le_of_abs_le {x : R} {c : Q} (h : R.Le (R.abs x) (R.ofQ c)) : R.Le (R.ofQ (-c)) x :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-c)) (e2 := .neg (.const c))
    fun _ => Q.eqv_refl _)) (R.le_trans (R.neg_le_neg (R.le_trans (R.le_trans
      (R.le_abs_self' (-x)) (R.le_of_eqv (R.abs_neg_eqv x))) h)) (R.le_of_eqv (RE.eqv [x]
        (e1 := .neg (.neg (.var 0))) (e2 := .var 0) fun v => by qring)))

theorem clampW_eqv {T X : Nat} {s : Cx} (h : WRect (T + 1 + 1) (X + 1) s) :
    Eqv (clampW T X s) s :=
  ⟨R.clampQ_eqv (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (1 + -nδ (T + 1 + 1)))
      (e2 := .add (.const 1) (.const (-nδ (T + 1 + 1)))) fun _ => Q.eqv_refl _))
      (R.le_trans (R.add_le_add (R.le_refl _) h.1.1) (R.le_of_eqv (RE.eqv [s.re]
        (e1 := .add (.const 1) (.add (.var 0) (.neg (.const 1)))) (e2 := .var 0)
        fun v => by qring)))) h.1.2,
   R.clampQ_eqv (R.neg_le_of_abs_le h.2) (R.le_trans (R.le_abs_self' _) h.2)⟩

/-- The region of `Cx.nwR T X`. -/
abbrev nwReg (T X : Nat) : NReg := wReg (T + 1 + 1) (X + 1)

/-- **Newman's `g_θ(s−1)`, total**: `g_θ` at the clamped point. -/
def gTot (T X : Nat) (s : Cx) : Cx := rgTheta (nwReg T X) (clampW T X s) (clampW_in T X s)

theorem gTot_respects (T X : Nat) {a b : Cx} (h : Eqv a b) : Eqv (gTot T X a) (gTot T X b) :=
  rgTheta_respects _ (clampW_respects T X h) _ _

/-- **`gTot = g_θ`** on the wide rectangle. -/
theorem gTot_eq {T X : Nat} {s : Cx} (h : WRect (T + 1 + 1) (X + 1) s) :
    Eqv (gTot T X s) (rgTheta (nwReg T X) s h) :=
  rgTheta_respects _ (clampW_eqv h) _ _

theorem gTot_bd (T X : Nat) (s : Cx) :
    R.Le (norm (gTot T X s)) (R.ofQ (mq ((rQB (nwReg T X) + nRB + 1) * (2 * (1 + 1))))) :=
  rgTheta_bd _ _

/-- **`gTot = Φ(s)/s − 1/(s−1)`** on the wide rectangle with `Re s > 1`. -/
theorem gTot_phi {T X j0 : Nat} {s : Cx} (h : WRect (T + 1 + 1) (X + 1) s) (h0 : ZHalf j0 s) :
    Eqv (gTot T X s) (Phi j0 s h0 * inv s ⟨1, (nwReg T X).half s h⟩ +
      -pinv j0 s (pdom_of_zhalf h0)) :=
  eqv_trans (gTot_eq h) (rgTheta_eq _ h h0)

theorem small_le_w (m : Nat) : Q.Le (invSucc (16 * m + 15)) (mq 4 * rho m) :=
  Q.le_trans (invSucc_anti (show m ≤ 16 * m + 15 by omega)) (by
    unfold Q.Le mq rho ofInt invSucc; simp only [mul_num, mul_den]; push_cast; omega)

theorem nwR_in_wide {T X : Nat} {s : Cx} (hs : (nwR T X).In s) : WRect (T + 1 + 1) (X + 1) s :=
  (wide_cover T X hs).1 s ⟨R.le_trans (abs_re_le (s + -ctr (s.re.seq (32 * nmT (T + 1) + 31))
    (s.im.seq (32 * nmT (T + 1) + 31)))) (R.le_trans (wide_cover T X hs).2
    (R.ofQ_le (small_le_w _))), R.le_trans (abs_im_le (s + -ctr (s.re.seq (32 * nmT (T + 1) + 31))
    (s.im.seq (32 * nmT (T + 1) + 31)))) (R.le_trans (wide_cover T X hs).2
      (R.ofQ_le (small_le_w _)))⟩

/-! ## One modulus on the rectangle -/

/-- **Uniform continuity from a bounded derivative.** -/
theorem ucs_of_deriv {D : Cx → Prop} (hDe : ∀ {a b : Cx}, Eqv a b → D a → D b) {F : Cx → Cx}
    (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b)) {G : (z : Cx) → D z → Cx} {ω : Nat → Nat}
    {B' : Nat} (hF : HasDerivOnD D (fun z _ => F z) G ω)
    (hG : ∀ z hz, R.Le (norm (G z hz)) (R.ofQ (mq B'))) :
    UCS D F (fun k => ω 0 + (B' + 1) * (k + 1)) := by
  intro k z w hz hw h
  have h' : R.Le (norm (w + -z)) (R.ofQ (invSucc (ω 0 + (B' + 1) * (k + 1)))) :=
    R.le_of_eqv_of_le (norm_sub_comm _ _) h
  have d := hF 0 z (w + -z) hz (hDe (eqv_symm (cz_alg z w)) hw)
    (R.le_trans h' (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _))))
  have dl := diff_le_of_rem (hG z hz) d
  refine R.le_of_eqv_of_le (norm_sub_comm _ _) (R.le_of_eqv_of_le (norm_respects (add_respects
    (hFe (eqv_symm (cz_alg z w))) (eqv_refl _))) (R.le_trans dl (R.le_trans
      (R.mul_le_mul_ofQ (ofInt_nonneg _) (R.le_trans h' (R.ofQ_le (invSucc_anti
        (Nat.le_add_left _ _))))) ?_)))
  exact R.le_trans (R.le_of_eqv (RE.eqv []
    (e1 := .mul (.const (mq (B' + 1))) (.const (invSucc ((B' + 1) * (k + 1)))))
    (e2 := .const (ofInt ((B' + 1 : Nat) : Int) * invSucc ((B' + 1) * (k + 1))))
    fun _ => Q.eqv_refl _)) (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _)))

/-- The centre chosen for a point of Newman's rectangle. -/
def nwIdx (T X : Nat) (z : Cx) (hz : (nwR T X).In z) :
    RCtr (nwReg T X) (w := mq 4 * rho (nmT (T + 1))) :=
  ⟨(z.re.seq (32 * nmT (T + 1) + 31), z.im.seq (32 * nmT (T + 1) + 31)), (wide_cover T X hz).1⟩

theorem nwIdx_mem (T X : Nat) (z : Cx) (hz : (nwR T X).In z) :
    RDisk (nwReg T X) (m := nmT (T + 1)) (nwIdx T X z hz) z :=
  R.le_trans (wide_cover T X hz).2 (R.ofQ_le (invSucc_anti (by omega)))

theorem nwIdx_mem2 (T X : Nat) (z h : Cx) (hz : (nwR T X).In z)
    (hh : R.Le (norm h) (R.ofQ (invSucc (16 * nmT (T + 1) + 15)))) :
    RDisk (nwReg T X) (m := nmT (T + 1)) (nwIdx T X z hz) (z + h) :=
  R.le_of_eqv_of_le (norm_respects (sh_alg _ _ _)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add (wide_cover T X hz).2 hh) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (invSucc (16 * nmT (T + 1) + 15)))
        (.const (invSucc (16 * nmT (T + 1) + 15))))
      (e2 := .const (invSucc (8 * nmT (T + 1) + 7))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, invSucc,
          Int.natCast_mul]; first | iring | (push_cast; iring)))))

/-- **One derivative modulus for Newman's function on Newman's rectangle.** -/
theorem gTot_deriv (T X : Nat) :
    ∃ (G : (z : Cx) → (nwR T X).In z → Cx) (ω : Nat → Nat) (B' : Nat),
      HasDerivOnD (nwR T X).In (fun z _ => gTot T X z) G ω ∧
        ∀ z hz, R.Le (norm (G z hz)) (R.ofQ (mq B')) := by
  obtain ⟨Gf, ω, B, B', hf⟩ := rgTheta_fam (nwReg T X) (w4_nonneg (nmT (T + 1)))
    (m := nmT (T + 1)) (Q.le_refl _)
  refine ⟨fun z hz => Gf (nwIdx T X z hz) z (nwIdx_mem T X z hz),
    fun k => ω k + (16 * nmT (T + 1) + 15), B', ?_,
    fun z hz => (hf (nwIdx T X z hz)).2.2 z (nwIdx_mem T X z hz)⟩
  intro k z h hz hzh hh
  have hh1 := R.le_trans hh (R.ofQ_le (invSucc_anti (Nat.le_add_right (ω k) _)))
  have hh2 := R.le_trans hh (R.ofQ_le (invSucc_anti (Nat.le_add_left _ (ω k))))
  have r := (hf (nwIdx T X z hz)).1 k z h (nwIdx_mem T X z hz) (nwIdx_mem2 T X z h hz hh2) hh1
  have e1 : Eqv (gTot T X (z + h)) (rgTheta (nwReg T X) (z + h)
      (rnd8 (nwReg T X) (Q.le_refl _) (nwIdx T X z hz) (nwIdx_mem2 T X z h hz hh2))) :=
    gTot_eq (nwR_in_wide hzh)
  have e0 : Eqv (gTot T X z) (rgTheta (nwReg T X) z
      (rnd8 (nwReg T X) (Q.le_refl _) (nwIdx T X z hz) (nwIdx_mem T X z hz))) :=
    gTot_eq (nwR_in_wide hz)
  exact R.le_of_eqv_of_le (norm_respects (add_respects (add_respects e1 (neg_respects e0))
    (eqv_refl _))) r

/-- **`gTot` is uniformly continuous on Newman's rectangle.** -/
theorem gTot_ucs (T X : Nat) : ∃ ω, UCS (nwR T X).In (gTot T X) ω := by
  obtain ⟨G, ω, B', hd, hb⟩ := gTot_deriv T X
  exact ⟨_, ucs_of_deriv (fun h ha => Rct.In_respects h ha) (gTot_respects T X) hd hb⟩

/-! ## Contour integrals of Newman's function -/

/-- **Cauchy's theorem for Newman's function** on every rectangle inside Newman's rectangle. -/
theorem gTot_rect_cauchy (T X : Nat) {ω : Nat → Nat} (hF : UCS (nwR T X).In (gTot T X) ω)
    (r : Rct) (sub : ∀ z, r.In z → (nwR T X).In z) {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) :
    Eqv (rint (gTot T X) r (hF.mono sub) hM) (ofR (R.ofQ 0)) := by
  obtain ⟨G, ωd, B', hd, _⟩ := gTot_deriv T X
  exact rect_cauchy (gTot_respects T X) hF hd hM1 r sub hM

/-- **The Cauchy integral formula for Newman's function**: for a rational point `p` inside a
  rectangle `r` inside Newman's rectangle, `∮_{∂r} g(z)/(z − p) dz = 2πi g(p)`. -/
theorem gTot_cif (T X : Nat) {ω : Nat → Nat} (hF : UCS (nwR T X).In (gTot T X) ω)
    {px py : Q} {C B E0 M : Nat} (hM1 : 1 ≤ M) (hpx : Q.Le (Q.abs px) (mq C))
    (hpy : Q.Le (Q.abs py) (mq C)) (r : Rct) (sub : ∀ z, r.In z → (nwR T X).In z) (hM : r.Bd M)
    (hbox : ∀ z, r.In z → PBox px py B z)
    (hx1 : Q.Lt r.x1 (px + -invSucc E0)) (hx2 : Q.Lt (px + invSucc E0) r.x2)
    (hy1 : Q.Lt r.y1 (py + -invSucc E0)) (hy2 : Q.Lt (py + invSucc E0) r.y2)
    {ωH : Nat → Nat} (hH : UCS r.In (fun z => gTot T X z * kern px py (E0 + 1) z) ωH) :
    Eqv (rint (fun z => gTot T X z * kern px py (E0 + 1) z) r hH hM)
      (c2pi * gTot T X (ctr px py)) := by
  obtain ⟨G, ωd, B', hd, hb⟩ := gTot_deriv T X
  exact rect_cif (gTot_respects T X) hF hd (fun z _ => gTot_bd T X z) hb hM1 hpx hpy r sub hM
    hbox hx1 hx2 hy1 hy2 hH

end Cx

end TDLean.Constructive
