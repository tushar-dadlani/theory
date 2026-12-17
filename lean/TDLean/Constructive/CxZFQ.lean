/-
  TDLean.Constructive.CxZFQ -- **W300c: `Q = −ζ'/ζ − 1/(s−1)` on the contour rectangle, with one modulus**.

  The contour rectangle `[1 − δ/2, c] × [−(T+2), T+2]` (`Cx.zcR`, `δ = Cx.zdT T`, `c = 1 + 1/(j+1)`) lies inside the
  log⁹ region `[1 − δ, 3] × [−(T+3), T+3]` of `Cx.zReg (T+3)`. With `Q` made total by clamping into the region
  (`Cx.qTot`):
  * `Cx.zcover`: every point of the rectangle has a rational centre within half a disk radius whose box lies
    in the region (as for Newman's rectangle, `Cx.wide_cover`);
  * `Cx.zq_deriv`, `Cx.zq_ucs`: one derivative modulus and uniform continuity on the rectangle
    (from `Cx.fam_rQ`), the hypotheses of Cauchy's theorem and formula;
  * `Cx.rQ_Lam`: `Q + 1/(s−1) = L(s) = Σ Λ(n) n^{−s}` on `Re s > 1`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZFReg
import TDLean.Constructive.CxPsi1C
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The width `δ` of the region at height `T+3`. -/
abbrev zdT (T : Nat) : Q := zδ (T + 3)

theorem zdT_num (T : Nat) : 1 ≤ (zdT T).num := by
  have := nδ_num 2
  show 1 ≤ (invSucc (4 * zXT (T + 3) + 3) * nδ 2).num
  simp only [mul_num, invSucc]; omega

theorem zdT_le_one (T : Nat) : Q.Le (zdT T) 1 := Q.le_trans (zδ_le_eighth _) (by unfold Q.Le invSucc; decide)

/-- The disk index `m = 10 · den δ`. -/
def zmT (T : Nat) : Nat := 10 * (zdT T).den

theorem zmT_spec (T : Nat) : Q.Le (mq 10 * rho (zmT T)) (zdT T) := by
  have h1 := zdT_num T
  unfold zmT rho
  generalize zdT T = d at h1 ⊢
  have h := Int.mul_le_mul_of_nonneg_right h1 (Int.natCast_nonneg d.den)
  unfold Q.Le; simp only [mul_num, mul_den, mq, ofInt, invSucc]; push_cast
  iring_nf at h ⊢
  omega

/-! ### The contour rectangle -/

theorem half_nonneg (T : Nat) : Q.Le 0 (invSucc 1 * zdT T) := Q.mul_nonneg (invSucc_nonneg 1) (zδ_nonneg _)

theorem one_sub_le (x : Q) (h : Q.Le 0 x) : Q.Le (1 + -x) 1 := by
  unfold Q.Le at *; simp only [add_num, add_den, neg_num, neg_den, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at *
  push_cast at *; omega

/-- **The contour rectangle** `[1 − δ/2, c] × [−(T+2), T+2]`. -/
def zcR (T j : Nat) : Rct :=
  ⟨1 + -(invSucc 1 * zdT T), cj j, -mq (T + 2), mq (T + 2),
    Q.lt_of_le_of_lt (one_sub_le _ (half_nonneg T)) (cj_gt j), neg_lt_mq (T + 1)⟩

theorem zero_le_one_sub {x : Q} (h : Q.Le x 1) : Q.Le 0 (1 + -x) := by
  unfold Q.Le at *; simp only [add_num, add_den, neg_num, neg_den, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at *
  push_cast at *; omega

theorem half_le_one (T : Nat) : Q.Le (invSucc 1 * zdT T) 1 :=
  Q.le_trans (Q.mul_le_mul (invSucc_nonneg 1) (invSucc_le_one 1) (zδ_nonneg _) (zdT_le_one T)) (by decide)

theorem one_le_mqT (T : Nat) : Q.Le 1 (mq (T + 4)) := by
  unfold Q.Le mq ofInt; simp only [show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega

theorem zcR_bd (T j : Nat) : (zcR T j).Bd (T + 4) :=
  ⟨pabsQ_le (zero_le_one_sub (half_le_one T)) (Q.le_trans (one_sub_le _ (half_nonneg T)) (one_le_mqT T)),
    absc (cj_gt j) (cj_le2 j) _ (by omega), absnegmq _ _ (by omega), absmq _ _ (by omega)⟩

/-! ### Clamping into the region -/

theorem zlo_le_hi (T : Nat) : Q.Le (1 + -zdT T) (mq 3) :=
  Q.le_trans (one_sub_le _ (zδ_nonneg _)) (by unfold Q.Le mq ofInt; decide)

def clampZ (T : Nat) (s : Cx) : Cx :=
  ⟨R.clampQ (1 + -zdT T) (mq 3) s.re, R.clampQ (-mq (T + 3)) (mq (T + 3)) s.im⟩

theorem clampZ_in (T : Nat) (s : Cx) : ZRg (T + 3) (clampZ T s) := by
  refine ⟨⟨R.clampQ_lo _ _ s.re, R.clampQ_hi (zlo_le_hi T) s.re⟩, ?_⟩
  exact R.abs_le_of_both (R.clampQ_hi (Q.le_of_lt (neg_lt_mq (T + 2))) s.im)
    (R.le_trans (R.neg_le_neg (R.clampQ_lo _ _ s.im)) (R.le_of_eqv (RE.eqv []
      (e1 := .neg (.const (-mq (T + 3)))) (e2 := .const (mq (T + 3))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [neg_num, neg_den]; iring)))

theorem clampZ_respects (T : Nat) {a b : Cx} (h : Eqv a b) : Eqv (clampZ T a) (clampZ T b) :=
  ⟨R.clampQ_respects _ _ h.1, R.clampQ_respects _ _ h.2⟩

theorem clampZ_eqv {T : Nat} {s : Cx} (h : ZRg (T + 3) s) : Eqv (clampZ T s) s :=
  ⟨R.clampQ_eqv h.1.1 h.1.2, R.clampQ_eqv (R.neg_le_of_abs_le h.2) (R.le_trans (R.le_abs_self' _) h.2)⟩

/-- **`Q`, total**: `Q` at the clamped point. -/
def qTot (T : Nat) (s : Cx) : Cx := rQ (zReg (T + 3)) (clampZ T s) (clampZ_in T s)

theorem qTot_respects (T : Nat) {a b : Cx} (h : Eqv a b) : Eqv (qTot T a) (qTot T b) :=
  rQ_respects _ (clampZ_respects T h) _ _

theorem qTot_eq {T : Nat} {s : Cx} (h : ZRg (T + 3) s) : Eqv (qTot T s) (rQ (zReg (T + 3)) s h) :=
  rQ_respects _ (clampZ_eqv h) _ _

/-- The contour rectangle lies in the region. -/
theorem zcR_in {T j : Nat} {s : Cx} (hs : (zcR T j).In s) : ZRg (T + 3) s := by
  refine ⟨⟨R.le_trans (R.ofQ_le ?_) hs.1.1, R.le_trans hs.1.2 (R.ofQ_le (Q.le_trans (cj_le2 j)
    (by unfold Q.Le mq ofInt; decide)))⟩, ?_⟩
  · have h := Q.mul_le_mul (invSucc_nonneg 1) (invSucc_le_one 1) (zδ_nonneg (T + 3)) (Q.le_refl (zdT T))
    refine Q.add_le_add (Q.le_refl 1) (zqneg_le (Q.le_trans h (Q.le_of_eqv ?_)))
    unfold Q.Eqv; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
    push_cast; iring
  · exact R.le_trans (R.abs_le_of_both hs.2.2 (R.le_trans (R.neg_le_neg hs.2.1) (R.le_of_eqv (RE.eqv []
      (e1 := .neg (.const (-mq (T + 2)))) (e2 := .const (mq (T + 2))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [neg_num, neg_den]; iring))))
      (R.ofQ_le (ofInt_le (Int.ofNat_le.2 (by omega))))

/-! ### The cover -/

theorem cover_lo (x s z : R) (d w e : Q) (hlo : R.Le (R.ofQ (1 + -(invSucc 1 * d))) s)
    (c : R.Le (R.ofQ w + R.ofQ e + R.ofQ (invSucc 1 * d)) (R.ofQ d))
    (ea : R.Le (R.abs (s + -x)) (R.ofQ e)) (hb : R.Le (R.abs (z + -x)) (R.ofQ w)) :
    R.Le (R.ofQ (1 + -d)) z := by
  refine R.le_trans ?_ (R.le_trans (R.add_le_add (R.add_le_add hlo (R.neg_le_neg ea)) (R.neg_le_neg hb))
    (lower_from' z s x))
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (1 + -d))
    (e2 := .add (.const 1) (.neg (.const d))) fun v => by qrzf)) (R.le_trans (R.add_le_add (R.le_refl _)
      (R.neg_le_neg c)) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .add (.const 1) (.neg (.add (.add (.const w) (.const e)) (.const (invSucc 1 * d)))))
    (e2 := .add (.add (.const (1 + -(invSucc 1 * d))) (.neg (.const e))) (.neg (.const w))) fun v => by qrzf
where
  lower_from' (a x0 : R) (q : R) : R.Le (x0 + -R.abs (x0 + -q) + -R.abs (a + -q)) a := by
    have h1 := R.le_abs_self' (x0 + -q)
    have h2 := R.le_trans (R.le_abs_self' (-(a + -q))) (R.le_of_eqv (R.abs_neg_eqv _))
    refine R.le_trans (R.add_le_add (R.add_le_add (R.le_refl _) (R.neg_le_neg h1)) (R.neg_le_neg h2)) (R.le_of_eqv ?_)
    exact RE.eqv [a, x0, q] (e1 := .add (.add (.var 1) (.neg (.add (.var 1) (.neg (.var 2)))))
      (.neg (.neg (.add (.var 0) (.neg (.var 2)))))) (e2 := .var 0) fun v => by qr2

/-- **The cover**: a rational centre within half a disk radius, whose box lies in the region. -/
theorem zcover (T j : Nat) {s : Cx} (hs : (zcR T j).In s) :
    (∀ z, Box (s.re.seq (32 * zmT T + 31)) (s.im.seq (32 * zmT T + 31)) (mq 4 * rho (zmT T)) z → ZRg (T + 3) z) ∧
    R.Le (norm (s + -ctr (s.re.seq (32 * zmT T + 31)) (s.im.seq (32 * zmT T + 31))))
      (R.ofQ (invSucc (16 * zmT T + 15))) := by
  have hm := zmT_spec T
  have ea := R.abs_sub_seq s.re (32 * zmT T + 31)
  have eb := R.abs_sub_seq s.im (32 * zmT T + 31)
  have him : R.Le (R.abs s.im) (R.ofQ (mq (T + 2))) :=
    R.abs_le_of_both hs.2.2 (R.le_trans (R.neg_le_neg hs.2.1) (R.le_of_eqv (RE.eqv []
      (e1 := .neg (.const (-mq (T + 2)))) (e2 := .const (mq (T + 2))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [neg_num, neg_den]; iring)))
  refine ⟨fun z hb => ⟨⟨cover_lo _ s.re z.re (zdT T) _ _ hs.1.1 (cover_re hm) ea hb.1, ?_⟩,
    R.le_trans (tri3' z.im s.im _) (R.le_trans (R.add_le_add (R.add_le_add hb.2 eb) him)
      (cover_im hm (zdT_le_one T)))⟩, ?_⟩
  · refine R.le_trans (upper_from z.re s.re (s.re.seq (32 * zmT T + 31))) (R.le_trans
      (R.add_le_add (R.add_le_add (R.le_trans hs.1.2 (R.ofQ_le (cj_le2 j))) ea) hb.1) ?_)
    have c := cover_im (T := 2) hm (zdT_le_one T)
    exact R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .add (.add (.const 2) (.const (invSucc (32 * zmT T + 31)))) (.const (mq 4 * rho (zmT T))))
      (e2 := .add (.add (.const (mq 4 * rho (zmT T))) (.const (invSucc (32 * zmT T + 31)))) (.const (mq 2)))
      fun v => by qrzf)) c
  · change R.Le (R.abs (s.re + -R.ofQ (s.re.seq (32 * zmT T + 31))) +
      R.abs (s.im + -R.ofQ (s.im.seq (32 * zmT T + 31)))) _
    exact R.le_trans (R.add_le_add ea eb) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (invSucc (32 * zmT T + 31))) (.const (invSucc (32 * zmT T + 31))))
      (e2 := .const (invSucc (16 * zmT T + 15))) fun v => by qrzf))

/-! ### One modulus on the rectangle -/

def zIdx (T j : Nat) (z : Cx) (hz : (zcR T j).In z) : RCtr (zReg (T + 3)) (w := mq 4 * rho (zmT T)) :=
  ⟨(z.re.seq (32 * zmT T + 31), z.im.seq (32 * zmT T + 31)), (zcover T j hz).1⟩

theorem zIdx_mem (T j : Nat) (z : Cx) (hz : (zcR T j).In z) :
    RDisk (zReg (T + 3)) (m := zmT T) (zIdx T j z hz) z :=
  R.le_trans (zcover T j hz).2 (R.ofQ_le (invSucc_anti (by omega)))

theorem zIdx_mem2 (T j : Nat) (z h : Cx) (hz : (zcR T j).In z)
    (hh : R.Le (norm h) (R.ofQ (invSucc (16 * zmT T + 15)))) :
    RDisk (zReg (T + 3)) (m := zmT T) (zIdx T j z hz) (z + h) :=
  R.le_of_eqv_of_le (norm_respects (sh_alg _ _ _)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add (zcover T j hz).2 hh) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (invSucc (16 * zmT T + 15))) (.const (invSucc (16 * zmT T + 15))))
      (e2 := .const (invSucc (8 * zmT T + 7))) fun v => by qrzf))))

/-- **One derivative modulus for `Q` on the contour rectangle.** -/
theorem zq_deriv (T j : Nat) :
    ∃ (G : (z : Cx) → (zcR T j).In z → Cx) (ω : Nat → Nat) (B' : Nat),
      HasDerivOnD (zcR T j).In (fun z _ => qTot T z) G ω ∧ ∀ z hz, R.Le (norm (G z hz)) (R.ofQ (mq B')) := by
  obtain ⟨Gf, ω, B, B', hf⟩ := fam_rQ (zReg (T + 3)) (w4_nonneg (zmT T)) (m := zmT T) (Q.le_refl _)
  refine ⟨fun z hz => Gf (zIdx T j z hz) z (zIdx_mem T j z hz),
    fun k => ω k + (16 * zmT T + 15), B', ?_,
    fun z hz => (hf (zIdx T j z hz)).2.2 z (zIdx_mem T j z hz)⟩
  intro k z h hz hzh hh
  have hh1 := R.le_trans hh (R.ofQ_le (invSucc_anti (Nat.le_add_right (ω k) _)))
  have hh2 := R.le_trans hh (R.ofQ_le (invSucc_anti (Nat.le_add_left _ (ω k))))
  have r := (hf (zIdx T j z hz)).1 k z h (zIdx_mem T j z hz) (zIdx_mem2 T j z h hz hh2) hh1
  have e1 : Eqv (qTot T (z + h)) (rQ (zReg (T + 3)) (z + h)
      (rnd8 (zReg (T + 3)) (Q.le_refl _) (zIdx T j z hz) (zIdx_mem2 T j z h hz hh2))) :=
    qTot_eq (zcR_in hzh)
  have e0 : Eqv (qTot T z) (rQ (zReg (T + 3)) z
      (rnd8 (zReg (T + 3)) (Q.le_refl _) (zIdx T j z hz) (zIdx_mem T j z hz))) :=
    qTot_eq (zcR_in hz)
  exact R.le_of_eqv_of_le (norm_respects (add_respects (add_respects e1 (neg_respects e0))
    (eqv_refl _))) r

theorem zq_ucs (T j : Nat) : ∃ ω, UCS (zcR T j).In (qTot T) ω := by
  obtain ⟨G, ω, B', hd, hb⟩ := zq_deriv T j
  exact ⟨_, ucs_of_deriv (fun h ha => Rct.In_respects h ha) (qTot_respects T) hd hb⟩

end Cx

end TDLean.Constructive
