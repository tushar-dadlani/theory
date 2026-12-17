/-
  TDLean.Constructive.CxUQ -- **W374a: `Q = −ζ'/ζ − 1/(s−1)` on the contour rectangle of width `c/log T`**.

  The W300c construction (`Cx.zcR`, `Cx.qTot`, `Cx.zcover`, `Cx.zq_deriv`) redone on the Newman region
  `σ ≥ 1 − δ_U(T)` of W373 (`Cx.uReg`), whose width `δ_U ≍ 1/log T` replaces the `1/log⁹ T` of `Cx.zReg`:
  * `Cx.UPar`: the parameters (the degree bound `a, b` and the threshold `T₀`), `Cx.uR P T` the region;
  * `Cx.ucR`: the contour rectangle `[1 − δ/2, c] × [−(T+2), T+2]`, `δ = Cx.udT P T = δ_U(T+3)`;
  * `Cx.ucover`, `Cx.uq_deriv`, `Cx.uq_ucs`: the cover, one derivative modulus, uniform continuity.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxURegion
import TDLean.Constructive.CxZFQ
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **The parameters** of the region: the degree bound `a, b` and the threshold `T₀`. -/
structure UPar where
  a : Nat
  b : Nat
  T0 : Nat
  hdeg : ∀ S, bpD (S + 2) S ≤ a * blen (S + 2) + b
  hT0 : 6 ≤ T0
  hb0 : 2 * blen (4 * CcZ a b C0n) + 32 ≤ blen (T0 + 8)
  hbW : 2 * blen (4 * CcW a b C0n (Cbd 34 + 1)) + 32 ≤ blen (T0 + 8)

/-- The region `σ ≥ 1 − δ_U(T)`, `|t| ≤ T` as a Newman region. -/
abbrev uR (P : UPar) (T : Nat) : NReg := uReg P.a P.b P.T0 T P.hdeg P.hT0 P.hb0 P.hbW

theorem δU_nonneg (a b T0 T : Nat) : Q.Le 0 (δU a b T0 T) := Q.mul_nonneg (zδ_nonneg _) (invSucc_nonneg _)

/-- The width `δ` of the region at height `T+3`. -/
abbrev udT (P : UPar) (T : Nat) : Q := δU P.a P.b P.T0 (T + 3)

theorem udT_num (P : UPar) (T : Nat) : 1 ≤ (udT P T).num := by
  have := nδ_num 2
  show 1 ≤ (invSucc (4 * zXT (P.T0 + 2) + 3) * nδ 2 * invSucc (MmR16 P.a P.b (T + 3 + 1) + zA (T + 3))).num
  simp only [mul_num, invSucc]; omega

theorem udT_le_one (P : UPar) (T : Nat) : Q.Le (udT P T) 1 :=
  Q.le_trans (δU_le_z _ _ _ _) (Q.le_trans (zδ_le_eighth _) (by unfold Q.Le invSucc; decide))

/-- The disk index `m = 10 · den δ`. -/
def umT (P : UPar) (T : Nat) : Nat := 10 * (udT P T).den

theorem umT_spec (P : UPar) (T : Nat) : Q.Le (mq 10 * rho (umT P T)) (udT P T) := by
  have h1 := udT_num P T
  unfold umT rho
  generalize udT P T = d at h1 ⊢
  have h := Int.mul_le_mul_of_nonneg_right h1 (Int.natCast_nonneg d.den)
  unfold Q.Le; simp only [mul_num, mul_den, mq, ofInt, invSucc]; push_cast
  iring_nf at h ⊢
  omega

/-! ### The contour rectangle -/

theorem uhalf_nonneg (P : UPar) (T : Nat) : Q.Le 0 (invSucc 1 * udT P T) := Q.mul_nonneg (invSucc_nonneg 1) (δU_nonneg _ _ _ _)



/-- **The contour rectangle** `[1 − δ/2, c] × [−(T+2), T+2]`. -/
def ucR (P : UPar) (T j : Nat) : Rct :=
  ⟨1 + -(invSucc 1 * udT P T), cj j, -mq (T + 2), mq (T + 2),
    Q.lt_of_le_of_lt (one_sub_le _ (uhalf_nonneg P T)) (cj_gt j), neg_lt_mq (T + 1)⟩



theorem uhalf_le_one (P : UPar) (T : Nat) : Q.Le (invSucc 1 * udT P T) 1 :=
  Q.le_trans (Q.mul_le_mul (invSucc_nonneg 1) (invSucc_le_one 1) (δU_nonneg _ _ _ _) (udT_le_one P T)) (by decide)



theorem ucR_bd (P : UPar) (T j : Nat) : (ucR P T j).Bd (T + 4) :=
  ⟨pabsQ_le (zero_le_one_sub (uhalf_le_one P T)) (Q.le_trans (one_sub_le _ (uhalf_nonneg P T)) (one_le_mqT T)),
    absc (cj_gt j) (cj_le2 j) _ (by omega), absnegmq _ _ (by omega), absmq _ _ (by omega)⟩

/-! ### Clamping into the region -/

theorem ulo_le_hi (P : UPar) (T : Nat) : Q.Le (1 + -udT P T) (mq 3) :=
  Q.le_trans (one_sub_le _ (δU_nonneg _ _ _ _)) (by unfold Q.Le mq ofInt; decide)

def clampU (P : UPar) (T : Nat) (s : Cx) : Cx :=
  ⟨R.clampQ (1 + -udT P T) (mq 3) s.re, R.clampQ (-mq (T + 3)) (mq (T + 3)) s.im⟩

theorem clampU_in (P : UPar) (T : Nat) (s : Cx) : URg P.a P.b P.T0 (T + 3) (clampU P T s) := by
  refine ⟨⟨R.clampQ_lo _ _ s.re, R.clampQ_hi (ulo_le_hi P T) s.re⟩, ?_⟩
  exact R.abs_le_of_both (R.clampQ_hi (Q.le_of_lt (neg_lt_mq (T + 2))) s.im)
    (R.le_trans (R.neg_le_neg (R.clampQ_lo _ _ s.im)) (R.le_of_eqv (RE.eqv []
      (e1 := .neg (.const (-mq (T + 3)))) (e2 := .const (mq (T + 3))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [neg_num, neg_den]; iring)))

theorem clampU_respects (P : UPar) (T : Nat) {a b : Cx} (h : Eqv a b) : Eqv (clampU P T a) (clampU P T b) :=
  ⟨R.clampQ_respects _ _ h.1, R.clampQ_respects _ _ h.2⟩

theorem clampU_eqv {P : UPar} {T : Nat} {s : Cx} (h : URg P.a P.b P.T0 (T + 3) s) : Eqv (clampU P T s) s :=
  ⟨R.clampQ_eqv h.1.1 h.1.2, R.clampQ_eqv (R.neg_le_of_abs_le h.2) (R.le_trans (R.le_abs_self' _) h.2)⟩

/-- **`Q`, total**: `Q` at the clamped point. -/
def qTotU (P : UPar) (T : Nat) (s : Cx) : Cx := rQ (uR P (T + 3)) (clampU P T s) (clampU_in P T s)

theorem qTotU_respects (P : UPar) (T : Nat) {a b : Cx} (h : Eqv a b) : Eqv (qTotU P T a) (qTotU P T b) :=
  rQ_respects _ (clampU_respects P T h) _ _

theorem qTotU_eq {P : UPar} {T : Nat} {s : Cx} (h : URg P.a P.b P.T0 (T + 3) s) : Eqv (qTotU P T s) (rQ (uR P (T + 3)) s h) :=
  rQ_respects _ (clampU_eqv h) _ _

/-- The contour rectangle lies in the region. -/
theorem ucR_in {P : UPar} {T j : Nat} {s : Cx} (hs : (ucR P T j).In s) : URg P.a P.b P.T0 (T + 3) s := by
  refine ⟨⟨R.le_trans (R.ofQ_le ?_) hs.1.1, R.le_trans hs.1.2 (R.ofQ_le (Q.le_trans (cj_le2 j)
    (by unfold Q.Le mq ofInt; decide)))⟩, ?_⟩
  · have h := Q.mul_le_mul (invSucc_nonneg 1) (invSucc_le_one 1) (δU_nonneg _ _ _ _) (Q.le_refl (udT P T))
    refine Q.add_le_add (Q.le_refl 1) (zqneg_le (Q.le_trans h (Q.le_of_eqv ?_)))
    unfold Q.Eqv; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
    push_cast; iring
  · exact R.le_trans (R.abs_le_of_both hs.2.2 (R.le_trans (R.neg_le_neg hs.2.1) (R.le_of_eqv (RE.eqv []
      (e1 := .neg (.const (-mq (T + 2)))) (e2 := .const (mq (T + 2))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [neg_num, neg_den]; iring))))
      (R.ofQ_le (ofInt_le (Int.ofNat_le.2 (by omega))))

/-! ### The cover -/



/-- **The cover**: a rational centre within half a disk radius, whose box lies in the region. -/
theorem ucover (P : UPar) (T j : Nat) {s : Cx} (hs : (ucR P T j).In s) :
    (∀ z, Box (s.re.seq (32 * umT P T + 31)) (s.im.seq (32 * umT P T + 31)) (mq 4 * rho (umT P T)) z → URg P.a P.b P.T0 (T + 3) z) ∧
    R.Le (norm (s + -ctr (s.re.seq (32 * umT P T + 31)) (s.im.seq (32 * umT P T + 31))))
      (R.ofQ (invSucc (16 * umT P T + 15))) := by
  have hm := umT_spec P T
  have ea := R.abs_sub_seq s.re (32 * umT P T + 31)
  have eb := R.abs_sub_seq s.im (32 * umT P T + 31)
  have him : R.Le (R.abs s.im) (R.ofQ (mq (T + 2))) :=
    R.abs_le_of_both hs.2.2 (R.le_trans (R.neg_le_neg hs.2.1) (R.le_of_eqv (RE.eqv []
      (e1 := .neg (.const (-mq (T + 2)))) (e2 := .const (mq (T + 2))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [neg_num, neg_den]; iring)))
  refine ⟨fun z hb => ⟨⟨cover_lo _ s.re z.re (udT P T) _ _ hs.1.1 (cover_re hm) ea hb.1, ?_⟩,
    R.le_trans (tri3' z.im s.im _) (R.le_trans (R.add_le_add (R.add_le_add hb.2 eb) him)
      (cover_im hm (udT_le_one P T)))⟩, ?_⟩
  · refine R.le_trans (upper_from z.re s.re (s.re.seq (32 * umT P T + 31))) (R.le_trans
      (R.add_le_add (R.add_le_add (R.le_trans hs.1.2 (R.ofQ_le (cj_le2 j))) ea) hb.1) ?_)
    have c := cover_im (T := 2) hm (udT_le_one P T)
    exact R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .add (.add (.const 2) (.const (invSucc (32 * umT P T + 31)))) (.const (mq 4 * rho (umT P T))))
      (e2 := .add (.add (.const (mq 4 * rho (umT P T))) (.const (invSucc (32 * umT P T + 31)))) (.const (mq 2)))
      fun v => by qrzf)) c
  · change R.Le (R.abs (s.re + -R.ofQ (s.re.seq (32 * umT P T + 31))) +
      R.abs (s.im + -R.ofQ (s.im.seq (32 * umT P T + 31)))) _
    exact R.le_trans (R.add_le_add ea eb) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (invSucc (32 * umT P T + 31))) (.const (invSucc (32 * umT P T + 31))))
      (e2 := .const (invSucc (16 * umT P T + 15))) fun v => by qrzf))

/-! ### One modulus on the rectangle -/

def uIdx (P : UPar) (T j : Nat) (z : Cx) (hz : (ucR P T j).In z) : RCtr (uR P (T + 3)) (w := mq 4 * rho (umT P T)) :=
  ⟨(z.re.seq (32 * umT P T + 31), z.im.seq (32 * umT P T + 31)), (ucover P T j hz).1⟩

theorem uIdx_mem (P : UPar) (T j : Nat) (z : Cx) (hz : (ucR P T j).In z) :
    RDisk (uR P (T + 3)) (m := umT P T) (uIdx P T j z hz) z :=
  R.le_trans (ucover P T j hz).2 (R.ofQ_le (invSucc_anti (by omega)))

theorem uIdx_mem2 (P : UPar) (T j : Nat) (z h : Cx) (hz : (ucR P T j).In z)
    (hh : R.Le (norm h) (R.ofQ (invSucc (16 * umT P T + 15)))) :
    RDisk (uR P (T + 3)) (m := umT P T) (uIdx P T j z hz) (z + h) :=
  R.le_of_eqv_of_le (norm_respects (sh_alg _ _ _)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add (ucover P T j hz).2 hh) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (invSucc (16 * umT P T + 15))) (.const (invSucc (16 * umT P T + 15))))
      (e2 := .const (invSucc (8 * umT P T + 7))) fun v => by qrzf))))

/-- **One derivative modulus for `Q` on the contour rectangle.** -/
theorem uq_deriv (P : UPar) (T j : Nat) :
    ∃ (G : (z : Cx) → (ucR P T j).In z → Cx) (ω : Nat → Nat) (B' : Nat),
      HasDerivOnD (ucR P T j).In (fun z _ => qTotU P T z) G ω ∧ ∀ z hz, R.Le (norm (G z hz)) (R.ofQ (mq B')) := by
  obtain ⟨Gf, ω, B, B', hf⟩ := fam_rQ (uR P (T + 3)) (w4_nonneg (umT P T)) (m := umT P T) (Q.le_refl _)
  refine ⟨fun z hz => Gf (uIdx P T j z hz) z (uIdx_mem P T j z hz),
    fun k => ω k + (16 * umT P T + 15), B', ?_,
    fun z hz => (hf (uIdx P T j z hz)).2.2 z (uIdx_mem P T j z hz)⟩
  intro k z h hz hzh hh
  have hh1 := R.le_trans hh (R.ofQ_le (invSucc_anti (Nat.le_add_right (ω k) _)))
  have hh2 := R.le_trans hh (R.ofQ_le (invSucc_anti (Nat.le_add_left _ (ω k))))
  have r := (hf (uIdx P T j z hz)).1 k z h (uIdx_mem P T j z hz) (uIdx_mem2 P T j z h hz hh2) hh1
  have e1 : Eqv (qTotU P T (z + h)) (rQ (uR P (T + 3)) (z + h)
      (rnd8 (uR P (T + 3)) (Q.le_refl _) (uIdx P T j z hz) (uIdx_mem2 P T j z h hz hh2))) :=
    qTotU_eq (ucR_in hzh)
  have e0 : Eqv (qTotU P T z) (rQ (uR P (T + 3)) z
      (rnd8 (uR P (T + 3)) (Q.le_refl _) (uIdx P T j z hz) (uIdx_mem P T j z hz))) :=
    qTotU_eq (ucR_in hz)
  exact R.le_of_eqv_of_le (norm_respects (add_respects (add_respects e1 (neg_respects e0))
    (eqv_refl _))) r

theorem uq_ucs (P : UPar) (T j : Nat) : ∃ ω, UCS (ucR P T j).In (qTotU P T) ω := by
  obtain ⟨G, ω, B', hd, hb⟩ := uq_deriv P T j
  exact ⟨_, ucs_of_deriv (fun h ha => Rct.In_respects h ha) (qTotU_respects P T) hd hb⟩

end Cx

end TDLean.Constructive
