/-
  TDLean.Constructive.CxEllLink -- **C3-4, the analytic link: `D ≡ 0` off the lattice `ℤ[i]`**
  (step C6), choice-free.

  * `D(z + 1) = −D(z)`, `D(z + i) = K·D(z)`, `D(−z) = D(z)`, so the vanishing set of `D` (`Cx.Zr`) is
    invariant under the lattice (`Cx.Zr_shift`);
  * C5 (`Cx.lnkD_zero_rat`) gives `D = 0` at the rational points of the open period square, hence at every
    rational point with odd numerators over even denominators, in particular at the approximants
    `p_N(z)` (`Cx.lnkPt`, `Cx.Zr_pt`), which converge to `z`;
  * `D` is uniformly continuous on `LAB k B` (`Cx.lnkDM_uc`), so **`D(z) = 0` for every `z` off the
    lattice** (`Cx.lnkD_zero`), i.e. **the link**
      `θ₁(πz)(H_s(z) − 2πi·Im z) = π·θ₁′(πz)`   (`Cx.ell_link`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEllLinkV
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Rational approximants with non-integer coordinates -/

/-- `(2aL' + 1)/(2bL')` for `a/b`, `L' = L + 1`: an odd numerator over an even denominator. -/
def lnkAp (a : Q) (L : Nat) : Q :=
  ⟨2 * a.num * ((L : Int) + 1) + 1, 2 * a.den * (L + 1), Nat.mul_pos (Nat.mul_pos (by decide) a.den_pos) (Nat.succ_pos L)⟩

theorem lnkAp_close (a : Q) (L : Nat) : Q.Le (Q.abs (a - lnkAp a L)) (invSucc L) := by
  have hd := a.den_pos
  have e : a.num * ((2 * a.den * (L + 1) : Nat) : Int) + -(2 * a.num * ((L : Int) + 1) + 1) * (a.den : Int) = -(a.den : Int) := by
    push_cast; iring
  unfold Q.Le Q.abs lnkAp invSucc
  show (((a.num * ((2 * a.den * (L + 1) : Nat) : Int) + -(2 * a.num * ((L : Int) + 1) + 1) * (a.den : Int)).natAbs : Nat) : Int) * ((L + 1 : Nat) : Int) ≤ 1 * ((a.den * (2 * a.den * (L + 1)) : Nat) : Int)
  rw [e]
  have k1 : ((a.den : Int) * 1) ≤ (a.den : Int) * ((2 * a.den : Nat) : Int) := Int.mul_le_mul_of_nonneg_left (by push_cast; omega) (by omega)
  have k2 := Int.mul_le_mul_of_nonneg_right k1 (show (0 : Int) ≤ ((L + 1 : Nat) : Int) by omega)
  rw [Int.natAbs_neg, Int.natAbs_natCast]; clear e
  push_cast at k2 ⊢; iring_nf; iring_nf at k2; omega

theorem lnk_split_gen (N : Int) (Dn : Nat) (hp : 0 < Dn) (h0 : N % (Dn : Int) ≠ 0) :
    ∃ m : Int, ∃ q : Q, Q.Lt 0 q ∧ Q.Lt q 1 ∧ Q.Eqv ⟨N, Dn, hp⟩ (ofInt m + q) := by
  have hD : (0 : Int) < (Dn : Int) := by omega
  have h1 := Int.emod_nonneg N (Int.ne_of_gt hD)
  have h2 := Int.emod_lt_of_pos N hD
  have h3 := Int.mul_ediv_add_emod N (Dn : Int)
  refine ⟨N / (Dn : Int), ⟨N % (Dn : Int), Dn, hp⟩, ?_, ?_, ?_⟩
  · unfold Q.Lt; show (0 : Int) * (Dn : Int) < N % (Dn : Int) * ((1 : Nat) : Int); omega
  · unfold Q.Lt; show N % (Dn : Int) * ((1 : Nat) : Int) < 1 * (Dn : Int); omega
  · unfold Q.Eqv; simp only [add_num, add_den, ofInt]
    generalize N / (Dn : Int) = m at h3 ⊢
    generalize N % (Dn : Int) = r at h3 ⊢
    subst h3; push_cast; iring

theorem lnk_odd (x y : Int) (h : 2 * x = 2 * y + 1) : False := by omega

/-- The approximant is an integer plus a rational in `(0, 1)`. -/
theorem lnkAp_split (a : Q) (L : Nat) :
    ∃ m : Int, ∃ q : Q, Q.Lt 0 q ∧ Q.Lt q 1 ∧ Q.Eqv (lnkAp a L) (ofInt m + q) := by
  refine lnk_split_gen _ _ _ fun h0 => ?_
  have h3 := Int.mul_ediv_add_emod (2 * a.num * ((L : Int) + 1) + 1) ((2 * a.den * (L + 1) : Nat) : Int)
  rw [h0, Int.add_zero] at h3
  generalize (2 * a.num * ((L : Int) + 1) + 1) / ((2 * a.den * (L + 1) : Nat) : Int) = m at h3
  push_cast at h3
  exact lnk_odd ((a.den : Int) * ((L : Int) + 1) * m) (a.num * ((L : Int) + 1))
    (by rw [← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc, h3])

/-! ## Lattice translations -/

theorem lnk_qadd (x y : Int) : R.Eqv (R.ofQ (ofInt x) + R.ofQ (ofInt y)) (R.ofQ (ofInt (x + y))) :=
  R.eqv_trans R.ofQ_add (R.ofQ_eqv (ofInt_add x y))

theorem lnk_lgm3 (z : Cx) {m n a b c d : Int} (h1 : m + a = c) (h2 : n + b = d) :
    Eqv (z + lgm m n + lgm a b) (z + lgm c d) := by
  subst h1; subst h2
  refine ⟨?_, ?_⟩
  · show R.Eqv (z.re + R.ofQ (ofInt m) + R.ofQ (ofInt a)) (z.re + R.ofQ (ofInt (m + a)))
    exact R.eqv_trans (RE.eqv [z.re, R.ofQ (ofInt m), R.ofQ (ofInt a)] (e1 := .add (.add (.var 0) (.var 1)) (.var 2))
      (e2 := .add (.var 0) (.add (.var 1) (.var 2))) fun v => by qrell) (R.add_respects (R.eqv_refl _) (lnk_qadd m a))
  · show R.Eqv (z.im + R.ofQ (ofInt n) + R.ofQ (ofInt b)) (z.im + R.ofQ (ofInt (n + b)))
    exact R.eqv_trans (RE.eqv [z.im, R.ofQ (ofInt n), R.ofQ (ofInt b)] (e1 := .add (.add (.var 0) (.var 1)) (.var 2))
      (e2 := .add (.var 0) (.add (.var 1) (.var 2))) fun v => by qrell) (R.add_respects (R.eqv_refl _) (lnk_qadd n b))

theorem lnk_qneg (x : Int) : R.Eqv (R.ofQ (ofInt (-x))) (-R.ofQ (ofInt x)) :=
  R.eqv_trans (R.ofQ_eqv (by unfold Q.Eqv; simp only [neg_num, neg_den, ofInt]))
    (RE.eqv [] (e1 := .const (-ofInt x)) (e2 := .neg (.const (ofInt x))) fun v => Q.eqv_refl _)

theorem lnk_lgm_neg (z : Cx) {a b c d : Int} (h1 : -a = c) (h2 : -b = d) :
    Eqv (-z + lgm a b) (-(z + lgm c d)) := by
  subst h1; subst h2
  refine ⟨?_, ?_⟩
  · show R.Eqv (-z.re + R.ofQ (ofInt a)) (-(z.re + R.ofQ (ofInt (-a))))
    exact R.eqv_trans (RE.eqv [z.re, R.ofQ (ofInt a)] (e1 := .add (.neg (.var 0)) (.var 1))
      (e2 := .neg (.add (.var 0) (.neg (.var 1)))) fun v => by qrell)
      (R.neg_respects (R.add_respects (R.eqv_refl _) (R.eqv_symm (lnk_qneg a))))
  · show R.Eqv (-z.im + R.ofQ (ofInt b)) (-(z.im + R.ofQ (ofInt (-b))))
    exact R.eqv_trans (RE.eqv [z.im, R.ofQ (ofInt b)] (e1 := .add (.neg (.var 0)) (.var 1))
      (e2 := .neg (.add (.var 0) (.neg (.var 1)))) fun v => by qrell)
      (R.neg_respects (R.add_respects (R.eqv_refl _) (R.eqv_symm (lnk_qneg b))))

theorem la_shift {k : Nat} {z : Cx} (h : LA k z) (m n : Int) : LA k (z + lgm m n) := fun a b =>
  R.le_of_le_of_eqv (h (m + a) (n + b)) (norm_respects (eqv_symm (lnk_lgm3 z rfl rfl)))

theorem lnk_la_neg {k : Nat} {z : Cx} (h : LA k z) : LA k (-z) := fun a b =>
  R.le_of_le_of_eqv (h (-a) (-b)) (R.eqv_trans (R.eqv_symm (norm_neg _))
    (norm_respects (eqv_symm (lnk_lgm_neg z rfl rfl))))

theorem lnk_lgmz (z : Cx) : Eqv (z + lgm 0 0) z :=
  eqv_trans (add_respects (eqv_refl _) (show Eqv (lgm 0 0) (ofR (R.ofQ 0)) from
    ⟨R.ofQ_eqv (by unfold Q.Eqv; decide), R.ofQ_eqv (by unfold Q.Eqv; decide)⟩)) (eqv_symm (add_zero' _))

theorem lnk_one_lgm : Eqv (ofR (R.ofQ 1)) (lgm 1 0) :=
  ⟨R.ofQ_eqv (by unfold Q.Eqv; decide), R.ofQ_eqv (by unfold Q.Eqv; decide)⟩

theorem lnk_cI_lgm : Eqv cI (lgm 0 1) :=
  ⟨R.ofQ_eqv (by unfold Q.Eqv; decide), R.ofQ_eqv (by unfold Q.Eqv; decide)⟩

theorem lnk_negneg (z : Cx) : Eqv (-(-z)) z :=
  CE.eqv [z] (e1 := .neg (.neg (.var 0))) (e2 := .var 0) (fun v => by cering) (fun v => by cering)

theorem lnk_neg0 : Eqv (-ofR (R.ofQ 0)) (ofR (R.ofQ 0)) :=
  ⟨RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by qrell,
   RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by qrell⟩

/-! ## The vanishing set of `D` -/

/-- `D` vanishes at `z` (for every rate). -/
def Zr (z : Cx) : Prop := ∀ (k : Nat) (hz : LA k z), Eqv (lnkD k z hz) (ofR (R.ofQ 0))

theorem Zr_congr {z w : Cx} (e : Eqv z w) (h : Zr z) : Zr w := fun k hw =>
  eqv_trans (lnkD_congr (eqv_symm e) hw (la_resp hw (eqv_symm e))) (h _ _)

theorem Zr_neg {z : Cx} (h : Zr z) : Zr (-z) := fun k h1 =>
  eqv_trans (lnkD_neg k z (la_resp (lnk_la_neg h1) (lnk_negneg z)) h1) (h _ _)

theorem lnk_back1 (z : Cx) : Eqv (z + ofR (R.ofQ 1) + lgm (-1) 0) z :=
  eqv_trans (add_respects (add_respects (eqv_refl _) lnk_one_lgm) (eqv_refl _))
    (eqv_trans (lnk_lgm3 z (c := 0) (d := 0) (by decide) (by decide)) (lnk_lgmz z))

theorem lnk_backI (z : Cx) : Eqv (z + cI + lgm 0 (-1)) z :=
  eqv_trans (add_respects (add_respects (eqv_refl _) lnk_cI_lgm) (eqv_refl _))
    (eqv_trans (lnk_lgm3 z (c := 0) (d := 0) (by decide) (by decide)) (lnk_lgmz z))

theorem Zr_add1 {z : Cx} (h : Zr z) : Zr (z + lgm 1 0) := by
  refine Zr_congr (add_respects (eqv_refl _) lnk_one_lgm) fun k h1 => ?_
  have hz : LA k z := la_resp (la_shift h1 (-1) 0) (lnk_back1 z)
  exact eqv_trans (lnkD_add1 k z hz h1) (eqv_trans (neg_respects (h _ _)) lnk_neg0)

theorem Zr_addI {z : Cx} (h : Zr z) : Zr (z + lgm 0 1) := by
  refine Zr_congr (add_respects (eqv_refl _) lnk_cI_lgm) fun k h1 => ?_
  have hz : LA k z := la_resp (la_shift h1 0 (-1)) (lnk_backI z)
  exact eqv_trans (lnkD_addI k z hz h1) (eqv_trans (mul_respects (eqv_refl _) (h _ _)) (mul_zero_eqv _))

theorem Zr_sub1 {z : Cx} (h : Zr z) : Zr (z + lgm (-1) 0) :=
  Zr_congr (eqv_trans (neg_respects (lnk_lgm_neg z (c := -1) (d := 0) rfl (by decide))) (lnk_negneg _))
    (Zr_neg (Zr_add1 (Zr_neg h)))

theorem Zr_subI {z : Cx} (h : Zr z) : Zr (z + lgm 0 (-1)) :=
  Zr_congr (eqv_trans (neg_respects (lnk_lgm_neg z (c := 0) (d := -1) (by decide) rfl)) (lnk_negneg _))
    (Zr_neg (Zr_addI (Zr_neg h)))

theorem Zr_re (m : Int) : ∀ z, Zr z → Zr (z + lgm m 0) := by
  induction m using Int.induction_on with
  | zero => exact fun z h => Zr_congr (eqv_symm (lnk_lgmz z)) h
  | succ i ih => exact fun z h => Zr_congr (lnk_lgm3 z rfl (by decide)) (Zr_add1 (ih z h))
  | pred i ih => exact fun z h => Zr_congr (lnk_lgm3 z (by omega) (by decide)) (Zr_sub1 (ih z h))

theorem Zr_im (n : Int) : ∀ z, Zr z → Zr (z + lgm 0 n) := by
  induction n using Int.induction_on with
  | zero => exact fun z h => Zr_congr (eqv_symm (lnk_lgmz z)) h
  | succ i ih => exact fun z h => Zr_congr (lnk_lgm3 z (by decide) rfl) (Zr_addI (ih z h))
  | pred i ih => exact fun z h => Zr_congr (lnk_lgm3 z (by decide) (by omega)) (Zr_subI (ih z h))

/-- **`D` vanishes on lattice translates of its zeros.** -/
theorem Zr_shift {z : Cx} (h : Zr z) (m n : Int) : Zr (z + lgm m n) :=
  Zr_congr (lnk_lgm3 z (by omega) (by omega)) (Zr_im n _ (Zr_re m z h))

/-- The rational approximant `p_N(z)` of `z`, with non-integer coordinates. -/
def lnkPt (z : Cx) (N : Nat) : Cx := ⟨R.ofQ (lnkAp (z.re.seq N) N), R.ofQ (lnkAp (z.im.seq N) N)⟩

theorem lnk_qcomm (q : Q) (m : Int) : Q.Eqv (q + ofInt m) (ofInt m + q) := by
  unfold Q.Eqv; simp only [add_num, add_den]; push_cast; iring

/-- **`D(p_N(z)) = 0`**: `p_N(z)` is a lattice translate of a rational point of the open period square. -/
theorem Zr_pt (z : Cx) (N : Nat) : Zr (lnkPt z N) := by
  obtain ⟨m1, q1, a0, a1, e1⟩ := lnkAp_split (z.re.seq N) N
  obtain ⟨m2, q2, b0, b1, e2⟩ := lnkAp_split (z.im.seq N) N
  have h0 : Zr ⟨R.ofQ q1, R.ofQ q2⟩ := fun k hz => lnkD_zero_rat a0 a1 b0 b1 hz
  refine Zr_congr ⟨?_, ?_⟩ (Zr_shift h0 m1 m2)
  · exact R.eqv_trans R.ofQ_add (R.ofQ_eqv (Q.eqv_trans (lnk_qcomm _ _) (Q.eqv_symm e1)))
  · exact R.eqv_trans R.ofQ_add (R.ofQ_eqv (Q.eqv_trans (lnk_qcomm _ _) (Q.eqv_symm e2)))

/-! ## Density -/

theorem lnk_ap_closeR (x : R) (N : Nat) :
    R.Le (R.abs (x + -R.ofQ (lnkAp (x.seq N) N))) (R.ofQ (invSucc N + invSucc N)) := by
  refine R.le_of_eqv_of_le (R.abs_respects (RE.eqv [x, R.ofQ (x.seq N), R.ofQ (lnkAp (x.seq N) N)]
    (e1 := .add (.var 0) (.neg (.var 2))) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.add (.var 1) (.neg (.var 2))))
    fun v => by qrell)) (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add (abs_seq_le' x N)
      (R.abs_ofQ_sub_le (lnkAp_close _ _))) (R.le_of_eqv R.ofQ_add)))

theorem lnk_zp (z : Cx) (T : Nat) : R.Le (norm (z + -lnkPt z (4 * T + 3))) (R.ofQ (invSucc T)) := by
  show R.Le (R.abs (z.re + -R.ofQ (lnkAp (z.re.seq (4 * T + 3)) (4 * T + 3))) +
    R.abs (z.im + -R.ofQ (lnkAp (z.im.seq (4 * T + 3)) (4 * T + 3)))) _
  refine R.le_trans (R.add_le_add (lnk_ap_closeR _ _) (lnk_ap_closeR _ _)) (R.le_of_eqv (R.eqv_trans R.ofQ_add
    (R.ofQ_eqv ?_)))
  unfold Q.Eqv invSucc; simp only [add_num, add_den]; push_cast; iring

theorem la_mono {k k' : Nat} {z : Cx} (h : LA k z) (hk : k ≤ k') : LA k' z := fun a b =>
  R.le_trans (R.ofQ_le (invSucc_anti hk)) (h a b)

theorem la_near {k : Nat} {z p : Cx} (hz : LA k z) (hp : R.Le (norm (z + -p)) (R.ofQ (invSucc (2 * k + 1)))) :
    LA (2 * k + 1) p := by
  intro a b
  have t : R.Le (norm (z + lgm a b)) (norm (p + lgm a b) + norm (z + -p)) :=
    R.le_of_eqv_of_le (norm_respects (CE.eqv [z, p, lgm a b] (e1 := .add (.var 0) (.var 2))
      (e2 := .add (.add (.var 1) (.var 2)) (.add (.var 0) (.neg (.var 1)))) (fun v => by cering) (fun v => by cering)))
      (norm_add_le _ _)
  have e : R.Eqv (R.ofQ (invSucc (2 * k + 1)) + R.ofQ (invSucc (2 * k + 1))) (R.ofQ (invSucc k)) :=
    R.eqv_trans R.ofQ_add (R.ofQ_eqv (by unfold Q.Eqv invSucc; simp only [add_num, add_den]; push_cast; iring))
  exact R.le_of_add_le_add_r (R.le_of_eqv_of_le e (R.le_trans (hz a b) (R.le_trans t
    (R.add_le_add (R.le_refl _) hp))))

theorem lnk_norm_near {z p : Cx} {B T : Nat} (hz : R.Le (norm z) (R.ofQ (mq B)))
    (h : R.Le (norm (z + -p)) (R.ofQ (invSucc T))) : R.Le (norm p) (R.ofQ (mq (B + 1))) := by
  refine R.le_of_eqv_of_le (norm_respects (CE.eqv [z, p] (e1 := .var 1) (e2 := .add (.var 0) (.neg (.add (.var 0)
    (.neg (.var 1))))) (fun v => by cering) (fun v => by cering))) (R.le_trans (norm_add_le _ _) ?_)
  refine R.le_trans (R.add_le_add hz (R.le_of_eqv_of_le (norm_neg _) h)) (R.le_trans (R.le_of_eqv R.ofQ_add)
    (R.ofQ_le ?_))
  unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den]; push_cast; iring_nf; omega

theorem lnkPh0_one (z : Cx) : Eqv (lnkPh 0 z) (ofR (R.ofQ 1)) := eqv_trans (ellPh0 _) ofZ_one

theorem lnk_fin_alg (X P Y : Cx) (hP : Eqv P (ofR (R.ofQ 1))) (hY : Eqv Y (ofR (R.ofQ 0))) :
    Eqv X (X * P + -Y) :=
  eqv_trans (CE.eqv [X] (e1 := .var 0) (e2 := .add (.mul (.var 0) (.const 1)) (.neg (.const 0)))
    (fun v => by cering) (fun v => by cering))
    (add_respects (mul_respects (eqv_refl _) (eqv_symm hP)) (neg_respects (eqv_symm hY)))

theorem lnk_mqle (B : Nat) : Q.Le (mq B) (mq (B + 1)) := by
  unfold Q.Le mq ofInt; push_cast; omega

/-- **C6: `D ≡ 0` off the lattice.** -/
theorem lnkD_zero (k : Nat) (z : Cx) (hz : LA k z) : Eqv (lnkD k z hz) (ofR (R.ofQ 0)) := by
  obtain ⟨ω, hω⟩ := lnkDM_uc (lnkPEnt 0) (2 * k + 1) (cxM z + 1)
  refine eqv_zero_of_norm (R.le_of_le_add_all (c := 0) fun j => ?_)
  have hzp := lnk_zp z (ω j + 2 * k + 2)
  have hzL : LAB (2 * k + 1) (cxM z + 1) z :=
    ⟨la_mono hz (by omega), R.le_trans (norm_le_cxM z) (R.ofQ_le (lnk_mqle _))⟩
  have hpL : LAB (2 * k + 1) (cxM z + 1) (lnkPt z (4 * (ω j + 2 * k + 2) + 3)) :=
    ⟨la_near hz (R.le_trans hzp (R.ofQ_le (invSucc_anti (by omega)))), lnk_norm_near (norm_le_cxM z) hzp⟩
  have hu := hω j z _ hzL hpL (R.le_trans hzp (R.ofQ_le (invSucc_anti (by omega))))
  have eP : Eqv (lnkD (2 * k + 1) _ hpL.1 * lnkPh 0 (lnkPt z (4 * (ω j + 2 * k + 2) + 3))) (ofR (R.ofQ 0)) :=
    eqv_trans (mul_respects (Zr_pt z _ _ _) (eqv_refl _)) (zero_mul_eqv _)
  have eZ := eqv_trans (lnkD_congr (eqv_refl z) hz hzL.1) (lnk_fin_alg _ _ _ (lnkPh0_one z) eP)
  exact R.le_of_eqv_of_le (norm_respects eZ) (R.le_trans hu (R.le_of_eqv (R.ofQ_eqv
    (Q.eqv_symm (Q.zero_add' _)))))

/-- **The link (route C, C3-4)**: off the lattice `ℤ[i]`, `θ₁(πz)(H_s(z) − 2πi·Im z) = π·θ₁′(πz)`. -/
theorem ell_link (k : Nat) (z : Cx) (hz : LA k z) :
    Eqv (lnkT z * (Hs k z hz + -(cI * ofR (R.ofQ 2 * R.pi * z.im)))) (ofR R.pi * lnkTd z) := by
  have e := eqv_trans (eqv_symm (lnkD_eq k z hz)) (lnkD_zero k z hz)
  refine eqv_trans (CE.eqv [lnkT z * (Hs k z hz + -(cI * ofR (R.ofQ 2 * R.pi * z.im))), ofR R.pi * lnkTd z]
    (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) (fun v => by cering) (fun v => by cering)) ?_
  exact eqv_trans (add_respects e (eqv_refl _)) (zero_add' _)

end Cx

end TDLean.Constructive
