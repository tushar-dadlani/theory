/-
  TDLean.Constructive.CxFTA2 -- **the fundamental theorem of algebra**: every monic polynomial of
  degree `n ≥ 1` has a root (`Cx.fta`), computed as the limit of Kneser's iteration.

  The states carry `|p(zᵢ)|² ≤ M qⁱ` and `‖zᵢ‖ ≤ 2M Σ_{l<i} sˡ`. One step (`Cx.fstep`) decides on a
  rational approximation whether `|p(zᵢ)|²` is already below `M qⁱ⁺¹/2` (then `zᵢ` is kept) or
  above `M qⁱ⁺¹/4`, in which case Kneser's lemma for `pshift p zᵢ` moves it by `‖w‖ ≤ 2M sⁱ`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxFTA
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Constants -/

/-- `M ≥ max(1, |p(0)|²)`. -/
abbrev fM (p : List Cx) : Nat := R.bound (normSq (peval p (ofR (R.ofQ 0)))) + 1
/-- `1/x = 4n(E+1) + 2`. -/
abbrev fK (n : Nat) : Nat := 4 * (n * (kEll n + 1)) + 2
/-- The radius `2M · (1/x)`. -/
abbrev fRad (p : List Cx) (n : Nat) : Nat := 2 * fM p * fK n
/-- The coefficient bound of the shifts on the ball. -/
abbrev fBb (p : List Cx) (n : Nat) : Nat :=
  R.bound ((pS p * R.pw (R.ofQ (mq (fRad p n)) + R.ofQ 1) (n + 1)) * (pS p * R.pw (R.ofQ (mq (fRad p n)) + R.ofQ 1) (n + 1)))

theorem fM_ge (p : List Cx) : R.Le (normSq (peval p (ofR (R.ofQ 0)))) (R.ofQ (mq (fM p))) :=
  R.le_trans (R.le_abs_self' _) (R.le_trans (R.abs_le_bound _) (R.ofQ_le (ofInt_le (Int.ofNat_le.2 (Nat.le_succ _)))))

theorem fx_fK (n : Nat) : Q.Eqv (fx n * mq (fK n)) 1 := by
  unfold fx fK Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; generalize n * (kEll n + 1) = K; first | iring | (push_cast; iring)

theorem fs_eq (n : Nat) : R.Eqv (R.ofQ (fs n)) (R.ofQ 1 + -R.ofQ (fx n)) :=
  RE.eqv [] (e1 := .const (fs n)) (e2 := .add (.const 1) (.neg (.const (fx n)))) fun v => Q.eqv_refl _

theorem fs_nonneg (n : Nat) : R.Le (R.ofQ 0) (R.ofQ (fs n)) := R.ofQ_le (Q.le_of_lt (fs_pos n))

/-- `Σ_{l<i} sˡ ≤ 1/x`. -/
theorem fgsum_le (n i : Nat) : R.Le (gsum (R.ofQ (fs n)) i) (R.ofQ (mq (fK n))) := by
  have h := gsum_le (fx_fK n) (R.le_trans (fs_nonneg n) (R.le_of_eqv (fs_eq n))) i
  refine R.le_trans (R.le_of_eqv ?_) h
  have : ∀ j, R.Eqv (gsum (R.ofQ (fs n)) j) (gsum (R.ofQ 1 + -R.ofQ (fx n)) j) := by
    intro j; induction j with
    | zero => exact R.eqv_refl _
    | succ j ih => exact R.add_respects ih (R.pw_respects (fs_eq n) j)
  exact this i

/-- **The states of the iteration.** -/
structure FState (p : List Cx) (n i : Nat) where
  z : Cx
  hp : R.Le (normSq (peval p z)) (R.ofQ (mq (fM p)) * R.pw (R.ofQ (fq n)) i)
  hz : R.Le (norm z) (R.ofQ (mq (2 * fM p)) * gsum (R.ofQ (fs n)) i)

/-- The start `z₀ = 0`. -/
def finit (p : List Cx) (n : Nat) : FState p n 0 where
  z := ofR (R.ofQ 0)
  hp := R.le_trans (fM_ge p) (R.le_of_eqv (RE.eqv [] (e1 := .const (mq (fM p))) (e2 := .mul (.const (mq (fM p))) (.const 1))
    fun v => by qrh2))
  hz := R.le_trans (R.le_of_eqv (norm_zero_eqv (eqv_refl _))) (R.le_of_eqv (RE.eqv [] (e1 := .const 0)
    (e2 := .mul (.const (mq (2 * fM p))) (.const 0)) fun v => by qrh2))

/-- The radius bound `‖zᵢ‖ ≤ 2M/x`. -/
theorem fstate_rad {p : List Cx} {n i : Nat} (st : FState p n i) : R.Le (norm st.z) (R.ofQ (mq (fRad p n))) :=
  R.le_trans st.hz (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (fgsum_le n i)) (R.le_of_eqv (mq_mul _ _)))

/-- The coefficients of the shift on the ball. -/
theorem fbig {p : List Cx} {n : Nat} (hlen : p.length = n + 1) {z : Cx} (hz : R.Le (norm z) (R.ofQ (mq (fRad p n)))) :
    ∀ j, j ≤ n → R.Le (normSq (pcoef (pshift p z) j)) (R.ofQ (mq (fBb p n))) := by
  intro j _
  have h1 := R.le_trans (pcoef_le_S (pshift p z) j) (pS_pshift z p)
  rw [hlen] at h1
  have h2 : R.Le (pS p * R.pw (norm z + R.ofQ 1) (n + 1)) (pS p * R.pw (R.ofQ (mq (fRad p n)) + R.ofQ 1) (n + 1)) :=
    R.mul_le_mul_left' (pS_nonneg p) (R.pw_mono (R.add_nn (norm_nonneg _) (R.ofQ_le (by unfold Q.Le; decide)))
      (R.add_le_add hz (R.le_refl _)) _)
  have h3 := R.le_trans h1 h2
  refine R.le_trans (normSq_le_norm_sq _) (R.le_trans (rmul_le2 h3 h3 (R.le_trans (norm_nonneg _) h3) (norm_nonneg _))
    (R.le_trans (R.le_abs_self' _) (R.abs_le_bound _)))

/-! ## One step -/

theorem fq_pos (n : Nat) : Q.Lt 0 (fq n) := by
  unfold fq; apply qpos_of_num
  generalize kEll n = E
  simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, invSucc, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]
  push_cast; omega

/-- The threshold `θ = M qⁱ⁺¹`. -/
abbrev fθ (p : List Cx) (n i : Nat) : Q := mq (fM p) * Q.qpw (fq n) (i + 1)
/-- The precision of the decision, `1/(N+1) ≤ θ/4`. -/
abbrev fN (p : List Cx) (n i : Nat) : Nat := 4 * (fθ p n i).den + 4

theorem fθ_pos (p : List Cx) (n i : Nat) : Q.Lt 0 (fθ p n i) :=
  qpos_mul (qpos_of_num (Int.natCast_pos.2 (Nat.succ_pos _))) (qpw_pos (fq_pos n) _)

theorem fθ_eq (p : List Cx) (n i : Nat) :
    R.Eqv (R.ofQ (fθ p n i)) (R.ofQ (mq (fM p)) * R.pw (R.ofQ (fq n)) (i + 1)) :=
  R.eqv_trans (ofQ_mul2 _ _) (R.mul_respects (R.eqv_refl _) (R.eqv_symm (pw_ofQ _ _)))

theorem fN_le (p : List Cx) (n i : Nat) :
    R.Le (R.ofQ (invSucc (fN p n i))) (R.ofQ (invSucc 3) * R.ofQ (fθ p n i)) := by
  have h := qposB (fθ_pos p n i)
  refine R.le_trans (R.ofQ_le ?_) (R.le_trans (R.le_of_eqv (ofQ_mul2 _ _)) (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 3)) h))
  unfold fN Q.Le invSucc; simp only [mul_num, mul_den]; generalize (fθ p n i).den = d; push_cast; omega

theorem kfac_eq (n : Nat) : R.Eqv (R.ofQ 1 + -(R.ofQ (invSucc (kEll n)) * R.ofQ (invSucc 1))) (R.ofQ (fq n)) :=
  RE.eqv [] (e1 := .add (.const 1) (.neg (.mul (.const (invSucc (kEll n))) (.const (invSucc 1))))) (e2 := .const (fq n))
    fun v => Q.eqv_refl _

theorem gsum_succ_ge (s : R) (hs : R.Le (R.ofQ 0) s) (i : Nat) : R.Le (gsum s i) (gsum s (i + 1)) :=
  R.le_trans (R.le_of_eqv (RE.eqv [gsum s i] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qringc))
    (R.add_le_add (R.le_refl _) (R.pw_nonneg hs i))

/-- Keeping: `X ≤ a + e`, `a ≤ θ/2`, `e ≤ θ/4` give `X ≤ θ`. -/
theorem fkeep_le {X : R} {a e θ : Q} (h0 : R.Le (R.ofQ 0) (R.ofQ θ)) (hX : R.Le X (R.ofQ a + R.ofQ e))
    (ha : R.Le (R.ofQ a) (R.ofQ (θ * invSucc 1))) (he : R.Le (R.ofQ e) (R.ofQ (invSucc 3) * R.ofQ θ)) :
    R.Le X (R.ofQ θ) := by
  have h4 : R.Le (R.ofQ 0) (R.ofQ (invSucc 3) * R.ofQ θ) := R.mul_nonneg (R.ofQ_le (invSucc_nonneg 3)) h0
  refine R.le_trans hX (R.le_trans (R.add_le_add ha he) (R.le_trans (R.le_of_eqv ?_)
    (R.le_trans (R.add_le_add (R.le_refl (R.ofQ (invSucc 1) * R.ofQ θ + R.ofQ (invSucc 3) * R.ofQ θ)) h4)
      (R.le_of_eqv ?_))))
  · exact RE.eqv [] (e1 := .add (.const (θ * invSucc 1)) (.mul (.const (invSucc 3)) (.const θ)))
      (e2 := .add (.add (.mul (.const (invSucc 1)) (.const θ)) (.mul (.const (invSucc 3)) (.const θ))) (.const 0))
      fun v => by (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, invSucc, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; first | iring | (push_cast; iring))
  · exact RE.eqv [] (e1 := .add (.add (.mul (.const (invSucc 1)) (.const θ)) (.mul (.const (invSucc 3)) (.const θ)))
      (.mul (.const (invSucc 3)) (.const θ))) (e2 := .const θ) fun v => by (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, invSucc, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; first | iring | (push_cast; iring))

/-- Moving: `a − e ≤ X`, `θ/2 ≤ a`, `e ≤ θ/4` give `e ≤ X`. -/
theorem fmove_ge {X : R} {a e θ : Q} (hX : R.Le (R.ofQ a + -R.ofQ e) X)
    (ha : R.Le (R.ofQ (θ * invSucc 1)) (R.ofQ a)) (he : R.Le (R.ofQ e) (R.ofQ (invSucc 3) * R.ofQ θ)) :
    R.Le (R.ofQ e) X := by
  refine R.le_trans he (R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.add_le_add ha (R.neg_le_neg he)) hX))
  exact RE.eqv [] (e1 := .mul (.const (invSucc 3)) (.const θ))
    (e2 := .add (.const (θ * invSucc 1)) (.neg (.mul (.const (invSucc 3)) (.const θ)))) fun v => by
      (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, invSucc, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; first | iring | (push_cast; iring))

/-- The new value bound after a Kneser step. -/
theorem fnew_le {Y Xc X B f : R} (hf : R.Le (R.ofQ 0) f) (hY : R.Le Y (f * Xc)) (hXc : R.Eqv Xc X) (hX : R.Le X B) :
    R.Le Y (f * B) :=
  R.le_trans hY (R.mul_le_mul_left' hf (R.le_trans (R.le_of_eqv hXc) hX))

theorem fM_pw_succ (M f : R) (i : Nat) : R.Eqv (f * (M * R.pw f i)) (M * R.pw f (i + 1)) :=
  RE.eqv [M, R.pw f i, f] (e1 := .mul (.var 2) (.mul (.var 0) (.var 1))) (e2 := .mul (.var 0) (.mul (.var 1) (.var 2)))
    fun v => by qringc

theorem fz_succ {nz nw C g t : R} (hz : R.Le nz (C * g)) (hw : R.Le nw (C * t)) : R.Le (nz + nw) (C * (g + t)) :=
  R.le_trans (R.add_le_add hz hw) (R.le_of_eqv (RE.eqv [C, g, t] (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2)))
    (e2 := .mul (.var 0) (.add (.var 1) (.var 2))) fun v => by qringc))

/-- **One step of the iteration.** -/
def fstep {p : List Cx} {n : Nat} (hn : 1 ≤ n) (hlen : p.length = n + 1) (hlead : Eqv (pcoef p n) (ofR (R.ofQ 1)))
    {i : Nat} (st : FState p n i) :
    {st' : FState p n (i + 1) // R.Le (norm (st'.z + -st.z)) (R.ofQ (mq (2 * fM p)) * R.pw (R.ofQ (fs n)) i)} :=
  have hM0 : R.Le (R.ofQ 0) (R.ofQ (mq (2 * fM p))) := R.ofQ_le (ofInt_nonneg _)
  have hpw0 : R.Le (R.ofQ 0) (R.ofQ (mq (2 * fM p)) * R.pw (R.ofQ (fs n)) i) := R.mul_nonneg hM0 (R.pw_nonneg (fs_nonneg n) i)
  have hθ0 : R.Le (R.ofQ 0) (R.ofQ (fθ p n i)) := R.ofQ_le (Q.le_of_lt (fθ_pos p n i))
  match (inferInstance : Decidable (Q.Le ((normSq (peval p st.z)).seq (fN p n i)) (fθ p n i * invSucc 1))) with
  | isTrue h =>
    ⟨{ z := st.z
       hp := R.le_trans (fkeep_le hθ0 (R.upper_seq _ _) (R.ofQ_le h) (fN_le p n i)) (R.le_of_eqv (fθ_eq p n i))
       hz := R.le_trans st.hz (R.mul_le_mul_left' hM0 (gsum_succ_ge _ (fs_nonneg n) i)) },
     R.le_trans (R.le_of_eqv (norm_zero_eqv (sub_self_zero _))) hpw0⟩
  | isFalse h =>
    have hb0 : R.Le (R.ofQ (invSucc (fN p n i))) (normSq (pcoef (pshift p st.z) 0)) :=
      R.le_trans (fmove_ge (R.lower_seq _ _) (R.ofQ_le (Q.le_of_lt (Q.lt_of_not_le h))) (fN_le p n i))
        (R.le_of_eqv (normSq_respects (eqv_symm (pshift_const p st.z))))
    have hlead' : Eqv (pcoef (pshift p st.z) n) (ofR (R.ofQ 1)) := eqv_trans (pshift_lead st.z p n hlen) hlead
    have hlen' : (pshift p st.z).length ≤ n + 1 := by rw [pshift_length]; omega
    have hbig := fbig hlen (fstate_rad st)
    let w := kneser (p := pshift p st.z) (n := n) (e0 := fN p n i) (Bb := fBb p n) hb0 hn hlead' hbig hlen'
    have hXc : R.Eqv (normSq (pcoef (pshift p st.z) 0)) (normSq (peval p st.z)) := normSq_respects (pshift_const p st.z)
    have hw := step_bound (w := w.1) hn (Nat.succ_pos _) (R.le_trans w.2.2 (R.le_of_eqv hXc)) st.hp
    ⟨{ z := st.z + w.1
       hp := R.le_trans (R.le_of_eqv (normSq_respects (eqv_symm (peval_pshift p st.z w.1))))
         (R.le_trans (fnew_le (fq_nonneg n) (R.le_trans w.2.1 (R.mul_le_mul_nonneg (R.le_of_eqv (kfac_eq n)) (normSq_nonneg _))) hXc st.hp)
           (R.le_of_eqv (fM_pw_succ _ _ i)))
       hz := R.le_trans (norm_add_le _ _) (fz_succ st.hz hw) },
     R.le_trans (R.le_of_eqv (norm_respects (add_sub_cancel_left _ _))) hw⟩

/-! ## The iteration and its limit -/

theorem fx_nonneg (n : Nat) : R.Le (R.ofQ 0) (R.ofQ (fx n)) := R.ofQ_le (invSucc_nonneg _)
theorem fx_le_one (n : Nat) : R.Le (R.ofQ (fx n)) (R.ofQ 1) :=
  R.ofQ_le (Q.le_trans (invSucc_anti (Nat.zero_le _)) (by unfold Q.Le invSucc; decide))

theorem fs_le_one (n : Nat) : R.Le (R.ofQ (fs n)) (R.ofQ 1) :=
  R.le_trans (R.le_of_eqv (fs_eq n)) (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (fx_nonneg n)))
    (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.neg (.const 0))) (e2 := .const 1) fun v => by qr2)))

theorem fr_le_one (n : Nat) : R.Le (R.ofQ (fr n)) (R.ofQ 1) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (fr n)) (e2 := .add (.const 1) (.neg (.const (fx n + fx n))))
    fun v => Q.eqv_refl _)) (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.ofQ_le (fx2_nonneg n))))
    (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.neg (.const 0))) (e2 := .const 1) fun v => by qr2)))

/-- `q ≤ r` for `n ≥ 1`. -/
theorem fq_le_fr1 {n : Nat} (hn : 1 ≤ n) : R.Le (R.ofQ (fq n)) (R.ofQ (fr n)) := by
  have hr0 : R.Le (R.ofQ 0) (R.ofQ (fr n)) := R.ofQ_le (Q.le_of_lt (fr_pos hn))
  have h := R.pw_anti hr0 (fr_le_one n) 1 (n - 1)
  rw [show 1 + (n - 1) = n by omega] at h
  exact R.le_trans (fq_le_fr n) (R.le_trans h (R.le_of_eqv (RE.eqv [R.ofQ (fr n)] (e1 := .mul (.const 1) (.var 0))
    (e2 := .var 0) fun v => by qringc)))

theorem one_le_fK (n : Nat) : R.Le (R.ofQ 1) (R.ofQ (mq (fK n))) := by
  have h : 1 ≤ fK n := Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_add_left 2 _)
  refine R.ofQ_le ?_
  unfold Q.Le mq ofInt; simp only [show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
  exact Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.2 h) (by decide)

/-- The modulus: `μ k = 2M K (k+1) K`. -/
abbrev fmod (p : List Cx) (n k : Nat) : Nat := 2 * fM p * fK n * (k + 1) * fK n

theorem fmod_eq (p : List Cx) (n k : Nat) :
    R.Eqv (R.ofQ (mq (k + 1)) * (R.ofQ (mq (2 * fM p)) * R.ofQ (mq (fK n))))
      (R.ofQ 0 + R.ofQ (mq (fmod p n k)) * R.ofQ (fx n)) :=
  RE.eqv [] (e1 := .mul (.const (mq (k + 1))) (.mul (.const (mq (2 * fM p))) (.const (mq (fK n)))))
    (e2 := .add (.const 0) (.mul (.const (mq (fmod p n k))) (.const (fx n)))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, fx, fK, invSucc,
        Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)

/-- **The modulus works**: `2M K sᵐ ≤ 1/(k+1)` from `m ≥ μ k`. -/
theorem fmod_le (p : List Cx) (n k : Nat) {m : Nat} (hm : fmod p n k ≤ m) :
    R.Le ((R.ofQ (mq (2 * fM p)) * R.ofQ (mq (fK n))) * R.pw (R.ofQ (fs n)) m) (R.ofQ (invSucc k)) := by
  have hs0 := fs_nonneg n
  have hanti : R.Le (R.pw (R.ofQ (fs n)) m) (R.pw (R.ofQ (fs n)) (fmod p n k)) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm; exact R.pw_anti hs0 (fs_le_one n) _ d
  have hl := pw_mul_lin_le (fx_nonneg n) (fx_le_one n) (fmod p n k)
  have hl1 : R.Le (R.ofQ 0) (R.ofQ 1 + R.ofQ (mq (fmod p n k)) * R.ofQ (fx n)) :=
    R.add_nn (R.ofQ_le (by unfold Q.Le; decide)) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (fx_nonneg n))
  have hl' := R.le_trans (R.mul_le_mul_nonneg (R.le_of_eqv (R.pw_respects (fs_eq n) (fmod p n k))) hl1) hl
  have hP := R.pw_nonneg hs0 (fmod p n k)
  have hA : R.Le (R.ofQ (mq (k + 1)) * (R.ofQ (mq (2 * fM p)) * R.ofQ (mq (fK n))))
      (R.ofQ 1 + R.ofQ (mq (fmod p n k)) * R.ofQ (fx n)) :=
    R.le_trans (R.le_of_eqv (fmod_eq p n k)) (R.add_le_add (R.ofQ_le (by unfold Q.Le; decide)) (R.le_refl _))
  have hCK : R.Le (R.ofQ 0) (R.ofQ (mq (2 * fM p)) * R.ofQ (mq (fK n))) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (ofInt_nonneg _))
  have h1 : R.Le (((R.ofQ (mq (2 * fM p)) * R.ofQ (mq (fK n))) * R.pw (R.ofQ (fs n)) m) * R.ofQ (mq (k + 1))) (R.ofQ 1) := by
    refine R.le_trans (R.mul_le_mul_nonneg (R.mul_le_mul_left' hCK hanti) (R.ofQ_le (ofInt_nonneg _)))
      (R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.mul_le_mul_left' hP hA) hl'))
    exact RE.eqv [R.ofQ (mq (2 * fM p)) * R.ofQ (mq (fK n)), R.pw (R.ofQ (fs n)) (fmod p n k)]
      (e1 := .mul (.mul (.var 0) (.var 1)) (.const (mq (k + 1))))
      (e2 := .mul (.var 1) (.mul (.const (mq (k + 1))) (.var 0))) fun v => by qringc
  exact R.le_trans (le_mul_invSucc h1) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const 1) (.const (invSucc k)))
    (e2 := .const (invSucc k)) fun v => by qrh2))

/-- The ball radius `ρ = 2M K + 1`. -/
abbrev fρ (p : List Cx) (n : Nat) : R := R.ofQ (mq (fRad p n)) + R.ofQ 1

theorem fρ_nonneg (p : List Cx) (n : Nat) : R.Le (R.ofQ 0) (fρ p n) :=
  R.add_nn (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (by unfold Q.Le; decide))

section It
variable {p : List Cx} {n : Nat} (hn : 1 ≤ n) (hlen : p.length = n + 1) (hlead : Eqv (pcoef p n) (ofR (R.ofQ 1)))

/-- **Kneser's iteration** `z₀ = 0, zᵢ₊₁ = zᵢ + wᵢ`. -/
def fiter : (i : Nat) → FState p n i
  | 0 => finit p n
  | i + 1 => (fstep hn hlen hlead (fiter i)).1

include hn hlen hlead

theorem fiter_step (i : Nat) : R.Le (norm ((fiter hn hlen hlead (i + 1)).z + -(fiter hn hlen hlead i).z))
    (R.ofQ (mq (2 * fM p)) * R.pw (R.ofQ (fs n)) i) :=
  (fstep hn hlen hlead (fiter hn hlen hlead i)).2

/-- The tail `‖z_{i+d} − zᵢ‖ ≤ 2M sⁱ Σ_{l<d} sˡ`. -/
theorem ftail (i : Nat) : ∀ d, R.Le (norm ((fiter hn hlen hlead (i + d)).z + -(fiter hn hlen hlead i).z))
    (R.ofQ (mq (2 * fM p)) * R.pw (R.ofQ (fs n)) i * gsum (R.ofQ (fs n)) d)
  | 0 => R.le_trans (R.le_of_eqv (norm_zero_eqv (sub_self_zero _))) (R.le_of_eqv (RE.eqv
      [R.ofQ (mq (2 * fM p)) * R.pw (R.ofQ (fs n)) i] (e1 := .const 0) (e2 := .mul (.var 0) (.const 0)) fun v => by qringc))
  | d + 1 => by
    have h1 := fiter_step hn hlen hlead (i + d)
    have ih := ftail i d
    refine R.le_trans (R.le_of_eqv (norm_respects (sub_split_eqv _ (fiter hn hlen hlead (i + d)).z _)))
      (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add h1 ih) (R.le_of_eqv ?_)))
    refine R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) (R.pw_add _ i d)) (R.eqv_refl _)) ?_
    exact RE.eqv [R.ofQ (mq (2 * fM p)), R.pw (R.ofQ (fs n)) i, R.pw (R.ofQ (fs n)) d, gsum (R.ofQ (fs n)) d]
      (e1 := .add (.mul (.var 0) (.mul (.var 1) (.var 2))) (.mul (.mul (.var 0) (.var 1)) (.var 3)))
      (e2 := .mul (.mul (.var 0) (.var 1)) (.add (.var 3) (.var 2))) fun v => by qringc

theorem ftail_le (i d : Nat) : R.Le (norm ((fiter hn hlen hlead (i + d)).z + -(fiter hn hlen hlead i).z))
    ((R.ofQ (mq (2 * fM p)) * R.ofQ (mq (fK n))) * R.pw (R.ofQ (fs n)) i) := by
  have h0 := R.mul_nonneg (R.ofQ_le (ofInt_nonneg (2 * fM p : Nat))) (R.pw_nonneg (fs_nonneg n) i)
  refine R.le_trans (ftail hn hlen hlead i d) (R.le_trans (R.mul_le_mul_left' h0 (fgsum_le n d)) (R.le_of_eqv ?_))
  exact RE.eqv [R.ofQ (mq (2 * fM p)), R.pw (R.ofQ (fs n)) i, R.ofQ (mq (fK n))]
    (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.mul (.var 0) (.var 2)) (.var 1)) fun v => by qringc

/-- **The iteration is Cauchy**, with modulus `μ k = 2M K² (k+1)`. -/
def fseq : CauchySeq where
  zs i := (fiter hn hlen hlead i).z
  μ k := fmod p n k
  cauchy k i j hi hj := by
    rcases Nat.le_total i j with h | h
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      exact R.le_trans (R.le_of_eqv (norm_sub_comm _ _)) (R.le_trans (ftail_le hn hlen hlead i d) (fmod_le p n k hi))
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      exact R.le_trans (ftail_le hn hlen hlead j d) (fmod_le p n k hj)

/-- The values `‖p(zᵢ)‖ ≤ 2M sⁱ`. -/
theorem fval (i : Nat) : R.Le (norm (peval p (fiter hn hlen hlead i).z)) (R.ofQ (mq (2 * fM p)) * R.pw (R.ofQ (fs n)) i) :=
  norm_le_of_fr hn (Nat.succ_pos _) (R.le_trans (fiter hn hlen hlead i).hp (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (R.pw_mono (fq_nonneg n) (fq_le_fr1 hn) i)))

theorem fz_ball (i : Nat) : R.Le (norm (fiter hn hlen hlead i).z) (fρ p n) :=
  R.le_trans (fstate_rad _) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq (fRad p n)))
    (e2 := .add (.const (mq (fRad p n))) (.const 0)) fun v => by qrh2)) (R.add_le_add (R.le_refl _) (R.ofQ_le (by unfold Q.Le; decide))))

theorem flim_ball : R.Le (norm (fseq hn hlen hlead).lim) (fρ p n) := by
  have h1 := (fseq hn hlen hlead).lim_spec 1 (fmod p n 1) (Nat.le_refl _)
  have h2 := fstate_rad (fiter hn hlen hlead (fmod p n 1))
  refine R.le_trans (R.le_of_eqv (norm_respects (add_sub_cancel'' _ (fiter hn hlen hlead (fmod p n 1)).z)))
    (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (R.le_of_eqv (norm_sub_comm _ _)) h1) h2)
      (R.le_trans (R.add_le_add (R.ofQ_le (show Q.Le (invSucc 1 + invSucc 1) 1 by unfold Q.Le invSucc; decide)) (R.le_refl _)) (R.le_of_eqv ?_))))
  exact RE.eqv [] (e1 := .add (.const 1) (.const (mq (fRad p n)))) (e2 := .add (.const (mq (fRad p n))) (.const 1))
    fun v => by qrh2

/-- The approximate root: `‖p(z*)‖ ≤ (2B + 1)/(k+1)` for every `k`. -/
theorem flim_small (k : Nat) : R.Le (norm (peval p (fseq hn hlen hlead).lim))
    (R.ofQ 0 + R.ofQ (ofInt ((2 * R.bound (Lp p (fρ p n)) + 1 : Nat) : Int) * invSucc k)) := by
  have hρ := fρ_nonneg p n
  have hi := (fseq hn hlen hlead).lim_spec k (fmod p n k) (Nat.le_refl _)
  have hzi := fz_ball hn hlen hlead (fmod p n k)
  have hL := flim_ball hn hlen hlead
  have hlip := peval_lip hρ p _ _ hL hzi
  have hv := R.le_trans (fval hn hlen hlead (fmod p n k)) (R.le_trans (R.le_of_eqv (RE.eqv
      [R.ofQ (mq (2 * fM p)), R.pw (R.ofQ (fs n)) (fmod p n k)] (e1 := .mul (.var 0) (.var 1))
      (e2 := .mul (.mul (.var 0) (.const 1)) (.var 1)) fun v => by qringc))
    (R.le_trans (R.mul_le_mul_nonneg (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (one_le_fK n))
      (R.pw_nonneg (fs_nonneg n) _)) (fmod_le p n k (Nat.le_refl _))))
  have hB : R.Le (Lp p (fρ p n)) (R.ofQ (mq (R.bound (Lp p (fρ p n))))) :=
    R.le_trans (R.le_abs_self' _) (R.abs_le_bound _)
  have hd : R.Le (norm ((fseq hn hlen hlead).lim + -(fiter hn hlen hlead (fmod p n k)).z)) (R.ofQ (invSucc k + invSucc k)) :=
    R.le_trans (R.le_of_eqv (norm_sub_comm _ _)) hi
  refine R.le_trans (R.le_of_eqv (norm_respects (add_sub_cancel'' _ (peval p (fiter hn hlen hlead (fmod p n k)).z))))
    (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans hlip
      (rmul_le2 hB hd (R.le_trans (Lp_nonneg hρ p) hB) (norm_nonneg _))) hv) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.mul (.const (mq (R.bound (Lp p (fρ p n))))) (.const (invSucc k + invSucc k))) (.const (invSucc k)))
    (e2 := .add (.const 0) (.const (ofInt ((2 * R.bound (Lp p (fρ p n)) + 1 : Nat) : Int) * invSucc k))) fun v => by qringc

/-- **The fundamental theorem of algebra**: a monic polynomial of degree `n ≥ 1` has a root, computed
  as the limit of Kneser's iteration. -/
def fta : {z : Cx // Eqv (peval p z) (ofR (R.ofQ 0))} :=
  ⟨(fseq hn hlen hlead).lim, eqv_zero_of_norm (R.le_trans (R.le_of_le_add_small (flim_small hn hlen hlead))
    (R.le_refl _))⟩

end It

end Cx

end TDLean.Constructive
