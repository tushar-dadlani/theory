/-
  TDLean.PureReal.CFTA2308 -- **H169: the fundamental theorem of algebra, with no axioms at all** (the parts of
  `TDLean.Constructive.CxFTA2` the height-308 chain uses): every monic polynomial of degree `n ≥ 1` has a root
  (`C.fta`), computed as the limit of Kneser's iteration. The states carry `|p(zᵢ)|² ≤ M qⁱ` and
  `‖zᵢ‖ ≤ 2M Σ_{l<i} sˡ` (`C.FState`); one step (`C.fstep`) decides on a rational approximation whether `|p(zᵢ)|²`
  is already below `M qⁱ⁺¹/2` (then `zᵢ` is kept) or above `M qⁱ⁺¹/4`, when Kneser's lemma for the shift moves it
  by `‖w‖ ≤ 2M sⁱ`. The iteration is Cauchy with modulus `2M K²(k+1)` (`C.fseq`).

  Guards: `TDLean/Audit/PureRealWave209.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CFTA308

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

set_option linter.unusedSimpArgs false

namespace C

/-! ## Constants -/

/-- `M ≥ max(1, |p(0)|²)`. -/
abbrev fM (p : List C) : Nat := R.bound (normSq (peval p (ofR (R.ofQ 0)))) + 1
/-- `1/x = 4n(E+1) + 2`. -/
abbrev fK (n : Nat) : Nat := 4 * (n * (kEll n + 1)) + 2
/-- The radius `2M · (1/x)`. -/
abbrev fRad (p : List C) (n : Nat) : Nat := 2 * fM p * fK n
/-- The coefficient bound of the shifts on the ball. -/
abbrev fBb (p : List C) (n : Nat) : Nat :=
  R.bound ((pS p * R.pw (R.ofQ (qn (fRad p n)) + R.ofQ 1) (n + 1)) * (pS p * R.pw (R.ofQ (qn (fRad p n)) + R.ofQ 1) (n + 1)))

theorem fM_ge (p : List C) : R.Le (normSq (peval p (ofR (R.ofQ 0)))) (R.ofQ (qn (fM p))) :=
  R.le_trans (R.le_abs_self' _) (R.le_trans (R.abs_le_bound _) (R.ofQ_le (Q.ofZ_le (Z.ofNat_le (Nat.le_succ _)))))

theorem fta2_xK (K : Nat) : Q.Eqv (invSucc (4 * K + 1) * qn (4 * K + 2)) 1 := by pring

theorem fx_fK (n : Nat) : Q.Eqv (fx n * qn (fK n)) 1 := fta2_xK _

theorem fs_eq (n : Nat) : R.Eqv (R.ofQ (fs n)) (R.ofQ 1 + -R.ofQ (fx n)) :=
  RE.eqv [] (e1 := .const (fs n)) (e2 := .add (.const 1) (.neg (.const (fx n)))) fun _ => Q.eqv_refl' _

theorem fs_nonneg (n : Nat) : R.Le (R.ofQ 0) (R.ofQ (fs n)) := R.ofQ_le (Q.le_of_lt (fs_pos n))

theorem gsumR_respects {s t : R} (h : R.Eqv s t) : ∀ j, R.Eqv (gsumR s j) (gsumR t j)
  | 0 => R.eqv_refl _
  | j + 1 => R.add_respects (gsumR_respects h j) (R.pw_respects h j)

/-- `Σ_{l<i} sˡ ≤ 1/x`. -/
theorem fgsum_le (n i : Nat) : R.Le (gsumR (R.ofQ (fs n)) i) (R.ofQ (qn (fK n))) :=
  R.le_trans (R.le_of_eqv (gsumR_respects (fs_eq n) i))
    (gsum_le (fx_fK n) (R.le_trans (fs_nonneg n) (R.le_of_eqv (fs_eq n))) i)

/-- **The states of the iteration.** -/
structure FState (p : List C) (n i : Nat) where
  z : C
  hp : R.Le (normSq (peval p z)) (R.ofQ (qn (fM p)) * R.pw (R.ofQ (fq n)) i)
  hz : R.Le (n1 z) (R.ofQ (qn (2 * fM p)) * gsumR (R.ofQ (fs n)) i)

/-- The start `z₀ = 0`. -/
def finit (p : List C) (n : Nat) : FState p n 0 where
  z := ofR (R.ofQ 0)
  hp := R.le_trans (fM_ge p) (R.le_of_eqv (RE.eqvQ [R.ofQ (qn (fM p))] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1))
    (by decide +kernel)))
  hz := R.le_trans (R.le_of_eqv (n1_zero_eqv (eqv_refl _))) (R.le_of_eqv (RE.eqvQ [R.ofQ (qn (2 * fM p))] (e1 := .const 0)
    (e2 := .mul (.var 0) (.const 0)) (by decide +kernel)))

/-- The radius bound `‖zᵢ‖ ≤ 2M/x`. -/
theorem fstate_rad {p : List C} {n i : Nat} (st : FState p n i) : R.Le (n1 st.z) (R.ofQ (qn (fRad p n))) :=
  R.le_trans st.hz (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (Q.ofNat_nonneg _)) (fgsum_le n i)) (R.le_of_eqv (qn_mul_eqv _ _)))

/-- The coefficients of the shift on the ball. -/
theorem fbig {p : List C} {n : Nat} (hlen : p.length = n + 1) {z : C} (hz : R.Le (n1 z) (R.ofQ (qn (fRad p n)))) :
    ∀ j, j ≤ n → R.Le (normSq (pcoef (pshift p z) j)) (R.ofQ (qn (fBb p n))) := by
  intro j _
  have h1 := R.le_trans (pcoef_le_S (pshift p z) j) (pS_pshift z p)
  rw [hlen] at h1
  have h2 : R.Le (pS p * R.pw (n1 z + R.ofQ 1) (n + 1)) (pS p * R.pw (R.ofQ (qn (fRad p n)) + R.ofQ 1) (n + 1)) :=
    R.mul_le_mul_left' (pS_nonneg p) (R.pw_mono (R.add_nn (n1_nonneg _) (R.ofQ_le (by decide)))
      (R.add_le_add hz (R.le_refl _)) _)
  have h3 := R.le_trans h1 h2
  exact R.le_trans (normSq_le_norm_sq _) (R.le_trans (rmul_le2 h3 h3 (R.le_trans (n1_nonneg _) h3) (n1_nonneg _))
    (R.le_trans (R.le_abs_self' _) (R.abs_le_bound _)))

/-! ## One step -/

theorem fq_pos (n : Nat) : Q.Lt 0 (fq n) :=
  Q.lt_of_lt_of_le (by decide : Q.Lt 0 (1 + -(1 * invSucc 1))) (Q.add_le_add (Q.le_refl 1)
    (Q.neg_le_neg' (Q.mul_le_mul (Q.invSucc_nonneg _) (Q.invSucc_le_one _) (Q.invSucc_nonneg 1) (Q.le_refl _))))

/-- The threshold `θ = M qⁱ⁺¹`. -/
abbrev fθ (p : List C) (n i : Nat) : Q := qn (fM p) * Q.qpw (fq n) (i + 1)
/-- The precision of the decision, `1/(N+1) ≤ θ/4`. -/
abbrev fN (p : List C) (n i : Nat) : Nat := 4 * Z.natAbs (fθ p n i).den + 4

theorem qn_succ_pos (k : Nat) : Q.Lt 0 (qn (k + 1)) :=
  Q.lt_of_lt_of_le (by decide : Q.Lt 0 1) (Q.ofZ_le (Z.ofNat_le (Nat.succ_le_succ (Nat.zero_le k))))

theorem fθ_pos (p : List C) (n i : Nat) : Q.Lt 0 (fθ p n i) :=
  Q.mul_pos (qn_succ_pos _) (qpw_pos (fq_pos n) _)

theorem fθ_eq (p : List C) (n i : Nat) :
    R.Eqv (R.ofQ (fθ p n i)) (R.ofQ (qn (fM p)) * R.pw (R.ofQ (fq n)) (i + 1)) :=
  R.eqv_trans (ofQ_mul2 _ _) (R.mul_respects (R.eqv_refl _) (R.eqv_symm (pw_ofQ _ _)))

theorem fta2_N_re (D : Nat) : Q.Eqv (invSucc ((3 + 1) * (D + 1))) (invSucc (4 * D + 4)) := by pring

theorem fN_le (p : List C) (n i : Nat) :
    R.Le (R.ofQ (invSucc (fN p n i))) (R.ofQ (invSucc 3) * R.ofQ (fθ p n i)) := by
  have h := qposB (fθ_pos p n i)
  have hq : Q.Le (invSucc (fN p n i)) (invSucc 3 * invSucc (Z.natAbs (fθ p n i).den)) :=
    Q.le_of_eqv_of_le (fta2_N_re _) (invSucc_mul_ge 3 _)
  exact R.le_trans (R.ofQ_le hq) (R.le_trans (R.le_of_eqv (ofQ_mul2 _ _))
    (R.mul_le_mul_left' (R.ofQ_le (Q.invSucc_nonneg 3)) h))

theorem kfac_eq (n : Nat) : R.Eqv (R.ofQ 1 + -(R.ofQ (invSucc (kEll n)) * R.ofQ (invSucc 1))) (R.ofQ (fq n)) :=
  RE.eqv [] (e1 := .add (.const 1) (.neg (.mul (.const (invSucc (kEll n))) (.const (invSucc 1))))) (e2 := .const (fq n))
    fun _ => Q.eqv_refl' _

theorem gsum_succ_ge (s : R) (hs : R.Le (R.ofQ 0) s) (i : Nat) : R.Le (gsumR s i) (gsumR s (i + 1)) :=
  R.le_trans (R.le_of_eqv (RE.eqvQ [gsumR s i] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) (by decide +kernel)))
    (R.add_le_add (R.le_refl _) (R.pw_nonneg hs i))

theorem fta2_keep1 (θ : Q) : Q.Eqv (θ * invSucc 1 + invSucc 3 * θ) ((invSucc 1 * θ + invSucc 3 * θ) + 0) := by pring
theorem fta2_keep2 (θ : Q) : Q.Eqv ((invSucc 1 * θ + invSucc 3 * θ) + invSucc 3 * θ) θ := by pring
theorem fta2_move (θ : Q) : Q.Eqv (invSucc 3 * θ) (θ * invSucc 1 + -(invSucc 3 * θ)) := by pring

/-- Keeping: `X ≤ a + e`, `a ≤ θ/2`, `e ≤ θ/4` give `X ≤ θ`. -/
theorem fkeep_le {X : R} {a e θ : Q} (h0 : R.Le (R.ofQ 0) (R.ofQ θ)) (hX : R.Le X (R.ofQ a + R.ofQ e))
    (ha : R.Le (R.ofQ a) (R.ofQ (θ * invSucc 1))) (he : R.Le (R.ofQ e) (R.ofQ (invSucc 3) * R.ofQ θ)) :
    R.Le X (R.ofQ θ) := by
  have h4 : R.Le (R.ofQ 0) (R.ofQ (invSucc 3) * R.ofQ θ) := R.mul_nonneg (R.ofQ_le (Q.invSucc_nonneg 3)) h0
  refine R.le_trans hX (R.le_trans (R.add_le_add ha he) (R.le_trans (R.le_of_eqv ?_)
    (R.le_trans (R.add_le_add (R.le_refl (R.ofQ (invSucc 1) * R.ofQ θ + R.ofQ (invSucc 3) * R.ofQ θ)) h4)
      (R.le_of_eqv ?_))))
  · exact RE.eqv [] (e1 := .add (.const (θ * invSucc 1)) (.mul (.const (invSucc 3)) (.const θ)))
      (e2 := .add (.add (.mul (.const (invSucc 1)) (.const θ)) (.mul (.const (invSucc 3)) (.const θ))) (.const 0))
      fun _ => fta2_keep1 θ
  · exact RE.eqv [] (e1 := .add (.add (.mul (.const (invSucc 1)) (.const θ)) (.mul (.const (invSucc 3)) (.const θ)))
      (.mul (.const (invSucc 3)) (.const θ))) (e2 := .const θ) fun _ => fta2_keep2 θ

/-- Moving: `a − e ≤ X`, `θ/2 ≤ a`, `e ≤ θ/4` give `e ≤ X`. -/
theorem fmove_ge {X : R} {a e θ : Q} (hX : R.Le (R.ofQ a + -R.ofQ e) X)
    (ha : R.Le (R.ofQ (θ * invSucc 1)) (R.ofQ a)) (he : R.Le (R.ofQ e) (R.ofQ (invSucc 3) * R.ofQ θ)) :
    R.Le (R.ofQ e) X := by
  refine R.le_trans he (R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.add_le_add ha (R.neg_le_neg he)) hX))
  exact RE.eqv [] (e1 := .mul (.const (invSucc 3)) (.const θ))
    (e2 := .add (.const (θ * invSucc 1)) (.neg (.mul (.const (invSucc 3)) (.const θ)))) fun _ => fta2_move θ

/-- The new value bound after a Kneser step. -/
theorem fnew_le {Y Xc X B f : R} (hf : R.Le (R.ofQ 0) f) (hY : R.Le Y (f * Xc)) (hXc : R.Eqv Xc X) (hX : R.Le X B) :
    R.Le Y (f * B) :=
  R.le_trans hY (R.mul_le_mul_left' hf (R.le_trans (R.le_of_eqv hXc) hX))

theorem fM_pw_succ (M f : R) (i : Nat) : R.Eqv (f * (M * R.pw f i)) (M * R.pw f (i + 1)) :=
  RE.eqvQ [M, R.pw f i, f] (e1 := .mul (.var 2) (.mul (.var 0) (.var 1))) (e2 := .mul (.var 0) (.mul (.var 1) (.var 2)))
    (by decide +kernel)

theorem fz_succ {nz nw c g t : R} (hz : R.Le nz (c * g)) (hw : R.Le nw (c * t)) : R.Le (nz + nw) (c * (g + t)) :=
  R.le_trans (R.add_le_add hz hw) (R.le_of_eqv (RE.eqvQ [c, g, t] (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2)))
    (e2 := .mul (.var 0) (.add (.var 1) (.var 2))) (by decide +kernel)))

def fasL : CE := .add (.add (.var 0) (.var 1)) (.neg (.var 0))
def fasR : CE := .var 1

theorem fadd_sub_cancel_left (A X : C) : Eqv ((A + X) + -A) X := by
  have e : Eqv (fasL.toC [A, X]) (fasR.toC [A, X]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def fas2L : CE := .var 0
def fas2R : CE := .add (.add (.var 0) (.neg (.var 1))) (.var 1)

theorem fadd_sub_cancel'' (A B : C) : Eqv A ((A + -B) + B) := by
  have e : Eqv (fas2L.toC [A, B]) (fas2R.toC [A, B]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

/-- **One step of the iteration.** -/
def fstep {p : List C} {n : Nat} (hn : 1 ≤ n) (hlen : p.length = n + 1) (hlead : Eqv (pcoef p n) (ofR (R.ofQ 1)))
    {i : Nat} (st : FState p n i) :
    {st' : FState p n (i + 1) // R.Le (n1 (st'.z + -st.z)) (R.ofQ (qn (2 * fM p)) * R.pw (R.ofQ (fs n)) i)} :=
  have hM0 : R.Le (R.ofQ 0) (R.ofQ (qn (2 * fM p))) := R.ofQ_le (Q.ofNat_nonneg _)
  have hpw0 : R.Le (R.ofQ 0) (R.ofQ (qn (2 * fM p)) * R.pw (R.ofQ (fs n)) i) := R.mul_nonneg hM0 (R.pw_nonneg (fs_nonneg n) i)
  have hθ0 : R.Le (R.ofQ 0) (R.ofQ (fθ p n i)) := R.ofQ_le (Q.le_of_lt (fθ_pos p n i))
  match Q.decLe ((normSq (peval p st.z)).seq (fN p n i)) (fθ p n i * invSucc 1) with
  | isTrue h =>
    ⟨{ z := st.z
       hp := R.le_trans (fkeep_le hθ0 (R.upper_seq _ _) (R.ofQ_le h) (fN_le p n i)) (R.le_of_eqv (fθ_eq p n i))
       hz := R.le_trans st.hz (R.mul_le_mul_left' hM0 (gsum_succ_ge _ (fs_nonneg n) i)) },
     R.le_trans (R.le_of_eqv (n1_zero_eqv (sub_self_zero _))) hpw0⟩
  | isFalse h =>
    have hb0 : R.Le (R.ofQ (invSucc (fN p n i))) (normSq (pcoef (pshift p st.z) 0)) :=
      R.le_trans (fmove_ge (R.lower_seq _ _) (R.ofQ_le (Q.le_of_lt (Q.lt_of_not_le h))) (fN_le p n i))
        (R.le_of_eqv (normSq_respects (eqv_symm (pshift_const p st.z))))
    have hlead' : Eqv (pcoef (pshift p st.z) n) (ofR (R.ofQ 1)) := eqv_trans (pshift_lead st.z p n hlen) hlead
    have hlen' : (pshift p st.z).length ≤ n + 1 := by rw [pshift_length, hlen]; exact Nat.le_refl _
    have hbig := fbig hlen (fstate_rad st)
    let w := kneser (p := pshift p st.z) (n := n) (e0 := fN p n i) (Bb := fBb p n) hb0 hn hlead' hbig hlen'
    have hXc : R.Eqv (normSq (pcoef (pshift p st.z) 0)) (normSq (peval p st.z)) := normSq_respects (pshift_const p st.z)
    have hw := step_bound (w := w.1) hn (Nat.succ_pos _) (R.le_trans w.2.2 (R.le_of_eqv hXc)) st.hp
    ⟨{ z := st.z + w.1
       hp := R.le_trans (R.le_of_eqv (normSq_respects (eqv_symm (peval_pshift p st.z w.1))))
         (R.le_trans (fnew_le (fq_nonneg n) (R.le_trans w.2.1 (R.mul_le_mul_right_r (R.le_of_eqv (kfac_eq n)) (normSq_nonneg _))) hXc st.hp)
           (R.le_of_eqv (fM_pw_succ _ _ i)))
       hz := R.le_trans (n1_add_le _ _) (fz_succ st.hz hw) },
     R.le_trans (R.le_of_eqv (n1_respects (fadd_sub_cancel_left _ _))) hw⟩

/-! ## The iteration and its limit -/

theorem fx_nonneg (n : Nat) : R.Le (R.ofQ 0) (R.ofQ (fx n)) := R.ofQ_le (Q.invSucc_nonneg _)
theorem fx_le_one (n : Nat) : R.Le (R.ofQ (fx n)) (R.ofQ 1) := R.ofQ_le (Q.invSucc_le_one _)

theorem fs_le_one (n : Nat) : R.Le (R.ofQ (fs n)) (R.ofQ 1) :=
  R.le_trans (R.le_of_eqv (fs_eq n)) (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (fx_nonneg n)))
    (R.le_of_eqv (RE.eqvQ [] (e1 := .add (.const 1) (.neg (.const 0))) (e2 := .const 1) (by decide +kernel))))

theorem fr_le_one (n : Nat) : R.Le (R.ofQ (fr n)) (R.ofQ 1) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (fr n)) (e2 := .add (.const 1) (.neg (.const (fx n + fx n))))
    fun _ => Q.eqv_refl' _)) (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.ofQ_le (fx2_nonneg n))))
    (R.le_of_eqv (RE.eqvQ [] (e1 := .add (.const 1) (.neg (.const 0))) (e2 := .const 1) (by decide +kernel))))

theorem fta2_one_add_sub : ∀ {n : Nat}, 1 ≤ n → 1 + (n - 1) = n
  | _ + 1, _ => Nat.add_comm 1 _

/-- `q ≤ r` for `n ≥ 1`. -/
theorem fq_le_fr1 {n : Nat} (hn : 1 ≤ n) : R.Le (R.ofQ (fq n)) (R.ofQ (fr n)) := by
  have hr0 : R.Le (R.ofQ 0) (R.ofQ (fr n)) := R.ofQ_le (Q.le_of_lt (fr_pos hn))
  have h := R.pw_anti hr0 (fr_le_one n) 1 (n - 1)
  rw [fta2_one_add_sub hn] at h
  exact R.le_trans (fq_le_fr n) (R.le_trans h (R.le_of_eqv (RE.eqvQ [R.ofQ (fr n)] (e1 := .mul (.const 1) (.var 0))
    (e2 := .var 0) (by decide +kernel))))

theorem one_le_fK (n : Nat) : R.Le (R.ofQ 1) (R.ofQ (qn (fK n))) :=
  R.ofQ_le (Q.ofZ_le (Z.ofNat_le (Nat.succ_le_succ (Nat.zero_le _))))

/-- The modulus: `μ k = 2M K (k+1) K` (irreducible: unfolding it in the elaborator multiplies out `kEll n`). -/
@[irreducible] def fmod (p : List C) (n k : Nat) : Nat := 2 * fM p * fK n * (k + 1) * fK n

theorem fmod_def (p : List C) (n k : Nat) : fmod p n k = 2 * fM p * fK n * (k + 1) * fK n := by unfold fmod; rfl

theorem fta2_mod_re (k M K : Nat) :
    Q.Eqv (qn (k + 1) * (qn (2 * M) * qn (4 * K + 2)))
      (0 + qn (2 * M * (4 * K + 2) * (k + 1) * (4 * K + 2)) * invSucc (4 * K + 1)) := by pring

theorem fmod_eq (p : List C) (n k : Nat) :
    R.Eqv (R.ofQ (qn (k + 1)) * (R.ofQ (qn (2 * fM p)) * R.ofQ (qn (fK n))))
      (R.ofQ 0 + R.ofQ (qn (fmod p n k)) * R.ofQ (fx n)) :=
  RE.eqv [] (e1 := .mul (.const (qn (k + 1))) (.mul (.const (qn (2 * fM p))) (.const (qn (fK n)))))
    (e2 := .add (.const 0) (.mul (.const (qn (fmod p n k))) (.const (fx n)))) fun _ => by
      show Q.Eqv (qn (k + 1) * (qn (2 * fM p) * qn (fK n))) (0 + qn (fmod p n k) * fx n)
      rw [fmod_def]; exact fta2_mod_re k (fM p) (n * (kEll n + 1))

theorem fta2_le_add {m : Nat} : ∀ {k : Nat}, m ≤ k → ∃ d, k = m + d
  | _, .refl => ⟨0, rfl⟩
  | _, .step h => match fta2_le_add h with
    | ⟨d, e⟩ => ⟨d + 1, congrArg Nat.succ e⟩

/-- **The modulus works**: `2M K sᵐ ≤ 1/(k+1)` from `m ≥ μ k`. -/
theorem fmod_le (p : List C) (n k : Nat) {m : Nat} (hm : fmod p n k ≤ m) :
    R.Le ((R.ofQ (qn (2 * fM p)) * R.ofQ (qn (fK n))) * R.pw (R.ofQ (fs n)) m) (R.ofQ (invSucc k)) := by
  have hs0 := fs_nonneg n
  have hanti : R.Le (R.pw (R.ofQ (fs n)) m) (R.pw (R.ofQ (fs n)) (fmod p n k)) := by
    obtain ⟨d, e⟩ := fta2_le_add hm
    rw [e]; exact R.pw_anti hs0 (fs_le_one n) _ d
  have hl := pw_mul_lin_le (fx_nonneg n) (fx_le_one n) (fmod p n k)
  have hl1 : R.Le (R.ofQ 0) (R.ofQ 1 + R.ofQ (qn (fmod p n k)) * R.ofQ (fx n)) :=
    R.add_nn (R.ofQ_le (by decide)) (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) (fx_nonneg n))
  have hl' := R.le_trans (R.mul_le_mul_right_r (R.le_of_eqv (R.pw_respects (fs_eq n) (fmod p n k))) hl1) hl
  have hP := R.pw_nonneg hs0 (fmod p n k)
  have hA : R.Le (R.ofQ (qn (k + 1)) * (R.ofQ (qn (2 * fM p)) * R.ofQ (qn (fK n))))
      (R.ofQ 1 + R.ofQ (qn (fmod p n k)) * R.ofQ (fx n)) :=
    R.le_trans (R.le_of_eqv (fmod_eq p n k)) (R.add_le_add (R.ofQ_le (by decide)) (R.le_refl _))
  have hCK : R.Le (R.ofQ 0) (R.ofQ (qn (2 * fM p)) * R.ofQ (qn (fK n))) :=
    R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) (R.ofQ_le (Q.ofNat_nonneg _))
  have h1 : R.Le (((R.ofQ (qn (2 * fM p)) * R.ofQ (qn (fK n))) * R.pw (R.ofQ (fs n)) m) * R.ofQ (qn (k + 1))) (R.ofQ 1) := by
    refine R.le_trans (R.mul_le_mul_right_r (R.mul_le_mul_left' hCK hanti) (R.ofQ_le (Q.ofNat_nonneg _)))
      (R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.mul_le_mul_left' hP hA) hl'))
    exact RE.eqvQ [R.ofQ (qn (2 * fM p)) * R.ofQ (qn (fK n)), R.pw (R.ofQ (fs n)) (fmod p n k), R.ofQ (qn (k + 1))]
      (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2))
      (e2 := .mul (.var 1) (.mul (.var 2) (.var 0))) (by decide +kernel)
  exact R.le_trans (le_mul_invSucc h1) (R.le_of_eqv (RE.eqvQ [R.ofQ (invSucc k)] (e1 := .mul (.const 1) (.var 0))
    (e2 := .var 0) (by decide +kernel)))

/-- The ball radius `ρ = 2M K + 1`. -/
abbrev fρ (p : List C) (n : Nat) : R := R.ofQ (qn (fRad p n)) + R.ofQ 1

theorem fρ_nonneg (p : List C) (n : Nat) : R.Le (R.ofQ 0) (fρ p n) :=
  R.add_nn (R.ofQ_le (Q.ofNat_nonneg _)) (R.ofQ_le (by decide))

theorem fta2_small_re (B k : Nat) :
    Q.Eqv (qn B * (invSucc k + invSucc k) + invSucc k) (0 + qn (2 * B + 1) * invSucc k) := by pring

section It
variable {p : List C} {n : Nat} (hn : 1 ≤ n) (hlen : p.length = n + 1) (hlead : Eqv (pcoef p n) (ofR (R.ofQ 1)))

/-- **Kneser's iteration** `z₀ = 0, zᵢ₊₁ = zᵢ + wᵢ`. -/
def fiter : (i : Nat) → FState p n i
  | 0 => finit p n
  | i + 1 => (fstep hn hlen hlead (fiter i)).1

include hn hlen hlead

theorem fiter_step (i : Nat) : R.Le (n1 ((fiter hn hlen hlead (i + 1)).z + -(fiter hn hlen hlead i).z))
    (R.ofQ (qn (2 * fM p)) * R.pw (R.ofQ (fs n)) i) :=
  (fstep hn hlen hlead (fiter hn hlen hlead i)).2

/-- The tail `‖z_{i+d} − zᵢ‖ ≤ 2M sⁱ Σ_{l<d} sˡ`. -/
theorem ftail (i : Nat) : ∀ d, R.Le (n1 ((fiter hn hlen hlead (i + d)).z + -(fiter hn hlen hlead i).z))
    (R.ofQ (qn (2 * fM p)) * R.pw (R.ofQ (fs n)) i * gsumR (R.ofQ (fs n)) d)
  | 0 => R.le_trans (R.le_of_eqv (n1_zero_eqv (sub_self_zero _))) (R.le_of_eqv (RE.eqvQ
      [R.ofQ (qn (2 * fM p)) * R.pw (R.ofQ (fs n)) i] (e1 := .const 0) (e2 := .mul (.var 0) (.const 0)) (by decide +kernel)))
  | d + 1 => by
    have h1 := fiter_step hn hlen hlead (i + d)
    have ih := ftail i d
    refine R.le_trans (R.le_of_eqv (n1_respects (sub_split_eqv _ (fiter hn hlen hlead (i + d)).z _)))
      (R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add h1 ih) (R.le_of_eqv ?_)))
    refine R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) (R.pw_add _ i d)) (R.eqv_refl _)) ?_
    exact RE.eqvQ [R.ofQ (qn (2 * fM p)), R.pw (R.ofQ (fs n)) i, R.pw (R.ofQ (fs n)) d, gsumR (R.ofQ (fs n)) d]
      (e1 := .add (.mul (.var 0) (.mul (.var 1) (.var 2))) (.mul (.mul (.var 0) (.var 1)) (.var 3)))
      (e2 := .mul (.mul (.var 0) (.var 1)) (.add (.var 3) (.var 2))) (by decide +kernel)

theorem ftail_le (i d : Nat) : R.Le (n1 ((fiter hn hlen hlead (i + d)).z + -(fiter hn hlen hlead i).z))
    ((R.ofQ (qn (2 * fM p)) * R.ofQ (qn (fK n))) * R.pw (R.ofQ (fs n)) i) := by
  have h0 := R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg (2 * fM p))) (R.pw_nonneg (fs_nonneg n) i)
  refine R.le_trans (ftail hn hlen hlead i d) (R.le_trans (R.mul_le_mul_left' h0 (fgsum_le n d)) (R.le_of_eqv ?_))
  exact RE.eqvQ [R.ofQ (qn (2 * fM p)), R.pw (R.ofQ (fs n)) i, R.ofQ (qn (fK n))]
    (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.mul (.var 0) (.var 2)) (.var 1)) (by decide +kernel)

/-- **The iteration is Cauchy**, with modulus `μ k = 2M K² (k+1)`. -/
def fseq : CauchySeq where
  zs i := (fiter hn hlen hlead i).z
  μ k := fmod p n k
  cauchy k i j hi hj := by
    rcases Nat.le_total i j with h | h
    · obtain ⟨d, e⟩ := fta2_le_add h
      subst e
      exact R.le_trans (R.le_of_eqv (n1_sub_comm _ _)) (R.le_trans (ftail_le hn hlen hlead i d) (fmod_le p n k hi))
    · obtain ⟨d, e⟩ := fta2_le_add h
      subst e
      exact R.le_trans (ftail_le hn hlen hlead j d) (fmod_le p n k hj)

/-- The values `‖p(zᵢ)‖ ≤ 2M sⁱ`. -/
theorem fval (i : Nat) : R.Le (n1 (peval p (fiter hn hlen hlead i).z)) (R.ofQ (qn (2 * fM p)) * R.pw (R.ofQ (fs n)) i) :=
  norm_le_of_fr hn (Nat.succ_pos _) (R.le_trans (fiter hn hlen hlead i).hp (R.mul_le_mul_left' (R.ofQ_le (Q.ofNat_nonneg _))
    (R.pw_mono (fq_nonneg n) (fq_le_fr1 hn) i)))

theorem fz_ball (i : Nat) : R.Le (n1 (fiter hn hlen hlead i).z) (fρ p n) :=
  R.le_trans (fstate_rad _) (R.le_trans (R.le_of_eqv (RE.eqvQ [R.ofQ (qn (fRad p n))] (e1 := .var 0)
    (e2 := .add (.var 0) (.const 0)) (by decide +kernel))) (R.add_le_add (R.le_refl _) (R.ofQ_le (by decide))))

theorem flim_ball : R.Le (n1 (fseq hn hlen hlead).lim) (fρ p n) := by
  have h1 : R.Le (n1 ((fiter hn hlen hlead (fmod p n 1)).z + -(fseq hn hlen hlead).lim)) (R.ofQ (invSucc 1 + invSucc 1)) :=
    (fseq hn hlen hlead).lim_spec 1 (fmod p n 1) (Nat.le_refl _)
  have h1' : R.Le (n1 ((fseq hn hlen hlead).lim + -(fiter hn hlen hlead (fmod p n 1)).z)) (R.ofQ (invSucc 1 + invSucc 1)) :=
    R.le_trans (R.le_of_eqv (n1_sub_comm _ _)) h1
  have h2 := fstate_rad (fiter hn hlen hlead (fmod p n 1))
  have h3 : R.Le (n1 (fseq hn hlen hlead).lim)
      (n1 ((fseq hn hlen hlead).lim + -(fiter hn hlen hlead (fmod p n 1)).z) + n1 (fiter hn hlen hlead (fmod p n 1)).z) :=
    R.le_trans (R.le_of_eqv (n1_respects (fadd_sub_cancel'' _ _))) (n1_add_le _ _)
  have h4 := R.add_le_add h1' h2
  have h5 : R.Le (R.ofQ (invSucc 1 + invSucc 1) + R.ofQ (qn (fRad p n))) (fρ p n) :=
    R.le_trans (R.add_le_add (R.ofQ_le (show Q.Le (invSucc 1 + invSucc 1) 1 by decide)) (R.le_refl _))
      (R.le_of_eqv (RE.eqvQ [R.ofQ (qn (fRad p n))] (e1 := .add (.const 1) (.var 0)) (e2 := .add (.var 0) (.const 1))
        (by decide +kernel)))
  exact R.le_trans h3 (R.le_trans h4 h5)

/-- The approximate root: `‖p(z*)‖ ≤ (2B + 1)/(k+1)` for every `k`. -/
theorem flim_small (k : Nat) : R.Le (n1 (peval p (fseq hn hlen hlead).lim))
    (R.ofQ 0 + R.ofQ (qn (2 * R.bound (Lp p (fρ p n)) + 1) * invSucc k)) := by
  have hρ := fρ_nonneg p n
  have hi := (fseq hn hlen hlead).lim_spec k (fmod p n k) (Nat.le_refl _)
  have hzi := fz_ball hn hlen hlead (fmod p n k)
  have hL := flim_ball hn hlen hlead
  have hlip := peval_lip hρ p _ _ hL hzi
  have hv := R.le_trans (fval hn hlen hlead (fmod p n k)) (R.le_trans (R.le_of_eqv (RE.eqvQ
      [R.ofQ (qn (2 * fM p)), R.pw (R.ofQ (fs n)) (fmod p n k)] (e1 := .mul (.var 0) (.var 1))
      (e2 := .mul (.mul (.var 0) (.const 1)) (.var 1)) (by decide +kernel)))
    (R.le_trans (R.mul_le_mul_right_r (R.mul_le_mul_left' (R.ofQ_le (Q.ofNat_nonneg _)) (one_le_fK n))
      (R.pw_nonneg (fs_nonneg n) _)) (fmod_le p n k (Nat.le_refl _))))
  have hB : R.Le (Lp p (fρ p n)) (R.ofQ (qn (R.bound (Lp p (fρ p n))))) :=
    R.le_trans (R.le_abs_self' _) (R.abs_le_bound _)
  have hd : R.Le (n1 ((fseq hn hlen hlead).lim + -(fiter hn hlen hlead (fmod p n k)).z)) (R.ofQ (invSucc k + invSucc k)) :=
    R.le_trans (R.le_of_eqv (n1_sub_comm _ _)) hi
  refine R.le_trans (R.le_of_eqv (n1_respects (fadd_sub_cancel'' _ (peval p (fiter hn hlen hlead (fmod p n k)).z))))
    (R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans hlip
      (rmul_le2 hB hd (R.ofQ_le (Q.ofNat_nonneg _)) (n1_nonneg _))) hv) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.mul (.const (qn (R.bound (Lp p (fρ p n))))) (.const (invSucc k + invSucc k))) (.const (invSucc k)))
    (e2 := .add (.const 0) (.const (qn (2 * R.bound (Lp p (fρ p n)) + 1) * invSucc k))) fun _ => fta2_small_re _ k

/-- **The fundamental theorem of algebra**: a monic polynomial of degree `n ≥ 1` has a root, computed
  as the limit of Kneser's iteration. -/
def fta : {z : C // Eqv (peval p z) (ofR (R.ofQ 0))} :=
  ⟨(fseq hn hlen hlead).lim, eqv_zero_of_n1 (R.le_trans (R.le_of_le_add_small (flim_small hn hlen hlead))
    (R.le_refl _))⟩

end It

end C

end TDLean.PureReal
