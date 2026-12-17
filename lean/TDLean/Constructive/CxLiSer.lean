/-
  TDLean.Constructive.CxLiSer -- **W1043: the Taylor series of `I(v)` from the theta moments** (move 14, L1(a)).

  With `G_v(u) = e^{vu}ψ(eᵘ)` (`Cx.GV`) and `I(v) = ∫₀^∞ G_v` (`Cx.Iw`), `G_{v₀+h}(u) = e^{hu}G_{v₀}(u)`
  (`Cx.Gv_shift`). Expanding `e^{hu}` with the remainder `‖e^w − Σ_{m≤K} wᵐ/m!‖ ≤ ‖w‖^{K+1}/(K+1)!·e^{‖w‖}`
  (`Cx.exp_remKs`) and `yⁿ/n! ≤ 2⁻ⁿ e^{2y}`, the remainder of the integrand is at most `2^{−(K+1)} e^{3Hu}|G_{v₀}(u)|`
  for `‖h‖ ≤ H`, which decays (`Cx.Gv_wdecay`). Hence, for every `H`,

      **`‖I(v₀ + h) − Σ_{m ≤ K} (hᵐ/m!)·m_m(v₀)‖ ≤ 4·K_{3H}·2^{−(K+1)}`**   (`Cx.ls_iw_ser`),

  `m_m(v₀) = ∫₀^∞ uᵐ G_{v₀}(u) du` (`Cx.liMom`): `I` is entire, and its Taylor coefficients at any `v₀` are the
  moments divided by `m!`, with a geometric remainder on every disc.

  Also: finite sums of half-line integrals with per-term decay constants (`Cx.ls_HInt_dsum`).

  RH is open; nothing here bears on it. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLiPoly
import TDLean.Constructive.CxExpRemK
import TDLean.Constructive.CxMellin
import TDLean.Constructive.CxRescale
import TDLean.Constructive.CxRSRot
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Finite sums of half-line integrals, per-term constants -/

/-- Cumulative decay constants. -/
def lsK (Kf : Nat → Nat) : Nat → Nat
  | 0 => Kf 0
  | M + 1 => lsK Kf M + Kf (M + 1)

theorem ls_rdecay_dsum {f : Nat → R → Cx} {Kf : Nat → Nat} (hD : ∀ m, RDecay (f m) (Kf m)) :
    ∀ M, RDecay (fun u => dsum (fun m => f m u) M) (lsK Kf M)
  | 0 => hD 0
  | M + 1 => rdecay_add (ls_rdecay_dsum hD M) (hD (M + 1))

/-- **Finite sums commute with `∫₀^∞`** (decay constants may depend on the term). -/
theorem ls_HInt_dsum {f : Nat → R → Cx} {ω : Nat → Nat → Nat → Nat} {Kf : Nat → Nat}
    (hU : ∀ m, LocUC (f m) (ω m)) (hD : ∀ m, RDecay (f m) (Kf m)) : ∀ M,
    Eqv (HInt (fun u => dsum (fun m => f m u) M) (locuc_dsum hU M) (ls_rdecay_dsum hD M))
      (dsum (fun m => HInt (f m) (hU m) (hD m)) M)
  | 0 => HInt_congr (locuc_dsum hU 0) (ls_rdecay_dsum hD 0) (hU 0) (hD 0) fun _ => eqv_refl _
  | M + 1 => eqv_trans (HInt_add (locuc_dsum hU M) (ls_rdecay_dsum hD M) (hU (M + 1)) (hD (M + 1))
      (locuc_dsum hU (M + 1)) (ls_rdecay_dsum hD (M + 1)))
      (add_respects (ls_HInt_dsum hU hD M) (eqv_refl _))

/-! ## Rational powers -/

theorem ls_pq_nonneg {q : Q} (hq : Q.Le 0 q) : ∀ k, Q.Le 0 (liPq q k)
  | 0 => by show Q.Le 0 1; decide
  | k + 1 => Q.mul_nonneg (ls_pq_nonneg hq k) hq

theorem ls_pw_mulQ (q : Q) (y : R) : ∀ k, R.Eqv (R.pw (R.ofQ q * y) k) (R.ofQ (liPq q k) * R.pw y k)
  | 0 => RE.eqv [] (e1 := .const 1) (e2 := .mul (.const 1) (.const 1)) fun v => by qr2
  | k + 1 => by
    refine R.eqv_trans (R.mul_respects (ls_pw_mulQ q y k) (R.eqv_refl _)) ?_
    show R.Eqv (R.ofQ (liPq q k) * R.pw y k * (R.ofQ q * y)) (R.ofQ (liPq q k * q) * (R.pw y k * y))
    exact RE.eqv [R.pw y k, y] (e1 := .mul (.mul (.const (liPq q k)) (.var 0)) (.mul (.const q) (.var 1)))
      (e2 := .mul (.const (liPq q k * q)) (.mul (.var 0) (.var 1))) fun v => by qrc

theorem ls_pq_inv2 : ∀ k, Q.Eqv (liPq (invSucc 1) k * liPq (mq 2) k) 1
  | 0 => by decide
  | k + 1 => by
    have ih := ls_pq_inv2 k
    show Q.Eqv (liPq (invSucc 1) k * invSucc 1 * (liPq (mq 2) k * mq 2)) 1
    refine Q.eqv_trans ?_ (Q.eqv_trans (Q.mul_respects ih (Q.eqv_refl (invSucc 1 * mq 2))) ?_)
    · unfold Q.Eqv; simp only [mul_num, mul_den, Int.natCast_mul]; iring
    · unfold Q.Eqv invSucc mq ofInt; decide

/-- **`yⁿ/n! ≤ 2⁻ⁿ e^{2y}`** for `y ≥ 0`. -/
theorem ls_pw_fact2 {y : R} (hy : R.Le (R.ofQ 0) y) (n : Nat) :
    R.Le (R.ofQ (tm (mq 1) n) * R.pw y n) (R.ofQ (liPq (invSucc 1) n) * R.exp (R.ofQ (mq 2) * y)) := by
  have h2y : R.Le (R.ofQ 0) (R.ofQ (mq 2) * y) := R.mul_nonneg (R.ofQ_le (ofInt_nonneg 2)) hy
  have hf := pw_le_fact_exp h2y n
  have hA := ls_pq_nonneg (q := invSucc 1) (invSucc_nonneg 1) n
  have hc0 : Q.Le 0 (tm (mq 1) n * liPq (invSucc 1) n) := Q.mul_nonneg (tm_nonneg 1 n) hA
  have h3 := R.mul_le_mul_left' (R.ofQ_le hc0) (R.le_of_eqv_of_le (R.eqv_symm (ls_pw_mulQ (mq 2) y n)) hf)
  refine R.le_of_eqv_of_le ?_ (R.le_trans h3 (R.le_of_eqv ?_))
  · refine R.eqv_trans (RE.eqv [R.pw y n] (e1 := .mul (.const (tm (mq 1) n)) (.var 0))
      (e2 := .mul (.const (tm (mq 1) n * 1)) (.var 0)) fun v => by qrc) (R.eqv_trans (R.mul_respects
        (R.ofQ_eqv (Q.mul_respects (Q.eqv_refl _) (Q.eqv_symm (ls_pq_inv2 n)))) (R.eqv_refl _)) ?_)
    exact RE.eqv [R.pw y n] (e1 := .mul (.const (tm (mq 1) n * (liPq (invSucc 1) n * liPq (mq 2) n))) (.var 0))
      (e2 := .mul (.const (tm (mq 1) n * liPq (invSucc 1) n)) (.mul (.const (liPq (mq 2) n)) (.var 0)))
      fun v => by qrc
  · refine R.eqv_trans (RE.eqv [R.exp (R.ofQ (mq 2) * y)]
      (e1 := .mul (.const (tm (mq 1) n * liPq (invSucc 1) n)) (.mul (.const (mq (fact n))) (.var 0)))
      (e2 := .mul (.const (liPq (invSucc 1) n * (mq (fact n) * tm (mq 1) n))) (.var 0)) fun v => by qrc)
      (R.eqv_trans (R.mul_respects (R.ofQ_eqv (Q.mul_respects (Q.eqv_refl _) (tm_fact n))) (R.eqv_refl _)) ?_)
    exact RE.eqv [R.exp (R.ofQ (mq 2) * y)] (e1 := .mul (.const (liPq (invSucc 1) n * 1)) (.var 0))
      (e2 := .mul (.const (liPq (invSucc 1) n)) (.var 0)) fun v => by qrc

/-! ## The terms of the series -/

/-- The coefficient `hᵐ/m!`. -/
abbrev lsC (h : Cx) (m : Nat) : Cx := ecoef m * pow h m

/-- The term `(hᵐ/m!)·uᵐ G_{v₀}(u)`. -/
abbrev lsF (v0 h : Cx) (m : Nat) (u : R) : Cx := lsC h m * liMomF v0 m u

theorem lsF_rdecay (v0 h : Cx) (m : Nat) : RDecay (lsF v0 h m) (cxM (lsC h m) * (fact m * gvK (cxM v0) 1)) :=
  rdecay_cmul' (lsC h m) (momF_rdecay v0 m)

theorem ls_pow_ofR (u : R) : ∀ m, Eqv (pow (ofR u) m) (ofR (R.pw u m))
  | 0 => eqv_refl _
  | m + 1 => eqv_trans (mul_respects (ls_pow_ofR u m) (eqv_refl _)) (fe4_rr_alg _ _)

theorem ls_alg4 (a b c d : Cx) : Eqv ((a * b) * (c * d)) ((a * (b * c)) * d) :=
  CE.eqv [a, b, c, d] (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
    (e2 := .mul (.mul (.var 0) (.mul (.var 1) (.var 2))) (.var 3)) (fun v => by cering) (fun v => by cering)

theorem ls_addmul (a b c : Cx) : Eqv ((a + b) * c) (a * c + b * c) :=
  CE.eqv [a, b, c] (e1 := .mul (.add (.var 0) (.var 1)) (.var 2))
    (e2 := .add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 2))) (fun v => by cering) (fun v => by cering)

theorem ls_submul (a b c : Cx) : Eqv (a * c + -(b * c)) ((a + -b) * c) :=
  CE.eqv [a, b, c] (e1 := .add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 2))))
    (e2 := .mul (.add (.var 0) (.neg (.var 1))) (.var 2)) (fun v => by cering) (fun v => by cering)

theorem ls_term_eq (v0 h : Cx) (u : R) (m : Nat) :
    Eqv (lsF v0 h m u) ((ecoef m * pow (h * ofR u) m) * GV v0 u) := by
  have e := eqv_trans (pow_mul h (ofR u) m) (mul_respects (eqv_refl _) (ls_pow_ofR u m))
  exact eqv_trans (ls_alg4 (ecoef m) (pow h m) (ofR (R.pw u m)) (GV v0 u))
    (mul_respects (mul_respects (eqv_refl _) (eqv_symm e)) (eqv_refl _))

theorem ls_psum_mul (z G : Cx) : ∀ K, Eqv (psumN ecoef z K * G) (dsum (fun m => (ecoef m * pow z m) * G) K)
  | 0 => eqv_refl _
  | K + 1 => eqv_trans (ls_addmul _ _ _) (add_respects (ls_psum_mul z G K) (eqv_refl _))

theorem ls_dsum_eq (v0 h : Cx) (u : R) (K : Nat) :
    Eqv (dsum (fun m => lsF v0 h m u) K) (psumN ecoef (h * ofR u) K * GV v0 u) :=
  eqv_trans (dsum_respects (fun m => ls_term_eq v0 h u m) K) (eqv_symm (ls_psum_mul _ _ K))

/-! ## The remainder -/

theorem ls_three (y : R) : R.Eqv (R.ofQ (mq 2) * y + y) (R.ofQ (mq 3) * y) :=
  RE.eqv [y] (e1 := .add (.mul (.const (mq 2)) (.var 0)) (.var 0)) (e2 := .mul (.const (mq 3)) (.var 0))
    fun v => by qrc

/-- **The pointwise remainder**: `‖G_{v₀+h}(u) − Σ_{m≤K} (hᵐ/m!)uᵐG_{v₀}(u)‖ ≤ 2^{−(K+1)} K_{3H} (n+1)^{−2}`
for `u ≥ n`, `‖h‖ ≤ H`. -/
theorem ls_rem_pt (v0 h : Cx) {H : Nat} (hH : R.Le (norm h) (R.ofQ (mq H))) (K : Nat) {n : Nat} {u : R}
    (hu : R.Le (R.ofQ (mq n)) u) :
    R.Le (norm (GV (v0 + h) u + -dsum (fun m => lsF v0 h m u) K))
      (R.ofQ (liPq (invSucc 1) (K + 1) * mq (gvK (cxM v0) (3 * H))) * r2 n) := by
  have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le (ofInt_nonneg _)) hu
  have hy := norm_nonneg (h * ofR u)
  have hw : R.Le (norm (h * ofR u)) (R.ofQ (mq H) * u) :=
    R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_nonneg hH (norm_nonneg _))
      (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_of_eqv (R.eqv_trans (norm_ofR u)
        (R.abs_of_nonneg hu0)))))
  have e1 : Eqv (GV (v0 + h) u + -dsum (fun m => lsF v0 h m u) K)
      ((exp (h * ofR u) + -psumN ecoef (h * ofR u) K) * GV v0 u) :=
    eqv_trans (add_respects (Gv_shift (norm_le_cxM v0) (norm_le_cxM (v0 + h)) hu0)
      (neg_respects (ls_dsum_eq v0 h u K))) (ls_submul _ _ _)
  have r := exp_remKs (h * ofR u) K
  have hA := ls_pq_nonneg (q := invSucc 1) (invSucc_nonneg 1) (K + 1)
  -- tm·yⁿ·eʸ ≤ 2⁻ⁿ e^{2y}·eʸ = 2⁻ⁿ e^{3y} ≤ 2⁻ⁿ e^{3Hu}
  have hb : R.Le (R.ofQ (tm (mq 1) (K + 1)) * (R.pw (norm (h * ofR u)) (K + 1) * R.exp (norm (h * ofR u))))
      (R.ofQ (liPq (invSucc 1) (K + 1)) * R.exp (R.ofQ (mq (3 * H)) * u)) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (tm (mq 1) (K + 1)), R.pw (norm (h * ofR u)) (K + 1),
      R.exp (norm (h * ofR u))] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
      (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2)) fun v => by qring)) ?_
    refine R.le_trans (R.mul_le_mul_nonneg (ls_pw_fact2 hy (K + 1)) (R.exp_nonneg _)) ?_
    refine R.le_trans (R.le_of_eqv (R.eqv_trans (RE.eqv [R.ofQ (liPq (invSucc 1) (K + 1)),
      R.exp (R.ofQ (mq 2) * norm (h * ofR u)), R.exp (norm (h * ofR u))]
      (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 0) (.mul (.var 1) (.var 2)))
      fun v => by qring) (R.mul_respects (R.eqv_refl _) (R.eqv_symm (R.exp_add _ _))))) ?_
    refine R.mul_le_mul_left' (R.ofQ_le hA) (R.exp_mono ?_)
    refine R.le_of_eqv_of_le (ls_three _) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 3)) hw)
      (R.le_of_eqv ?_))
    exact RE.eqv [u] (e1 := .mul (.const (mq 3)) (.mul (.const (mq H)) (.var 0)))
      (e2 := .mul (.const (mq (3 * H))) (.var 0)) fun v => by
        simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv mq ofInt
        simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring
  have hw2 := Gv_wdecay (norm_le_cxM v0) (3 * H) hu
  refine R.le_of_eqv_of_le (norm_respects e1) (R.le_trans (norm_mul_le _ _) (R.le_trans
    (R.mul_le_mul_nonneg (R.le_trans r hb) (norm_nonneg _)) ?_))
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (liPq (invSucc 1) (K + 1)), R.exp (R.ofQ (mq (3 * H)) * u),
    norm (GV v0 u)] (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 0) (.mul (.var 1) (.var 2)))
    fun v => by qring)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le hA) hw2) (R.le_of_eqv ?_))
  exact RE.eqv [r2 n] (e1 := .mul (.const (liPq (invSucc 1) (K + 1))) (.mul (.const (mq (gvK (cxM v0) (3 * H))))
    (.var 0))) (e2 := .mul (.const (liPq (invSucc 1) (K + 1) * mq (gvK (cxM v0) (3 * H)))) (.var 0))
    fun v => by qrc

/-- **The Taylor series of `I(v)` at `v₀`**, with a geometric remainder on `‖h‖ ≤ H`:
`‖I(v₀ + h) − Σ_{m ≤ K} (hᵐ/m!)·m_m(v₀)‖ ≤ 4·K_{3H}·2^{−(K+1)}`. -/
theorem ls_iw_ser (v0 h : Cx) {H : Nat} (hH : R.Le (norm h) (R.ofQ (mq H))) (K : Nat) :
    R.Le (norm (Iw (v0 + h) + -dsum (fun m => lsC h m * liMom v0 m) K))
      (R.ofQ (liPq (invSucc 1) (K + 1) * mq (gvK (cxM v0) (3 * H))) * R.ofQ (mq 4)) := by
  have hU := fun m => locuc_cmul (lsC h m) (momF_locuc v0 m)
  have eS := ls_HInt_dsum hU (fun m => lsF_rdecay v0 h m) K
  have eT : Eqv (dsum (fun m => HInt (lsF v0 h m) (hU m) (lsF_rdecay v0 h m)) K)
      (dsum (fun m => lsC h m * liMom v0 m) K) :=
    dsum_respects (fun m => HInt_cmul (lsC h m) (momF_locuc v0 m) (momF_rdecay v0 m) (hU m)
      (lsF_rdecay v0 h m)) K
  have hc : R.Le (R.ofQ 0) (R.ofQ (liPq (invSucc 1) (K + 1) * mq (gvK (cxM v0) (3 * H)))) :=
    R.ofQ_le (Q.mul_nonneg (ls_pq_nonneg (invSucc_nonneg 1) (K + 1)) (ofInt_nonneg _))
  have d := HInt_diff_le (Gv_locuc (v0 + h) (norm_le_cxM _)) (Gv_rdecay (v0 + h) (norm_le_cxM _))
    (locuc_dsum hU K) (ls_rdecay_dsum (fun m => lsF_rdecay v0 h m) K) hc
    (fun n u hu => ls_rem_pt v0 h hH K hu)
  exact R.le_of_eqv_of_le (norm_respects (add_respects (eqv_refl _) (neg_respects
    (eqv_symm (eqv_trans eS eT))))) d

end Cx

end TDLean.Constructive
