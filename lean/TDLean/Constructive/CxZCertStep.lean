/-
  TDLean.Constructive.CxZCertStep -- **a chain of Hurwitz centres for `ξ`** (follow-up 6e (d), stage 4b; W813).

  A step moves a coordinate `x` towards a target `t` by `zcClamp h (t − x)` (at most `h`), then by an extra
  `δ ∈ [0, e]` (the position of the chosen candidate, `e < h`). **`Cx.zc_step1`**: if `|t − x| ≤ (N+1)(h − e) + h`
  before, then `|t − x'| ≤ N(h − e) + h` after; so `N + 1` steps bring the coordinate within `h` of the target.
  The proofs are rational certificates (`Cx.zc_cert`: `b − a` is a sum of nonnegative terms).

  * **`Cx.xiHur`**: the Hurwitz family of `ξ` at a rational centre (`hurM` with the data of `Cx.xiCB`).
  * **`Cx.zc_xstep`**: from a centre with a rate `‖ξ(c)‖ ≥ 1/(z+1)`, the candidate of `Cx.hur_cand` (moved towards the
    target by at most `1/10` window units per coordinate, plus `≤ 5/64` along the real axis) is a new centre with a rate.
  * **`Cx.zc_chain`**: `N + 1` steps bring both offsets `(t − x)(16m'+16)` within `1/10`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZCertPig

namespace TDLean.Constructive

open Q

set_option linter.style.longLine false

namespace Cx

/-- The clamped move `max(−h, min(h, d))`. -/
def zcClamp (h d : Q) : Q := if Q.Le h d then h else if Q.Le d (-h) then -h else d

theorem zc_cert {a b X : Q} (e : Q.Eqv (b + -a) X) (hX : Q.Le 0 X) : Q.Le a b :=
  Q.le_of_eqv_of_le (show Q.Eqv (a + 0) a by qeq) (Q.le_of_le_of_eqv (qadd_l a hX)
    (Q.eqv_trans (Q.add_respects (Q.eqv_refl a) (Q.eqv_symm e)) (by qeq)))

theorem zc_nn {a b : Q} (h : Q.Le a b) : Q.Le 0 (b + -a) :=
  Q.le_of_eqv_of_le (show Q.Eqv (a + -a) 0 by qeq) (Q.add_le_add h (Q.le_refl (-a)))

/-- **One coordinate of a step.** -/
theorem zc_step1 {d h e δ : Q} {N : Nat} (he0 : Q.Le 0 e) (heh : Q.Le e h) (hδ0 : Q.Le 0 δ) (hδ : Q.Le δ e)
    (hd : Q.Le (Q.abs d) (mq (N + 1) * (h + -e) + h)) :
    Q.Le (Q.abs (d + -zcClamp h d + -δ)) (mq N * (h + -e) + h) := by
  have hb := qabs_lo hd
  have hA : Q.Le 0 (mq (N + 1) * (h + -e) + h + -d) := zc_nn hb.2
  have hA' : Q.Le 0 (d + -(-(mq (N + 1) * (h + -e) + h))) := zc_nn hb.1
  have hhe : Q.Le 0 (h + -e) := zc_nn heh
  have hP : Q.Le 0 (mq N * (h + -e)) := Q.mul_nonneg (ofInt_nonneg _) hhe
  have h0 : Q.Le 0 h := Q.le_trans he0 heh
  have hed : Q.Le 0 (e + -δ) := zc_nn hδ
  unfold zcClamp
  split
  · rename_i h1
    have hdh : Q.Le 0 (d + -h) := zc_nn h1
    refine Q.abs_le_of_bounds (zc_cert (X := (mq (N + 1) * (h + -e) + h + -d) + e + δ) (by qeq)
      (Q.add_nonneg (Q.add_nonneg hA he0) hδ0)) (zc_cert (X := (d + -h) + (h + -e) + (e + -δ) + mq N * (h + -e)) (by qeq)
      (Q.add_nonneg (Q.add_nonneg (Q.add_nonneg hdh hhe) hed) hP))
  · split
    · rename_i _ h2
      have hdh : Q.Le 0 (-h + -d) := zc_nn h2
      refine Q.abs_le_of_bounds (zc_cert (X := mq N * (h + -e) + (-h + -d) + h + δ) (by qeq)
        (Q.add_nonneg (Q.add_nonneg (Q.add_nonneg hP hdh) h0) hδ0)) (zc_cert (X := (d + -(-(mq (N + 1) * (h + -e) + h))) + (e + -δ)) (by qeq)
        (Q.add_nonneg hA' hed))
    · refine Q.abs_le_of_bounds (zc_cert (X := mq N * (h + -e) + h + δ) (by qeq)
        (Q.add_nonneg (Q.add_nonneg hP h0) hδ0)) (zc_cert (X := mq N * (h + -e) + (h + -e) + (e + -δ)) (by qeq)
        (Q.add_nonneg (Q.add_nonneg hP hhe) hed))

theorem zc_clamp_abs {h d : Q} (h0 : Q.Le 0 h) : Q.Le (Q.abs (zcClamp h d)) h := by
  unfold zcClamp
  split
  · exact Q.abs_le_of_bounds (Q.le_refl _) (zc_cert (X := h + h) (by qeq) (Q.add_nonneg h0 h0))
  · split
    · rename_i _ _
      exact Q.abs_le_of_bounds (zc_cert (X := h + h) (by qeq) (Q.add_nonneg h0 h0)) (Q.le_refl _)
    · rename_i h1 h2
      exact Q.abs_le_of_bounds (Q.le_of_lt (Q.lt_of_not_le h1)) (Q.le_of_lt (Q.lt_of_not_le h2))

/-! ## The step for `ξ` -/

/-- A natural bound for a rational. -/
def qCeil (q : Q) : Nat := q.num.natAbs

theorem le_qCeil (q : Q) : Q.Le q (mq (qCeil q)) := by
  unfold qCeil mq ofInt Q.Le
  have h1 := q.den_pos
  have h2 : q.num ≤ (q.num.natAbs : Int) := Int.le_natAbs
  have h3 : (0 : Int) ≤ (q.num.natAbs : Int) := Int.natCast_nonneg _
  simp only [Int.mul_one]
  have h4 : (q.num.natAbs : Int) * 1 ≤ (q.num.natAbs : Int) * (q.den : Int) :=
    Int.mul_le_mul_of_nonneg_left (by omega) h3
  omega

/-- A ball containing the disc at `σ + iy₀`. -/
abbrev zcBall (σ y0 : Q) (m' : Nat) : Nat := qCeil (Q.abs σ + Q.abs y0 + mq 4 * rho m')

/-- **The Hurwitz family of `ξ`** at the rational centre `σ + iy₀` (ball `S`, disc index `m'`, centre rate `z`). -/
def xiHur {σ y0 : Q} {m' S : Nat} (hS : Q.Le (Q.abs σ + Q.abs y0 + mq 4 * rho m') (mq S)) {z : Nat}
    (hg : R.Le (R.ofQ (invSucc z)) (norm (Xi (ctr σ y0)))) : HurM (hGv Xi (ctr σ y0) m') :=
  hurM (F := Xi) (F' := Xid) (z0 := ctr σ y0) (m' := m') (ωF := (Xi_hasDeriv S).1)
    (ωu := fun k => (Xi_hasDeriv S).1 0 + (XB' S + 1) * (k + 1)) (BF := XB S) (BF' := XB' S) (X := XB S)
    (fun k a h ha hah hh => (Xi_hasDeriv S).2 k a h (zc_db_ball hS ha) (zc_db_ball hS hah) hh)
    (fun e => Xi_respects e) (fun e => Xid_respects e)
    (fun w hw => Xi_bd (zc_db_ball hS hw)) (fun w hw => Xid_bd (zc_db_ball hS hw))
    (fun k a b ha hb hab => Xi_ucs S k a b (zc_db_ball hS (gds_db ha)) (zc_db_ball hS (gds_db hb)) hab)
    (fun w hw => Xi_bd (zc_db_ball hS (gds_db hw))) (one_le_XB S) hg (hS0 z (XB S))

/-- Step size `1/10` and candidate span `5/64` (in window units). -/
abbrev zh0 : Q := invSucc 9
abbrev ze0 : Q := mq 5 * invSucc 63

/-- The offset to the target, in window units: `(t − x)(16m'+16)`. -/
abbrev zcD (m' : Nat) (t x : Q) : Q := (t + -x) * mq (16 * m' + 16)

theorem zc_ctr_eqv (σ y0 r a b : Q) : Eqv (ctr σ y0 + ofR (R.ofQ r) * ctr a b) (ctr (σ + r * a) (y0 + r * b)) :=
  ⟨RE.eqv [] (e1 := .add (.const σ) (.add (.mul (.const r) (.const a)) (.neg (.mul (.const 0) (.const b)))))
      (e2 := .const (σ + r * a)) fun _ => by qrc,
   RE.eqv [] (e1 := .add (.const y0) (.add (.mul (.const r) (.const b)) (.mul (.const 0) (.const a))))
      (e2 := .const (y0 + r * b)) fun _ => by qrc⟩

theorem zc_span (B k : Nat) (hk : k ≤ B) : Q.Le (mq k * cs (4 * (16 * B + 27) + 3)) ze0 := by
  unfold cs ze0 mq ofInt invSucc Q.Le; simp only [mul_num, mul_den]; push_cast; omega

theorem zc_win {u δ y : Q} (hu : Q.Le (Q.abs u) zh0) (hy : Q.Le (Q.abs y) zh0) (hδ0 : Q.Le 0 δ) (hδ : Q.Le δ ze0) :
    hWin.In (ctr (u + δ) y) := by
  have bu := qabs_lo hu
  have by' := qabs_lo hy
  have c1 : Q.Le 0 (q920 + -zh0 + -ze0) := by unfold q920 zh0 ze0 Q.Le mq ofInt invSucc; decide
  have c2 : Q.Le 0 (q920 + -zh0) := by unfold q920 zh0 Q.Le invSucc; decide
  show (R.Le (R.ofQ (-q920)) (R.ofQ (u + δ)) ∧ R.Le (R.ofQ (u + δ)) (R.ofQ q920)) ∧
    (R.Le (R.ofQ (-q920)) (R.ofQ y) ∧ R.Le (R.ofQ y) (R.ofQ q920))
  refine ⟨⟨R.ofQ_le ?_, R.ofQ_le ?_⟩, R.ofQ_le ?_, R.ofQ_le ?_⟩
  · exact zc_cert (X := (u + -(-zh0)) + δ + (q920 + -zh0)) (by qeq) (Q.add_nonneg (Q.add_nonneg (zc_nn bu.1) hδ0) c2)
  · exact zc_cert (X := (zh0 + -u) + (ze0 + -δ) + (q920 + -zh0 + -ze0)) (by qeq)
      (Q.add_nonneg (Q.add_nonneg (zc_nn bu.2) (zc_nn hδ)) c1)
  · exact zc_cert (X := (y + -(-zh0)) + (q920 + -zh0)) (by qeq) (Q.add_nonneg (zc_nn by'.1) c2)
  · exact zc_cert (X := (zh0 + -y) + (q920 + -zh0)) (by qeq) (Q.add_nonneg (zc_nn by'.2) c2)

/-- **One step of the chain**: from a centre with a rate, a new centre with a rate, one unit closer to the target. -/
theorem zc_xstep (m' : Nat) (tr ti σ y0 : Q) {z N : Nat} (hg : R.Le (R.ofQ (invSucc z)) (norm (Xi (ctr σ y0))))
    (hx : Q.Le (Q.abs (zcD m' tr σ)) (mq (N + 1) * (zh0 + -ze0) + zh0))
    (hy : Q.Le (Q.abs (zcD m' ti y0)) (mq (N + 1) * (zh0 + -ze0) + zh0)) :
    ∃ σ' y0' z', R.Le (R.ofQ (invSucc z')) (norm (Xi (ctr σ' y0'))) ∧
      Q.Le (Q.abs (zcD m' tr σ')) (mq N * (zh0 + -ze0) + zh0) ∧ Q.Le (Q.abs (zcD m' ti y0')) (mq N * (zh0 + -ze0) + zh0) := by
  have hS := le_qCeil (Q.abs σ + Q.abs y0 + mq 4 * rho m')
  let H := xiHur (m' := m') hS hg
  have hh0 : Q.Le 0 zh0 := invSucc_nonneg _
  have he0 : Q.Le 0 ze0 := Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)
  have heh : Q.Le ze0 zh0 := by unfold ze0 zh0 Q.Le mq ofInt invSucc; decide
  have hwin : ∀ k, k ≤ H.B → H.W.In (cand (4 * Sc H.S0 0 + 3) (zcClamp zh0 (zcD m' tr σ)) (zcClamp zh0 (zcD m' ti y0)) k) :=
    fun k hk => zc_win (zc_clamp_abs hh0) (zc_clamp_abs hh0) (Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg (ofInt_nonneg _)
      (invSucc_nonneg _))) (zc_span H.B k hk)
  obtain ⟨k, hk, hb⟩ := hur_cand H _ _ hwin
  have hδ := zc_span H.B k hk
  refine ⟨σ + invSucc (16 * m' + 15) * (zcClamp zh0 (zcD m' tr σ) + mq k * cs (4 * Sc H.S0 0 + 3)),
    y0 + invSucc (16 * m' + 15) * zcClamp zh0 (zcD m' ti y0), H.E 0, ?_, ?_, ?_⟩
  · exact R.le_trans hb (R.le_of_eqv (norm_respects (Xi_respects (zc_ctr_eqv _ _ _ _ _))))
  · have t := zc_step1 (δ := mq k * cs (4 * Sc H.S0 0 + 3)) he0 heh (Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg (ofInt_nonneg _)
      (invSucc_nonneg _))) hδ hx
    refine Q.le_of_eqv_of_le (Q.abs_respects ?_) t
    unfold zcD; qeq
  · have t := zc_step1 (δ := 0) he0 heh (Q.le_refl _) he0 hy
    refine Q.le_of_eqv_of_le (Q.abs_respects ?_) t
    unfold zcD; qeq

/-- **The chain**: `N + 1` steps bring both offsets within `1/10`. -/
theorem zc_chain (m' : Nat) (tr ti : Q) : ∀ (N : Nat) (σ y0 : Q) (z : Nat), R.Le (R.ofQ (invSucc z)) (norm (Xi (ctr σ y0))) →
    Q.Le (Q.abs (zcD m' tr σ)) (mq (N + 1) * (zh0 + -ze0) + zh0) →
    Q.Le (Q.abs (zcD m' ti y0)) (mq (N + 1) * (zh0 + -ze0) + zh0) →
    ∃ σ' y0' z', R.Le (R.ofQ (invSucc z')) (norm (Xi (ctr σ' y0'))) ∧
      Q.Le (Q.abs (zcD m' tr σ')) zh0 ∧ Q.Le (Q.abs (zcD m' ti y0')) zh0
  := by
  intro N
  induction N with
  | zero =>
    intro σ y0 z hg hx hy
    obtain ⟨σ', y0', z', hg', hx', hy'⟩ := zc_xstep m' tr ti σ y0 hg hx hy
    have e : Q.Eqv (mq 0 * (zh0 + -ze0) + zh0) zh0 := by unfold zh0 ze0 mq ofInt invSucc; decide
    exact ⟨σ', y0', z', hg', Q.le_of_le_of_eqv hx' e, Q.le_of_le_of_eqv hy' e⟩
  | succ N ih =>
    intro σ y0 z hg hx hy
    obtain ⟨σ', y0', z', hg', hx', hy'⟩ := zc_xstep m' tr ti σ y0 hg hx hy
    exact ih σ' y0' z' hg' hx' hy'

end Cx

end TDLean.Constructive
