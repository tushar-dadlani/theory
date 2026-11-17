/-
  TDLean.PureReal.CZCertStep308 -- **H366: the chain of Hurwitz centres for `ξ`, with no axioms at all** (from
  `TDLean.Constructive.CxZCertStep`, W813): the clamped move `C.zcClamp` and its one-coordinate estimate
  (`C.zc_step1`), the Hurwitz family of `ξ` at a rational centre (`C.xiHur`), one step towards a target
  (`C.zc_xstep`: a new centre with a rate, one unit closer) and **`C.zc_chain`**: `N + 1` steps bring both offsets
  within `1/10`. The natural bound `C.qCeil` of a rational is `R.bound` (pure `Q.num` is a `Z`).

  Guards: `TDLean/Audit/PureRealWave466.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CZCertPig308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

theorem zs_abs_le {x b : Q} (h2 : Q.Le x b) (h1 : Q.Le (-b) x) : Q.Le (Q.abs x) b := by
  refine R.le_of_ofQ_le (R.le_trans (R.le_of_eqv (R.eqv_symm (R.abs_ofQ_eqv x))) (R.abs_le_of_both' (R.ofQ_le h2) ?_))
  refine R.le_trans (R.neg_le_neg (R.ofQ_le h1)) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .neg (.const (-b))) (e2 := .const b) fun _ => by dsimp only [RE.ev]; pring


/-- The clamped move `max(−h, min(h, d))`. -/
def zcClamp (h d : Q) : Q := if Q.Le h d then h else if Q.Le d (-h) then -h else d

theorem zc_cert {a b X : Q} (e : Q.Eqv (b + -a) X) (hX : Q.Le 0 X) : Q.Le a b :=
  Q.le_of_eqv_of_le (show Q.Eqv (a + 0) a by pring) (Q.le_of_le_of_eqv (Q.add_le_add (Q.le_refl a) hX)
    (Q.eqv_trans' (Q.add_respects (Q.eqv_refl' a) (Q.eqv_symm' e)) (by pring)))

theorem zc_nn {a b : Q} (h : Q.Le a b) : Q.Le 0 (b + -a) :=
  Q.le_of_eqv_of_le (show Q.Eqv (a + -a) 0 by pring) (Q.add_le_add h (Q.le_refl (-a)))

/-- **One coordinate of a step.** -/
theorem zc_step1 {d h e δ : Q} {N : Nat} (he0 : Q.Le 0 e) (heh : Q.Le e h) (hδ0 : Q.Le 0 δ) (hδ : Q.Le δ e)
    (hd : Q.Le (Q.abs d) (qn (N + 1) * (h + -e) + h)) :
    Q.Le (Q.abs (d + -zcClamp h d + -δ)) (qn N * (h + -e) + h) := by
  have hb := qabs_lo hd
  have hA : Q.Le 0 (qn (N + 1) * (h + -e) + h + -d) := zc_nn hb.2
  have hA' : Q.Le 0 (d + -(-(qn (N + 1) * (h + -e) + h))) := zc_nn hb.1
  have hhe : Q.Le 0 (h + -e) := zc_nn heh
  have hP : Q.Le 0 (qn N * (h + -e)) := Q.mul_nonneg (Q.ofNat_nonneg _) hhe
  have h0 : Q.Le 0 h := Q.le_trans he0 heh
  have hed : Q.Le 0 (e + -δ) := zc_nn hδ
  unfold zcClamp
  by_cases h1 : Q.Le h d
  · rw [if_pos h1]
    have hdh : Q.Le 0 (d + -h) := zc_nn h1
    refine zs_abs_le (zc_cert (X := (qn (N + 1) * (h + -e) + h + -d) + e + δ) (by pring)
      (Q.add_nonneg (Q.add_nonneg hA he0) hδ0)) (zc_cert (X := (d + -h) + (h + -e) + (e + -δ) + qn N * (h + -e)) (by pring)
      (Q.add_nonneg (Q.add_nonneg (Q.add_nonneg hdh hhe) hed) hP))
  · rw [if_neg h1]
    by_cases h2 : Q.Le d (-h)
    · rw [if_pos h2]
      have hdh : Q.Le 0 (-h + -d) := zc_nn h2
      refine zs_abs_le (zc_cert (X := qn N * (h + -e) + (-h + -d) + h + δ) (by pring)
        (Q.add_nonneg (Q.add_nonneg (Q.add_nonneg hP hdh) h0) hδ0)) (zc_cert (X := (d + -(-(qn (N + 1) * (h + -e) + h))) + (e + -δ)) (by pring)
        (Q.add_nonneg hA' hed))
    · rw [if_neg h2]
      refine zs_abs_le (zc_cert (X := qn N * (h + -e) + h + δ) (by pring)
        (Q.add_nonneg (Q.add_nonneg hP h0) hδ0)) (zc_cert (X := qn N * (h + -e) + (h + -e) + (e + -δ)) (by pring)
        (Q.add_nonneg (Q.add_nonneg hP hhe) hed))

theorem zc_clamp_abs {h d : Q} (h0 : Q.Le 0 h) : Q.Le (Q.abs (zcClamp h d)) h := by
  unfold zcClamp
  by_cases h1 : Q.Le h d
  · rw [if_pos h1]; exact zs_abs_le (Q.le_refl _) (zc_cert (X := h + h) (by pring) (Q.add_nonneg h0 h0))
  · rw [if_neg h1]
    by_cases h2 : Q.Le d (-h)
    · rw [if_pos h2]
      exact zs_abs_le (zc_cert (X := h + h) (by pring) (Q.add_nonneg h0 h0)) (Q.le_refl _)
    · rw [if_neg h2]
      exact zs_abs_le (Q.le_of_lt (Q.lt_of_not_le h1)) (Q.le_of_lt (Q.lt_of_not_le h2))

/-! ## The step for `ξ` -/

/-- A natural bound for a rational. -/
def qCeil (q : Q) : Nat := R.bound (R.ofQ q)

theorem le_qCeil (q : Q) : Q.Le q (qn (qCeil q)) := R.le_of_ofQ_le (le_bound_mq (R.ofQ q))

/-- A ball containing the disc at `σ + iy₀`. -/
abbrev zcBall (σ y0 : Q) (m' : Nat) : Nat := qCeil (Q.abs σ + Q.abs y0 + qn 4 * rho m')

/-- **The Hurwitz family of `ξ`** at the rational centre `σ + iy₀` (ball `S`, disc index `m'`, centre rate `z`). -/
noncomputable def xiHur {σ y0 : Q} {m' S : Nat} (hS : Q.Le (Q.abs σ + Q.abs y0 + qn 4 * rho m') (qn S)) {z : Nat}
    (hg : R.Le (R.ofQ (invSucc z)) (n1 (Xi (ctr σ y0)))) : HurM (hGv Xi (ctr σ y0) m') :=
  hurM (F := Xi) (F' := Xid) (z0 := ctr σ y0) (m' := m') (ωF := (Xi_hasDeriv S).1)
    (ωu := fun k => (Xi_hasDeriv S).1 0 + (XB' S + 1) * (k + 1)) (BF := XB S) (BF' := XB' S) (X := XB S)
    (fun k a h ha hah hh => (Xi_hasDeriv S).2 k a h (zc_db_ball hS ha) (zc_db_ball hS hah) hh)
    (fun e => Xi_respects e) (fun e => Xid_respects e)
    (fun w hw => Xi_bd (zc_db_ball hS hw)) (fun w hw => Xid_bd (zc_db_ball hS hw))
    (fun k a b ha hb hab => Xi_ucs S k a b (zc_db_ball hS (gds_db ha)) (zc_db_ball hS (gds_db hb)) hab)
    (fun w hw => Xi_bd (zc_db_ball hS (gds_db hw))) (one_le_XB S) hg (hS0 z (XB S))

/-- Step size `1/10` and candidate span `5/64` (in window units). -/
abbrev zh0 : Q := invSucc 9
abbrev ze0 : Q := qn 5 * invSucc 63

/-- The offset to the target, in window units: `(t − x)(16m'+16)`. -/
abbrev zcD (m' : Nat) (t x : Q) : Q := (t + -x) * qn (16 * m' + 16)

theorem zzs_re1 (σ r a b : Q) :
    Q.Eqv ((σ) + (((r) * (a)) + (-((0) * (b))))) (σ + r * a) := by pring

theorem zzs_re2 (y0 r b a : Q) :
    Q.Eqv ((y0) + (((r) * (b)) + ((0) * (a)))) (y0 + r * b) := by pring

theorem zc_ctr_eqv (σ y0 r a b : Q) : Eqv (ctr σ y0 + ofR (R.ofQ r) * ctr a b) (ctr (σ + r * a) (y0 + r * b)) :=
  ⟨RE.eqv [] (e1 := .add (.const σ) (.add (.mul (.const r) (.const a)) (.neg (.mul (.const 0) (.const b)))))
      (e2 := .const (σ + r * a)) fun v => zzs_re1 σ r a b,
   RE.eqv [] (e1 := .add (.const y0) (.add (.mul (.const r) (.const b)) (.mul (.const 0) (.const a))))
      (e2 := .const (y0 + r * b)) fun v => zzs_re2 y0 r b a⟩

theorem zc_span (B k : Nat) (hk : k ≤ B) : Q.Le (qn k * cs (4 * (16 * B + 27) + 3)) ze0 := by
  refine Q.le_trans (Q.mul_le_mul (Q.ofNat_nonneg _) (mq_le_of hk) (Q.mul_nonneg (Q.ofNat_nonneg _) (Q.invSucc_nonneg _)) (Q.le_refl _)) ?_
  refine Q.le_of_eqv_of_le (show Q.Eqv (qn (5 * B) * invSucc (4 * (16 * B + 27) + 3)) (qn B * cs (4 * (16 * B + 27) + 3)) by
    unfold cs; generalize invSucc (4 * (16 * B + 27) + 3) = I; pring) (bu_qle_cross ?_)
  exact Nat.le_trans (Nat.le_of_eq (show 5 * B * (63 + 1) = 320 * B by nring)) (Nat.le_trans (Nat.le_add_right (320 * B) 560)
    (Nat.le_of_eq (by nring)))

theorem zc_win {u δ y : Q} (hu : Q.Le (Q.abs u) zh0) (hy : Q.Le (Q.abs y) zh0) (hδ0 : Q.Le 0 δ) (hδ : Q.Le δ ze0) :
    hWin.In (ctr (u + δ) y) := by
  have bu := qabs_lo hu
  have by' := qabs_lo hy
  have c1 : Q.Le 0 (q920 + -zh0 + -ze0) := by decide
  have c2 : Q.Le 0 (q920 + -zh0) := by decide
  show (R.Le (R.ofQ (-q920)) (R.ofQ (u + δ)) ∧ R.Le (R.ofQ (u + δ)) (R.ofQ q920)) ∧
    (R.Le (R.ofQ (-q920)) (R.ofQ y) ∧ R.Le (R.ofQ y) (R.ofQ q920))
  refine ⟨⟨R.ofQ_le ?_, R.ofQ_le ?_⟩, R.ofQ_le ?_, R.ofQ_le ?_⟩
  · exact zc_cert (X := (u + -(-zh0)) + δ + (q920 + -zh0)) (by pring) (Q.add_nonneg (Q.add_nonneg (zc_nn bu.1) hδ0) c2)
  · exact zc_cert (X := (zh0 + -u) + (ze0 + -δ) + (q920 + -zh0 + -ze0)) (by pring)
      (Q.add_nonneg (Q.add_nonneg (zc_nn bu.2) (zc_nn hδ)) c1)
  · exact zc_cert (X := (y + -(-zh0)) + (q920 + -zh0)) (by pring) (Q.add_nonneg (zc_nn by'.1) c2)
  · exact zc_cert (X := (zh0 + -y) + (q920 + -zh0)) (by pring) (Q.add_nonneg (zc_nn by'.2) c2)

/-- **One step of the chain**: from a centre with a rate, a new centre with a rate, one unit closer to the target. -/
theorem zc_xstep (m' : Nat) (tr ti σ y0 : Q) {z N : Nat} (hg : R.Le (R.ofQ (invSucc z)) (n1 (Xi (ctr σ y0))))
    (hx : Q.Le (Q.abs (zcD m' tr σ)) (qn (N + 1) * (zh0 + -ze0) + zh0))
    (hy : Q.Le (Q.abs (zcD m' ti y0)) (qn (N + 1) * (zh0 + -ze0) + zh0)) :
    ∃ σ' y0' z', R.Le (R.ofQ (invSucc z')) (n1 (Xi (ctr σ' y0'))) ∧
      Q.Le (Q.abs (zcD m' tr σ')) (qn N * (zh0 + -ze0) + zh0) ∧ Q.Le (Q.abs (zcD m' ti y0')) (qn N * (zh0 + -ze0) + zh0) := by
  have hS := le_qCeil (Q.abs σ + Q.abs y0 + qn 4 * rho m')
  let H := xiHur (m' := m') hS hg
  have hh0 : Q.Le 0 zh0 := Q.invSucc_nonneg _
  have he0 : Q.Le 0 ze0 := Q.mul_nonneg (Q.ofNat_nonneg _) (Q.invSucc_nonneg _)
  have heh : Q.Le ze0 zh0 := by decide
  have hwin : ∀ k, k ≤ H.B → H.W.In (cand (4 * Sc H.S0 0 + 3) (zcClamp zh0 (zcD m' tr σ)) (zcClamp zh0 (zcD m' ti y0)) k) :=
    fun k hk => zc_win (zc_clamp_abs hh0) (zc_clamp_abs hh0) (Q.mul_nonneg (Q.ofNat_nonneg _) (Q.mul_nonneg (Q.ofNat_nonneg _)
      (Q.invSucc_nonneg _))) (zc_span H.B k hk)
  obtain ⟨k, hk, hb⟩ := hur_cand H _ _ hwin
  have hδ := zc_span H.B k hk
  refine ⟨σ + invSucc (16 * m' + 15) * (zcClamp zh0 (zcD m' tr σ) + qn k * cs (4 * Sc H.S0 0 + 3)),
    y0 + invSucc (16 * m' + 15) * zcClamp zh0 (zcD m' ti y0), H.E 0, ?_, ?_, ?_⟩
  · exact R.le_trans hb (R.le_of_eqv (n1_respects (Xi_respects (zc_ctr_eqv _ _ _ _ _))))
  · have t := zc_step1 (δ := qn k * cs (4 * Sc H.S0 0 + 3)) he0 heh (Q.mul_nonneg (Q.ofNat_nonneg _) (Q.mul_nonneg (Q.ofNat_nonneg _)
      (Q.invSucc_nonneg _))) hδ hx
    refine Q.le_of_eqv_of_le (Q.abs_respects ?_) t
    generalize zcClamp zh0 (zcD m' tr σ) = c; generalize qn k * cs (4 * Sc H.S0 0 + 3) = δ; unfold zcD; pring
  · have t := zc_step1 (δ := 0) he0 heh (Q.le_refl _) he0 hy
    refine Q.le_of_eqv_of_le (Q.abs_respects ?_) t
    generalize zcClamp zh0 (zcD m' ti y0) = c; unfold zcD; pring

/-- **The chain**: `N + 1` steps bring both offsets within `1/10`. -/
theorem zc_chain (m' : Nat) (tr ti : Q) : ∀ (N : Nat) (σ y0 : Q) (z : Nat), R.Le (R.ofQ (invSucc z)) (n1 (Xi (ctr σ y0))) →
    Q.Le (Q.abs (zcD m' tr σ)) (qn (N + 1) * (zh0 + -ze0) + zh0) →
    Q.Le (Q.abs (zcD m' ti y0)) (qn (N + 1) * (zh0 + -ze0) + zh0) →
    ∃ σ' y0' z', R.Le (R.ofQ (invSucc z')) (n1 (Xi (ctr σ' y0'))) ∧
      Q.Le (Q.abs (zcD m' tr σ')) zh0 ∧ Q.Le (Q.abs (zcD m' ti y0')) zh0
  := by
  intro N
  induction N with
  | zero =>
    intro σ y0 z hg hx hy
    obtain ⟨σ', y0', z', hg', hx', hy'⟩ := zc_xstep m' tr ti σ y0 hg hx hy
    have e : Q.Eqv (qn 0 * (zh0 + -ze0) + zh0) zh0 := by decide
    exact ⟨σ', y0', z', hg', Q.le_of_le_of_eqv hx' e, Q.le_of_le_of_eqv hy' e⟩
  | succ N ih =>
    intro σ y0 z hg hx hy
    obtain ⟨σ', y0', z', hg', hx', hy'⟩ := zc_xstep m' tr ti σ y0 hg hx hy
    exact ih σ' y0' z' hg' hx' hy'

end C

end TDLean.PureReal
