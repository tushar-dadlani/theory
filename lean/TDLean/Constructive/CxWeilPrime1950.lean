/-
  TDLean.Constructive.CxWeilPrime1950 -- **W1030: on `PWL(19/50)` the prime 2 is necessary and sufficient for Weil
  positivity** (move 13, item L6).

  At support `a = 19/50` the window `[−2a, 2a]` of `g = f ∗ f̃` contains `log n` only for `n = 2`
  (`2a = 0.76 < log 3`), so the full arithmetic side is the semi-local form `W_∞ + W_2`:
  * `Cx.hb3_1950`: `2·(19/50) ≤ log 3`;
  * **`Cx.lam_1950`**: `gwLam = gwPrimeT 1 + 0` (`= Σ_{m ∈ [1]} gwPrimeT m`), i.e. every prime-power term with
    `n ≥ 3` vanishes (`spPrimeT_zero`, knots `≤ log n`) and `n = 1` has `Λ(1) = 0`;
  * **`Cx.full_semi_1950`**: `gWArith f = gwSemi f [1]` (`= W_∞ − 2·gwPrimeT 1 = W_∞ + W_2`) for every
    `f ∈ PWL(19/50)` with sorted knots;
  * **`Cx.semi_pos_1950`**: `(1/20000)·π‖f‖² ≤ Re (W_∞ + W_2)(f ∗ f̃)` (from the rung `weil_pos_P1950`, W1029,
    normalised by `∫|f̂|² = 2·gwInt0 = 2π‖f‖²`);
  * **`Cx.prime2_nec_suff_1950`** (headline): on `PWL(19/50)` the full form `W` equals `W_∞ + W_2` and is
    `≥ (1/20000)·π‖f‖²` for every `f`, while `W_∞` alone is `≤ −(1/100)·π‖f‖² < 0` for the explicit odd
    `f1950` (`arch_not_pos_1950`, W1016). So on this class the prime 2 is necessary and sufficient for positivity.

  Unconditional statements about one finite window; RH (positivity for all supports) stays open.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWeilP1950Fin
import TDLean.Constructive.CxWeilPlace1950

namespace TDLean.Constructive

open Q

namespace Cx

/-- push_cast-free copy (core `push_cast` loops here). -/
local macro "qrcN" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; try iring))


/-- `2·(19/50) ≤ log 3`. -/
theorem hb3_1950 : R.Le (R.ofQ (w1950a + w1950a)) (R.lnat 2) := wp_hb3B (KE := 30) (by decide +kernel)

/-- **Only `n = 2` contributes**: for `f ∈ PWL(19/50)` with sorted knots, `gwLam = Σ_{m ∈ [1]} gwPrimeT m`. -/
theorem lam_1950 (f : PWL w1950a) (hpos : ∀ q, q ∈ f.spec.L → Q.Le 0 q.1) :
    Eqv (gwLam f.spec.adm) (gwPsum f.spec.adm [1]) := by
  have hz : ∀ m, 1 < m → Eqv (gwPrimeT f.spec.adm m) (ofR (R.ofQ 0)) := fun m hm =>
    spPrimeT_zero f.spec m (wf_knotle _ _ fun q hq => ⟨hpos q hq, R.le_trans (R.ofQ_le (Q.le_trans (Q.le_abs_self _)
      (f.freq q hq))) (R.le_trans hb3_1950 (R.lnat_le (by omega)))⟩)
  refine eqv_trans (gwLam_sum f.spec.adm hz) (eqv_trans (add_respects (wf_pt0 f hpos) (eqv_refl _)) ?_)
  exact CE.eqv [gwPrimeT f.spec.adm 1] (e1 := .add (.const 0) (.var 0)) (e2 := .add (.var 0) (.const 0))
    (fun v => by pwcer) (fun v => by pwcer)

/-- **The full form is `W_∞ + W_2` on `PWL(19/50)`.** -/
theorem full_semi_1950 (f : PWL w1950a) (hpos : ∀ q, q ∈ f.spec.L → Q.Le 0 q.1) :
    Eqv (gWArith f.spec.adm) (gwSemi f.spec.adm [1]) := by
  refine eqv_trans (gWArith_semi f.spec.adm [1]) (eqv_trans (add_respects (eqv_refl _) (neg_respects (mul_respects
    (eqv_refl _) (add_respects (lam_1950 f hpos) (eqv_refl _))))) ?_)
  exact CE.eqv [gwSemi f.spec.adm [1], gwPsum f.spec.adm [1]]
    (e1 := .add (.var 0) (.neg (.mul (.const 2) (.add (.var 1) (.neg (.var 1)))))) (e2 := .var 0)
    (fun v => by pwcer) (fun v => by pwcer)

/-- **`W_∞ + W_2 ≥ (1/20000)·π‖f‖²` on `PWL(19/50)`** (sorted knots; `gwInt0 = π·g(0) = π‖f‖²`). -/
theorem semi_pos_1950 (f : PWL w1950a) (hpos : ∀ q, q ∈ f.spec.L → Q.Le 0 q.1) :
    R.Le (R.ofQ ⟨1, 20000, by decide⟩ * (gwInt0 f.spec.adm).re) (gwSemi f.spec.adm [1]).re := by
  have h := weil_pos_P1950 f hpos
  have g1 : R.Eqv (R.ofQ (qr 2 0) * (gwInt0 f.spec.adm).re) (wfI0 f).re :=
    R.eqv_trans (R.eqv_symm (wf_two_re _)) (ps_int0 f.spec.adm).1
  have e := (full_semi_1950 f hpos).1
  generalize (wfI0 f).re = I at h g1
  generalize (gwInt0 f.spec.adm).re = g at g1 ⊢
  generalize (gWArith f.spec.adm).re = W at h e
  generalize (gwSemi f.spec.adm [1]).re = S at e ⊢
  have h2 := R.mul_le_mul_left' (R.ofQ_le (show Q.Le 0 (invSucc 1) by decide))
    (R.le_trans (R.le_of_eqv (R.mul_respects (R.eqv_refl _) g1)) (R.le_trans h (R.le_of_eqv
      (R.mul_respects (R.eqv_refl _) e))))
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans h2 (R.le_of_eqv ?_))
  · exact RE.eqv [g] (e1 := .mul (.const ⟨1, 20000, by decide⟩) (.var 0))
      (e2 := .mul (.const (invSucc 1)) (.mul (.const ⟨1, 20000, by decide⟩) (.mul (.const (qr 2 0)) (.var 0))))
      fun v => by qrcN
  · exact RE.eqv [S] (e1 := .mul (.const (invSucc 1)) (.mul (.const (qr 2 0)) (.var 0))) (e2 := .var 0) fun v => by qrc

/-- **On `PWL(19/50)` the prime 2 is necessary and sufficient for Weil positivity.**
    (1) For every `f ∈ PWL(19/50)` with sorted knots, the full arithmetic side `W = gWArith` equals the semi-local
    form `W_∞ + W_2 = gwSemi · [1]`, and it is `≥ (1/20000)·π‖f‖²`;
    (2) some `f ∈ PWL(19/50)` with sorted knots and `π‖f‖² ≥ 3/2` has `Re W_∞ ≤ −(1/100)·π‖f‖² < 0`.
    Unconditional, one finite window; RH stays open. -/
theorem prime2_nec_suff_1950 :
    (∀ f : PWL w1950a, (∀ q, q ∈ f.spec.L → Q.Le 0 q.1) →
      Eqv (gWArith f.spec.adm) (gwSemi f.spec.adm [1]) ∧
      R.Le (R.ofQ ⟨1, 20000, by decide⟩ * (gwInt0 f.spec.adm).re) (gwSemi f.spec.adm [1]).re ∧
      R.Le (R.ofQ ⟨1, 20000, by decide⟩ * (gwInt0 f.spec.adm).re) (gWArith f.spec.adm).re) ∧
    (∃ f : PWL w1950a, (∀ q, q ∈ f.spec.L → Q.Le 0 q.1) ∧
      R.Le (R.ofQ ⟨3, 2, by decide⟩) (gwInt0 f.spec.adm).re ∧
      R.Le (gwInf f.spec.adm).re (-(R.ofQ ⟨1, 100, by decide⟩ * (gwInt0 f.spec.adm).re))) :=
  ⟨fun f hpos => ⟨full_semi_1950 f hpos, semi_pos_1950 f hpos,
    R.le_trans (semi_pos_1950 f hpos) (R.le_of_eqv (R.eqv_symm (full_semi_1950 f hpos).1))⟩, arch_not_pos_1950⟩

end Cx

end TDLean.Constructive
