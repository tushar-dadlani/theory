/-
  TDLean.Constructive.CxSpecPsi1 -- **W917: the digamma term of the translate weight `cos(z)·h(z)` in closed form**
  (move 10, family certificates).

  * Generic: `Cx.gS0q L = Σ_j c_j λ_j³/6` (`= g(0)`), **`Cx.spInt0_val`**: `gwInt0 S.adm = π·g(0)` for nonnegative
    frequencies (`Cx.SpecPos`).
  * **`Cx.S1`**: the spectral weight `S₁` with `c₀ = −4`, `(λ, c) = (1, 7/2), (2, −2), (3, 1/2)`, i.e.
    `z⁴H = −4 + (7/2)(e^{iz} + e^{−iz}) − 2(e^{2iz} + e^{−2iz}) + ½(e^{3iz} + e^{−3iz}) = z⁴ cos(z)·h(z)`, the
    symmetrised weight of the Gram entry `(hat, hat(x − 1))`; `g(0) = 1/6`, `M₀ = 2`, `M₁ = −1`.
  * `Cx.gwsF_split1`: the `k`-th term `= −(π/6)·sqT k + (π/4)·hqT 2 k − (π/4)·hqT 1 k + (π/8)·hqT 2 k·(−(7/2)E₁ + 2E₂ − ½E₃)`
    (`E_j = e^{j p_k}`), `Cx.db4S1`, **`Cx.wG1`** `= Σ_k (k+¼)^{−4}(−(7/2)e^{−2(k+¼)} + 2e^{−4(k+¼)} − ½e^{−6(k+¼)})`;
  * **`Cx.gwPsi_S1`**: `gwPsi S1.adm = (π/6)(S − γ) + (π/4)ζ(4,¼) − (π/4)ζ(3,¼) + (π/8)·G₁` (`S = Cx.digS`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxSpecJk
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- push_cast-free copy (core `push_cast` loops here). -/
local macro "qk7N" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, qr, mq, ofInt, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
    show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; (try iring)))


local macro "qk7" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, qr, mq, ofInt, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
    show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; (try push_cast); (try iring)))

/-! ## `∫ adW` for nonnegative frequencies -/

/-- `g(0) = Σ_j c_j λ_j³/6`. -/
def gS0q : List (Q × Q) → Q
  | [] => 0
  | p :: L => p.2 * (p.1 * p.1 * p.1) * invSucc 5 + gS0q L

theorem slJ_negl {l : Q} (h : Q.Le 0 l) :
    Eqv (slJ (R.ofQ 0 + R.ofQ (-l))) (ofR (R.ofQ (mq 2) * R.pi * R.ofQ (l * l * l * invSucc 5))) := by
  have e := mneg_neg (sp_negle h)
  refine ofR_respR (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.neg_respects (R.mul_respects
    (R.mul_respects e e) e)) (R.eqv_refl _))) ?_)
  exact RE.eqv [R.pi] (e1 := .mul (.mul (.const (mq 2)) (.var 0)) (.mul (.neg (.mul (.mul (.add (.const 0) (.const (-l)))
    (.add (.const 0) (.const (-l)))) (.add (.const 0) (.const (-l))))) (.const (invSucc 5))))
    (e2 := .mul (.mul (.const (mq 2)) (.var 0)) (.const (l * l * l * invSucc 5))) fun v => by qk7

theorem slGs_pos : ∀ L : List (Q × Q), SpecPos L →
    Eqv (slGs L (R.ofQ 0)) (ofR (R.ofQ (mq 2) * R.pi * R.ofQ (gS0q L)))
  | [], _ => ofR_respR (RE.eqv [R.pi] (e1 := .const 0) (e2 := .mul (.mul (.const (mq 2)) (.var 0)) (.const 0)) fun v => by qk7)
  | p :: L, ⟨h0, hL⟩ => by
    refine eqv_trans (rq_add (iq_rr (rq_refl _) (rq_add (slJ_pos (sp_posge h0)) (slJ_negl h0))) (slGs_pos L hL))
      (ofR_respR ?_)
    exact RE.eqv [R.pi] (e1 := .add (.mul (.const p.2) (.add (.const 0) (.mul (.mul (.const (mq 2)) (.var 0))
      (.const (p.1 * p.1 * p.1 * invSucc 5))))) (.mul (.mul (.const (mq 2)) (.var 0)) (.const (gS0q L))))
      (e2 := .mul (.mul (.const (mq 2)) (.var 0)) (.const (p.2 * (p.1 * p.1 * p.1) * invSucc 5 + gS0q L))) fun v => by qk7

theorem sgnL_pos0 : ∀ L : List (Q × Q), SpecPos L → SgnL (R.ofQ 0) L
  | [], _ => trivial
  | _ :: L, ⟨h0, hL⟩ => ⟨Or.inl (sp_posge h0), Or.inr (sp_negle h0), sgnL_pos0 L hL⟩

theorem int0_alg {g : Q} (c : Cx) (X : Cx) (hX : Eqv X (ofR (R.ofQ (mq 2) * R.pi * R.ofQ g))) :
    Eqv (ofR (R.ofQ (invSucc 1)) * (c * ofR (R.ofQ 0) + X)) (ofR (R.pi * R.ofQ g)) := by
  refine eqv_trans (mul_respects (eqv_refl _) (add_respects (eqv_refl _) hX)) ?_
  refine eqv_trans (CE.eqv [c, ofR (R.ofQ (mq 2) * R.pi * R.ofQ g)] (e1 := .mul (.const (invSucc 1))
    (.add (.mul (.var 0) (.const 0)) (.var 1))) (e2 := .mul (.const (invSucc 1)) (.var 1)) (fun v => by cering)
    (fun v => by cering)) (eqv_trans (iq_rr (rq_refl _) (rq_refl _)) (ofR_respR ?_))
  exact RE.eqv [R.pi] (e1 := .mul (.const (invSucc 1)) (.mul (.mul (.const (mq 2)) (.var 0)) (.const g)))
    (e2 := .mul (.var 0) (.const g)) fun v => by qk7

/-- **`∫_ℝ adW S.adm (3/4 + it) dt = π·g(0)`** for nonnegative frequencies. -/
theorem spInt0_val (S : Spec) (hp : SpecPos S.L) : Eqv (gwInt0 S.adm) (ofR (R.pi * R.ofQ (gS0q S.L))) :=
  eqv_trans (spInt0 S (sgnL_pos0 S.L hp)) (eqv_trans (mul_respects (eqv_refl _) (add_respects (mul_respects (eqv_refl _)
    (slJ_pos (R.le_refl _))) (eqv_refl _))) (int0_alg _ _ (slGs_pos S.L hp)))

/-! ## The weight `S₁` -/

/-- The frequency list of `cos(z)·h(z)`. -/
abbrev S1L : List (Q × Q) := [(mq 1, qr 7 1), (mq 2, -mq 2), (mq 3, invSucc 1)]

/-- `Σ_j c_j λ_j²` as a rational. -/
def spM2q : List (Q × Q) → Q
  | [] => 0
  | p :: L => p.2 * p.1 * p.1 + spM2q L

theorem spM2_q : ∀ L : List (Q × Q), Eqv (spM2 L) (ofR (R.ofQ (spM2q L)))
  | [] => eqv_refl _
  | p :: L => eqv_trans (rq_add (iq_rr (iq_rr (rq_refl _) (rq_refl _)) (rq_refl _)) (spM2_q L))
      (ofR_respR (RE.eqv [] (e1 := .add (.mul (.mul (.const p.2) (.const p.1)) (.const p.1)) (.const (spM2q L)))
        (e2 := .const (p.2 * p.1 * p.1 + spM2q L)) fun v => Q.eqv_refl _))

/-- **The spectral weight `S₁`** (`Σ c_j λ_j² = 7/2 − 8 + 9/2 = 0`). -/
def S1 : Spec where
  L := S1L
  m2 := eqv_trans (spM2_q S1L) (ofR_respR (R.ofQ_eqv (by unfold Q.Eqv; decide)))

theorem S1pos : SpecPos S1.L := ⟨by decide, by decide, by decide, trivial⟩

theorem S1g0 : Q.Eqv (gS0q S1.L) (invSucc 5) := by unfold Q.Eqv; decide

/-- **`gwInt0 S1.adm = π/6`.** -/
theorem gwInt0_S1 : Eqv (gwInt0 S1.adm) (ofR (R.pi * R.ofQ (invSucc 5))) :=
  eqv_trans (spInt0_val S1 S1pos) (ofR_respR (R.mul_respects (R.eqv_refl _) (R.ofQ_eqv S1g0)))

/-! ## The `k`-th term -/

/-- `e^{j p_k}` in the form produced by `Cx.Jr1`. -/
abbrev wEj (j k : Nat) : R := R.exp (-((R.ofQ 0 + R.ofQ (-mq j)) * pR k))

abbrev wc1S : R := R.ofQ (-invSucc 5) * R.pi
abbrev wc2S : R := R.ofQ (invSucc 3) * R.pi
abbrev wc3S : R := R.ofQ (-invSucc 3) * R.pi
abbrev wc4S : R := R.ofQ (invSucc 7) * R.pi

/-- `−(7/2)E₁ + 2E₂ − ½E₃`. -/
abbrev wD1 (k : Nat) : R := R.ofQ (-(qr 7 1)) * wEj 1 k + R.ofQ (mq 2) * wEj 2 k + R.ofQ (-invSucc 1) * wEj 3 k

abbrev wf4S (k : Nat) : Cx := ofR (R.ofQ ((hqS 2).t k) * wD1 k)

theorem JrS_S1 (k : Nat) : JrS k S1.L = R.ofQ (qr 7 1) * Jr1 k (mq 1) + (R.ofQ (-mq 2) * Jr1 k (mq 2) +
    (R.ofQ (invSucc 1) * Jr1 k (mq 3) + R.ofQ 0)) := rfl

theorem wsF_real1 (k : Nat) :
    R.Eqv (R.ofQ (invSucc k) * (R.pi * R.ofQ (invSucc 5)) + -(R.ofQ (qr 7 1) * Jr1 k (mq 1) + (R.ofQ (-mq 2) * Jr1 k (mq 2) +
      (R.ofQ (invSucc 1) * Jr1 k (mq 3) + R.ofQ 0))))
      (wc1S * R.ofQ (sqT k) + (wc2S * R.ofQ (hqT 2 k) + (wc3S * R.ofQ (hqT 1 k) + wc4S * (R.ofQ (hqT 2 k) * wD1 k)))) :=
  RE.eqv [R.pi, wEj 1 k, wEj 2 k, wEj 3 k] (e1 := .add (.mul (.const (invSucc k)) (.mul (.var 0) (.const (invSucc 5)))) (.neg (.add (.mul (.const (qr 7 1)) (.mul (.neg (.mul (.mul (.neg (.mul (.const (mq 2 * invSucc (4 * k))) (.const (mq 2 * invSucc (4 * k))))) (.const (mq 2 * invSucc (4 * k)))) (.const (mq 2 * invSucc (4 * k))))) (.add (.add (.add (.add (.mul (.mul (.const (2)) (.var 0)) (.var 1)) (.mul (.const (-mq 1)) (.mul (.const (2)) (.var 0)))) (.mul (.neg (.const (pyk k))) (.neg (.mul (.mul (.const (2)) (.var 0)) (.mul (.add (.const (0)) (.const (-mq 1))) (.const (1))))))) (.mul (.neg (.neg (.mul (.const (pyk k)) (.const (pyk k))))) (.mul (.mul (.const (2)) (.var 0)) (.mul (.neg (.mul (.add (.const (0)) (.const (-mq 1))) (.add (.const (0)) (.const (-mq 1))))) (.const (invSucc 1)))))) (.mul (.neg (.mul (.neg (.mul (.const (pyk k)) (.const (pyk k)))) (.const (pyk k)))) (.neg (.mul (.mul (.const (2)) (.var 0)) (.mul (.mul (.neg (.mul (.add (.const (0)) (.const (-mq 1))) (.add (.const (0)) (.const (-mq 1))))) (.add (.const (0)) (.const (-mq 1)))) (.const (invSucc 5))))))))) (.add (.mul (.const (-mq 2)) (.mul (.neg (.mul (.mul (.neg (.mul (.const (mq 2 * invSucc (4 * k))) (.const (mq 2 * invSucc (4 * k))))) (.const (mq 2 * invSucc (4 * k)))) (.const (mq 2 * invSucc (4 * k))))) (.add (.add (.add (.add (.mul (.mul (.const (2)) (.var 0)) (.var 2)) (.mul (.const (-mq 1)) (.mul (.const (2)) (.var 0)))) (.mul (.neg (.const (pyk k))) (.neg (.mul (.mul (.const (2)) (.var 0)) (.mul (.add (.const (0)) (.const (-mq 2))) (.const (1))))))) (.mul (.neg (.neg (.mul (.const (pyk k)) (.const (pyk k))))) (.mul (.mul (.const (2)) (.var 0)) (.mul (.neg (.mul (.add (.const (0)) (.const (-mq 2))) (.add (.const (0)) (.const (-mq 2))))) (.const (invSucc 1)))))) (.mul (.neg (.mul (.neg (.mul (.const (pyk k)) (.const (pyk k)))) (.const (pyk k)))) (.neg (.mul (.mul (.const (2)) (.var 0)) (.mul (.mul (.neg (.mul (.add (.const (0)) (.const (-mq 2))) (.add (.const (0)) (.const (-mq 2))))) (.add (.const (0)) (.const (-mq 2)))) (.const (invSucc 5))))))))) (.add (.mul (.const (invSucc 1)) (.mul (.neg (.mul (.mul (.neg (.mul (.const (mq 2 * invSucc (4 * k))) (.const (mq 2 * invSucc (4 * k))))) (.const (mq 2 * invSucc (4 * k)))) (.const (mq 2 * invSucc (4 * k))))) (.add (.add (.add (.add (.mul (.mul (.const (2)) (.var 0)) (.var 3)) (.mul (.const (-mq 1)) (.mul (.const (2)) (.var 0)))) (.mul (.neg (.const (pyk k))) (.neg (.mul (.mul (.const (2)) (.var 0)) (.mul (.add (.const (0)) (.const (-mq 3))) (.const (1))))))) (.mul (.neg (.neg (.mul (.const (pyk k)) (.const (pyk k))))) (.mul (.mul (.const (2)) (.var 0)) (.mul (.neg (.mul (.add (.const (0)) (.const (-mq 3))) (.add (.const (0)) (.const (-mq 3))))) (.const (invSucc 1)))))) (.mul (.neg (.mul (.neg (.mul (.const (pyk k)) (.const (pyk k)))) (.const (pyk k)))) (.neg (.mul (.mul (.const (2)) (.var 0)) (.mul (.mul (.neg (.mul (.add (.const (0)) (.const (-mq 3))) (.add (.const (0)) (.const (-mq 3))))) (.add (.const (0)) (.const (-mq 3)))) (.const (invSucc 5))))))))) (.const (0))))))) (e2 := .add (.mul (.mul (.const (-invSucc 5)) (.var 0)) (.const (sqT k))) (.add (.mul (.mul (.const (invSucc 3)) (.var 0)) (.const (hqT 2 k))) (.add (.mul (.mul (.const (-invSucc 3)) (.var 0)) (.const (hqT 1 k))) (.mul (.mul (.const (invSucc 7)) (.var 0)) (.mul (.const (hqT 2 k)) (.add (.add (.mul (.const (-(qr 7 1))) (.var 1)) (.mul (.const (mq 2)) (.var 2))) (.mul (.const (-invSucc 1)) (.var 3)))))))) fun v => by
    simp only [RE.ev]; unfold Q.Eqv
    simp only [sqT, hqT, add_num, add_den, neg_num, neg_den, mul_num, mul_den, qr, mq, ofInt, invSucc,
      Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]
    iring

/-- **The `k`-th term of `S₁` in real form.** -/
theorem gwsF_split1 (k : Nat) :
    Eqv (LInt (gwsF S1.adm k) (gwsF_loc S1.adm k).2 (tdecay_m (gws_tpb S1.adm) k))
      (ofR wc1S * wf1 k + (ofR wc2S * wf2 k + (ofR wc3S * wf3 k + ofR wc4S * wf4S k))) := by
  refine eqv_trans (gwsF_realS S1 S1pos k) (eqv_trans (rq_add (iq_rr (rq_refl _) gwInt0_S1) (iq_rneg (rq_refl _)))
    (eqv_trans (ofR_respR (R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects (R.eqv_refl _)))
      (wsF_real1 k))) (eqv_symm ?_)))
  exact rq_add (iq_rr (rq_refl _) (rq_refl _)) (rq_add (iq_rr (rq_refl _) (rq_refl _))
    (rq_add (iq_rr (rq_refl _) (rq_refl _)) (iq_rr (rq_refl _) (rq_refl _))))

/-! ## The bound of the exponential term -/

theorem ej_arg (j k : Nat) : R.Le (-((R.ofQ 0 + R.ofQ (-mq j)) * pR k)) (R.ofQ 0) := by
  refine R.le_trans (R.le_of_eqv (RE.eqv [pR k] (e1 := .neg (.mul (.add (.const 0) (.const (-mq j))) (.var 0)))
    (e2 := .mul (.const (mq j)) (.var 0)) fun v => by qk7)) ?_
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (pyk_np k))) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .mul (.const (mq j)) (.const 0)) (e2 := .const 0) fun v => by qk7

theorem wD1_bd (k : Nat) : R.Le (R.abs (wD1 k)) (R.ofQ (mq 6)) := by
  have t : ∀ (c : Q) (j : Nat) {b : Q}, Q.Le (Q.abs c) b → R.Le (R.abs (R.ofQ c * wEj j k)) (R.ofQ b) := fun c j b hb =>
    R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (R.le_trans (rmul_le2 (R.abs_ofQ_le hb) (exp_abs1 (ej_arg j k))
      (R.ofQ_le (Q.le_trans (Q.abs_nonneg c) hb)) (R.abs_nonneg _)) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const b)
        (.const (mq 1))) (e2 := .const b) fun v => by qk7)))
  refine R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (R.abs_add_le _ _)
    (R.add_le_add (t (-(qr 7 1)) 1 (b := qr 7 1) (by decide)) (t (mq 2) 2 (b := mq 2) (by decide))))
    (t (-invSucc 1) 3 (b := invSucc 1) (by decide))) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .add (.add (.const (qr 7 1)) (.const (mq 2))) (.const (invSucc 1))) (e2 := .const (mq 6))
    fun v => by qk7

theorem pdb4S_alg (k : Nat) : R.Eqv (R.ofQ (mq 256 * (invSucc k * invSucc k)) * R.ofQ (mq 6))
    (R.ofQ (mq 1536) * r2 k) :=
  R.eqv_trans (RE.eqv [] (e1 := .mul (.const (mq 256 * (invSucc k * invSucc k))) (.const (mq 6)))
    (e2 := .mul (.const (mq 1536)) (.const (invSucc k * invSucc k))) fun v => by qk7N)
    (R.mul_respects (R.eqv_refl _) (R.eqv_symm (r2_eqv k)))

theorem db4S1 : DBound wf4S 1536 0 := fun k =>
  R.le_of_eqv_of_le (norm_ofR _) (R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (R.le_trans
    (rmul_le2 (R.le_trans (R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le ((hqS 2).nonneg k)))) (R.ofQ_le (h2_db k)))
      (wD1_bd k) (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _))))
      (R.abs_nonneg _)) (R.le_of_eqv (pdb4S_alg k))))

/-- **`G₁ = Σ_k (k+¼)^{−4}(−(7/2)e^{−2(k+¼)} + 2e^{−4(k+¼)} − ½e^{−6(k+¼)})`.** -/
def wG1 : R := (dLim wf4S db4S1).re

theorem wG1_eqv : Eqv (dLim wf4S db4S1) (ofR wG1) := dlim_real db4S1 fun _ => R.eqv_refl _

/-! ## The value -/

/-- **The closed form** `(π/6)(S − γ) + (π/4)ζ(4,¼) − (π/4)ζ(3,¼) + (π/8)G₁`. -/
abbrev wPsiR1 : R :=
  R.ofQ (invSucc 5) * R.pi * (digS + -eulerGamma.re) + R.ofQ (invSucc 3) * R.pi * hurQ 2 +
    -(R.ofQ (invSucc 3) * R.pi * hurQ 1) + R.ofQ (invSucc 7) * R.pi * wG1

theorem wPsiR1_alg :
    R.Eqv ((wc1S * sqS.toR + (wc2S * (hqS 2).toR + (wc3S * (hqS 1).toR + wc4S * wG1))) +
      -eulerGamma.re * (R.pi * R.ofQ (invSucc 5))) wPsiR1 :=
  RE.eqv [R.pi, sqS.toR, (hqS 2).toR, (hqS 1).toR, wG1, eulerGamma.re]
    (e1 := .add (.add (.mul (.mul (.const (-invSucc 5)) (.var 0)) (.var 1)) (.add (.mul (.mul (.const (invSucc 3)) (.var 0)) (.var 2))
      (.add (.mul (.mul (.const (-invSucc 3)) (.var 0)) (.var 3)) (.mul (.mul (.const (invSucc 7)) (.var 0)) (.var 4)))))
      (.mul (.neg (.var 5)) (.mul (.var 0) (.const (invSucc 5)))))
    (e2 := .add (.add (.add (.mul (.mul (.const (invSucc 5)) (.var 0)) (.add (.neg (.var 1)) (.neg (.var 5))))
      (.mul (.mul (.const (invSucc 3)) (.var 0)) (.var 2))) (.neg (.mul (.mul (.const (invSucc 3)) (.var 0)) (.var 3))))
      (.mul (.mul (.const (invSucc 7)) (.var 0)) (.var 4))) fun v => by qk7

/-- **The digamma term of `S₁`**: `gwPsi S1.adm = (π/6)(S − γ) + (π/4)ζ(4,¼) − (π/4)ζ(3,¼) + (π/8)G₁`. -/
theorem gwPsi_S1 : Eqv (gwPsi S1.adm) (ofR wPsiR1) := by
  have dbR2 := DBound_add (DBound_cmul (ofR wc3S) db3) (DBound_cmul (ofR wc4S) db4S1)
  have dbR1 := DBound_add (DBound_cmul (ofR wc2S) db2) dbR2
  have dbC := DBound_add (DBound_cmul (ofR wc1S) db1) dbR1
  have c1 := dLim_congr (lint_dbound (fun k => (gwsF_loc S1.adm k).2) (gws_tpb S1.adm)) dbC gwsF_split1
  have a1 := dLim_add (DBound_cmul (ofR wc1S) db1) dbR1 dbC
  have a2 := dLim_add (DBound_cmul (ofR wc2S) db2) dbR2 dbR1
  have a3 := dLim_add (DBound_cmul (ofR wc3S) db3) (DBound_cmul (ofR wc4S) db4S1) dbR2
  have m1 := dLim_cmul (ofR wc1S) db1 (DBound_cmul (ofR wc1S) db1)
  have m2 := dLim_cmul (ofR wc2S) db2 (DBound_cmul (ofR wc2S) db2)
  have m3 := dLim_cmul (ofR wc3S) db3 (DBound_cmul (ofR wc3S) db3)
  have m4 := dLim_cmul (ofR wc4S) db4S1 (DBound_cmul (ofR wc4S) db4S1)
  have t1 := tser_dlim sqS db1
  have t2 := tser_dlim (hqS 2) db2
  have t3 := tser_dlim (hqS 1) db3
  refine eqv_trans (gwPsi_split S1.adm) (eqv_trans (add_respects (eqv_trans c1 (eqv_trans a1 (add_respects
    (eqv_trans m1 (mul_respects (eqv_refl _) t1)) (eqv_trans a2 (add_respects (eqv_trans m2 (mul_respects (eqv_refl _) t2))
      (eqv_trans a3 (add_respects (eqv_trans m3 (mul_respects (eqv_refl _) t3))
        (eqv_trans m4 (mul_respects (eqv_refl _) wG1_eqv))))))))) (eqv_refl _)) ?_)
  refine eqv_trans (rq_add (rq_add (iq_rr (rq_refl _) (rq_refl _)) (rq_add (iq_rr (rq_refl _) (rq_refl _))
    (rq_add (iq_rr (rq_refl _) (rq_refl _)) (iq_rr (rq_refl _) (rq_refl _))))) (iq_rr (iq_rneg (rq_refl _)) gwInt0_S1)) ?_
  exact ofR_respR wPsiR1_alg

end Cx

end TDLean.Constructive
