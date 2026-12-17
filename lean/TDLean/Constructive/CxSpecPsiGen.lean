/-
  TDLean.Constructive.CxSpecPsiGen -- **W1011: the digamma term of any spectral weight with nonnegative
  frequencies, in closed form** (move 13, semi-local Weil forms; the W917/W924/W928 computations made generic).

  For a spectral weight `S` (`Cx.Spec`, pairs `(λ_j, c_j)`, `Σ c_jλ_j² = 0`) with all `λ_j ≥ 0` (`Cx.SpecPos`), with
  `g(0) = Σ c_jλ_j³/6` (`Cx.gS0q`), `M₀ = Σ c_j` (`Cx.spM0q`), `M₁ = Σ c_jλ_j` (`Cx.spM1q`):
  * **`Cx.jr1_split`**: the per-frequency value `J₁(k, λ) = π(2q⁴e^{−λc} − 2q⁴ + 2λq³ − λ²q² + λ³q/3)`,
    `c = 2k + ½`, `q = 1/c` (`Cx.gq`), and **`Cx.jrS_split`**, **`Cx.spB_mom`** (the sum over the list in moments);
  * **`Cx.gwsF_gen`**: the `k`-th digamma term
    `= −πg(0)·sqT k + (π/8)M₀·hqT 2 k − (π/4)M₁·hqT 1 k − (π/8)·hqT 2 k·Σ_j c_j e^{−λ_j(2k+½)}`;
  * `Cx.spE` (`Σ_j c_j e^{−λ_j(2k+½)}`), `Cx.spE_bd` (`|spE| ≤ Σ|c_j|`), `Cx.dbE` (the `DBound`),
    **`Cx.wGS`** `= Σ_k (k+¼)^{−4}·Σ_j c_j e^{−λ_j(2k+½)}`;
  * **`Cx.gwPsi_gen`**: `gwPsi S.adm = πg(0)(S − γ) − (π/4)M₁ζ(3,¼) + (π/8)M₀ζ(4,¼) − (π/8)·G_S`
    (`S = Cx.digS`); for `S₀` this is `Cx.gwPsi_S0` (`M₁ = −2`, `M₀ = −3`, `G_S = −G₀`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxSpecPsi0
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

local macro "qkG" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; simp only [sqT, hqT, add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, qr, mq, ofInt, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
    show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; (try push_cast); (try iring)))

local macro "qzgen" : tactic =>
  `(tactic| (unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
    show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; (try push_cast); (try iring)))

/-! ## One frequency -/

/-- `q = 1/(2k + ½) = 2/(4k+1)`. -/
abbrev gq (k : Nat) : Q := mq 2 * invSucc (4 * k)

/-- `e^{−λ(2k+½)}` in the form produced by `Cx.Jr1`. -/
abbrev eLm (l : Q) (k : Nat) : R := R.exp (-((R.ofQ 0 + R.ofQ (-l)) * pR k))

/-- `2q⁴`. -/
abbrev jgA (k : Nat) : Q := 2 * (gq k * gq k * gq k * gq k)

/-- `−2q⁴ + 2λq³ − λ²q² + λ³q/3`. -/
abbrev jgB (k : Nat) (l : Q) : Q :=
  -(2 * (gq k * gq k * gq k * gq k)) + 2 * l * (gq k * gq k * gq k) + -(l * l * (gq k * gq k)) + l * l * l * gq k * invSucc 2

/-- **`J₁(k, λ) = π(2q⁴e^{−λc} + jgB)`.** -/
theorem jr1_split (k : Nat) (l : Q) : R.Eqv (Jr1 k l) (R.pi * (R.ofQ (jgA k) * eLm l k + R.ofQ (jgB k l))) :=
  RE.eqv [R.pi, eLm l k]
    (e1 := .mul (.neg (.mul (.mul (.neg (.mul (.const (gq k)) (.const (gq k)))) (.const (gq k))) (.const (gq k))))
      (.add (.add (.add (.add (.mul (.mul (.const 2) (.var 0)) (.var 1)) (.mul (.const (-mq 1)) (.mul (.const 2) (.var 0))))
        (.mul (.neg (.const (pyk k))) (.neg (.mul (.mul (.const 2) (.var 0)) (.mul (.add (.const 0) (.const (-l))) (.const 1))))))
        (.mul (.neg (.neg (.mul (.const (pyk k)) (.const (pyk k))))) (.mul (.mul (.const 2) (.var 0))
          (.mul (.neg (.mul (.add (.const 0) (.const (-l))) (.add (.const 0) (.const (-l))))) (.const (invSucc 1))))))
        (.mul (.neg (.mul (.neg (.mul (.const (pyk k)) (.const (pyk k)))) (.const (pyk k)))) (.neg (.mul (.mul (.const 2) (.var 0))
          (.mul (.mul (.neg (.mul (.add (.const 0) (.const (-l))) (.add (.const 0) (.const (-l))))) (.add (.const 0) (.const (-l))))
            (.const (invSucc 5))))))))
    (e2 := .mul (.var 0) (.add (.mul (.const (jgA k)) (.var 1)) (.const (jgB k l)))) fun v => by qkG

/-! ## The list -/

/-- `Σ_j c_j e^{−λ_j(2k+½)}`. -/
def spE (k : Nat) : List (Q × Q) → R
  | [] => R.ofQ 0
  | p :: L => R.ofQ p.2 * eLm p.1 k + spE k L

/-- `Σ_j c_j·jgB(k, λ_j)`. -/
def spB (k : Nat) : List (Q × Q) → Q
  | [] => 0
  | p :: L => p.2 * jgB k p.1 + spB k L

/-- `Σ_j c_j λ_j`. -/
def spM1q : List (Q × Q) → Q
  | [] => 0
  | p :: L => p.2 * p.1 + spM1q L

theorem jrS_step (P E X : R) (c A B1 BL : Q) :
    R.Eqv (R.ofQ c * (P * (R.ofQ A * E + R.ofQ B1)) + P * (R.ofQ A * X + R.ofQ BL))
      (P * (R.ofQ A * (R.ofQ c * E + X) + R.ofQ (c * B1 + BL))) :=
  RE.eqv [P, E, X]
    (e1 := .add (.mul (.const c) (.mul (.var 0) (.add (.mul (.const A) (.var 1)) (.const B1))))
      (.mul (.var 0) (.add (.mul (.const A) (.var 2)) (.const BL))))
    (e2 := .mul (.var 0) (.add (.mul (.const A) (.add (.mul (.const c) (.var 1)) (.var 2))) (.const (c * B1 + BL))))
    fun v => by simp only [RE.ev]; generalize c = c'; generalize A = a; generalize B1 = b; generalize BL = d; qzgen

/-- **`J_S(k) = π(2q⁴·spE + spB)`.** -/
theorem jrS_split (k : Nat) : ∀ L : List (Q × Q), R.Eqv (JrS k L) (R.pi * (R.ofQ (jgA k) * spE k L + R.ofQ (spB k L)))
  | [] => RE.eqv [R.pi] (e1 := .const 0) (e2 := .mul (.var 0) (.add (.mul (.const (jgA k)) (.const 0)) (.const 0)))
      fun v => by simp only [RE.ev]; generalize jgA k = a; qzgen
  | p :: L => R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) (jr1_split k p.1)) (jrS_split k L))
      (jrS_step _ _ _ _ _ _ _)

/-- The moment form of `spB`. -/
abbrev spBm (k : Nat) (L : List (Q × Q)) : Q :=
  -(jgA k) * spM0q L + 2 * (gq k * gq k * gq k) * spM1q L + -(gq k * gq k) * spM2q L + 2 * gq k * gS0q L

theorem spB_step (k : Nat) (p : Q × Q) (L : List (Q × Q)) :
    Q.Eqv (p.2 * jgB k p.1 + spBm k L) (spBm k (p :: L)) := by
  simp only [spBm, spM0q, spM1q, spM2q, gS0q, jgA, jgB]
  generalize gq k = q; generalize p.1 = l; generalize p.2 = c
  generalize spM0q L = m0; generalize spM1q L = m1; generalize spM2q L = m2; generalize gS0q L = g
  unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, invSucc,
    show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; push_cast; iring

/-- **`spB` in moments**: `Σ_j c_j jgB(k, λ_j) = −2q⁴M₀ + 2q³M₁ − q²M₂ + 2q·g(0)`. -/
theorem spB_mom (k : Nat) : ∀ L : List (Q × Q), R.Eqv (R.ofQ (spB k L)) (R.ofQ (spBm k L))
  | [] => R.ofQ_eqv (by simp only [spB, spBm, spM0q, spM1q, spM2q, gS0q]; generalize jgA k = a; generalize gq k = q; qzgen)
  | p :: L => R.eqv_trans (R.eqv_symm R.ofQ_add) (R.eqv_trans (R.add_respects (R.eqv_refl _) (spB_mom k L))
      (R.eqv_trans R.ofQ_add (R.ofQ_eqv (spB_step k p L))))

/-! ## The `k`-th term -/

abbrev wc1G (L : List (Q × Q)) : R := R.ofQ (-(gS0q L)) * R.pi
abbrev wc2G (L : List (Q × Q)) : R := R.ofQ (spM0q L * invSucc 7) * R.pi
abbrev wc3G (L : List (Q × Q)) : R := R.ofQ (-(spM1q L * invSucc 3)) * R.pi
abbrev wc4G : R := R.ofQ (-invSucc 7) * R.pi

/-- `hqT 2 k·spE k L`. -/
abbrev wfE (L : List (Q × Q)) (k : Nat) : Cx := ofR (R.ofQ ((hqS 2).t k) * spE k L)

theorem wsF_gen_alg (k : Nat) (L : List (Q × Q)) (P E : R) :
    R.Eqv (R.ofQ (invSucc k) * (P * R.ofQ (gS0q L)) + -(P * (R.ofQ (jgA k) * E + R.ofQ (spBm k L))))
      (R.ofQ (-(gS0q L)) * P * R.ofQ (sqT k) + (R.ofQ (spM0q L * invSucc 7) * P * R.ofQ (hqT 2 k) +
        (R.ofQ (-(spM1q L * invSucc 3)) * P * R.ofQ (hqT 1 k) + R.ofQ (-invSucc 7) * P * (R.ofQ (hqT 2 k) * E))) +
        P * R.ofQ (gq k * gq k * spM2q L)) :=
  RE.eqv [P, E]
    (e1 := .add (.mul (.const (invSucc k)) (.mul (.var 0) (.const (gS0q L))))
      (.neg (.mul (.var 0) (.add (.mul (.const (jgA k)) (.var 1)) (.const (spBm k L))))))
    (e2 := .add (.add (.mul (.mul (.const (-(gS0q L))) (.var 0)) (.const (sqT k)))
      (.add (.mul (.mul (.const (spM0q L * invSucc 7)) (.var 0)) (.const (hqT 2 k)))
        (.add (.mul (.mul (.const (-(spM1q L * invSucc 3))) (.var 0)) (.const (hqT 1 k)))
          (.mul (.mul (.const (-invSucc 7)) (.var 0)) (.mul (.const (hqT 2 k)) (.var 1))))))
      (.mul (.var 0) (.const (gq k * gq k * spM2q L)))) fun v => by
    simp only [RE.ev, spBm, jgA]
    generalize spM0q L = m0; generalize spM1q L = m1; generalize spM2q L = m2; generalize gS0q L = g
    unfold Q.Eqv
    simp only [sqT, hqT, add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt, invSucc,
      Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
      show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]
    push_cast; iring

theorem m2_zero (S : Spec) : R.Eqv (R.ofQ (spM2q S.L)) (R.ofQ 0) := (eqv_trans (eqv_symm (spM2_q S.L)) S.m2).1

theorem m2_term (k : Nat) (S : Spec) (P X : R) : R.Eqv (X + P * R.ofQ (gq k * gq k * spM2q S.L)) X := by
  have e : R.Eqv (R.ofQ (gq k * gq k * spM2q S.L)) (R.ofQ (gq k * gq k) * R.ofQ 0) :=
    R.eqv_trans (ofQ_mul2 _ _) (R.mul_respects (R.eqv_refl _) (m2_zero S))
  refine R.eqv_trans (R.add_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) e)) ?_
  exact RE.eqv [X, P] (e1 := .add (.var 0) (.mul (.var 1) (.mul (.const (gq k * gq k)) (.const 0)))) (e2 := .var 0)
    fun v => by simp only [RE.ev]; generalize gq k = q; qzgen

/-- **The `k`-th digamma term of any nonnegative-frequency spectral weight.** -/
theorem gwsF_gen (S : Spec) (hp : SpecPos S.L) (k : Nat) :
    Eqv (LInt (gwsF S.adm k) (gwsF_loc S.adm k).2 (tdecay_m (gws_tpb S.adm) k))
      (ofR (wc1G S.L) * wf1 k + (ofR (wc2G S.L) * wf2 k + (ofR (wc3G S.L) * wf3 k + ofR wc4G * wfE S.L k))) := by
  refine eqv_trans (gwsF_realS S hp k) (eqv_trans (rq_add (iq_rr (rq_refl _) (spInt0_val S hp)) (iq_rneg (rq_refl _)))
    (eqv_trans (ofR_respR (R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects (R.eqv_trans (jrS_split k S.L)
      (R.mul_respects (R.eqv_refl _) (R.add_respects (R.eqv_refl _) (spB_mom k S.L))))))
      (R.eqv_trans (wsF_gen_alg k S.L R.pi (spE k S.L)) (m2_term k S _ _)))) (eqv_symm ?_)))
  exact rq_add (iq_rr (rq_refl _) (rq_refl _)) (rq_add (iq_rr (rq_refl _) (rq_refl _))
    (rq_add (iq_rr (rq_refl _) (rq_refl _)) (iq_rr (rq_refl _) (rq_refl _))))

/-! ## The bound of the exponential sum -/

/-- `Σ_j |c_j|`. -/
def spAbsq : List (Q × Q) → Q
  | [] => 0
  | p :: L => Q.abs p.2 + spAbsq L

theorem eLm_arg (k : Nat) {l : Q} (h : Q.Le 0 l) : R.Le (-((R.ofQ 0 + R.ofQ (-l)) * pR k)) (R.ofQ 0) := by
  refine R.le_trans (R.le_of_eqv (RE.eqv [pR k] (e1 := .neg (.mul (.add (.const 0) (.const (-l))) (.var 0)))
    (e2 := .mul (.const l) (.var 0)) fun v => by simp only [RE.ev]; generalize l = x; qzgen)) ?_
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le h) (R.ofQ_le (pyk_np k))) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .mul (.const l) (.const 0)) (e2 := .const 0) fun v => by simp only [RE.ev]; generalize l = x; qzgen

theorem spE_bd (k : Nat) : ∀ L : List (Q × Q), SpecPos L → R.Le (R.abs (spE k L)) (R.ofQ (spAbsq L))
  | [], _ => R.le_of_eqv (R.eqv_trans (R.abs_of_nonneg (R.le_refl _)) (R.eqv_refl _))
  | p :: L, ⟨h0, hL⟩ => by
    have t : R.Le (R.abs (R.ofQ p.2 * eLm p.1 k)) (R.ofQ (Q.abs p.2)) :=
      R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (R.le_trans (rmul_le2 (R.abs_ofQ_le (Q.le_refl _))
        (exp_abs1 (eLm_arg k h0)) (R.ofQ_le (Q.abs_nonneg _)) (R.abs_nonneg _)) (R.le_of_eqv (RE.eqv []
          (e1 := .mul (.const (Q.abs p.2)) (.const (mq 1))) (e2 := .const (Q.abs p.2))
          fun v => by simp only [RE.ev]; generalize Q.abs p.2 = x; glq)))
    exact R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add t (spE_bd k L hL)) (R.le_of_eqv R.ofQ_add))

theorem dbE_alg (k B : Nat) : R.Eqv (R.ofQ (mq 256 * (invSucc k * invSucc k)) * R.ofQ (mq B))
    (R.ofQ (mq (256 * B)) * r2 k) :=
  R.eqv_trans (RE.eqv [] (e1 := .mul (.const (mq 256 * (invSucc k * invSucc k))) (.const (mq B)))
    (e2 := .mul (.const (mq (256 * B))) (.const (invSucc k * invSucc k))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc,
        Int.natCast_mul]; push_cast; iring)
    (R.mul_respects (R.eqv_refl _) (R.eqv_symm (r2_eqv k)))

/-- **The `DBound` of the exponential sum**, given `Σ|c_j| ≤ B`. -/
theorem dbE {L : List (Q × Q)} (hp : SpecPos L) {B : Nat} (hB : Q.Le (spAbsq L) (mq B)) : DBound (wfE L) (256 * B) 0 :=
  fun k => R.le_of_eqv_of_le (norm_ofR _) (R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (R.le_trans
    (rmul_le2 (R.le_trans (R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le ((hqS 2).nonneg k)))) (R.ofQ_le (h2_db k)))
      (R.le_trans (spE_bd k L hp) (R.ofQ_le hB))
      (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _))))
      (R.abs_nonneg _)) (R.le_of_eqv (dbE_alg k B))))

/-- **`G_S = Σ_k (k+¼)^{−4}·Σ_j c_j e^{−λ_j(2k+½)}`.** -/
def wGS {L : List (Q × Q)} (hp : SpecPos L) {B : Nat} (hB : Q.Le (spAbsq L) (mq B)) : R := (dLim (wfE L) (dbE hp hB)).re

theorem wGS_eqv {L : List (Q × Q)} (hp : SpecPos L) {B : Nat} (hB : Q.Le (spAbsq L) (mq B)) :
    Eqv (dLim (wfE L) (dbE hp hB)) (ofR (wGS hp hB)) := dlim_real (dbE hp hB) fun _ => R.eqv_refl _

/-! ## The value -/

/-- **The closed form** `πg(0)(S − γ) − (π/4)M₁ζ(3,¼) + (π/8)M₀ζ(4,¼) − (π/8)G_S`. -/
abbrev wPsiG (L : List (Q × Q)) (G : R) : R :=
  R.ofQ (gS0q L) * R.pi * (digS + -eulerGamma.re) + -(R.ofQ (spM1q L * invSucc 3) * R.pi * hurQ 1) +
    R.ofQ (spM0q L * invSucc 7) * R.pi * hurQ 2 + -(R.ofQ (invSucc 7) * R.pi * G)

theorem wPsiG_alg (L : List (Q × Q)) (G : R) :
    R.Eqv ((wc1G L * sqS.toR + (wc2G L * (hqS 2).toR + (wc3G L * (hqS 1).toR + wc4G * G))) +
      -eulerGamma.re * (R.pi * R.ofQ (gS0q L))) (wPsiG L G) :=
  RE.eqv [R.pi, sqS.toR, (hqS 2).toR, (hqS 1).toR, G, eulerGamma.re]
    (e1 := .add (.add (.mul (.mul (.const (-(gS0q L))) (.var 0)) (.var 1)) (.add (.mul (.mul (.const (spM0q L * invSucc 7)) (.var 0)) (.var 2))
      (.add (.mul (.mul (.const (-(spM1q L * invSucc 3))) (.var 0)) (.var 3)) (.mul (.mul (.const (-invSucc 7)) (.var 0)) (.var 4)))))
      (.mul (.neg (.var 5)) (.mul (.var 0) (.const (gS0q L)))))
    (e2 := .add (.add (.add (.mul (.mul (.const (gS0q L)) (.var 0)) (.add (.neg (.var 1)) (.neg (.var 5))))
      (.neg (.mul (.mul (.const (spM1q L * invSucc 3)) (.var 0)) (.var 3)))) (.mul (.mul (.const (spM0q L * invSucc 7)) (.var 0)) (.var 2)))
      (.neg (.mul (.mul (.const (invSucc 7)) (.var 0)) (.var 4)))) fun v => by
    simp only [RE.ev]; generalize gS0q L = g; generalize spM0q L = m0; generalize spM1q L = m1; glq

/-- **The digamma term of a nonnegative-frequency spectral weight**:
    `gwPsi S.adm = πg(0)(S − γ) − (π/4)M₁ζ(3,¼) + (π/8)M₀ζ(4,¼) − (π/8)G_S`. -/
theorem gwPsi_gen (S : Spec) (hp : SpecPos S.L) {B : Nat} (hB : Q.Le (spAbsq S.L) (mq B)) :
    Eqv (gwPsi S.adm) (ofR (wPsiG S.L (wGS hp hB))) := by
  have db4 := dbE hp hB
  have dbR2 := DBound_add (DBound_cmul (ofR (wc3G S.L)) db3) (DBound_cmul (ofR wc4G) db4)
  have dbR1 := DBound_add (DBound_cmul (ofR (wc2G S.L)) db2) dbR2
  have dbC := DBound_add (DBound_cmul (ofR (wc1G S.L)) db1) dbR1
  have c1 := dLim_congr (lint_dbound (fun k => (gwsF_loc S.adm k).2) (gws_tpb S.adm)) dbC (gwsF_gen S hp)
  have a1 := dLim_add (DBound_cmul (ofR (wc1G S.L)) db1) dbR1 dbC
  have a2 := dLim_add (DBound_cmul (ofR (wc2G S.L)) db2) dbR2 dbR1
  have a3 := dLim_add (DBound_cmul (ofR (wc3G S.L)) db3) (DBound_cmul (ofR wc4G) db4) dbR2
  have m1 := dLim_cmul (ofR (wc1G S.L)) db1 (DBound_cmul (ofR (wc1G S.L)) db1)
  have m2 := dLim_cmul (ofR (wc2G S.L)) db2 (DBound_cmul (ofR (wc2G S.L)) db2)
  have m3 := dLim_cmul (ofR (wc3G S.L)) db3 (DBound_cmul (ofR (wc3G S.L)) db3)
  have m4 := dLim_cmul (ofR wc4G) db4 (DBound_cmul (ofR wc4G) db4)
  have t1 := tser_dlim sqS db1
  have t2 := tser_dlim (hqS 2) db2
  have t3 := tser_dlim (hqS 1) db3
  refine eqv_trans (gwPsi_split S.adm) (eqv_trans (add_respects (eqv_trans c1 (eqv_trans a1 (add_respects
    (eqv_trans m1 (mul_respects (eqv_refl _) t1)) (eqv_trans a2 (add_respects (eqv_trans m2 (mul_respects (eqv_refl _) t2))
      (eqv_trans a3 (add_respects (eqv_trans m3 (mul_respects (eqv_refl _) t3))
        (eqv_trans m4 (mul_respects (eqv_refl _) (wGS_eqv hp hB)))))))))) (eqv_refl _)) ?_)
  refine eqv_trans (rq_add (rq_add (iq_rr (rq_refl _) (rq_refl _)) (rq_add (iq_rr (rq_refl _) (rq_refl _))
    (rq_add (iq_rr (rq_refl _) (rq_refl _)) (iq_rr (rq_refl _) (rq_refl _))))) (iq_rr (iq_rneg (rq_refl _)) (spInt0_val S hp))) ?_
  exact ofR_respR (wPsiG_alg S.L _)

end Cx

end TDLean.Constructive
