/-
  TDLean.Constructive.CxRSCert -- **the Riemann–Siegel certificate for the sign of `Ξ(t)`** (W591, RS6c).

  * **The scaled sign formula.** From `Xi_rs_series`, with `e^{iwφ} = e^{−tφ/2} e^{iφ/4}` and `e^{i(w−½)φ} = e^{−tφ/2} e^{−iφ/4}`:
    `Ξ(t) = e^{−tφ/2} · [−p(t)·2 Re(e^{iφ/4} S) + Re(w e^{−iφ/4} − (w−½) e^{iφ/4})]` with `p(t) = 1/8 + t²/2` and
    `S = Σₙ T_{λₙ}(w)` (`Cx.RXi_rs`); so the sign of `Ξ(t)` is the sign of the bracket `Cx.rsB` (`Cx.rs_xi_nonneg`,
    `Cx.rs_xi_nonpos`), which lies in a rational interval computed from a box of `S` (`Cx.rsBI`, `Cx.rsBI_spec`).
  * **The box of `S`**: the term boxes of `CxRSTerm` -- the chains run in the Euclidean disks of `CxRSDisk` (W592: the
    boxes inflated by the `ℓ¹` factor per step), cut into checkpointed segments of `L` steps, one kernel call per segment
    (`Cx.rsSegOK`) and one per term (`Cx.rsTermOK`; `Cx.rsTerm_spec`), summed,
    plus the tail of `CxRSTail` as a rational (`Cx.tailOK`, `Cx.tail_spec`): `Cx.S_box`.
  * **The certificate** `Cx.RSD` (height `t`, angle `φ`, the phase datum, the number of terms, the term data, the tail index,
    the box of `S`) with the global check `Cx.rsOK` and the per-term checks `Cx.RSDTerms`: **`Cx.rs_xi_sign`**.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRSTail
import TDLean.Constructive.CxRSDisk

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The scaled sign formula -/

/-- `e^{−tφ/2}`. -/
abbrev Et (t φ : Q) : R := R.exp (-R.ofQ (invSucc 1 * t * φ))

/-- `e^{iφ/4}`. -/
abbrev uφ (φ : Q) : Cx := exp (⟨R.ofQ 0, R.ofQ (φ * invSucc 3)⟩ : Cx)

/-- `e^{iwφ} = e^{−tφ/2} e^{iφ/4}`. -/
theorem exp_wY (t φ : Q) : Eqv (exp (wLine (R.ofQ t) * cYφ φ)) (ofR (Et t φ) * uφ φ) := by
  have e : Eqv (wLine (R.ofQ t) * cYφ φ) (ofR (-R.ofQ (invSucc 1 * t * φ)) + (⟨R.ofQ 0, R.ofQ (φ * invSucc 3)⟩ : Cx)) :=
    ⟨RE.eqv [] (e1 := .add (.mul (.const (invSucc 3)) (.const 0)) (.neg (.mul (.mul (.const (invSucc 1)) (.const t)) (.const φ))))
        (e2 := .add (.neg (.const (invSucc 1 * t * φ))) (.const 0)) fun _ => by qev,
     RE.eqv [] (e1 := .add (.mul (.const (invSucc 3)) (.const φ)) (.mul (.mul (.const (invSucc 1)) (.const t)) (.const 0)))
        (e2 := .add (.const 0) (.const (φ * invSucc 3))) fun _ => by qev⟩
  exact eqv_trans (exp_respects e) (eqv_trans (exp_add _ _) (mul_respects (exp_ofR _) (eqv_refl _)))

/-- `e^{i(w−½)φ} = e^{−tφ/2} e^{−iφ/4}`. -/
theorem exp_wmY (t φ : Q) :
    Eqv (exp ((wLine (R.ofQ t) + -hf) * (⟨R.ofQ 0, R.ofQ φ⟩ : Cx))) (ofR (Et t φ) * conj (uφ φ)) := by
  have e : Eqv ((wLine (R.ofQ t) + -hf) * (⟨R.ofQ 0, R.ofQ φ⟩ : Cx))
      (ofR (-R.ofQ (invSucc 1 * t * φ)) + (⟨R.ofQ 0, -R.ofQ (φ * invSucc 3)⟩ : Cx)) :=
    ⟨RE.eqv [] (e1 := .add (.mul (.add (.const (invSucc 3)) (.neg (.const (invSucc 1)))) (.const 0))
        (.neg (.mul (.add (.mul (.const (invSucc 1)) (.const t)) (.neg (.const 0))) (.const φ))))
        (e2 := .add (.neg (.const (invSucc 1 * t * φ))) (.const 0)) fun _ => by qev,
     RE.eqv [] (e1 := .add (.mul (.add (.const (invSucc 3)) (.neg (.const (invSucc 1)))) (.const φ))
        (.mul (.add (.mul (.const (invSucc 1)) (.const t)) (.neg (.const 0))) (.const 0)))
        (e2 := .add (.const 0) (.neg (.const (φ * invSucc 3)))) fun _ => by qev⟩
  exact eqv_trans (exp_respects e) (eqv_trans (exp_add _ _) (mul_respects (exp_ofR _) (eqv_symm (conj_exp' _ _))))

/-- The bracket: `−p(t)·2 Re(u S) + Re(w ū − (w−½) u)`. -/
def rsB (t φ : Q) (S : Cx) : R :=
  -pT (R.ofQ t) * (R.ofQ (mq 2) * (uφ φ * S).re) +
    (wLine (R.ofQ t) * conj (uφ φ) + -((wLine (R.ofQ t) + -hf) * uφ φ)).re

theorem rs_scale_alg (E P US C w cu u h : Cx) :
    Eqv (P * (E * US + E * C) + (w * (E * cu) + -((w + -h) * (E * u))))
      (E * (P * (US + C) + (w * cu + -((w + -h) * u)))) :=
  CE.eqv [E, P, US, C, w, cu, u, h]
    (e1 := .add (.mul (.var 1) (.add (.mul (.var 0) (.var 2)) (.mul (.var 0) (.var 3))))
      (.add (.mul (.var 4) (.mul (.var 0) (.var 5))) (.neg (.mul (.add (.var 4) (.neg (.var 7))) (.mul (.var 0) (.var 6))))))
    (e2 := .mul (.var 0) (.add (.mul (.var 1) (.add (.var 2) (.var 3))) (.add (.mul (.var 4) (.var 5))
      (.neg (.mul (.add (.var 4) (.neg (.var 7))) (.var 6))))))
    (fun v => by cering) (fun v => by cering)

/-- `(a·X).re = a·X.re` for real `a`. -/
theorem ofR_mul_re' (a : R) (X : Cx) : R.Eqv (ofR a * X).re (a * X.re) :=
  RE.eqv [a, X.re, X.im] (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.var 2)))) (e2 := .mul (.var 0) (.var 1))
    fun v => by qringc

/-- `(Z + conj Z).re = 2 Re Z`. -/
theorem add_conj_re (Z : Cx) : R.Eqv (Z + conj Z).re (R.ofQ (mq 2) * Z.re) :=
  RE.eqv [Z.re] (e1 := .add (.var 0) (.var 0)) (e2 := .mul (.const (mq 2)) (.var 0)) fun v => by qev

/-- **`Ξ(t) = e^{−tφ/2} · rsB`**, `S = Σₙ T_{λₙ}(w)`. -/
theorem RXi_rs {φ b : Q} {Kk : Nat} (hc : CosLow φ Kk) (hφ : Q.Lt 0 φ) (hB : BoxLow b Kk) (hb : Q.Le 0 b)
    {Bb : Nat} (hbB : Q.Le b (mq Bb)) {m : Nat} (hm : Q.Le (mq 4 * rho m) 1) {K : Nat}
    (hK : Q.Le (yK m (K + 1) + mq 4 * rho m) b) (hφK : Q.Le φ (yK m (K + 1))) (hφb : Q.Le φ b)
    (t : Q) (hφB : Q.Le φ (mq Bb)) :
    R.Eqv (RXi (R.ofQ t)) (Et t φ * rsB t φ (Tser (wLine (R.ofQ t)) (norm_le_cxM _) hc hφ hφB)) := by
  have hX := Xi_rs_series hc hφ hB hb hbB hm hK hφK hφb (R.ofQ t) hφB
  have e1 : Eqv (exp (wLine (R.ofQ t) * cYφ φ) * Tser (wLine (R.ofQ t)) (norm_le_cxM _) hc hφ hφB)
      (ofR (Et t φ) * (uφ φ * Tser (wLine (R.ofQ t)) (norm_le_cxM _) hc hφ hφB)) :=
    eqv_trans (mul_respects (exp_wY t φ) (eqv_refl _)) (mul_assoc _ _ _)
  have e1c : Eqv (conj (exp (wLine (R.ofQ t) * cYφ φ) * Tser (wLine (R.ofQ t)) (norm_le_cxM _) hc hφ hφB))
      (ofR (Et t φ) * conj (uφ φ * Tser (wLine (R.ofQ t)) (norm_le_cxM _) hc hφ hφB)) :=
    eqv_trans (conj_resp2 e1) (eqv_trans (conj_mul' _ _) (mul_respects (conj_ofR' _) (eqv_refl _)))
  have eZ : Eqv (Xi (wLine (R.ofQ t))) (ofR (Et t φ) * (ofR (-pT (R.ofQ t)) *
      (uφ φ * Tser (wLine (R.ofQ t)) (norm_le_cxM _) hc hφ hφB + conj (uφ φ * Tser (wLine (R.ofQ t)) (norm_le_cxM _) hc hφ hφB)) +
      (wLine (R.ofQ t) * conj (uφ φ) + -((wLine (R.ofQ t) + -hf) * uφ φ)))) := by
    refine eqv_trans hX (eqv_trans (add_respects (mul_respects (xi_poly_line (R.ofQ t)) (add_respects e1 e1c))
      (add_respects (mul_respects (eqv_refl _) (exp_wmY t φ)) (neg_respects (mul_respects (eqv_refl _) (exp_wY t φ))))) ?_)
    exact rs_scale_alg _ _ _ _ _ _ _ _
  have hre : R.Eqv (RXi (R.ofQ t)) (Et t φ * (ofR (-pT (R.ofQ t)) *
      (uφ φ * Tser (wLine (R.ofQ t)) (norm_le_cxM _) hc hφ hφB + conj (uφ φ * Tser (wLine (R.ofQ t)) (norm_le_cxM _) hc hφ hφB)) +
      (wLine (R.ofQ t) * conj (uφ φ) + -((wLine (R.ofQ t) + -hf) * uφ φ))).re) :=
    R.eqv_trans eZ.1 (ofR_mul_re' _ _)
  refine R.eqv_trans hre (R.mul_respects (R.eqv_refl _) ?_)
  -- the real part of the bracket: `(a·(Z + conj Z)).re + (...).re` with `a = −p(t)`
  have hsum : R.Eqv (ofR (-pT (R.ofQ t)) * (uφ φ * Tser (wLine (R.ofQ t)) (norm_le_cxM _) hc hφ hφB +
      conj (uφ φ * Tser (wLine (R.ofQ t)) (norm_le_cxM _) hc hφ hφB))).re
      (-pT (R.ofQ t) * (R.ofQ (mq 2) * (uφ φ * Tser (wLine (R.ofQ t)) (norm_le_cxM _) hc hφ hφB).re)) :=
    R.eqv_trans (ofR_mul_re' _ _) (R.mul_respects (R.eqv_refl _) (add_conj_re _))
  exact R.add_respects hsum (R.eqv_refl _)

/-- **`rsB ≥ 0 ⇒ Ξ(t) ≥ 0`.** -/
theorem rs_xi_nonneg {φ b : Q} {Kk : Nat} (hc : CosLow φ Kk) (hφ : Q.Lt 0 φ) (hB : BoxLow b Kk) (hb : Q.Le 0 b)
    {Bb : Nat} (hbB : Q.Le b (mq Bb)) {m : Nat} (hm : Q.Le (mq 4 * rho m) 1) {K : Nat}
    (hK : Q.Le (yK m (K + 1) + mq 4 * rho m) b) (hφK : Q.Le φ (yK m (K + 1))) (hφb : Q.Le φ b)
    (t : Q) (hφB : Q.Le φ (mq Bb))
    (h : R.Le (R.ofQ 0) (rsB t φ (Tser (wLine (R.ofQ t)) (norm_le_cxM _) hc hφ hφB))) : R.Le (R.ofQ 0) (RXi (R.ofQ t)) :=
  R.le_of_le_of_eqv (R.mul_nonneg (R.exp_nonneg _) h) (R.eqv_symm (RXi_rs hc hφ hB hb hbB hm hK hφK hφb t hφB))

/-- **`rsB ≤ 0 ⇒ Ξ(t) ≤ 0`.** -/
theorem rs_xi_nonpos {φ b : Q} {Kk : Nat} (hc : CosLow φ Kk) (hφ : Q.Lt 0 φ) (hB : BoxLow b Kk) (hb : Q.Le 0 b)
    {Bb : Nat} (hbB : Q.Le b (mq Bb)) {m : Nat} (hm : Q.Le (mq 4 * rho m) 1) {K : Nat}
    (hK : Q.Le (yK m (K + 1) + mq 4 * rho m) b) (hφK : Q.Le φ (yK m (K + 1))) (hφb : Q.Le φ b)
    (t : Q) (hφB : Q.Le φ (mq Bb))
    (h : R.Le (rsB t φ (Tser (wLine (R.ofQ t)) (norm_le_cxM _) hc hφ hφB)) (R.ofQ 0)) : R.Le (RXi (R.ofQ t)) (R.ofQ 0) := by
  have hn : R.Le (R.ofQ 0) (-rsB t φ (Tser (wLine (R.ofQ t)) (norm_le_cxM _) hc hφ hφB)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun _ => by qev)) (R.neg_le_neg h)
  have hp := R.mul_nonneg (R.exp_nonneg (-R.ofQ (invSucc 1 * t * φ))) hn
  refine R.le_of_eqv_of_le (RXi_rs hc hφ hB hb hbB hm hK hφK hφb t hφB) ?_
  refine R.le_trans (R.le_of_eqv (RE.eqv [Et t φ, rsB t φ (Tser (wLine (R.ofQ t)) (norm_le_cxM _) hc hφ hφB)]
    (e1 := .mul (.var 0) (.var 1)) (e2 := .neg (.mul (.var 0) (.neg (.var 1)))) fun v => by qring)) ?_
  exact R.le_trans (R.neg_le_neg hp) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun _ => by qev))

/-! ## The interval of the bracket -/

/-- The box of `e^{iφ/4}`. -/
def uφB (φ : Q) : ZBox := (cφI (φ * invSucc 3), sφI (φ * invSucc 3))

theorem uφB_spec {φ : Q} (h0 : Q.Le 0 (φ * invSucc 3)) (h7 : Q.Le (φ * invSucc 3) (mq MT)) : InZB (uφ φ) (uφB φ) := by
  have hc := cφI_spec h0 h7
  have hs := sφI_spec h0 h7
  have hre : InIv (R.exp (R.ofQ 0) * R.cos (R.ofQ (φ * invSucc 3))) (cφI (φ * invSucc 3)) :=
    iv_in_eqv (R.eqv_symm (R.eqv_trans (R.mul_respects R.exp_zero (R.eqv_refl _)) (one_mulR _))) hc
  have him : InIv (R.exp (R.ofQ 0) * R.sin (R.ofQ (φ * invSucc 3))) (sφI (φ * invSucc 3)) :=
    iv_in_eqv (R.eqv_symm (R.eqv_trans (R.mul_respects R.exp_zero (R.eqv_refl _)) (one_mulR _))) hs
  exact ⟨hre.1, hre.2, him.1, him.2⟩

/-- `conj` of a box. -/
def zbConj (a : ZBox) : ZBox := (a.1, ivNegR a.2)

theorem inZB_conj {z : Cx} {a : ZBox} (hz : InZB z a) : InZB (conj z) (zbConj a) :=
  have h := iv_in_negR (x := z.im) ⟨hz.2.2.1, hz.2.2.2⟩
  ⟨hz.1, hz.2.1, h.1, h.2⟩

/-- `w` and `w − ½` as rational complex numbers. -/
abbrev wQc (t : Q) : CQ := (invSucc 3, invSucc 1 * t)
abbrev wmhQc (t : Q) : CQ := (invSucc 3 + -qhalf, invSucc 1 * t)

theorem wLine_cq (t : Q) : Eqv (wLine (R.ofQ t)) (cqc (wQc t)) := ⟨R.eqv_refl _, R.eqv_symm (ofQ_mul2 _ _)⟩

theorem wmh_cq (t : Q) : Eqv (wLine (R.ofQ t) + -hf) (cqc (wmhQc t)) :=
  ⟨RE.eqv [] (e1 := .add (.const (invSucc 3)) (.neg (.const (invSucc 1)))) (e2 := .const (invSucc 3 + -qhalf)) fun _ => by
      simp only [RE.ev]; unfold qhalf; decide,
   R.eqv_trans (R.add_respects (R.eqv_symm (ofQ_mul2 _ _)) (R.eqv_refl _)) (RE.eqv [] (e1 := .add (.const (invSucc 1 * t)) (.neg (.const 0)))
     (e2 := .const (invSucc 1 * t)) fun _ => by qev)⟩

/-- **The interval of `rsB`** from a box of `S`. -/
def rsBI (t φ : Q) (Sb : ZBox) : Q × Q :=
  ivAdd (ivS (-(invSucc 7 + invSucc 1 * (t * t))) (ivS (mq 2) (zbMulR (uφB φ) Sb).1))
    (zbAdd (zbMulC (wQc t) (zbConj (uφB φ))) (zbNeg (zbMulC (wmhQc t) (uφB φ)))).1

theorem rsBI_spec {t φ : Q} (h0 : Q.Le 0 (φ * invSucc 3)) (h7 : Q.Le (φ * invSucc 3) (mq MT)) {S : Cx} {Sb : ZBox}
    (hS : InZB S Sb) : InIv (rsB t φ S) (rsBI t φ Sb) := by
  have hu := uφB_spec h0 h7
  have hUS := inZB_mulR hu hS
  have hT := inZB_add (inZB_eqv (mul_respects (eqv_symm (wLine_cq t)) (eqv_refl _)) (inZB_mulC (wQc t) (inZB_conj hu)))
    (inZB_neg (inZB_eqv (mul_respects (eqv_symm (wmh_cq t)) (eqv_refl _)) (inZB_mulC (wmhQc t) hu)))
  have hp : R.Eqv (-pT (R.ofQ t)) (R.ofQ (-(invSucc 7 + invSucc 1 * (t * t)))) :=
    RE.eqv [] (e1 := .neg (.add (.const (invSucc 7)) (.mul (.const (invSucc 1)) (.mul (.const t) (.const t)))))
      (e2 := .const (-(invSucc 7 + invSucc 1 * (t * t)))) fun _ => Q.eqv_refl _
  unfold rsB
  refine iv_in_add ?_ ⟨hT.1, hT.2.1⟩
  exact iv_in_eqv (R.mul_respects (R.eqv_symm hp) (R.eqv_refl _)) (iv_in_S _ (iv_in_S _ ⟨hUS.1, hUS.2.1⟩))

/-! ## The term checks -/

/-- `log(n+1) ∈ [l₁, l₂]`. -/
def lnatOK (n : Nat) (l1 l2 : Q) : Bool :=
  (decide (Q.Le l1 0) || (expOK l1 (kE l1) && decide (Q.Le (expHi l1 (kE l1)) (mq (n + 1))))) && expOK l2 (kE l2) &&
    decide (Q.Le (mq (n + 1)) (expLo l2 (kE l2)))

theorem lnat_in {n : Nat} {l1 l2 : Q} (h : lnatOK n l1 l2 = true) : InIv (R.lnat n) (l1, l2) := by
  simp only [lnatOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h3⟩, h4⟩ := h
  refine ⟨?_, lnat_hi h3 h4⟩
  rcases h1 with h0 | ⟨h1, h2⟩
  · exact R.le_trans (R.ofQ_le h0) (R.lnat_nonneg n)
  · exact lnat_lo h1 h2

/-- The exact inverses `1/(w+k)`, `k < K`: `iwₖ · (w + k) = 1`. -/
def invsOK (t : Q) (iw : List CQ) : Nat → Bool
  | 0 => true
  | k + 1 => invsOK t iw k && decide (Q.Eqv (qcMul (iw.getD k qc0) (wkq t k)).1 1) &&
      decide (Q.Eqv (qcMul (iw.getD k qc0) (wkq t k)).2 0)

theorem invs_spec {t : Q} {iw : List CQ} : ∀ K, invsOK t iw K = true →
    ∀ k, k < K → Eqv (cqc (iw.getD k qc0) * cqc (wkq t k)) (ofR (R.ofQ 1))
  | 0, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | K + 1, h, k, hk => by
    simp only [invsOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h0, h1⟩, h2⟩ := h
    rcases Nat.lt_or_ge k K with hlt | hge
    · exact invs_spec K h0 k hlt
    · have hkK : k = K := by omega
      subst hkK
      exact eqv_trans (eqv_symm (qcMul_spec _ _)) (cq_respects h1 h2)

/-- **The data of one term**: the method, the length of the chain, the period counts of `e^{−λₙ}` and of the main
  term, the sign of the main term's argument, the bracket of `log(n+1)`, the inverses `1/(w+k)`, the segment length and
  the checkpoint disks of the chain, the claimed box. -/
structure RST where
  kum : Bool
  K : Nat
  kE : Nat
  kM : Nat
  negM : Bool
  l1 : Q
  l2 : Q
  iw : List CQ
  L : Nat
  cps : List Dsk
  box : ZBox

def rst0 : RST := ⟨false, 0, 0, 0, false, 0, 0, [], 1, [], zb0⟩

/-- The number of segments of the chain (`cps` holds `J + 1` checkpoints). -/
abbrev segCount (d : RST) : Nat := d.cps.length - 1

/-- The boxes of `λₙ` and `e^{−λₙ}`. -/
abbrev blB (φ : Q) (n : Nat) : ZBox := (lamRe φ n, lamIm φ n)
abbrev belB (φ : Q) (n kE : Nat) : ZBox := expBoxN (ivNegR (lamRe φ n)) (lamIm φ n) kE

/-- The step of the term's chain (Kummer's or the asymptotic one, in disks). -/
def rsStep (t φ : Q) (n : Nat) (d : RST) : Nat → Dsk → Dsk :=
  if d.kum then kumStepD (dkOfZB (blB φ n)) (dkOfZB (belB φ n d.kE)) (fun k => d.iw.getD k qc0)
  else asyStepD (dkOfZB (belB φ n d.kE)) (dkOfZB (invlamB φ n)) t

/-- **The check of segment `j` of term `n`**: one kernel call. -/
def rsSegOK (t φ : Q) (n : Nat) (d : RST) (j : Nat) : Bool := segOK (rsStep t φ n d) d.K d.L d.cps j

/-- The initial disk of the chain. -/
def rsInit (φ : Q) (n : Nat) (d : RST) : Dsk := (qc0, if d.kum then mq 48 else mq 48 * negHi (lamRe φ n).1)

/-- The computed box of the term, from the last checkpoint. -/
def rsTermBox (t φ : Q) (D : PhaseD) (cI : Q × Q) (n : Nat) (d : RST) : ZBox :=
  if d.kum then zbAdd (mainB t φ D cI (d.l1, d.l2) d.negM d.kM) (zbNeg (dkBox (d.cps.getD (segCount d) dk0)))
  else dkBox (d.cps.getD (segCount d) dk0)

/-- **The check of one term** (without its segments). -/
def rsTermOK (t φ : Q) (D : PhaseD) (cI : Q × Q) (n : Nat) (d : RST) : Bool :=
  expBoxOK (ivNegR (lamRe φ n)) (lamIm φ n) d.kE && decide (d.K ≤ segCount d * d.L) &&
  dkSub (rsInit φ n d) (d.cps.getD 0 dk0) &&
  (if d.kum then
    lnatOK n d.l1 d.l2 &&
    expBoxOK (mReI t φ D (d.l1, d.l2)) (if d.negM then ivNegR (mImI t φ D (d.l1, d.l2)) else mImI t φ D (d.l1, d.l2)) d.kM &&
    decide (1 ≤ d.K) && invsOK t d.iw d.K
  else
    decide (2 ≤ d.K) && decide (0 < (pisqI n).1.num) && decide (0 < (pisqI n).2.num) && negHiOK (lamRe φ n).1 &&
    decide (0 < (mq 48 * negHi (lamRe φ n).1).num)) &&
  zbSub (rsTermBox t φ D cI n d) d.box

/-- **Under the check, `Tₙ` lies in the claimed box.** -/
theorem rsTerm_spec {t φ : Q} {Kk : Nat} (hc : CosLow φ Kk) (hφ : Q.Lt 0 φ) {Bb : Nat} (hbB : Q.Le φ (mq Bb))
    (h0 : Q.Le 0 φ) (h7 : Q.Le φ (mq MT)) (D : PhaseD) (hD : phOK t D = true) {cI : Q × Q} (hC : InIv cStir cI)
    (n : Nat) (d : RST) (h : rsTermOK t φ D cI n d = true)
    (hs : ∀ j, j < segCount d → rsSegOK t φ n d j = true) :
    InZB (Tint (wLine (R.ofQ t)) (lamRS n φ) (norm_le_cxM _) (lamRS_re_ge hc hφ n)) d.box := by
  unfold rsTermOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hE, hJ⟩, hc0⟩, hbr⟩, hsub⟩ := h
  have hbl := lam_box h0 h7 n
  have hbel := elam_box h0 h7 n d.kE hE
  refine inZB_sub hsub ?_
  unfold rsTermBox
  unfold rsInit at hc0
  cases hk : d.kum with
  | true =>
    rw [hk] at hbr hc0
    simp only [if_true, Bool.and_eq_true, decide_eq_true_eq] at hbr hc0
    obtain ⟨⟨⟨hl, hM⟩, hK⟩, hiw⟩ := hbr
    have hs' : ∀ i, i < segCount d →
        segOK (kumStepD (dkOfZB (blB φ n)) (dkOfZB (belB φ n d.kE)) (fun k => d.iw.getD k qc0)) d.K d.L d.cps i = true := by
      intro i hi
      have h := hs i hi
      unfold rsSegOK rsStep at h
      rw [hk] at h
      simpa using h
    show InZB _ (zbAdd (mainB t φ D cI (d.l1, d.l2) d.negM d.kM) (zbNeg (dkBox (d.cps.getD (segCount d) dk0))))
    exact term_kumS hc hφ hbB D hD hC (lnat_in hl) d.negM d.kM hM hK hbl hbel (invs_spec d.K hiw) hJ hc0 hs'
  | false =>
    rw [hk] at hbr hc0
    simp only [Bool.false_eq_true, if_false, Bool.and_eq_true, decide_eq_true_eq] at hbr hc0
    obtain ⟨⟨⟨⟨hK, h1⟩, h2⟩, hneg⟩, he0⟩ := hbr
    have hs' : ∀ i, i < segCount d →
        segOK (asyStepD (dkOfZB (belB φ n d.kE)) (dkOfZB (invlamB φ n)) t) d.K d.L d.cps i = true := by
      intro i hi
      have h := hs i hi
      unfold rsSegOK rsStep at h
      rw [hk] at h
      simpa using h
    show InZB _ (dkBox (d.cps.getD (segCount d) dk0))
    have he : R.Le (R.ofQ (mq 48) * R.exp (-(lamRS n φ).re)) (R.ofQ (mq 48 * negHi (lamRe φ n).1)) :=
      R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_trans (R.exp_mono (R.neg_le_neg hbl.1))
        (negHi_spec hneg))) (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _)))
    exact term_asyS hc hφ n hK hbel (invlam_box h0 h7 n _ h1 h2) he0 he hJ hc0 hs'

/-! ## The tail check -/

/-- `ρ = piL · (lower end of cos φ)`. -/
abbrev rhoQ (φ : Q) : Q := piL * (cφI φ).1

def tailOK (φ : Q) (N j : Nat) : Bool :=
  decide (Q.Le 0 (cφI φ).1) && decide (Q.Le 1 (rhoQ φ * mq ((N + 2) * (N + 2)))) &&
  decide (Q.Le (invSucc j) (mq 2 * rhoQ φ * mq (N + 2))) && negHiOK (rhoQ φ * mq ((N + 2) * (N + 2)))

/-- The tail bound as a rational. -/
abbrev tailE (φ : Q) (N j : Nat) : Q := mq (tailC j) * negHi (rhoQ φ * mq ((N + 2) * (N + 2)))

theorem tail_spec {t φ : Q} {Kk : Nat} (hc : CosLow φ Kk) (hφ : Q.Lt 0 φ) {Bb : Nat} (hbB : Q.Le φ (mq Bb))
    (h0 : Q.Le 0 φ) (h7 : Q.Le φ (mq MT)) {N j : Nat} (h : tailOK φ N j = true) :
    R.Le (norm (Tser (wLine (R.ofQ t)) (norm_le_cxM _) hc hφ hbB +
        -dsum (fun n => Tint (wLine (R.ofQ t)) (lamRS n φ) (norm_le_cxM _) (lamRS_re_ge hc hφ n)) N))
      (R.ofQ (tailE φ N j)) := by
  simp only [tailOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hc0, h1⟩, hj⟩, hneg⟩ := h
  have hcφ := (cφI_spec h0 h7).1
  refine R.le_trans (Tser_tail hc hφ hbB hcφ hc0 N j h1 hj) ?_
  exact R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (negHi_spec hneg)) (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _)))

/-! ## The box of `S` -/

/-- The sum of the claimed term boxes, `Σ_{n ≤ N}`. -/
def rsSumB (terms : List RST) : Nat → ZBox
  | 0 => (terms.getD 0 rst0).box
  | N + 1 => zbAdd (rsSumB terms N) (terms.getD (N + 1) rst0).box

theorem dsum_rsB (f : Nat → Cx) (terms : List RST) : ∀ N, (∀ n, n ≤ N → InZB (f n) (terms.getD n rst0).box) →
    InZB (dsum f N) (rsSumB terms N)
  | 0, h => h 0 (Nat.le_refl 0)
  | N + 1, h => inZB_add (dsum_rsB f terms N fun n hn => h n (Nat.le_succ_of_le hn)) (h (N + 1) (Nat.le_refl _))

theorem tel_alg' (S D : Cx) : Eqv S (D + (S + -D)) :=
  CE.eqv [S, D] (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1)))) (fun v => by cering) (fun v => by cering)

/-- The tail box. -/
abbrev tailBox (e : Q) : ZBox := ((-e, e), (-e, e))

/-- **`S` lies in the sum of the term boxes plus the tail box.** -/
theorem S_box {t φ : Q} {Kk : Nat} (hc : CosLow φ Kk) (hφ : Q.Lt 0 φ) {Bb : Nat} (hbB : Q.Le φ (mq Bb))
    (h0 : Q.Le 0 φ) (h7 : Q.Le φ (mq MT)) (D : PhaseD) (hD : phOK t D = true) {cI : Q × Q} (hC : InIv cStir cI)
    (N j : Nat) (terms : List RST) (hterms : ∀ n, n ≤ N → rsTermOK t φ D cI n (terms.getD n rst0) = true)
    (hsegs : ∀ n, n ≤ N → ∀ i, i < segCount (terms.getD n rst0) → rsSegOK t φ n (terms.getD n rst0) i = true)
    (ht : tailOK φ N j = true) :
    InZB (Tser (wLine (R.ofQ t)) (norm_le_cxM _) hc hφ hbB) (zbAdd (rsSumB terms N) (tailBox (tailE φ N j))) := by
  have hsum := dsum_rsB (fun n => Tint (wLine (R.ofQ t)) (lamRS n φ) (norm_le_cxM _) (lamRS_re_ge hc hφ n)) terms N
    fun n hn => rsTerm_spec hc hφ hbB h0 h7 D hD hC n _ (hterms n hn) (hsegs n hn)
  have htail := inZB_of_norm (tail_spec (t := t) hc hφ hbB h0 h7 ht)
  exact inZB_eqv (eqv_symm (tel_alg' _ _)) (inZB_add hsum htail)

/-! ## The certificate -/

/-- **The datum**: the height `t`, the angle `φ`, the phase datum at `t`, the number of terms `N`, the term data,
  the tail index `j`. -/
structure RSD where
  t : Q
  φ : Q
  D : PhaseD
  N : Nat
  terms : List RST
  j : Nat

/-- The per-term checks, one kernel call each. -/
abbrev RSDTerms (Rd : RSD) (cI : Q × Q) : Prop := ∀ n, n ≤ Rd.N → rsTermOK Rd.t Rd.φ Rd.D cI n (Rd.terms.getD n rst0) = true

/-- The per-segment checks, one kernel call each. -/
abbrev RSDSegs (Rd : RSD) : Prop :=
  ∀ n, n ≤ Rd.N → ∀ i, i < segCount (Rd.terms.getD n rst0) → rsSegOK Rd.t Rd.φ n (Rd.terms.getD n rst0) i = true

/-- The global check. -/
def rsOK (Rd : RSD) : Bool :=
  phOK Rd.t Rd.D && decide (Q.Le 0 Rd.φ) && decide (Q.Le Rd.φ (mq MT)) && decide (Q.Le 0 (Rd.φ * invSucc 3)) &&
  decide (Q.Le (Rd.φ * invSucc 3) (mq MT)) && tailOK Rd.φ Rd.N Rd.j

/-- The box of `S` and the interval of the bracket, from the datum. -/
def rsSb (Rd : RSD) : ZBox := zbAdd (rsSumB Rd.terms Rd.N) (tailBox (tailE Rd.φ Rd.N Rd.j))
def rsI (Rd : RSD) : Q × Q := rsBI Rd.t Rd.φ (rsSb Rd)

/-- **The Riemann–Siegel certificate**: under the checks, `rsI.1 ≥ 0 ⇒ Ξ(t) ≥ 0` and `rsI.2 ≤ 0 ⇒ Ξ(t) ≤ 0`. -/
theorem rs_xi_sign (Rd : RSD) {cI : Q × Q} (hC : InIv cStir cI) (hok : rsOK Rd = true) (hterms : RSDTerms Rd cI)
    (hsegs : RSDSegs Rd)
    {b : Q} {Kk : Nat} (hc : CosLow Rd.φ Kk) (hφ : Q.Lt 0 Rd.φ) (hB : BoxLow b Kk) (hb : Q.Le 0 b) {Bb : Nat}
    (hbB : Q.Le b (mq Bb)) {m : Nat} (hm : Q.Le (mq 4 * rho m) 1) {K : Nat}
    (hK : Q.Le (yK m (K + 1) + mq 4 * rho m) b) (hφK : Q.Le Rd.φ (yK m (K + 1))) (hφb : Q.Le Rd.φ b) (hφB : Q.Le Rd.φ (mq Bb)) :
    (Q.Le 0 (rsI Rd).1 → R.Le (R.ofQ 0) (RXi (R.ofQ Rd.t))) ∧ (Q.Le (rsI Rd).2 0 → R.Le (RXi (R.ofQ Rd.t)) (R.ofQ 0)) := by
  simp only [rsOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨hD, h0⟩, h7⟩, h04⟩, h74⟩, ht⟩ := hok
  have hS := S_box hc hφ hφB h0 h7 Rd.D hD hC Rd.N Rd.j Rd.terms hterms hsegs ht
  have hI := rsBI_spec (t := Rd.t) h04 h74 hS
  constructor
  · intro hpos
    exact rs_xi_nonneg hc hφ hB hb hbB hm hK hφK hφb Rd.t hφB (R.le_trans (R.ofQ_le hpos) hI.1)
  · intro hneg
    exact rs_xi_nonpos hc hφ hB hb hbB hm hK hφK hφb Rd.t hφB (R.le_trans hI.2 (R.ofQ_le hneg))

end Cx

end TDLean.Constructive
