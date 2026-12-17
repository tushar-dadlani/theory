/-
  TDLean.Constructive.CxZetaSeg -- **a kernel certificate for `ζ(σ + iτ)` uniformly over a σ-interval** (W575).
  Backlund's condition for the exact zero count at height `T` is `Re ζ(σ + iT) > 0` for every real `σ ∈ [1/2, 2]`.
  The W571 certificate handles one rational `s`; here the term boxes are taken uniformly in `σ ∈ [σ₁, σ₂]`:
  the trigonometric factors of `(n+1)^{−s}` depend on `τ` only, and the modulus bracket `[p₁, p₂]` is checked at both
  ends, `p₁ e^{σ₂ℓ₂} ≤ 1 ≤ p₂ e^{σ₁ℓ₁}` (`Cx.tdM2`, `Cx.td_mod2`, `Cx.td_spec2`). The three correction terms at
  `N₀ + 1` involve `s` and `1/(s−1)`, which now lie in boxes: boxes multiply (`Cx.zbMul`, `Cx.inZB_mul`) and invert
  (`Cx.zbInv`, `Cx.inZB_inv`: `1/z = z̄/|z|²` with `|z|²` bracketed and `R.inv` bounded by `Cx.inv_le_q`, `Cx.q_le_inv`).
  The tail of `Cx.emtail_tay` is bounded with `‖S_k(s)‖ ≤ emSB(‖s‖, k)` from the norms of the five coefficient
  polynomials (`Cx.norm_emS_le`) and `‖1/(s−1)‖` from its box (`Cx.tail_box_gen`). Hence `ζ_E(s) ∈ zdBox2`
  (`Cx.zetaE_box2`) and `ζ(x + iτ) ∈ zdBox2` for every real `x ∈ [σ₁, σ₂]` (`Cx.zseg_box`, `Cx.zseg_re_lo`), with
  `ζ = ζ_C` for any strip data. A chain of overlapping intervals covers `[1/2, 2]` by cotransitivity
  (`R.Lt.cotrans`, `Cx.ltQ`): the instances do this.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZetaCert
import TDLean.Constructive.CxZSign
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The modulus bracket over a σ-interval -/

/-- Checks of the modulus bracket over `σ ∈ [σ₁, σ₂]`: `p₁ e^{σ₂ℓ₂} ≤ 1 ≤ p₂ e^{σ₁ℓ₁}`. -/
def tdM2 (σ1 σ2 : Q) (d : TD) : Bool :=
  decide (Q.Le 0 d.p1) && decide (Q.Le 0 d.p2) &&
  expOK (σ2 * d.l2) (kE (σ2 * d.l2)) && decide (Q.Le (expHi (σ2 * d.l2) (kE (σ2 * d.l2)) * d.p1) 1) &&
  expOK (σ1 * d.l1) (kE (σ1 * d.l1)) && decide (Q.Le 1 (expLo (σ1 * d.l1) (kE (σ1 * d.l1)) * d.p2))

/-- **The modulus bracket, uniformly**: `p₁ ≤ e^{−x log(n+1)} ≤ p₂` for every real `x ∈ [σ₁, σ₂]`. -/
theorem td_mod2 {σ1 σ2 : Q} {x : R} (hσ : Q.Le 0 σ1) (hx1 : R.Le (R.ofQ σ1) x) (hx2 : R.Le x (R.ofQ σ2)) {n : Nat}
    {d : TD} (hl : tdL n d = true) (h : tdM2 σ1 σ2 d = true) :
    R.Le (R.ofQ d.p1) (R.exp (-(x * R.lnat n))) ∧ R.Le (R.exp (-(x * R.lnat n))) (R.ofQ d.p2) := by
  simp only [tdM2, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hp1, hp2⟩, hK2⟩, hu⟩, hK1⟩, hd⟩ := h
  have hl := td_l hl
  have hx0 : R.Le (R.ofQ 0) x := R.le_trans (R.ofQ_le hσ) hx1
  have hL0 := R.lnat_nonneg n
  have hxl0 : R.Le (R.ofQ 0) (x * R.lnat n) := R.mul_nonneg hx0 hL0
  have hx2' : R.Le (x * R.lnat n) (R.ofQ (σ2 * d.l2)) :=
    R.le_trans (R.mul_le_mul_nonneg hx2 hL0)
      (R.le_of_le_of_eqv (R.mul_le_mul_left' (R.le_trans hx0 hx2) hl.2) (R.eqv_symm (ofQ_mul2 _ _)))
  have hx1' : R.Le (R.ofQ (σ1 * d.l1)) (x * R.lnat n) :=
    R.le_trans (R.le_of_eqv_of_le (ofQ_mul2 _ _) (R.mul_le_mul_left' (R.ofQ_le hσ) hl.1)) (R.mul_le_mul_nonneg hx1 hL0)
  exact ⟨zx_neg_lo hxl0 hx2' hp1 hK2 hu, zx_neg_hi hxl0 hx1' hp2 hK1 hd⟩

/-- The components of `(n+1)^{−s}` with `Im s = τ` and a real part left as is. -/
theorem npow_re_x {s : Cx} {τ : Q} (him : R.Eqv s.im (R.ofQ τ)) (n : Nat) :
    R.Eqv (npow s n).re (R.exp (-(s.re * R.lnat n)) * R.cos (R.ofQ τ * R.lnat n)) :=
  R.mul_respects (R.exp_respects (RE.eqv [s.re, s.im, R.lnat n]
      (e1 := .neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0)))))
      (e2 := .neg (.mul (.var 0) (.var 2))) fun v => by zq))
    (R.eqv_trans (R.cos_respects (R.eqv_trans (RE.eqv [s.re, s.im, R.lnat n]
      (e1 := .neg (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.var 2))))
      (e2 := .neg (.mul (.var 1) (.var 2))) fun v => by zq) (R.neg_respects (R.mul_respects him (R.eqv_refl _)))))
      (R.cos_neg _))

theorem npow_im_x {s : Cx} {τ : Q} (him : R.Eqv s.im (R.ofQ τ)) (n : Nat) :
    R.Eqv (npow s n).im (-(R.exp (-(s.re * R.lnat n)) * R.sin (R.ofQ τ * R.lnat n))) :=
  R.eqv_trans (R.mul_respects (R.exp_respects (RE.eqv [s.re, s.im, R.lnat n]
      (e1 := .neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0)))))
      (e2 := .neg (.mul (.var 0) (.var 2))) fun v => by zq))
    (R.eqv_trans (R.sin_respects (R.eqv_trans (RE.eqv [s.re, s.im, R.lnat n]
      (e1 := .neg (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.var 2))))
      (e2 := .neg (.mul (.var 1) (.var 2))) fun v => by zq) (R.neg_respects (R.mul_respects him (R.eqv_refl _)))))
      (R.sin_neg _)))
    (RE.eqv [R.exp (-(s.re * R.lnat n)), R.sin (R.ofQ τ * R.lnat n)]
      (e1 := .mul (.var 0) (.neg (.var 1))) (e2 := .neg (.mul (.var 0) (.var 1))) fun v => by zq)

/-- The term checks over the σ-interval. -/
def tdOK2 (σ1 σ2 τ : Q) (n : Nat) (d : TD) : Bool := tdL n d && tdM2 σ1 σ2 d && tdT τ d

/-- **The term box, uniformly in `σ ∈ [σ₁, σ₂]`.** -/
theorem td_spec2 {s : Cx} {σ1 σ2 τ : Q} (hx1 : R.Le (R.ofQ σ1) s.re) (hx2 : R.Le s.re (R.ofQ σ2))
    (him : R.Eqv s.im (R.ofQ τ)) (hσ : Q.Le 0 σ1) (hτ : Q.Le 0 τ) {n : Nat} {d : TD} (h : tdOK2 σ1 σ2 τ n d = true) :
    InZB (npow s n) (tdBox τ d) := by
  simp only [tdOK2, Bool.and_eq_true] at h
  obtain ⟨⟨hL, hM⟩, hT⟩ := h
  have hm := td_mod2 hσ hx1 hx2 hL hM
  have ht := td_trig hτ hL hT
  have hp1 : Q.Le 0 d.p1 := by
    simp only [tdM2, Bool.and_eq_true, decide_eq_true_eq] at hM; exact hM.1.1.1.1.1
  have hre' := npow_re_x him n
  have him' := npow_im_x him n
  have hS1 := lo_enc hm.1 hm.2 hp1 ht.2.1
  have hS2 := hi_enc hm.1 hm.2 hp1 ht.2.2
  refine ⟨R.le_of_le_of_eqv (R.le_trans (R.ofQ_le (rdn_le _ _)) (lo_enc hm.1 hm.2 hp1 ht.1.1)) (R.eqv_symm hre'),
    R.le_of_eqv_of_le hre' (R.le_trans (hi_enc hm.1 hm.2 hp1 ht.1.2) (R.ofQ_le (rup_ge _ _))),
    R.le_of_le_of_eqv (R.le_trans (R.ofQ_le (rdn_le _ _)) (R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (-encHi d.p1 d.p2 (tdSin τ d).2))
      (e2 := .neg (.const (encHi d.p1 d.p2 (tdSin τ d).2))) fun v => by zq) (R.neg_le_neg hS2))) (R.eqv_symm him'),
    R.le_of_eqv_of_le him' (R.le_trans (R.le_of_le_of_eqv (R.neg_le_neg hS1) (RE.eqv []
      (e1 := .neg (.const (encLo d.p1 d.p2 (tdSin τ d).1))) (e2 := .const (-encLo d.p1 d.p2 (tdSin τ d).1)) fun v => by zq))
      (R.ofQ_le (rup_ge _ _)))⟩

/-- The per-term check over the σ-interval, against an explicit box. -/
def tchk2 (σ1 σ2 τ : Q) (n : Nat) (d : TD) (b : ZBox) : Bool := tdOK2 σ1 σ2 τ n d && zbSub (tdBox τ d) b

theorem tchk2_spec {s : Cx} {σ1 σ2 τ : Q} (hx1 : R.Le (R.ofQ σ1) s.re) (hx2 : R.Le s.re (R.ofQ σ2))
    (him : R.Eqv s.im (R.ofQ τ)) (hσ : Q.Le 0 σ1) (hτ : Q.Le 0 τ) {n : Nat} {d : TD} {b : ZBox}
    (h : tchk2 σ1 σ2 τ n d b = true) : InZB (npow s n) b := by
  simp only [tchk2, Bool.and_eq_true] at h
  exact inZB_sub h.2 (td_spec2 hx1 hx2 him hσ hτ h.1)

/-! ## Products and inverses of boxes -/

/-- The product of two boxes, rounded outwards. -/
def zbMul (a b : ZBox) : ZBox :=
  zbAdd (ivMul a.1 b.1, ivMul a.1 b.2) (ivNeg (ivMul a.2 b.2), ivMul a.2 b.1)

theorem inZB_mul {z w : Cx} {a b : ZBox} (hz : InZB z a) (hw : InZB w b) : InZB (z * w) (zbMul a b) := by
  have h1 : R.Le (R.ofQ a.1.1) z.re ∧ R.Le z.re (R.ofQ a.1.2) := ⟨hz.1, hz.2.1⟩
  have h2 : R.Le (R.ofQ a.2.1) z.im ∧ R.Le z.im (R.ofQ a.2.2) := ⟨hz.2.2.1, hz.2.2.2⟩
  have k1 : R.Le (R.ofQ b.1.1) w.re ∧ R.Le w.re (R.ofQ b.1.2) := ⟨hw.1, hw.2.1⟩
  have k2 : R.Le (R.ofQ b.2.1) w.im ∧ R.Le w.im (R.ofQ b.2.2) := ⟨hw.2.2.1, hw.2.2.2⟩
  have hn := iv_in_neg ⟨ivMul_lo h2 k2, ivMul_hi h2 k2⟩
  exact ⟨iv_add_lo (ivMul_lo h1 k1) hn.1, iv_add_hi (ivMul_hi h1 k1) hn.2,
    iv_add_lo (ivMul_lo h1 k2) (ivMul_lo h2 k1), iv_add_hi (ivMul_hi h1 k2) (ivMul_hi h2 k1)⟩

/-- A bracket for `|z|²` from a box of `z`. -/
def zbNsq (b : ZBox) : Q × Q := ivAdd (ivMul b.1 b.1) (ivMul b.2 b.2)

/-- A bracket for `1/|z|²`. -/
def zbInvI (b : ZBox) : Q × Q := (qinvS (zbNsq b).2, qinvS (zbNsq b).1)

/-- The box of `1/z = z̄/|z|²`. -/
def zbInv (b : ZBox) : ZBox := (ivMul b.1 (zbInvI b), ivNeg (ivMul b.2 (zbInvI b)))

/-- The checks: `|z|² ≥ 1/2` and the two rational reciprocals are exact. -/
def zbInvOK (b : ZBox) : Bool :=
  decide (Q.Le (invSucc 1) (zbNsq b).1) && decide (Q.Eqv ((zbNsq b).1 * qinvS (zbNsq b).1) 1) &&
  decide (Q.Le 0 (qinvS (zbNsq b).1)) && decide (Q.Eqv ((zbNsq b).2 * qinvS (zbNsq b).2) 1) &&
  decide (Q.Le 0 (qinvS (zbNsq b).2))

/-- **`1/z ∈ zbInv b`** for `z ∈ b`. -/
theorem inZB_inv {z : Cx} (a : Apart0 z) {b : ZBox} (h : zbInvOK b = true) (hz : InZB z b) :
    InZB (inv z a) (zbInv b) := by
  simp only [zbInvOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hm, h11⟩, h10⟩, h21⟩, h20⟩ := h
  have h1 : R.Le (R.ofQ b.1.1) z.re ∧ R.Le z.re (R.ofQ b.1.2) := ⟨hz.1, hz.2.1⟩
  have h2 : R.Le (R.ofQ b.2.1) z.im ∧ R.Le z.im (R.ofQ b.2.2) := ⟨hz.2.2.1, hz.2.2.2⟩
  have hN : R.Le (R.ofQ (zbNsq b).1) (normSq z) ∧ R.Le (normSq z) (R.ofQ (zbNsq b).2) :=
    iv_in_add ⟨ivMul_lo h1 h1, ivMul_hi h1 h1⟩ ⟨ivMul_lo h2 h2, ivMul_hi h2 h2⟩
  have hX : R.Le (R.ofQ (invSucc 1)) (normSq z) := R.le_trans (R.ofQ_le hm) hN.1
  have hI : R.Le (R.ofQ (zbInvI b).1) (R.inv (normSq z) (normSqPB a)) ∧
      R.Le (R.inv (normSq z) (normSqPB a)) (R.ofQ (zbInvI b).2) :=
    ⟨q_le_inv _ hX hN.2 h21 h20, inv_le_q _ hX hN.1 h11 h10⟩
  have hn := iv_in_neg ⟨ivMul_lo h2 hI, ivMul_hi h2 hI⟩
  exact ⟨ivMul_lo h1 hI, ivMul_hi h1 hI, hn.1, hn.2⟩

/-- A rational bound of `‖z‖` from a box. -/
def bxNrm (b : ZBox) : Q := (Q.abs b.1.1 + Q.abs b.1.2) + (Q.abs b.2.1 + Q.abs b.2.2)

theorem abs_le_of_iv {x : R} {a b : Q} (h1 : R.Le (R.ofQ a) x) (h2 : R.Le x (R.ofQ b)) :
    R.Le (R.abs x) (R.ofQ (Q.abs a + Q.abs b)) := by
  refine R.abs_le_of_both ?_ ?_
  · exact R.le_trans h2 (R.ofQ_le (Q.le_trans (Q.le_abs_self b) (Q.le_of_le_of_eqv (Q.le_add_of_nonneg_left (Q.abs_nonneg a))
      (Q.eqv_refl _))))
  · refine R.le_trans (R.neg_le_neg h1) (R.le_of_eqv_of_le (RE.eqv [] (e1 := .neg (.const a)) (e2 := .const (-a)) fun v => by zq)
      (R.ofQ_le (Q.le_trans (Q.le_abs_self (-a)) (Q.le_of_eqv_of_le (Q.eqv_symm (Q.abs_neg a)) (Q.le_add_of_nonneg_right (Q.abs_nonneg b))))))

theorem norm_le_of_box {z : Cx} {b : ZBox} (hz : InZB z b) : R.Le (norm z) (R.ofQ (bxNrm b)) :=
  R.le_of_le_of_eqv (R.add_le_add (abs_le_of_iv hz.1 hz.2.1) (abs_le_of_iv hz.2.2.1 hz.2.2.2)) R.ofQ_add

/-! ## Norm bounds of the Taylor coefficients `S_k(s)` -/

theorem nadd {z w : Cx} {a b : Q} (hz : R.Le (norm z) (R.ofQ a)) (hw : R.Le (norm w) (R.ofQ b)) :
    R.Le (norm (z + w)) (R.ofQ (a + b)) :=
  R.le_trans (norm_add_le _ _) (R.le_of_le_of_eqv (R.add_le_add hz hw) R.ofQ_add)

theorem nmul {z w : Cx} {a b : Q} (hz : R.Le (norm z) (R.ofQ a)) (hw : R.Le (norm w) (R.ofQ b)) :
    R.Le (norm (z * w)) (R.ofQ (a * b)) :=
  R.le_of_le_of_eqv (norm_mul_le2 hz hw) (R.eqv_symm (ofQ_mul2 _ _))

theorem nnegB {z : Cx} {a : Q} (hz : R.Le (norm z) (R.ofQ a)) : R.Le (norm (-z)) (R.ofQ a) :=
  R.le_of_eqv_of_le (norm_neg _) hz

theorem nofQ (q : Q) : R.Le (norm (ofR (R.ofQ q))) (R.ofQ (Q.abs q)) :=
  R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_ofQ_eqv q))

/-- The rational bounds of the coefficient polynomials at `‖s‖ ≤ B`. -/
abbrev emAB (B : Q) : Q := (B + 1) * Q.abs (invSucc 1)
abbrev emBB (B : Q) : Q := (B * (B + 1)) * Q.abs (invSucc 11)
/-- `‖S_k(s)‖ ≤ emSB B k` for `‖s‖ ≤ B`. -/
def emSB (B : Q) (k : Nat) : Q :=
  (emAB B + (emBB B + emBB B)) * qpw (Q.abs 1) k + emBB B * qpw (Q.abs 2) k +
    ((emAB B + emBB B) + Q.abs 1) * qpw (Q.abs 1 + B) k + (emAB B + (emBB B + emBB B)) * qpw B k +
    emBB B * qpw (B + Q.abs 1) k

theorem norm_emA_le {s : Cx} {B : Q} (hB : R.Le (norm s) (R.ofQ B)) : R.Le (norm (emA s)) (R.ofQ (emAB B)) :=
  nmul (nadd hB (R.le_trans norm_neg_one_le (R.ofQ_le (Q.le_refl _)))) (nofQ _)

theorem norm_emB_le {s : Cx} {B : Q} (hB : R.Le (norm s) (R.ofQ B)) : R.Le (norm (emB s)) (R.ofQ (emBB B)) :=
  nmul (nmul hB (nadd hB (R.le_trans norm_neg_one_le (R.ofQ_le (Q.le_refl _))))) (nofQ _)

/-- **`‖S_k(s)‖ ≤ emSB B k`** for `‖s‖ ≤ B`. -/
theorem norm_emS_le {s : Cx} {B : Q} (hB : R.Le (norm s) (R.ofQ B)) (k : Nat) :
    R.Le (norm (emS s k)) (R.ofQ (emSB B k)) := by
  have hA := norm_emA_le hB
  have hBb := norm_emB_le hB
  have h1 : R.Le (norm (-ofR (R.ofQ 1))) (R.ofQ (Q.abs 1)) := R.le_trans norm_neg_one_le (R.ofQ_le (Q.le_refl _))
  have hb3 : R.Le (norm (emb3 s)) (R.ofQ (Q.abs 1 + B)) := nadd (nofQ 1) (nnegB hB)
  have hb4 : R.Le (norm (emb4 s)) (R.ofQ B) := nnegB hB
  have hb5 : R.Le (norm (emb5 s)) (R.ofQ (B + Q.abs 1)) := nnegB (nadd hB (nofQ 1))
  exact nadd (nadd (nadd (nadd (nmul (nadd hA (nadd hBb hBb)) (norm_pow_le (nofQ 1) k))
    (nmul (nnegB hBb) (norm_pow_le (nofQ 2) k))) (nmul (nadd (nadd hA hBb) (nofQ 1)) (norm_pow_le hb3 k)))
    (nmul (nadd (nnegB hA) (nnegB (nadd hBb hBb))) (norm_pow_le hb4 k))) (nmul hBb (norm_pow_le hb5 k))

/-! ### Sharper: the exact value at the left endpoint plus a variation bound

  The five terms of `S_k(s) = Σᵢ cᵢ(s) βᵢ(s)ᵏ` cancel massively (`S_k = 0` for `k ≤ 4`), so term-by-term norm bounds
  are useless over an interval. Instead `S_k(s) = S_k(s₁) + (S_k(s) − S_k(s₁))` with `s₁` the rational left endpoint,
  the first exact (`Cx.emS_cq`) and the difference bounded through `aᵏ − bᵏ = Σ aʲ(a − b)b^{k−1−j}`
  (`Cx.norm_pow_sub`): `‖S_k(s) − S_k(s₁)‖ ≤ emSD`, of relative size `k ‖s − s₁‖/‖s‖`. -/

theorem pow0_mul (a : Cx) :
    Eqv (pow a 0 * a) (a) :=
  ⟨RE.eqv [(a).re, (a).im]
      (e1 := (.add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.var 1)))))
      (e2 := (.var 0))
      fun v => by qringc,
    RE.eqv [(a).re, (a).im]
      (e1 := (.add (.mul (.const 1) (.var 1)) (.mul (.const 0) (.var 0))))
      (e2 := (.var 1))
      fun v => by qringc⟩

theorem pow_sub_step (x y a b : Cx) :
    Eqv (x * a + -(y * b)) (x * (a + -b) + (x + -y) * b) :=
  ⟨RE.eqv [(x).re, (x).im, (y).re, (y).im, (a).re, (a).im, (b).re, (b).im]
      (e1 := (.add (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.neg (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7)))))))
      (e2 := (.add (.add (.mul (.var 0) (.add (.var 4) (.neg (.var 6)))) (.neg (.mul (.var 1) (.add (.var 5) (.neg (.var 7)))))) (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 6)) (.neg (.mul (.add (.var 1) (.neg (.var 3))) (.var 7))))))
      fun v => by qringc,
    RE.eqv [(x).re, (x).im, (y).re, (y).im, (a).re, (a).im, (b).re, (b).im]
      (e1 := (.add (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.neg (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6))))))
      (e2 := (.add (.add (.mul (.var 0) (.add (.var 5) (.neg (.var 7)))) (.mul (.var 1) (.add (.var 4) (.neg (.var 6))))) (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 7)) (.mul (.add (.var 1) (.neg (.var 3))) (.var 6)))))
      fun v => by qringc⟩

theorem sub5_alg (a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 : Cx) :
    Eqv ((a1 + a2 + a3 + a4 + a5) + -(b1 + b2 + b3 + b4 + b5)) ((a1 + -b1) + (a2 + -b2) + (a3 + -b3) + (a4 + -b4) + (a5 + -b5)) :=
  ⟨RE.eqv [(a1).re, (a1).im, (a2).re, (a2).im, (a3).re, (a3).im, (a4).re, (a4).im, (a5).re, (a5).im, (b1).re, (b1).im, (b2).re, (b2).im, (b3).re, (b3).im, (b4).re, (b4).im, (b5).re, (b5).im]
      (e1 := (.add (.add (.add (.add (.add (.var 0) (.var 2)) (.var 4)) (.var 6)) (.var 8)) (.neg (.add (.add (.add (.add (.var 10) (.var 12)) (.var 14)) (.var 16)) (.var 18)))))
      (e2 := (.add (.add (.add (.add (.add (.var 0) (.neg (.var 10))) (.add (.var 2) (.neg (.var 12)))) (.add (.var 4) (.neg (.var 14)))) (.add (.var 6) (.neg (.var 16)))) (.add (.var 8) (.neg (.var 18)))))
      fun v => by qringc,
    RE.eqv [(a1).re, (a1).im, (a2).re, (a2).im, (a3).re, (a3).im, (a4).re, (a4).im, (a5).re, (a5).im, (b1).re, (b1).im, (b2).re, (b2).im, (b3).re, (b3).im, (b4).re, (b4).im, (b5).re, (b5).im]
      (e1 := (.add (.add (.add (.add (.add (.var 1) (.var 3)) (.var 5)) (.var 7)) (.var 9)) (.neg (.add (.add (.add (.add (.var 11) (.var 13)) (.var 15)) (.var 17)) (.var 19)))))
      (e2 := (.add (.add (.add (.add (.add (.var 1) (.neg (.var 11))) (.add (.var 3) (.neg (.var 13)))) (.add (.var 5) (.neg (.var 15)))) (.add (.var 7) (.neg (.var 17)))) (.add (.var 9) (.neg (.var 19)))))
      fun v => by qringc⟩

theorem term_sub1 (c c' p : Cx) :
    Eqv (c * p + -(c' * p)) ((c + -c') * p) :=
  ⟨RE.eqv [(c).re, (c).im, (c').re, (c').im, (p).re, (p).im]
      (e1 := (.add (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.neg (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))))
      (e2 := (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 4)) (.neg (.mul (.add (.var 1) (.neg (.var 3))) (.var 5)))))
      fun v => by qringc,
    RE.eqv [(c).re, (c).im, (c').re, (c').im, (p).re, (p).im]
      (e1 := (.add (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.neg (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))))))
      (e2 := (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 5)) (.mul (.add (.var 1) (.neg (.var 3))) (.var 4))))
      fun v => by qringc⟩

theorem term_sub2 (c c' p p' : Cx) :
    Eqv (c * p + -(c' * p')) ((c + -c') * p + c' * (p + -p')) :=
  ⟨RE.eqv [(c).re, (c).im, (c').re, (c').im, (p).re, (p).im, (p').re, (p').im]
      (e1 := (.add (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.neg (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7)))))))
      (e2 := (.add (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 4)) (.neg (.mul (.add (.var 1) (.neg (.var 3))) (.var 5)))) (.add (.mul (.var 2) (.add (.var 4) (.neg (.var 6)))) (.neg (.mul (.var 3) (.add (.var 5) (.neg (.var 7))))))))
      fun v => by qringc,
    RE.eqv [(c).re, (c).im, (c').re, (c').im, (p).re, (p).im, (p').re, (p').im]
      (e1 := (.add (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.neg (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6))))))
      (e2 := (.add (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 5)) (.mul (.add (.var 1) (.neg (.var 3))) (.var 4))) (.add (.mul (.var 2) (.add (.var 5) (.neg (.var 7)))) (.mul (.var 3) (.add (.var 4) (.neg (.var 6)))))))
      fun v => by qringc⟩

theorem dA_alg (s s' : Cx) :
    Eqv (emA s + -emA s') ((s + -s') * ofR (R.ofQ (invSucc 1))) :=
  ⟨RE.eqv [(s).re, (s).im, (s').re, (s').im]
      (e1 := (.add (.add (.mul (.add (.var 0) (.neg (.const 1))) (.const (invSucc 1))) (.neg (.mul (.add (.var 1) (.neg (.const 0))) (.const 0)))) (.neg (.add (.mul (.add (.var 2) (.neg (.const 1))) (.const (invSucc 1))) (.neg (.mul (.add (.var 3) (.neg (.const 0))) (.const 0)))))))
      (e2 := (.add (.mul (.add (.var 0) (.neg (.var 2))) (.const (invSucc 1))) (.neg (.mul (.add (.var 1) (.neg (.var 3))) (.const 0)))))
      fun v => by qringc,
    RE.eqv [(s).re, (s).im, (s').re, (s').im]
      (e1 := (.add (.add (.mul (.add (.var 0) (.neg (.const 1))) (.const 0)) (.mul (.add (.var 1) (.neg (.const 0))) (.const (invSucc 1)))) (.neg (.add (.mul (.add (.var 2) (.neg (.const 1))) (.const 0)) (.mul (.add (.var 3) (.neg (.const 0))) (.const (invSucc 1)))))))
      (e2 := (.add (.mul (.add (.var 0) (.neg (.var 2))) (.const 0)) (.mul (.add (.var 1) (.neg (.var 3))) (.const (invSucc 1)))))
      fun v => by qringc⟩

theorem dB_alg (s s' : Cx) :
    Eqv (emB s + -emB s') (((s + -s') * (s + s' + -ofR (R.ofQ 1))) * ofR (R.ofQ (invSucc 11))) :=
  ⟨RE.eqv [(s).re, (s).im, (s').re, (s').im]
      (e1 := (.add (.add (.mul (.add (.mul (.var 0) (.add (.var 0) (.neg (.const 1)))) (.neg (.mul (.var 1) (.add (.var 1) (.neg (.const 0)))))) (.const (invSucc 11))) (.neg (.mul (.add (.mul (.var 0) (.add (.var 1) (.neg (.const 0)))) (.mul (.var 1) (.add (.var 0) (.neg (.const 1))))) (.const 0)))) (.neg (.add (.mul (.add (.mul (.var 2) (.add (.var 2) (.neg (.const 1)))) (.neg (.mul (.var 3) (.add (.var 3) (.neg (.const 0)))))) (.const (invSucc 11))) (.neg (.mul (.add (.mul (.var 2) (.add (.var 3) (.neg (.const 0)))) (.mul (.var 3) (.add (.var 2) (.neg (.const 1))))) (.const 0)))))))
      (e2 := (.add (.mul (.add (.mul (.add (.var 0) (.neg (.var 2))) (.add (.add (.var 0) (.var 2)) (.neg (.const 1)))) (.neg (.mul (.add (.var 1) (.neg (.var 3))) (.add (.add (.var 1) (.var 3)) (.neg (.const 0)))))) (.const (invSucc 11))) (.neg (.mul (.add (.mul (.add (.var 0) (.neg (.var 2))) (.add (.add (.var 1) (.var 3)) (.neg (.const 0)))) (.mul (.add (.var 1) (.neg (.var 3))) (.add (.add (.var 0) (.var 2)) (.neg (.const 1))))) (.const 0)))))
      fun v => by qringc,
    RE.eqv [(s).re, (s).im, (s').re, (s').im]
      (e1 := (.add (.add (.mul (.add (.mul (.var 0) (.add (.var 0) (.neg (.const 1)))) (.neg (.mul (.var 1) (.add (.var 1) (.neg (.const 0)))))) (.const 0)) (.mul (.add (.mul (.var 0) (.add (.var 1) (.neg (.const 0)))) (.mul (.var 1) (.add (.var 0) (.neg (.const 1))))) (.const (invSucc 11)))) (.neg (.add (.mul (.add (.mul (.var 2) (.add (.var 2) (.neg (.const 1)))) (.neg (.mul (.var 3) (.add (.var 3) (.neg (.const 0)))))) (.const 0)) (.mul (.add (.mul (.var 2) (.add (.var 3) (.neg (.const 0)))) (.mul (.var 3) (.add (.var 2) (.neg (.const 1))))) (.const (invSucc 11)))))))
      (e2 := (.add (.mul (.add (.mul (.add (.var 0) (.neg (.var 2))) (.add (.add (.var 0) (.var 2)) (.neg (.const 1)))) (.neg (.mul (.add (.var 1) (.neg (.var 3))) (.add (.add (.var 1) (.var 3)) (.neg (.const 0)))))) (.const 0)) (.mul (.add (.mul (.add (.var 0) (.neg (.var 2))) (.add (.add (.var 1) (.var 3)) (.neg (.const 0)))) (.mul (.add (.var 1) (.neg (.var 3))) (.add (.add (.var 0) (.var 2)) (.neg (.const 1))))) (.const (invSucc 11)))))
      fun v => by qringc⟩

theorem dc1_alg (A A' B B' : Cx) :
    Eqv ((A + (B + B)) + -(A' + (B' + B'))) ((A + -A') + ((B + -B') + (B + -B'))) :=
  ⟨RE.eqv [(A).re, (A).im, (A').re, (A').im, (B).re, (B).im, (B').re, (B').im]
      (e1 := (.add (.add (.var 0) (.add (.var 4) (.var 4))) (.neg (.add (.var 2) (.add (.var 6) (.var 6))))))
      (e2 := (.add (.add (.var 0) (.neg (.var 2))) (.add (.add (.var 4) (.neg (.var 6))) (.add (.var 4) (.neg (.var 6))))))
      fun v => by qringc,
    RE.eqv [(A).re, (A).im, (A').re, (A').im, (B).re, (B).im, (B').re, (B').im]
      (e1 := (.add (.add (.var 1) (.add (.var 5) (.var 5))) (.neg (.add (.var 3) (.add (.var 7) (.var 7))))))
      (e2 := (.add (.add (.var 1) (.neg (.var 3))) (.add (.add (.var 5) (.neg (.var 7))) (.add (.var 5) (.neg (.var 7))))))
      fun v => by qringc⟩

theorem dc2_alg (B B' : Cx) :
    Eqv (-B + -(-B')) (-(B + -B')) :=
  ⟨RE.eqv [(B).re, (B).im, (B').re, (B').im]
      (e1 := (.add (.neg (.var 0)) (.neg (.neg (.var 2)))))
      (e2 := (.neg (.add (.var 0) (.neg (.var 2)))))
      fun v => by qringc,
    RE.eqv [(B).re, (B).im, (B').re, (B').im]
      (e1 := (.add (.neg (.var 1)) (.neg (.neg (.var 3)))))
      (e2 := (.neg (.add (.var 1) (.neg (.var 3)))))
      fun v => by qringc⟩

theorem dc3_alg (A A' B B' : Cx) :
    Eqv (((A + B) + ofR (R.ofQ 1)) + -((A' + B') + ofR (R.ofQ 1))) ((A + -A') + (B + -B')) :=
  ⟨RE.eqv [(A).re, (A).im, (A').re, (A').im, (B).re, (B).im, (B').re, (B').im]
      (e1 := (.add (.add (.add (.var 0) (.var 4)) (.const 1)) (.neg (.add (.add (.var 2) (.var 6)) (.const 1)))))
      (e2 := (.add (.add (.var 0) (.neg (.var 2))) (.add (.var 4) (.neg (.var 6)))))
      fun v => by qringc,
    RE.eqv [(A).re, (A).im, (A').re, (A').im, (B).re, (B).im, (B').re, (B').im]
      (e1 := (.add (.add (.add (.var 1) (.var 5)) (.const 0)) (.neg (.add (.add (.var 3) (.var 7)) (.const 0)))))
      (e2 := (.add (.add (.var 1) (.neg (.var 3))) (.add (.var 5) (.neg (.var 7)))))
      fun v => by qringc⟩

theorem dc4_alg (A A' B B' : Cx) :
    Eqv ((-A + -(B + B)) + -(-A' + -(B' + B'))) (-(A + -A') + -((B + -B') + (B + -B'))) :=
  ⟨RE.eqv [(A).re, (A).im, (A').re, (A').im, (B).re, (B).im, (B').re, (B').im]
      (e1 := (.add (.add (.neg (.var 0)) (.neg (.add (.var 4) (.var 4)))) (.neg (.add (.neg (.var 2)) (.neg (.add (.var 6) (.var 6)))))))
      (e2 := (.add (.neg (.add (.var 0) (.neg (.var 2)))) (.neg (.add (.add (.var 4) (.neg (.var 6))) (.add (.var 4) (.neg (.var 6)))))))
      fun v => by qringc,
    RE.eqv [(A).re, (A).im, (A').re, (A').im, (B).re, (B).im, (B').re, (B').im]
      (e1 := (.add (.add (.neg (.var 1)) (.neg (.add (.var 5) (.var 5)))) (.neg (.add (.neg (.var 3)) (.neg (.add (.var 7) (.var 7)))))))
      (e2 := (.add (.neg (.add (.var 1) (.neg (.var 3)))) (.neg (.add (.add (.var 5) (.neg (.var 7))) (.add (.var 5) (.neg (.var 7)))))))
      fun v => by qringc⟩

theorem db3_alg (s s' : Cx) :
    Eqv (emb3 s + -emb3 s') (-(s + -s')) :=
  ⟨RE.eqv [(s).re, (s).im, (s').re, (s').im]
      (e1 := (.add (.add (.const 1) (.neg (.var 0))) (.neg (.add (.const 1) (.neg (.var 2))))))
      (e2 := (.neg (.add (.var 0) (.neg (.var 2)))))
      fun v => by qringc,
    RE.eqv [(s).re, (s).im, (s').re, (s').im]
      (e1 := (.add (.add (.const 0) (.neg (.var 1))) (.neg (.add (.const 0) (.neg (.var 3))))))
      (e2 := (.neg (.add (.var 1) (.neg (.var 3)))))
      fun v => by qringc⟩

theorem db4_alg (s s' : Cx) :
    Eqv (emb4 s + -emb4 s') (-(s + -s')) :=
  ⟨RE.eqv [(s).re, (s).im, (s').re, (s').im]
      (e1 := (.add (.neg (.var 0)) (.neg (.neg (.var 2)))))
      (e2 := (.neg (.add (.var 0) (.neg (.var 2)))))
      fun v => by qringc,
    RE.eqv [(s).re, (s).im, (s').re, (s').im]
      (e1 := (.add (.neg (.var 1)) (.neg (.neg (.var 3)))))
      (e2 := (.neg (.add (.var 1) (.neg (.var 3)))))
      fun v => by qringc⟩

theorem db5_alg (s s' : Cx) :
    Eqv (emb5 s + -emb5 s') (-(s + -s')) :=
  ⟨RE.eqv [(s).re, (s).im, (s').re, (s').im]
      (e1 := (.add (.neg (.add (.var 0) (.const 1))) (.neg (.neg (.add (.var 2) (.const 1))))))
      (e2 := (.neg (.add (.var 0) (.neg (.var 2)))))
      fun v => by qringc,
    RE.eqv [(s).re, (s).im, (s').re, (s').im]
      (e1 := (.add (.neg (.add (.var 1) (.const 0))) (.neg (.neg (.add (.var 3) (.const 0))))))
      (e2 := (.neg (.add (.var 1) (.neg (.var 3)))))
      fun v => by qringc⟩

theorem split_yx (X Y : Cx) : Eqv X (Y + (X + -Y)) :=
  ⟨RE.eqv [X.re, Y.re] (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1)))) fun v => by qringc,
    RE.eqv [X.im, Y.im] (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1)))) fun v => by qringc⟩

theorem one_step_id (ρ δ : Q) : Q.Eqv δ (mq 1 * δ * qpw ρ 0) := by
  show Q.Eqv δ (mq 1 * δ * 1)
  unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; push_cast; iring

theorem qpw_step_id (ρ δ : Q) (k : Nat) :
    Q.Eqv (qpw ρ (k + 1) * δ + mq (k + 1) * δ * qpw ρ k * ρ) (mq (k + 2) * δ * qpw ρ (k + 1)) := by
  show Q.Eqv (qpw ρ k * ρ * δ + mq (k + 1) * δ * qpw ρ k * ρ) (mq (k + 2) * δ * (qpw ρ k * ρ))
  generalize qpw ρ k = P
  unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, Int.natCast_mul]; push_cast; iring

/-- **`‖a^{k+1} − b^{k+1}‖ ≤ (k+1) δ ρᵏ`** for `‖a‖, ‖b‖ ≤ ρ`, `‖a − b‖ ≤ δ`. -/
theorem norm_pow_sub {a b : Cx} {ρ δ : Q} (ha : R.Le (norm a) (R.ofQ ρ)) (hb : R.Le (norm b) (R.ofQ ρ))
    (hab : R.Le (norm (a + -b)) (R.ofQ δ)) :
    ∀ k, R.Le (norm (pow a (k + 1) + -pow b (k + 1))) (R.ofQ (mq (k + 1) * δ * qpw ρ k))
  | 0 => R.le_of_le_of_eqv (R.le_of_eqv_of_le (norm_respects (add_respects (pow0_mul a) (neg_respects (pow0_mul b)))) hab)
      (R.ofQ_eqv (one_step_id ρ δ))
  | k + 1 => R.le_of_le_of_eqv (R.le_of_eqv_of_le (norm_respects (pow_sub_step (pow a (k + 1)) (pow b (k + 1)) a b))
      (nadd (nmul (norm_pow_le ha (k + 1)) hab) (nmul (norm_pow_sub ha hb hab k) hb))) (R.ofQ_eqv (qpw_step_id ρ δ k))

/-- The variation bounds of `A(s) = (s−1)/2` and `B(s) = s(s−1)/12` over `‖s − s₁‖ ≤ w`, `‖s‖, ‖s₁‖ ≤ B`. -/
abbrev dAq (w : Q) : Q := w * Q.abs (invSucc 1)
abbrev dBq (B w : Q) : Q := (w * (B + B + mq 1)) * Q.abs (invSucc 11)

/-- **The variation bound** `‖S_{j+1}(s) − S_{j+1}(s₁)‖ ≤ emSD B w c j`, `s₁ = cqc c`. -/
def emSD (B w : Q) (c : CQ) (j : Nat) : Q :=
  (dAq w + (dBq B w + dBq B w)) * qpw (Q.abs 1) (j + 1) + dBq B w * qpw (Q.abs 2) (j + 1) +
    ((dAq w + dBq B w) * qpw (Q.abs 1 + B) (j + 1) + qcNrm (emc3Q c) * (mq (j + 1) * w * qpw (Q.abs 1 + B) j)) +
    ((dAq w + (dBq B w + dBq B w)) * qpw B (j + 1) + qcNrm (emc4Q c) * (mq (j + 1) * w * qpw B j)) +
    (dBq B w * qpw (B + Q.abs 1) (j + 1) + qcNrm (emc5Q c) * (mq (j + 1) * w * qpw (B + Q.abs 1) j))

theorem norm_emS_var {s : Cx} {c : CQ} {B w : Q} (hB : R.Le (norm s) (R.ofQ B)) (hB' : R.Le (norm (cqc c)) (R.ofQ B))
    (hw : R.Le (norm (s + -cqc c)) (R.ofQ w)) (j : Nat) :
    R.Le (norm (emS s (j + 1) + -emS (cqc c) (j + 1))) (R.ofQ (emSD B w c j)) := by
  have h1 : R.Le (norm (-ofR (R.ofQ 1))) (R.ofQ (mq 1)) := norm_neg_one_le
  have hdA : R.Le (norm (emA s + -emA (cqc c))) (R.ofQ (dAq w)) :=
    R.le_of_eqv_of_le (norm_respects (dA_alg _ _)) (nmul hw (nofQ _))
  have hdB : R.Le (norm (emB s + -emB (cqc c))) (R.ofQ (dBq B w)) :=
    R.le_of_eqv_of_le (norm_respects (dB_alg _ _)) (nmul (nmul hw (nadd (nadd hB hB') h1)) (nofQ _))
  have hc1 : R.Le (norm (emc1 s + -emc1 (cqc c))) (R.ofQ (dAq w + (dBq B w + dBq B w))) :=
    R.le_of_eqv_of_le (norm_respects (dc1_alg _ _ _ _)) (nadd hdA (nadd hdB hdB))
  have hc2 : R.Le (norm (emc2 s + -emc2 (cqc c))) (R.ofQ (dBq B w)) :=
    R.le_of_eqv_of_le (norm_respects (dc2_alg _ _)) (nnegB hdB)
  have hc3 : R.Le (norm (emc3 s + -emc3 (cqc c))) (R.ofQ (dAq w + dBq B w)) :=
    R.le_of_eqv_of_le (norm_respects (dc3_alg _ _ _ _)) (nadd hdA hdB)
  have hc4 : R.Le (norm (emc4 s + -emc4 (cqc c))) (R.ofQ (dAq w + (dBq B w + dBq B w))) :=
    R.le_of_eqv_of_le (norm_respects (dc4_alg _ _ _ _)) (nadd (nnegB hdA) (nnegB (nadd hdB hdB)))
  have hc5 : R.Le (norm (emc5 s + -emc5 (cqc c))) (R.ofQ (dBq B w)) := hdB
  have hb3 : R.Le (norm (emb3 s)) (R.ofQ (Q.abs 1 + B)) := nadd (nofQ 1) (nnegB hB)
  have hb3' : R.Le (norm (emb3 (cqc c))) (R.ofQ (Q.abs 1 + B)) := nadd (nofQ 1) (nnegB hB')
  have hb4 : R.Le (norm (emb4 s)) (R.ofQ B) := nnegB hB
  have hb4' : R.Le (norm (emb4 (cqc c))) (R.ofQ B) := nnegB hB'
  have hb5 : R.Le (norm (emb5 s)) (R.ofQ (B + Q.abs 1)) := nnegB (nadd hB (nofQ 1))
  have hb5' : R.Le (norm (emb5 (cqc c))) (R.ofQ (B + Q.abs 1)) := nnegB (nadd hB' (nofQ 1))
  have hp3 := norm_pow_sub hb3 hb3' (R.le_of_eqv_of_le (norm_respects (db3_alg _ _)) (nnegB hw)) j
  have hp4 := norm_pow_sub hb4 hb4' (R.le_of_eqv_of_le (norm_respects (db4_alg _ _)) (nnegB hw)) j
  have hp5 := norm_pow_sub hb5 hb5' (R.le_of_eqv_of_le (norm_respects (db5_alg _ _)) (nnegB hw)) j
  have hc3' : R.Le (norm (emc3 (cqc c))) (R.ofQ (qcNrm (emc3Q c))) :=
    R.le_of_eqv_of_le (norm_respects (emc3_cq (eqv_refl _))) (norm_cqc _)
  have hc4' : R.Le (norm (emc4 (cqc c))) (R.ofQ (qcNrm (emc4Q c))) :=
    R.le_of_eqv_of_le (norm_respects (emc4_cq (eqv_refl _))) (norm_cqc _)
  have hc5' : R.Le (norm (emc5 (cqc c))) (R.ofQ (qcNrm (emc5Q c))) :=
    R.le_of_eqv_of_le (norm_respects (emc5_cq (eqv_refl _))) (norm_cqc _)
  refine R.le_of_eqv_of_le (norm_respects (sub5_alg _ _ _ _ _ _ _ _ _ _)) ?_
  refine nadd (nadd (nadd (nadd ?_ ?_) ?_) ?_) ?_
  · exact R.le_of_eqv_of_le (norm_respects (term_sub1 _ _ _)) (nmul hc1 (norm_pow_le (nofQ 1) _))
  · exact R.le_of_eqv_of_le (norm_respects (term_sub1 _ _ _)) (nmul hc2 (norm_pow_le (nofQ 2) _))
  · exact R.le_of_eqv_of_le (norm_respects (term_sub2 _ _ _ _)) (nadd (nmul hc3 (norm_pow_le hb3 _)) (nmul hc3' hp3))
  · exact R.le_of_eqv_of_le (norm_respects (term_sub2 _ _ _ _)) (nadd (nmul hc4 (norm_pow_le hb4 _)) (nmul hc4' hp4))
  · exact R.le_of_eqv_of_le (norm_respects (term_sub2 _ _ _ _)) (nadd (nmul hc5 (norm_pow_le hb5 _)) (nmul hc5' hp5))

/-- `‖S_k(s)‖ ≤ emSBk B w c k`: the crude bound at `k = 0`, the exact value at `s₁` plus the variation otherwise. -/
def emSBk (B w : Q) (c : CQ) : Nat → Q
  | 0 => emSB B 0
  | j + 1 => qcNrm (emSQ c (j + 1)) + emSD B w c j

theorem norm_emS_le2 {s : Cx} {c : CQ} {B w : Q} (hB : R.Le (norm s) (R.ofQ B)) (hB' : R.Le (norm (cqc c)) (R.ofQ B))
    (hw : R.Le (norm (s + -cqc c)) (R.ofQ w)) : ∀ k, R.Le (norm (emS s k)) (R.ofQ (emSBk B w c k))
  | 0 => norm_emS_le hB 0
  | j + 1 => R.le_of_eqv_of_le (norm_respects (split_yx (emS s (j + 1)) (emS (cqc c) (j + 1))))
      (nadd (R.le_of_eqv_of_le (norm_respects (emS_cq (eqv_refl _) (j + 1))) (norm_cqc _)) (norm_emS_var hB hB' hw j))

/-! ## The tail with abstract coefficient bounds -/

/-- **The tail of `ζ_E` is at most the rational bound**, from bounds `‖d_k‖ ≤ dq k`, `‖1/(s−1)‖ ≤ ivn`. -/
theorem tail_box_gen {S N0 : Nat} {s : Cx} (hS : R.Le (norm s) (R.ofQ (mq S))) (hσ : R.Le (R.ofQ 0) s.re)
    (hN0 : S + 2 ≤ N0 + 2) (a : Apart0 (s + -ofR (R.ofQ 1))) {ivn : Q}
    (hinv : R.Le (norm (inv (s + -ofR (R.ofQ 1)) a)) (R.ofQ ivn)) {dq : Nat → Q}
    (hd : ∀ k, R.Le (norm (dcoef s a k)) (R.ofQ (dq k))) {K j : Nat}
    (hD : DBound (fun m => emterm s (N0 + 1 + m)) K j) {p2 : Q}
    (hp : R.Le (R.exp (-(s.re * R.lnat (N0 + 1)))) (R.ofQ p2)) :
    R.Le (norm (dLim _ hD)) (R.ofQ (rup PRC (mq 2 * p2 *
      (sumTo (fun i => tm (mq 1) (i + 5) * (dq (i + 5) * Q.qpw (invSucc N0) (i + 2))) zK' +
        ivn * (emCK S (zK' + 5) * Q.qpw (invSucc N0) (zK' + 3))) * invSucc N0))) := by
  have hT := emtail_tay hS a hσ hN0 hD zK'
  have hrp : R.Le (R.rpowNeg s.re (N0 + 1)) (R.ofQ p2) := hp
  have hh0 : R.Le (R.ofQ 0) (R.ofQ (invSucc N0)) := R.ofQ_le (invSucc_nonneg N0)
  have hBr : R.Le (R.sumR (fun i => R.ofQ (tm (mq 1) (i + 5)) * (norm (dcoef s a (i + 5)) * R.pw (R.ofQ (invSucc N0)) (i + 2))) zK' +
      norm (inv (s + -ofR (R.ofQ 1)) a) * (R.ofQ (emCK S (zK' + 5)) * R.pw (R.ofQ (invSucc N0)) (zK' + 3)))
      (R.ofQ (sumTo (fun i => tm (mq 1) (i + 5) * (dq (i + 5) * Q.qpw (invSucc N0) (i + 2))) zK' +
        ivn * (emCK S (zK' + 5) * Q.qpw (invSucc N0) (zK' + 3)))) := by
    refine R.le_of_le_of_eqv (R.add_le_add ?_ ?_) R.ofQ_add
    · refine R.le_of_le_of_eqv (R.sumR_le (c := fun i => R.ofQ (tm (mq 1) (i + 5) * (dq (i + 5) *
        Q.qpw (invSucc N0) (i + 2)))) fun i _ => ?_) (R.sumR_ofQ _ _)
      refine R.le_of_le_of_eqv (R.mul_le_mul_left' (R.ofQ_le (tm_nonneg 1 _)) ?_) (R.eqv_symm (ofQ_mul2 _ _))
      exact R.le_of_le_of_eqv (R.mul_le_mul_nonneg (hd _) (R.pw_nonneg hh0 _))
        (R.eqv_trans (R.mul_respects (R.eqv_refl _) (pw_ofQ _ _)) (R.eqv_symm (ofQ_mul2 _ _)))
    · refine R.le_of_le_of_eqv (R.mul_le_mul_nonneg hinv (R.mul_nonneg (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _)
        (Q.mul_nonneg (tm_nonneg 1 _) (Q.mul_nonneg (ofInt_nonneg _) (ofInt_nonneg _))))) (R.pw_nonneg hh0 _))) ?_
      exact R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.mul_respects (R.eqv_refl _) (pw_ofQ _ _))
        (R.eqv_symm (ofQ_mul2 _ _)))) (R.eqv_symm (ofQ_mul2 _ _))
  have h2rp : R.Le (R.ofQ 0) (R.ofQ (mq 2) * R.rpowNeg s.re (N0 + 1)) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _)
  have hBr0 : R.Le (R.ofQ 0) (R.ofQ (sumTo (fun i => tm (mq 1) (i + 5) * (dq (i + 5) *
      Q.qpw (invSucc N0) (i + 2))) zK' + ivn * (emCK S (zK' + 5) * Q.qpw (invSucc N0) (zK' + 3)))) :=
    R.le_trans (R.le_trans (sumR_nonneg (fun i => R.mul_nonneg (R.ofQ_le (tm_nonneg 1 _))
      (R.mul_nonneg (norm_nonneg _) (R.pw_nonneg hh0 _))) zK') (le_add_nn (R.mul_nonneg (norm_nonneg _)
        (R.mul_nonneg (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg (tm_nonneg 1 _)
          (Q.mul_nonneg (ofInt_nonneg _) (ofInt_nonneg _))))) (R.pw_nonneg hh0 _))))) hBr
  refine R.le_trans hT (R.le_trans (R.mul_le_mul_nonneg (R.le_trans (R.mul_le_mul_left' h2rp hBr)
    (R.mul_le_mul_nonneg (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hrp) hBr0)) hh0) ?_)
  exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.mul (.mul (.const (mq 2)) (.const p2)) (.const _)) (.const (invSucc N0)))
    (e2 := .const (mq 2 * p2 * _ * invSucc N0)) fun v => by zq)) (R.ofQ_le (rup_ge _ _))

/-! ## The certificate over the σ-interval -/

/-- The per-term checks over the σ-interval, one kernel call at a time. -/
abbrev ZDTerms2 (σ1 σ2 τ : Q) (D : ZD) : Prop :=
  ∀ n, n ≤ D.N0 + 1 → tchk2 σ1 σ2 τ n (D.ds.getD n td0) (D.bs.getD n zb0) = true

/-- The boxes of `s`, `s − 1` and `1/(s−1)`. -/
def sgBox (σ1 σ2 τ : Q) : ZBox := ((σ1, σ2), (τ, τ))
def sm1Box (σ1 σ2 τ : Q) : ZBox := ((σ1 + -1, σ2 + -1), (τ, τ))
def ivBox (σ1 σ2 τ : Q) : ZBox := zbInv (sm1Box σ1 σ2 τ)

/-- The rational tail bound over the σ-interval. -/
def zdTail2 (σ1 σ2 τ : Q) (D : ZD) : Q :=
  rup PRC (mq 2 * (zdD D).p2 *
    (sumTo (fun i => tm (mq 1) (i + 5) * (bxNrm (ivBox σ1 σ2 τ) * emSBk (σ2 + τ) (σ2 + -σ1) (σ1, τ) (i + 5) * Q.qpw (invSucc D.N0) (i + 2))) zK' +
      bxNrm (ivBox σ1 σ2 τ) * (emCK D.S (zK' + 5) * Q.qpw (invSucc D.N0) (zK' + 3))) * invSucc D.N0)

/-- The global checks. -/
def zdOK2 (σ1 σ2 τ : Q) (D : ZD) : Bool :=
  decide (Q.Le 0 σ1) && decide (Q.Le σ1 σ2) && decide (Q.Le 0 τ) && decide (Q.Le (σ2 + τ) (mq D.S)) &&
  decide (D.S + 2 ≤ D.N0 + 2) && decide (Q.Le (invSucc D.kA) τ) && zbInvOK (sm1Box σ1 σ2 τ)

/-- The box of `ζ_E(s)` over the σ-interval. -/
def zdBox2 (σ1 σ2 τ : Q) (D : ZD) : ZBox :=
  zbAdd (zbAdd (zbAdd (zbAdd (zbSumB D.bs D.N0)
    (zbMul (zbMulC (qcR (mq (D.N0 + 1 + 1))) (zdB D)) (ivBox σ1 σ2 τ)))
    (zbMulC (qcR (invSucc 1)) (zdB D)))
    (zbMul (zbMulC (qcR (invSucc 11)) (sgBox σ1 σ2 τ)) (zbMulC (qcR (invSucc (D.N0 + 1))) (zdB D))))
    ((-zdTail2 σ1 σ2 τ D, zdTail2 σ1 σ2 τ D), (-zdTail2 σ1 σ2 τ D, zdTail2 σ1 σ2 τ D))

section Seg
variable {s : Cx} {σ1 σ2 τ : Q} (hx1 : R.Le (R.ofQ σ1) s.re) (hx2 : R.Le s.re (R.ofQ σ2)) (him : R.Eqv s.im (R.ofQ τ))
include hx1 hx2 him

set_option linter.unusedSectionVars false

theorem s_box2 : InZB s (sgBox σ1 σ2 τ) := ⟨hx1, hx2, R.le_of_eqv (R.eqv_symm him), R.le_of_eqv him⟩

theorem sm1_box2 : InZB (s + -ofR (R.ofQ 1)) (sm1Box σ1 σ2 τ) := by
  have e : R.Eqv (s.im + -R.ofQ 0) (R.ofQ τ) :=
    R.eqv_trans (RE.eqv [s.im] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by zq) him
  exact ⟨zx_sub_lo hx1 (R.le_refl _), zx_sub_hi hx2 (R.le_refl _), R.le_of_eqv (R.eqv_symm e), R.le_of_eqv e⟩

theorem norm_s_le2 (hσ : Q.Le 0 σ1) (hσ12 : Q.Le σ1 σ2) (hτ : Q.Le 0 τ) : R.Le (norm s) (R.ofQ (σ2 + τ)) := by
  have h0 : R.Le (-R.ofQ σ1) (R.ofQ σ2) :=
    R.le_trans (R.neg_le_neg (R.ofQ_le hσ)) (R.le_of_eqv_of_le (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0)
      fun v => by zq) (R.ofQ_le (Q.le_trans hσ hσ12)))
  have h1 : R.Le (R.abs s.re) (R.ofQ σ2) := R.abs_le_of_both hx2 (R.le_trans (R.neg_le_neg hx1) h0)
  have h2 : R.Le (R.abs s.im) (R.ofQ τ) :=
    R.le_of_eqv (R.eqv_trans (R.abs_respects him) (R.eqv_trans (R.abs_ofQ_eqv τ) (R.ofQ_eqv (Q.abs_of_nonneg hτ))))
  exact R.le_of_le_of_eqv (R.add_le_add h1 h2) R.ofQ_add

theorem norm_sm1_ge2 {k : Nat} (hk : Q.Le (invSucc k) τ) : R.Le (R.ofQ (invSucc k)) (norm (s + -ofR (R.ofQ 1))) := by
  have e : R.Eqv (R.abs (s.im + -R.ofQ 0)) (R.ofQ τ) :=
    R.eqv_trans (R.abs_respects (R.eqv_trans (RE.eqv [s.im] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0)
      fun v => by zq) him)) (R.eqv_trans (R.abs_ofQ_eqv τ) (R.ofQ_eqv (Q.abs_of_nonneg (Q.le_trans (invSucc_nonneg k) hk))))
  exact R.le_trans (R.ofQ_le hk) (R.le_trans (R.le_of_eqv (R.eqv_symm e)) (le_add_nn' (R.abs_nonneg _)))

/-- **`ζ_E(s) ∈ zdBox2`** for every `s` with `Re s ∈ [σ₁, σ₂]`, `Im s = τ`, once the certificate checks. -/
theorem zetaE_box2 (D : ZD) (h : zdOK2 σ1 σ2 τ D = true) (hall : ZDTerms2 σ1 σ2 τ D) (a : Apart0 (s + -ofR (R.ofQ 1)))
    {K j : Nat} (hD : DBound (fun m => emterm s (D.N0 + 1 + m)) K j) : InZB (zetaE D.N0 s a hD) (zdBox2 σ1 σ2 τ D) := by
  simp only [zdOK2, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hσ, hσ12⟩, hτ⟩, hS⟩, hN0⟩, _⟩, hI⟩ := h
  have hlast := hall (D.N0 + 1) (Nat.le_refl _)
  have hb : InZB (npow s (D.N0 + 1)) (zdB D) := tchk2_spec hx1 hx2 him hσ hτ hlast
  have hp : R.Le (R.exp (-(s.re * R.lnat (D.N0 + 1)))) (R.ofQ (zdD D).p2) := by
    simp only [tchk2, tdOK2, Bool.and_eq_true] at hlast
    exact (td_mod2 hσ hx1 hx2 hlast.1.1.1 hlast.1.1.2).2
  have hhead := zsum_boxB D.bs D.N0 fun n hn => tchk2_spec hx1 hx2 him hσ hτ (hall n (Nat.le_succ_of_le hn))
  have hsB := s_box2 hx1 hx2 him
  have hinvB : InZB (inv (s + -ofR (R.ofQ 1)) a) (ivBox σ1 σ2 τ) := inZB_inv a hI (sm1_box2 hx1 hx2 him)
  -- the three correction terms
  have hT1 : Eqv (npow (s + -ofR (R.ofQ 1)) (D.N0 + 1) * inv (s + -ofR (R.ofQ 1)) a)
      ((cqc (qcR (mq (D.N0 + 1 + 1))) * npow s (D.N0 + 1)) * inv (s + -ofR (R.ofQ 1)) a) :=
    mul_respects (eqv_trans (npow_sub_one s _) (mul_comm _ _)) (eqv_refl _)
  have hT3 : Eqv ((s * ofR (R.ofQ (invSucc 11))) * npow (s + ofR (R.ofQ 1)) (D.N0 + 1))
      ((cqc (qcR (invSucc 11)) * s) * (cqc (qcR (invSucc (D.N0 + 1))) * npow s (D.N0 + 1))) :=
    mul_respects (mul_comm _ _) (eqv_trans (npow_succ_s s _) (mul_comm _ _))
  -- the tail
  have hBs : R.Le (norm s) (R.ofQ (σ2 + τ)) := norm_s_le2 hx1 hx2 him hσ hσ12 hτ
  have hS' : R.Le (norm s) (R.ofQ (mq D.S)) := R.le_trans hBs (R.ofQ_le hS)
  have hσ' : R.Le (R.ofQ 0) s.re := R.le_trans (R.ofQ_le hσ) hx1
  have hinv : R.Le (norm (inv (s + -ofR (R.ofQ 1)) a)) (R.ofQ (bxNrm (ivBox σ1 σ2 τ))) := norm_le_of_box hinvB
  have ha1 : Q.Le (Q.abs σ1) σ2 := Q.le_of_eqv_of_le (Q.eqv_symm (Q.abs_of_nonneg hσ)) hσ12
  have ha2 : Q.Le (Q.abs τ) τ := Q.le_of_eqv (Q.abs_of_nonneg hτ)
  have hB1 : R.Le (norm (cqc (σ1, τ))) (R.ofQ (σ2 + τ)) := R.le_trans (norm_cqc _) (R.ofQ_le (Q.add_le_add ha1 ha2))
  have hw : R.Le (norm (s + -cqc (σ1, τ))) (R.ofQ (σ2 + -σ1)) := by
    have e : R.Eqv (s.im + -R.ofQ τ) (R.ofQ 0) :=
      R.eqv_trans (R.add_respects him (R.eqv_refl _)) (RE.eqv [] (e1 := .add (.const τ) (.neg (.const τ))) (e2 := .const 0) fun v => by zq)
    have h1 : R.Le (R.abs (s.re + -R.ofQ σ1)) (R.ofQ (σ2 + -σ1)) :=
      R.abs_le_of_both (zx_sub_hi hx2 (R.le_refl _)) (R.le_trans (R.neg_le_neg (sub_nonneg_of_le hx1))
        (R.le_of_eqv_of_le (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by zq)
          (R.le_of_le_of_eqv (sub_nonneg_of_le (R.ofQ_le hσ12)) (RE.eqv [] (e1 := .add (.const σ2) (.neg (.const σ1)))
            (e2 := .const (σ2 + -σ1)) fun v => by zq))))
    have h2 : R.Le (R.abs (s.im + -R.ofQ τ)) (R.ofQ 0) :=
      R.abs_le_of_both (R.le_of_eqv e) (R.le_of_eqv (R.eqv_trans (R.neg_respects e)
        (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by zq)))
    exact R.le_of_le_of_eqv (R.add_le_add h1 h2) (RE.eqv [] (e1 := .add (.const (σ2 + -σ1)) (.const 0))
      (e2 := .const (σ2 + -σ1)) fun v => by zq)
  have hd : ∀ k, R.Le (norm (dcoef s a k)) (R.ofQ (bxNrm (ivBox σ1 σ2 τ) * emSBk (σ2 + τ) (σ2 + -σ1) (σ1, τ) k)) := fun k =>
    nmul hinv (norm_emS_le2 hBs hB1 hw k)
  have htail := inZB_of_norm (tail_box_gen hS' hσ' hN0 a hinv hd hD hp)
  exact inZB_add (inZB_add (inZB_add (inZB_add hhead (inZB_eqv (eqv_symm hT1) (inZB_mul (inZB_mulC _ hb) hinvB)))
    (inZB_mulC (qcR (invSucc 1)) hb)) (inZB_eqv (eqv_symm hT3) (inZB_mul (inZB_mulC _ hsB) (inZB_mulC _ hb)))) htail

/-- The tail is dominated: `1/(kA+1) ≤ τ ≤ ‖s − 1‖`, `‖s‖ ≤ S`, `N₀ + 2 ≥ S + 2`. -/
theorem zd_dbound2 (D : ZD) (h : zdOK2 σ1 σ2 τ D = true) :
    DBound (fun m => emterm s (D.N0 + 1 + m)) (emK D.S D.kA) 0 := by
  simp only [zdOK2, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hσ, hσ12⟩, hτ⟩, hS⟩, hN0⟩, hk⟩, _⟩ := h
  refine emtail_dbound (R.le_trans (norm_s_le2 hx1 hx2 him hσ hσ12 hτ) (R.ofQ_le hS)) (norm_sm1_ge2 hx1 hx2 him hk) hN0 ?_
  exact R.le_trans (R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le (Q.le_trans (by decide) (Q.add_le_add hσ (Q.le_refl _)))))
    (R.le_of_eqv_of_le (R.eqv_symm R.ofQ_add) (R.add_le_add hx1 (R.le_refl _)))

end Seg

/-- **`ζ(x + iτ) ∈ zdBox2`** for every real `x ∈ [σ₁, σ₂]`, for any strip data of `ζ_C`. -/
theorem zseg_box {σ1 σ2 τ : Q} (D : ZD) (h : zdOK2 σ1 σ2 τ D = true) (hall : ZDTerms2 σ1 σ2 τ D) {x : R}
    (hx1 : R.Le (R.ofQ σ1) x) (hx2 : R.Le x (R.ofQ σ2)) {j S : Nat} (hs : ZStrip j ⟨x, R.ofQ τ⟩)
    (hS : R.Le (norm ⟨x, R.ofQ τ⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ τ⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ τ⟩ hs hS a) (zdBox2 σ1 σ2 τ D) :=
  inZB_eqv (eqv_symm (zetaE_eqv_zetaC hs hS a (zd_dbound2 (s := ⟨x, R.ofQ τ⟩) hx1 hx2 (R.eqv_refl _) D h)))
    (zetaE_box2 (s := ⟨x, R.ofQ τ⟩) hx1 hx2 (R.eqv_refl _) D h hall a _)

/-- The bundled check: the certificate and a lower bound `c` of the real part of its box. -/
def zcert2 (σ1 σ2 τ : Q) (D : ZD) (c : Q) : Bool :=
  zdOK2 σ1 σ2 τ D && decide (Q.Le c (zdBox2 σ1 σ2 τ D).1.1)

/-- **`c ≤ Re ζ(x + iτ)` for every real `x ∈ [σ₁, σ₂]`** once `zcert2` checks. -/
theorem zseg_re_lo {σ1 σ2 τ c : Q} {D : ZD} (h : zcert2 σ1 σ2 τ D c = true) (hall : ZDTerms2 σ1 σ2 τ D) {x : R}
    (hx1 : R.Le (R.ofQ σ1) x) (hx2 : R.Le x (R.ofQ σ2)) {j S : Nat} (hs : ZStrip j ⟨x, R.ofQ τ⟩)
    (hS : R.Le (norm ⟨x, R.ofQ τ⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ τ⟩ (ofR (R.ofQ 1))) :
    R.Le (R.ofQ c) (zetaC j S ⟨x, R.ofQ τ⟩ hs hS a).re := by
  simp only [zcert2, Bool.and_eq_true, decide_eq_true_eq] at h
  exact R.le_trans (R.ofQ_le h.2) (zseg_box D h.1 hall hx1 hx2 hs hS a).1

/-- `a < b` in `R` from a rational witness `a + 2/(n+1) < b`. -/
def ltQ {a b : Q} (n : Nat) (h : Q.Lt (a + (invSucc n + invSucc n)) b) : R.Lt (R.ofQ a) (R.ofQ b) := ⟨n, h⟩

end Cx

end TDLean.Constructive
