/-
  TDLean.Constructive.CxQShiftB -- **W1107: `|ξ| ≥ c` on the T3 box and Cauchy's theorem for the moment integrand**
  (move 16, option B, step 2, T3 of route T, part 1).

  The box is `B = [1/4, 3/4] × [−2, 2]` in `w` (`s = 2w ∈ [1/2, 3/2] × [−4, 4]`), `Cx.qyR`.
  * **`Cx.qy_low`**: `‖ξ(w)‖ ≥ 1/(qyC + 1)` on `B`, `qyC = 16·10⁸⁹`: for `Re w ≤ 5/16` from the W282 certificate
    (`Cx.xi_low_sym`, `≥ 1/10`), for `Re w ≥ 5/16` from the finite-height A2 bound (`Cx.xi_A2print`, `δ = 1/16`).
    The two cases are joined by `R.le_cases`; no sign decision.
  * Holomorphy on a rectangle with data: `Cx.qyIdE`, `Cx.qyAffE` (entire), `Cx.HoloR.qycst`, `Cx.HoloR.qyadd`,
    **`Cx.HoloR.qykinv`** (`kern(F) = 1/F` where `‖F‖ ≥ 1/(c+1)`, derivative `−F′·kern(F)²`, by `Cx.invD`),
    `Cx.HoloR.qypw` (natural powers).
  * The integrand `Φ_k(w) = ĝ(z(w))·ξ′(w)·kern(ξ(w))·P̃_k(w)` (`Cx.qyPhi`), with
    `P̃_k(w) = ½·k!·(kern(7/2 − 2w)^{k+1} + kern(5/2 + 2w)^{k+1})` (`Cx.qyP`; on the line `= P_k(z_t)`), is
    holomorphic on `B` (`Cx.qyH`), so **`∮_{∂B} Φ_k = 0`** (`Cx.qy_cauchy`, by `Cx.rect_cauchy`).

  Nothing here is progress on RH. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxQShiftT
import TDLean.Constructive.CxEFLowG
import TDLean.Constructive.CxA2Print
import TDLean.Constructive.CxRectCauchy
import TDLean.Constructive.CxRectCIF
import TDLean.Constructive.CxRolleBox
import TDLean.Constructive.CxEntire

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The box and the lower bound of `ξ` -/

/-- **The T3 box** `[1/4, 3/4] × [−2, 2]` (in `w`). -/
abbrev qyR : Rct := ⟨invSucc 3, mq 3 * invSucc 3, -mq 2, mq 2, by decide, by decide⟩

theorem qyR_bd : qyR.Bd 2 := ⟨by decide, by decide, by decide, by decide⟩

/-- The constant `16·10⁸⁹`. -/
abbrev qyC : Nat := 16 * 10 ^ 89

theorem qy_qC : Q.Le (invSucc qyC) (a2p_qA * invSucc 15) := by decide +kernel

theorem qy_qC9 : Q.Le (invSucc qyC) (invSucc 9) := invSucc_anti (by decide)

theorem qy_le_of_sub {x : R} {a b : Q} (h : R.Le (x + -R.ofQ a) (R.ofQ 0)) (hab : Q.Le a b) : R.Le x (R.ofQ b) :=
  R.le_trans (R.le_of_eqv (RE.eqv [x] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.const a))) (.const a))
    fun v => by qrc)) (R.le_trans (R.add_le_add h (R.ofQ_le hab)) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const 0) (.const b)) (e2 := .const b) fun v => by qrc)))

theorem qy_neg_le {x : R} {a : Q} (h : R.Le (R.ofQ (-a)) x) : R.Le (-x) (R.ofQ a) :=
  R.le_trans (R.neg_le_neg h) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (-a))) (e2 := .const a) fun v => by qrc))

theorem qy_sub_ge {x : R} {a d : Q} (h : R.Le (R.ofQ 0) (x + -R.ofQ (a + d))) : R.Le (R.ofQ d) (x + -R.ofQ a) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const d) (e2 := .add (.const 0) (.const d)) fun v => by qrc))
    (R.le_trans (R.add_le_add h (R.le_refl _)) (R.le_of_eqv (RE.eqv [x]
      (e1 := .add (.add (.var 0) (.neg (.const (a + d)))) (.const d)) (e2 := .add (.var 0) (.neg (.const a)))
      fun v => by qrc)))

/-- **`‖ξ(w)‖ ≥ 1/(16·10⁸⁹ + 1)` on the T3 box.** -/
theorem qy_low {w : Cx} (hw : qyR.In w) : R.Le (R.ofQ (invSucc qyC)) (norm (Xi w)) := by
  obtain ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩ := hw
  refine R.le_cases (w.re + -R.ofQ (invSucc 3 + invSucc 15)) (fun hn => ?_) (fun hp => ?_)
  · have h1 : R.Le w.re (R.ofQ (invSucc 1)) := qy_le_of_sub hn (by decide)
    have h0 : R.Le (R.ofQ 0) w.re := R.le_trans (R.ofQ_le (by decide)) hx1
    have hi : R.Le (R.abs w.im) (R.ofQ q318) :=
      R.abs_le_of_both (R.le_trans hy2 (R.ofQ_le (by decide))) (R.le_trans (qy_neg_le hy1) (R.ofQ_le (by decide)))
    exact R.le_trans (R.ofQ_le qy_qC9) (xi_low_sym h0 h1 hi)
  · have hre : R.Le (R.ofQ (invSucc 15)) (R.abs (w.re + -R.ofQ (invSucc 3))) :=
      R.le_trans (qy_sub_ge hp) (R.le_abs_self' _)
    have hlo : R.Le (R.ofQ (-invSucc 3)) w.re := R.le_trans (R.ofQ_le (by decide)) hx1
    have him1 : R.Le (R.ofQ (-mq 25)) w.im := R.le_trans (R.ofQ_le (by decide)) hy1
    have him2 : R.Le w.im (R.ofQ (mq 25)) := R.le_trans hy2 (R.ofQ_le (by decide))
    exact R.le_trans (R.ofQ_le qy_qC) (xi_A2print (by decide) (Q.le_refl _) hre hlo hx2 him1 him2)

/-! ## Holomorphy on a rectangle, with data -/

/-- The identity is entire. -/
def qyIdE : Ent (fun z => z) (fun _ => ofR (R.ofQ 1)) where
  ω _ := fun _ => 0
  B S := S
  B' _ := 1
  der S := id_hasDerivOnD (Ball S)
  bF _ _ hw := hw
  bF' _ _ _ := one_le_mq1
  eF e := e
  eF' _ := eqv_refl _

/-- **`z ↦ c z + d` is entire.** -/
def qyAffE (c d : Cx) {Bc Bd : Nat} (hc : R.Le (norm c) (R.ofQ (mq Bc))) (hd : R.Le (norm d) (R.ofQ (mq Bd))) :
    Ent (fun z => c * z + d) (fun _ => c) where
  ω _ := fun _ => 0
  B S := Bc * S + Bd
  B' _ := Bc
  der _ := fun k z h _ _ _ => R.le_trans (R.le_of_eqv (norm_zero_eqv (aff_der_alg c d z h)))
    (R.ofQ_mul_nonneg (invSucc_nonneg k) (norm_nonneg _))
  bF _ _ hw := bd_add (bd_mul hc hw) hd
  bF' _ _ _ := hc
  eF e := add_respects (mul_respects (eqv_refl _) e) (eqv_refl _)
  eF' _ := eqv_refl _

/-- A constant on a rectangle. -/
def HoloR.qycst {r : Rct} (c : Cx) {B : Nat} (hc : R.Le (norm c) (R.ofQ (mq B))) :
    HoloR r (fun _ => c) (fun _ => ofR (R.ofQ 0)) :=
  ⟨_, _, _, B, 0, const_hasDerivOnD r.In c, ucs_const r.In c, ucs_const r.In (ofR (R.ofQ 0)), fun _ _ => hc,
    fun _ _ => zero_le_mq0, fun _ => eqv_refl _, fun _ => eqv_refl _⟩

/-- **A sum** on a rectangle. -/
def HoloR.qyadd {r : Rct} {A A' B B' : Cx → Cx} (hA : HoloR r A A') (hB : HoloR r B B') :
    HoloR r (fun z => A z + B z) (fun z => A' z + B' z) :=
  ⟨_, _, _, hA.B + hB.B, hA.B' + hB.B', addD hA.der hB.der, ucs_add hA.uF hB.uF, ucs_add hA.uF' hB.uF',
    fun z hz => bd_add (hA.bF z hz) (hB.bF z hz), fun z hz => bd_add (hA.bF' z hz) (hB.bF' z hz),
    fun e => add_respects (hA.eF e) (hB.eF e), fun e => add_respects (hA.eF' e) (hB.eF' e)⟩

/-- `‖kern(F z)‖ ≤ 2(c+1)` where `‖F z‖ ≥ 1/(c+1)`. -/
theorem qy_kbd {u : Cx} {c E' : Nat} (hE : 2 * (2 * c + 1) + 1 ≤ E') (h : R.Le (R.ofQ (invSucc c)) (norm u)) :
    R.Le (norm (kern 0 0 (E' + 1) u)) (R.ofQ (mq (2 * (c + 1)))) :=
  R.le_of_eqv_of_le (norm_respects (kern0_inv hE h)) (norm_inv_le u ⟨c, h⟩)

/-- **`kern(F) = 1/F` is holomorphic where `‖F‖ ≥ 1/(c+1)`**, with the derivative `−F′·kern(F)²`. -/
def HoloR.qykinv {r : Rct} {F F' : Cx → Cx} (h : HoloR r F F') {c E' : Nat} (hE : 2 * (2 * c + 1) + 1 ≤ E')
    (hl : ∀ z, r.In z → R.Le (R.ofQ (invSucc c)) (norm (F z))) :
    HoloR r (fun z => kern 0 0 (E' + 1) (F z))
      (fun z => -(F' z * (kern 0 0 (E' + 1) (F z) * kern 0 0 (E' + 1) (F z)))) :=
  have e : ∀ z (hz : r.In z), Eqv (inv (F z) ⟨c, hl z hz⟩) (kern 0 0 (E' + 1) (F z)) :=
    fun z hz => eqv_symm (kern0_inv hE (hl z hz))
  have bK : ∀ z, r.In z → R.Le (norm (kern 0 0 (E' + 1) (F z))) (R.ofQ (mq (2 * (c + 1)))) :=
    fun z hz => qy_kbd hE (hl z hz)
  have uK := ucs_kernF h.uF h.bF (E' + 1)
  ⟨_, _, _, 2 * (c + 1), h.B' * ((2 * (c + 1)) * (2 * (c + 1))),
    hasDerivOnD_congrG (hasDerivOnD_congr (invD (F := fun z _ => F z) h.der (fun z hz => h.bF' z hz) hl) e)
      (fun z hz => neg_respects (mul_respects (eqv_refl _) (mul_respects (e z hz) (e z hz)))),
    uK, ucs_neg (ucs_mul h.uF' (ucs_mul uK uK bK bK) h.bF' (fun z hz => bd_mul (bK z hz) (bK z hz))),
    bK, fun z hz => bd_neg (bd_mul (h.bF' z hz) (bd_mul (bK z hz) (bK z hz))),
    fun e => kern_respects 0 0 _ (h.eF e),
    fun e => neg_respects (mul_respects (h.eF' e) (mul_respects (kern_respects 0 0 _ (h.eF e))
      (kern_respects 0 0 _ (h.eF e))))⟩

/-- **Natural powers** on a rectangle. -/
def HoloR.qypw {r : Rct} {F F' : Cx → Cx} (h : HoloR r F F') :
    (k : Nat) → (G : Cx → Cx) ×' HoloR r (fun z => qmpw (F z) k) G
  | 0 => ⟨_, HoloR.qycst (ofR (R.ofQ 1)) one_le_mq1⟩
  | k + 1 => ⟨_, (h.qypw k).2.mul h⟩

/-! ## The integrand and Cauchy's theorem on the box -/

/-- `7/2 − 2w = 3 − i z(w)`. -/
abbrev qyA (w : Cx) : Cx := ofR (R.ofQ (-mq 2)) * w + ofR (R.ofQ (mq 3 + invSucc 1))

/-- `5/2 + 2w = 3 + i z(w)`. -/
abbrev qyB (w : Cx) : Cx := ofR (R.ofQ (mq 2)) * w + ofR (R.ofQ (mq 2 + invSucc 1))

/-- **`P̃_k(w) = ½·k!·(kern(7/2 − 2w)^{k+1} + kern(5/2 + 2w)^{k+1})`.** -/
abbrev qyP (k : Nat) (w : Cx) : Cx :=
  ofR (R.ofQ (invSucc 1)) * (ofR (R.ofQ (mq (fact k))) *
    (qmpw (kern 0 0 (3 + 1) (qyA w)) (k + 1) + qmpw (kern 0 0 (3 + 1) (qyB w)) (k + 1)))

/-- **The moment integrand** `Φ_k(w) = ĝ(z(w))·ξ′(w)·kern_m(ξ(w))·P̃_k(w)`. -/
abbrev qyPhi (m k : Nat) (w : Cx) : Cx := adW S0.adm w * (Xid w * kern 0 0 m (Xi w)) * qyP k w

theorem qy_nq (q : Q) : R.Le (norm (ofR (R.ofQ q))) (R.ofQ (mq q.num.natAbs)) := spq_bd q

theorem qy_re_aff (a b : Q) (w : Cx) : R.Eqv (ofR (R.ofQ a) * w + ofR (R.ofQ b)).re (R.ofQ a * w.re + R.ofQ b) :=
  RE.eqv [w.re, w.im] (e1 := .add (.add (.mul (.const a) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (.const b))
    (e2 := .add (.mul (.const a) (.var 0)) (.const b)) fun v => by qrc

theorem qy_lin_le {x : R} {a b c d : Q} (hx : R.Le x (R.ofQ c)) (ha : Q.Le 0 (-a)) (hd : Q.Le d (a * c + b)) :
    R.Le (R.ofQ d) (R.ofQ a * x + R.ofQ b) := by
  have h1 : R.Le (R.ofQ (-a) * x) (R.ofQ (-a) * R.ofQ c) := R.mul_le_mul_left' (R.ofQ_le ha) hx
  refine R.le_trans (R.ofQ_le hd) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (a * c + b))
    (e2 := .add (.neg (.mul (.const (-a)) (.const c))) (.const b)) fun v => by qrc)) (R.le_trans
      (R.add_le_add (R.neg_le_neg h1) (R.le_refl _)) (R.le_of_eqv (RE.eqv [x]
        (e1 := .add (.neg (.mul (.const (-a)) (.var 0))) (.const b)) (e2 := .add (.mul (.const a) (.var 0)) (.const b))
        fun v => by qrc))))

theorem qy_lin_ge {x : R} {a b c d : Q} (hx : R.Le (R.ofQ c) x) (ha : Q.Le 0 a) (hd : Q.Le d (a * c + b)) :
    R.Le (R.ofQ d) (R.ofQ a * x + R.ofQ b) :=
  R.le_trans (R.ofQ_le hd) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (a * c + b))
    (e2 := .add (.mul (.const a) (.const c)) (.const b)) fun v => by qrc))
      (R.add_le_add (R.mul_le_mul_left' (R.ofQ_le ha) hx) (R.le_refl _)))

/-- `‖7/2 − 2w‖ ≥ 1` on the box. -/
theorem qy_lowA {w : Cx} (hw : qyR.In w) : R.Le (R.ofQ (invSucc 0)) (norm (qyA w)) :=
  R.le_trans (R.le_trans (qy_lin_le hw.1.2 (by decide) (by decide)) (R.le_trans
    (R.le_of_eqv (R.eqv_symm (qy_re_aff _ _ w))) (R.le_abs_self' _))) (abs_re_le _)

/-- `‖5/2 + 2w‖ ≥ 1` on the box. -/
theorem qy_lowB {w : Cx} (hw : qyR.In w) : R.Le (R.ofQ (invSucc 0)) (norm (qyB w)) :=
  R.le_trans (R.le_trans (qy_lin_ge hw.1.1 (by decide) (by decide)) (R.le_trans
    (R.le_of_eqv (R.eqv_symm (qy_re_aff _ _ w))) (R.le_abs_self' _))) (abs_re_le _)

/-- `P̃_k` is holomorphic on the box. -/
def qyPH (k : Nat) : (G : Cx → Cx) ×' HoloR qyR (qyP k) G :=
  have hA := ((qyAffE (ofR (R.ofQ (-mq 2))) (ofR (R.ofQ (mq 3 + invSucc 1))) (qy_nq _) (qy_nq _)).holo qyR_bd).qykinv
    (c := 0) (E' := 3) (by decide) (fun z hz => qy_lowA hz)
  have hB := ((qyAffE (ofR (R.ofQ (mq 2))) (ofR (R.ofQ (mq 2 + invSucc 1))) (qy_nq _) (qy_nq _)).holo qyR_bd).qykinv
    (c := 0) (E' := 3) (by decide) (fun z hz => qy_lowB hz)
  ⟨_, (HoloR.qycst (ofR (R.ofQ (invSucc 1))) (qy_nq _)).mul ((HoloR.qycst (ofR (R.ofQ (mq (fact k)))) (qy_nq _)).mul
    ((hA.qypw (k + 1)).2.qyadd (hB.qypw (k + 1)).2))⟩

/-- **`Φ_k` is holomorphic on the box**, for the kernel index `m = 2(2c+1)+2` of a lower bound `1/(c+1)` of `ξ`. -/
def qyH {c : Nat} (hl : ∀ z, qyR.In z → R.Le (R.ofQ (invSucc c)) (norm (Xi z))) (k : Nat) :
    (G : Cx → Cx) ×' HoloR qyR (qyPhi (2 * (2 * c + 1) + 1 + 1) k) G :=
  ⟨_, (((adWEnt S0.adm).holo qyR_bd).mul ((xidHolo qyR_bd).mul ((xiHolo qyR_bd).qykinv (Nat.le_refl _) hl))).mul
    (qyPH k).2⟩

/-- **`∮_{∂B} Φ_k = 0`.** -/
theorem qy_cauchy {c : Nat} (hl : ∀ z, qyR.In z → R.Le (R.ofQ (invSucc c)) (norm (Xi z))) (k : Nat) :
    Eqv (rint (qyPhi (2 * (2 * c + 1) + 1 + 1) k) qyR (qyH hl k).2.uF qyR_bd) (ofR (R.ofQ 0)) :=
  rect_cauchy (qyH hl k).2.eF (qyH hl k).2.uF (qyH hl k).2.der (by decide) qyR (fun _ h => h) qyR_bd

end Cx

end TDLean.Constructive
