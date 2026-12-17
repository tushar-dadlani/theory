/-
Constructive analysis, wave 796: **the quotient `ξ(z − γ)/ξ(z)` on a vertical strip, under the Riemann
hypothesis** (tool; every statement about the quotient is a consequence of RH, and RH stays open).

`w` is the variable of `Cx.Xi` (`s = 2w`, critical line `Re w = 1/4`). Fix a rational `γ > 0`, put
`a = 1/4 + γ/2` and take a rational `X ≥ 4 + γ`. The reflection `z ↦ 1/2 − conj z` of the functional equation
exchanges the lines `Re z = a` and `Re z = a − γ`, so `|ξ(z − γ)| = |ξ(z)|` on the line `Re z = a`
(unconditional). On the line `Re z = X` the far-right monotonicity of `|ξ|` (`xi_far_mono`, unconditional)
gives `|ξ(z − γ)| ≤ |ξ(z)|`, with the rate `exp(γ/5)` (`xi_far_mono_strict`). Under RH `ξ` has no zero on
`Re z ≥ a`, with the explicit lower bound `xi_low_RHE`; the quotient `F(z) = ξ(z − γ)/ξ(z)` is then holomorphic
on the strip `a ≤ Re z ≤ X` and of exponential type there (`xi_strip_upE` above, `xi_low_RHE` below). The strip
principle `strip_pl` gives `|F| ≤ 1` on the strip, and the three-lines theorem `strip_three` gives the rate.

To feed `strip_pl`, which wants a total function `Cx → Cx`, the quotient is taken at the point with its real
part clamped to `[a, X]` (`rm_c`, `rm_F`); on the strip this is the quotient itself (`rm_F_eq`).

* `Cx.RmStrip`, `Cx.rm_strip` — the rational bookkeeping of a strip.
* `Cx.rm_left_eq`, `Cx.rm_right_le`, `Cx.rm_right_leS` — the two lines, for `ξ` itself (unconditional).
* `Cx.rm_F` — the total quotient; `Cx.rm_F_holo`, `Cx.rm_F_left`, `Cx.rm_F_right`, `Cx.rm_F_rightS`,
  `Cx.rm_F_grow` — holomorphy, the two lines, exponential type (all under RH).
* `Cx.rm_F_le_one`, `Cx.rm_F_rate` — `|F| ≤ 1`, and `exp(2κ(Re z − a))·|F|² ≤ 1` (under RH).
* `Cx.rm_mono_strip`, `Cx.rm_monoS_strip` — **RH ⇒ `|ξ(z − γ)|² ≤ |ξ(z)|²` on the strip, with the rate**.

Scope: consequences of RH. Nothing here proves any case of RH; the Riemann hypothesis is open.

Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPLThree
import TDLean.Constructive.CxXiGrowRH
import TDLean.Constructive.CxXiFarMono
import TDLean.Constructive.CxMonoSDef
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

set_option linter.style.longLine false

/-! ## The rational bookkeeping of a strip -/

/-- The rational data of a strip `a ≤ Re z ≤ X` for the shift `γ`: `a − γ` is the mirror image of `a`
(`sym`), `a ≥ 1/4 + 1/(2d+2)` (`da`), `X ≥ 4 + γ` (`far`), and `X ≤ N`. -/
structure RmStrip (γ a X : Q) (d N : Nat) : Prop where
  g0 : Q.Le 0 γ
  a0 : Q.Le 0 a
  aX : Q.Lt a X
  gX : Q.Le γ X
  da : Q.Le (invSucc 3 + invSucc (2 * d + 1)) a
  XN : R.Le (R.ofQ X) (R.ofQ (mq N))
  sym : Q.Eqv (a + -γ) (invSucc 1 + -a)
  far : Q.Le (mq 4 + γ) X

/-- The strip of the statements `XiMono`, `XiMonoS`: `a = 1/4 + γ/2`, `d` the denominator of `γ`. -/
theorem rm_strip {γ X : Q} (hγ : Q.Lt 0 γ) (hX : Q.Le (mq 4 + γ) X) :
    RmStrip γ (invSucc 3 + γ * invSucc 1) X γ.den (R.bound (R.ofQ X)) := by
  have g0 : Q.Le 0 γ := Q.le_of_lt hγ
  have hh : Q.Le (γ * invSucc 1) γ :=
    Q.le_of_le_of_eqv (Q.mul_le_mul g0 (Q.le_refl γ) (invSucc_nonneg 1) (invSucc_le_one 1))
      (Q.mul_one_eqv γ)
  have lt4 : Q.Lt (invSucc 3) (mq 4) := by unfold Q.Lt; decide
  have e1 : Q.Eqv (invSucc γ.den * invSucc 1) (invSucc (2 * γ.den + 1)) := by
    unfold Q.Eqv invSucc; simp only [mul_num, mul_den]; push_cast; iring
  have h5 : Q.Le (invSucc (2 * γ.den + 1)) (γ * invSucc 1) :=
    Q.le_of_eqv_of_le e1
      (Q.mul_le_mul (invSucc_nonneg _) (mod_den_le hγ) (invSucc_nonneg 1) (Q.le_refl _))
  exact
    { g0 := g0
      a0 := Q.add_nonneg (invSucc_nonneg 3) (Q.mul_nonneg g0 (invSucc_nonneg 1))
      aX := Q.lt_of_lt_of_le (Q.add_lt_add_of_lt_of_le lt4 hh) hX
      gX := Q.le_trans (Q.le_add_of_nonneg_left (ofInt_nonneg 4)) hX
      da := Q.add_le_add (Q.le_refl _) h5
      XN := le_bound_mq (R.ofQ X)
      sym := by
        unfold Q.Eqv invSucc
        simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; push_cast; iring
      far := hX }

/-! ## The clamped point -/

/-- The point `z` with its real part clamped to `[a, X]`. -/
def rm_c (a X : Q) (z : Cx) : Cx := ⟨R.clampQ a X z.re, z.im⟩

theorem rm_c_resp (a X : Q) {u v : Cx} (h : Eqv u v) : Eqv (rm_c a X u) (rm_c a X v) :=
  ⟨R.clampQ_respects a X h.1, h.2⟩

theorem rm_c_fix {a X : Q} {z : Cx} (h1 : R.Le (R.ofQ a) z.re) (h2 : R.Le z.re (R.ofQ X)) :
    Eqv (rm_c a X z) z := ⟨R.clampQ_eqv h1 h2, R.eqv_refl _⟩

/-! ## Apartness from a lower bound of exponential type -/

/-- `1 ≤ E·|u|²` gives `|u| ≥ 1/(M+1)` for the natural number `M = R.bound E` (never evaluated). -/
theorem rm_norm_low {E : R} {u : Cx} (h : R.Le (R.ofQ 1) (E * normSq u)) :
    R.Le (R.ofQ (invSucc (R.bound E))) (norm u) := by
  have hE : R.Le E (R.ofQ (mq (R.bound E))) := le_bound_mq E
  generalize R.bound E = M at hE ⊢
  have hn : R.Le (R.ofQ 0) (normSq u) := normSq_nonneg' u
  have h1 : R.Le (R.ofQ 1) (R.ofQ (mq M) * normSq u) := R.le_trans h (R.mul_le_mul_nonneg hE hn)
  have h2 : R.Le (R.ofQ (invSucc M) * R.ofQ 1) (R.ofQ (invSucc M) * (R.ofQ (mq M) * normSq u)) :=
    R.mul_le_mul_ofQ (invSucc_nonneg M) h1
  have hq : Q.Le (invSucc M * mq M) 1 := by
    unfold Q.Le invSucc
    simp only [mul_num, mul_den, mq, ofInt, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]
    push_cast; omega
  have h3 : R.Le (R.ofQ (invSucc M * mq M) * normSq u) (R.ofQ 1 * normSq u) :=
    R.mul_le_mul_nonneg (R.ofQ_le hq) hn
  have h4 : R.Le (R.ofQ (invSucc M)) (normSq u) :=
    R.le_of_eqv_of_le
      (RE.eqv [] (e1 := .const (invSucc M)) (e2 := .mul (.const (invSucc M)) (.const 1)) fun v => by qr2)
      (R.le_trans h2 (R.le_of_eqv_of_le
        (RE.eqv [normSq u] (e1 := .mul (.const (invSucc M)) (.mul (.const (mq M)) (.var 0)))
          (e2 := .mul (.const (invSucc M * mq M)) (.var 0)) fun v => by qr2)
        (R.le_of_le_of_eqv h3
          (RE.eqv [normSq u] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qr2))))
  exact norm_ge_of_normSq h4

/-- `e·|u|² ≤ |v|²` gives `e·|u/v|² ≤ 1`. -/
theorem rm_quot_le {u v : Cx} (ap : Apart0 v) {e : R} (h : R.Le (e * normSq u) (normSq v)) :
    R.Le (e * normSq (u * Cx.inv v ap)) (R.ofQ 1) := by
  have hI : R.Le (R.ofQ 0) (normSq (Cx.inv v ap)) := normSq_nonneg' _
  have h1 : R.Le ((e * normSq u) * normSq (Cx.inv v ap)) (normSq v * normSq (Cx.inv v ap)) :=
    R.mul_le_mul_nonneg h hI
  exact R.le_of_eqv_of_le (R.eqv_trans (R.mul_respects (R.eqv_refl e) (normSq_mul u (Cx.inv v ap)))
      (RE.eqv [e, normSq u, normSq (Cx.inv v ap)] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
        (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2)) fun v => by qring))
    (R.le_of_le_of_eqv h1 (normSq_inv_mul v ap))

/-! ## The quotient -/

/-- The lower bound for `ξ` on the strip, under RH (`xi_low_RHE`). -/
theorem rm_low (hRH : RiemannHypothesis) {γ a X : Q} {d N : Nat} (S : RmStrip γ a X d N) {k : Nat}
    {w : Cx} (h1 : R.Le (R.ofQ a) w.re) (h2 : R.Le w.re (R.ofQ X))
    (hk : R.Le (R.abs w.im) (R.ofQ (mq k))) :
    R.Le (R.ofQ 1) (R.exp (R.ofQ (mq (xiBandA * k + xiGlueB hRH d N))) * normSq (Xi w)) :=
  xi_low_RHE hRH d (R.le_trans (R.ofQ_le S.da) h1) (R.le_trans h2 S.XN) hk

/-- The natural number behind the apartness of `ξ` on the strip up to height `k` (never evaluated). -/
def rm_K (hRH : RiemannHypothesis) (d N k : Nat) : Nat :=
  R.bound (R.exp (R.ofQ (mq (xiBandA * k + xiGlueB hRH d N))))

/-- Under RH, `ξ` is apart from `0` on the strip, uniformly up to height `k`. -/
theorem rm_ap (hRH : RiemannHypothesis) {γ a X : Q} {d N : Nat} (S : RmStrip γ a X d N) {k : Nat}
    {w : Cx} (h1 : R.Le (R.ofQ a) w.re) (h2 : R.Le w.re (R.ofQ X))
    (hk : R.Le (R.abs w.im) (R.ofQ (mq k))) :
    R.Le (R.ofQ (invSucc (rm_K hRH d N k))) (norm (Xi w)) :=
  rm_norm_low (rm_low hRH S h1 h2 hk)

/-- **The total quotient**: `ξ(c − γ)/ξ(c)` at the point `c = rm_c a X z` (the real part of `z` clamped to
`[a, X]`). Defined under RH, which gives the apartness of the denominator. -/
def rm_F (hRH : RiemannHypothesis) {γ a X : Q} {d N : Nat} (S : RmStrip γ a X d N) (z : Cx) : Cx :=
  Xi (rm_c a X z + -ofR (R.ofQ γ)) *
    Cx.inv (Xi (rm_c a X z)) ⟨rm_K hRH d N (R.bound z.im),
      rm_ap hRH S (R.clampQ_lo a X z.re) (R.clampQ_hi (Q.le_of_lt S.aX) z.re) (R.abs_le_bound z.im)⟩

theorem rm_F_resp (hRH : RiemannHypothesis) {γ a X : Q} {d N : Nat} (S : RmStrip γ a X d N)
    {u v : Cx} (h : Eqv u v) : Eqv (rm_F hRH S u) (rm_F hRH S v) :=
  mul_respects (Xi_respects (add_respects (rm_c_resp a X h) (eqv_refl _)))
    (inv_respects (Xi_respects (rm_c_resp a X h)) _ _)

/-- On the strip the total quotient is the quotient, for any witness of the apartness of `ξ(z)`. -/
theorem rm_F_eq (hRH : RiemannHypothesis) {γ a X : Q} {d N : Nat} (S : RmStrip γ a X d N) {z : Cx}
    (h1 : R.Le (R.ofQ a) z.re) (h2 : R.Le z.re (R.ofQ X)) (ap : Apart0 (Xi z)) :
    Eqv (rm_F hRH S z) (Xi (z + -ofR (R.ofQ γ)) * Cx.inv (Xi z) ap) :=
  mul_respects (Xi_respects (add_respects (rm_c_fix h1 h2) (eqv_refl _)))
    (inv_respects (Xi_respects (rm_c_fix h1 h2)) _ ap)

/-- On the strip, `|F(z)|²·|ξ(z)|² = |ξ(z − γ)|²`. -/
theorem rm_F_mul (hRH : RiemannHypothesis) {γ a X : Q} {d N : Nat} (S : RmStrip γ a X d N) {z : Cx}
    (h1 : R.Le (R.ofQ a) z.re) (h2 : R.Le z.re (R.ofQ X)) :
    R.Eqv (normSq (rm_F hRH S z) * normSq (Xi z)) (normSq (Xi (z + -ofR (R.ofQ γ)))) := by
  have ap : Apart0 (Xi z) :=
    ⟨rm_K hRH d N (R.bound z.im), rm_ap hRH S h1 h2 (R.abs_le_bound z.im)⟩
  have e1 : R.Eqv (normSq (rm_F hRH S z))
      (normSq (Xi (z + -ofR (R.ofQ γ))) * normSq (Cx.inv (Xi z) ap)) :=
    R.eqv_trans (normSq_respects (rm_F_eq hRH S h1 h2 ap)) (normSq_mul _ _)
  have e2 : R.Eqv (normSq (Xi z) * normSq (Cx.inv (Xi z) ap)) (R.ofQ 1) := normSq_inv_mul (Xi z) ap
  exact R.eqv_trans (R.mul_respects e1 (R.eqv_refl _))
    (R.eqv_trans
      (RE.eqv [normSq (Xi (z + -ofR (R.ofQ γ))), normSq (Cx.inv (Xi z) ap), normSq (Xi z)]
        (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 0) (.mul (.var 2) (.var 1)))
        fun v => by qring)
      (R.eqv_trans (R.mul_respects (R.eqv_refl _) e2)
        (RE.eqv [normSq (Xi (z + -ofR (R.ofQ γ)))] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0)
          fun v => by qr2)))

/-- On the strip, `e·|ξ(z − γ)|² ≤ |ξ(z)|²` gives `e·|F(z)|² ≤ 1`. -/
theorem rm_F_bd (hRH : RiemannHypothesis) {γ a X : Q} {d N : Nat} (S : RmStrip γ a X d N) {z : Cx}
    (h1 : R.Le (R.ofQ a) z.re) (h2 : R.Le z.re (R.ofQ X)) {e : R}
    (h : R.Le (e * normSq (Xi (z + -ofR (R.ofQ γ)))) (normSq (Xi z))) :
    R.Le (e * normSq (rm_F hRH S z)) (R.ofQ 1) := by
  have ap : Apart0 (Xi z) :=
    ⟨rm_K hRH d N (R.bound z.im), rm_ap hRH S h1 h2 (R.abs_le_bound z.im)⟩
  exact R.le_of_eqv_of_le
    (R.mul_respects (R.eqv_refl e) (normSq_respects (rm_F_eq hRH S h1 h2 ap))) (rm_quot_le ap h)

/-- On the strip, `|ξ(z − γ)|² ≤ |ξ(z)|²` gives `|F(z)|² ≤ 1`. -/
theorem rm_F_bd1 (hRH : RiemannHypothesis) {γ a X : Q} {d N : Nat} (S : RmStrip γ a X d N) {z : Cx}
    (h1 : R.Le (R.ofQ a) z.re) (h2 : R.Le z.re (R.ofQ X))
    (h : R.Le (normSq (Xi (z + -ofR (R.ofQ γ)))) (normSq (Xi z))) :
    R.Le (normSq (rm_F hRH S z)) (R.ofQ 1) :=
  R.le_of_eqv_of_le
    (RE.eqv [normSq (rm_F hRH S z)] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0)) fun v => by qr2)
    (rm_F_bd hRH S h1 h2 (e := R.ofQ 1) (R.le_of_eqv_of_le
      (RE.eqv [normSq (Xi (z + -ofR (R.ofQ γ)))] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0)
        fun v => by qr2) h))

/-- `1 ≤ E·|v|²` gives `|1/v|² ≤ E`. -/
theorem rm_inv_le {v : Cx} (ap : Apart0 v) {E : R} (h : R.Le (R.ofQ 1) (E * normSq v)) :
    R.Le (normSq (Cx.inv v ap)) E :=
  R.le_of_eqv_of_le
    (RE.eqv [normSq (Cx.inv v ap)] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) fun v => by qr2)
    (R.le_trans (R.mul_le_mul_left' (normSq_nonneg' (Cx.inv v ap)) h)
      (R.le_of_eqv (R.eqv_trans
        (RE.eqv [normSq (Cx.inv v ap), E, normSq v] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
          (e2 := .mul (.var 1) (.mul (.var 2) (.var 0))) fun v => by qring)
        (R.eqv_trans (R.mul_respects (R.eqv_refl E) (normSq_inv_mul v ap))
          (RE.eqv [E] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by qr2)))))

/-- `e·f ≤ 1` and `f·n = A` with `n ≥ 0` give `e·A ≤ n`. -/
theorem rm_unquot {e f n A : R} (h : R.Le (e * f) (R.ofQ 1)) (hn : R.Le (R.ofQ 0) n)
    (hm : R.Eqv (f * n) A) : R.Le (e * A) n :=
  R.le_of_eqv_of_le
    (R.eqv_trans (R.mul_respects (R.eqv_refl e) (R.eqv_symm hm))
      (RE.eqv [e, f, n] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
        (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2)) fun v => by qring))
    (R.le_of_le_of_eqv (R.mul_le_mul_nonneg h hn)
      (RE.eqv [n] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qr2))

/-! ## Holomorphy -/

/-- Under RH the quotient is holomorphic on every rectangle `[a, X] × [−(T+1), T+1]` of the strip. -/
theorem rm_F_holo (hRH : RiemannHypothesis) {γ a X : Q} {d N : Nat} (S : RmStrip γ a X d N) (T : Nat) :
    HoloOn (plRct a X S.aX T).In (fun z _ => rm_F hRH S z) := by
  obtain ⟨Mr, hMr, _⟩ := plBd (plRct a X S.aX T)
  have hball : ∀ z, (plRct a X S.aX T).In z → Ball (Mr + Mr) z := fun z hz => in_ball hMr hz
  have h1 : HoloOn (plRct a X S.aX T).In (fun z _ => Xi z) :=
    holo_mono hball (F := fun w _ => Xi w) (Xi_holo (Mr + Mr))
  have hDE : ∀ z, (plRct a X S.aX T).In z →
      Ball (Mr + Mr + cxM (-ofR (R.ofQ γ))) (z + -ofR (R.ofQ γ)) := fun z hz =>
    R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (hball z hz) (norm_le_cxM _))
      (R.le_of_eqv (mq_add _ _)))
  have h2 : HoloOn (plRct a X S.aX T).In (fun z _ => Xi (z + -ofR (R.ofQ γ))) :=
    holo_shift (E := Ball (Mr + Mr + cxM (-ofR (R.ofQ γ)))) (-ofR (R.ofQ γ)) hDE (Ball_respects _)
      (F := fun w _ => Xi w) (fun _ _ _ _ e => Xi_respects e) (Xi_holo _)
  have h3 : HoloOn (plRct a X S.aX T).In (fun z hz => Cx.inv (Xi z)
      ⟨rm_K hRH d N Mr, rm_ap hRH S hz.1.1 hz.1.2 (in_im_abs hMr hz)⟩) :=
    holo_inv h1 (K := rm_K hRH d N Mr) (fun _ hz => rm_ap hRH S hz.1.1 hz.1.2 (in_im_abs hMr hz))
  exact holo_congr (holo_mul h2 h3) (fun _ hz => eqv_symm (rm_F_eq hRH S hz.1.1 hz.1.2 _))

/-! ## The two lines -/

theorem rm_farle {γ : Q} (g0 : Q.Le 0 γ) (x : R) : R.Le (x + -R.ofQ γ) x :=
  R.le_of_le_of_eqv (R.add_le_add (R.le_refl x) (R.neg_le_neg (R.ofQ_le g0)))
    (RE.eqv [x] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by qr2)

theorem rm_far4 {γ X : Q} (hfar : Q.Le (mq 4 + γ) X) : R.Le (R.ofQ (mq 4)) (R.ofQ X + -R.ofQ γ) :=
  R.le_of_eqv_of_le
    (RE.eqv [] (e1 := .const (mq 4)) (e2 := .add (.const (mq 4 + γ)) (.neg (.const γ)))
      fun v => by qr2)
    (R.add_le_add (R.ofQ_le hfar) (R.le_refl _))

theorem rm_shift_pt (x y : R) (γ : Q) :
    Eqv ((⟨x, y⟩ : Cx) + -ofR (R.ofQ γ)) ⟨x + -R.ofQ γ, y⟩ :=
  ⟨R.eqv_refl _, RE.eqv [y] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by qr2⟩

/-- The left line (unconditional): `|ξ(z − γ)| = |ξ(z)|` on `Re z = a` when `a − γ = 1/2 − a`; the two points
are mirror images in the critical line. -/
theorem rm_left_eq {γ a : Q} (hs : Q.Eqv (a + -γ) (invSucc 1 + -a)) (y : R) :
    R.Eqv (normSq (Xi ((⟨R.ofQ a, y⟩ : Cx) + -ofR (R.ofQ γ)))) (normSq (Xi ⟨R.ofQ a, y⟩)) := by
  have ere : R.Eqv (R.ofQ a + -R.ofQ γ) (R.ofQ (invSucc 1) + -R.ofQ a) :=
    R.eqv_trans (RE.eqv [] (e1 := .add (.const a) (.neg (.const γ))) (e2 := .const (a + -γ))
        fun v => by simp only [RE.ev]; exact Q.eqv_refl _)
      (R.eqv_trans (R.ofQ_eqv hs) (RE.eqv [] (e1 := .const (invSucc 1 + -a))
        (e2 := .add (.const (invSucc 1)) (.neg (.const a)))
        fun v => by simp only [RE.ev]; exact Q.eqv_refl _))
  have eim : R.Eqv (y + -R.ofQ 0) (R.ofQ 0 + -(-y)) :=
    RE.eqv [y] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .add (.const 0) (.neg (.neg (.var 0))))
      fun v => by qr2
  have e0 : Eqv ((⟨R.ofQ a, y⟩ : Cx) + -ofR (R.ofQ γ)) (hf + -conj ⟨R.ofQ a, y⟩) := ⟨ere, eim⟩
  have e3 : Eqv (Xi ((⟨R.ofQ a, y⟩ : Cx) + -ofR (R.ofQ γ))) (conj (Xi ⟨R.ofQ a, y⟩)) :=
    eqv_trans (Xi_respects e0)
      (eqv_trans (Xi_symm (conj ⟨R.ofQ a, y⟩)) (eqv_symm (cj_Xi ⟨R.ofQ a, y⟩)))
  exact R.eqv_trans (normSq_respects e3) (normSq_conj _)

/-- The right line (unconditional): `|ξ(z − γ)|² ≤ |ξ(z)|²` on `Re z = X` when `X − γ ≥ 4`. -/
theorem rm_right_le {γ X : Q} (g0 : Q.Le 0 γ) (hfar : Q.Le (mq 4 + γ) X) (y : R) :
    R.Le (normSq (Xi ((⟨R.ofQ X, y⟩ : Cx) + -ofR (R.ofQ γ)))) (normSq (Xi ⟨R.ofQ X, y⟩)) :=
  R.le_of_eqv_of_le (normSq_respects (Xi_respects (rm_shift_pt (R.ofQ X) y γ)))
    (xi_far_mono (rm_far4 hfar) (rm_farle g0 (R.ofQ X)))

/-- The right line with its rate (unconditional): `exp(γ/5)·|ξ(z − γ)|² ≤ |ξ(z)|²` on `Re z = X` when
`X − γ ≥ 4`. -/
theorem rm_right_leS {γ X : Q} (g0 : Q.Le 0 γ) (hfar : Q.Le (mq 4 + γ) X) (y : R) :
    R.Le (R.exp (R.ofQ (invSucc 4 * γ)) * normSq (Xi ((⟨R.ofQ X, y⟩ : Cx) + -ofR (R.ofQ γ))))
      (normSq (Xi ⟨R.ofQ X, y⟩)) := by
  have ee : R.Eqv (R.ofQ (invSucc 4 * γ))
      (R.ofQ (2 * invSucc 9) * (R.ofQ X + -(R.ofQ X + -R.ofQ γ))) :=
    RE.eqv [] (e1 := .const (invSucc 4 * γ))
      (e2 := .mul (.const (2 * invSucc 9)) (.add (.const X) (.neg (.add (.const X) (.neg (.const γ))))))
      fun v => by qrh2
  exact R.le_of_eqv_of_le
    (R.mul_respects (R.exp_respects ee) (normSq_respects (Xi_respects (rm_shift_pt (R.ofQ X) y γ))))
    (xi_far_mono_strict (rm_far4 hfar) (rm_farle g0 (R.ofQ X)))

/-- Under RH, `|F| ≤ 1` on the left line. -/
theorem rm_F_left (hRH : RiemannHypothesis) {γ a X : Q} {d N : Nat} (S : RmStrip γ a X d N) (y : R) :
    R.Le (normSq (rm_F hRH S ⟨R.ofQ a, y⟩)) (R.ofQ 1) :=
  rm_F_bd1 hRH S (z := ⟨R.ofQ a, y⟩) (R.le_refl _) (R.ofQ_le (Q.le_of_lt S.aX))
    (R.le_of_eqv (rm_left_eq S.sym y))

/-- Under RH, `|F| ≤ 1` on the right line. -/
theorem rm_F_right (hRH : RiemannHypothesis) {γ a X : Q} {d N : Nat} (S : RmStrip γ a X d N) (y : R) :
    R.Le (normSq (rm_F hRH S ⟨R.ofQ X, y⟩)) (R.ofQ 1) :=
  rm_F_bd1 hRH S (z := ⟨R.ofQ X, y⟩) (R.ofQ_le (Q.le_of_lt S.aX)) (R.le_refl _)
    (rm_right_le S.g0 S.far y)

/-- Under RH, `exp(2κ(X − a))·|F|² ≤ 1` on the right line, when `2κ(X − a) ≤ γ/5`. -/
theorem rm_F_rightS (hRH : RiemannHypothesis) {γ a X : Q} {d N : Nat} (S : RmStrip γ a X d N) {κ : Q}
    (hκ : Q.Le ((κ + κ) * (X + -a)) (invSucc 4 * γ)) (y : R) :
    R.Le (R.exp (R.ofQ ((κ + κ) * (X + -a))) * normSq (rm_F hRH S ⟨R.ofQ X, y⟩)) (R.ofQ 1) :=
  rm_F_bd hRH S (z := ⟨R.ofQ X, y⟩) (R.ofQ_le (Q.le_of_lt S.aX)) (R.le_refl _)
    (R.le_trans (R.mul_le_mul_nonneg (R.exp_mono (R.ofQ_le hκ)) (normSq_nonneg' _))
      (rm_right_leS S.g0 S.far y))

/-! ## Exponential type -/

/-- Under RH the quotient is of exponential type in the strip: `|F|² ≤ exp (11·k + B)` on `|Im z| ≤ k`,
from the upper bound `xi_strip_upE` and the lower bound `xi_low_RHE`. -/
theorem rm_F_grow (hRH : RiemannHypothesis) {γ a X : Q} {d N : Nat} (S : RmStrip γ a X d N) (k : Nat)
    (z : Cx) (h1 : R.Le (R.ofQ a) z.re) (h2 : R.Le z.re (R.ofQ X))
    (hk : R.Le (R.abs z.im) (R.ofQ (mq k))) :
    R.Le (normSq (rm_F hRH S z)) (R.exp (R.ofQ (mq (11 * k + (xiUpB N + xiGlueB hRH d N))))) := by
  have ap : Apart0 (Xi z) := ⟨rm_K hRH d N k, rm_ap hRH S h1 h2 hk⟩
  have hre : R.Le (R.abs (z.re + -R.ofQ γ)) (R.ofQ (mq N)) :=
    R.abs_le_of_both (R.le_trans (rm_farle S.g0 z.re) (R.le_trans h2 S.XN))
      (R.le_trans (R.le_of_eqv_of_le
          (RE.eqv [z.re] (e1 := .neg (.add (.var 0) (.neg (.const γ))))
            (e2 := .add (.const γ) (.neg (.var 0))) fun v => by qr2)
          (R.le_of_le_of_eqv
            (R.add_le_add (R.le_refl (R.ofQ γ)) (R.neg_le_neg (R.le_trans (R.ofQ_le S.a0) h1)))
            (RE.eqv [] (e1 := .add (.const γ) (.neg (.const 0))) (e2 := .const γ) fun v => by qr2)))
        (R.le_trans (R.ofQ_le S.gX) S.XN))
  have him : R.Le (R.abs (z.im + -R.ofQ 0)) (R.ofQ (mq k)) :=
    R.le_of_eqv_of_le (R.abs_respects
      (RE.eqv [z.im] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by qr2)) hk
  have hU : R.Le (normSq (Xi (z + -ofR (R.ofQ γ)))) (R.exp (R.ofQ (mq (xiUpA * k + xiUpB N)))) :=
    xi_strip_upE (X := N) (k := k) (w := z + -ofR (R.ofQ γ)) hre him
  have hI : R.Le (normSq (Cx.inv (Xi z) ap))
      (R.exp (R.ofQ (mq (xiBandA * k + xiGlueB hRH d N)))) := rm_inv_le ap (rm_low hRH S h1 h2 hk)
  have e1 : R.Eqv (normSq (rm_F hRH S z))
      (normSq (Xi (z + -ofR (R.ofQ γ))) * normSq (Cx.inv (Xi z) ap)) :=
    R.eqv_trans (normSq_respects (rm_F_eq hRH S h1 h2 ap)) (normSq_mul _ _)
  have hE : R.Le (R.ofQ (mq (xiUpA * k + xiUpB N)) + R.ofQ (mq (xiBandA * k + xiGlueB hRH d N)))
      (R.ofQ (mq (11 * k + (xiUpB N + xiGlueB hRH d N)))) :=
    R.le_trans (R.le_of_eqv (mq_add _ _)) (mq_mono (by unfold xiUpA xiBandA; omega))
  exact R.le_of_eqv_of_le e1
    (R.le_trans (R.mul_le_mul_left' (normSq_nonneg' _) hI) (plSide hU hE))

/-! ## The strip principle and the three-lines theorem for the quotient -/

/-- **Under RH, `|F| ≤ 1` on the strip** (the strip principle `strip_pl`). -/
theorem rm_F_le_one (hRH : RiemannHypothesis) {γ a X : Q} {d N : Nat} (S : RmStrip γ a X d N) (z : Cx)
    (h1 : R.Le (R.ofQ a) z.re) (h2 : R.Le z.re (R.ofQ X)) : R.Le (normSq (rm_F hRH S z)) (R.ofQ 1) :=
  strip_pl S.aX (F := rm_F hRH S) (fun h => rm_F_resp hRH S h) (rm_F_holo hRH S) (rm_F_left hRH S)
    (rm_F_right hRH S) (A := 11) (B := xiUpB N + xiGlueB hRH d N) (rm_F_grow hRH S) z h1 h2

/-- **Under RH, `exp(2κ(Re z − a))·|F(z)|² ≤ 1` on the strip** when `2κ(X − a) ≤ γ/5` (the three-lines
theorem `strip_three`). -/
theorem rm_F_rate (hRH : RiemannHypothesis) {γ a X : Q} {d N : Nat} (S : RmStrip γ a X d N) {κ : Q}
    (hκ : Q.Le ((κ + κ) * (X + -a)) (invSucc 4 * γ)) (z : Cx)
    (h1 : R.Le (R.ofQ a) z.re) (h2 : R.Le z.re (R.ofQ X)) :
    R.Le (R.exp (R.ofQ (κ + κ) * (z.re + -R.ofQ a)) * normSq (rm_F hRH S z)) (R.ofQ 1) :=
  strip_three S.aX (F := rm_F hRH S) (fun h => rm_F_resp hRH S h) (rm_F_holo hRH S) (κ := κ)
    (rm_F_left hRH S) (rm_F_rightS hRH S hκ) (A := 11) (B := xiUpB N + xiGlueB hRH d N)
    (rm_F_grow hRH S) z h1 h2

/-- **RH ⇒ `|ξ(z − γ)|² ≤ |ξ(z)|²` on the strip `a ≤ Re z ≤ X`** (a consequence of RH). -/
theorem rm_mono_strip (hRH : RiemannHypothesis) {γ a X : Q} {d N : Nat} (S : RmStrip γ a X d N)
    {z : Cx} (h1 : R.Le (R.ofQ a) z.re) (h2 : R.Le z.re (R.ofQ X)) :
    R.Le (normSq (Xi (z + -ofR (R.ofQ γ)))) (normSq (Xi z)) :=
  R.le_of_eqv_of_le (R.eqv_symm (rm_F_mul hRH S h1 h2))
    (R.le_of_le_of_eqv (R.mul_le_mul_nonneg (rm_F_le_one hRH S z h1 h2) (normSq_nonneg' _))
      (RE.eqv [normSq (Xi z)] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qr2))

/-- **RH ⇒ `exp(2κ(Re z − a))·|ξ(z − γ)|² ≤ |ξ(z)|²` on the strip** when `2κ(X − a) ≤ γ/5` (a consequence of
RH). -/
theorem rm_monoS_strip (hRH : RiemannHypothesis) {γ a X : Q} {d N : Nat} (S : RmStrip γ a X d N) {κ : Q}
    (hκ : Q.Le ((κ + κ) * (X + -a)) (invSucc 4 * γ)) {z : Cx}
    (h1 : R.Le (R.ofQ a) z.re) (h2 : R.Le z.re (R.ofQ X)) :
    R.Le (R.exp (R.ofQ (κ + κ) * (z.re + -R.ofQ a)) * normSq (Xi (z + -ofR (R.ofQ γ))))
      (normSq (Xi z)) :=
  rm_unquot (rm_F_rate hRH S hκ z h1 h2) (normSq_nonneg' _) (rm_F_mul hRH S h1 h2)

end Cx

end TDLean.Constructive
