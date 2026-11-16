/-
  TDLean.PureReal.CPolyMoment308 -- **H325: the first moment of a polynomial lies in the moment box, with no axioms at all** (the parts of `TDLean.Constructive.CxPolyMoment` the
  height-308 chain uses).

  Guards: `TDLean/Audit/PureRealWave425.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CDerivClose308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

set_option linter.unusedSimpArgs false

namespace C

/-! ## The weighted kernels -/

/-- `(z − c₀) · wkn w z`, the weighted kernel of one root. -/
abbrev wkn1 (w c0 : C) (m : Nat) (z : C) : C := (z + -c0) * wkn w m z

/-- `Σⱼ (z − c₀) · wkn zⱼ z`. -/
def wsum1 (c0 : C) : List C → Nat → C → C
  | [], _, _ => ofR (R.ofQ 0)
  | z :: zs, m, x => wkn1 z c0 m x + wsum1 c0 zs m x

section UC
variable {r : Rct} {M : Nat} (hM : r.Bd M) {c0 : C} {Bc : Nat} (hc : R.Le (n1 c0) (R.ofQ (qn Bc))) (m : Nat)

/-- Uniform continuity of one weighted kernel. -/
def wkn1_ucs {w : C} {B : Nat} (hb : ∀ z, r.In z → PBox 0 0 B (z + -w)) : {ω : Nat → Nat // UCS r.In (wkn1 w c0 m) ω} :=
  ⟨_, ucs_mul (ucs_lin0 r.In c0) (wkn_ucs w m hb) (fun _ hz => lin0_bd hM hc hz) (fun z hz => kern_bd_box (hb z hz))⟩

/-- Uniform continuity of the weighted sum. -/
def wsum1_ucs {B : Nat} : (zs : List C) → (∀ w, w ∈ zs → ∀ z, r.In z → PBox 0 0 B (z + -w)) →
    {ω : Nat → Nat // UCS r.In (wsum1 c0 zs m) ω}
  | [], _ => ⟨fun k => k, ucs_const r.In (ofR (R.ofQ 0))⟩
  | w :: zs, h => ⟨_, ucs_add (wkn1_ucs hM hc m (h w (List.Mem.head _))).2
      (wsum1_ucs zs (fun w' hw' => h w' (List.Mem.tail _ hw'))).2⟩

end UC

theorem wsum1_eq (c0 : C) (m : Nat) (x : C) : ∀ zs : List C, Eqv ((x + -c0) * wsumL zs m x) (wsum1 c0 zs m x)
  | [] => mul_zero_eqv _
  | _ :: zs => eqv_trans (mul_add _ _ _) (add_respects (eqv_refl _) (wsum1_eq c0 m x zs))

theorem wk_split_alg (z w c0 K : C) : Eqv ((z + -c0) * K) ((z + -w) * K + (w + -c0) * K) :=
  CE.eqvQ [z, w, c0, K] (e1 := .mul (.add (.var 0) (.neg (.var 2))) (.var 3))
    (e2 := .add (.mul (.add (.var 0) (.neg (.var 1))) (.var 3)) (.mul (.add (.var 1) (.neg (.var 2))) (.var 3)))
    (by decide +kernel) (by decide +kernel)

/-- `Re ((w − c₀) · 2πi k) = 2πk (Im c₀ − Im w)`. -/
theorem mom_re_alg (w c0 : C) (k : Nat) :
    R.Eqv ((w + -c0) * (c2pi * ofR (R.ofQ (qn k)))).re (R.ofQ (qn k) * ((R.ofQ 2 * R.pi) * (c0.im + -w.im))) := by
  show R.Eqv ((w.re + -c0.re) * (R.ofQ 0 * R.ofQ (qn k) + -((R.pi + R.pi) * R.ofQ 0)) +
      -((w.im + -c0.im) * (R.ofQ 0 * R.ofQ 0 + (R.pi + R.pi) * R.ofQ (qn k))))
    (R.ofQ (qn k) * ((R.ofQ 2 * R.pi) * (c0.im + -w.im)))
  exact RE.eqvQ [w.re, w.im, c0.re, c0.im, R.pi, R.ofQ (qn k)]
    (e1 := .add (.mul (.add (.var 0) (.neg (.var 2))) (.add (.mul (.const 0) (.var 5))
        (.neg (.mul (.add (.var 4) (.var 4)) (.const 0)))))
      (.neg (.mul (.add (.var 1) (.neg (.var 3))) (.add (.mul (.const 0) (.const 0)) (.mul (.add (.var 4) (.var 4)) (.var 5))))))
    (e2 := .mul (.var 5) (.mul (.mul (.const 2) (.var 4)) (.add (.var 3) (.neg (.var 1))))) (by decide +kernel)

/-- The moment box of `k` points: lower and upper ends. -/
abbrev momLo (r : Rct) (c0 : C) (k : Nat) : R := R.ofQ (qn k) * ((R.ofQ 2 * R.pi) * (c0.im + -R.ofQ r.y2))
abbrev momHi (r : Rct) (c0 : C) (k : Nat) : R := R.ofQ (qn k) * ((R.ofQ 2 * R.pi) * (c0.im + -R.ofQ r.y1))

theorem cpolym_re2 (v0 : Q) (a b : Nat) :
    Q.Eqv (((qn a) * (v0)) + ((qn b) * (v0))) ((qn (b + a)) * (v0)) := by pring

theorem mom_add_eqv (a b : Nat) (X : R) : R.Eqv (R.ofQ (qn a) * X + R.ofQ (qn b) * X) (R.ofQ (qn (b + a)) * X) :=
  RE.eqv [X] (e1 := .add (.mul (.const (qn a)) (.var 0)) (.mul (.const (qn b)) (.var 0)))
    (e2 := .mul (.const (qn (b + a))) (.var 0)) fun v => cpolym_re2 (v 0) a b

theorem cpolym_re3 (v0 : Q) :
    Q.Eqv ((qn 0) * (v0)) (0) := by pring

theorem mom_zero_eqv (X : R) : R.Eqv (R.ofQ (qn 0) * X) (R.ofQ 0) :=
  RE.eqv [X] (e1 := .mul (.const (qn 0)) (.var 0)) (e2 := .const 0) fun v => cpolym_re3 (v 0)

theorem two_pi_nonneg' : R.Le (R.ofQ 0) (R.ofQ 2 * R.pi) :=
  R.le_trans two_pi_nonneg (R.le_of_eqv (show R.Eqv (R.pi + R.pi) (R.ofQ 2 * R.pi) from
    RE.eqvQ [R.pi] (e1 := .add (.var 0) (.var 0)) (e2 := .mul (.const 2) (.var 0)) (by decide +kernel)))

/-! ## One root -/

theorem norm_le_bnd (z : C) : R.Le (n1 z) (R.ofQ (qn (R.bound (n1 z)))) :=
  R.le_trans (R.le_abs_self' _) (R.abs_le_bound _)

section Pt1
variable {r : Rct} {w : C} {E B M : Nat} (hb : ∀ z, r.In z → PBox 0 0 B (z + -w)) (hM : r.Bd M) (hM1 : 1 ≤ M)
  (hfar : BdFar r E w) {c0 : C} {Bc : Nat} (hc : R.Le (n1 c0) (R.ofQ (qn Bc)))

include hM1 hfar in
/-- **`∮ (z − c₀)/(z − w) dz = (w − c₀) ∮ dz/(z − w)`** for `w` away from `∂r`. -/
theorem wpt1 : Eqv (rint (wkn1 w c0 (wE E + 1)) r (wkn1_ucs hM hc (wE E + 1) (wbw hb)).2 hM)
    ((w + -c0) * rint (wkn w (wE E + 1)) r (wkn_ucs w (wE E + 1) (wbw hb)) hM) := by
  have hU := wkn_ucs w (wE E + 1) (wbw hb)
  have hS2 := ucs_mul (ucs_const r.In (w + -c0)) hU (fun _ _ => norm_le_bnd (w + -c0))
    (fun z hz => kern_bd_box (wbw hb z hz))
  have hS := ucs_add (ucs_const r.In (ofR (R.ofQ 1))) hS2
  have pt : ∀ z, Far 0 0 E (z + -w) →
      Eqv (wkn1 w c0 (wE E + 1) z) (ofR (R.ofQ 1) + (w + -c0) * wkn w (wE E + 1) z) :=
    fun z hf => eqv_trans (wk_split_alg z w c0 _) (add_respects (wkn_mul (far_dsq (wE_ge E) hf)) (eqv_refl _))
  refine eqv_trans (rint_congr_bd _ hS hM hM ?_ ?_) ?_
  · intro y t hy
    rcases hy with rfl | rfl
    · exact pt _ (hfar t).1
    · exact pt _ (hfar t).2.1
  · intro x t hx
    rcases hx with rfl | rfl
    · exact pt _ (hfar t).2.2.1
    · exact pt _ (hfar t).2.2.2
  refine eqv_trans (rint_add (ucs_const r.In (ofR (R.ofQ 1))) hS2 hS hM) ?_
  refine eqv_trans (add_respects (rint_const hM hM1 _ _) (rint_cmul _ hU hS2 hM)) ?_
  exact zero_add' _

include hM1 hfar in
/-- **One root**: `∮ dz/(z − w) = 2πi k`, and `Re ∮ (z − c₀)/(z − w)` lies in the moment box of `k` points. -/
theorem wpt_mom : ∃ k : Nat, Eqv (rint (wkn w (wE E + 1)) r (wkn_ucs w (wE E + 1) (wbw hb)) hM) (c2pi * ofR (R.ofQ (qn k))) ∧
    R.Le (momLo r c0 k) (rint (wkn1 w c0 (wE E + 1)) r (wkn1_ucs hM hc (wE E + 1) (wbw hb)).2 hM).re ∧
    R.Le (rint (wkn1 w c0 (wE E + 1)) r (wkn1_ucs hM hc (wE E + 1) (wbw hb)).2 hM).re (momHi r c0 k) := by
  obtain ⟨k, hk, h01, hin, _⟩ := wpt hb hM hM1 hfar
  have e := R.eqv_trans (eqv_trans (wpt1 hb hM hM1 hfar hc) (mul_respects (eqv_refl _) hk)).1 (mom_re_alg w c0 k)
  refine ⟨k, hk, ?_⟩
  rcases h01 with rfl | rfl
  · refine ⟨R.le_of_eqv (R.eqv_trans (mom_zero_eqv _) (R.eqv_symm (R.eqv_trans e (mom_zero_eqv _)))),
      R.le_of_eqv (R.eqv_trans e (R.eqv_trans (mom_zero_eqv _) (R.eqv_symm (mom_zero_eqv _))))⟩
  · have hw := hin rfl
    have h1 : R.Le (R.ofQ 0) (R.ofQ (qn 1)) := R.ofQ_le (by decide)
    refine ⟨R.le_trans (R.mul_le_mul_left h1 (R.mul_le_mul_left two_pi_nonneg'
        (R.add_le_add (R.le_refl _) (R.neg_le_neg hw.2.2)))) (R.le_of_eqv (R.eqv_symm e)),
      R.le_trans (R.le_of_eqv e) (R.mul_le_mul_left h1 (R.mul_le_mul_left two_pi_nonneg'
        (R.add_le_add (R.le_refl _) (R.neg_le_neg hw.2.1))))⟩

end Pt1

/-! ## All the roots -/

/-- **The roots of a list**: `∮ Σ dz/(z − wⱼ) = 2πi k` and `Re ∮ Σ (z − c₀)/(z − wⱼ)` lies in the moment box of `k` points. -/
theorem wmom_list {r : Rct} {E B M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {c0 : C} {Bc : Nat}
    (hc : R.Le (n1 c0) (R.ofQ (qn Bc))) : ∀ (zs : List C) (hb : ∀ w, w ∈ zs → ∀ z, r.In z → PBox 0 0 B (z + -w))
    (_hf : ∀ w, w ∈ zs → BdFar r E w),
    ∃ k : Nat, Eqv (rint (wsumL zs (wE E + 1)) r
        (wsum_ucs (wE E + 1) zs (fun w hw z hz => pbox_succ (hb w hw z hz))).2 hM) (c2pi * ofR (R.ofQ (qn k))) ∧
      R.Le (momLo r c0 k) (rint (wsum1 c0 zs (wE E + 1)) r
        (wsum1_ucs hM hc (wE E + 1) zs (fun w hw z hz => pbox_succ (hb w hw z hz))).2 hM).re ∧
      R.Le (rint (wsum1 c0 zs (wE E + 1)) r
        (wsum1_ucs hM hc (wE E + 1) zs (fun w hw z hz => pbox_succ (hb w hw z hz))).2 hM).re (momHi r c0 k)
  | [], _, _ => ⟨0, eqv_trans (rint_zero _ hM) c2pi_zero,
      R.le_of_eqv (R.eqv_trans (mom_zero_eqv _) (R.eqv_symm (rint_zero (r := r) (ucs_const r.In (ofR (R.ofQ 0))) hM).1)),
      R.le_of_eqv (R.eqv_trans (rint_zero (r := r) (ucs_const r.In (ofR (R.ofQ 0))) hM).1 (R.eqv_symm (mom_zero_eqv _)))⟩
  | w :: zs, hb, hf => by
    obtain ⟨k1, h1, l1, u1⟩ := wpt_mom (hb w (List.Mem.head _)) hM hM1 (hf w (List.Mem.head _)) hc
    obtain ⟨k2, h2, l2, u2⟩ := wmom_list hM hM1 hc zs (fun w' hw' => hb w' (List.Mem.tail _ hw'))
      (fun w' hw' => hf w' (List.Mem.tail _ hw'))
    have hsp := rint_add (wkn_ucs w (wE E + 1) (wbw (hb w (List.Mem.head _))))
      (wsum_ucs (wE E + 1) zs (fun w' hw' z hz => pbox_succ (hb w' (List.Mem.tail _ hw') z hz))).2
      (wsum_ucs (wE E + 1) (w :: zs) (fun w' hw' z hz => pbox_succ (hb w' hw' z hz))).2 hM
    have hsp1 := rint_add (wkn1_ucs hM hc (wE E + 1) (wbw (hb w (List.Mem.head _)))).2
      (wsum1_ucs hM hc (wE E + 1) zs (fun w' hw' z hz => pbox_succ (hb w' (List.Mem.tail _ hw') z hz))).2
      (wsum1_ucs hM hc (wE E + 1) (w :: zs) (fun w' hw' z hz => pbox_succ (hb w' hw' z hz))).2 hM
    refine ⟨k2 + k1, eqv_trans hsp (eqv_trans (add_respects h1 h2) (eqv_trans (eqv_symm (mul_add _ _ _))
      (mul_respects (eqv_refl _) (ofR_mq_add k1 k2)))), ?_, ?_⟩
    · exact R.le_trans (R.le_of_eqv (R.eqv_symm (mom_add_eqv k1 k2 _)))
        (R.le_trans (R.add_le_add l1 l2) (R.le_of_eqv (R.eqv_symm hsp1.1)))
    · exact R.le_trans (R.le_of_eqv hsp1.1) (R.le_trans (R.add_le_add u1 u2) (R.le_of_eqv (mom_add_eqv k1 k2 _)))

/-! ## The polynomial -/

/-- **The first moment of a polynomial lies in the moment box**: for a monic `p` with `|p| ≥ 1/(c+1)` on `∂r`,
  `∮ p'/p = 2πi k` and `2πk (Im c₀ − y₂) ≤ Re ∮ (z − c₀) p'/p ≤ 2πk (Im c₀ − y₁)`. -/
theorem poly_mom {r : Rct} {M m c E' : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {p : List C} (hlen : p.length = m + 2)
    (hlead : Eqv (pcoef p (m + 1)) (ofR (R.ofQ 1))) (hlow : BdLow r p c) (hE : 2 * (2 * c + 1) + 1 ≤ E')
    (c0 : C) {Bc : Nat} (hc : R.Le (n1 c0) (R.ofQ (qn Bc))) :
    ∃ k : Nat, Eqv (windI (polyHolo p hM) (E' + 1) hM) (c2pi * ofR (R.ofQ (qn k))) ∧
      R.Le (momLo r c0 k) (wind1 (polyHolo p hM) (E' + 1) hM c0 hc).re ∧
      R.Le (wind1 (polyHolo p hM) (E' + 1) hM c0 hc).re (momHi r c0 k) := by
  have hs := (poly_wind_lb hM hM1 hlen hlead hlow).2
  obtain ⟨k, hk, hl, hu⟩ := wmom_list (E := sepE p m M c) hM hM1 hc _ (lb_box hM hlen hlead) (lb_far hM hlen hlead hlow)
  have key : ∀ x (hx : R.Le (R.ofQ (invSucc c)) (n1 (peval p x))),
      (∀ z, z ∈ (pfactor (m + 1) p hlen hlead).1 → Far 0 0 (sepE p m M c) (x + -z)) →
      Eqv (wF (peval p) (peval (pder p)) (E' + 1) x) (wsumL (pfactor (m + 1) p hlen hlead).1 (wE (sepE p m M c) + 1) x) :=
    fun x hx hf => eqv_trans (mul_respects (eqv_refl _) (kern0_inv hE hx)) (hs.2.2.2.2 x hf ⟨c, hx⟩)
  have key1 : ∀ x (hx : R.Le (R.ofQ (invSucc c)) (n1 (peval p x))),
      (∀ z, z ∈ (pfactor (m + 1) p hlen hlead).1 → Far 0 0 (sepE p m M c) (x + -z)) →
      Eqv (wF1 (peval p) (peval (pder p)) (E' + 1) c0 x)
        (wsum1 c0 (pfactor (m + 1) p hlen hlead).1 (wE (sepE p m M c) + 1) x) :=
    fun x hx hf => eqv_trans (mul_respects (eqv_refl _) (key x hx hf)) (wsum1_eq _ _ _ _)
  refine ⟨k, eqv_trans (rint_congr_bd ((polyHolo p hM).ucs (E' + 1)).2 _ hM hM ?_ ?_) hk, ?_, ?_⟩
  · intro y t hy
    rcases hy with rfl | rfl
    · exact key _ (hlow t).1 fun z hz => (lb_far hM hlen hlead hlow z hz t).1
    · exact key _ (hlow t).2.1 fun z hz => (lb_far hM hlen hlead hlow z hz t).2.1
  · intro x t hx
    rcases hx with rfl | rfl
    · exact key _ (hlow t).2.2.1 fun z hz => (lb_far hM hlen hlead hlow z hz t).2.2.1
    · exact key _ (hlow t).2.2.2 fun z hz => (lb_far hM hlen hlead hlow z hz t).2.2.2
  all_goals
    have e1 : Eqv (wind1 (polyHolo p hM) (E' + 1) hM c0 hc) (rint (wsum1 c0 (pfactor (m + 1) p hlen hlead).1
        (wE (sepE p m M c) + 1)) r (wsum1_ucs hM hc (wE (sepE p m M c) + 1) _
          (fun w hw z hz => pbox_succ (lb_box hM hlen hlead w hw z hz))).2 hM) := by
      refine rint_congr_bd _ _ hM hM ?_ ?_
      · intro y t hy
        rcases hy with rfl | rfl
        · exact key1 _ (hlow t).1 fun z hz => (lb_far hM hlen hlead hlow z hz t).1
        · exact key1 _ (hlow t).2.1 fun z hz => (lb_far hM hlen hlead hlow z hz t).2.1
      · intro x t hx
        rcases hx with rfl | rfl
        · exact key1 _ (hlow t).2.2.1 fun z hz => (lb_far hM hlen hlead hlow z hz t).2.2.1
        · exact key1 _ (hlow t).2.2.2 fun z hz => (lb_far hM hlen hlead hlow z hz t).2.2.2
  · exact R.le_trans hl (R.le_of_eqv (R.eqv_symm e1.1))
  · exact R.le_trans (R.le_of_eqv e1.1) hu

/-- **The weighted integral does not see a scalar factor** (`κF` bounded below on `∂r`). -/
theorem wind1_smul {r : Rct} {F F' : C → C} (h : HoloR r F F') {κ : C} (hκ : R.Le (n1 κ) (R.ofQ 1))
    {c E' M : Nat} (hE : 2 * (2 * c + 1) + 1 ≤ E') (hM : r.Bd M) (hlow : BdLowF r (fun z => κ * F z) c)
    (c0 : C) {Bc : Nat} (hc : R.Le (n1 c0) (R.ofQ (qn Bc))) :
    Eqv (wind1 (h.smul κ hκ) (E' + 1) hM c0 hc) (wind1 h (E' + 1) hM c0 hc) :=
  rint_congr_bd _ _ hM hM
    (fun y t hy => by
      rcases hy with rfl | rfl
      · exact mul_respects (eqv_refl _) (wF_smul hE (hlow t).1 (R.le_trans (hlow t).1 (norm_smul_le hκ _)))
      · exact mul_respects (eqv_refl _) (wF_smul hE (hlow t).2.1 (R.le_trans (hlow t).2.1 (norm_smul_le hκ _))))
    (fun x t hx => by
      rcases hx with rfl | rfl
      · exact mul_respects (eqv_refl _) (wF_smul hE (hlow t).2.2.1 (R.le_trans (hlow t).2.2.1 (norm_smul_le hκ _)))
      · exact mul_respects (eqv_refl _) (wF_smul hE (hlow t).2.2.2 (R.le_trans (hlow t).2.2.2 (norm_smul_le hκ _))))

end C

end TDLean.PureReal
